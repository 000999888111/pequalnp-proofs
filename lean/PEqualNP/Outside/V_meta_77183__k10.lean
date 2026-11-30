import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77183__k10_aux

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
def goal_31 : Nat := 0xe888c800e888c800e888c800e888c800e888c800e888c800e888c800e888c800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe800e800c800c800e800e800c800c800e800e800c800c800e800e800c800c800
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0a0a000a0000000a0a0a000a0000000a0a0a000a0000000a0a0a000a0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8e800e888c800e8a8e800e888c800e8a8e800e888c800e8a8e800e888c800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (6, 14), (7, 15), (7, 23), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 6, 7, 7, 9, 10, 10, 12, 13, 13, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [11, 19, 14, 15, 23, 11, 11, 14, 14, 15, 29, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [14324070159115, 28643608563211]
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061e71c00000000000000000000000000000000000000000000000000000000001990df0000000000000000000000000000000000000000000000000000000000066e3b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc1200000000000000000000000000000000000000000000000000000000007f47ed000000000000000000000000000000000000000000000000000000000075e79c00000000000000000000000000000000000000000000000000000000005bbbff00000000000000000000000000000000000000000000000000000000002efe7b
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 11), (6, 14), (7, 15), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 45), (35, 43), (37, 45), (38, 46), (39, 47), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 6, 7, 9, 10, 10, 12, 13, 13, 35, 37, 38, 39, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [11, 14, 15, 11, 11, 14, 14, 15, 45, 43, 45, 46, 47, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [46356323175947, 46236013759246]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007e1f80000000000000000000000000000000000000000000000000000000000061dc60000000000000000000000000000000000000000000000000000000000019a37000000000000000000000000000000000000000000000000000000000000778d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff00000000000000000000000000000000000000000000000000000000000007ffff0000000000000000000000000000000000000000000000000000000000075de6000000000000000000000000000000000000000000000000000000000005baff000000000000000000000000000000000000000000000000000000000002f79d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (21, 29), (21, 53), (25, 29), (28, 29), (37, 45), (37, 53), (41, 45), (44, 45), (49, 53), (52, 53), (57, 61), (60, 61)]
def r1sG : List Nat := [13, 13, 21, 21, 25, 28, 37, 37, 41, 44, 49, 52, 57, 60]
def r2sG : List Nat := [29, 45, 29, 53, 29, 29, 45, 53, 45, 45, 53, 53, 61, 61]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [23146203000093]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc6921eaf
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303000000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000002020202020202020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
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
  | 0, 0 => 0x2aef00000000000000000000000000000000000000000000000000000000000015df0000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000003c3c000000000000000000000000000000000000000000000000000000000000333300000000000000000000000000000000000000000000000000000000000000cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fff0000000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000000003fca0000000000000000000000000000000000000000000000000000000000003cbd00000000000000000000000000000000000000000000000000000000000033770000000000000000000000000000000000000000000000000000000000003fff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (6, 14), (7, 15), (7, 23), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (35, 43), (35, 51), (37, 45), (37, 53), (38, 46), (39, 47), (39, 55), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 6, 7, 7, 9, 10, 10, 12, 13, 13, 13, 17, 18, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 35, 35, 37, 37, 38, 39, 39, 41, 41, 42, 42, 44, 44, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [11, 19, 14, 15, 23, 11, 11, 14, 14, 15, 29, 45, 19, 19, 23, 29, 53, 23, 30, 27, 29, 27, 30, 29, 30, 43, 51, 45, 53, 46, 47, 55, 43, 45, 43, 46, 45, 46, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [23257468968245, 66220763974414, 63940085353995, 66202980127502, 28644146556171, 66216484801325, 23146236422941, 14461510688045, 23348351667741, 66216484801309, 46236331547915, 66139110837805, 64017496083979, 28644096158478, 11026091094795, 38732922555915]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 7
  | 5 => 165
  | 6 => 1045
  | 7 => 734
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd03a754b3623df29116d5257d5a1f597a8349a0490d6c9c26e689da
  | 5, 0 => 0x686d9fcd66f8b97666770d16626b4bdc616bf26460fc1c81605f6e835e9adde95e724b145def060259df37c558b4d596589717fc5697595553d7e1a450f654894f7919cf4e028a724d84e5564886f7a6479d9f504620119a457a8313424f8c1c41abc1823f20593f3ceaebae39d325bb3812fde337b9bc98377c4b013776ad6c374f52a736d7baf634da33003420ed102c6857442c4bbfe82ba0de4b2b7d0b2829e7033f25f8bb1b228388af222fa7aa2187b16c20eea957202215df1eeaea5f1abc43ca1a077bf218bfb067185a89e81767c2ba166b92cb12881a4c117dee860e551c960d95e0800d213aee0ca3b5de0784ed880367eadc00a7c56d00993710
  | 5, 1 => 0xbb846646ba346190b664526cb5a82bdcb4e03a77b434601db35b4d92b15a0780b0b4cb97b0802a1dafd66419ab23472da902ea07a86d8199a5e14c89a5a4c81da4bde303a2ff1743a2ba7c83a2973eb5a12d846e9d0966ad9c6aabcb9c0c59cc9ac9f35e99bd0b2a98f28dab96b7fe99966a7b5795de1d13927f0db5925a20fe91a99397905f5f8d8f4176b68ec45de28ccd137e8a655f758a2a4856886e62ac881d8a71871d2eb883cf9b298144f5ff813c2fe980ccf06f7f6292e57d4f84c87d06b4c27cb29ae77bddd5a078f95c1f787236f3746c6be273a12d0070129c356c66792d6b006ef06afc36306abf3d096a0153b26926e5bd68cf076068c7bb0e
  | 5, 2 => 0xf71c1030f341b660eec9c42cedab516aed3afeafecc0ffe0e6999794e5fc05cee594636fe498c4b8e22d262ae0b801aae0a520e0e0645234dff948f9de56981fdca85b2dd8a19c4cd7c182b5d47d2d29d4762169d4489ad1d3d41a5fd3bcdb79d2b7ea94cff29efacef16b05ccf85c3acc4c8453cba49ca0ca480017c77a450ec67cb4afc4f4d7a6c41b4df5c311109fc0d2d352
  | 6, 0 => 0x1274662d126c23b3122c61ce1203045e11d7ef0c11a58ee01182c6e910fafe6d10f7dc1910d6ef02108dfb00107ac0640f73cf570f39231c0f0a2ca10ef87a470ed48efb0d7a66490d58cc930d15cbd90cdf040e0c76b2fc0b7562550ae213d90ace5c210ac0be340ab5165e0a5e03e80a5a9dcf0a077844097f425508defe5008497536082a1dbb07fe25ca071ebcc607183318070b6e2706fd950606e534f106b6b9590670b57b0630c5f6057fb2bf0573298d0567fa510524aa2c04e2924203f1a14a03e84179033c60d90334891e02d338cd027b432e023e5948022760e601e2382701d045a5011ce9dd0104b42a0084b00c004776160010041b000f0637
  | 6, 1 => 0x20d5d3b4204765262039fdd72014b8841fe205301fa76a351f3289d01ed2190f1df565bf1de8e6291d7550671ceeaed11cb356241c578b281c47a89d1c46a7351bdc203c1b8989a61b7a5ef31af080381aed8a131ae554351ae508631a977da81a90d84719f58fc019ccae56194dd7861932068f1916943218a1f77718a1db0a18917f94185e1bcc185ae16018491f3e1837dadf181d4a4518173607180bfcf817e5a7ad17da74f31783d36c17729eb2176c3e87170d28fa170095b5167d5873167b58e8165bdebe1576ce42153315f2151b48d314cd083e14a1cfb5149a449b146dd6781427fb001418b8d513e889c513b13c8e135be6a31305faff12e6d715
  | 6, 2 => 0x3387c5c4334b7911333c765832db49ce32b9d019329818b0325683a632008a2931be3162314fc4ae3134e2c230c5a1fa30a120d9306609ba30341d6c3020be7a3007fae52f89bd162f364e4c2f16dd022e346ced2d7eac952d3cb38d2d02a99b2cfd4cb22c5b3a6b2c05dd8b2bde99f52baf016a2a410c0329cdbc9d29767d2f2967649128ebeb2e28d958482866bf56282d84df282d8061281ee37b27ef97a227ded55727bf8f0327a4483626be558426b622e026833e65264570c02608ac4426057a5825cfafe525c57df7254f9c3424fac72624c51141241a1c8a23ed20eb22725c462270645421f40ce021e938f621dc168d21d6d258219790b1212acd6b
  | 6, 3 => 0x42b0ef40421efd334197cdb141814761417c5d42417ae7e7415c58844072612240599961405380cd404969473fd129013fa021c53f0b3c833ebf5c103e51fe3b3e12c7723e0b7b093cc117773cb3b2033c904c443c153f903bcc4b8e3bc2caa43b3a508c3aefc9ab3ae2a9193ab9c1273a728eb63a6071293a34dc6539f45ca439df606639aa4f6c39a6d15b39955ad5396b594f395f96ae394fcac639385a323899aedb3862f0e938591bb53847fd763837a2003829ecab37ee6b1137ad689437a5ab2f378bca1936fdfb9436e64155368ed3933628707535d3d2c83582312935389f9734e1be4134d6594234bd92e334b63239340c055d33e1110033bf6f82
  | 6, 4 => 0x518ce16f516453ce50fcb6f250c083ea50bb410450b98cc04fd63c634f852c6d4f5a6fd74f2fdf824ed591294ecd1a174e7421054e4076434d8edfa44d704fb84d2663bc4d24cf014ce69ba94cad02654c3ac3c24c17e98e4b84bc614b60c7774b49a5424b3060ba4b0cf1054ae5bac34a993d914a974fec4a94ba174a48324d4a42829849b1cb3f499b5245494fd5c4494735504932a5124926b51048ef7a5e47ab732747a969a64798997147623978475821f247224d9e4693772e465c454c45eb319d45dc9cc345d63c9845d333c344e31715448e9c8344867775444c27964421a80f43e02b9843cfd02243a6d47543a5743a433fa33f4323f83b42d567a8
  | 6, 5 => 0x60c3b5e060c081b76058fe9f602bb2d36014a9d05fb4db715fae7b465f3c4a0f5f16df6a5eb15eef5e71f8f65e656a0e5e3446a55df3c6e45dd029f45d9e8de65d915def5d8023c65d6eca4c5d1eb4005d03b9ec5cfc81f05cfc72835cf2b5ff5c8e153c5c7a379c5bc4aaa55bbb23a85ba056165b33ec8a5b141d745b0f4bc15a85e4375a75721d5a68458d5a4d4c4e59f16d3b5967cb1f58d7e68458c2049758bcfd23589b9a1a586d653b5745e0fb57258dfa56c1f2db56b21c84559b0952557f5c91557784d65528539554f6b5bf547c7bae542a3bbc542533df541f25c853c061ca53b79f14531098e05302a98252fc13d852816c3a51eea6ae5199ffc2
  | 6, 6 => 0x711aed517111845170b286127086eda070802da0706fc19e701c39856ff14a9a6fc7ff896faf6c706f7cb01d6f0092436efa09de6ee525036ebef2bf6e89a2ed6df384186db1357f6d19a2926cf1b3e06cd3af3b6c5e9d666c5be4026c55d0e46bc331326b2ac9b66ab50f936a7ef1cf6a145e3369dfc6f46938c0c0689eda766821124f67b86005670c881e670627f366e4cb6d667b89e2661766a565c7f1e1658297b76579562f6539ae4664ef0a7e64b1e0f76474c2c26452eb0d641f0f1c6412729763d9d96f63b6134d6380543a634cf6e1632c34926327452262d8cb5d62ad9431628d2c46628562b1627b8a1461c51f9f61b265a1617feb5d6130f73c
  | 6, 7 => 0x7ff693ae7fefa5537fcf8a267fc409ec7fa1e4517f9ad7a77f5d02fb7f596d6d7eed42a27ee26c7b7ed302697e8d0d417e6b005c7e1c26677de83b6e7da329187d9e80da7d6de1057d384bf87d1d729b7cc86c177bb3936c7b725a9f7b6304457b4daf147acc2fde7a98c0657a92b2b77a9238007a70f6017a32935a7a2be2bb7a2269da7a1a3cad79e743ee79bc3e8279bb57ff797ec6d17976ef16792e645b7910669b7901513c7892075e78734632784a37a478249e1f77c76e4b772d50a876ec03677677049a76583ef0764d3db575dd035175985b98758c4baf7535c06e75300ff77452eaad74391d8f737c6a2472d87a34722f281471b8b9ee718e49e4
  | 6, 8 => 0x8e8f081c8e725f848e65152b8e26e5f78daa93db8d5a4cea8ced8c018c87dbf08c0b847c8bfbf3508bea21d78bc0dc318b974f2d8b34a47b8b047cde8af32bff8ae435ad8a8af92e8a7a9db88a58178c8a4ae59e8a0a542789f2d53c89cec5d188fcfe5588d133a7888a4536880cdd5b87f329e787f0511687e0e1ce8747520087347efa86acf24a8697e97e862eae4f862496c9861497468604fe9385d6dadd85a4a1268577d8858528ba2384fccbd184bd5b5584952cea8408a2fd835c35b982e41c9182d256fe829ee8b68277192481f06d12819b4b0881414c058103242c80f5fc9980f382ad8094d00f8076a51f8073565a804f1181801009e77fff210b
  | 6, 9 => 0x9dc7b8199d6407ef9d58cf549d331a309d1ecbc39d00bb7c9cc395079c887de89c7f14889c6f54319c535d309c224ca49c029e899bd345fc9b5bb1f19b5a8a139b52b2589b27740c9aa6da719a385a6c9a00616199fd434d997f147c99428cac993cbbb5992c9f8b99179fc898b5e8a7989f4104983f162997ef9c3997680ef19708476996fdb00096e3c84d96bc370a9617cd3395fd8d9795bdb7e29522500394759ec393d611bd936a0d26934f2dc4934c35989309a0c392f9ae4292f6b09392bf582292890d2d927e36f2924ad8ac9237841891d7069f9199b1d99180cfe59129b39190defff590c0e845909782708fe727818f8cf8c18f648a5d8ef463db
  | 6, 10 => 0xad14b3cdac637b96ac614bdbac2dfe5cac142108ac0d8531abf2e73dabe61769abb4f5adabb1a6e8ab84c9f8ab7045a5ab42051eab3a3f82aaf860f8aab60831aa9e82cdaa53f1fbaa4ba25eaa1152f7a99d8786a95a76f5a940276aa8fc3611a8cc5a0fa8255610a7b2ffc7a78229f8a76b4f4da6e386d1a6bf7766a6768364a5da4240a5c26085a58cb23da51dfaf1a5053c33a4e102aba4d670c4a4c467f2a4bc745ba406231da3f6d802a3e292d5a3a74f86a35a4b36a34fd1cea3363a9ba2dee76ea2c78c72a2b12677a296fa28a1de28c2a172db3aa11b53dfa0fdb8f1a03af27b9f67cab99f2bfd249efdaaf79ea165819e31fd9a9e2dbe589dccd3d0
  | 6, 11 => 0xbb9554cdbb2d697cbb2c83cfbb25780fbae49c3bba0abab5b92f5c87b80a3c48b8031352b7c62c7eb7beecdcb7bc51e7b792a617b73c469db6f1867ab6c22164b686bea0b62bf158b6187b80b5ed3c51b5a0c1abb58ff299b56049b5b53b688ab533f09fb4f26a23b4c8726fb4be85ccb464d06fb45f1edeb45dd411b4576ebcb4081b57b3b8f888b3825400b3667e10b34b2de9b324fe99b2a00218b28d777ab2670bb5b244fabcb22ac669b2295fe2b18fd4dcb0f756bdb0f45aa7b0b62913b0414e66b02b92c1b0167aacafedb434afecda51af8d49edaf197be6ae8a636eae7a07f8ae651889adce3011adcd0863adc5e519ad81abe0ad2c0b55ad1a0d32
  | 6, 12 => 0xc996f330c955416bc92eff1fc91ee96ac8c3d232c8bf4a13c8a2587dc89b3aa8c8897092c85246a6c84bbe41c80f6476c80b3e80c7e9128dc7e751f1c7933438c7230208c6fa342cc6bcc5edc610ee06c5e610b9c5d3a1b6c576664ec572457ac4a34fb4c484c5f5c45ac750c406c3f6c3cecc72c3a85e1ec361e34fc3409628c3248b03c2f807dac2d474bfc28973bbc25748e3c1fd94bec1f7f2dcc1c72259c18412e0c1558437c1438dfbc13d0596c0c020cbc0aefa8cc0a4546ac0a3db5dc007349cbff60233bfc27170bf61e8f5bf3fcb31bf169989becb0a92bebd2cbbbeb94159be93f34abd31a824bcf80b4bbcecec10bc9eab44bc8b9d4cbbf13299
  | 6, 13 => 0xdba5c180db3264eddaba50fada383ba1d950d56ed8fc9c9fd8bdf00cd89396f5d83420ded825bc9ed8078597d7fe104bd7c8ad1bd76bb5dbd72af889d70860edd6d828a2d666a11bd59f3171d59bfc3bd51552b6d4f3c4e7d4f151f6d4e16939d4d98ad4d4762169d45296d2d43a869fd30ca07cd2c7f300d2b65212d29d8d76d2421cc3d23889ebd214e2d1d2097a2dd1a51e2fd1256833d06626b0d0473762d03db7cad02ede41d000bef7cfa9f353cf93d6a0cf16e621ce8e225cce6a62a9ce604b23ce326428cde714bccdb5173bcd9720e3cd646e7dcd029b64cc43ba15cb5c187fcb5b9707caf6f347cad7f953ca2c216cca2828fbca0e315fca011952
  | 6, 14 => 0xec7b5624ec41d777ebed4b1aeb9e1ad9eb34bbdaeb1a9bc8ea9f9574ea7e1bbfea0ce371e9d243d8e9c4d5cfe9bd95f2e9b624cde9827d08e95e0499e918fde8e8d6a521e8434d79e8356cd5e82f92fee80451c6e7f1e0ade7d82b47e7c6c1bee7b6c98ee7b160ece74e08bce6a230d5e54da7b3e542f83be53c6fd6e3e26edde3a2e59be3963e6de34e74c9e2d0e57ee2c342a1e27a972be25f9695e23c15bbe1d78511e1d1ec39e1c1513be19e1548e17ef874e12b8cdfe0a810e3e0551cf8df9bd708df4a8428deb9fbbcde7a6e86de6e0245de3eef08dde79403dd8b140bdd71a4dadd580b4fdd2c2de3dcadea1cdc5fc220dc240b61dbe1a6e5dbbbbc27
  | 6, 15 => 0xfb4be3ecfafd6680fad792e2facfb439fac0f34cfa99b34efa9321d7fa8559f5f9f8c85ff9f5fb7ff9eddb67f9e348d9f99e9bb1f980b498f95590f2f93770f2f914bcf6f8a2bf0bf82d452cf7e9791bf7a72054f794c018f76ecf87f760f6a9f6cf8829f6b5bc52f6418703f61649e1f615496af6019973f5ece40cf52ebca3f524d273f4fbad49f43ebc84f421cbc3f3c7c120f38a0ecff35752b0f30425ecf2d37255f2ab5983f2962ebaf27dee33f1dfc445f1deac57f15d8e07f0d41a31efb9afc6efa703a7efa31478ef0690bfef0000a9ee108515ee066d8fedff4ae2edf3b601ed5e15c5ed36436aed2e695fed14e65eecf662d8ec9c2465ec9aa4e8
  | 6, 16 => 0xff7df0b5ff6a265dff49e5b7ff3a2dc7ff2ee50eff0ece98ff0d80a2fe70fa14fe6faf54fe2c1ca4fdf4a2a0fdaefc54fd977f69fd93ab53fd03f230fca0da56fc802b7dfc697111fc02cecffb964055fb6b201b
  | 7, 0 => 0x1780280516ed244d169ad4dc168319a41658ec5615303b8814c25be7147be17a14445611141f8fdd140ddc3213ec0a3313b478a2134220d912766fe611f546a611c9fc59108cbea2107ac064106602d20f88aeee0edcd7070ed48efb0ecd7e060eccb7400de1f81f0dd0f89d0db6ae630db3a33c0d7a66490d359d660c11c00d0b8bbf6b0b5d6d290ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806e4120e06d33f7406c8af810670b57b0544cdf60499b2c1046cf47e0451cc9a043aed2d0402104d03a5f4b30306fda902fbbdeb02f5fddb02cb099502c7e1c60296fcee01dd076b01c0cf2f00f26ece007bfa2a
  | 7, 1 => 0x2d6782ad2cfda1512ceb381e2cc710002c9d909e2b5379482ad2a9b42aa950482aa4095a2a36041229f7564d292e66d928f2496d28a5bcb42880e0ed280c081527ded55727c93ad126f479f926c74c0626b609292572009524f1d90e24c4815c24bad1af242a74e0241a19e722f2b39022d42c94225227cd2232fccd21f40ce0216845b4213fea01212bd53220bd10b42039fdd7201138cd1f601c511ed943511eb180c41dad523a1d0c61251c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1b22957d1ae554351a93f4c61a28899f19e4b47719c2d80519b15e681983ef5b196939d2196926bf194d07b418b98c20189246be17c2485d
  | 7, 2 => 0x42a809fe4298d5fc417604ab409f8ab4408d44064027bccd3fe16c1f3fd89f2f3ef2c9303ecde4943eca17bc3e51fe3b3d99f5103d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b41294f3aefec363a9cdd1a3a36cad53a2919be395780d438f32a203889bf72386dc67538495668381d549c376a4f6935db239335958136358f846f35895b04356e0b5e34d1c21a34bd92e333ac49493387c5c4335a9b0e33513a60333c765832b9d019325683a631c32ec331b30d7c31701ec5315f0dca313507a630c2219f30b17a1b30a94148300c253e2ffd69612ff00c9c2f57be142f1086872ee5f83b2ee1b400
  | 7, 3 => 0x56713ef9560409b255fdc57d55a96084555e780a54f23f9c54bb116253e4bf65538ed0be537f76e65310cae852bef5e252b2351452652dd55264f3015223ea5a51f4736e5169512f5164663951529dc450c1bb7d509f8ca3509cfade50429db55015e3964f85907a4f2308104f1c75a54eb1e7524def43ed4d2f3c8a4d2885244cd3f7294cccf8674cae6cf64c8d80f44c8364a34c50a0f34c1021324c034b734c02950f4b0d46544ae5bac349d837ae48be36e948a30f4847f7376147e5621747c09368479da6ee477294e646f3f1d646e757da46cd9c504621c46945db640945d1eda14541e848452bb7f64514c0b444aae86243e02b9843cfd0224323f83b
  | 7, 4 => 0x6d7263e76d5d4dc16cb455396c96dad26c33a3606bf88c416afb3f026ad542766a75398c6a498d1169da458569904ec969415288690b0d3968f8c50e686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6640f86d6608c413655e0be164bb1a686482b4d9644d15206448c29f6438425e63ff7f4763d8096f6271ccbe626c61f962615f4b62125aeb61b3740a61356e3460c081b7608a602b606aaea56014a9d06013f4555fecffb25faaa4325ee65ec95ed2ab605e199a5c5df820a75d3edab75d017f515cfc81f05b8b47325b1760205ad310425ac80da45a910ab55a0f56b158bcfd2357c46348571cea83571071d556c7b294
  | 7, 5 => 0x8507f4ca84fccbd184d2c175842625b584135e9584013fe783f3378c83b31a7d83490ab08302b3d682843189824f20f6824ebd7681f06d1281c3b156812fe8bb8128f3f380cb920780b18522809d616c8077f719804dee4d7f2d59fd7f087fb57dd7bdf57db3707d7db0481d7c3a52057b7c8fb07b3302f57ac3e1087a98c0657a9238007a5ac63379ff8fe979fc07f6795af538794886ac78e4f5a278ba6f2e77e48d2577cbd182776a85b4773a3b4c770282c076b0ffbe76abcfae768e6365764d3db575a33707739f2b397278be2071e3fb2171cfbe3471cfa26f71cce639711403f87111845170f150466f36b6b86ee55b736ee525036e13b8366d7b8cdc
  | 7, 6 => 0x9bca85189b4c7f429b0e75849b0132a19a7f96a99a385a6c9a31aaa699fd434d99d4553f9972845b9941b91698fd6fd7988b180e97e4107297942172966e67f095feb81b956af0e4955b050b95546bd09549597394ea215094dbd1b494acc9529492ddb29437159c941af69193d86ffd935864a69353153f90dec3a290c0e84590943691906c6bd9902d5b0c8f8b65ae8f0950aa8ef463db8ed4acb68e6a85208d8425078cac4f718c0b847c8b9a7c8c8b974f2d8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f86088ad1ada889ee77a8863d05b878389bf87263362861a5c8185db428985b3ccb1859d96c6857f3777855ede98852f6aa2
  | 7, 7 => 0xb1295a81b0bd8805b0b62913b0b06ff8b084e60eb03b1c5fb0049811af99e6ccaf359018af0a244eaeaf7316ae96a897ae08364cadf62d26adcd7c31ad7136f2acd99b96abd3209dabb1a6e8aba7945faabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca85bc329a7de7870a77db8c7a6bea662a64e8b36a5ef21d7a5dd0329a5d0888ea5cfa42ba5c07eeda54349f0a42a80b8a4234630a3ac4ce7a37ea8d1a32c9765a304b735a258df4ea1f4e361a10a5eb9a0c6aa12a039bc45a022680c9ee8d9bc9e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c535d309c31e4e49c26fc249c0a3ca09bea8a5f
  | 7, 8 => 0xc8e27018c8a2587dc8357a45c82a4e78c7abb727c77e7691c724aea6c68acfd0c66c1ee5c5ca4838c58557c3c5825014c4cca2acc3753fb4c3254894c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc060a091c02871dec026c9e4bf75efa6bf42ed9bbed51344bebd2cbbbead66f1be769f18be620e8cbdbc8780bd15572dbc1d1430bb70a784bb5f66ffbb25780fbaf2a1aebab4727aba47a138ba11faf3b9653685b8db3bf4b8b93da7b7f96484b7c62c7eb7794bf6b749d50ab65b2236b6498d71b5e0fc76b5c668b8b5111350b49043bcb4659c05b413c523b40c0b47b40748eeb401a675b34b2de9b24f2404b19e29acb1838f47b158ad0fb14a7c74
  | 7, 9 => 0xddb2f137ddaadc85dd44ebefdd09d483dcf66048dccedae9dc851221dc06615adb7c6105db3264eddb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da5a94e6da067d68d99d6794d982c8fbd8fc9c9fd80e38fad7fdd228d7c3a15ed7b2eb4bd64ef1c4d6363344d5f72ec6d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed15e3226d11892ced111535ad0c9d227d0bc3a17d0774f61d0657b73d03a22d3cff609b7cf352890cedaf033ce8e225cce16f6e3cdef810bcdef7705cd52d7cdcc3c097fcc39a4bbcbd6d1cbcbcb9f73cbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6
  | 7, 10 => 0xf542c7dcf46969daf3caa704f3c7c120f38a0ecff3498f0ef2feec90f2c3d571f1dccc71f04782b3ef2e9b0feeca28f2ee82c328ee18b783ee12c54dedacebaced98e6d4ed95a377ed6973f8ed5a8c58ed36436aece046c1ec7b5624ec663512ec4ae460ec01c0ebebf3dd49ebed4b1aeb5f51f7eb406b8feace13c6eac36ef1eab44034ea7e1bbfea5d0618e9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e8dba282e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e3963e6de27a972be2760958e1f09bdde1edd638e183f5d5e173acfee0637ff5e010dfbadf1c1212df1b03fddea4ce9ede53bb01
  | 7, 11 => 0xffb3f673ff123350ff0a3806fee73185fee14d72febb539efdf4a2a0fda9c5a0fd76da79fce97b37fcd4c3e5fc68aba3fc4e4806fb6d2ecffb34fe8ffab21684faa3a2ccfa359d84f9a8b337f99e9bb1f92dd199f8f9194ef8ec2452f8a2bf0bf85d4df5f8037aa5f75ba0adf687dafdf61649e1f56a71fa
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa5d0888ea4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 0, 1 => 0x8888888888888888000000000000000000000000000000000000000000000000e8e8e8e8c0c0c0c0000000000000000000000000000000000000000000000000e8e8e8e8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0
  | 0, 2 => 0xaa88aa88aa88aa88000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000cc88cc00cc88cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 3 => 0xc8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | 0, 4 => 0xff0000ffff0000ff000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000fff0fff0ccc0ccc00000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000f800f800f800f800
  | 0, 5 => 0xffffff00cccccc00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aaaa8800aaaa880000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000aaaaaaaa888888880000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 0, 6 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000001313131333333333000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a
  | 0, 7 => 0xff00ff00cc00cc00000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000f0a0f000f0a0f000
  | 0, 8 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffffffffc8c8c8c8000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a00000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f
  | 0, 9 => 0xf8f8f8f800000000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aaaaaa00aaaa880000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 0, 10 => 0xf8f80000f8f80000000000000000000000000000000000000000000000000000fafa0000fafa00000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff0000ffcc0000
  | 0, 11 => 0xffaaffaa00000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000fafafafac8c8c8c8
  | 0, 12 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000fcfcfcfccccccccc0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f
  | 0, 13 => 0xf00ff00ff00ff00f000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0c0c0c0000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000aaaaaaaa55555555
  | 0, 14 => 0x55aa55aa55aa55aa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffaaaaaaff0000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000fcf0fcf0cc00cc000000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ff00ff00ff00cc00
  | 0, 15 => 0xeeaacc00eeaacc00000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000005555555577777777000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000f0f0f0f0f000c000000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000ffaaffaacc88cc88
  | 1, 0 => 0xf0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffaaff00aaaa0000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000aaaaaaaaaa8888880000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000a8a80000a8a80000
  | 1, 1 => 0xffffffff55555555000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f05050505000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 1, 2 => 0x555555ff555555ff000000000000000000000000000000000000000000000000f0a0f0a0f000f000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd
  | 1, 3 => 0xf0f0f0fffffffff000000000000000000000000000000000000000000000000fffff0f00000000000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffffff00cc00000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 1, 4 => 0xffffffffcc00cc00000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000003030303000000000000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000000a0a0a0a0
  | 1, 5 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ffffffffffcccccc000000000000000000000000000000000000000000000000ffff5050ffff5050000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000ffff5500ffff5500
  | 1, 6 => 0xff00ee00ff00ee00000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaa0000000000000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffaaff0000000000000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000555500005555
  | 1, 7 => 0xccccccffccccccff000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000ffffffff111111110000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000fafafafa
  | 1, 8 => 0xf0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000ffffffff0000cccc
  | 1, 9 => 0x303030333333333000000000000000000000000000000000000000000000000fff0fff0fff0fff00000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000aaffaaff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00
  | 1, 10 => 0xaaaaaaaaaa000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f000000000000000000000000000000000000000000000000afafafaf0000000000000000000000000000000000000000000000000000000032323232323232320000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa000000000000000000000000000000000000000000000000ff00ff0000000000
  | 1, 11 => 0x55005500550055000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000afafafaf0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00550055
  | 1, 12 => 0x50505050505050500000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | 1, 13 => 0xf0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000ffff0f00ffff0f0000000000000000000000000000000000000000000000000000000000303030300000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 1, 14 => 0x5555550055555500000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000ffffffff88888888
  | 1, 15 => 0xffffffff03030303000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ffffffffcfcfcfcf000000000000000000000000000000000000000000000000f0f0f000f000f000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000000033ff000033ff0000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 2, 0 => 0xf0f0f000000000000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000ffaaff00ffaaff000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000eeaaeeaacc00cc00
  | 2, 1 => 0xf0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ffffffff0a0a0a0a000000000000000000000000000000000000000000000000ffff1111ffff11110000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f
  | 2, 2 => 0x55ff55ff55ff55ff00000000000000000000000000000000000000000000000088888888aaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fff0f0f0ff000000
  | 2, 3 => 0xffffffffdddddddd000000000000000000000000000000000000000000000000ffffffff5f5f5f5f000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffff00ffffcc00000000000000000000000000000000000000000000000000ffffffff0f0f0000000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000fffcfffccccccccc
  | 2, 4 => 0xaaaa8888aaaa88880000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffffffff000f000f000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000aaff0000aaff0000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000f5f5f5f555555555
  | 2, 5 => 0xf0f00000f0f000000000000000000000000000000000000000000000000f0f0f0f080808080000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000a0a0a0a080808080000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f000000000000000000000000000000000000000000000000000000000fcfcfcfc
  | 2, 6 => 0xffffffff00000f0f0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff0000000000000000000000000000000000000000000000000f0f0f0f0fff0fff000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000f0fff0ff000000000000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f
  | 2, 7 => 0xf0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000ff00ff00fa00fa0000000000000000000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000000007777777700000000000000000000000000000000000000000000000000000000fffff0f0
  | 2, 8 => 0xffffff00ff00ff0000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ffff00ffffff00ff00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fcfcf0f0cccc000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f5f5f5f500000000
  | 2, 9 => 0xff00fc00ff00fc00000000000000000000000000000000000000000000000000aaaaaaaaaa00aa000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000ccccccccfcfcfcfc0000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 2, 10 => 0x2222222200000000000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0
  | 2, 11 => 0xffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000033333300333333000000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000fafaf0f00000000000000000000000000000000000000000000000000000000003ff03ff03ff03ff
  | 2, 12 => 0x4444444444444444000000000000000000000000000000000000000000000000ffff5555ffff0000000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000afaf0000afaf0000000000000000000000000000000000000000000000000000f8f8f8f8888888880000000000000000000000000000000000000000000000000000000022222222
  | 2, 13 => 0xfc00fc00fc00fc000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000dddddddddddddddd
  | 2, 14 => 0xccddccddccddccdd000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000f0a0f0a000000000000000000000000000000000000000000000000000000000ffffffff444444440000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000cccccccceeeeeeee0000000000000000000000000000000000000000000000000f0f0fff0f0f0fff
  | 2, 15 => 0xf0fcf0fcf0fcf0fc0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000001111111133333333000000000000000000000000000000000000000000000000000000003333ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0c000c000000000000000000000000000000000000000000000000000fffffcfccccccccc
  | 3, 0 => 0x111111111111111100000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000aaaaaaaaaaaa000000000000000000000000000000000000000000000000000050505050f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff0000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1
  | 3, 1 => 0xfffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000ff00f000ff00f0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0
  | 3, 2 => 0xffffc0c0ffffc0c00000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffff0f0ffff00000000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fafafafaaaaaaaaa
  | 3, 3 => 0xfffffffff0f00000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffccffcccccccccc0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffccff00ffccff00
  | 3, 4 => 0xff00ff00000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000ff000000ff00
  | 3, 5 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa
  | 3, 6 => 0xfffffffffff0fff0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a00000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffffffffffffaaaa
  | 3, 7 => 0xa000a000a000a000000000000000000000000000000000000000000000000000fffcfffcfffcfffc00000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ffffffffaa00aa0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa
  | 3, 8 => 0xffccccccffcccccc000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | 3, 9 => 0xfcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000eeeecccceeeecccc00000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 3, 10 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x300c1c0740300c1a0c40300c1607403028120440300c100740300c0a0440180802004
  | 5, 0, 0 => 0x30903c1d0928580c030e88d42c030d81c44a060184c0a1250300c14210228580c200e81d4060a0f84000a1c0f074001450300c381b03a81806020084942c030506824a160300c321250302830100ba85814150005140c030984822a0605024200f5
  | 5, 0, 1 => 0x300c141303a81806370e8d942c03028001ea16018d40a0f50300c14121a28580c330e81d464031887424a030e8c000115178b8141d09280c141d080b540c0a0984858a03050ac002a503028520907a8584a1e0e8a142c270507424a26018943a125
  | 5, 0, 2 => 0xb0288c1d002914060a0e8ad488060187c18a160187c000c50b10c841d0a28580c030d90540c032007424a061f8283a3e50300c3e0c1ea80c3a2b0004542c3c0507450a0601828020750b0b8761d142858063a0d81d42c06050e424a161c07400145
  | 5, 0, 3 => 0xb0286a0907a9407e0a0e8494060a0e80008a06018143a2b50313c401d0928283a2b000b142c3a2706c24a160306c0e2c50300c144d15a818061b0801d42c060187498a1621828961450b00c141d252818061b0392542c250f12024a160f07400475
  | 5, 0, 4 => 0x302896100a2818061c0283d4060a0e96c00a06019683e0c50300c0a5907a81806580e83142c571007424a1605060001750b158661d0628580c030795542c2e1d92024a0601828265450b00c141d29a85814090003d40c032902024a061f9443a125
  | 5, 0, 5 => 0x30fcc61d092818061c0f8314c4030507424a06019840a12501828020007a80c14130900140c030f04c24a031d0dc3a1250b018061f302858060507889406020e84000a062f828961452f00c6e1d0929745c0a2404940c032902c24a1603074245c5
  | 5, 0, 6 => 0x300cd81b03a858066b0e84940c033504c18a06348dc3a1250300c6e4d092818381e0e8a140c610f06024a1603138360750b00c3e0c112818060a0e9a14660a0e84000a06050243a2b5338703c1d092998060a0e8ad4ca030507400a06320283a2b5
  | 5, 0, 7 => 0x300cf41d092818f20a0e84940c780507428a16030283a7753b1d4141d0928580c03051d140c730f07424a06100703a125018283a2b3928c8060a0e9c5464700507424a16031bc3a1253700cc61d092818066d0e84942c060187c0ea161702890285
  | 5, 0, 8 => 0xb00c3607402858147f0e8514060a1a87456a160300cfc0c5030703c48092858661d0003142c060283c58a0601814200f50b018141d3ea80c141d001f140c030d81cf6a160186c000750300c0a0f24a81806370e81d40c610502424a030507460005
  | 5, 0, 9 => 0x31386e1d092a190a0a0e84942c032b07c18a160512c001450b018844b0a2818060a42049506030507450a160307c182c50300c141d412818061f0803142c061987c18a030504c242250300c3e0c24a8580c030620542c420e80028a030507456005
  | 5, 0, 10 => 0x16030240a0f54400c141d252a200c030f83140c034387456a06018a40a0f5
  | 6, 0, 0 => 0x300c140b0e84982c0601829201264780c141d0900182c0305084000f60b018d41d060b182c03050846a0f603238061d0904580c0335074200c6018283a12002358060a0e848562260300c148c0e95180c0305048548b60b018d4330e83180c03050740e7b64500c381d0908980c890e0783a126
  | 6, 0, 1 => 0xb0189c0a0e95182c03351583a0c60b01806630e9519140601870242a603028381d2a0b182c032906c242260b00c3a000a04582c0601a583a1260b254061d0925182c93018283a126031b09c0a0e84980c0330828242a60b1d85c0a0e95182c9205074282260b018060a0ea458061c0e84800116
  | 6, 0, 2 => 0x47818060a0e84980c0305074248d62180c141c0e84982c03050740e8060b1b8060a0e95182c0649028282a6018e8141c0e84982c06018283a07601828381d092618060a14874240060300c141d1583182c06018283a9760b01806510e8498060a148d43a126018283a541112580c0305048562a6
  | 6, 0, 3 => 0x430187e0a0e84982c0605074249d60300c3a121804593806018283a1264401806870e84980c034d8283a1260b0283a541608980c03360283a54644018066a0e8318060a0e840a82260300c14541512580c030e074241160b10c060a0e85182c0601a683a126030283a124c8b182c0305074e4546
  | 6, 0, 4 => 0xb018061d0915582c03090005411644018060a0e9c59060605074242c60b2a0060a0e95191006380283a1260b028121d0900194e0305074242260b01806a60929594816018283a2860300c14121528d82c0a1a8243a1260b019441d0928580c030507424a060300c3a124f84593c030507424226
  | 6, 0, 5 => 0xb0181454150b191e06018283a1060b00c141d002c191006018283a3660b00d5e0a0e80180c0a1b874242c657018060a0e84982c0305074004760300c14102a0a982cad018283a126522b0061d0904592603050703a546032ac141c0c04980c03050742017655018141d090b180c03090a952116
  | 6, 0, 6 => 0xb018c80a0e84982c0601814240f65a018141d090b180c5a05074242c60b00c14252404982c030e848222260300c041c0e84982c06290cc3a1265980c141d0900193c0601828242a6032c8060a0e8498ec060e0783a12658818060a0e84982c06018289028603168660a0e84980c03050043a546
  | 6, 0, 7 => 0x18283a000a1258065a2b0283a1260b01814090e84991e06018283abc60b019760a0e8499100305074a82260300c14ba092e582c4301828242a60300c3a1208a2d80c030507424b860b0196e0a0e84982c031d028242a64401814b6090b180c030507450b560b00c14121526182c030507450006
  | 6, 0, 8 => 0xb00ca43a0d84980c030e848561160b01814c20e84982c0301074242260300c14c10e84980ca20e074242c603238141d090b180c03029643a1266000c141d0908980c0330874241160b01806121504582c7617028901260b018060a5f84982cab05060242260b00c141d092f997a06018283a126
  | 6, 0, 9 => 0xb019241d0a04582c9301828a82a60b0283a000a0b198c0601874241160300c38050e8498060a0e840001460300ca40a0084982c4e05074240060b018060a0e8a182cc501b10241160b00cc61d090018141c0e848002c644018060a2a0a980c1c0f074242c60b248860a0e85182c0601b0c3a126
  | 6, 0, 10 => 0x30cc141c0e84982c0601828905460b018061f0903182c030507424ca60b01806020e83180c030e950224960b00c141d15801948060198c3a1266480c141d0808980c03052303a1260b019900a0e84980c03050747a5460b01806c70e84991e0305074a8226431b8060a0e84980c030e0ec3a126
  | 6, 0, 11 => 0xb0189c0a0e84980c78018283a1260b01806630e84980c0305074a8a960b00c141d0015182c03028742422603028381d090b182c03050d43a5460b01806420e95191e0601828a82a6660187e0a0e84980c03050843a2b6019b0141d0900180c03360783a1260182824001512580c0a0eb2c242c6
  | 6, 0, 12 => 0xb0183c1d0911d8060a09040002a64400c141d0005193c0601874241160300c141d0933d82c06051183a126030703c1d0c04982c060e950222c6033383c1d0912580c0a0e8493e2c60300c3a102a0458060a0e84844496019a8141d080019920601828202a60b00c761d0908982c030507424cd6
  | 6, 0, 13 => 0xb00c741d090459aa0605074242c60b0180605090a980c030507424d460300c3ad309045948ac05074242c60b018060a0934982c030e8482298653818061d0904580c030507424d1603028242a548b18060a00874240060b0282400150b182c0a0e860001460300da0630e84980656050703a126
  | 6, 0, 14 => 0xb018060a0eb6982c0a0f074001460b0283a121608980c030eb6424116033383c1d090418060a0e848202260300c14121512582c4301874241166c018060a0e84982c06018ec242a60b018060a0d81d80c0305074560060b0cc141d0908980c030507424d76018283812150899ac030507424226
  | 6, 0, 15 => 0x4980c141c0e84982c06018283e5466280c14c40912582c0619828242a60b018141d70b8182c060507428df60300c14130e849800160300c0a0f50b2a0060a0e8498be0305074242265a00c3a120888980c0a0e848588b60b019bc1d0937580c03052e83a5466e018141d0936d82c06018283a546
  | 6, 1, 0 => 0x45018381d090b182c9301874a81160b01956180904580c0305074a8b960300ca41b0912582c0601b903a12671818061c0e84980c6105074242c643340141d0908980c03050043a1260b0181412150b19100601874a81160b018060a0eb8980c9205074284960300c1412080a982c060182896546
  | 6, 1, 1 => 0x63018141d090b18ba0305074242260b31414c4090b180c030507424ea60b00c141d093a580c031b8943a1260b00cac0a090a998a030531024106030283a12158b182c0601ba03ae760b24c060a0eb9980c5f01828242a65a01806121504580c03050703a07601b94141c0e8499100305048002a6
  | 6, 1, 2 => 0x300c141d090118061d09000224960b018a41b090b182c0601bbc3a1260300ca41b090419dc06018283a126018283a12000f591006670783a1260300c3c1d090f590c0668028242a60300c141c1083d9100305074242260b019da0a0e84980c9205074201460300c14ec0e84982ceb018283a126
  | 6, 1, 3 => 0xb00c141d0388982c03210742400664818061d080458ba0601828242a60b00c147f0e8499e806018283a1260b01814090903d82c06798783a126030283a541612582c03051202400603248be0a0e85182c0601bc83a1260300c141d093c591e0601874a81167800c141d0908980c031b874240c6
  | 6, 1, 4 => 0x4780c141d0908982c03050841e2260b0742400088b182c060187424f960187424100004582c9301828242a6018283a1211235800160300c3e0c57c00c38250e8498063a0507424496018283a124c12582c06018283af760b01804200e8498060a0e84800a960300c14f60e84982cf5018283a006
  | 6, 1, 5 => 0xb018064d0d84994e0605074242c6018283a12082619fa0601874241160b01806fc0e84991006490283a1460b01814fb0c04993c0605074242c60300c3a120892582c06018280e2a60b00c141d093e980c030507532546018703a120888982c060506024176030283a102a0b1886030507424496
  | 6, 1, 6 => 0x7f818060a0e8498ce03050703a12641818060a0e95180c03308284212601828521d0908982c06019083a126419d8060a0e84988603050742410647818060a090a980c0a0e0243a1260b3f806250e84982c3a05074242c63300c141c0e84980c0305048548d60b0283a12162618063a0507424106
  | 6, 1, 7 => 0xb410141d0005182c060e848222c60300c14370e95182c0305074250360300c3a12080459260305074a8496032ac14180912595406018283a5460b018061b094098060a5d074240060b018661d09045a02aa018283a0060300c3812150459ac0601874241160300c15000e84982c4305074242c6
  | 6, 1, 8 => 0x300c1429090a980c0335074183d65a018060a0e95180c0330828301264400c3a120004580c032d0283a5460300c041d0912580cd0050742506644178060a0e84980c0305074245b60b0b8141d0941582c030512c240060b00c141f0900182c0601948360760b0180642258498be43018283a126
  | 6, 1, 9 => 0x43019a01d0904582c9305074a82c64980c141d0815180cab05060241060b028121d0908982d0a018283a1260b00cac1d0904582c06018742509644018141d2a0b18060a0e84800b960b3e00625090a991006018296c5460300c141d0942180c031dc1c3a1260317c061d0904580c03050703a286
  | 6, 1, 10 => 0xb0181409090a98ba0601874241160b198060a090a98ec2e050703a1260b018070e0e84982c0605434250c60b01a080a0e85180c8e018283a5464410c060a0e84982c0601074242c60b00cd41d0003180c03010742410685818061d09045910031d0283a1264400c141d0926182c03090a822226
  | 6, 1, 11 => 0xb24c061d0904580c030507424b968881806370e84982c031d0283a07603440060a0e84980c03028742449647818141d2a0b182c0601c3c3a12603138141c0e84982c03170283a2860300cc61c0e8498141d090005849601828381d001519100601874241160300c381e0e95182c030507450226
  | 6, 1, 12 => 0x18283a12002658060a0e07424726050742410000b182c06019a83a0c64424c060a0e95182c0601828502a60b018061d0384582c0305074242d60b450060a0e849a2606018283a1260300c381d0944980c0305004240f664818141d080b191045018283a1260300c761d091259e0060187424116
  | 6, 1, 13 => 0xb018e00a0e84982c06019a83e0c60b00cc61d0908982c061d874242c68080c141c0e80191e0601874241160b0180621078458ca06018283a1260300c761d090418141c0e848582260b00c141d0a1c982c0602874242c6030cc141d0912580c030e848228d60300c0a1d0904182c0601a1c3a126
  | 6, 1, 14 => 0xb018060a0e8d99111c018283a1268d818061d0904580c0305074a89f60b01a340a0e84982c06018283b19603460060a0e84982c0305074011760300c141d0945982c06018283a716030283a121612580c0305074251560300c141c0e95180c03398283a1260b138141d090899f09e018943a126
  | 6, 1, 15 => 0xb01806020e81d8065605074244966b018141d090b180c031b8783a126030cc141d0904182c03050740017690818060a0e95182c0a0eb84002c60b018060a0e9059540305074240060300e400a0e95191006018283a3e60b1d85c0a090a9a3e06018283a5468f018060a0e849a3a06018283a126
  | 6, 2, 0 => 0x19b0141d090898065a050742400644018060a268498060a090a844496030283a12080b1948ac018283a5460b0189c0a090a980c0314874241160b0180663090a982c0601c883a0c60300c1454152a591e93018283a5460b00c14002a0a982c030505424006030283812150b18060a1b87424006
  | 6, 2, 1 => 0x92818060a0e8498ba06018ec3a1264401806050e84980c5f05074242c65a0183a12088b182c06920283a1460b24c060a0e80182c6e01828242a60b158660a0e84982c06670783a546440283a12000b182c0305074a82260b0283b23090b191003052d82400644018d20a0e849968030507424006
  | 6, 2, 2 => 0xb018121d090458060a00874242260b028242a1608982c0629138361260300c141d9484982c6601874241160300cd80a090a98060a09040542260300c141d094a180c0305074212760b018060a0949980c0305074a88b60b158141d090b182c0305048e42a644018063b0e849806560507424106
  | 6, 2, 3 => 0xb4b4060a0e84991006198283a126018703c1d0900191406018703a5460300cb00a0e84982c0696028301260300c141d094ad80c03308283a5460b018060a2a0a991c0305074240060b19c061d0904580c8e018783a1260300c14370e84982d0101828002a60b01a540a0e849926030507424496
  | 6, 2, 4 => 0x300d2c1d0904182c06018745011663018060a0e9519260305074241060300cb40a0f84982cc501829885460300c1401090a982c0312874252f60b01806210283d80c03054b83a12644018141d090b191006018c43a1260300c141d159518ba0605074242c60300c141d0392596806018283a126
  | 6, 2, 5 => 0x300c141c2404982cc5018283a2860b018060a0ecd580c0305074200764400cac0a0e8498000601828261250b018061d094d182c0601948365460b01a661e0e84980d3205074242c678018141d090b180c03050841e4960b00c141d094c580c03291b0361260b0183c1d094c182c9305074242c6
  | 6, 2, 6 => 0xb0181421078b180c03351683a0c60300c14210803d8060a0e07424006030283a121623580c030e0783a1260182838350e84980c0305074253860300c38420e84982c3a270283a1269b818060a0e84980c03148143a1264400c14121508980c03510703a1260b018061d094d982c06050740e2c6
  | 6, 2, 7 => 0x18283a121e88982c030e800a811617818060a0e84982c76128783a1260b01a760a0e84980c1c0e848222c6018283a120027d80c030f074249f60300c141d094e980c0305074253960b00c141d0005199266018283a1067c00c4a1d0912580c75018283a1260b1d85c1d0904591e0605074242c6
  | 6, 2, 8 => 0x3028521d090b182c6e018742411653818060a0e95182c06048143a126019b0740a0e84982c0305120242264424c060a0e84993c06018283a546018282400152a58061d09044444964501806370e849a7c06018283a1260b018141d094f582c0627074241165600c141d094f182c06490283b176
  | 6, 2, 9 => 0xb10c060a0e9518ce03050742449644018060a0e81d82cce0f074240064401806510e84982c030e848e41160300c14121e8a98060a0e8495222603028121d0912582cf812874242c60b00c740a0e9518cc0305074244960b00c841d090899f00312874241060b00c141d2a26191050018283a126
  | 6, 2, 10 => 0x300e800a0e95180c0305070961260b018066a0e98180c03900283a1260300c141c0f849a3e06018283a1260b018060a0283d82c0601874a81160b018073f0e84982d010187400116018283a120022d80c0305074243060b07424111608980c0336074241160187424100888980c03090a822496
  | 6, 2, 11 => 0x300e860a0e84982c0605074254260300c141d1412580661050742400603028121d0904199206018283a2b60300cc21e0e84982c6605074242c647a4c060a0e84982c0305048002a60b018063b0e8a180c030e07424dd60300c141d095058cc0305074241060b00c1435090a982c0601908242a6
  | 6, 2, 12 => 0x300c381d0952982c85018283a1260b01815490e85182c0655828305460b01a901e0e8498060a0e848560065251c060a0e84980c0300874241160b018242a088b182c0605074254660300c241015045914030e074240060b19c141d090b182d4505074254460b018061b0901d8ce030507424106
  | 6, 2, 13 => 0xb00c141f0908980c0305074202860b00c15220e80182c06018083a5460300c141d0922d82c9205074001460300c141d0853580c03350703a0c60300ca4370e84982c0305074254c6443e006250e84982c06491083a1460300c154b0e84980c0305074247c601829741d0908982c06670783a126
  | 6, 2, 14 => 0x44018c80a0e849aa832018283a1260b01aa60a0ed49aa206018283a5460b018661d09031910030e848222260300c39500e84982c06a78283a1263b0b8141d0912582ceb01874241160b00ca41b0900182c030512c242260b018141d140b182c03050769c0060b00c701d0900182c76170ec3a126
  | 6, 2, 15 => 0x300c14211483d96806018703a1260b018841d0905180c0305074242b64401814090e84991066018283a1260b1d8780a0e84980c4e05074244960300c14ba090a980c03308283a1260300cc61d091258060a0e84844b960b558060a0e8498060a0e800a84960b1daaa0a0e8499dc060187424116
  | 6, 3, 0 => 0x1d64141d0900182c06018e03a1260b018c61d090b180c4e05074241060b0283a002a0b180c0331874241060300c1412152e582c06490283a146018283a12391258060a0e840005460b018141d0956182c0335074182260b018060a0f8319100601848541163b0b8141d0904180c030504855576
  | 6, 3, 1 => 0xb018061daed7182c67050783a1260300c141d2a12591006018283a2865380c141d09001a020305074004960b018063b0e95180c030e8487a1160b018060a0956d8ba06018283a28605074242c111258060a0e074a82260b018060a0ed6982c06018143a5460300c14130903193c030507424006
  | 6, 3, 2 => 0x43019a0630e84982c0667074254a60b0283a12390b18060a0e848207260300ec20a0e84980c0305074256060b01814210483d82c0601920241160b1b8141d090b182c43019083a1260b57c060a0e95182c06019a8182a60b019121e0e849abc06018283a1260b00c741e0e84982c064902896146
  | 6, 3, 3 => 0xb018141e0e8a1a02030507420006018283a124c88982c030ed88241160300c3a125484580c6c05074242c60b00c3a12000458141d09040582260b018660a0e95180c0a090a8584960300c141c2a0a982c06019a83a0766b018060a0e95182c031a874241164400c141d1580184c06018283a126
  | 6, 3, 4 => 0x5a018061d2a04591006270283a1264401806630e84982d65018283a1260b01ac81e0e8499100305074005460302852090e84982c060512c24146441d85c0a0e84982c06018283b6360300c044f0e84982c0605074a82c60300c141d081518ec5d170283a1260b00c141d0054982d0105074002c6
  | 6, 3, 5 => 0x18286e1d0908990c06680283a546000580c030d81d40c0305075b2126b5018061d0904595403050742422603028021d090b180c03b48703a1260300c14124c8a982c032b0283a5460b018060ab459d80c0a09040542c60b2ac14180900182d66018283a5460b00c141d0926180c5f018283a546
  | 6, 3, 6 => 0x4400c14b6090899060601828242a65a00c141d0908982c43018289612601968141d0908980c035d074241160b01ad81d090459100305074247260b0189c0a0e81d8000305074560054301aaa0a0e84982c0601874241160b00c041d090019106e018283a1260b00c14541508980c0305074256b6
  | 6, 3, 7 => 0x78018060a0e95182c93018283a5466480c141d0800182c0605074256f60300c1437090a991006018283a5460b018064b090458060a0e0740014655018060a090a991101018283a0060b018061f0904591e0305074005462e818060a0e9519100a0e848582260b5b8141d090b1ada06018283a2b6
  | 6, 3, 8 => 0xb00c6a050e84980c030512024496033391c1e0e8499100605048542c60b018063b2404991c0305074242260b018400a0e84980c03360283a0760b018061d095cd82c0605060257260b00c04570e8499680601828242a60300c15710e84980c032d028242a60b018061d095c180c030e84822b96
  | 6, 3, 9 => 0x30283a121e8b191e06018283a5460b018060abb84980c0305074257660b470060a0e8498060a0e848004960300c85750e84980c0305074a88d6ba018060a0e95180c24018283a126018286a1d0912582c031d874240060300c841d09125aa206018283a126018703c1d0908982c030287424006
  | 6, 3, 10 => 0x300c841d0904180c03055e43a126bc018060a0e84982c3305074240060b00c14250e8a18060a0e048002a60b018060a2683d80c0330828361260300c381e090a99ac0305074240060b0181448090b180c03051202410603238060a090a980c1d09044584960300c381d2a04582c06018283a3e6
  | 6, 3, 11 => 0x1828381d0908982cf8018943a5460b01806050e84982c0305310257b60300c397a0e84980c03050a43a546030283a12548b182c0a0e848002c60b00c14000a0a98060a0e848200060b0286a1d090b182c0601c903a0c6018283a100003d82c0621074242c60b018d20a0e8498060a1a87424106
  | 6, 3, 12 => 0x300c141d095f582c030e950222267e818060a0e8498060a0e8493e2260b1d85c0a0e8a18be0305074240065a00c3a120004580c0305074257c658818060a0e95180c03050203a1260b018063b0e84980c030e849321160317c06420e84980cce0e0783a1260b2b4060a0e95180c1d09040222c6
  | 6, 3, 13 => 0x55018061d0904582c06050243a5462e818060a2404982c66018283a5460b018660a0e84980c0305070242a641818061d0904582c0601874258160b00c141d7080182c0601e003a1260300c144b091258060a090a9522260300c141f0912590cd005074240060b01afe1d090b182c0601874257e6
  | 6, 3, 14 => 0x300cb41d09045910030507424006030703c1d0905191003050d43a1264401806420e84982c06198283e1262e80c141d0900182cce0f0742422603029741d090b182c0601950541160300c6e1d0904582c0605074242c60300c14121527d82c67018283a5460b01806310e84982c0601e083a126
  | 6, 3, 15 => 0x7800c141d0900180c92050703a1464401806b60904580c0335074184960300c141d0961582c060512c242c6522b0060a090a99580305074258460300c141d0960d8060a0e848448b60300c144b0904182c060507c242c65a018061d0904580c0305074561466280c141c6204980c030507c24106
  | 6, 4, 0 => 0xb018061e0e81d80c0305074258b601984141d0908982c0667078242a60317c060a2584982c0305048542260b018061d0662980c0a0e84858b965a018061d0962580c03052d824b960300ca41c0d84982c0605078901260b018060a0ee2182c06018281f8760300c141d09619910060e848222c6
  | 6, 4, 1 => 0x2c06018743e0c685818060a0e84982c0305074000760b00cac0a0f84982c0601874258c6
  | 7, 0, 0 => 0xb018060a090a952e167f018060a0e849c2c06670283a121638011006018283a1260b018078d0507424e066700c141d09041c005d0300c141d0930580c03920283a1270b018060a0e84850e0601828381e0e849d4816018283a121138580c0305074001470b018060a0e84a9ae860b018060a090a9c2c03050843a12113818060a0e07424007
  | 7, 0, 1 => 0xb018061d5b04822e160300f200a0e849c00160300c141d03b3242c06018283a547c78580c030507424ea40b018060a090a9c2c06018283a12c2385b1c06018283a1270b018060a1084854e06018283a120a125c2c03050743012113801e006018283a1260b3e0060a0e84844e160300c3a1b09031c00164980c141d0930580d53018283a127
  | 7, 0, 2 => 0xb018060a0e95022e160300cc20a0e849c0006018703a1208b0580c92018283a5470b018141d0905058e06018283a1208051c008f0300c141d093058ec060187424117000580c03050841ec167c018060a090a9c2c030507424002a38580c0a0e848590c70b00da00a0e84844e000300c141d0923582c03050783a121138580c0305074248b7
  | 7, 0, 3 => 0x59f0031287424c160300c141d09629c2c0601bcc141d093b182c06018283a12700018060a1487424c16c9018060a0e849c2c0601b401412153818060a12874244970b018060a0f04854e160300f220a0e849c0c03350283a1224b8580c0305074242b70b3140c0305074a8e163b314060a0e849d10066700c141d0938580c0305048002a7
  | 7, 0, 4 => 0xb51c0c030507424e06019a8141d09041ea8880300c141d0938002c030e84822226ca018060a0e07424e160300c141dae849c2c06018283a12c9b8580c6a198283a1270b018060a0e86ca8e1603338141e0e849c2c06018283a128338580c0305074245470b018060a0e83ca8e06018283a1206125c2d01018283a120038580c03055e83a127
  | 7, 0, 5 => 0xb00cd4560507424e000b19c060a0e84982c06018283a12cb38580c0a0e848182c7000580c0a0487424c06018283a1208031c00163300c141d0930580c0a0e86024147430580c030e84822e880300c141d09051c2d950300c141d0938580c0a12874242c70b018d40a0e84858e160300c3a12088b1c0c03050943a120838580c0305074a8497
  | 7, 0, 6 => 0x580c030507450c163b018063b0e849c0cab01828381d093a902c060187424117538580c030507424e1603660060a0e849c2c06018843a1208bb702c06018283a1270b018141e0e84828e1680818060a0e849c2c0605074242c6db8580c0305074205477c2780c030507424e16cb818060a0e849d140601828381d0938002c060184854116
  | 7, 0, 7 => 0xb018141d5b04858e160300c15490e849c2c06ce00c141d0938580d9b018283a12745058060a0e84844e160300c3a1809045c2cf80300c3a1208b8580c0305074a8bc744018060a1287424e880300cd40a0e849d9216018283a120038580c0329028361270b018060a0e84b34e760300c141d09125c0c03050043a1208381807990507424107
  | 7, 0, 8 => 0x18141c0e84858c880b018060a0e951c2c0601b403a1208b858060a0e848001170b2ac060a0e84844e160300c3c1d09045f3e160300c141d0938002c76170283a1260b1d80c0a0e84858e164900c141d09001cec06018283a1208385b3c06018283a127ce858060a0e84800e160324806420e849c2c0601874240008ba200c0305074240c7
  | 7, 0, 9 => 0xb3d40c030507424e000b1b8060a0e84982c06018283a54153818060a0e848584970300c141c0eb1024ec90b018060a0e849c2c06d080c141d0938180652050703a1270b018060a0e84930e00018283a1211125914160300c14121538002c06270283a1260b314060a0e84800e160300c141d09681c00160300cc61d0930002c030507400546
  | 7, 0, 10 => 0x58141d090b044c160300c42050e849d1e160300c141d2a38000c03360283a1260000c141d0904044c000300c14121512582c064900c141d093858060a0e84800497ce8580c030507424fa20b018060a0e849c0016018283a123930580c0305074252f70b00c141d0d84800e16018283a120003dd0c06018283a1224b8580cab01828242a7
  | 7, 0, 11 => 0xb018061d09045bae16018283a1208001c2c930300c141d2a3a900c030507424497430580c0a0e84858e1603248060a25849d0c06018283a12083858065205074242270b3140c030507424e883b018060a0e849c0c03050843a1224b8002c06018283a5463b1740c030507424e000b404060a0e80180c030507424101638580c030507424117
  | 7, 0, 12 => 0xb68c0c030507424e0601e40141c0e849c2c0601808141d0938580c03052983a1270b01806520504854e1603028421d090b1c0c03050843a12083858ec06050783a1270b2540c030e84822e1601828381d09089c0c0305074301224bc055406018283a1277c018060a0e84892e000300c14010e8498001603028242a1630000c0305048202a6
  | 7, 0, 13 => 0xb01807a50507424e0601984141c0e849c2cf8030283a121638580cce018283a5470300c141d0c04820e160300c141c090a9dac160300c141d093a200c0305074242c77c018060a0e84820e06018283c1d09125c0088018283a121130580da4018283a1270300c141d0900092ea40b018141d090b1d4806018283a120838580c0a86874242c7
  | 7, 0, 14 => 0x2200c030504854c880b00c141d09001c2c06019a83a120638580ca205074242c70b018141d0900058e16036a8060a0e849d14160300c3a1208bea42c06018283a1270300c141d0904000e160300dd00a0e951c2c060182b501d0938580c0305074a8e77432200c030507424e160300c141d0969dc2c060507430121638580c03d30283a127
  | 7, 0, 15 => 0xb018060a0e84ab8e160300c143b0e849c2c03050742422d6b818060a0e074245470b01956030e84822e880300c14210e849c2c06018280a1d093818062e050703a1270b019a00a0e84858e16036b0060a0e849c2c06050783a12163818060a0e074242270b6ac0c030507424eb40b018061d09045c0c03050783a12083c451006018283a127
  | 7, 1, 0 => 0x18060a0e84952c000b00c141d0900180016018286a1d0932202c06018283a127000580c032107424c16034cc060a0e849c2c06d700c141d093a21f006018283a127000580c030512024c160300c141d2a399c2c06018283a129838000c030e848224960b018060a0e850a8e000300c141d090f582c03050742400153a911006018283a127
  | 7, 1, 1 => 0xb01806520e84822e163b018060a0e8a1d6806018283a1208b8580c0a0f074301270b018060a0e84a2ee880300da00a0e849d1006018283c1d0938002c060e848222c6b68580c030507424f010300c141c0e849c000601874241008b058060a0e848a82270b019bc030e84822ef00b018060a0e849d1006018283a1200385806521d0283a127
  | 7, 1, 2 => 0xb018060a0e849c0e160300c14121564dd1e160300c141d0938580c0305048a82a70b01958030504854e060182842290e849c2c06018283a120bb8580c0305074248d70b018141d7084858e160300c5c0a090a9c2c06018284a1d2a3a200c030507424b970b018066a05074a8e163b00c14250e849c2c0601828242a1138580c030eb1024117
  | 7, 1, 3 => 0x662200c030507424e000b018060a0f84982c930300c141d09385a8a0605074242c70b338060a0e84800e1603338061e0e849f60160300c141d09385a0203050742422745018060a0e84892e000300c14ba0e84982c0601ebc141d0938002c06018283a1260b018061c0e84822e16030283a1216285c2c06018283a0c2a38580c03053ec3a127
  | 7, 1, 4 => 0x580c033507418c160300c141d5b151c2c03050742422d93a282c0605074242c70b4040c030504854ec90300c141c0e849c2c06d880c141d093a280c030507424107718580c030507424e000300c141d092e582c0605084121d093819560305074244970b018060a090ab2ce0044018061d09045800160300c144b0930580c0305074257b7
  | 7, 1, 5 => 0x18060a0e074a8c160300c141d0939dc2c064900c141d0a3858060a0e84845a070b01b68030507424e0601828381d09045c2c760300c141d2a38580c03056cc3a12703248060a0e07424e1603338060a0e849c2c030507424000a38580cab05074242c70b01a90030507424e880300c7e0a0e849c2c0601828242acd381956030507424107
  | 7, 1, 6 => 0xb018061d0904444e0601828381d0903dc2c06018283a12daba291006018283a127aa0580c030507424e167c00c14250e849c2c060182ad01d2a3a200c03050dc3a1270300c141d6204892e860b01806630e849c0c03290283a1224bb242c0305074242270b00c141d0908930ec50300c141c0e849c2c0601ba0141d0938000c0a0e84858496
  | 7, 1, 7 => 0x300ca40a0e84820e000b00c141d2a08982c0601876ba1208b8580c03128783a1270b018061d0915022e16032b0061d09045c2c03350283a12003858060a0e84822227648580c030504854e160300c141d09051c0006018283a124cb059240305074242270b018062e0e84822e00030283a12080b180c0305074240c1eb818060a0e07436127
  | 7, 1, 8 => 0xb018060a090a822e0055018060a0e84982c064900c1412153a182c06018283a5470020c0c030507424c16018283a1200031c2c06018783a12063858ce06018283a1270b018060adb07424e160300c141d2a0b1c2c060507588121638580c5205074242c70b314060a0e84844e160300c141d2a549d10065580c141d093818060a0eb1024107
  | 7, 1, 9 => 0x300c141d0912516ea40b1d8060a0e849c00880300c14b60930580c03350283a1270b018060a10874a8e005a018060a0e84982d010300c3a1208b8000c032d0283a1260b00c141d0908892e1662818060a090a9c00160300c1454153058060a0e86c2422700018060a1b87424c16018283a1207889c2c06050703a121638580c89018283a127
  | 7, 1, 10 => 0xb6e00c030507424e160300c141d0c151c2c760300c1448093edc2c06018283a1270b00c141d5b04800e167c018060a0e951c2c030507424101138580c03b20283a1270b018060a090a892e160300c141d09031c2c06018283a0c07ba200c03290283a1270b018066a0507c24e160300c144d0e849d48160300c141d2a3801100605074242c6
  | 7, 1, 11 => 0xb01806d005074a8e160300c141e0e951c2c06018283a12a73818060a0e848444970b0180652050740ee0001828381d0900182c060182a441d0938000c030e0783a1260b019240a0e84828e16dc818060a0e849d100601828381d0938580c0305074005470b1d8060a0e84800e160300c141d09409c00064700c141d0930580cab0182830127
  | 7, 1, 12 => 0xc9018060a0e84820e160300c141d09449d92160300c3a1208b8580c031e0283a1270300c141c0e84854e1637018060a0e849c0c0305074245424b8580c03aa8283a1270300c141d0912774e160300e580a0e849c2c0601828021d0938002c0305074001460b01807990507424e06018b8141d09125c2c0601828c61d0938580c0305048202a7
  | 7, 1, 13 => 0xb018060a0e84b78e1603248061d09045c2c060507424541638580cac05074242c700018060a0e07424c0667238060a0e849c2c03050742400163818060a0e848205470b0185c0a0e84858e163b018060a0e849d1016018283a12113818062e05074241070b24886030507424e16030283a1216089c0c03050742410113eec2c06018283a127
  | 7, 1, 14 => 0x29158030507424c000300c1412152a5800160182824001530580c030e84823897440580c030504854e160300c141d096fdc2c060182ad01d0938598a0601874241170b00c141d090a844e000b018061d2a045a0206018283a1224b8580dbe018283a12743058060a0e84800e000300c141d0927d82c0601828242adeb8580c030507425877
  | 7, 1, 15 => 0x44018060a0e84844e160300c141d09549c0016033383c1d09305a020605074242c752058060a0e84800e000b00c141d09089a0206018283a120838580c030e86c241170b018061d0903c22e160300c660a0e849c2c03050843a12003a200c0305074242b7e00580c030507424e160182842350e849d48860300c141d0938580c0305074253c7
  | 7, 2, 0 => 0xb24c060a0e848a8e160300c3a1208a95c2c060182b821d093858060a0e860240070b3e0060a0e84800e06019a8b40a0e849d1006018283a122a38199c03050703a127430580c030507424e88032b0060a0e849c0006018283a1245b2200c03170283a1270b01806a60e84822e160300c3a1208925c2c06018283a12163b702c0605074242c7
  | 7, 2, 1 => 0x520580c030507424e1601b40141d09001c2c060182a1a1d0938000c0305074242b60b00c141e0e84800e8a0b018060a0e951c2c0601828421d093b240c030507424497002280c030e07424c160300c3a1208045d0c0601b40141d09385b8406018283a1270001806610507424d110b018060a0e849c00160300c14121530580c03291a83a127
  | 7, 2, 2 => 0x648580c0a0e84858e06018283a1208925d9206018283a120838580c030e848235c7000580c032906c24c167c018060a0e849c0c92018283a1224b8580cab018283a5470300c141c0e84828e8880818060a0e849c001603248141d0a323c0c0305074245470b338060a0e84844e160300c141d0937dc00c60300c141d0930002cc50182988126
  | 7, 2, 3 => 0x300c141d0904022e000b00c3a120004582c06018283a123038580c9205074242c7440580c030e84822e064900c141d09041c0c8901828381d0938580c03050783a1270b7100c030507424e160300c14420e849c2c066700c1412153f0c2c06018283a1270b01806a20507424ec50300c141d09125c2c0629138141d0938000c0305074a8496
  | 7, 2, 4 => 0x29c0c030507424c160300c3a1215045c009e0300c141d093018060a0e0943a1270300ca46c0507424e06019a8141c0e849c0c922f80c141d0938598a0605074242c7000580c0a0e95058cc50300c141d09041c0006018283a102a30580c030507424b970b00c141d0905044e16030283a12088b1c0c0305074361224b818060a0e8481e497
  | 7, 2, 5 => 0xb01b8e030507424e16030283a1b090b1c2c03e30283a120038002c43018283a1260b018141d0903c58e06018283a1b09041c2c06018282414153818060a0e074240c70300c141d090401ee8864818060a0e849c2dc50300c141d0938002c031d0283a1260b018061d0904528e000b00c141d0926182c06018283ac42a38580c03290283a547
  | 7, 2, 6 => 0xb01aa60305074a8e8862818060a0e849c2c06018283ae10938011006018283a5460b018060a0e84a4ee160300c141d09375c2c060182b901d093a200c0305074241174401924030507424e16019a8141d09089c2c06018283a1282b8002c0601874241160b018141d090b092e160300c141c0e951d98160300c141d093818060a0e84893a77
  | 7, 2, 7 => 0xb018060a1284854e168200c141d09001c2c06019a81412153858060ae5074240070b01807c60507424e160300c141d09529c2c06018283a1250b8580c031f8283a1270b018060a0487424e000b24c060a0e95180016032ac14180930592a06018283a1270b00c141d0903044e06018283a1224f25c2c06050742410163a282c030507424007
  | 7, 2, 8 => 0x450580c030507424e16030283a1216511c2c06018286e1d0938011e06018283a5460000c141d0900092c1603338061d09045c2c0601828240c1538580c03055403a12744018060a0e84892e830b018060a0e849cec0601828381d09385a8a06018283a1270b2ac060a0e84800e160300cd40a0e831c00160300c041d09305b2806018283a127
  | 7, 2, 9 => 0xb01956030507424e000b0283a12000b182c06018283a54b3b8580c0305084240f70000c141d0904000c1603730060a0e849d1016030283a121638580d04018283a12744018060a0e84820e160300c15ca0e849d68160300c141d093858060a0ead8242270300c141d090a892e0064818060a0e84182c06e580c141d0938580c030507424077
  | 7, 2, 10 => 0x300c141c0e84858e1601948141d09001c2c03050742422de38580c03290783a127000580c031d87424c160300c141d095c9c0003050703a121130580c03170283a5470b7380c030507424e160300f9a0a0e849c2c76018b8141d0938002c06018143a12664858cc030507424e160300c141d2a089c2c76018283a12113818060a0e848928d7
  | 7, 2, 11 => 0xb019bc030507424e16030283a1216381c2c0601f3c141d0938002c06198283a12600018060a0e04854c006b018060a0e84982c03050703a120038580c030e0783a1270b1d80c030504854e860300c141c0e849c2c0605074242a1638580c03270283a1270300c141d0904054e16032b0060a0e951c0006018283a1224b0580c030e84828117
  | 7, 2, 12 => 0xb6a200c030507424e860b00c141d09089c2c06018943a1208b8580c03350742411700018be030507424c005a018061d0904582c0601948141d093a200c32018283a1270b4040c0305074a8e004400c141d090019480601828381d093858060a0e848582270b018060a0e84ba0e060182838210e849c0016030283a121630000c030507424106
  | 7, 2, 13 => 0x2dd10300c141d0938580c0305048542c70b018060a0e84960e160300d5e0a0e849c2c0601874240c08b8580c03050742447700058060a090a844c06d880c141d09041c008603340141d093018060a0e074301270b01807690507424ef80300c141c0e849c0cce018283a1224b8002c032b0283a126
  | 8, 0, 0 => 0x440580c030507424e160300c141d09041c2c06018283a1224b8580c0305074361270b018060a0e8481ee1662818060a0e849c00160300c141d2a30580c0305074241170b01924030507424ec90b018060a0e849c2d010300c141d0938580c0305074245470b01958030507424e160300c5c0a0e849c2c06018283a121138011006018283a126
  | 8, 0, 1 => 0xb018060a1087424e000b018060a090a990c160300c141d0938580c0305074242c700058060a0e84844c000300c141c0e84982c760300c141d0938580c03050756c1270b018060a0e84818e160300c14250e849c2c06019a8141d0938580c0305074241470b0199c030507424e000b018060a0e84982c06018283a121538002c030507424006
  | 8, 0, 2 => 0x160300c141c0e849c2c06018283ac40938580c03290283a127000580c0a0e84858c000300c141d0904180006018283a1224b0580cab018283a127450580c030507424e000b018061d0904582c0601b40141d0938580c03050783a1270b018060a0e84800e160300c141d0c049c2cf80300c141d093a902c06018283a127
  | 9, 0, 0 => 0x2c06018283a126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xde01ce1b0000000000000000000000000000000000000000000000000003ffc001fff00000000000000000000000000000000000000000000000000000000c00f807ce1c00000000000000000000000000000000000000000000000000000000de00001b0000000000000000000000000000000000000000000000000003f03f01f80fe000000000000000000000000000000000000000000000000000030e30ff87cf1f0000000000000000000000000000000000000000000000000000fdcffe6620df000000000000000000000000000000000000000000000000000030c00019d000
  | 0, 1 => 0xc600001b00000000000000000000000000000000000000000000000000000c00fe06001c00000000000000000000000000000000000000000000000000000c00fe06001f00000000000000000000000000000000000000000000000000000000d801ce1800000000000000000000000000000000000000000000000000000c00f806001c00000000000000000000000000000000000000000000000000030e30f987cf1c0000000000000000000000000000000000000000000000000000f00f00780ee000000000000000000000000000000000000000000000000000003cc3fe06001c
  | 0, 2 => 0x3003c6180e3b0000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000c00c006000c00000000000000000000000000000000000000000000000000000300300180e200000000000000000000000000000000000000000000000000000cd0cfe6620df000000000000000000000000000000000000000000000000000030c3de19de3b0000000000000000000000000000000000000000000000000000f1cf067830e3000000000000000000000000000000000000000000000000000030c3de000000
  | 0, 3 => 0xc00e606001f0000000000000000000000000000000000000000000000000003003001800f000000000000000000000000000000000000000000000000000000cd0ce66620df00000000000000000000000000000000000000000000000000030e30f800000000000000000000000000000000000000000000000000000000000c00e006001c0000000000000000000000000000000000000000000000000000cd3318662f2000000000000000000000000000000000000000000000000000003cc3e01e103c0000000000000000000000000000000000000000000000000000c00c006000c0
  | 0, 4 => 0x3f000fff8001f0000000000000000000000000000000000000000000000000003fff0f866201c00000000000000000000000000000000000000000000000000030e000187c0000000000000000000000000000000000000000000000000000003fe3ff86600dc00000000000000000000000000000000000000000000000000033ef3279e11270000000000000000000000000000000000000000000000000000003ffe000fff0000000000000000000000000000000000000000000000000000fdcffe7ffeff0000000000000000000000000000000000000000000000000003003001800f00
  | 0, 5 => 0x3ffff006620c00000000000000000000000000000000000000000000000000003f00001f80000000000000000000000000000000000000000000000000000000030c00019d00000000000000000000000000000000000000000000000000000000fc0fe07f01f000000000000000000000000000000000000000000000000000030c3de00001b000000000000000000000000000000000000000000000000000332f31999df200000000000000000000000000000000000000000000000000000fdcffe000000000000000000000000000000000000000000000000000000000030c30019de20
  | 0, 6 => 0x30e30f806001c000000000000000000000000000000000000000000000000000030c3de01ce1b0000000000000000000000000000000000000000000000000000fdc0007ff000000000000000000000000000000000000000000000000000000332f30199df200000000000000000000000000000000000000000000000000003303301980f200000000000000000000000000000000000000000000000000003ffc00066200000000000000000000000000000000000000000000000000000030e30f987c01c000000000000000000000000000000000000000000000000000030c3de181023
  | 0, 7 => 0x3f03f006000c0000000000000000000000000000000000000000000000000000030c3de180e3b00000000000000000000000000000000000000000000000000000000d80000000000000000000000000000000000000000000000000000000003f00c01f800c000000000000000000000000000000000000000000000000000030e300187cf000000000000000000000000000000000000000000000000000003cf0001e7e0000000000000000000000000000000000000000000000000000000c2cc1861d0c0000000000000000000000000000000000000000000000000000300300181cf00
  | 0, 8 => 0x3003d819ce380000000000000000000000000000000000000000000000000000300300180e200000000000000000000000000000000000000000000000000003ffc0007ff0000000000000000000000000000000000000000000000000000003fffffe06001f0000000000000000000000000000000000000000000000000003f0c001f9d00000000000000000000000000000000000000000000000000000030030d981cf180000000000000000000000000000000000000000000000000003ffff21fe31e400000000000000000000000000000000000000000000000000030e30f87830e3
  | 0, 9 => 0x30e30fe0000000000000000000000000000000000000000000000000000000003c03c01e00fc00000000000000000000000000000000000000000000000000000cd0cfe67eedf0000000000000000000000000000000000000000000000000000c10cd861eed80000000000000000000000000000000000000000000000000000c00cc66000db000000000000000000000000000000000000000000000000000030c30019d0000000000000000000000000000000000000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000cd0c006620c0
  | 0, 10 => 0x30e000187c00000000000000000000000000000000000000000000000000000033ec0019fd0000000000000000000000000000000000000000000000000000003f3ff07f831e30000000000000000000000000000000000000000000000000003cf3c21e621c4000000000000000000000000000000000000000000000000000030fc2019d1c40000000000000000000000000000000000000000000000000003cf3cffe7efdf00000000000000000000000000000000000000000000000000030e30f9860f1c0000000000000000000000000000000000000000000000000003ffc001fe2000
  | 0, 11 => 0x3f0ffde0000000000000000000000000000000000000000000000000000000003ffc001e7e0000000000000000000000000000000000000000000000000000003ffff000000000000000000000000000000000000000000000000000000000000fe0ff87fc0fc000000000000000000000000000000000000000000000000000030c3de00000000000000000000000000000000000000000000000000000000033ef3fe00000000000000000000000000000000000000000000000000000000000c00f800000000000000000000000000000000000000000000000000000000033ef3fe06001f
  | 0, 12 => 0x3ffcc01fff0c00000000000000000000000000000000000000000000000000003ffc00019d0000000000000000000000000000000000000000000000000000003ffc3de66201b0000000000000000000000000000000000000000000000000003f03f00780ee000000000000000000000000000000000000000000000000000030e30f9800f000000000000000000000000000000000000000000000000000003ffc000000fff0000000000000000000000000000000000000000000000000003cf3cfe6620df0000000000000000000000000000000000000000000000000003ffff27fe31e7
  | 0, 13 => 0x301f007803f030000000000000000000000000000000000000000000000000003ffff01fff00000000000000000000000000000000000000000000000000000030e30f986001c0000000000000000000000000000000000000000000000000003cf3cfe00000000000000000000000000000000000000000000000000000000030e0f0787c0e300000000000000000000000000000000000000000000000000033ef3ff9fdf3f0000000000000000000000000000000000000000000000000003f03f01e00fc0000000000000000000000000000000000000000000000000000030c3dfe621c4
  | 0, 14 => 0x3c0fcdfe1d1db0000000000000000000000000000000000000000000000000003ffff01ffffe00000000000000000000000000000000000000000000000000003f0c3dff8000000000000000000000000000000000000000000000000000000030230c780011b0000000000000000000000000000000000000000000000000003ce3cf86000c00000000000000000000000000000000000000000000000000003cf3fffe62fff000000000000000000000000000000000000000000000000000030c3de19d01b0000000000000000000000000000000000000000000000000003f03f01f800c0
  | 0, 15 => 0xf0cc0079d0c000000000000000000000000000000000000000000000000000000000c600001b00000000000000000000000000000000000000000000000000003f03201e2e240000000000000000000000000000000000000000000000000003cf3c21ffffe400000000000000000000000000000000000000000000000000000000de00000000000000000000000000000000000000000000000000000000030e30f98000000000000000000000000000000000000000000000000000000003f03f0007f01f0000000000000000000000000000000000000000000000000003f0ffde6000db
  | 1, 0 => 0x30e30f807ce1c0000000000000000000000000000000000000000000000000003fffffff80fe00000000000000000000000000000000000000000000000000003f0ff0019d0000000000000000000000000000000000000000000000000000000cd0ce799df200000000000000000000000000000000000000000000000000003fffffff80000000000000000000000000000000000000000000000000000000030c3de18001b0000000000000000000000000000000000000000000000000003f3ff19f9ffe0000000000000000000000000000000000000000000000000000000000001c000
  | 1, 1 => 0x3ffffffe621c40000000000000000000000000000000000000000000000000003fe3ff8000000000000000000000000000000000000000000000000000000000000000187cf1c00000000000000000000000000000000000000000000000000030e30f9860104000000000000000000000000000000000000000000000000000000000019de3b0000000000000000000000000000000000000000000000000003ffffff87cf1c0000000000000000000000000000000000000000000000000003fe3ff9f80fe00000000000000000000000000000000000000000000000000003fffffe6620df
  | 1, 2 => 0x3cf3cffe621df00000000000000000000000000000000000000000000000000030030d9800f000000000000000000000000000000000000000000000000000003ffcf07fff0e30000000000000000000000000000000000000000000000000000f1c0007830000000000000000000000000000000000000000000000000000003fffc21fff1c40000000000000000000000000000000000000000000000000003f0ffdff9dffb00000000000000000000000000000000000000000000000000003003de19ce3b0000000000000000000000000000000000000000000000000000cd0ce66620df
  | 1, 3 => 0xf1cf07ffffff0000000000000000000000000000000000000000000000000003fff0f80000000000000000000000000000000000000000000000000000000000cfccfe67f0df0000000000000000000000000000000000000000000000000003fffffff800c00000000000000000000000000000000000000000000000000003fffffe6620df00000000000000000000000000000000000000000000000000030e30d987cf180000000000000000000000000000000000000000000000000003cf3c21ffffff00000000000000000000000000000000000000000000000000000003de000e3b
  | 1, 4 => 0x3fffffe6000c00000000000000000000000000000000000000000000000000000fdcfe67e30ff0000000000000000000000000000000000000000000000000000c10c066020c30000000000000000000000000000000000000000000000000003fffffffff000000000000000000000000000000000000000000000000000000302301800000000000000000000000000000000000000000000000000000000030ff0ff87ff1f00000000000000000000000000000000000000000000000000000e00f807c01c000000000000000000000000000000000000000000000000000000000001ce18
  | 1, 5 => 0x3f00301f80e200000000000000000000000000000000000000000000000000003fffffffe20df0000000000000000000000000000000000000000000000000003fff021fff1040000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003fd3fe7fe2fff0000000000000000000000000000000000000000000000000003ffc3de000000000000000000000000000000000000000000000000000000000332f3180000000000000000000000000000000000000000000000000000000003fffc01fff1c0
  | 1, 6 => 0x3f00f01f80ee00000000000000000000000000000000000000000000000000000cd0ce6000000000000000000000000000000000000000000000000000000000030c3000000000000000000000000000000000000000000000000000000000003fffffe7830e30000000000000000000000000000000000000000000000000003f0ff000000000000000000000000000000000000000000000000000000000003fdfffe6620df0000000000000000000000000000000000000000000000000003ffffff8601040000000000000000000000000000000000000000000000000000003c200001c4
  | 1, 7 => 0xcd0cfe6620df000000000000000000000000000000000000000000000000000030c30019d0000000000000000000000000000000000000000000000000000003ffffff8001000000000000000000000000000000000000000000000000000003cf3c200000000000000000000000000000000000000000000000000000000003f03301f80f200000000000000000000000000000000000000000000000000000cd0ce7ffffff000000000000000000000000000000000000000000000000000000000199df2000000000000000000000000000000000000000000000000000000000019fdf3f
  | 1, 8 => 0x30e30f981cf180000000000000000000000000000000000000000000000000003fffffe6620000000000000000000000000000000000000000000000000000003ffcce7fff0df0000000000000000000000000000000000000000000000000000cd000066200000000000000000000000000000000000000000000000000000030e30f987cf000000000000000000000000000000000000000000000000000000c00c00600ec000000000000000000000000000000000000000000000000000030e30f80600000000000000000000000000000000000000000000000000000003fffffe0000df
  | 1, 9 => 0x30c30199df200000000000000000000000000000000000000000000000000003fe3ff9ffcffc0000000000000000000000000000000000000000000000000000003ffe000e3b0000000000000000000000000000000000000000000000000003fffffffe2fff00000000000000000000000000000000000000000000000000003fc3fe0000000000000000000000000000000000000000000000000000000000003fde000ffb0000000000000000000000000000000000000000000000000003fffffe19de3b0000000000000000000000000000000000000000000000000003f03f01f80fe0
  | 1, 10 => 0x30c3de1800000000000000000000000000000000000000000000000000000003fffffe06001c0000000000000000000000000000000000000000000000000003fffffe06201f0000000000000000000000000000000000000000000000000000000001f9ffe30000000000000000000000000000000000000000000000000000f1cfde000000000000000000000000000000000000000000000000000000000332f31999df20000000000000000000000000000000000000000000000000000030c30619de3b0000000000000000000000000000000000000000000000000003f03f00000000
  | 1, 11 => 0xf00200620040000000000000000000000000000000000000000000000000003f1ff07f83fe30000000000000000000000000000000000000000000000000000f00f007800e00000000000000000000000000000000000000000000000000003fffffe07f01f00000000000000000000000000000000000000000000000000000fc0fe000000000000000000000000000000000000000000000000000000000030c3de19de3b0000000000000000000000000000000000000000000000000000f1cfde7830e30000000000000000000000000000000000000000000000000003fffffe062004
  | 1, 12 => 0x30e30218601040000000000000000000000000000000000000000000000000003cf0001e6200000000000000000000000000000000000000000000000000000033ec00019d00000000000000000000000000000000000000000000000000000030e30f987ff1f0000000000000000000000000000000000000000000000000003ffffff800f00000000000000000000000000000000000000000000000000000030c0de19de1b00000000000000000000000000000000000000000000000000003fc3fe1ffe3f000000000000000000000000000000000000000000000000000000c0de01d01b
  | 1, 13 => 0x30f30f987ef1c0000000000000000000000000000000000000000000000000003fffffe7800e00000000000000000000000000000000000000000000000000003f0ff01f81fe000000000000000000000000000000000000000000000000000030e30f98000000000000000000000000000000000000000000000000000000003ffcf01fff0e0000000000000000000000000000000000000000000000000000000000181cf000000000000000000000000000000000000000000000000000000000ffe000eff0000000000000000000000000000000000000000000000000003cf3cf9e7efdc
  | 1, 14 => 0x3cf3c01e621c00000000000000000000000000000000000000000000000000000fdc3de6620000000000000000000000000000000000000000000000000000003ffc301fffe200000000000000000000000000000000000000000000000000003ffcffe6620df00000000000000000000000000000000000000000000000000033e33f99fcf3c00000000000000000000000000000000000000000000000000030c30f987cf1c00000000000000000000000000000000000000000000000000000000019fff3f0000000000000000000000000000000000000000000000000003fffffe00001b
  | 1, 15 => 0x3fffffe1810200000000000000000000000000000000000000000000000000003fff001ffff000000000000000000000000000000000000000000000000000003fffffe7e30ff00000000000000000000000000000000000000000000000000030e3001800f000000000000000000000000000000000000000000000000000000fd0fe67e2eff00000000000000000000000000000000000000000000000000000033fe000f3f0000000000000000000000000000000000000000000000000000f1cfc67830fb0000000000000000000000000000000000000000000000000003fff0f9ffff1c
  | 2, 0 => 0x30e3000000000000000000000000000000000000000000000000000000000000000000007f01f00000000000000000000000000000000000000000000000000000000fe00001f0000000000000000000000000000000000000000000000000003f0ff01f9dfe000000000000000000000000000000000000000000000000000000033fe000f3f000000000000000000000000000000000000000000000000000030c3001810200000000000000000000000000000000000000000000000000003ffc3dffffe3b0000000000000000000000000000000000000000000000000000f0cfde6000c0
  | 2, 1 => 0x30e30e187cf1c00000000000000000000000000000000000000000000000000000000d801ce180000000000000000000000000000000000000000000000000000cfccfe67f0df00000000000000000000000000000000000000000000000000000d00e606201f0000000000000000000000000000000000000000000000000003fffffe1810230000000000000000000000000000000000000000000000000003fff001fff1000000000000000000000000000000000000000000000000000000f1cf007830e00000000000000000000000000000000000000000000000000000f1cf07f9ffe3
  | 2, 2 => 0x3cffcffe7f1df00000000000000000000000000000000000000000000000000000000c619de3b000000000000000000000000000000000000000000000000000030c3de0000180000000000000000000000000000000000000000000000000003ffc301fff0200000000000000000000000000000000000000000000000000003fffffe00001f00000000000000000000000000000000000000000000000000000000007830e30000000000000000000000000000000000000000000000000003ffffffe7efdf0000000000000000000000000000000000000000000000000003fe30f9f80000
  | 2, 3 => 0x3ffffffe621df0000000000000000000000000000000000000000000000000003fffffffe31e70000000000000000000000000000000000000000000000000003ffffe66620df0000000000000000000000000000000000000000000000000003ffff01fff0c00000000000000000000000000000000000000000000000000003fffffe7830000000000000000000000000000000000000000000000000000003f23f01f80fe0000000000000000000000000000000000000000000000000000030c3de19de200000000000000000000000000000000000000000000000000003ff3ffe6620df
  | 2, 4 => 0x30c0c619d01b000000000000000000000000000000000000000000000000000330f31999df200000000000000000000000000000000000000000000000000003fffffe003003000000000000000000000000000000000000000000000000000330f3df99df3b00000000000000000000000000000000000000000000000000003fc0001ff00000000000000000000000000000000000000000000000000000003cc3fe1fde3f0000000000000000000000000000000000000000000000000003ffffffe620000000000000000000000000000000000000000000000000000003cf3cf9e621c4
  | 2, 5 => 0xf060000e300000000000000000000000000000000000000000000000000030e30f80000180000000000000000000000000000000000000000000000000003ffc001fff1c40000000000000000000000000000000000000000000000000003cd3ce7e62fdf00000000000000000000000000000000000000000000000000000000d80000180000000000000000000000000000000000000000000000000003f13f01f82fe000000000000000000000000000000000000000000000000000000c00e187cf1c0000000000000000000000000000000000000000000000000000000001e7efdf
  | 2, 6 => 0x3fffffe0000e30000000000000000000000000000000000000000000000000000f1cf007830e0000000000000000000000000000000000000000000000000000030c3fe19de3f0000000000000000000000000000000000000000000000000000f1cf067ff0ff0000000000000000000000000000000000000000000000000003fe3f01ffcfe000000000000000000000000000000000000000000000000000030ff0fe0000000000000000000000000000000000000000000000000000000000003cfe000fdf000000000000000000000000000000000000000000000000000001c006003003
  | 2, 7 => 0x30e00f987ce1c0000000000000000000000000000000000000000000000000003fffffe0001c400000000000000000000000000000000000000000000000000000ec0fe07d01f0000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000003f03f01980f200000000000000000000000000000000000000000000000000000000001ffffe00000000000000000000000000000000000000000000000000000000001ffffe40000000000000000000000000000000000000000000000000000000001ffff1c
  | 2, 8 => 0x3ffff01f80fe000000000000000000000000000000000000000000000000000030ff0ff87f11f0000000000000000000000000000000000000000000000000003ffc0fffff01f00000000000000000000000000000000000000000000000000000fc00007f0000000000000000000000000000000000000000000000000000003cf30f866200000000000000000000000000000000000000000000000000000000dc0fe07f01f0000000000000000000000000000000000000000000000000000000001fffe3b0000000000000000000000000000000000000000000000000003cf3cf8000000
  | 2, 9 => 0x3f03c01f80fc0000000000000000000000000000000000000000000000000000030c3de180e200000000000000000000000000000000000000000000000000000000001e621c400000000000000000000000000000000000000000000000000000000fe000fff0000000000000000000000000000000000000000000000000000cd0ce7e7efdf0000000000000000000000000000000000000000000000000000ffcffe7ff0ff0000000000000000000000000000000000000000000000000000f0cfde79defb0000000000000000000000000000000000000000000000000003f03fd9f9cff8
  | 2, 10 => 0x30c3180000000000000000000000000000000000000000000000000000000003ffc021fff0040000000000000000000000000000000000000000000000000003f03f01f800000000000000000000000000000000000000000000000000000003fffffffff0df0000000000000000000000000000000000000000000000000003ff3f21fe2fe40000000000000000000000000000000000000000000000000003c03c01e001c00000000000000000000000000000000000000000000000000003ffffffe001c000000000000000000000000000000000000000000000000000030e00e187c01c
  | 2, 11 => 0x3ffcc21fff0c40000000000000000000000000000000000000000000000000003fffffe6020c00000000000000000000000000000000000000000000000000000f1cfde79fefb000000000000000000000000000000000000000000000000000030c306181023000000000000000000000000000000000000000000000000000332f30199df200000000000000000000000000000000000000000000000000003cf3c21e621c400000000000000000000000000000000000000000000000000033ef0f800000000000000000000000000000000000000000000000000000000003fc3fe1ff03f
  | 2, 12 => 0xcd0c206620c40000000000000000000000000000000000000000000000000003fffc21fff0000000000000000000000000000000000000000000000000000003ffcc01fff0c00000000000000000000000000000000000000000000000000003ce3cf9e7cfdc000000000000000000000000000000000000000000000000000030c3c619de3b0000000000000000000000000000000000000000000000000000f1c00079f00000000000000000000000000000000000000000000000000000030e30fe00001b000000000000000000000000000000000000000000000000000000000019de20
  | 2, 13 => 0xf00fe07e01f00000000000000000000000000000000000000000000000000030fc00187f0000000000000000000000000000000000000000000000000000003fffffe7ffeff0000000000000000000000000000000000000000000000000003f1ff01f83fe0000000000000000000000000000000000000000000000000000000000007ffff0000000000000000000000000000000000000000000000000003fffffe6020c30000000000000000000000000000000000000000000000000003f03f01800f000000000000000000000000000000000000000000000000000003cf3ce7e621df
  | 2, 14 => 0xcf0ce66620df000000000000000000000000000000000000000000000000000030c3de00000000000000000000000000000000000000000000000000000000030030d80000000000000000000000000000000000000000000000000000000003fffffe6620c40000000000000000000000000000000000000000000000000000f1cf067800e0000000000000000000000000000000000000000000000000000002c01801d0000000000000000000000000000000000000000000000000000000cd0ce67ffeff0000000000000000000000000000000000000000000000000000f1cffe7830ff
  | 2, 15 => 0x30f30ff87ef1f0000000000000000000000000000000000000000000000000000f0cf067810e3000000000000000000000000000000000000000000000000000302300199df20000000000000000000000000000000000000000000000000000000000199dfff0000000000000000000000000000000000000000000000000000003318000f2000000000000000000000000000000000000000000000000000030c30e1860f1c00000000000000000000000000000000000000000000000000030e30f80000000000000000000000000000000000000000000000000000000003fffcfe6620df
  | 3, 0 => 0x30230018001000000000000000000000000000000000000000000000000000000000001f9dffb0000000000000000000000000000000000000000000000000000000001ffcffc000000000000000000000000000000000000000000000000000030c3de19d00000000000000000000000000000000000000000000000000000030e302187cf1c00000000000000000000000000000000000000000000000000030e30ff87cf1f0000000000000000000000000000000000000000000000000000ffcf267e30e700000000000000000000000000000000000000000000000000030e30f987cf1c
  | 3, 1 => 0x3ffffff9fdf3f0000000000000000000000000000000000000000000000000003fff0f987cf1c0000000000000000000000000000000000000000000000000003f03001f80f000000000000000000000000000000000000000000000000000000f1cf067830e300000000000000000000000000000000000000000000000000000000007ffeff0000000000000000000000000000000000000000000000000000c10c006020c00000000000000000000000000000000000000000000000000000f1cf06000000000000000000000000000000000000000000000000000000000030c3d819de38
  | 3, 2 => 0x3ffc0e1fff01c0000000000000000000000000000000000000000000000000003303301980f200000000000000000000000000000000000000000000000000003fff3ffffff3f0000000000000000000000000000000000000000000000000003fff0f9fff000000000000000000000000000000000000000000000000000000302301981cf000000000000000000000000000000000000000000000000000003ffc3dffff0000000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000033ef3fe19de3b
  | 3, 3 => 0x3ffffff87c0000000000000000000000000000000000000000000000000000003ffc0c7fff01b0000000000000000000000000000000000000000000000000003fffffe19d0000000000000000000000000000000000000000000000000000003f03fc7f80ffb0000000000000000000000000000000000000000000000000003fd3fe66620df000000000000000000000000000000000000000000000000000030c31819de2000000000000000000000000000000000000000000000000000033ef3ff87cf1c0000000000000000000000000000000000000000000000000003fd3f01fe2fe0
  | 3, 4 => 0x1f80fe00000000000000000000000000000000000000000000000000003cf0ce7e7e0df00000000000000000000000000000000000000000000000000033ec3df9fde3b0000000000000000000000000000000000000000000000000003fd3fe7f80fe00000000000000000000000000000000000000000000000000003ffc0d9fffe180000000000000000000000000000000000000000000000000003ffffffffffe00000000000000000000000000000000000000000000000000003f0ffde19de3b0000000000000000000000000000000000000000000000000000003f00000fe0
  | 3, 5 => 0x3cf3cff87cf1c0000000000000000000000000000000000000000000000000003feffffffdfff0000000000000000000000000000000000000000000000000000003ffe0000000000000000000000000000000000000000000000000000000003f0c3dff9de3b0000000000000000000000000000000000000000000000000003ffffdffffffb0000000000000000000000000000000000000000000000000003fdffffffffff0000000000000000000000000000000000000000000000000003fffffe01ce180000000000000000000000000000000000000000000000000000fdcffe19de3b
  | 3, 6 => 0x3ffffffffcffc00000000000000000000000000000000000000000000000000030e30f801ce18000000000000000000000000000000000000000000000000000030c0d819de180000000000000000000000000000000000000000000000000003fe3ff987cf1c00000000000000000000000000000000000000000000000000030e00d987ce180000000000000000000000000000000000000000000000000000000ce60000df0000000000000000000000000000000000000000000000000003f0ffdff80fe00000000000000000000000000000000000000000000000000003fffffffffe3b
  | 3, 7 => 0xe000000000000000000000000000000000000000000000000000003ff3fffffefff000000000000000000000000000000000000000000000000000332c00199d00000000000000000000000000000000000000000000000000000000030f8000f1c0000000000000000000000000000000000000000000000000003fffffe180e200000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000003ffcce7fff0000000000000000000000000000000000000000000000000000003ffc3de19de3b
  | 3, 8 => 0x3fd0ce7fe20df00000000000000000000000000000000000000000000000000033ef0f99fdf1c0000000000000000000000000000000000000000000000000003fffcffffffdf0000000000000000000000000000000000000000000000000003ffcffffffeff0000000000000000000000000000000000000000000000000003ffffffffff1c0000000000000000000000000000000000000000000000000003fffff9fffffc0000000000000000000000000000000000000000000000000000fdc3de7ffe3b0000000000000000000000000000000000000000000000000003fffffff9dffb
  | 3, 9 => 0x3cf30f9e7ef1c0000000000000000000000000000000000000000000000000003ffffe7ffffff0000000000000000000000000000000000000000000000000003f03f00180e200000000000000000000000000000000000000000000000000003fe30f9ffcf1c0000000000000000000000000000000000000000000000000003fc3fe1fe0ffc0000000000000000000000000000000000000000000000000000fdcce67ff0df00000000000000000000000000000000000000000000000000000000006620df00000000000000000000000000000000000000000000000000030e30f987c000
  | 3, 10 => 0x3ffcce66620df000000000000000000000000000000000000000000000000000030c3de01ce18
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x177d7debbfe7b0000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003aebaf9d7cf9c000000000000000000000000000000000000000000000000000177d7de2b7a7b0000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffff6f7bff000000000000000000000000000000000000000000000000000177c094bbf412
  | 0, 1 => 0x5545c62a727b0000000000000000000000000000000000000000000000000003ffffff474b9c0000000000000000000000000000000000000000000000000003ffffff6f7bff00000000000000000000000000000000000000000000000000012692d893ce180000000000000000000000000000000000000000000000000003aebaf9474b9c0000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003ffffff474b9c
  | 0, 2 => 0x17557cebafe7b0000000000000000000000000000000000000000000000000003fffffe0108000000000000000000000000000000000000000000000000000002dd6de76e73ff000000000000000000000000000000000000000000000000000170174ab88e690000000000000000000000000000000000000000000000000003ffffff6f7bff000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000000514506283063000000000000000000000000000000000000000000000000000177d7de010800
  | 0, 3 => 0x2dd6de76e73ff0000000000000000000000000000000000000000000000000003a83a69d48f8c0000000000000000000000000000000000000000000000000002dd6de76e73ff0000000000000000000000000000000000000000000000000003aebaf801080000000000000000000000000000000000000000000000000000028c28e146439c0000000000000000000000000000000000000000000000000002dd528d6e781200000000000000000000000000000000000000000000000000028c28e146439c0000000000000000000000000000000000000000000000000002d82d636c03ed
  | 0, 4 => 0x3f80001fc84000000000000000000000000000000000000000000000000000003fffafd6f7b9e0000000000000000000000000000000000000000000000000003ae8091d7c4100000000000000000000000000000000000000000000000000003febffb6f4bfd0000000000000000000000000000000000000000000000000002d96d276c31e70000000000000000000000000000000000000000000000000000003f6a000bed0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f83f6bfc8fed
  | 0, 5 => 0x3ffffff6f7bff0000000000000000000000000000000000000000000000000003f80001fc8400000000000000000000000000000000000000000000000000000177c5d6bbf67b000000000000000000000000000000000000000000000000000007c094037012000000000000000000000000000000000000000000000000000177d7de2b7a7b0000000000000000000000000000000000000000000000000001229218918c000000000000000000000000000000000000000000000000000003fffffe010800000000000000000000000000000000000000000000000000000177d7debbfe7b
  | 0, 6 => 0x3aebaf9474b9c000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000003ffc095fff41200000000000000000000000000000000000000000000000000000000009084000000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003ffc0956f70120000000000000000000000000000000000000000000000000003aebaf9d7cf9c000000000000000000000000000000000000000000000000000177d7de293863
  | 0, 7 => 0x3f83f6b6c0bed000000000000000000000000000000000000000000000000000177d7debbfe7b00000000000000000000000000000000000000000000000000012692d80108000000000000000000000000000000000000000000000000000003f82d63fc87ed0000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000002daad736d03ed0000000000000000000000000000000000000000000000000003aebaf9d7cf9c
  | 0, 8 => 0x17697dabbce790000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003aebaf9d7cf9c00000000000000000000000000000000000000000000000000028828214401840000000000000000000000000000000000000000000000000003aebaf8293863
  | 0, 9 => 0x3fffffe0108000000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000012692d893ce180000000000000000000000000000000000000000000000000002dd6de76e73ff000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000000000001fef7ff0000000000000000000000000000000000000000000000000002dd6de76e73ff
  | 0, 10 => 0x3ffc095fff4120000000000000000000000000000000000000000000000000003ffc095fff41200000000000000000000000000000000000000000000000000005145062830630000000000000000000000000000000000000000000000000002882821440184000000000000000000000000000000000000000000000000000177e8b4bbf5960000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000003ffc095fff412
  | 0, 11 => 0x3fffffe0108000000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003fffffe01080000000000000000000000000000000000000000000000000000005685922b4071000000000000000000000000000000000000000000000000000177d7de290a690000000000000000000000000000000000000000000000000003fffffe0108000000000000000000000000000000000000000000000000000003aebaf80108000000000000000000000000000000000000000000000000000003ffffff6f7bff
  | 0, 12 => 0x3ffedf7fff7ff0000000000000000000000000000000000000000000000000003ffc094bbf4120000000000000000000000000000000000000000000000000003ffd7df6f7a7b0000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003aebaf9d58f8c0000000000000000000000000000000000000000000000000003ffc0940103ed0000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000002d96d276c31e7
  | 0, 13 => 0x3a97a6dd4bf8e0000000000000000000000000000000000000000000000000003fffffffffc120000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000003fffffe0108000000000000000000000000000000000000000000000000000003ae8593d7c4710000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f83f6bfc8fed000000000000000000000000000000000000000000000000000177d7df450984
  | 0, 14 => 0x28fe8b54771960000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffd7dffd8c0000000000000000000000000000000000000000000000000000005545c62a727b0000000000000000000000000000000000000000000000000003febffb6d0bed0000000000000000000000000000000000000000000000000002883f6b440bed000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000003f83f6bfc8fed
  | 0, 15 => 0x3ffedf7fff7ff0000000000000000000000000000000000000000000000000002dd6de76e73ff000000000000000000000000000000000000000000000000000170174ab88e690000000000000000000000000000000000000000000000000002882821d48584000000000000000000000000000000000000000000000000000177d7de0108000000000000000000000000000000000000000000000000000003aebaf9d58f8c0000000000000000000000000000000000000000000000000003f83f6a0278120000000000000000000000000000000000000000000000000003ffffff6f7bff
  | 1, 0 => 0x3aebaf9d7cf9c0000000000000000000000000000000000000000000000000003fffffffd8fed0000000000000000000000000000000000000000000000000003fffffebbfc120000000000000000000000000000000000000000000000000002dd6de69084000000000000000000000000000000000000000000000000000003fffffffd8c00000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000001229218918c00000000000000000000000000000000000000000000000000000177c094bbf412
  | 1, 1 => 0x3ffffff4509840000000000000000000000000000000000000000000000000003febffa0108000000000000000000000000000000000000000000000000000000000001d6c79c0000000000000000000000000000000000000000000000000003aebaf94509840000000000000000000000000000000000000000000000000000000000baf67b0000000000000000000000000000000000000000000000000003ffffffd7cf9c0000000000000000000000000000000000000000000000000003febffbfd8fed0000000000000000000000000000000000000000000000000003ffffff6f7bff
  | 1, 2 => 0x28828214401840000000000000000000000000000000000000000000000000003aebaf9d58f8c0000000000000000000000000000000000000000000000000003ffc597fff47300000000000000000000000000000000000000000000000000005140042830020000000000000000000000000000000000000000000000000003ffe8b5fff5960000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000002dd6de76e73ff
  | 1, 3 => 0x514507fef7ff0000000000000000000000000000000000000000000000000003fffafc010800000000000000000000000000000000000000000000000000000007c0940370120000000000000000000000000000000000000000000000000003fffffffd8fed0000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000002882821fef7ff000000000000000000000000000000000000000000000000000000174a000a69
  | 1, 4 => 0x3ffffff6d0bed0000000000000000000000000000000000000000000000000002dd6de76e73ff00000000000000000000000000000000000000000000000000005145062830630000000000000000000000000000000000000000000000000003fffffffffc1200000000000000000000000000000000000000000000000000012292180108000000000000000000000000000000000000000000000000000003affafdd7ff9e0000000000000000000000000000000000000000000000000000068090034010000000000000000000000000000000000000000000000000000000000092c618
  | 1, 5 => 0x3f8174bfc8e690000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffe8b5fff5960000000000000000000000000000000000000000000000000003ffc0940100000000000000000000000000000000000000000000000000000003fd7feffeffff0000000000000000000000000000000000000000000000000003ffd7de01080000000000000000000000000000000000000000000000000000012292180108000000000000000000000000000000000000000000000000000003ffe8b5fff596
  | 1, 6 => 0x3f83f6bfc8fed0000000000000000000000000000000000000000000000000002dd6de6000000000000000000000000000000000000000000000000000000000177d7de0108000000000000000000000000000000000000000000000000000003fffffe2938630000000000000000000000000000000000000000000000000003fffffe0108000000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000003ffffff4509840000000000000000000000000000000000000000000000000000002820000184
  | 1, 7 => 0x2dd6de76e73ff000000000000000000000000000000000000000000000000000177d7debbfc120000000000000000000000000000000000000000000000000003fffffe01080000000000000000000000000000000000000000000000000000028828200000000000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000002dd6de7fef7ff00000000000000000000000000000000000000000000000000000000009084000000000000000000000000000000000000000000000000000000000001fef7ff
  | 1, 8 => 0x3aebaf9d7cf9c0000000000000000000000000000000000000000000000000003ffffff6f78120000000000000000000000000000000000000000000000000003ffedf7fff7ff0000000000000000000000000000000000000000000000000002dd40856e70120000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003aebaf94748100000000000000000000000000000000000000000000000000003fffffe010bed
  | 1, 9 => 0x9084000000000000000000000000000000000000000000000000000003febffbffcffd0000000000000000000000000000000000000000000000000000003f6a000a690000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177d7de0108000000000000000000000000000000000000000000000000000000003f6a000bed0000000000000000000000000000000000000000000000000003fffffebbfe7b0000000000000000000000000000000000000000000000000003f83f6bfc8fed
  | 1, 10 => 0x177d7deb98c000000000000000000000000000000000000000000000000000003ffffff474b9c0000000000000000000000000000000000000000000000000003fffffe0378120000000000000000000000000000000000000000000000000000000000b8b463000000000000000000000000000000000000000000000000000177d7de0108000000000000000000000000000000000000000000000000000001229218918c000000000000000000000000000000000000000000000000000000514506baf67b0000000000000000000000000000000000000000000000000003f83f6a000800
  | 1, 11 => 0x3f97f6ffcbfef00000000000000000000000000000000000000000000000000005005022800610000000000000000000000000000000000000000000000000003fffffe037812000000000000000000000000000000000000000000000000000007c094010000000000000000000000000000000000000000000000000000000177d7debbfe7b000000000000000000000000000000000000000000000000000177d7de2938630000000000000000000000000000000000000000000000000003fffffe010800
  | 1, 12 => 0x288282144018400000000000000000000000000000000000000000000000000028800014400000000000000000000000000000000000000000000000000000003ffc094bbf4120000000000000000000000000000000000000000000000000003aebaf9d7ff9e0000000000000000000000000000000000000000000000000003ffffffd58f8c000000000000000000000000000000000000000000000000000177d7debbfe7b000000000000000000000000000000000000000000000000000177d7debbfe7b000000000000000000000000000000000000000000000000000007c094037012
  | 1, 13 => 0x3aebaf9d7cf9c0000000000000000000000000000000000000000000000000003fffffe2908610000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000003aebaf9d58c000000000000000000000000000000000000000000000000000003ffc597fff47300000000000000000000000000000000000000000000000000000000009084000000000000000000000000000000000000000000000000000000003f6a000bed0000000000000000000000000000000000000000000000000003aebaf9d7cf9c
  | 1, 14 => 0x28828214401840000000000000000000000000000000000000000000000000003ffd7df6f78120000000000000000000000000000000000000000000000000003ffd7dffffe7b0000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000003febffbffcffd0000000000000000000000000000000000000000000000000003aebaf9d7cf9c000000000000000000000000000000000000000000000000000000000092f4120000000000000000000000000000000000000000000000000003fffffe2b7a7b
  | 1, 15 => 0x3fffffe0108000000000000000000000000000000000000000000000000000003fffafdffff9e0000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000003aebaf9d58f8c0000000000000000000000000000000000000000000000000003fd7feffeffff000000000000000000000000000000000000000000000000000000120800080000000000000000000000000000000000000000000000000000005545c62a727b0000000000000000000000000000000000000000000000000003fffafdffff9e
  | 2, 0 => 0x3aebaf8010800000000000000000000000000000000000000000000000000000000000002701200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000003f6a000bed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffd7dffffe7b0000000000000000000000000000000000000000000000000003ffffff6d0bed
  | 2, 1 => 0x3aebaf9d7cf9c0000000000000000000000000000000000000000000000000003aebaf9d7cf9c0000000000000000000000000000000000000000000000000002dfedf76f73ff00000000000000000000000000000000000000000000000000000540840270120000000000000000000000000000000000000000000000000003fffffe2938630000000000000000000000000000000000000000000000000003ffc095fff41200000000000000000000000000000000000000000000000000005145062830630000000000000000000000000000000000000000000000000000514506b8b463
  | 2, 2 => 0x28fe8b547719600000000000000000000000000000000000000000000000000005545c6baf67b000000000000000000000000000000000000000000000000000177d7de034a180000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003fffffe01080000000000000000000000000000000000000000000000000000000000002830630000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003febaf9fd8c00
  | 2, 3 => 0x3ffffff6f7bff0000000000000000000000000000000000000000000000000003ffffff6d39e70000000000000000000000000000000000000000000000000003ffffff6f7bff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe2938020000000000000000000000000000000000000000000000000003f83f6bfc8fed000000000000000000000000000000000000000000000000000177d7debbfe7b0000000000000000000000000000000000000000000000000003ffffff6f7bff
  | 2, 4 => 0x177c5d6bbf67b0000000000000000000000000000000000000000000000000001229218918c000000000000000000000000000000000000000000000000000003fffffe0138020000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177c094bbf4120000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffff4508000000000000000000000000000000000000000000000000000003aebaf9450984
  | 2, 5 => 0x5020000610000000000000000000000000000000000000000000000000003aebaf8034a180000000000000000000000000000000000000000000000000003ffc095fff5960000000000000000000000000000000000000000000000000003fd7feffeffff00000000000000000000000000000000000000000000000000012692d8034a180000000000000000000000000000000000000000000000000003f83f6bfc8fed00000000000000000000000000000000000000000000000000028c28e1d6c79c0000000000000000000000000000000000000000000000000000000001fef7ff
  | 2, 6 => 0x3fffffe0108610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177d7debbfe7b00000000000000000000000000000000000000000000000000005145062a70730000000000000000000000000000000000000000000000000003febffbffcffd0000000000000000000000000000000000000000000000000003affafc0108000000000000000000000000000000000000000000000000000000003f6a000bed0000000000000000000000000000000000000000000000000000014004003002
  | 2, 7 => 0x3aebaf9d7cf9c0000000000000000000000000000000000000000000000000003fffffe010984000000000000000000000000000000000000000000000000000007c09403701200000000000000000000000000000000000000000000000000000000000003ed0000000000000000000000000000000000000000000000000003f83f6bfc8fed0000000000000000000000000000000000000000000000000000000001fef7ff0000000000000000000000000000000000000000000000000000000001d485840000000000000000000000000000000000000000000000000000000001fef79e
  | 2, 8 => 0x3fffffffd8fed000000000000000000000000000000000000000000000000000007c0940370120000000000000000000000000000000000000000000000000003ffc095fff412000000000000000000000000000000000000000000000000000007c0940370120000000000000000000000000000000000000000000000000003fffafd6f7812000000000000000000000000000000000000000000000000000007c0940370120000000000000000000000000000000000000000000000000000000001fef67b0000000000000000000000000000000000000000000000000003aebaf8010800
  | 2, 9 => 0x3f83f6bfc8fed000000000000000000000000000000000000000000000000000177d7deb98e69000000000000000000000000000000000000000000000000000000000144018400000000000000000000000000000000000000000000000000000000000003ed0000000000000000000000000000000000000000000000000002dd6de7fef7ff000000000000000000000000000000000000000000000000000057c5962b70730000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003febffbffcffd
  | 2, 10 => 0x12292180108000000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003f83f6bfc8c000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f83f6bfc8fed00000000000000000000000000000000000000000000000000028828214401840000000000000000000000000000000000000000000000000003ffffff4509840000000000000000000000000000000000000000000000000003aea8f1d7c79c
  | 2, 11 => 0x3ffe8b5fff5960000000000000000000000000000000000000000000000000003fffffe010800000000000000000000000000000000000000000000000000000177d7debbfe7b00000000000000000000000000000000000000000000000000005145062830630000000000000000000000000000000000000000000000000001229218918c0000000000000000000000000000000000000000000000000000028828214401840000000000000000000000000000000000000000000000000003fffafc010800000000000000000000000000000000000000000000000000000007c094037012
  | 2, 12 => 0x28828214401840000000000000000000000000000000000000000000000000003ffe8b5fff4120000000000000000000000000000000000000000000000000003ffc095fff4120000000000000000000000000000000000000000000000000003febffbffcffd000000000000000000000000000000000000000000000000000177d7debbfe7b000000000000000000000000000000000000000000000000000177c094bbf4120000000000000000000000000000000000000000000000000003fffffe2b7a7b0000000000000000000000000000000000000000000000000000000000908400
  | 2, 13 => 0x7c0940370120000000000000000000000000000000000000000000000000003afc095d7f4120000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f97f6ffcbfef00000000000000000000000000000000000000000000000000000000000273ff0000000000000000000000000000000000000000000000000003fffffe2938630000000000000000000000000000000000000000000000000003f83f6bd48f8c0000000000000000000000000000000000000000000000000002dd6de76e73ff
  | 2, 14 => 0x2dd6de76e73ff000000000000000000000000000000000000000000000000000177d7de2b78120000000000000000000000000000000000000000000000000003aebaf80108000000000000000000000000000000000000000000000000000003ffffff450984000000000000000000000000000000000000000000000000000051450628006100000000000000000000000000000000000000000000000000000280100100000000000000000000000000000000000000000000000000000002dd6de7fef7ff0000000000000000000000000000000000000000000000000000514506283063
  | 2, 15 => 0x3affafdd7ff9e0000000000000000000000000000000000000000000000000000514506283063000000000000000000000000000000000000000000000000000000000090840000000000000000000000000000000000000000000000000000000000009087ed00000000000000000000000000000000000000000000000000000012080008000000000000000000000000000000000000000000000000000003ac3ae9d6cf9c0000000000000000000000000000000000000000000000000003aebaf9450b8c0000000000000000000000000000000000000000000000000003ffffff6f7bff
  | 3, 0 => 0x1fef7ff0000000000000000000000000000000000000000000000000000000001fec7fd000000000000000000000000000000000000000000000000000177d7debbfc120000000000000000000000000000000000000000000000000002882821d6c79c0000000000000000000000000000000000000000000000000003aebaf9d7cf9c00000000000000000000000000000000000000000000000000005145062830630000000000000000000000000000000000000000000000000003aebaf9d7cf9c
  | 3, 1 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fffafdd7cf9c0000000000000000000000000000000000000000000000000003f83a69fc8f8c00000000000000000000000000000000000000000000000000005145062830630000000000000000000000000000000000000000000000000000000001fef7ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000514506000000000000000000000000000000000000000000000000000000000177d7debbfe7b
  | 3, 2 => 0x3ffe8f5fff79e0000000000000000000000000000000000000000000000000001201208908c000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffafdfffc120000000000000000000000000000000000000000000000000001229218918c000000000000000000000000000000000000000000000000000003ffd7dffffc120000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffebbfe7b
  | 3, 3 => 0x3ffffffd7cc100000000000000000000000000000000000000000000000000003ffc5d7fff67b0000000000000000000000000000000000000000000000000003fffffebbfc120000000000000000000000000000000000000000000000000003fd7feffeffff0000000000000000000000000000000000000000000000000003fd7fef6e7bff0000000000000000000000000000000000000000000000000001229218918c000000000000000000000000000000000000000000000000000003ffffffd7cf9c0000000000000000000000000000000000000000000000000003fd7feffeffff
  | 3, 4 => 0x1fc87ed0000000000000000000000000000000000000000000000000003ffedf7fff7ff0000000000000000000000000000000000000000000000000003ffd7dffffe7b0000000000000000000000000000000000000000000000000003fd7feffc8fed0000000000000000000000000000000000000000000000000003ffd2ddfffe1a0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffebbfe7b0000000000000000000000000000000000000000000000000000003f6a000bed
  | 3, 5 => 0x3ffffffd7cf9c0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000003f6a0008000000000000000000000000000000000000000000000000000003ffd7dffffe7b0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe93ce180000000000000000000000000000000000000000000000000003fffffebbfe7b
  | 3, 6 => 0x3ffffffffcffd0000000000000000000000000000000000000000000000000003aebaf893ce18000000000000000000000000000000000000000000000000000177d2dcbbfe1a0000000000000000000000000000000000000000000000000003febffbd7cf9c0000000000000000000000000000000000000000000000000003ae92d9d7ce180000000000000000000000000000000000000000000000000000002d620003ed0000000000000000000000000000000000000000000000000003fffffffd8fed0000000000000000000000000000000000000000000000000003fffffffffe7b
  | 3, 7 => 0x1201248908e080000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000012280109184000000000000000000000000000000000000000000000000000000003a68000b8c0000000000000000000000000000000000000000000000000003fffffeb98e690000000000000000000000000000000000000000000000000000000001fef4120000000000000000000000000000000000000000000000000003ffedf7fff4120000000000000000000000000000000000000000000000000003ffd7debbfe7b
  | 3, 8 => 0x3fd6de7fef7ff0000000000000000000000000000000000000000000000000003fffafdffff9e0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffff9e0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffd7dffffe7b0000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 9 => 0x3fffafdffff9e0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f83f6ab88e690000000000000000000000000000000000000000000000000003febaf9ffcf9c0000000000000000000000000000000000000000000000000003fc3febfecffd0000000000000000000000000000000000000000000000000003ffedf7fff7ff00000000000000000000000000000000000000000000000000000000016e73ff0000000000000000000000000000000000000000000000000003aebaf9d7cc10
  | 3, 10 => 0x3ffedf76f73ff000000000000000000000000000000000000000000000000000177d7de93ce18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 466 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 466 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 466 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 466 then wireAt i else 0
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
  | 5 => 12
  | 6 => 281
  | 7 => 196
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xddc62467db1cff86d214e2d1ceab1076c158c54395fd8d976cbf81355bce2316541f25c840726122355d1cd42c79a9c2
  | 6, 0 => 0x3c3ea6853c394efb3a36cad539b36bea390d0b54381d549c371fff31344e166f30b17a1b2da362162d6ecb4f2c9221e72c5e54df2bf0eb492bac739c2a6115a22a4abc0b29c9f845298caa252629066923a8da94223769d3213fea0120f0ba561fbbaa661f601c511e8569621dd2e05f1db48e521d62fcac1ba8fd461b30be7f1b086a1c19b9c868178028051658ec5615e9c52314498cb91277a8dc11418fe40eccb7400ea563de0d8687440d7be6840ce919930c5be1980b760dc10a533d6908c0717608be569a088b9c370807ec25075016a506e4120e06a5dad805ecc2ee05eb793805a617bc04675516043aed2d0330b3530306fda90208f23601766d81
  | 6, 1 => 0x736c3eab71c71b6c6ff442ca6fa458616ef970426e37ac586e13b8366d5d4dc16cd020406c375dea6bc406c96a498d1169f194fb69904ec96817ae0e66c490a266c30d4f6624a083650679ec64f83f6464dc5874600b42b25ef5b1065e74b1945e199a5c5e09049a5df820a75d3edab75b4dc5895b0b3ef55ac80da45a2cc3f457bff591571cea8355e27372549d984f540d75f7527c935651f4736e4fce462c4e226b744ccd68b54cc5fa3c4bfbcd8a4b8302974b225d2b4ae1d1054aa4fd714a19e0d649ee7a494817ca0d46f8474e46c1b2c845701e2243b89a5d424e82534103154f408a05963f8b2cfe3f313b653da13db43d7b1e3a3d4cb9023d320977
  | 6, 2 => 0xbc9fcb20bc2067d6bbf07120bbea8865bb8a5aaabb3f33fab9720104b9719e2ab9653685b95247afb749d50ab574c2ceb2a179deb25bf2acb224595eb03b1c5faf81c9c5af4f6175aeb1faadad209d4facd99b96ac207a85abd3209dab94a992aa939139a99d6bb8a97755a4a85bc329a70aed3fa62bfff7a5d0888ea39ac362a190249aa1745b989ed629319e9842f79c9ea1b1979421729570bdb9942d0a4992db9ffa902d5b0c8f1d7bc08e6a85208ce6acb38be73fa38a7a9a9d8990c85b88d6051288ad1ada83e13715828431898182b7597d73adbe7d3586167d14ecb8794f6d0278b944807603a2dd75d6a32675d13e92745d8e61744fee3073fbe2cc
  | 6, 3 => 0xef502352eef3636eeeb6c0aeee12c54dec6f887bec5ed828ebf6128debd12c0febb11d6be6527f1ce64c55b1e59a4bdce4db98e8e4ae3e98e4ad2b7ee458c67ce271cd96e0cece21e0b0c46fdea4ce9ede3480bcdcf7b9f8dcc9e4eedcb029fddc50bb75db2c04c2d96a2915d78489b0d5dcd35bd454066cd3ca8f6fd2e04dfdd194037cd11892cecfd29977cf6ae6fbcf57e870cf352890cf2c69f5cf171212cf104267cec12179ce12a4a5cdef7705cd4d4423ccd7abf8cc3c097fcc03e04ccb9f62becb7a0fdfcb4b1321c9e6e84dc8b74ff0c89d7b8fc802f5cdc65f3294c4374b3ac3f777cdc0eb8503c060a091bdbc8780bd47c05ebd15572dbcd4baba
  | 6, 4 => 0xffe602bdff0a572afd76da79fc7d7b9efba0428cfb6d2ecffad3ffe0f9a8b337f9963cc4f837603df78944b0f75143c9f65e2a99f5f4fc2af572ac08f56a71faf36d449cf3498f0ef2a008caf1d10e6ff1582cd2f14e522ff0ffaaaeef8bcdfbef6b2279
  | 7, 0 => 0x4e31041e4d8180284cfebf194c6505a34b8b4c2a4b550f714b36c4a049c137dd479295b9470ecdb246d9577144efaef6448b58424488eff64433319840fd5c89400015073f1911403e22f7d83d628f123c05e1c63bbd9fd83b9517d93b8c25f9375c328c36c151b13661bf253578c84e3092a0e22cf45da32cbbaac62563fe19250869ae25029ba323bebf212358f6eb21da3c201e08fcca1dbf2e791c91f0b5197283231957081118bc18ae186b8f5c17a485a0169ead13167ebc1d161ad833159b56a6147387c8131d3b54122bc8a90f52f7e70e62c7b30dbed9ef0d31a8270c0c577e0ae68dfb0626d89105a02dba03490f6b0346c6ec0122554d002f4827
  | 7, 1 => 0xa3bebdf8a0e18795a07a6a939dd97e959b2c66e998440b229839f57d97941ecf96f519d9967edfc89595db7994ffe11f94e23c7193ffe5d592a935379244de839242763791ffdd0791869cbe911bcb618ff96af68a713de3868acfaf85cf5b4385a3bc0f84613cd4831991368130b34b7dc3c7c37858dcaa77d5519e748bed826f1f7e7a6bee9c076bbf6b7e6986998d6874221a6724e6de64f109006430b85d62a89ff761b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5db7a25f5bcd8fcd5b53dfd65ab5abb15a24f22f59bf3e13595bb8d458871ddb5731eb8a563d6c9d563a363755e7a0d6559741d652e2f8d7526f455b50d632f74f1d7d8f
  | 7, 2 => 0xfbadfa39fba0a51cf9554771f303c3f4f29bf981f071128bf05ab396f0457ffeefb5a3deeee8ad45ee9b0dd6edbd194fec58a0dbec23b66ceaac3b0be8f3ed30e7311744e703cb5fe4386609e3412cc1e1df1b87df9a4d5adf35f6a6de7c5035dd21c15adc5b1b28db4ac3adda5e734ed916e5cfd71460e3d6a4388cd2b37aa2cea8ef3bcdc8ba32ca94fea2c87c4895c708d5a6c629c73fc43bc065c3827a75c3101f35c0a94172c09467eac08ae272c088584abfb0bb14ba2b822db99fd817b97ac3e0b7aa7e56b6e02c80b4f2b450b275c1e6b0316723afe37ca7adf473f8ac584a90ab7128a0a86c13e6a837e8f9a6ea9da8a5312b42a50f6f2da3dc3944
  | 7, 3 => 0xff33d146fe971ab2fd533e5bfd1304b1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4010000000000401000000000040100000000004010000000000401000000000000001000000004010000000000401000000000040100000000004010000000000401000000000040100
  | 6, 0 => 0x20000000000002000000000000200000000000010000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000100000000000020000000000001000000000000000000000000020000000000000000000000000000000000000020000000000000000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000200000000000000000000000001000000000000100000000000020000000000001
  | 6, 1 => 0x10000000000001000000000000200000000000010000000000000000000000000100000000000010000000000002000000000000200000000000010000000000000000000000000000000000000000000000000001000000000000200000000000020000000000001000000000000200000000000000000000000001000000000000000000000000020000000000000000000000000100000000000010000000000002000000000000100000000000010000000000001000000000000000000000000000000000000001
  | 6, 2 => 0x1000000000000100000000000000000000000002000000000000200000000000000000000000002000000000000200000000000010000000000000000000000000100000000000010000000000002000000000000100000000000020000000000000000000000000100000000000010000000000002000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000020000000000001000000000000200000000000010000000000002
  | 6, 3 => 0x10000000000002000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000200000000000010000000000002000000000000100000000000010000000000000000000000000200000000000020000000000000000000000000200000000000010000000000001000000000000100000000000020000000000001000000000000200000000000000000000000001000000000000200000000000020000000040100000000000000000000000000000000000000001
  | 6, 4 => 0x10000000000002000000000000100000000000010000000000001000000000000100000000000020000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000100000000000020000000000002000000000000200000000000000000000000001000000000000000000000401000000000000001000000000000200000000000000000000000001000000000000200000000000000000000000002000000000000100000000000010000000000001
  | 6, 5 => 0x10000000000001000000000000100000000000000000000000002000000000000100000000000020000000000001000000000000100000000000010000000000000000000000000200000000000000000000000001000000000000200000000000020000000000001000000000000200000000000000000000000001000000000000200000000000000000000000000000000000000100000000000020000000000002000000000000000000000000010000000000001000000000000100000000000010000000000001
  | 6, 6 => 0x10000000000002000000000000100000000000000000000000002000000000000200000000000010000000000002000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000200000000000020000000000000000000000000100000000000020000000000002000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001
  | 6, 7 => 0x10000000000001000000000000000000000000010000000000001000000000000000000000000000000000040100000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000020000000000000000000000000100000000000000000000000000000000000000000000000000020000000000001000000000000100000000000010000000000000000000000000000000000000020000000000001000000000000100000000000000000000000002
  | 6, 8 => 0x1000000000000200000000000010000000000000000000000000000000000000020000000000000000000000000100000000000010000000000002000000000000200000000000020000000000000000000000000100000000000000000000000001000000000000200000000000000000000000002000000000000200000000000020000000000001000000000000000000000000010000000000001
  | 7, 0 => 0x1000000000000100000000000020000000000000000000000000100000000000020000000000000000000000000000000000000020000000000000000000000000200000000000020000000000001000000000000200000000000020000000000000000000000000200000000000020000000000001000000000000100000000000000000000000002000000000000000000000000020000000000002000000000000000000000000010000000000001000000000000000000000000010000000000000
  | 7, 1 => 0x10000000000000000000000000100000000000010000000000001000000000000200000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000100000000000010000000000002000000000000100000000000000000000000001000000000000100000000000010000000000002000000000000000000000000020000000000002000000000000000000000000020000000000000000000000000000000000000010000000000001
  | 7, 2 => 0x10000000000001000000000000000000000000020000000000000000000000000100000000000010000000000002000000000000000000000000020000000000002000000000000200000000000010000000000002000000000000200000000000000000000000001000000000000000000000000020000000000002000000000000100000000000020000000000002000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000020000000000002
  | 7, 3 => 0x20000000000000000000000000200000000000010000000000001000000000000200000000000000000000000001000000000000200000000000000000000000001000000000000100000000000020000000000000000000000000000000000000000000000000000000000000000200000000000020000000000002000000000000200000000000010000000000000000000000000200000000000020000000000002000000000000100000000000000000000000002000000000000000000000000010000000000000
  | 7, 4 => 0x2000000000000200000000000010000000000001000000000000000000000000020000000000002000000000000100000000000000000000000000000000000000200000000000010000000000001000000000000000000000000000000000000002000000000000200000000000010000000000002000000000000000000000000020000000000001000000000000000000000000010000000000000000000000000100000000000000000000000002000000000000100000000000000000000000002
  | 7, 5 => 0x100000000000010000000000000000000000000000000000000000000000000000000000000000200000000000000000000000001000000000000200000000000010000000000001000000000000200000000000000000000000001000000000000000000000000000000000000000000000000000200000000000010000000000000000000000000100000000000000000000000001000000000000200000000000020000000000001
  | 7, 6 => 0x100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 165 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 165 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1045 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1045 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_720 : ∀ i, 720 ≤ i → i < 734 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 734 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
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

def target (x : Fin 6 → Bool) : Bool := (16764904703485593600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77183__k10_aux

theorem PEqualNP.Outside.V_meta_77183__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764904703485593600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764904703485593600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77183__k10_aux.upper, PEqualNP.Outside.V_meta_77183__k10_aux.lower⟩
