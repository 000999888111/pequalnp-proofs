import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76636__k10_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xeeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88eeaaaa88
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeeeaeac8eeeaeac8eeeaeac8eeeaeac8eeeaeac8eeeaeac8eeeaeac8eeeaeac8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfaaaaa00aaaaaa00faaaaa00aaaaaa00faaaaa00aaaaaa00faaaaa00aaaaaa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcc0c0c0ccc0c0c0fcc0c0c0ccc0c0c0fcc0c0c0ccc0c0c0fcc0c0c0ccc0c0c0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfeeaeac8eeeaeac8feeaeac8eeeaeac8feeaeac8eeeaeac8feeaeac8eeeaeac8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (1, 17), (2, 3), (8, 9), (10, 11), (10, 26), (16, 17), (18, 19), (18, 26), (24, 25), (24, 26)]
def r1sG : List Nat := [1, 1, 1, 2, 8, 10, 10, 16, 18, 18, 24, 24]
def r2sG : List Nat := [3, 9, 17, 3, 9, 11, 26, 17, 19, 26, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [1142865660163]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000a0a0a0a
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
  | 0, 0 => 0xf800000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc40000000000000000000000000000000000000000000000000000000000000e720000000000000000000000000000000000000000000000000000000000000b6900000000000000000000000000000000000000000000000000000000000005bf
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (1, 17), (2, 3), (2, 6), (4, 6), (5, 7), (5, 13), (5, 21), (8, 9), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (16, 17), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 1, 1, 2, 2, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 16, 18, 18, 18, 20, 20, 24, 24, 28, 28]
def r2sG : List Nat := [3, 9, 17, 3, 6, 6, 7, 13, 21, 9, 11, 14, 26, 13, 14, 17, 19, 22, 26, 21, 22, 25, 26, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [11017061467651, 5618120921353, 5617986700049, 11016894808841, 1142931916291, 19911552860954]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb41bdfa392b4184b2f84b7ed14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc0000000000000000000000000000000000000000000000000000000055555555
  | 0, 1 => 0xffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x321585432575436155432105
  | 6, 0, 0 => 0x432155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f8e3e700000000000000000000000000000000000000000000000000000000019861e700000000000000000000000000000000000000000000000000000000000001c70000000000000000000000000000000000000000000000000000000001ff80000000000000000000000000000000000000000000000000000000000001e07e0000000000000000000000000000000000000000000000000000000000019861e00000000000000000000000000000000000000000000000000000000000071c180000000000000000000000000000000000000000000000000000000001fffe38
  | 0, 1 => 0x7fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa8a3860000000000000000000000000000000000000000000000000000000001bbefff0000000000000000000000000000000000000000000000000000000000a9a7cf0000000000000000000000000000000000000000000000000000000001ff91040000000000000000000000000000000000000000000000000000000001e47e8200000000000000000000000000000000000000000000000000000000019a69f00000000000000000000000000000000000000000000000000000000001575c790000000000000000000000000000000000000000000000000000000001565830
  | 0, 1 => 0x6efb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc730a122599be9b21f16380d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 9), (1, 17), (5, 13), (5, 21), (8, 9), (12, 13), (16, 17), (20, 21), (24, 25), (28, 29), (28, 60), (33, 41), (33, 49), (37, 45), (37, 53), (40, 41), (44, 45), (44, 60), (48, 49), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [1, 1, 5, 5, 8, 12, 16, 20, 24, 28, 28, 33, 33, 37, 37, 40, 44, 44, 48, 52, 52, 56, 56]
def r2sG : List Nat := [9, 17, 13, 21, 9, 13, 17, 21, 25, 29, 60, 41, 49, 45, 53, 41, 45, 60, 49, 53, 60, 57, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48538301763849, 40802931443985]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1d279a62
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333330000000000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030000000000000000000000000000000000000000000000000000000002222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000001b66ac00000000000000000000000000000000000000000000000000000000007c07c0000000000000000000000000000000000000000000000000000000000063873000000000000000000000000000000000000000000000000000000000001b6000000000000000000000000000000000000000000000000000000000000000780f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc0000000000000000000000000000000000000000000000000000000000005b66ac00000000000000000000000000000000000000000000000000000000007e57ca000000000000000000000000000000000000000000000000000000000073af3500000000000000000000000000000000000000000000000000000000005b640000000000000000000000000000000000000000000000000000000000002dfbff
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (10, 14), (10, 26), (12, 14), (18, 22), (18, 26), (20, 22), (24, 26), (28, 30), (28, 60), (34, 38), (36, 38), (42, 46), (42, 58), (44, 46), (44, 60), (50, 54), (50, 58), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 4, 10, 10, 12, 18, 18, 20, 24, 28, 28, 34, 36, 42, 42, 44, 44, 50, 50, 52, 52, 56, 56]
def r2sG : List Nat := [6, 6, 14, 26, 14, 22, 26, 22, 26, 30, 60, 38, 38, 46, 58, 46, 60, 54, 58, 54, 60, 58, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48559843711494, 46300489582106]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1ded6f73
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500005555000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000550000005500000000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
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
  | 0, 0 => 0x7e07e0000000000000000000000000000000000000000000000000000000000061e71c00000000000000000000000000000000000000000000000000000000007ff80000000000000000000000000000000000000000000000000000000000006007000000000000000000000000000000000000000000000000000000000000199692000000000000000000000000000000000000000000000000000000000006686d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f47e8000000000000000000000000000000000000000000000000000000000075e75c00000000000000000000000000000000000000000000000000000000007ffc00000000000000000000000000000000000000000000000000000000000075474800000000000000000000000000000000000000000000000000000000005bbeb700000000000000000000000000000000000000000000000000000000002efbff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (1, 17), (2, 3), (2, 6), (4, 6), (5, 7), (5, 13), (5, 21), (8, 9), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (16, 17), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 25), (24, 26), (28, 29), (28, 30), (28, 60), (33, 35), (33, 41), (33, 49), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (48, 49), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 1, 1, 2, 2, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 16, 18, 18, 18, 20, 20, 24, 24, 28, 28, 28, 33, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [3, 9, 17, 3, 6, 6, 7, 13, 21, 9, 11, 14, 26, 13, 14, 17, 19, 22, 26, 21, 22, 25, 26, 29, 30, 60, 35, 41, 49, 35, 38, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 60, 49, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48538301764877, 48559843711494, 55135201526545, 19813154818307, 55156591888666, 61796830021180, 46300489582106, 11116318833158, 5618693584137, 46338873624835, 40802931443985, 46339143304707, 61762336065084, 55135368709635, 11017433785097, 57355936733702, 55096461820698, 37542779816195, 19813627599366, 57364205078844, 36465112908553, 11017062322435, 11017064815110, 40802895659793]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 108
  | 6 => 654
  | 7 => 409
  | 8 => 33
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc73d822db3b78f3bb35fd80c3509ee92
  | 5, 0 => 0x729653d4719a59df6c2044c56b879b296b23acbd6a0153b26974567b690272546637879b65a6903165118c1a63f393185c9a46cd59df37c557e9caf257251df05635538b53baaae8537fa6fe52f3c67952c5652e5073fb7e4fd9ce084fd48baf4e6f668d4af65634499da0f047fbc9524544be98428ee84540dcd0113f810f9e3e3605ed3d04eb413beb482938957b183851b8303778e6a035eff8523262ceb33109c8ff30dce6633072d3e92e5c13ea2dbfc5ee29968cba24dccd9323fa600322e7f863202215df1f4cb2d21f12f0b71b6e744817d052721686965810cf14591096f3740d213aee0ca3b5de0c0227360b7ef68e09c05bae079475a703b5baae
  | 5, 1 => 0xfdc1a28bf99e7d05f78b3857f5fa5193f39659dcf3286df6f047fa88ebec30a4e9eab437e41b838cdf4b61fddc64c377d0a5ca21c3a326fbc16eda9eb72ddcbcb66feb29b434601db18b7214aca4c790a83cb951a7fed1d9a63def08a2ff17439f5348169f09e7bb9a7cf77e9661fd4b94539a3990bdc3cc8c5af96b8b3ef0c68a8df1ba8a51ccea81db8d7d7ebdf78c7df724597a9e830d7a3c446c7a05982577f666d77757224576d3d948763a9125
  | 6, 0 => 0x11f9d56911d7ef0c11979c251182c6e9112f8fd311146bc311121002110c69a710fafe6d10f7dc1910bf0909108dfb000fc5ca4e0f966cd30f21c40b0f13c96a0ed338640e92f8d30e45f06f0d5e83790d58cc930c76b2fc0b515c210a43c1a209d503e7099be559097f4255095e84ee08a714d308376d5a0816162108130b6007c3ce0707793dee07183318070b6e27064fcace062b9ad605eca6a305c54fb805c0475b05a60b080587e8c6057fb2bf0573298d0567fa51051f852904ce516304cd35b80467551603ac249f032150b002ef67e502d338cd02a697590290636f019ed95d0168078100fd20bf00d21ef400ae95180050614600314391001d1664
  | 6, 1 => 0x1fa76a351f9c44651f9748ee1ed2190f1ea9381d1e66be841e0a2fbf1de8e6291d7550671d4112db1d31ad421cb4d3181c70b31c1c34d9931bdc203c1b7a5ef31b46eaf91b1e05691af080381ae554351ae508631aac0c6d1aab4b7219f58fc019c64da219c39a4719b7757919264f9418917f94188d8bba18667dc9185ae160184dfe1b181d4a4517f4260017d04b03178f9dc81787b506176c3e87173fcca6170095b516d1ec0b167d5873163ab96d15bd53df1560cfe6152b19b5151be136149a449b1418b8d514157e5114017e2d13e23a6c13cce08713caae5413c0ad1d13b13c8e137eabf9132f83ee12e6d71512a8bcce1291b24c128e14221274662d
  | 6, 2 => 0x30d1266330b17a1b304dfaaf2fe2e0532f472b912f11be422e3ed4ee2d7eac952d2193672cf97cf32cdd29eb2c05dd8b2a82788c2a7c4f212a4f350e29d53e9629bf13b42979534b296764912905ddce28e3c46928d427a8288577b62866bf56285367de283704f02818b9f227bf8f0327ab8edf275bfa6626b622e026a60199267c3e0026677163254f9c34253f8be5252874ea24ebf29024dccd93249366d923eecc9523bf87f02373bfe1236d967622f43aa022e5baf622c988e5228ee92222725c4622706454222d259721f40ce021d8207721d6d25821ba041d2158018720e03fd520ac94022090380e2059852f20235ef41fe205301fc129df1fbf3ceb
  | 6, 3 => 0x43611f16433fa33f426d9733423327aa422a1c6e4197cdb14183cd8d417c5d4241730c3040f3b5ac406d1fd3404969473f1cd61d3e26d9273e109cd53de0be6f3d4ed6813cc117773cafee803c8cf5fa3c3bedf23bd37f5f3bc2caa43b7a7d2d3b3a508c3b2a790d3aa5591d3a91488f3a5309ac3a34dc6539f45ca439bb22af39b1313538ef97d038591bb537c6110237bf889d370867b536a8270e3690e87b368ed3933620239135ed5c4f35a4f5c2359c705f3582312935636ed4356345b3347ced393456a4b43408359e33994413334b7911331227f432db49ce32a1d489325325a4324f8518322c2be631aadc233169b9203149310a3134e2c231050b9e
  | 6, 4 => 0x56882d2e56738d61563267f655c58c23559b0952557d5448557a65d6557784d654c1720f547db453542533df53b9ba0953986ab753416f0750c083ea50687f645051ca7b4ed591294eb232304e7421054e6e9b9d4e2ee3624e240b844de1bf624d8edfa44cd391e84cd068964c45ebd14c21b4784c0561bb4b60c7774b0cf1054ae5bac34ada94f34ad7e4784ac954934abd2d324a72002849b1cb3f49875221495345634938d51949215d7348c9fc6948c49fca489483274881c4db47a7eb3a47a37985478064a147732a21476d00b647623978475821f246901bf0461b7ae345d333c3453591d244513650444c279643cfd02243cbdc4843a6d47543a4ce57
  | 6, 5 => 0x6ee525036eaf552a6da41e236d686cfc6d40830a6d3049b76cf1b3e06cd020406cb0550e6c8c6b616c5e9d666c55d0e46bc331326ad125e16a91e72b6a145e336974567b6948c3f86900713a689eda7666d3900e664ba4366643c5e4657276706539ae46641ab4ec63f43fae63b6134d632c349263274522628562b16218058a61cbb6236130f73c60ab11dc608678f46073fe746058fe9f5ff996d25f46862c5f3c4a0f5f16df6a5f0cf0095f0948945ef9a1e55e8bb1c25e3446a55d9e8de65d915def5d5c804c5d1909a35ce587035bbff7fc5b8246835b3aef915b33ec8a5967cb1f58c2049758c1f7c75837cd8158017ea857d3de6e57abf56d57258dfa
  | 6, 6 => 0x8500ce9d84fccbd183fdc87583a070578311509182e41c9182e10d7782771924818d60468133b04480f94dc180d5aebb8094d00f8001c55c7fbaa5987ef8fb767ebdf78c7e6b005c7e57f1467dd9bbc47dd824b97da35fb77d384bf87cd24dd57c47d2bf7c19277f7baf13c17ae9d81d7a96b02c7a70f6017a42a7ca7a10a1fc79bb57ff7983717d7976ef16793bd8ac79291a607901513c78d9184b760b20f27603a2dd75d13e9275b808ee75693d58750a6ed474f37d1b74adc104747725a77452eaad7380db5472a2136b726e05dd722f28147222efcf71c71b6c718e49e4712d46227111845170b2861270830f26703a4bec7032209c6fc42ba26f1e10f3
  | 6, 7 => 0x9c6f54319c5dc9519bdd91c59b5bb1f19b27dcd09aa4f57b99f7358b99f0197d99515bfe9949391799428cac99357d91989f410497ef9c39978761c196fa210b9661fd4b9629ed3c958ffed79588eb7e952cb06295225003947b455e9466acaa94435edc934f2dc4928cf59f927e36f29242a353920de3de91d7069f9180cfe590f7e00c90d0378190bd7935909782708fbfb0ab8f8431c68f1475508e1df7b78db5f23a8daa93db8d7ea7078d30fa8d8c87dbf08c0b847c8a7a9db889f2d53c89e18f4c89d32dd38993e0e0897fd931892b3fd588fcfe5588a7607c88a51e9d87588a7787428a3187347efa862eae4f861c72c98577d88585679d5f8513ced1
  | 6, 8 => 0xc5e610b9c4f11ea4c4d82c0bc44de57bc406c3f6c3a85e1ec1e22041c1683dcac1438dfbc137ffa8c0344e46becb0a92bd15ea60bc9eab44bb874919b9632503b8ce435ab7f58f37b7bc51e7b792a617b58ff299b533f09fb44e9c26b27f034db2670bb5b18fd4dcb0b75f6cb08d31eeb076dfabb068d3c5b03b1c5faff9baf9af1ec88dae1f5e05adae2acaad15c347ad00367eac379e4fab42051eaa939139a9a8a6c1a9167547a8fc3611a76b4f4da7454648a6768364a5dcd39ba4c467f2a406231da3ed7a50a3ea1d9da2d21744a26028aca10fbe0aa0d1cd45a0bf9eaaa05590c2a02ac8499f67cab99f2eb7e69f076e339ea8900c9d58cf549c7f1488
  | 6, 9 => 0xf6b5bc52f642c30befe7b902ef554b37ef288f6feec8be8bee64586deddecab8ed23d1e5ec2e8c2beb8cf1dbeafc68dfea65f42aea5f97caea174f92e83107c0e7afc929e6895e78e53c6fd6e4ffbeeee23c15bbe1d78511e16fd115e06328f6dd63aefcdd580b4fdcadea1cdc857d79dc240b61dc0d1a39dbbbbc27db1636c6daed4a48da8516c0d950d56ed8fc9c9fd89e0316d7c8ad1bd76bb5dbd70860edd4c888bdd2f9945cd2a260dbd1a51e2fd0ddbfbccf89ee0ccf40b21bced2df7dce604b23cd25444fcb5c187fcaf6f347caa7b6e6ca2828fbc9c5f8bec949a14ac91fa0d1c8a8fc14c84bbe41c80b3e80c7933438c78b2766c6d99631c60f00ee
  | 6, 10 => 0xff4427feff2fc393ff144998fec35df7fdaefc54fc02cecffbe41aaffbd8e446f9ee6814f9ac0c94f9669f98f8f99c2bf78b3857f6cffb88
  | 7, 0 => 0x1a2ecfee19b15e68196939d2186222731844b0bd17a9689617a485a017802805175be9b21728990216ed244d169ad4dc168319a4167ebc1d163ab96d161ad833147387c814445611141f8fdd140ddc3213c64d7e13b478a212766fe611f546a611c9fc59118cffeb1147c85c107ac064106602d20ecd7e060eccb7400e49fc2e0de1f81f0db6ae630d7a66490d359d660c0c577e0ae68dfb0a5133e10a4a18090858d4330801277907c3ce0707852a5a07793dee07540f08073b438306e4120e0587e8c6052b8f99046cf47e0451cc9a043aed2d0402104d03320e7802fbbdeb02c7e1c602c40930021cff9301dd076b01c0cf2f0185e19d00f26ece007bfa2a
  | 7, 1 => 0x356e0b5e34f9221f34bd92e333e1e4f433ac49493361156033513a60325683a631c32ec3315f0dca30b17a1b30a94148301873802f474c872ee5f83b2ee1b4002e5fa13e2e00a7792d8044ba2cfda1512ceb381e2cdd29eb2c9d909e2b6f941f2b5379482b3aadc32ad2a9b42ac299d12aa4095a2a82788c2a36041228dc699928a5bcb4273fec7026f479f926bd9f662572009524f1d90e24c4815c24915091242a74e02373bfe12358f6eb22d42c9422c988e5225227cd21f40ce02140d9ce212bd53220bd10b41fe2a3551fd5f0941ede1f2a1eb180c41e1b1b781dbf2e791dad523a1d0c61251c567a591c1160c61c02e4e51b3be7891b22957d1ae55435
  | 7, 2 => 0x54f23f9c53e4bf65537f76e65310cae852bef5e252b235145223ea5a51f4736e51529dc450c1bb7d509f8ca350556e95502df8bd4f1c75a54eb1e7524e240b844d2885244d26bb934d1671054cae6cf64c8d80f44c034b734b97d5bd4b550f714ae5bac3493d4cfb492e513d48a30f4847c0936847732a21477294e646e757da452bb7f64514c0b444aae86243cfd02243a4ce574303f2f442a809fe41b4675840564819400015073fd89f2f3ef2c9303ecde4943eca17bc3e51fe3b3d9f9c853d99f5103d7b1e3a3d4337b83d3825f73cc117773bcc4b8e3aefec363a9cdd1a3a2919be386dc67538495668376a4f69375c328c35db2393359581363578c84e
  | 7, 3 => 0x7b7c8fb07a92380079ff8fe979fc07f679200ff078e4f5a277cbd1827774f1d5773a3b4c76b0ffbe76abcfae764d3db57515aaed747725a774289a0071e3fb2171a8d4f07134998b71118451704ba8336f36b6b86f014b916ee55b736ee525036e85fdac6d7ee3416d7b8cdc6d686cfc6c66751b6bf88c416afb3f026ad542766986998d690b0d39686021f6685bd80f679e3ab8675a94b06722ad006608c413655e0be164bb1a686482b4d9644d15206438425e6430b85d63d8096f62fdd92b61b0ce8d615096cd608a602b606aaea56013f4555faaa4325f3a646d5e4f53365e4e7aea5dece3b65a910ab5592b668a58bcfd23587b207655a96084555e780a
  | 7, 4 => 0xa8fc3611a8d53ae9a8aceb64a888922ba7e190d1a77db8c7a6ed644fa6ea9da8a4234630a3ac4ce7a32c9765a32013a5a304b735a039bc45a022680c9ee8d9bc9deb9d439c5dc9519c26fc249a31aaa699f642e897e410729763186296f519d995f2f054956af0e495546bd094acc952943d5a6793d86ffd9353153f91869cbe900cc7b68f8b65ae8f0950aa8ef463db8ed4acb68c0b847c8b9a7c8c8b974f2d8b3625d88add29228ac1d32888c8f86086c36049861a5c8185cf5b4385a3bc0f855ede9884fccbd184135e9583b31a7d83490ab0824f20f6824ebd7680cb9207809d616c8077f7197f087fb57dd6920f7db0481d7d82bb8b7c3a52057b901b09
  | 7, 5 => 0xd8fc9c9fd7b2eb4bd5f72ec6d5e9694bd5e14379d4d1d63dd4b5a9d7d43a869fd41a74ead3c303add24ac501d1e2be24d14ce07ad03a22d3cdef810bcdc8ba32cd52d7cdcbd6d1cbcbcb9f73c9d81675c90dcec6c8edb51ec7abb727c77768a6c4da6697c3827a75c2d474bfc1683dcac11b76cfc060a091bfa4fd38bf1a8222bed51344be620e8cbdbc8780bd15572dbb5f66ffbaf4e799bab4727aba47a138b8285278b7f96484b7c62c7eb7794bf6b749d50ab65b2236b5e0fc76b4659c05b413c523b40c0b47b296db05b24f2404b18aa1bdb15ac357b040f069b03b1c5faf359018ae96a897ae1f5e05abd3209dab4015eaaabb0592a9536d8da9167547
  | 7, 6 => 0xfb7f4ed8fb34fe8ffa5ed6e4fa359d84f99e9bb1f92dd199f77c0b91f687dafdf38a0ecff3498f0ef2bcd50cf1dccc71ec663512ec4ae460ea5d0618e9a376e3e72b167be64eaf5de1f09bdde173acfee157c57de0637ff5dea4ce9edd44ebefdcc8f24b
  | 8, 0 => 0xf92dd199ee12c54de5f2c308dcc8f24bd43a869fc0a94172ba47a138b749d50ab40748eeb03b1c5fa5d0888ea42346309437159c8ff96af68f8b65ae8302b3d677cbd1826e42438269904ec962a89ff75d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f26bd9f66242a74e0196926bf17a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000fac8fac8fac8fac8000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000eeeeeecceeeeeecc
  | 0, 1 => 0xcccccccccccccccc000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fac8fac8c8c8c8c8000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 0, 2 => 0xc3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ff00ff00ee00ee000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000fafaf0f0c8c8c0c0
  | 0, 3 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff000000cc0000000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 4 => 0xffffcccccccccccc0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000ffff0000eeee00000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000f8f8f8f8c8c8c8c8
  | 0, 5 => 0xffffcccceeeecccc000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000fafac8c8c8c8c8c8000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 0, 6 => 0xfe00fe00ee00ee000000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000ffffff00aaaaaa00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c00000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000faf0faf0eac0eac0000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0
  | 0, 7 => 0xffff0000ccff0000000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000f0f0f0f0e0e0c0c0000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000f0f0f0f0c0f0c0f0000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8
  | 0, 8 => 0xff00ff00cc00ff00000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e00000000000000000000000000000000000000000000000000505050537373737000000000000000000000000000000000000000000000000ffaaaa00ffaaaa00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000fafaeaeaeaeaeaea
  | 0, 9 => 0xff00ff00ee00aa000000000000000000000000000000000000000000000000000505050515151515000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffffc8c8ffffc8c8000000000000000000000000000000000000000000000000d0d0d0d0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaa5555aaaa55550000000000000000000000000000000000000000000000001515151515151515
  | 0, 10 => 0xffcccccccccccccc000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0f0f0f040404040000000000000000000000000000000000000000000000000ffee0000eeee00000000000000000000000000000000000000000000000000005050505040404040000000000000000000000000000000000000000000000000ffaa0000eeaa0000
  | 0, 11 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ff00ff00ff00aa000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000fefefefecccccccc0000000000000000000000000000000000000000000000000000ffff1111ffff00000000000000000000000000000000000000000000000000ffff0000ffff00
  | 0, 12 => 0x3f003f003f003f000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffff00ff00000000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ffaa0000aaaa00000000000000000000000000000000000000000000000000000303030333333333
  | 0, 13 => 0xf0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffff0000cccc00000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ff00ffff0000ffff000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0
  | 0, 14 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc00000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000005555555544444444000000000000000000000000000000000000000000000000ffff8888ffff88880000000000000000000000000000000000000000000000000055005555555555
  | 0, 15 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffff0000aa000000000000000000000000000000000000000000000000000000bbbbbbbbaaaaaaaa000000000000000000000000000000000000000000000000ccccccccffccffcc00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffff00ccffff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000ffffffff05050505
  | 1, 0 => 0x3333333322222222000000000000000000000000000000000000000000000000ffffffff0f0f0000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000faf0faf000000000000000000000000000000000000000000000000000000000aa00ffffaa00ffff000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffccffcc00000000
  | 1, 1 => 0xffffccccffffcccc00000000000000000000000000000000000000000000000000ff55ff00ff55ff0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000ff00ff000f000f00000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ffffffff00ff00ff
  | 1, 2 => 0xffccffcc000000000000000000000000000000000000000000000000ffffaaaa0000000000000000000000000000000000000000000000000000000000000000111111110000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000ffffffffccffccff000000000000000000000000000000000000000000000000f0f0f0f00000f0f0000000000000000000000000000000000000000000000000ffffffffcc00cc000000000000000000000000000000000000000000000000003030303000000000
  | 1, 3 => 0xfaeafaeafaeafaea000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | 1, 4 => 0xfafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000fffff0f0fffff0f000000000000000000000000000000000000000000000000000ff00ff33ff33ff000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8
  | 1, 5 => 0xf0f0fafaf0f0fafa0000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ffffffffc8c8c8c8000000000000000000000000000000000000000000000000ff00fa00ff00fa000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000000000033330000
  | 1, 6 => 0xffffffffaaaa00000000000000000000000000000000000000000000000000000000ffff5555ffff000000000000000000000000000000000000000000000000ffffaa00aa00aa00000000000000000000000000000000000000000000000000ffffffffeeee00000000000000000000000000000000000000000000000000008888ffff8888ffff000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f000f000f000f000
  | 1, 7 => 0xfcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000ffffc0c0ffffc0c00000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000fe00fe00fe00fe0000000000000000000000000000000000000000000000000011113333111133330000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000f0f0000000000000
  | 1, 8 => 0xffffffffeaeaeaea000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000f0f0ffff0000ffff000000000000000000000000000000000000000000000000fcfcfcfcecececec000000000000000000000000000000000000000000000000ffffffff00ffffff000000000000000000000000000000000000000000000000ffffffffffccffcc
  | 1, 9 => 0xffffffff00550055000000000000000000000000000000000000000000000000c0c0ffffc0c0ffff000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0f0ffff00000000000000000000000000000000000000000000000000000000ffff00ff00ff00ff
  | 1, 10 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000ff00ff0088008800000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ff00ff000000ff00000000000000000000000000000000000000000000000000ffffffffa0a0a0a000000000000000000000000000000000000000000000000000000000ff00ff00
  | 1, 11 => 0xffffffff88888888000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000050f050f050f050f000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ffffffff0000f0f0000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000fffffafafffffafa
  | 1, 12 => 0xf0fff0ff00ff00ff000000000000000000000000000000000000000000000000ffffffffeecceecc000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000ffffffffeeeecccc0000000000000000000000000000000000000000000000000000000033ff33ff
  | 1, 13 => 0x303030303030303000000000000000000000000000000000000000000000000ffff000000ff0000000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffffaaffaaff000000000000000000000000000000000000000000000000fc00fc00cc00cc00000000000000000000000000000000000000000000000000ff000000aa0000000000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffffccccaaaa8888
  | 1, 14 => 0xffffffff0000ff00000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000ffffffff22222222000000000000000000000000000000000000000000000000faf0faf0aa00aa000000000000000000000000000000000000000000000000000000000055005500000000000000000000000000000000000000000000000000ffff888800000000
  | 1, 15 => 0xffffffff000000ff000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ddddddddcccccccc000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ffffffff0a0a0a0a
  | 2, 0 => 0xfcf0fcf0cc00cc000000000000000000000000000000000000000000000000005050505000000000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ecececececececec
  | 2, 1 => 0x1111111111111111000000000000000000000000000000000000000000000000ffccff00cccc000000000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ffffffff000f000f000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000ff00ff00cc000000
  | 2, 2 => 0xffffaaaaeeeeaaaa00000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000070707070707070700000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000ffcc0000cccc00000000000000000000000000000000000000000000000000000000333333333333
  | 2, 3 => 0xffffffffaaaaffff000000000000000000000000000000000000000000000000ffff888888888888000000000000000000000000000000000000000000000000000055ff000055ff000000000000000000000000000000000000000000000000ffffff00cccccc0000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000777777770000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000fefefefe00000000
  | 2, 4 => 0xffffaa0000000000000000000000000000000000000000000000000000000000fefefefefefefefe00000000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000ffffff00ffffff0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000ffccffcceecceecc000000000000000000000000000000000000000000000000ffffffff0000aaaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa
  | 2, 5 => 0xff000000000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000f8f8f8f888888888000000000000000000000000000000000000000000000000ffaa000000000000000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ccccccccfcfcfcfc
  | 2, 6 => 0x33003300330033000000000000000000000000000000000000000000000000000000005555ffff000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000ffffffff0c0c0c0c0000000000000000000000000000000000000000000000000505050555555555000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000fffff0f0ccccc0c0
  | 2, 7 => 0xfffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ccccccccdddddddd000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000ffffffffecececec000000000000000000000000000000000000000000000000ffffffff44444444
  | 2, 8 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffccff00ffccff000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ccccffffccccffff0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000ffff0000ff000000
  | 2, 9 => 0xffeeffeeffeeffee000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a00000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fcfc0000fcfc0000
  | 2, 10 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000aaaaffffaaaaffff00000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffffffaaffffffaa
  | 2, 11 => 0xffccccccffcccccc0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 2, 12 => 0x4444444444444444000000000000000000000000000000000000000000000000ffffffffff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302c14094018200e004018180a0440180802004
  | 5, 0, 0 => 0x182c0f0604d400031081c1e0c500018162007831400060f8781e135000183a070c8314001c0d81c1e0c50001824070c831400060901c181a50000c0c0803865400030581c300c50000c0c0b0b8314000605858120f5000182a140604d400120383c181150001816100783140003058381a0c5
  | 5, 0, 1 => 0x2c660f1904540006058c41e0c50008c160107831400061803c18135000bc160706831400031701c1e2d5000185807078ad400061503c181350008c24070783140006058a41e0c5000a03a0707831400270302c0209500018240f0609940003030940204500018162407831400230581c12225
  | 5, 0, 2 => 0xfc0e0f0604d4000605854283250008c1607078c9400030101c000c50001816151e83140003058f87a0c500018163c1d831400030302c1c09500018740f0604d40003030e4700c500018160c0d0d9400061b81c1e0c5000181633190694000b078306c115000d40407078314002e1a01c1e0c5
  | 5, 0, 3 => 0x1816240606940003010041e4a5000181645060694000b1203c18115000181616078c9400030581c1e4950002c660f06045400060587c1e485000188e070783140006058581e4650002c8a0f06045400060583c184450000c860707831400030302c1e4250000c04070790540006059001e0c5
  | 5, 0, 4 => 0x181653078c940023058cc1e0c50008c16450783140028058cc1e0c5001481607078314002e058cc1e0c500018160f19145400230581c1e0c50014016070783140006058a81e325000189e0707831400060583c184e5000189a33078ad400032602c0209500018164b078c940006058cc320c5
  | 5, 0, 5 => 0x18160f190d94000605914122250302016550383d8000b198303411500018161f048f5400030302c0e5b50008c16010483d40006059687a0c50002c0e0f06165400030383c185850e15c04070783180003059581e0c50001816550f03d4000605950123d50001816240483d40006058581e0c5
  | 5, 0, 6 => 0x1816140618140006058901e325000181633078c940033078302611500018162a0606940006059141e3250000c10070792940006058583c0f5000700433078314000605858181a500018be072f0314005d2e01c1e0c5
  | 6, 0, 0 => 0x18d60b3503c18c003482c0e0f06045800030581c320c08b0000c0b039a01e3260000c0c0707830cec0001818020f3304d8000b3101c181a08b00038060e81c1e0c600018ba0b0383c64c00328180e0f0604d8000303004181a09b0000606320041e0c60000c0c630783026c000302caa07060698000605988020f1930000c610581c1e0c6
  | 6, 0, 1 => 0x1d80c0b0383c18c003a818160707831800060387c1e3209b000060b3a050181160002c0e0f06044e6c000302c0e0f061c9800710581c3e0f063000060b038781e11600018160707830e0c0001818de0f0604d800063702c0e0f0630000c0b0a81c181a60000c38020383c64c00019340e0f15845800063582c1e0c36b0000c6c0581c1e0c6
  | 6, 0, 2 => 0x1dc0c0b3183c18c00031f8160707831800280581c3e0f0630000c0b0383034736000b816070f83c18c00018189a071586980075058041e0c08b0000c6b0083c181360001816073e83034c000302c0e7c078318000b0383c64113db000067a0383c181360000c0c0707830f2c003c018160f061b580003030cc1e0c09b000ee0b0083c18116
  | 6, 0, 3 => 0x2100c0b0383c64c003b818164507831800270302c1e0c1330000607078c8261160001816161983c18c000302cd4830783180c0b010043e0f063800060b0383c188260001816810383c64c003b818160107999800064002c020f0630000c0b038c8347b6000183a070783026c003f81816010483d800770302c020c0d3000060605804080f6
  | 6, 0, 4 => 0x24416070783022c000302c0e0c0d2418008f3582c0e0d0630000c6b0581c320c60000c0c07078311cc00030480e0907831800770302cde0f0630000c0b078304c8d60000c0c8c0783116c000302cc407048898000605a280e0f063001120b0383c181160022016070783022c000302c0e0c0d21d800860302c0e0f0630010a060e81c1e0c6
  | 6, 0, 5 => 0x1dc0c0b1203c18c000301c660f0604d800030e1900e0f0630000c0b4d81c1e0c60000d34640383d32c00031b8163307831800061281c3e980630000c0b0383c18976002580c070783026c000302c0e0f0625580006058303494133000ee06058cc1e0c600018d64d0383c56c003b018164507831800930301c1e0c09b00016074903c18116
  | 6, 0, 6 => 0x1816010783128c00032841607078ad800062a01c1e0c09b000060b078304c1160001816a00f83c18c0001818169f078318005f0581c1e0c08b00112060581c181a60309404070f83c18e003b018163307831800880302c0e0c0d30013c5d0581c1e0c60000c0c071906826c000581c1e324e84580003031900e0f193000060b0383d329c6
  | 6, 0, 7 => 0x1dc1607078c822c000302c0e324e8698000b3103c182608b000062e0581c181a600018161f0783152c0000018164507831400060581c1e0c5430000c0b0383c18a760000c0ca60383c18c000302caa0f06099800a52e82c0e0f0630000c0b0383c18a460028c0c340383c18c003f818160f1909980003030480e0f06300144060383c18136
  | 6, 0, 8 => 0x2b416070783022c000302c2a0f060998007f0302d580f0630000606058303426600018d607078c826c00018940e9806045800062f82c0e0c0d3000fe060583c186d60001816010483cf6c00389ac160707831800030309558980630000c0b009501e326002ac0c0b0083c18c0001819540707831800061a01c1e0c09b00006280581c181a6
  | 6, 0, 9 => 0x1fc0c010783026c005a0181607078318000305a801e0c08b000060b0383c18b360001816550785018c00031880e5e07831800000302c480f062800fe060583d640c6001fc0cb15803c18c00018181609079b58007f0581c1e0c08b001420b0383c181160000c16af0783022c003a82c0e0f19045800000302c660f0628000c0b0f83c64ae6
  | 6, 0, 10 => 0x1dc0c0b0783172c000581d700f0604580003031341e2b133000506b0581c1e0c60000c0c010483c26c005b82c0e0f06045800060581c1e0c5b3000d2060583c1826600019000b0383c64c000302caa070483d8006b1702c0e0f063000068f05834182660000c0c0b0c8304cc005a818160707831800770302c0e320d30000c0b3103034266
  | 6, 0, 11 => 0x1816bf0383c18c00018700407078318007f4782c0e0d0630016e060581c181a6001fd7c0b0383c18c00030d00e0f4c03180006058041e0c5eb0000c0b078c84c7b600019780b0083c18c000182c1e3257045800062e82c0e0f06300006065d81c1e0c6001fc0c0b0383034c0003284160706069800060583c182639b00006060581c18ba6
  | 6, 0, 12 => 0x198a0b1983c18c00019c4160f06099800030302c64ae0d3000fe06059d0280c600019880b0383c18c0005b0c0e0f06045800060581c1e324a30000c0b07830da7b6001fc0c0b038781ec000302cd40f061ed80006358940e980630000606058141e0c60001816c20383c18c0060818160707831800c0030740e0f0630000cb1058cc1e0c6
  | 6, 0, 13 => 0x32c0c0b1983c18c000e0099407078318000603830349409b0000c0107830267b60001816010f83c64c003b81816010483d800880302c1e0c13300016c90383c1811600018160707830c0c00640180e0f0604d800c70302c0e1e07b0000c6b05a801e0c6000180e0f0604d1ac00018181e321304d8001c310080e0f0630000c0b0383d8c0c6
  | 6, 0, 14 => 0x18d60b078c95cc000181c1e0c09845800031402c1e0c1330000c0b078c93a2660001816330783056c000581c1e0c08b41800031702c1e0c13300006065603c181360033c0c0b0383c18c000182c0e0f67031800030303c186d09b000ec0605804120f60000c0c6a0783026c000581c3e0c0d045800cd0581c1e0c08b00198060581c1e0c6
  | 6, 0, 15 => 0x3580c070783026c00031340e0f159ed8000605b540e0f0630004e06058c01e0c60000c1601078c822c004782c0e0d061ed800060581c320c3db00006060383da8d36001880e0f0604c22c0005b480e0f060458000605874020f063001440b078304c11600018aa070783026c006882c0e0f060458007f0301c1e3209b000060607ac818136
  | 6, 1, 0 => 0x36816070783022c00018184a07020318007f0302c1e0c1330000ca10583c1826600019b20b0383034c0051018160c0d0998000605b280e0f19300006d805b5c1e0c6000181607078c97ac00688181607060698007f1702c0e0f0630000c150383c181360000c0c070606826c000581c1e0c4e845800770302c1e3213300006063201c1e0c6
  | 6, 1, 1 => 0x1dc16070783022c000302c0e0c4e8698000605804480f06300006060583c18dd6001fc460b0383c18c030302c04010483dc00dc0581c1e0c08b000060603864181360036c16070783022c000181816011906980006128740e0f063000ee060583c186d60001816011983c18c0001af80e0f0604d800063101c181a09b0012c06058041e0c6
  | 6, 1, 2 => 0xc0c0b1983c64c0003135b207078ad800da0302c0e0c0d30000c0b0383c18e06001d816070783022c003882c0e0f061ed800750581c1e0c08b0000606059bc1e3260037c16070783022c005b818160f060998000b03b781e0c08b0004e060581c120c6002880c0b0083c18c003b818160f5903180077032c5600f0630000c0b0387c12226
  | 6, 1, 3 => 0xa0160707830f6c000302dce0707831800033881c1e0c09b001cc060581c1e0c6000b8160707830f6c003b018160706069800e50302c0e0f063000060b038244411600019c80b0083c18c0047b681607068318000b0383c181171b000060605b881e0c6003840c0b038ec18c00031b8160706069800dc0302c0e0c0d30000c0b1a0041e0c6
  | 6, 1, 4 => 0x3b40c0b0383c18c000e018163307831800ec0301c1e0c09b000ee0b1983c181160001816eb0383c18c000302dd407078318000605b881e0c5eb0000c0b0383034e36001dc0c4d0383c56c00448180e0f0604d800030302c021a74b000060b078315c11600018161d0383c64c0074018160707831800770302c0e19063000161f078304c116
  | 6, 1, 5 => 0x1816f20383c18c006c8b816070783180c0b011540e0f0638000c5f0383c1813600018160707831e2c000302c0e33078c9800717802c0e0f0630000606058315c1a6002580c0b0383c64c00018181614063bd8000b0f83c280c08b00c0c02008e41e0c700019dc0b0383c18c00018a00e0f0604d800060587c181a133000062e0383c18136
  | 6, 1, 6 => 0x16330783022a00032840e0f0604d8000605804181a4a3000060b060684c116003dc0c0b0383c18c007b01816680783180006058041e0c46b0000c62078304c1360000d4a0b7a83034c0013818160107831800770302c660c0d300144060581c1e3260001816540383c64c000302d400f061ed800030101c1e0c7a3001e6060581c181a6
  | 6, 1, 7 => 0x1dc0c0b078304cc005b8180e0f0604d800060587c3c0f063000060b0083c18116002140c0b1983c18c000181816fb078318001c0101c3e0f06300006080581c1e996001dc500b0383c18c0001870100707831800030301df40c7cb0000ce40581c1e326001dc5c0b0383c18c000302c1e32571ed80006058cc1e0c09b001f0060583c18266
  | 6, 1, 8 => 0x3fc0c0b0383c18c000302c66090783180003058f8020f063000ec060583c18266001dc460b0383c18c00018184a0b00825800037f02c0e0f063001be060583c18266001fc16070606822c000302c0e0f062f5800fd0302c660f0630000006058cc181a50001816077e03c64c00031b8160f060998000605804aa0f0630000c0b228241e0c6
  | 6, 1, 9 => 0x26816070f83d32c000302c0e1f1d831800030302c122213300006be058041e0c60001816620083034c000387c1e0c0984580003828080e0f06300208060581c1e0c60000e06070783204c0001c04040707831800761182c0e0f063000060605806000f60002c0e680783022c000302c2a01078318005d058080e0f063000060605804181a6
  | 6, 1, 10 => 0x460b0383c18a000187004070606980006058480e0f0630000c0b4503c18266000181607078c91ac0001818162407831800860302c1e0c1330000c0b0083c187360000c0c0b008781ec000302c0e6806069800270302c0e0f193000d206058041e0c600018ba0b0383034c000302e0e0707831800034782c020d0630000c0b078c95d066
  | 6, 1, 11 => 0x18d7010383c18c000182c0e0f1904580c6b0581c080f06380006060583d646d6000181633078317ac0005a040e0f06045800030302c1e3236b000160706068227b60001817080383c18c004d174160707831800770302c1e32573000f006058041e0c60001816071906928c000302c020f191ed800062f82c0e98063000000605854280c5
  | 6, 1, 12 => 0x1816070783220c003b818161607831800030302c020f87b0000d0e0581c1e0c6002200c0b0083c18c000302c0e0f06435800038602c020f06300126060581c1e0c60001816550383c64c0001a3c1607858318010a0302c0e0f0630000cd90383c181360000c0c0b07ac864c000181962b0078c9800060581c1f09063000060b0101c760c6
  | 6, 1, 13 => 0xc0c0b00c4c18c0001af81607078c980006059880e320d3000ee0605c481e0c60302016070f83c18e00018080e0f06129800030302c1e0c5cb000fe0b078304c1160001a220b0383c18c000302c480707831800da0301c1e0c09b018ae0b0101c1e0c70001816150383c64c00018181607190698000303830341308b0000c0b4081c181a6
  | 6, 1, 14 => 0xc0b0b03c18a003b8181601078c9800030302c0e0f24300007011701c1e0c6001fc0c0b060684cc000181816740a0c98009a3582c0e0f4cb0000c0b0383c6473600018d60b038ec18c000302c0e09111ed800000302c3e1e07a800d2060581c1e3260002c02540783022c00031b80e0f0604d800034782c0e0d193000060b7a83c19146
  | 6, 1, 15 => 0x1816070783234c000181816010483d800750581c181a08b000061c0103c182660000c0c0b0783232c00031acc807078318000605c60020f0630000ca1058041e0c60001816012a03034c008b818160707831800060581c1e0c8b30000606588e41e0c6001dc16070606822c0001818160f06455800062e82c1e0c13300006251701c1e0c6
  | 6, 2, 0 => 0xd4af50783026c00030941633078318007f0e0080e0f0630000d220581c1e0c60048416070783022c000302cc4010483d800060581c1f2006300110060581c1e3260047c0c0b0383c18c00018181601048f58000b078304c113db00110070783026116004780c0b0383c18c000182c0e0f064758011c0302c0e0f0630000c0b0383c191b6
  | 6, 2, 1 => 0xc0c0b930f418c0001818160f061b580006059881e32133000064c058041e0c6001d80c0b0382444c003b818160f062b9800060581c1e0c92b000061c0383c192460002c021f0783022c000302c0e0f06235800030302c1e32133000060f06098261160000c0c070783246c000302c181a131ed800000302c540f06280016070783128116
  | 6, 2, 2 => 0x1d4160f0609822c0003188020f0604d8000b0383c18115eb00007290581c1e0c6001dc160f0609822c000e0080e0f061ed800350302c0e0f0630000c0b311a81e0c60001816741983c18c000302c0f280783180006058043e0c0d300051270581c1e0c6003340c0b0083c18c000302cc61f07831800030581c1e0c08b000fe070783026116
  | 6, 2, 3 => 0x18172d0383c18c003b018160107831800060581c1e0c43b0005d2c0581c1e0c60000c0c0b0099834c003c018160707831800030302cc60c0d3000ee06058041e0c60001c1e0c09844f6c000302c02540483d800dc0302c020f0630000c0b0383034bd60001a560b0f83c18c003b818160c0d0998012a0302c0e0f0630000c5d0383c18136
  | 6, 2, 4 => 0x2880c0b078c84cc000302c660f06119800770e0080e0f0630000c0b504c81e0c600018160107831c6c000e3700407078318000605854660f0630000606058cc181a601818100b038241ee00031ae620707831800060581c3e320d30019a060581c1e326004c00c0b0383c18c000302c0e0f064bd800030302cde0c0d30000c0b9701c1e0c6
  | 6, 2, 5 => 0x181607078c8e4c003b818173507831800060581c660c0d3000ee060581c1e3260001816010f8241ec006e0181607078c9800770383c181308b000ec060581c1e466000181654078f418c000302ca80f061b580006058cc1e0c19300268060583c182660001816021983c18c00031880e0f1904d800060581c1e0c99b0000c0b2d0041e0c6
  | 6, 2, 6 => 0x1fc0c0b0083034c009c818160707831800060587c1e32133000fefe0581c1e0c6000181607078c9c6c009c0181607078c9800060e81c1e0c15b0018e060581c1e0c6002680c0b1983c18c00018180e98064dd800a20302c0e0c0d3000ec060581c1e3260001816540383034c000302c0e0f064d9800060583c18265eb0000c0b0083c18a76
  | 6, 2, 7 => 0xc0c0b190684cc000302c0f3c07831800760302c0f3b063000ee060583c183660000c0c0b0b03c18c003f818163307831800770302dc40f063000061c010041e0c600018161f0785064c000302c3e0f1e8318000605804d00f063000ee06058cc1e326001fc0c0b2283c18c000302c3e0f061b5800030302c02090d3000060605ce8181a6
  | 6, 2, 8 => 0x7f0302c0e320d30000c0b0b01c1e0c60000c0c0b5903034c000302c360707831800030302c1e6636b00006060581c450f6000000c0b078306ca0001818160c0d1b5800030083c181308b0181602009501e0c70001816810083c18c000302c020c0d1ed800000302c660f1928000c0b03830348d6
  | 7, 0, 0 => 0xc6e0581c1e0c60000c0c0b0081c120f70000e7e060581c1e0c70000c0cb10383c1813700000ee060581c1e0c60000c0c0b9f01c1e0c7001fc0c0b03bd41e0c70000c0c0b9e81c1e0c700278060b0383c18117001fc0c0b0081c1e0c70000c0c0b0083c280c70000c0c0b0383c188d70021406060581c181a70000c0c252681c1e0c70000c16070483c181170001816070f83c18997
  | 7, 0, 1 => 0xd4a060581c181a70000c0c070783026f97000000c0b0383c18e360000c16075803c181170000c16020383c189970000c16070783132117001fc06060581c1e327003d806060581c1e0c700018d60b0383c181370000c0c0b03824181a700000ec060581c1e0c600018160707830567b700000ea060581c1e0c60000c160707a601811700000d60b0383c1811600001be060581c1e0c6
  | 7, 0, 2 => 0xe060b0383c181170000c0c0b03ac0181a70000c0c0b9301c1e0c70001816010383c187b7002200c0b0383c181370000d1e060581c1e327001dc0cb10581c1e0c70000c0c0b03831321a70000c0c0b0383c642670000006060583c18ae600018d60b038241e0c7000000c0b0f83c182660000c0c4d0581c1e3270000c38060583c182670000006060581c12226000000c6b0581c181a6
  | 7, 0, 3 => 0x1dc0606058041e0c70000c0c0b0383c283270000c0c0b0383c19427000000c0b0f83c280c60000c0d41058041e0c700018d60b0383d300c70000c0c0b0101c1e0c70000006a505bd41e0c6001fc38060581c1e0c7002940c6b0581c1e0c70000c0c0b0383c186d70000c0c0b3501c1e0c7001a406060581c1e0c70000c0c0b0383c1811700000ee06058cc1e0c60000c0d400581c1e0c7
  | 7, 0, 4 => 0xc0c0b0383c194470000c0c0707830cc1370001816026501c1e0c70000c0c0b0083c181a70000c0c0b00b5c1e0c70021406060583c182670001816620383c183270000c1607a183c18117001dc0c0b0383c182b70000db0060581c1e0c70001816620101c1e0c70000c0c010383c181370000c0c0b078304c13700018d60b0383c189970032cee060581c1e0c700000060b078304c116
  | 7, 0, 5 => 0x700c0b0383c187b700214fe060581c1e0c7000184a0b0387c1e0c7000000606058041e0c60000c0d450581c1e0c70000c0c0b0483c182670022006060581c1e0c7001fc0c0b0383c181370000d34060581c1e0c700000fe0b0383c181160000d1e060581c1a0c70029512060581c1e0c7000000006058cc1e0c50000d7c060581c1e0c700000060605830342660028cfe060581c1e0c7
  | 7, 0, 6 => 0xc0b039a01e0c60000006068081c1e0c6001fc0c0b038241e0c70000c0c0b038101e0c70000c0d310581c1e0c7000000c5d0581c1e0c60051c060b0383c18117000000c0b310041e0c60000c0c0b07a6018267000000c6b0583c182660000d4a060583c18267000000606a301c1e0c6001dc0c0b03bd41e0c700000fe060581c181a6001dc0c0b0081c1e0c7002680c0b3101c1e0c7
  | 7, 0, 7 => 0x1816740387c1e0c70000c0cb1058041e0c700000160707830227b6001fc0c0b0383d300c70051c06060581c181a7001fd4a060581c1e0c70000c0c0b0383c19027000000c070f83c18136001dc06060581c1e3270000c4a0b0383c1811700000061c0101c1e0c60000c38060383c181370000c0c2505ab01e0c70000d4a8f0581c1e0c70000c0c0b0783132267001dc0c0b0383c18667
  | 7, 0, 8 => 0x71b8060581c1e0c700000069a0581c1e9960000006060581c760c60000108060581c1e0c60000006070783026116000000c0b03830347b6002dc06060581c1e0c70052406060581c1e0c70000c0c0b0383c191470000c0c250581c181a70000c50060581c1e0c70000c0c0b0383c641a70000c0c2e0581c1e0c700018160707830267b70001816070f83c1a0c70000c0c0ba401c1e0c7
  | 7, 0, 9 => 0x18160707a60187b7002692c060581c1e0c7002940c0b0383c187b700000060603830341360000006063201c1e0c6000000c0b3101c1e3260000c0c0b078304d4a700018d6250581c1e0c7000189a0b3101c1e0c70000c160707834181170000c16740383c181170000d1e060581c1e0c7001dc38060581c1e0c70001816070483c187b70000006060581c1e3260181816020081c1e0c8
  | 7, 0, 10 => 0xc0c0ba701c1e0c70000c0c0b00bd41e0c7000000c6b0383c181360000d4a060383c181370000c0cb10581c1e327001dc0c0b0383c18137000000c0b009501e0c60000c0c0ba681c1e0c700000ee0b0383c181160001816620383c182270000298060581c1e0c60027806060383c181370000e96060581c1e0c700000fe060583c182660000c0c0b5001c1e0c70000c0c0b3a01c181a7
  | 7, 0, 11 => 0x1dc0c0b038241e0c70001816020387c1e0c70000c0c080581c1e0c70000c0c075803c181370001816070f83c181170000ea0060581c1e0c7003f4ee060581c1e0c700000ee060581c181a60000c0c8c0383c181370000c0c0707831321370000c0d4f0581c1e0c700018d60b0383c1a0c700018d60b3a01c1e0c70000c0c0b0383c64ae700214ee060581c1e0c700000ea0b0383c18116
  | 7, 0, 12 => 0xc0c0b6b81c1e0c70000c3806058041e0c7001d806060581c1e0c7002680c0b0387c1e0c70000c160707830641170037c06060581c1e0c7001fc0c0b1a01c1e0c70000c16020383c181170000c0c6e0581c1e0c7001fc0c250581c1e0c70000c0c0b0383c655170051cfe060581c1e0c7000000c0b078304c7b6001d80c0b038241e0c70001816070f83c183270000c0c250583c18267
  | 7, 0, 13 => 0xc0c0b0383ea80c70000c0c0707830268b70000c0c0b038641e0c7018181602038241e0c80000c0c0b03830355370001816620383c181a70000c0c0b03830641a70000c0c0707b50181370000c0c0b0101c181a70000c0c0b03bd41e327001dc0c0b0383c18bd70000c0c0b0081c1e3270000c0c0b03830341170000c0c0b0383c195270000c0c0b3a03c18267000000c0b0087c1e0c6
  | 7, 0, 14 => 0x6069881c1e0c6002140606058041e0c7000000c0b0383c18bd6001fc0c0b0383e760c7000184a0b0383c187b7001dc0606058cc1e0c70000c0c0b038303544700000ee060583c182660000c0c0b0083c1813700018d60b0383c181170000c0c0b0383c1956700000060b0083c18116001fc0c0b3a01c1e0c70000c0cb105ac01e0c70055406060581c1e0c70000d340b0383c18117
  | 7, 0, 15 => 0xc16070783023577000000c0b0387c1e3260000c0c4d0581c1e2b70000c16070783023027000000606059bc1e0c60000c38060581c1e3270000c0cb10581c1e0c70000c0c0b008241e0c70000c0c250383c18137001dc0c0b0e81c1e0c70000c0c0b0383034e97000000606058041e666001fc0c0b0383c188d700000060605804181a60000006060598c1e0c60000d34060581c181a7
  | 7, 1, 0 => 0x1dc0c250581c1e0c700000060b0383c641160000c0c0b07830642670000c1607078304c117001fc06060581c181a70000c9a0b0383c181170000c0c0b0103c182670001816070f83c182270051cee060581c1e0c70032c06060581c1e0c7001dc0c0b038cc1e0c70000c0c0b0083d300c70001816740383c187b7003d8fe060581c1e0c7001fc060b0383c18117000000606058cc1e0c6
  | 7, 1, 1 => 0xc0c250581c120c70000c0c0b0081c1e0c70000c0c0b038241e3270000144060581c1e0c60000d34060583c182670000006060581c641a60000c16070785018117000000c0b038cc1e0c60000c16070783044117001fc0c0b0101c1e0c70000c0c0b03830342670021406060581c1e3270000d1e0b0101c1e0c70000c0c0b0383c641370000c0c0b0383c195170000c0c5d0581c1e0c7
  | 7, 1, 2 => 0x18160707830647b700000060605804120f60001816020383c187b70000c0c0b038781e0c700000fe06058041e0c60000c0c0b0383c18ef7001fd34060581c1e0c70000c38060101c1e0c70023c0c6b0581c1e0c70000c0c0b0383d303270056406060581c1e0c70000c0c0bac01c1e0c70001816620081c1e0c7001dc0c0b3a01c1e0c70000c0c0b03c001e0c70000c0c0b0383c19247
  | 7, 1, 3 => 0x6060583c64266000700c0b3101c1e0c7002680c0b0383c187b70000c0d5b0581c1e0c70000c0c25058041e0c70000c0c0b0383c190f7000004e060581c1e0c6001d4060b0383c181170000c38060581c1e0c7001dc060b0383c181170000c9a2e0581c1e0c70051c0606058041e0c70000c0c070783026117001fc06060583c182670000c0c0bad01c1e0c70001816070f83c181a7
  | 7, 1, 4 => 0x1dc0c0b0383c1832700019620b0387c1e0c7000000c0b2a81c1e0c6001dc0c0b0101c1e0c700000fe060581c1e3260000006060583d640c6001fc0c0b0383c1826700000060b0383c181160000c0c0b0783044267001dc0c0b0383c184670000006060583c186d6000000c0b0383034946000000c0b0083c187b6001dc06060581c181a70000c16070783034117000000c0b0383c188d6
  | 7, 1, 5 => 0x1dd34060581c1e0c70000c0c0b0383c195d700000d2060581c1e0c600000068f0581c1a0c60000c0c0b03be81e0c70000c38062681c1e0c70051c06060581c1e3270000c0c0b038241e0c7001fc0c0b0383c280c70000eb8060581c1e0c7000000c0b0a81c1e0c6003f406060581c1e0c70000006060581c181a60000c0c0b3a0041e0c70000c0c0b078304ca970001816012a01c1e0c7
  | 7, 1, 6 => 0xc0c0b07830342670001816744081c1e0c70001816010387c1e0c70000c0c0b0383c18bd700018160707830447b70001816620383c18997001dc06060583c18267003d80606058041e0c7002940c0b3101c1e0c70000c0c0b03c2c1e0c7000000c0b0383c647b600000ee06058041e0c60000c0c0b078304d5e7000000606059d0280c6000000c0b0383c187360000006060581c3c0f6
  | 7, 1, 7 => 0xee060581c1e326001dc0c0b0383c182670000c0c0b0383c18f470000c0c0b0083c7a0c7001fc0c0b0383c181a70000c0c0b010041e0c7000184a800581c1e0c70000006060583c182660000c0c0b0083c186d7001d8fe060581c1e0c70000c0d5f0581c1e0c7000000c0b0383c649d60000c0c0b930041e0c7001dcfe060581c1e0c70000c0c0b3a01c1e3270000c0d030581c1e0c7
  | 7, 1, 8 => 0x19a060581c1e0c6001fc0606058041e0c70000c38060581c181a70000c0c0b0101c1e3270000e0a060581c1e0c70000c0c0b0383c656170000c0d2b0581c1e0c700018160707830347b70000006060583c64ae60000c0c0b03830cc1a70058006060581c1e0c70000d3406058041e0c7000700c0b0387c1e0c700000060605a801e0c60000c0c0b0081c181a700000fe060581c1e0c6
  | 7, 1, 9 => 0x606058041e326001d8ee060581c1e0c7001fc0c0b039a01e0c70000c0c0b0083c182670000144060583c182660000c0c0b3a01c1e0c700001a2060581c1e0c60001816070f8241e0c7000000c0b0387c181a6
  | 8, 0, 0 => 0x1816620383c18c0001818160707831806060581c1e0c0d39dc06060581c1e0c70181816070785018e030302c0e0f06089c068f0302c0e0f06380006060581c1e326018181607078304ce7f01818160707831c00030302c020f06300d34060581c1e0c70181816070783064e030302c040707831c06060581c1e0c08b800ee060581c1e0c6
  | 8, 0, 1 => 0x18160707830f6d4701818160707831c007f0302c0e0f06300006060583c1826601818160707a6018e030302c0e0907831c00030302c0e0c0d321406060581c1e0c70000c16070783022c000302c0e1f078318061c0302c0e0f06380c0c0b0383c186670181816077a83c18e030302c020707831c06060581c1e0c15b80c0cb10581c1e0c7
  | 8, 0, 2 => 0xc0c0b3a01c1e0c7
  | 9, 0, 0 => 0x6060581c1e0c6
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
  | 0, 0 => 0x1c387839861e0000000000000000000000000000000000000000000000000000ffc0003ff80000000000000000000000000000000000000000000000000000000038003806000000000000000000000000000000000000000000000000000000000771c001dc7000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000e000003e000000000000000000000000000000000000000000000000000000001c3879f9861e70000000000000000000000000000000000000000000000000000387060071c18
  | 0, 1 => 0x387060071c180000000000000000000000000000000000000000000000000001c000039800000000000000000000000000000000000000000000000000000000380000070000000000000000000000000000000000000000000000000000000000071c0001c7000000000000000000000000000000000000000000000000000e03f803e07e000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000038777c071ddf000000000000000000000000000000000000000000000000000e00071fe001c7
  | 0, 2 => 0xe04081c6082070000000000000000000000000000000000000000000000000001c3879c0001c70000000000000000000000000000000000000000000000000001fbf7e0071c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc07fc1f81ff000000000000000000000000000000000000000000000000000e03f800001c00000000000000000000000000000000000000000000000000000003fffc007fff0000000000000000000000000000000000000000000000000001c38780000000
  | 0, 3 => 0x1c38780000000000000000000000000000000000000000000000000000000000000071c0001c7000000000000000000000000000000000000000000000000000e03f800001c00000000000000000000000000000000000000000000000000000ffff803fffe00000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000fc78f9ff8e3e70000000000000000000000000000000000000000000000000000387060071c1800000000000000000000000000000000000000000000000000003b8f9c0763e7
  | 0, 4 => 0xffc7060071c18000000000000000000000000000000000000000000000000000e3c787c679e1f000000000000000000000000000000000000000000000000000e3bf863e77e180000000000000000000000000000000000000000000000000001c3879c000000000000000000000000000000000000000000000000000000000ffc00000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0007ffe001ff0000000000000000000000000000000000000000000000000001c38780000000
  | 0, 5 => 0xffc7060071c18000000000000000000000000000000000000000000000000000e000003e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e03ff1c001dc7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000ffc0003ff8000
  | 0, 6 => 0x3f000001c00000000000000000000000000000000000000000000000000000e3c787fffffff000000000000000000000000000000000000000000000000000ffff800000000000000000000000000000000000000000000000000000000000e03f8000000000000000000000000000000000000000000000000000000000001c38780000000000000000000000000000000000000000000000000000000000ffff8e3fffe380000000000000000000000000000000000000000000000000001c387800000000000000000000000000000000000000000000000000000000001c00000000000
  | 0, 7 => 0xffc00001f80000000000000000000000000000000000000000000000000000001f800039f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c387800000000000000000000000000000000000000000000000000000000000387060071c180000000000000000000000000000000000000000000000000001c387801801e000000000000000000000000000000000000000000000000000000380038060000000000000000000000000000000000000000000000000000000007000001c00
  | 0, 8 => 0xe03f800007e00000000000000000000000000000000000000000000000000000000071c0000000000000000000000000000000000000000000000000000000001c387800001c0000000000000000000000000000000000000000000000000000e3c7863ffffff000000000000000000000000000000000000000000000000000e000003e00000000000000000000000000000000000000000000000000000000e3c7f60679fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0071c0001c7
  | 0, 9 => 0xe03f800000000000000000000000000000000000000000000000000000000000e3c7863fffe38000000000000000000000000000000000000000000000000000e03ff1fe07fc7000000000000000000000000000000000000000000000000000ffc0003ff80000000000000000000000000000000000000000000000000000001c380800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f8e0007e38000000000000000000000000000000000000000000000000000ffff8e3fffe38
  | 0, 10 => 0xe387060071c180000000000000000000000000000000000000000000000000001c0787f981e1f0000000000000000000000000000000000000000000000000001c3879c0001c70000000000000000000000000000000000000000000000000001c3879c0000000000000000000000000000000000000000000000000000000001c38780000000000000000000000000000000000000000000000000000000000e3800000700000000000000000000000000000000000000000000000000000001c38080000000000000000000000000000000000000000000000000000000000e000000000000
  | 0, 11 => 0xe3bf860071c180000000000000000000000000000000000000000000000000000007000001c00000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000e03f803e00000000000000000000000000000000000000000000000000000000fc78883f8e2200000000000000000000000000000000000000000000000000001fbf7fc071c18000000000000000000000000000000000000000000000000000003fffff8ffff0000000000000000000000000000000000000000000000000001fff8001ffe00
  | 0, 12 => 0x1fc07fc1f81ff00000000000000000000000000000000000000000000000000000007000001c0000000000000000000000000000000000000000000000000000ffc07fc000000000000000000000000000000000000000000000000000000000e000003e000000000000000000000000000000000000000000000000000000001c387839861e0000000000000000000000000000000000000000000000000000e03f800000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000e04081ff8e3e7
  | 0, 13 => 0x1c00003980000000000000000000000000000000000000000000000000000000ffc0000070000000000000000000000000000000000000000000000000000000e3c7860679e18000000000000000000000000000000000000000000000000000e03fffc007fff000000000000000000000000000000000000000000000000000ffc00000000000000000000000000000000000000000000000000000000000001c387839861e0000000000000000000000000000000000000000000000000000ffffffc0700000000000000000000000000000000000000000000000000000001c387800001c0
  | 0, 14 => 0xffffffc071c18000000000000000000000000000000000000000000000000000ffffffc071ddf000000000000000000000000000000000000000000000000000ffffffc007fff0000000000000000000000000000000000000000000000000001fbf7e39f7df80000000000000000000000000000000000000000000000000000000003ff8000000000000000000000000000000000000000000000000000000ffff8e0071c18000000000000000000000000000000000000000000000000000ffc0003ff80000000000000000000000000000000000000000000000000000001fc00e3fffe38
  | 0, 15 => 0xffffffc0001c7000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000fc78f9c0001c70000000000000000000000000000000000000000000000000000387063e77e180000000000000000000000000000000000000000000000000000000003ffffff000000000000000000000000000000000000000000000000000ffc0063ff80180000000000000000000000000000000000000000000000000001fc071c1f81c7000000000000000000000000000000000000000000000000000ffffffc679e18
  | 1, 0 => 0xfc78f9c0001c7000000000000000000000000000000000000000000000000000ffffffc678000000000000000000000000000000000000000000000000000000fffffffe07e00000000000000000000000000000000000000000000000000000ffc071c0001c70000000000000000000000000000000000000000000000000001c38780000000000000000000000000000000000000000000000000000000000003fffc007fff0000000000000000000000000000000000000000000000000001fbf7e0000000000000000000000000000000000000000000000000000000000e3bf860000000
  | 1, 1 => 0xffc7063ff9c180000000000000000000000000000000000000000000000000001fffffc1fffff0000000000000000000000000000000000000000000000000000000003fffe380000000000000000000000000000000000000000000000000001ff87ff9fe1ff0000000000000000000000000000000000000000000000000001c007801801e0000000000000000000000000000000000000000000000000000e03f800601e00000000000000000000000000000000000000000000000000000fff8780000000000000000000000000000000000000000000000000000000000ffffffc1f81ff
  | 1, 2 => 0x3e77e18000000000000000000000000000000000000000000000000000ffc071c0000000000000000000000000000000000000000000000000000000000000003f8e220000000000000000000000000000000000000000000000000000fc78f9c000000000000000000000000000000000000000000000000000000000ffffffc1f9dff0000000000000000000000000000000000000000000000000001c387800061e0000000000000000000000000000000000000000000000000000ffffffc001c000000000000000000000000000000000000000000000000000001c38780000000
  | 1, 3 => 0x3871f8061c7000000000000000000000000000000000000000000000000000fffffffff8000000000000000000000000000000000000000000000000000000ffff8e0000000000000000000000000000000000000000000000000000000000003f8e0007e380000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000ffc071fff81c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000001c00
  | 1, 4 => 0x39861e7000000000000000000000000000000000000000000000000000e007003e01c00000000000000000000000000000000000000000000000000000fff8783ffe1e00000000000000000000000000000000000000000000000000001fc07ffffe3ff000000000000000000000000000000000000000000000000000fffffffe07fc7000000000000000000000000000000000000000000000000000ffffffc679e1f000000000000000000000000000000000000000000000000000e03ff1c0001c70000000000000000000000000000000000000000000000000001c387839861e0
  | 1, 5 => 0x1c3879f9861e70000000000000000000000000000000000000000000000000001c38083986020000000000000000000000000000000000000000000000000000ffffffc001c180000000000000000000000000000000000000000000000000000038003806000000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000e038003e060000000000000000000000000000000000000000000000000000000387060071c180000000000000000000000000000000000000000000000000000000003f88000
  | 1, 6 => 0xffffffc000000000000000000000000000000000000000000000000000000000003ffffffffff000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000ffffffc070000000000000000000000000000000000000000000000000000000003fffc007fff000000000000000000000000000000000000000000000000000e3c7f7c679fdf000000000000000000000000000000000000000000000000000fc3ff83f87fe00000000000000000000000000000000000000000000000000000038003806000
  | 1, 7 => 0x1fbf7e00001c0000000000000000000000000000000000000000000000000000ffc0003ff80000000000000000000000000000000000000000000000000000000000003f8e3e7000000000000000000000000000000000000000000000000000fc3ff9c000000000000000000000000000000000000000000000000000000000003f003807c00000000000000000000000000000000000000000000000000000fc78f9ff8e3e7000000000000000000000000000000000000000000000000000e3c787c071c180000000000000000000000000000000000000000000000000001c00000000000
  | 1, 8 => 0xffffffc0001c7000000000000000000000000000000000000000000000000000000071ff8e3e7000000000000000000000000000000000000000000000000000fc3ff83e07e00000000000000000000000000000000000000000000000000000e03ff1c001c000000000000000000000000000000000000000000000000000001c3fffc007fff0000000000000000000000000000000000000000000000000001fbf7e0071dd8000000000000000000000000000000000000000000000000000ffffffc1fffff000000000000000000000000000000000000000000000000000fffffffe77e18
  | 1, 9 => 0xffffffc1f8038000000000000000000000000000000000000000000000000000003fffc007fff000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000ffffffc0701c7000000000000000000000000000000000000000000000000000fffffffff9c18000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000001c3fffc000000000000000000000000000000000000000000000000000000000ffc07fc1f81ff
  | 1, 10 => 0x1c00003980000000000000000000000000000000000000000000000000000000ffffffc1f8000000000000000000000000000000000000000000000000000000e03f8000000000000000000000000000000000000000000000000000000000001fc07fc1f81ff000000000000000000000000000000000000000000000000000000071c0001c7000000000000000000000000000000000000000000000000000e03f800007e00000000000000000000000000000000000000000000000000000ffffffc0001c00000000000000000000000000000000000000000000000000000000003e07e00
  | 1, 11 => 0xffffffc0000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000000e3c787c679e1f000000000000000000000000000000000000000000000000000ffff800000000000000000000000000000000000000000000000000000000000ffffffc0061e0000000000000000000000000000000000000000000000000000ffc7060000000000000000000000000000000000000000000000000000000000e03ff1c000000000000000000000000000000000000000000000000000000000fff879fffe1e7
  | 1, 12 => 0x1ff87fc1f81ff000000000000000000000000000000000000000000000000000ffffffc071c18000000000000000000000000000000000000000000000000000ffc777c071ddf000000000000000000000000000000000000000000000000000fc3ff8000000000000000000000000000000000000000000000000000000000000000039861e00000000000000000000000000000000000000000000000000001c38783f8e3e7000000000000000000000000000000000000000000000000000ffffffc071c180000000000000000000000000000000000000000000000000000000003ffe3ff
  | 1, 13 => 0xe04081c608207000000000000000000000000000000000000000000000000000ffc00001f8000000000000000000000000000000000000000000000000000000ffffffc608207000000000000000000000000000000000000000000000000000ffffffc1f81ff000000000000000000000000000000000000000000000000000003f000001c00000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000071c0001c7000000000000000000000000000000000000000000000000000ffc7060000000
  | 1, 14 => 0xffffffc007e00000000000000000000000000000000000000000000000000000fffffff9861e70000000000000000000000000000000000000000000000000001c0000398000000000000000000000000000000000000000000000000000000000007fc0001ff000000000000000000000000000000000000000000000000000ffffffc0001c70000000000000000000000000000000000000000000000000001c387800000000000000000000000000000000000000000000000000000000000000003e07e00000000000000000000000000000000000000000000000000000ffc0000000000
  | 1, 15 => 0xffffffc0001ff000000000000000000000000000000000000000000000000000ffc0003e00000000000000000000000000000000000000000000000000000000fffffff9f7df8000000000000000000000000000000000000000000000000000ffff8e0071c180000000000000000000000000000000000000000000000000001c38f9f9863e70000000000000000000000000000000000000000000000000001fc77fc1f9dff0000000000000000000000000000000000000000000000000000380060070018000000000000000000000000000000000000000000000000000ffffffc000007
  | 2, 0 => 0x1c3f780001c000000000000000000000000000000000000000000000000000001c38080000000000000000000000000000000000000000000000000000000000ffff863fffe18000000000000000000000000000000000000000000000000000ffffffc1881e7000000000000000000000000000000000000000000000000000e03ffffe07fff000000000000000000000000000000000000000000000000000003f800007e00000000000000000000000000000000000000000000000000000e03f803e07e000000000000000000000000000000000000000000000000000000387760071dd8
  | 2, 1 => 0xfc78883f8e220000000000000000000000000000000000000000000000000000e3bf80007000000000000000000000000000000000000000000000000000000000000039f7df8000000000000000000000000000000000000000000000000000fc00003f800000000000000000000000000000000000000000000000000000000380000070000000000000000000000000000000000000000000000000000000ffffffc07801f000000000000000000000000000000000000000000000000000000071fe07fc7000000000000000000000000000000000000000000000000000e03f800000000
  | 2, 2 => 0xffc071c0701c70000000000000000000000000000000000000000000000000000000003ffe1e0000000000000000000000000000000000000000000000000000e3c787c679e1f000000000000000000000000000000000000000000000000000000787c001e1f00000000000000000000000000000000000000000000000000003800000700000000000000000000000000000000000000000000000000000001c38783980000000000000000000000000000000000000000000000000000000e3800000700000000000000000000000000000000000000000000000000000000038f9ff8e3e7
  | 2, 3 => 0xffffffc007fff000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000003fffc007fff000000000000000000000000000000000000000000000000000ffff800071c000000000000000000000000000000000000000000000000000000000003fffe000000000000000000000000000000000000000000000000000000000003ffffff000000000000000000000000000000000000000000000000000e3c7060679c180000000000000000000000000000000000000000000000000001fbf7fc000000
  | 2, 4 => 0xffc00000000000000000000000000000000000000000000000000000000000001fbf7ff9f7dff0000000000000000000000000000000000000000000000000000000003ff81c70000000000000000000000000000000000000000000000000001fffffc1fffff0000000000000000000000000000000000000000000000000001fc07fc1f81ff000000000000000000000000000000000000000000000000000e3bf860071c18000000000000000000000000000000000000000000000000000ffffffc0001c7000000000000000000000000000000000000000000000000000000071f9861e7
  | 2, 5 => 0x3e000000000000000000000000000000000000000000000000000000001fbf7fc071ddf0000000000000000000000000000000000000000000000000001c38780000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000fc38783f861e0000000000000000000000000000000000000000000000000000fff87800001c0000000000000000000000000000000000000000000000000000ffc00e3ff803800000000000000000000000000000000000000000000000000003870639f7df8
  | 2, 6 => 0x1c4079c1881e70000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000001c3879f9861e0000000000000000000000000000000000000000000000000000ffffffc071c18000000000000000000000000000000000000000000000000000e3c7863fffe380000000000000000000000000000000000000000000000000001c38780000000000000000000000000000000000000000000000000000000000e03f803e07e00000000000000000000000000000000000000000000000000000fff8780070000
  | 2, 7 => 0xfff8003ffe000000000000000000000000000000000000000000000000000000e038003e06000000000000000000000000000000000000000000000000000000003871f8061c70000000000000000000000000000000000000000000000000000387063fffe3800000000000000000000000000000000000000000000000000003870600000000000000000000000000000000000000000000000000000000001c3879f9861e7000000000000000000000000000000000000000000000000000ffffffc071dd8000000000000000000000000000000000000000000000000000ffffffc071c18
  | 2, 8 => 0xfffffff9861e0000000000000000000000000000000000000000000000000000e03f803e07e00000000000000000000000000000000000000000000000000000e3bf803e77e00000000000000000000000000000000000000000000000000000e038803e0620000000000000000000000000000000000000000000000000000003bfffc077fff00000000000000000000000000000000000000000000000000000000001f81ff000000000000000000000000000000000000000000000000000fc3ff9ff87fe7000000000000000000000000000000000000000000000000000ffc0003e00000
  | 2, 9 => 0xe3bff7fe77fdf0000000000000000000000000000000000000000000000000001f870639f1c180000000000000000000000000000000000000000000000000001c3ffff987fff000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000ffc0703ff81c0000000000000000000000000000000000000000000000000000e007800601e00000000000000000000000000000000000000000000000000000ffffffffffe000000000000000000000000000000000000000000000000000001f800039f0000
  | 2, 10 => 0x71c0001c70000000000000000000000000000000000000000000000000000038f9c0063e7000000000000000000000000000000000000000000000000000fffffffff81c7000000000000000000000000000000000000000000000000000003fffc007fff0000000000000000000000000000000000000000000000000001c387839861e0000000000000000000000000000000000000000000000000000e3c0000678000000000000000000000000000000000000000000000000000000ffc0003ff8000000000000000000000000000000000000000000000000000000fffff1fffffc7
  | 2, 11 => 0xe387063e71c18000000000000000000000000000000000000000000000000000000001c0000070000000000000000000000000000000000000000000000000001fc00e01f8038000000000000000000000000000000000000000000000000000fffff83ffffe0000000000000000000000000000000000000000000000000000ffbffe3ff7ff8000000000000000000000000000000000000000000000000000e007003e01c00000000000000000000000000000000000000000000000000000ffffffff87fe00000000000000000000000000000000000000000000000000001c3f783987de0
  | 2, 12 => 0x387060071c18000000000000000000000000000000000000000000000000000fffffffe00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9d3a7c39a69f0000000000000000000000000000000000000000000000000000ffe4413ff9104000000000000000000000000000000000000000000000000000b9bbbefb36efb00000000000000000000000000000000000000000000000000066dff3dedffcf000000000000000000000000000000000000000000000000000ffffffe000000000000000000000000000000000000000000000000000000000f224003e41000000000000000000000000000000000000000000000000000000bdfbfffbbefff0000000000000000000000000000000000000000000000000006fdfffdffffff
  | 0, 1 => 0x4b971e5575c79000000000000000000000000000000000000000000000000000bdf35f7bbcd7d0000000000000000000000000000000000000000000000000004b8400157100000000000000000000000000000000000000000000000000000024c9f3ca9a7cf000000000000000000000000000000000000000000000000000f23fa0be47e82000000000000000000000000000000000000000000000000000b9bbbef134c790000000000000000000000000000000000000000000000000006fdfffdffffff000000000000000000000000000000000000000000000000000f6edf3fedb7cf
  | 0, 2 => 0x29529d932ca76000000000000000000000000000000000000000000000000000bdfbfffbbefff000000000000000000000000000000000000000000000000000dfbf7e7575c7900000000000000000000000000000000000000000000000000009121c11248700000000000000000000000000000000000000000000000000000dc05f41b817d000000000000000000000000000000000000000000000000000f23fa0be47e82000000000000000000000000000000000000000000000000000001bbec006efb000000000000000000000000000000000000000000000000000bdfa7d3134870
  | 0, 3 => 0x9d3a7c20000000000000000000000000000000000000000000000000000000002ddbffdbbefff000000000000000000000000000000000000000000000000000f23fa0b445c00000000000000000000000000000000000000000000000000000ffffe1bffff86000000000000000000000000000000000000000000000000000f224003441000000000000000000000000000000000000000000000000000000b468e1aa8a3860000000000000000000000000000000000000000000000000006b9fbedf77efb0000000000000000000000000000000000000000000000000004b8ca09573282
  | 0, 4 => 0xfff75f7575c7900000000000000000000000000000000000000000000000000062c583c65960f000000000000000000000000000000000000000000000000000fbbfbeff77efb000000000000000000000000000000000000000000000000000bdfbfff134c79000000000000000000000000000000000000000000000000000ffe4413ff91040000000000000000000000000000000000000000000000000000081124010449000000000000000000000000000000000000000000000000000f2241e7e410790000000000000000000000000000000000000000000000000009dbb7e7134c79
  | 0, 5 => 0xfff75f7ffdd7d000000000000000000000000000000000000000000000000000f6e4413ed91040000000000000000000000000000000000000000000000000002089b2ca126cb000000000000000000000000000000000000000000000000000f6fff3fedffcf0000000000000000000000000000000000000000000000000002009a08a02682000000000000000000000000000000000000000000000000000993a3c3124870000000000000000000000000000000000000000000000000000bdf35f7134c79000000000000000000000000000000000000000000000000000ffede1bffb786
  | 0, 6 => 0xf23fa0be47e8200000000000000000000000000000000000000000000000000062c583cedb78f000000000000000000000000000000000000000000000000000ffffe1aa9a786000000000000000000000000000000000000000000000000000f23fa0aa026820000000000000000000000000000000000000000000000000009d3a7c3124870000000000000000000000000000000000000000000000000000db360c3565830000000000000000000000000000000000000000000000000000bd3bfcbb26ef20000000000000000000000000000000000000000000000000009d325c3124870
  | 0, 7 => 0xffe44135f9104000000000000000000000000000000000000000000000000000ffe4413ff910400000000000000000000000000000000000000000000000000009931e5134c790000000000000000000000000000000000000000000000000009d3a7c39a49700000000000000000000000000000000000000000000000000006fd75f5ffdd7d0000000000000000000000000000000000000000000000000009d3a7c31a4970000000000000000000000000000000000000000000000000000b03ba0ba06e820000000000000000000000000000000000000000000000000004b971e5575c79
  | 0, 8 => 0xf23fa0b447e8200000000000000000000000000000000000000000000000000024c9f3c0104490000000000000000000000000000000000000000000000000009d3a7c39a69f00000000000000000000000000000000000000000000000000004204000ecb386000000000000000000000000000000000000000000000000000f6ede1bedb786000000000000000000000000000000000000000000000000000460c700cc31c000000000000000000000000000000000000000000000000000024c9f3ca9a7cf000000000000000000000000000000000000000000000000000bdfbfffbbefff
  | 0, 9 => 0xf23fa0be436820000000000000000000000000000000000000000000000000004204000441000000000000000000000000000000000000000000000000000000f6fff3fedffcf000000000000000000000000000000000000000000000000000fff75f7ffdd7d00000000000000000000000000000000000000000000000000099321c312487000000000000000000000000000000000000000000000000000024c9e18a9a78600000000000000000000000000000000000000000000000000024d24d0a9c934000000000000000000000000000000000000000000000000000d224002441000
  | 0, 10 => 0xfbb71e7575c790000000000000000000000000000000000000000000000000009d21c2f9a070b000000000000000000000000000000000000000000000000000bdfbffea9a7cf000000000000000000000000000000000000000000000000000bdfbffe0000000000000000000000000000000000000000000000000000000009d3a7c3124830000000000000000000000000000000000000000000000000000ffe4413ff910400000000000000000000000000000000000000000000000000099320c3124830000000000000000000000000000000000000000000000000000f6e4413ed9104
  | 0, 11 => 0xfbbfbef575c79000000000000000000000000000000000000000000000000000621fa09e47e82000000000000000000000000000000000000000000000000000ffe4412a98104000000000000000000000000000000000000000000000000000f23fa0be4368200000000000000000000000000000000000000000000000000090a1126010449000000000000000000000000000000000000000000000000000fffffff575c79000000000000000000000000000000000000000000000000000001bbec006efb0000000000000000000000000000000000000000000000000000ddbe181bef86
  | 0, 12 => 0x4c043409810d00000000000000000000000000000000000000000000000000004087008821c0000000000000000000000000000000000000000000000000000ffe45f6000000000000000000000000000000000000000000000000000000000f22da0be43682000000000000000000000000000000000000000000000000000bdfa7d3bbe9f4000000000000000000000000000000000000000000000000000f23fa0a000000000000000000000000000000000000000000000000000000000f6e4412a981040000000000000000000000000000000000000000000000000002040818a8a386
  | 0, 13 => 0x9d325c39a4970000000000000000000000000000000000000000000000000000ffe44135710000000000000000000000000000000000000000000000000000004204000441000000000000000000000000000000000000000000000000000000f23fbee006efb000000000000000000000000000000000000000000000000000ffe4412000000000000000000000000000000000000000000000000000000000bd3bfcbba6ff2000000000000000000000000000000000000000000000000000fffffff5710000000000000000000000000000000000000000000000000000009d3a7c28821c0
  | 0, 14 => 0xfffffff575c79000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffe006efb000000000000000000000000000000000000000000000000000dfbf7e7df7df90000000000000000000000000000000000000000000000000000000001ff9104000000000000000000000000000000000000000000000000000db360c3565830000000000000000000000000000000000000000000000000000ffe5537ff954d00000000000000000000000000000000000000000000000000009000c1565830
  | 0, 15 => 0xffffffea9a7cf000000000000000000000000000000000000000000000000000ffe4412a00000000000000000000000000000000000000000000000000000000b4e9f3ea9a7cf0000000000000000000000000000000000000000000000000004b971e5f77efb0000000000000000000000000000000000000000000000000000000001ffffff000000000000000000000000000000000000000000000000000ffe45f7ff917d0000000000000000000000000000000000000000000000000000dc05341b814d000000000000000000000000000000000000000000000000000ffffffe441000
  | 1, 0 => 0xb468e1aa8a386000000000000000000000000000000000000000000000000000ffffffe659004000000000000000000000000000000000000000000000000000fffffffe47e82000000000000000000000000000000000000000000000000000ffedf3ea9a7cf000000000000000000000000000000000000000000000000000bd3bfca000000000000000000000000000000000000000000000000000000000201bbeca06efb000000000000000000000000000000000000000000000000000dfbf7e6000000000000000000000000000000000000000000000000000000000fbbfbee000000
  | 1, 1 => 0xfff75f7ffdd7d0000000000000000000000000000000000000000000000000000dd25f41bc97d00000000000000000000000000000000000000000000000000000000015658300000000000000000000000000000000000000000000000000009dfa7f79be9fd0000000000000000000000000000000000000000000000000000d005c01a0170000000000000000000000000000000000000000000000000000f23fa0a641602000000000000000000000000000000000000000000000000000fffe7d2000000000000000000000000000000000000000000000000000000000ffffffe1b817d
  | 1, 2 => 0x1f77efb000000000000000000000000000000000000000000000000000ffedf3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b468e1a000000000000000000000000000000000000000000000000000000000fffffff5fdd7d0000000000000000000000000000000000000000000000000009d3a7c20068f0000000000000000000000000000000000000000000000000000fffffff445c000000000000000000000000000000000000000000000000000009428602000000
  | 1, 3 => 0xbdfbfffbbefff000000000000000000000000000000000000000000000000000fffffffff9104000000000000000000000000000000000000000000000000000db360c200000000000000000000000000000000000000000000000000000000000120c0004830000000000000000000000000000000000000000000000000000bde0412a98104000000000000000000000000000000000000000000000000000ffedf3fffb7cf00000000000000000000000000000000000000000000000000024c0410a981040000000000000000000000000000000000000000000000000004217001445c00
  | 1, 4 => 0x1bbefff000000000000000000000000000000000000000000000000000f23fa0be47e82000000000000000000000000000000000000000000000000000fffe7d3fff9f40000000000000000000000000000000000000000000000000000dc05f4bba3ff000000000000000000000000000000000000000000000000000fffffffedffcf000000000000000000000000000000000000000000000000000ffffffe65960f000000000000000000000000000000000000000000000000000f6fff3ea9a7cf0000000000000000000000000000000000000000000000000009dbb7e79b6df9
  | 1, 5 => 0x9d3bfef9a6ffb00000000000000000000000000000000000000000000000000099320c3124830000000000000000000000000000000000000000000000000000ffffffe004c79000000000000000000000000000000000000000000000000000993a3c39268f0000000000000000000000000000000000000000000000000000fffffff134c79000000000000000000000000000000000000000000000000000f23fa0be47e8200000000000000000000000000000000000000000000000000042850244514090000000000000000000000000000000000000000000000000000000000a88104
  | 1, 6 => 0xffffffea98104000000000000000000000000000000000000000000000000000001bbed567efb000000000000000000000000000000000000000000000000000ffede1aa02682000000000000000000000000000000000000000000000000000fffffffff9104000000000000000000000000000000000000000000000000000009bbec016efb00000000000000000000000000000000000000000000000000066cdf3cedb7cf000000000000000000000000000000000000000000000000000ff3ffcbfe7ff2000000000000000000000000000000000000000000000000000903a203806880
  | 1, 7 => 0xdfbf7e68925c9000000000000000000000000000000000000000000000000000fff65d3ffd9740000000000000000000000000000000000000000000000000000000000a8a386000000000000000000000000000000000000000000000000000ffffffe000000000000000000000000000000000000000000000000000000000f23fa0be47e820000000000000000000000000000000000000000000000000009028a0a00228200000000000000000000000000000000000000000000000000062c583c4514090000000000000000000000000000000000000000000000000009d20402000000
  | 1, 8 => 0xfffffffbbefff00000000000000000000000000000000000000000000000000024c9f3ca9a7cf000000000000000000000000000000000000000000000000000ff3ffcbf67ef2000000000000000000000000000000000000000000000000000f6fff3f455c490000000000000000000000000000000000000000000000000009d3bfee006efb000000000000000000000000000000000000000000000000000dfbf7e7df7df9000000000000000000000000000000000000000000000000000ffffffe1befff000000000000000000000000000000000000000000000000000ffffffff77efb
  | 1, 9 => 0xffffffe120030000000000000000000000000000000000000000000000000000091bbed126efb000000000000000000000000000000000000000000000000000fffffff124870000000000000000000000000000000000000000000000000000fffffffffb7cf000000000000000000000000000000000000000000000000000fffffffffdd7d000000000000000000000000000000000000000000000000000f2240020000000000000000000000000000000000000000000000000000000009d3bfee000000000000000000000000000000000000000000000000000000000ffe45f61b817d
  | 1, 10 => 0xbde0413bb8104000000000000000000000000000000000000000000000000000ffffffe1b8104000000000000000000000000000000000000000000000000000f23fa0a0004000000000000000000000000000000000000000000000000000002dc9ffcbba7ff00000000000000000000000000000000000000000000000000004c053409814d000000000000000000000000000000000000000000000000000f23fa0a006e82000000000000000000000000000000000000000000000000000ffffffe8821c00000000000000000000000000000000000000000000000000000000001e47e82
  | 1, 11 => 0xffffffe010449000000000000000000000000000000000000000000000000000903a20200000000000000000000000000000000000000000000000000000000042c403445900d000000000000000000000000000000000000000000000000000ffffe1a000000000000000000000000000000000000000000000000000000000ffffffe0068f0000000000000000000000000000000000000000000000000000fff75f6000000000000000000000000000000000000000000000000000000000f6fff3e000000000000000000000000000000000000000000000000000000000fffffffffffff
  | 1, 12 => 0x9dfa7f61b817d000000000000000000000000000000000000000000000000000ffffffff77efb000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ff3ffca00000000000000000000000000000000000000000000000000000000000000019a69f00000000000000000000000000000000000000000000000000009d3a7c3baebf6000000000000000000000000000000000000000000000000000fffffffffdd7d0000000000000000000000000000000000000000000000000000000000bba3ff
  | 1, 13 => 0x2040818208206000000000000000000000000000000000000000000000000000ffe44121b8104000000000000000000000000000000000000000000000000000ffffffe208206000000000000000000000000000000000000000000000000000ffffffebba7ff000000000000000000000000000000000000000000000000000d23f203445c00000000000000000000000000000000000000000000000000000f224002a000000000000000000000000000000000000000000000000000000002448e18a8a386000000000000000000000000000000000000000000000000000fff75f6a9854d
  | 1, 14 => 0xffffffe006e82000000000000000000000000000000000000000000000000000fffffffbbefff0000000000000000000000000000000000000000000000000009d204039a010000000000000000000000000000000000000000000000000000000001e4000079000000000000000000000000000000000000000000000000000ffffffea8a386000000000000000000000000000000000000000000000000000bd3bfcaa026820000000000000000000000000000000000000000000000000000000001445800000000000000000000000000000000000000000000000000000ffe5536000000
  | 1, 15 => 0xffffffe000079000000000000000000000000000000000000000000000000000ffe4413ed9104000000000000000000000000000000000000000000000000000fffffffdf7df9000000000000000000000000000000000000000000000000000dbb71e7575c790000000000000000000000000000000000000000000000000009d3afcb9a6bf20000000000000000000000000000000000000000000000000004fd75f55fdd7d00000000000000000000000000000000000000000000000000009801e4130079000000000000000000000000000000000000000000000000000ffffffe21860f
  | 2, 0 => 0xdf3f7c3445c0000000000000000000000000000000000000000000000000000099320c2000000000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffe088104000000000000000000000000000000000000000000000000000f23fbefe47efb000000000000000000000000000000000000000000000000000001ba08006e82000000000000000000000000000000000000000000000000000f6ffe1bedff860000000000000000000000000000000000000000000000000004f9f7e5df7df9
  | 2, 1 => 0x9020002000000000000000000000000000000000000000000000000000000000fbbfa0b5710000000000000000000000000000000000000000000000000000000000001df7df9000000000000000000000000000000000000000000000000000ffe4413ff91040000000000000000000000000000000000000000000000000006fc4411ff9104000000000000000000000000000000000000000000000000000ffffffe01800d00000000000000000000000000000000000000000000000000024c9f3dedffcf000000000000000000000000000000000000000000000000000f23fa0b441000
  | 2, 2 => 0xffedf3fffb7cf0000000000000000000000000000000000000000000000000000000001fff9f40000000000000000000000000000000000000000000000000006244818649206000000000000000000000000000000000000000000000000000000182c00060b0000000000000000000000000000000000000000000000000004b971e5575c790000000000000000000000000000000000000000000000000009d3a7c39a4970000000000000000000000000000000000000000000000000000fba40035710000000000000000000000000000000000000000000000000000000008a08a8a386
  | 2, 3 => 0xffffffea9efff000000000000000000000000000000000000000000000000000ffe553601044900000000000000000000000000000000000000000000000000000121e4004879000000000000000000000000000000000000000000000000000ffffe1b575c000000000000000000000000000000000000000000000000000000000001ffff860000000000000000000000000000000000000000000000000000000001fefbb600000000000000000000000000000000000000000000000000062c503465940d000000000000000000000000000000000000000000000000000ffffffe000000
  | 2, 4 => 0xffede1a000000000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000000001ffb7cf0000000000000000000000000000000000000000000000000000ddbffc1befff0000000000000000000000000000000000000000000000000000d404d01a8134000000000000000000000000000000000000000000000000000fbbfbeff77efb000000000000000000000000000000000000000000000000000ffffffe0026cb00000000000000000000000000000000000000000000000000024c9f3dbbefff
  | 2, 5 => 0x1e41000000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000009dbb7e6010449000000000000000000000000000000000000000000000000000f6e4412000000000000000000000000000000000000000000000000000000000ff3e7c3fe79f0000000000000000000000000000000000000000000000000000fffe7d2a9a1c4000000000000000000000000000000000000000000000000000ffe44d3ff91340000000000000000000000000000000000000000000000000004b971e5df7df9
  | 2, 6 => 0x4404100881040000000000000000000000000000000000000000000000000000000001567efb000000000000000000000000000000000000000000000000000bdfbfff9b6df9000000000000000000000000000000000000000000000000000ffffffe45140900000000000000000000000000000000000000000000000000042040015658300000000000000000000000000000000000000000000000000009dbb7e6000000000000000000000000000000000000000000000000000000000f2bfb2fe57ecb000000000000000000000000000000000000000000000000000fffe7d3575870
  | 2, 7 => 0xfffe613fff984000000000000000000000000000000000000000000000000000f23e203e47880000000000000000000000000000000000000000000000000000b4fbf3fa9efcf0000000000000000000000000000000000000000000000000004b971e5575c790000000000000000000000000000000000000000000000000004b971e4010449000000000000000000000000000000000000000000000000000bd7afdbbaebf6000000000000000000000000000000000000000000000000000fffffffdf7df9000000000000000000000000000000000000000000000000000fffffff565830
  | 2, 8 => 0xfffffff9a69f0000000000000000000000000000000000000000000000000000fb3fbcbf67ef2000000000000000000000000000000000000000000000000000fbbfa0bf77e82000000000000000000000000000000000000000000000000000b028a0aa022820000000000000000000000000000000000000000000000000004b9fbed577efb00000000000000000000000000000000000000000000000000000000001b817d000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffe4413e41000
  | 2, 9 => 0xfffffffffffff000000000000000000000000000000000000000000000000000dfb75e7df5d790000000000000000000000000000000000000000000000000009d3bfef9a6ffb000000000000000000000000000000000000000000000000000ffffffea02682000000000000000000000000000000000000000000000000000ffec713ffb1c40000000000000000000000000000000000000000000000000006205808641602000000000000000000000000000000000000000000000000000fffffffffff86000000000000000000000000000000000000000000000000000dfa4403df1100
  | 2, 10 => 0x9b2c0026cb0000000000000000000000000000000000000000000000000000008a08002282000000000000000000000000000000000000000000000000000fffffffffb7cf00000000000000000000000000000000000000000000000000024dbffca9efff000000000000000000000000000000000000000000000000000942860288218000000000000000000000000000000000000000000000000000062c4010659004000000000000000000000000000000000000000000000000000db24003561000000000000000000000000000000000000000000000000000000fffff3fffffcf
  | 2, 11 => 0xfbb71e7f75c7900000000000000000000000000000000000000000000000000020c183c21860f00000000000000000000000000000000000000000000000000009000c0120030000000000000000000000000000000000000000000000000000fffffdbfffff6000000000000000000000000000000000000000000000000000ffbffefff7ffb000000000000000000000000000000000000000000000000000f237003e45c00000000000000000000000000000000000000000000000000000ffffffffe7ff2000000000000000000000000000000000000000000000000000df3f7c3de7df0
  | 2, 12 => 0x4b160c1565830000000000000000000000000000000000000000000000000000fffffffe41000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 354 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 354 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 354 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 354 then wireAt i else 0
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
  | 5 => 39
  | 6 => 409
  | 7 => 268
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfbe41aaff89c8818e5f19b9ae2413579e0467be0d4832ecfcf8af2c6ca766c8bc805f15cb6958909b06328d2ad19de0ba5dcd39ba482998f9feb8a1c9518303a928cf59f7f7c63a37ef8fb767b26f231764e914973f0f1dd72ed39c470830f26670f1ea35d022b5659dcaed2402b467e376ea4232eea7c9222c988e51f4a270f1e66be841b1c0e4f115ebcc6093b681a09288af705e64eda02cecdaf
  | 6, 0 => 0x17015c7216e53d67163ef4a4162c9eb5161aa94615ead3ea155c3de5146dd678145b541c13ffc75f130eaf331305faff12ded9d712d68f331212d1a41204e72a11a2fa93119720fe118cffeb11418fe4112e072910886d160eccb7400eaa99e30ea7c1f50e49fc2e0d8687440d7be6840d7a66490cd408630c5373540b760dc10b0871860a5a9dcf09c80e50085aea7b07b65037076a3e3a075016a5073b4383071ebcc606e4120e06b6b959065ba1da0644bf3305f4a93905495b4e043aed2d0438fa7d042a17210330b3530306fda902f9ec8602c256eb023e59480226795401eda1a001eb76ea01766d8100fc1f0500f8abef00d6de480012918d0010041b
  | 6, 1 => 0x3bcc4b8e39955ad5395f96ae36d1397b35dd39db35a264d335389f9734e1be4134bd92e3340c055d33f5467333c6beda3376f89933641e9c332ff082325683a631f5d03d308b8d4b30880bf63039fa8b2f4894ad2efbbd1b2ed6258d2e5fa13e2e00a7792da362162d6ecb4f2cfd4cb22ceb468f2ce3070e2c5e54df2b6f941f2b3aadc32ac299d12a57c6632a4abc0b29c4b9f8298caa25282d84df2776ddae26bd9f6626b8bfe52629066924fac72624e8aad623a8da942367f3912105b2161f3289d01eef54901e8569621e377bea1df000af1db48e521cb356241be1da131aed5d0e19b9c86818b1b33e17fb63731783d36c178028051765f31f1760c7b5
  | 6, 2 => 0x598752df58bcfd2357bff59156b9267355e2737255601f9a54f6b5bf54aaacd3549d984f5444f88953c061ca51f4736e51dd7220514d96cf50fcb6f250fc577850e48275509b8e214f7d46494ecd1a174dcd39b04d78bd8b4d704fb84d5aaba94d4b754a4d1671054bd0eb074b97d5bd4b3060ba4b15a7204ae1d1054add3fb54a19e0d6494fd5c44932a512492e513d48ea49724850102847a969a647989971466a846245701e22453e5a2c44e31715447765e343e051f7439cf8a64303f2f441f44f354103154f40f465474090fe933f313b653f0b3c833ebf5c103eba6e693eb076c03e51fe3b3d7b1e3a3d4337b83d3825f73ce510603c8b9d9f3c394efb
  | 6, 3 => 0x7d1d729b7cb5d8077bea7d587baa5c767aff326e7a9238007a2ea7a67a2be2bb79e27b8e79df6f46794f6d0279200ff078b9448078249e1f772d50a876b1ad37764d3db5744fee3074289a0071ce6c7e71a8d4f07026cd1d6ff442ca6ff14a9a6fb5b6716f5ef0786eb7f25a6e804f296e4243826dec55cc6dc9b1f96db1357f6d69a7736ba2e3c56ae05bb96acc82b86a498d116a06ec3369904ec967cb46886702d396661ba8b46602341965b4e9b4658913c664ef0a7e64b1e0f76452eb0d62fdd92b62d8cb5d62c7ad3b623fde0c62264367609dc393600d32ae5e199a5c5df3c6e45ce0e9ea5c70ee4c5b0b3ef55a9806025a4d4c4e5a1ac1b159c52086
  | 6, 4 => 0xb3667e10b2a00218b296db05b28d777ab25bf2acb18aa1bdb15ac357b0f45aa7ac207a85ac0d8531abd3209dab4015eaaa4ba25ea97755a4a8de6e08a6ed644fa6e386d1a62bfff7a5d0888ea54ef28aa4fad8bda4eee44fa37fcfb9a22d274ca1ff3317a0f13b239ffbd6529fb9dc6f9f2bfd249eed58419ed629319e5b2f2f9c7675b69b27740c99f642e89909d91497942172960f766f942d0a499309a0c392a9d1739199be1190defff58f7d1bab8f3307478f100ec18ef463db8e6a85208e26e5f78ce6acb38c81d2a48b974f2d8a7a9a9d88e6a6df88257d9a873484cc84c5a36d83e1371582572dd282055ac281c2c0f5819b4b08815ebcb880420fc2
  | 6, 5 => 0xed9afd1cec5ed828eb5387c3e985e137e7c6c1bee64eaf5de5ea3eaae50c25f4e4db98e8e2fd77ace0cece21e0b0c46fdfcd2c96dea4ce9eddbc8b86dcc9e4eedcc8f24bdc78a454dba5c180da5fee47d971c8c6d813df49d6bed869d4f3c4e7d43a869fd3d5adacd213f0dad1e2be24d000bef7cf6ae6fbcc3dbb03cbfa07ddcb9f62becb5b9707caf82cfdc8c3d232c80f6476c65f3294c6568818c41162abc3248b03c2d474bfc060a091bfa4fd38bf87f2bfbf1a8222bdbc8780bd6f3cb2bd47c05ebd15572dbb2d697cb8793a14b8383cd0b8031352b7d054ceb7c62c7eb7903527b749d50ab6608407b5a56b64b56049b5b5341c01b4a95c2eb3a676ce
  | 6, 6 => 0xffa3c156fe28e912fdc4925efd524168fd210eb2fd03f230fca0da56fc7d7b9efc3eb1b8fb7f4ed8fb5abbe7fad792e2fad3ffe0facfb439f99e9bb1f914bcf6f77c0b91f6418703f615496af49b75c0f38a0ecff3498f0eefa31478ee12c54dee091bd4
  | 7, 0 => 0x2d6782ad2cf45da32aa95048292e66d928f2496d2870b3da250869ae25029ba3241a19e722f2b3902232fccd2222d26421da3c20219525c61d8af6f41c91f0b51b9b06e31a93f4c61a28899f19e4b4771983ef5b19728323196926bf19570811194d07b418bc18ae18b98c20189246be17c2485d178b0996169ead13159b56a614c25be7147be17a141a2b1713ec0a33131d3b54122bc8a90f52f7e70e62c7b30db3a33c0d31a8270b8bbf6b0b5e54bb0b07701209c8d28f0937a1e207f8bba5076fb91e0626d89106259b000621f9fe05a02dba0544cdf60499b2c10406a80e0346c6ec0306fda902f5fddb02cb0995028b04db01b8a8df00f8abef002f4827
  | 7, 1 => 0x5db7a25f5d017f515bcd8fcd5b53dfd65ab5abb159bf3e13595bb8d457c463485731eb8a56713ef9560409b255e7a0d654bb1162538ed0be526f455b52652dd551646639509cfade50429db54f85907a4e31041e4cfebf194cccf8674ca3de694c50a0f34c1021324b36c4a049a1a3af479da6ee479295b946f3f1d646d9577145d1eda14541e84844efaef6448b58424488eff64433319841ba41a0417604ab40fd5c89403004733f1911403e22f7d83d628f123d084ce73cf2ea2c3cd4cbae3c5cd0913c394efb3b9517d93b8c25f93a4179283a3b4fbd3889bf72377463e73661bf25358f846f34d1c21a31b30d7c317904b9313507a630c2219f3092a0e2
  | 7, 2 => 0xa0e18795a0c6aa129cee05e09c0a3ca09bea8a5f9bca85189a79e24f9941b91698e90a5597eea95497942172967edfc894ffe11f94dbd1b49492ddb29437159c92a935379244de839242763790943691902d5b0c8ff96af68e6a85208d8425078ca1ca418a7a9a9d88ac19158726336284d2c175843626438302b3d6812fe8bb80b185227f2d59fd7ac3e1087a5ac633794886ac78ba6f2e77d5519e75a3370772970f8571cfbe3471ce6c7e7128b4976fb5b6716f1f7e7a6e4243826bbf6b7e6a75398c6a498d1169904ec96941528868f8c50e6874221a679b211f664a2e4d639e21dd62a89ff7626c61f962125aeb61b3740a603ddda45e199a5c5e0ed832
  | 7, 3 => 0xec58a0dbec23b66ceac36ef1e9e3dfc4e8f3ed30e8dba282e7baf5ffe7311744e6527f1ce5f93c5de5f2c308e45de151e4386609e1df1b87e183f5d5df9a4d5adf35f6a6df1b03fdde7c5035dc5b1b28db27b5cbdabcacbbda5e734ed696775cd358ca24d0774f61cea8ef3bcb3cc489caf82cfdca94fea2c972257ac8357a45c73f73a1c18ac36bc169a7a0c165d7e1c0a94172c08ae272bbc46b4fba2b822dba11faf3b99fd817b9653685b8db3bf4b7c3fbc4b7aa7e56b6e02c80b40748eeb275c1e6b19e29acb1838f47afe37ca7af99e6ccacf9e6a8acd99b96aba7945fab7128a0aa6baa8ba85bc329a837e8f9a6bea662a5d0888ea45e67e1a3dc3944
  | 7, 4 => 0xff33d146fee14d72fe971ab2fd533e5bfd210eb2fd1304b1f75ba0adf071128bf04782b3efb5a3deee9b0dd6ee12c54d
  | 8, 0 => 0xfe971ab2a0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1041020000000000000000000000000000000000000000000000000000000000010410200000504482010000050484201000000000000000000000000000000000048101000000000000000000001041020000000000000000000000000000000001041020000000000000000000000000000000000000000000000104102000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c1030000000000000000000000000000000000000000000000000000
  | 5, 1 => 0x104102000000010410200000001041020000050484201
  | 6, 0 => 0x30000000000000000000000000200000000000000000000000000000000004810100000000000010000000012101000000000610100000000000030000000000000000000000000300000000000010000000000000000000000000000000000000010000000000003000000000000000000000000010000000000001000000000000300000000000030000000000000000000000000000000000000000000000000003000000000000100000000000000000000000001000000000000000000000481010000000012101
  | 6, 1 => 0x30000000000003000000000000000000000000020000000000000000000000000200000000000010000000000000000000000000000000000841010000000000000000000000a10100000000000020000000000001000000000000000000000000030000000012101000000000000000000000000030000000000002000000000000300000000000000000000000003000000000000000000000000010000000006101000000000000200000000000010000000000001000000000000200000000000020000000000002
  | 6, 2 => 0xa101000000000000200000001041020000000000001000000000000000000000000020000000000000000000008110100000000000030000000000000000000000000100000000000000000000000001000000000000200000000021010000000000003000000000610100000000000000000000000001000000000000100000000000030000000000001000000000e10100000001041020000000084101000000000000300000000061010000000104102000000000a101000000000000000000000000020000000000000
  | 6, 3 => 0x61010000000000000000000000e10100000000000000000000000000000000000a1010000000000000000000000e1010000000012101000000000610100000000000020000000000001000000000000000000000000010000000000003000000000e1010000000000003000000000000300000000061010000000000003000000008c10300000000811010000000000003000000000000000000000000030000000000001000000000000200000000121010000000002101000000008110100000000000020000000081101
  | 6, 4 => 0x2000000000000000000000000000000000000003000000000000300000000000000000000000003000000000000300000000000030000000000001000000000000300000000000000000000002101000000000000000000000000000000000002101000000000000000000000000020000000081101000000000000000000000000000000000002101000000000e101000000001210100000000000030000000000003000000000000300000000000030000000000001000000000000300000000061010000000000001
  | 6, 5 => 0x3000000000a101000000000000200000000000020000000000001000000008410100000000000000000000000000000000000000200000000000020000000000000000000000000200000000000030000000000003000000000a101000000001210100000000000020000000000001000000000000000000000000000000000000000000000000a101000000000000000000000811010000000000000000000000e101000000000000000000000811010000000006101000000000000100000000000010000000000001
  | 6, 6 => 0x10410200000000000000000000000001000000008110100000000000010000000000000000000000000000000001041020000000000001000000010410200000000811010000000002101000000000000000000000000000000000081101000000000e10100000000000030000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000000000020000000000001000000000000000000000481010000000000002
  | 6, 7 => 0x21010000000000000000000000000300000001041020000000000000000000000210100000000000030000000000000000000010410200000000000030000000000002000000000000000000000000010000000000000000000000000000000000000000000000000003000000000000100000000000030000000000001000000000000300000000000000000000000001000000000000000000000000010000000000000000000000000300000000000000000000000001000000010410200000000000010000000000000
  | 6, 8 => 0x300000000000000000000000001000000000000000000000000020000000000000000000000000100000000000030000000000000000000000000300000000000030000000000003000000000000000000000000010000000002101000000000000200000000000030000000000000000000000000100000000000000000000081101000000000000000000000000030000000000003000000000000300000000000030000000000000000000000210100000000000000000000048101
  | 6, 9 => 0x30000000002101000000000000100000000000000000000000001000000000000300000000000000000000012101000000000000300000000000030000000006101000000008110100000000000030000000000002000000008110100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000000000000081101000000004810100000000000010000000000000000000008110100000000021010000000000000000000000000000000000000010000000000003
  | 6, 10 => 0x100000000000030000000000001000000000000000000000000030000000000001000000008110100000000000030000000000000000000000210100000000000020000000000001000000000610100000000000020000000000002000000000610100000000000010000000000002000000000a1010000000012101000000000000000000000061010000000048101000000000000100000000021010000000000002000000001210100000000000000000000000000000000000000000000000000030000000000000
  | 6, 11 => 0x200000504842010000000000003000000000000000000000000030000000000002000000000000300000000000010000000000002000000000000100000000000020000000000001000000000000300000000811010000000000001000000000000100000000000000000000000003000000000a101000000000000300000000000000000000000000000000000a10100000000000000000000000000000000000210100000000021010000000000003000000000000200000000000030000000000003
  | 6, 12 => 0x30000000104102000000010410200000000000010000000000001000000000610100000000000000000000000002000000000000000000000000030000000000000000000000a1010000000000003000000000000000000000000000000000000000000000000000300000000000000000000006101000000000000100000000061010000000000002000000000000000000000000010000000000001
  | 7, 0 => 0x6101000000000000000000000000010000000000003000000000000100000000000010000000000001000000000000200000000121010000000000002000000000a101000000008110100000000000010000000000003000000000000000000000000010000000000003000000000000200000000000010000000000002000000000000100000000000030000000006101000000008110100000000000010000000000001000000000000300000000000000000000000000000000000000300000000000010000000000002
  | 7, 1 => 0xe1010000000000002000000000210100000000000000000000000003000000000000100000000000020000000000001000000000e10100000000021010000000000001000000000000300000000000020000000000001000000000000000000000000010000000002101000000000000100000000000000000000000000000000000000000000000000020000000000003000000000000100000000000030000000000002000000000000000000000000030000000000000000000000000100000000000010000000000002
  | 7, 2 => 0x121010000000000002000000000000300000000000020000000000001000000000000000000000000030000000000001000000000000300000000000010000000000002000000000000100000000000000000000000001000000000000300000000000030000000000001000000000000100000000000010000000000001000000000000100000000000010000000000003000000000000200000000000010000000000003000000000a1010000000000001000000000000000000000000000000000000003
  | 7, 3 => 0x2000000000000100000000000010000000000002000000000000300000000000010000000000000000000000000300000000000020000000000003000000000000000000000000010000000000000000000000e101000000000000100000000000000000000000003000000000000000000000000000000000000003000000000000100000000000010000000000001000000000000300000000061010000000000000000000000000200000000000000000000000001000000000000100000000000000000000000001
  | 7, 4 => 0x3000000000000300000000000030000000000000000000000000000000000000000000000000001000000000210100000000000010000000000001000000000000100000000841010000000000001000000000000100000000000010000000000002000000000000100000000000010000000000001000000000a101000000000000300000000000020000000000003000000000000300000000000010000000000002000000000000000000000000030000000000001000000000000100000000000010000000081101
  | 7, 5 => 0x10000000000000000000000000100000000000000000000006101000000000210100000000000020000000000001000000000000000000000000030000000000001000000000000200000000000010000000012101000000000610100000000000030000000000002000000000000200000000000020000000000001000000000000100000000000000000000000001000000001210100000000000030000000000001000000000000300000000000000000000000000000000008110100000000000030000000000000
  | 7, 6 => 0x30000000000000000000000000100000000000030000000000002000000000000100000000811010000000000002000000000000100000000000030000000000001000000000a101000000000000300000000000000000000000001000000000000100000000000020000000000000000000000a1010000000000001000000000000000000000000030000000000001000000000a10100000000000020000000000003000000000000100000000000020000000000000000000000000100000000811010000000000003
  | 7, 7 => 0x30000000000001000000000000100000000000030000000000001000000000000100000000000000000000000001000000000000100000000000030000000000001000000000000000000000000020000000000003000000000000100000000000020000000000002000000000000000000000000000000000000002000000000000000000000000010000000000001000000000000300000000021010000000000000000000000000200000000000000000000000001000000000000100000000000000000000000003
  | 7, 8 => 0x200000000000000000000000001000000000000200000000000010000000000002000000000000300000000000010000000000001000000000000300000000061010000000000001
  | 8, 0 => 0x10000000000001000000000000100000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 108 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 654 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 654 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 409 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 409 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 33 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 33 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18368752178906720968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [11, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_76636__k10_aux

theorem PEqualNP.Outside.V_meta_76636__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752178906720968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752178906720968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76636__k10_aux.upper, PEqualNP.Outside.V_meta_76636__k10_aux.lower⟩
