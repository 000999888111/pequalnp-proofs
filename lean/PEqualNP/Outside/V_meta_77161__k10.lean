import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77161__k10_aux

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
def goal_31 : Nat := 0xe8888880e8888880e8888880e8888880e8888880e8888880e8888880e8888880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa880a88088808880a880a88088808880a880a88088808880a880a88088808880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe888a880e8888880e888a880e8888880e888a880e8888880e888a880e8888880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 29), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 9, 10, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [7, 11, 19, 7, 7, 11, 11, 15, 29, 15, 30, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [3354790791943]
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061e798000000000000000000000000000000000000000000000000000000000019965700000000000000000000000000000000000000000000000000000000000669af
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffd0400000000000000000000000000000000000000000000000000000000007f47e2000000000000000000000000000000000000000000000000000000000075e79900000000000000000000000000000000000000000000000000000000005bbeff00000000000000000000000000000000000000000000000000000000002efbff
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 45), (14, 15), (35, 39), (35, 43), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [3, 3, 5, 6, 9, 10, 13, 13, 14, 35, 35, 37, 37, 38, 41, 41, 42, 44, 46]
def r2sG : List Nat := [7, 11, 7, 7, 11, 11, 15, 45, 15, 39, 43, 39, 45, 39, 43, 45, 43, 45, 47]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40832944900871, 38539365254923]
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000639cc000000000000000000000000000000000000000000000000000000000005272b000000000000000000000000000000000000000000000000000000000000ded7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe80000000000000000000000000000000000000000000000000000000000007d5f2000000000000000000000000000000000000000000000000000000000006bbcd0000000000000000000000000000000000000000000000000000000000056f7f000000000000000000000000000000000000000000000000000000000007ffff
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (35, 39), (35, 43), (35, 51), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (50, 51), (53, 55), (53, 61), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 9, 10, 13, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 35, 35, 35, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 50, 53, 53, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 7, 11, 11, 15, 29, 45, 15, 30, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30, 39, 43, 51, 39, 45, 39, 43, 45, 43, 45, 47, 62, 51, 51, 55, 61, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [38711498443527, 38715608926995, 66203516995358, 30842935979293, 27578575038237, 3355328719623, 63969831356190, 38728612254475, 66199238870813, 59602269773063, 38715608925971, 38539699753735, 62900383975213, 3355261609739, 66220763974430, 58472694357511, 38710760245011, 59571784846110, 38681450515207, 14492228263175]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 160
  | 6 => 840
  | 7 => 559
  | 8 => 37
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb75460787104b1d05316a53e1d39dca7
  | 5, 0 => 0x479d9f504749a25f4620119a457a8313452455db407261223efc0feb3e43727c3e3a1a7d3d9f5f813d9e13f03a38946537d75f2737b9bc9836d7baf63653fc18355d1cd43553c8a23420ed103297b8cb2f08af5d2ea0c4482d6ccb562c79a9c22c0e14a12ba0de4b2ae21a0929ac4d0027161fbe26711054240c6fc222059dba2187b16c215bd7b620d6a234202215df1eeaea5f1c1c7a841bbbdf641abc43ca1a077bf219634a8318bfb06717d3b1b9165568bb163e0d7d1582fad81212d7240f69b2430ef8e7d90ef5be490e551c960d619f540d213aee0cab8f320ca3b5de07ec96730784ed88076cb51a06f3c1a40351d1ce02ea2e9100993710002d40db
  | 5, 1 => 0x93e5a48e927f0db5925a20fe9205f71b905f5f8d8f4176b68f35e44c8e1bedd38d2ea2508cafd5908bd72ff58aad867d886e62ac881d8a71871d2eb885b31c95850a52197d4f84c87d06b4c27cce84267baaca577971089878f95c1f787236f37751204675af0815758aa61e7570fd9a74e0e01a746c6be272e707a072c1deef71e8015a6fbf23fb6f155df76f0eebe86a0153b268c7bb0e68b06b506806a54c66f8b97665ac33fa63f793be62a19e3f626b4bdc605f6e835f80cee15e9adde95e8c8e4c5c552d1e5bd6c9675bce231659df37c55935f3ae58b4d5965851c37c582fbf5a56d7bbe1541f25c84e028a724de5590b4d84e5564b86f6a44add30a0
  | 5, 2 => 0xf9d5dc94f71c1030edd7bd90e45872fae22d262ade56981fdd1a5b1cd652e981d3bcdb79ccf85c3ac77a450ec4f4d7a6c41b4df5b96b4206b7eb041cb434601db1ac4cefb0802a1dafaafb42adb86cf9ac882e07ac2695e1ab23472da953f693a853fc20a5be43d0a187abca9f36a4059c0c59cc99bd0b2a9811b16e952469c7
  | 6, 0 => 0xdfcc1720dc576640da2053a0d8687440d7a66490d15d59f0cd64ec30c76b2fc0b830a520b760dc10b7562550ae213d90ab5165e0a5a9dcf0a4b7ec00a232fa50a07784409b2dc29099be559097f425508eb11d108defe5008c0717608a714d30892ea83088dd89708497536082a1dbb0807ec25071ebcc607183318070b6e2706e4120e06b6b95906494e0e0630c5f605f4183005bfdea5057fb2bf0573298d0567fa510524aa2c04a8471c0464b11904547ac40445ec04043aed2d03fe10b503f1a14a03e84179031476fa02d338cd02a69759027b432e023e5948022760e601d045a5011ce9dd0104b42a00d6de480084b00c00477616001f23880010041b
  | 6, 1 => 0x181d4a451817360717e5a7ad17b900e1178f9dc81783d36c176c3e87173fcca6170d28fa170095b5167d5873167b58e815eae9711576ce4215464706153315f2152b19b514cd083e14ab8778149e9d9f149a449b146dd6781418b8d51401a17513e889c513e23a6c13b13c8e137eabf9135be6a3132f83ee131b153c1305faff12e8e9b512e6d71512a8bcce1274662d126c23b3122c61ce121323f51203045e11dfeecf11d7ef0c11a58ee011a2fa931182c6e910fafe6d10f7dc1910f5bbce10ee966510d6ef02108dfb00107ac0641042be7e0feca8e60fc5ca4e0fb57c4d0f9408920f39231c0f0a2ca10ed48efb0eccb7400eaa99e30ea563de0dfe8701
  | 6, 2 => 0x24f7ed0f24ebf29024e285d224c13174246acbab244eb62723ed20eb23582dc022725c462270645422059dba21f40ce0215bd7b621369d99212acd6b20d3d9322090380e204765262039fdd7201ddecc2014b8841fa76a351f9748ee1f3289d01f1339b11eef54901ed2190f1ec054711e7df9bb1df565bf1de8e6291d7550671ceeaed11cb4d3181cb356241c321cbe1bdc203c1bba40231bac78411ba8fd461b8989a61b7a5ef31b4c93481af080381ae554351aab4b721a9a0c751a5c11a81a00311a19f58fc019dfaf4d19b77579195dd60e1932068f19084dea18b1b33e18a1f77718a1db0a18917f9418667dc9185e1bcc185ae16018491f3e181ff916
  | 6, 3 => 0x35636ed435389f9734e1be4134d6594234bd92e3340c055d3395cf303387c5c43385f8263376f899334b791132db49ce32ab05a8329818b0325683a632008a2931ed640031be3162314fc4ae3134e2c23116b5de30d6f4ba30c5a1fa3020be7a3007fae53001770d2fe2e0532f4894ad2f364e4c2f16dd022f149e4b2ef431192eb2619a2e346ced2d7eac952d6ecb4f2d4df9072d4599c22cfd4cb22c9221e72c5b3a6b2c05dd8b2bde99f52baf016a2b57a1952a410c03298caa25296c5440291b64552866bf562817a1ca27bf8f0327b164f52713e13a2709954426b622e026a601992678501026057a5825dda42d25cfafe525c57df725b515bc24fac726
  | 6, 4 => 0x4487715b43fc1d4d43e02b9843a6d47543a5743a43611f16433fa33f4323f83b4303f2f442e2380a426d9733422d12f3422b667c421efd334197cdb141814761417c5e0b417c5d42417ae7e74177077d41730c30415c588440d60fc5409f53bf40726122405380cd404969473f8b2cfe3f0b3c833ebf5c103eaab5b23e51fe3b3e12c7723cb3b2033c904c443c153f903bd37f5f3bcc4b8e3bc2caa43babd8623b7a7d2d3b3a508c3acea5463ab9c1273a94af393a728eb63a60712939aa4f6c39a6d15b39955ad5394fcac6390d0b5438ed460a3899aedb384380063839ba7d3818317e37ad689437a5ab2f36ed2d8536e64155368ed3933628707535823129
  | 6, 5 => 0x54aaa4ce549d984f54453dff541f25c853df214151f4736e51eea6ae51a3b229518ce16f5132bddf50fcb6f250b98cc04fff82024f852c6d4f7d46494ed591294e967e4e4e4076434d8edfa44d704fb84d4b754a4d2663bc4d0295c24cd391e84cd068964cc5fa3c4cad02654c3ac3c24c17e98e4b60c7774af0b99a4ae5bac34acb11904a993d914a94ba174a5305234a48324d4a123262499f2079496afadf494fd5c4494735504932a51249215d7348ef7a5e4883fa034881c4db4856c31048501028484290cf47a969a64798997147623978475821f247224d9e45ec42b745eb319d45d63c9845d333c345b2a54c459a62364546b5aa451dffdb44e31715
  | 6, 6 => 0x63b6134d637d11e1632c349262d8cb5d62ad9431628e6f07628d2c46628562b16280cd0861f0cf7061b265a161998a686186cf60617feb5d60d36edb60c081b7605add076014a9d05fd2e99f5f3c4a0f5f16df6a5e71f8f65e656a0e5dd029f45da62f275d9e8de65d915def5d6eca4c5d51cc7b5d03b9ec5cfc81f05cf2b5ff5c8e153c5c83831c5c7a379c5bbb23a85b4dc5895b3a8c005b0b3ef55ae82afe5a86b4fa5a75721d59d95b0059cc583a592a4abf58d7e68458c2049758bcfd23589b9a1a588abc655883ea5058017ea857febcd657bff591578562665745e0fb56c2b53356c1f2db5697767c56738d615630c6f7559b0952557f5c91557784d6
  | 6, 7 => 0x7afe7e117acc2fde7a70f6017a32935a7a2be2bb7a2269da7a1a3cad797ec6d17976ef16792e645b7921bb5678b54dc178734632784a37a478249e1f77c76e4b764d3db5756aeb3675346f6c749263217452eaad73e89d1d737c6a2472c5acef7288cc4f722f2814720f427a718e49e4715da1147111845170cfd2d67086eda0706fc19e701370f86ff14a9a6fc7ff896f5ef0786f4c16b66f1bbb206ee525036e9f58c56e6a04f06e5c328b6e3412e76d7ff5b76d5d4dc16cc76c076c55d0e46bc331326a145e33689eda7667e16b2f679c2b596723810466fae659667b89e265727670654ff6ea6539ae4664ef0a7e64818a93641557546412729763d9d96f
  | 6, 8 => 0x8ce6acb38cdb19438c87dbf08c452fcc8c0b847c8bc8cd718b4e15358b34a47b8a8af92e8a4ae59e89f2d53c89cec5d189aec08a897fd93188d133a788a51e9d880cdd5b8785c8f48779fbe08746fe8e87347efa8697e97e862eae4f862496c98614974685d1b7bf85c3efdd85a4a1268577d88584fccbd18408a2fd833fcf3682e41c9182cf70fa82771924819b4b088182b759815a7dfc81414c058103242c80f382ad80de6531809521478094d00f7fe581c87fbaa5987fa1e4517f5d02fb7f5b88137f20d6ab7eed42a27ec2ff147e2bfdb87e1c26677da329187d9e80da7d1d729b7cc86c177bc583277baaca577b725a9f7b4daf147b366d597aff326e
  | 6, 9 => 0xa2c26954a2b12677a296fa28a2642b0fa1ea4d8da0fdb8f19ffc394e9f6861d19f67cab99f18498f9efdaaf79ea165819e2dbe589dccd3d09dc7b8199d58cf549c8b5c7e9c808b149c72a3fe9c6f54319c029e899bd345fc9bc6cc179b5bb1f19b5572649aa6da719a2ec32299f0e88f9952a78899428cac993cbbb5992c9f8b98b5e8a7989f410497680ef195225003946f1f6a93d611bd9353e877934f2dc4933784ad9309a0c392f9ae4292d7861c9291bd31927e36f2925b9ccb92378418920a199591d7069f9199b1d9912b58d69129b39190bd793590b9010d90853dfe8fe727818f8431c68f35e44c8f308dbe8ef463db8e725f848e26e5f78ced8c01
  | 6, 10 => 0xb8031352b7c62c7eb7bc51e7b792a617b749d50ab6eb0984b62bf158b5ed3c51b5a0c1abb5937946b58ff299b5681dccb56049b5b4ed1118b4a3af31b4081b57b34b2de9b3097d2bb2a179deb2a00218b28d777ab22ac669b21e551ab110084db102406bb0f756bdb0f45aa7b0e62160b0d17b42b0b62913aee36e06aeb1faadae8a636eae7a07f8ae129a99adce3011ad94f686ac6ef4bfac637b96ac207a85ac0d8531abd3209dab42051eaaf860f8aa9e82cdaa97474aaa7c5c56a9d0c5fca97755a4a95a76f5a8fc3611a8255610a7bffdc9a7b0e629a78229f8a76b4f4da6e386d1a6bf7766a6768364a5da4240a4d670c4a4c467f2a4c1447ba35a4b36
  | 6, 11 => 0xd8bdf00cd854acfdd83420ded825bc9ed8078597d7560820d72af889d70860edd6d828a2d59bfc3bd578c17bd4f3c4e7d43a869fd2b65212d29d8d76d2205d4ed1f8e2cbd1a3faf3d19460c6d1256833d0f95577d0973915d03db7cad000bef7cf89ee0ccf6ae6fbcf0fe529ce00b9e2cdf1cc24cdef7705cbcbe9edca2c216cc9ea9cccc9ea613bc955416bc92eff1fc8c3d232c7e9128dc6fa342cc5e610b9c5d3a1b6c430c904c2d474bfc1fd94bec1c74be6c19cda02c0eb8503c0c5fa01c0aefa8cc0a8d512c076f128c060a091bf54dca4becb0a92be3bf042bce537febc9eab44bc741982bc69a964bbfbc9c3bbf13299bb9554cdbb25780fba26d3d4
  | 6, 12 => 0xfc02cecffba0428cfb6b201bfad3ffe0fac0f34cfa9321d7f9f5fb7ff93770f2f88ed30ef7e9791bf7bad5e3f7ad0e01f7681821f760f6a9f579840af27dee33f1dfc445f1b74c4bf13efbbbf13e2b22f0e3bc15f0c4596cf0a2a9e6efda37b6efb9afc6ef52b4eaedff4ae2ecdb2a90ec9aa4e8ec5ed828ebf6128deb9e1ad9eb1a9bc8ea012874e918fde8e7fc7670e6a15dd3e5eb024ee54da7b3e542f83be3a2e59be3963e6de3879866e2d0e57ee261417de1d78511e1d1ec39e1c1513be142fc6ee0f48f56dfddf97bdeb9fbbcde3eef08dd889314dc85c203dc5fc220dc0d1a39dbc78eb0dbbbbc27dba5c180dae74a72da916137da839955d8fc9c9f
  | 6, 13 => 0xff0d80a2febbc6acfe6faf54fdf4a2a0fd1cc63efd03f230fc731467fc697111
  | 7, 0 => 0x14445611141f8fdd140ddc3213ec0a3313c64d7e13b478a2132f5a0212766fe611f546a611c9fc59108cbea2107ac064106602d20feca8e60f88aeee0edcd7070ed48efb0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d7a66490d359d660d31a8270c56f7340c11c00d0b8bbf6b0b5d6d290ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907f908f707852a5a07540f0806e4120e06d33f7406c8af810626d89106259b00058c8cb80544cdf60499b2c1046cf47e0451cc9a043aed2d0402104d03a5f4b3038f05d20306fda902fbbdeb02f5fddb02cb099502c7e1c601dd076b01c0cf2f00f26ece007bfa2a002f4827
  | 7, 1 => 0x2aa4095a2a360412292e66d928f2496d28f185fd28dc699928a5bcb42880e0ed280c081527b164f526f479f926c74c0626b6092925720095250869ae24f1d90e24c4815c24bad1af242a74e0241a19e722f2b39022d42c94225227cd2232fccd21f40ce0216845b420bd10b42039fdd71eb180c41e1b1b781df0a8231dad523a1d0c61251c7f660e1c567a591c1160c61c02e4e51bd38e271b9b06e31b6588df1b30b0d61b22957d1ae554351a93f4c61a28899f19e4b47719c2d80519b15e681983ef5b196939d2196926bf194d07b418bc18ae189246be17c2485d1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147be17a
  | 7, 2 => 0x408d4406405648194027bccd3fe16c1f3ef2c9303ecde4943eca17bc3eb5e2393e51fe3b3e518b853d7b1e3a3d32d0403d084ce73ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a4179283a3b4fbd3a2919be391c69b538b8fc733889bf72386dc675384956683818317e376a4f6936ce802a3661bf2535db239335958136358f846f356e0b5e356a86a334d1c21a34bd92e33463105d3387c5c433513a60325683a631c32ec331b30d7c317904b9315f0dca313507a630c2219f3092a0e2301873802ffd69612ff00c9c2f55b7b22ee5f83b2cfda1512cf45da32ceb381e2c9d909e2b5379482ad2a9b42aa95048
  | 7, 3 => 0x5731eb8a571cea8356c7b29456713ef9564fc878563a363755fdc57d555e780a54f23f9c54bb116254aaa4ce53e4bf65538ed0be52652dd55264f3015223ea5a51f4736e51d26b815164663951529dc450429db55015e3964f85907a4f2308104f1c75a54eb1e7524def43ed4d2f3c8a4d2885244cd3f7294c8d80f44c8364a34c034b734b36c4a04b0d46544ae5bac349d837ae49c137dd49a1a3af493d4cfb48be36e947f7376147e56217470ecdb246f3f1d64621c46945db640945d1eda1459a6236452bb7f6451dffdb4514c0b444efaef6448b58424488eff643e02b9843a4bde943876b204323f83b4303f2f442a809fe41ba41a0417604ab409f8ab4
  | 7, 4 => 0x768e6365764d3db575a33707748bed82739f2b3971e3fb2171cfa26f719204c5711403f8711184516f36b6b86ee525036e4243826d7b8cdc6d5d4dc16cb455396bbf6b7e6afb3f026ad542766a498d1169904ec96874221a686021f6679e3ab8679b211f675a94b06722ad0067108e5267103ec566ea28f0664a2e4d6608c413655e0be164c1724564bb1a686482b4d96438425e63ff7f4763d8096f6356820c63201c0762a89ff762125aeb61b3740a61356e3460c081b7608a602b6014a9d06013f4555faaa4325ee65ec95e199a5c5d3edab75d017f515cfc81f05c6ed33a5b8b47325b53dfd65b1760205a910ab55a0f56b158bcfd235883ea5057c46348
  | 7, 5 => 0x95546bd094dbd1b494acc9529492ddb293ffe5d59244de839242763790dec3a290943691902d5b0c8f0950aa8ef463db8ed4acb68e6a85208d8425078cd7daf68cac4f718c0b847c8b3625d88ac1d3288a7a9a9d895dd9a188c8f86088ad1ada87b4a88f87263362859d96c6855ede98852f6aa284fccbd184689b4d84135e9584013fe783b31a7d83490ab0833fcf368302b3d682e694cb82843189824f20f681c3b156812fe8bb8128f3f38077f719804dee4d7f2d59fd7e0ce9f17dd7bdf57cc8e7197c7dc63b7c3a52057b7c8fb07a5ac6337a3e2a5c79ff8fe979fc07f6795af538794886ac78e4f5a278ba6f2e77e48d2577cbd18276b0ffbe76abcfae
  | 7, 6 => 0xb1838f47b1295a81b110084db102406bb0b62913b03b1c5fb0049811af359018af0a244eae96a897adf62d26adf473f8adcd7c31ad7136f2acd99b96abd3209daabb0592aa7319c3aa6baa8baa014fa2a99d0106a9536d8da8fc3611a8d53ae9a8aceb64a888922ba85bc329a837e8f9a7de7870a77db8c7a77550a7a7376a35a5cfa42ba54349f0a42a80b8a4234630a3ac4ce7a258df4ea10a5eb9a039bc45a022680c9e60f45a9deb9d439de979739de491ff9cee05e09ce2885c9ca6bdbc9c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad89972845b98fd6fd798e90a559839f57d97e4107297aac54297942172967edfc895feb81b
  | 7, 7 => 0xd7fdd228d43a869fd271ba71d11892ced0bc3a17d0657b73d03a22d3cff609b7cedaf033ce16f6e3ce00b9e2cdef7705cd52d7cdcbd6d1cbcaccec61ca86cefdca2c216cc9d81675c9ad816cc90dcec6c82a4e78c7abb727c68acfd0c66c1ee5c58557c3c4da6697c4cca2acc3753fb4c2d474bfc169a7a0c11b76cfc0cf08e9c060a091c0510313bf75efa6bef995f1bed51344bead66f1be769f18bdbc8780bd15572dbc69a964bc1d1430bbfbc9c3bb25780fba47a138ba2b822dba11faf3b9653685b8db3bf4b7f96484b7c62c7eb7794bf6b749d50ab68c65c3b5c668b8b4ed1118b4659c05b413c523b40dd47bb40748eeb401a675b34b2de9b275c1e6
  | 7, 8 => 0xffb3f673ff0a3806febb539efdf4a2a0fd533e5bfd373359fd13df5cfd1304b1fc4e4806fbadfa39fb34fe8ff8f9194ef8ec2452f56a71faee9b0dd6ee82c328ee18b783ee12c54decdb2a90ec58a0dbeb406b8feab44034eaa4b7c1ea5d0618e9e3dfc4e8dba282e8a202a5e78c552be72b167be6527f1ce59e6d1ae47a7377e4386609e3963e6de2295a12e1df1b87e183f5d5df35f6a6dcf66048dccedae9dc5b1b28dc06615adb27b5cbdabcacbbd99d6794d8fc9c9fd80e38fa
  | 8, 0 => 0xf9554771f56a71faee12c54deab44034d43a869fc708d5a6c68acfd0c43bc065bc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187958302b3d677cbd1826e42438269904ec96356820c62a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaa00aaaa0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0c0c00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 1 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa8800000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a88888000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 0, 2 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 0, 3 => 0xff00ff00ff008800000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00000000000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 0, 4 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000f0f0a0a0f0f08080000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 5 => 0x33333333333333330000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f000f000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f000f000f0000000000000000000000000000000000000000000000000000000ffffffff88888888
  | 0, 6 => 0xff0000ffff0000ff000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000005555555555557777000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ffffaa00ffff0000
  | 0, 7 => 0xf0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ff00ff00fc00cc000000000000000000000000000000000000000000000000000000cccc0000ffff000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 0, 8 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ffffa0a0ffff8080000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ee00ee00ee00cc00000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000000000005f5f0000ffff
  | 0, 9 => 0xffffaaaaffff8888000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a80000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0
  | 0, 10 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000cc888888cc8888880000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000ff00ff00ee00cc00000000000000000000000000000000000000000000000000ff00fc00ff00cc00
  | 0, 11 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffff2222ffff0000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000ffffffffc8c8c8c8000000000000000000000000000000000000000000000000ffaa0000ffaa0000
  | 0, 12 => 0xf0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f00000
  | 0, 13 => 0xe0e0e0e000000000000000000000000000000000000000000000000000000000ff00ff00ff000f00000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000f0f0e0e0f0f0c0c0000000000000000000000000000000000000000000000000ffff3030ffff0000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000aaaa5555aaaa5555
  | 0, 14 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000ea00ea00ea00ea000000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0c0f0c0f0c0c0c00000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000ffffff00ffffcc00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000fafafafa00000000
  | 0, 15 => 0x3333333333330000000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000aaaaa8a8aaaa8888000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 1, 0 => 0x3377337733773377000000000000000000000000000000000000000000000000f00ff00ff00ff00f0000000000000000000000000000000000000000000000000f0f0f0f0f0f3f3f000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc00000000000000000000000000000000000000000000000033cc33cc33cc33cc000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 1, 1 => 0xeeeeeeeeeeee0000000000000000000000000000000000000000000000000000aa88aa88aa888888000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000a8a8a8a8000000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000aaaaaaaaa8a88888
  | 1, 2 => 0xfff0fff000000000000000000000000000000000000000000000000000000000f0f0f0f05050505000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000f0f0f0f0a0a00000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ccccccc0ccccccc0
  | 1, 3 => 0xaaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000fffffcfcffffcccc0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 1, 4 => 0xfffffff0ffff0000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffffff00ffffff00
  | 1, 5 => 0xf0f0f0f0000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa
  | 1, 6 => 0x55555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000fa00fa0000000000000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff
  | 1, 7 => 0xfffff0f0ffff0000000000000000000000000000000000000000000000000000ffffffffff00cc000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000fefefefecccccccc00000000000000000000000000000000000000000000000000ff00ffffffffff000000000000000000000000000000000000000000000000f080f080f080f080000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0
  | 1, 8 => 0xffffffffaaaa88880000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffffff00ff0000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a
  | 1, 9 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000003030303000000000000000000000000000000000000000000000000000000000ffffffffccc0ccc000000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000ff00ff000f000f00
  | 1, 10 => 0x33333333000000000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffffffffffff0f0f000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ffffffffccffccff000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 11 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffffffffcccccc000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000ffccffcc
  | 1, 12 => 0xffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee0000000000000000000000000000000000000000000000000000ff00ff33ff33ff000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000fffffcfcffff0000000000000000000000000000000000000000000000000000ffccffcccccccccc
  | 1, 13 => 0xff55ff5555555555000000000000000000000000000000000000000000000000ffffffffffff5555000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ffffffff111111110000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ccccccccffffffff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0
  | 1, 14 => 0xffff000000000000000000000000000000000000000000000000ff000000ff00ff00000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000fff0ff00f0f00000000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc
  | 1, 15 => 0xaa00aaaaaaaaaa000000000000000000000000000000000000000000000000ffffffffccccc0c0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8
  | 2, 0 => 0x303030333333333000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffffffffffccffcc0000000000000000000000000000000000000000000000000000aaaa00000000000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000ffffffffaaaa00000000000000000000000000000000000000000000000000000000ffaa0000ffaa
  | 2, 1 => 0xff00ff00000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f0000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0
  | 2, 2 => 0xaaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ffaaffaa0000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000afafafaf0f0f0f0f
  | 2, 3 => 0x5555000055550000000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000ff00f000ff000000000000000000000000000000000000000000000000000000ffff0000ffffff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000ff00ff0088008800000000000000000000000000000000000000000000000000f0f0f0f000f000f0
  | 2, 4 => 0x303030300000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 2, 5 => 0xf0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000f0f0f0f0f00000000000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000fffff0f0ffffc0c0000000000000000000000000000000000000000000000000ffff00f0ffff00f0
  | 2, 6 => 0xffffffaaffff0000000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000ffffffff00aa00aa000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ff0fff0f0f0f0f0f000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000f000f00000000000
  | 2, 7 => 0xffffffff03030303000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000aaffaaff00ff00ff000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ffffffff55ff55ff000000000000000000000000000000000000000000000000f0fff0ff00ff00ff
  | 2, 8 => 0xaaaaaaaa88008800000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffffffff00f000f0000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000eeaaeeaacc00cc00
  | 2, 9 => 0xff00aa00ff000000000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fcccfcccfcccfccc00000000000000000000000000000000000000000000000000f000f0f0f0f0f00000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000fffff000ffff0000
  | 2, 10 => 0xfcf0fcf0cc00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f000f000c000c000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000fafaf0f0aaaa0000000000000000000000000000000000000000000000000000ffffffff0a0a0a0a
  | 2, 11 => 0xff00ff00c000c000000000000000000000000000000000000000000000000000ffffffffdddddddd000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ff11ff11ff11ff110000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f000000000000000000000000000000000000000000000000fffcfffccccccccc00000000000000000000000000000000000000000000000088888888aaaaaaaa000000000000000000000000000000000000000000000000000000000000aaaa
  | 2, 12 => 0xff00ff00fc00fc00000000000000000000000000000000000000000000000000ffffffffffffc0c0000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa0000000000000000000000000000000000000000000000000f0f0f0f0f0fffff000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea00000000000000000000000000000000000000000000000000000f0f0000ffff000000000000000000000000000000000000000000000000ffffffffeeeecccc000000000000000000000000000000000000000000000000ffffffff55550000
  | 2, 13 => 0xa0a0a0a0808080800000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f0000000000000000000000000000000000000000000000000ffccff00cccc0000000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ccccffffcccccccc000000000000000000000000000000000000000000000000ffffffff000f000f000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 2, 14 => 0x77777777000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000fff0fff0fff0000000000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000f0fff0ff00000000000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000003333222233332222000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 2, 15 => 0xfcfcfcfcfcfc0000000000000000000000000000000000000000000000000000f0c0f0c000000000000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ffffff00cccccc00000000000000000000000000000000000000000000000000000055550000ffff
  | 3, 0 => 0xff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffff8888ffff888800000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f5f5f5f500000000000000000000000000000000000000000000000000000000ffff3333000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c
  | 3, 1 => 0xffffffff55005500000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffff0000ffff333300000000000000000000000000000000000000000000000055555555777777770000000000000000000000000000000000000000000000003333777733337777
  | 3, 2 => 0xffffffffffff8888000000000000000000000000000000000000000000000000ffffaa00ffffaa000000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000f8f8f8f88888888800000000000000000000000000000000000000000000000000000000222222220000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000002222222200000000000000000000000000000000000000000000000000000000ffff0055ffff0055
  | 3, 3 => 0xf0ff0000f0ff0000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff0fff0fff0000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222
  | 3, 4 => 0x333300003333000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000ffffeeeeffffcccc000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000000000005555ffff000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000ffffffffffffaaaa
  | 3, 5 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000aa00aa00aa000000000000000000000000000000000000000000000000000000ffff0000ffffaaaa000000000000000000000000000000000000000000000000555555555555ffff00000000000000000000000000000000000000000000000011111111333333330000000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000003333ffff000000000000000000000000000000000000000000000000cccccccc88888888
  | 3, 6 => 0xeeeeeeee0000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff3333333300000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000055005500ff00ff00000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000f0f0a0a000000000
  | 3, 7 => 0xfafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ffffff0000000000
  | 3, 8 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000afafafafafafafaf00000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000fefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0
  | 3, 9 => 0xf000f000f000f00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa00000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffccff00ffccff00
  | 3, 10 => 0xcccccccc000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 3, 11 => 0xfcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 3, 12 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000ff00cc00ff00cc0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0
  | 3, 13 => 0xffffcccccccccccc0000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000a000a000a000a000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3008160a40102410074030080a0440180802004
  | 5, 0, 0 => 0x13818121002281804260a07542406048384aa0601090162350308842140ea84804091007540c1f048503aa12030083c1d503024381b0d2818120e07835406020485032a02048601e175090582a1409a8480c090204540c090803c08a06048381a0c5
  | 5, 0, 1 => 0x3024741002281872090a075460380485036a121b824281d51b0086a140ea81804090a0d1456090e8bc58a06198c8281d509018041418a8c004090e8bd424020588c5ca06168503a2c513818120e06a8ac04090a06540c2a148503aa280302420045
  | 5, 0, 2 => 0x9018042324a8480c320a121424022391008a061c824283b501024304602291404090a07540c091207036a1203008884350302484140ea904043f0a075404090a07480a061f8503a2c51f008120809a8187a090a075404090e8bc78a0601024283b5
  | 5, 0, 3 => 0x9160ae140da8480c092b06d424060102caaa0601150281d503008a6440228480c0222011424060114808a0628824281d50314012140ea93c04090a04d404092383c08a4e030088804509024381b172848044d0588d40c022605096a30010503a4a5
  | 5, 0, 4 => 0x1024744702298404600a075424060e06c94a5f03008162350901804142f2818040904119424580487036a5d010243a2f518024281d16281804092e0ed424060100400a5b01024285a52701804010029640c0200801404090a06076a3904850301d5
  | 5, 0, 5 => 0x30087e140ca81804091d8bd40c39048745ea1203024d21b509008121434281844670a075404090a0ec5ca39048503a2e53308812140ea818ca090703545602048645ea6401024101d50300888142d28489a630587540c62048383aa120302c462c5
  | 5, 0, 6 => 0x3008e8140ea8480c140e9cd40c090e03c36a7238824281d509018120e06a818a6090801140c023800400a0601110de045031b812140ea818121c0d8314da020486076a4e030241c0d5368e412180ea818046c0a00140c02358503aa6a010243a2f5
  | 5, 0, 7 => 0x300812143ea9f004090a04d40c7b04850b4a02048201e1350300848010029e804090a07545602048745ea79011e0281d503008127723281804141d92944e060487036a1203024ec0450113498140ea8480c02009d542402220105ca6401054281d5
  | 5, 0, 8 => 0x3008121444290404090a0ed424060486d0ea061c8fc281d5090082a0809a8ac04140e92942406430503aa06010503a85542008121403a8c02c090a07540c0204a0c08a12030243a82509018c60b11a81804090a2055000204874fea1203024fc045
  | 5, 0, 9 => 0x901864900ea8480c102201140c0204a3c08a0601024288e503008128d0ea8480c8c00801424060102516a02048503a3c5010248e142d28480c44020b140c020588d14a0601110080c503008981411a9902c090a07540c09120381aa120300812895
  | 6, 0, 0 => 0x1804094d8503ac000901804094d0758009901024281d173000240649850002c600008a6090e8bc5cc0009008129823811800064b808281d2530000c02498501e0060000812140e9685cc000300812960a06580006010243a2f4ab0000c0204a50281d6000480c934605000c0003008121411a298000229a4812140eb0012202120503a2e6
  | 6, 0, 1 => 0xa00c02048503ac000929404140ea918000601024281d51b0000ca231824281d60001804091f8503ac003200812350a0758000601284121d17b00024a038824281960004870090a06c5cc000901804090a27d8004e03008121411b0013c0601024281d60004804150a07426c0003008121d17a75800270300812140eb0002402048503a9c6
  | 6, 0, 2 => 0x8123a238503ac002701804150a075800060102556140eb00004090a0645c0c6002a804090a07418c0003008121d2d0bd800120300812a90eb0002406048503aa86001380c0204a6008c005381804090a075800120318c12140cb000240249a48280060009c0c02048043ac004881804240e8bd8000604890281916300024025302c3a2e6
  | 6, 0, 3 => 0x300812320a0748ce001f018040904075800125900812140eb0002406588243ab060001804090a0755ec005701804090a07580006048503a1a16300024061c024362f60001812780a07458c005681804090e8bd800022682448140eb000240601024282360001804090a16800c000901804670a075800120300812ac0230013206010243a2f6
  | 6, 0, 4 => 0x4954090a07458c0001024280f0c8b98000601024322f0630000c02120503a4a6002a804090a0741ec000901804150a0758000611024281d1630000c02048501a0c60001804530485046c000901804b80a07580006048503ab71630016c0601024281d6000480c0204a6008c000300812b50a0758001203009680b0eb0000c8c59824281d6
  | 6, 0, 5 => 0x1804c5048503ac006200812140e8b9800c301024281d173001840611024281d6000480c090a07582c0003008281d60129800bf03024281d1630017c0601024281d60001804090a0757ac001381804bc0a07580006012ec12140eb00004090a075742e60004812140c8b05cc000300944090a065800270300926140030002406012e4281d6
  | 6, 0, 6 => 0x3480c090a07458c001381872090a0758004e010503a4a1730000c0229854281d60034404090a0745cc000901804d00eb3d80006010243a2f6730019a0601024281d6000481247080503ac000901812140eb31800120332c281d6530000c0229825300460001804090a07592c000300990090a075800c70300812140eb0000c020a0758c4a6
  | 6, 0, 7 => 0x18124c0a07458c006d01804090a07580006010241e1917b0002406048501a2c60004908160485026c002736404140e9298000658824480e0eb0000c02048503ad860001804090a03c1ac001f01812140e8b180006010745ed72530002406010503ad66003540c02048503ac001381804090a0ed800d40300812140eb001a606048503a2c6
  | 6, 0, 8 => 0x1380c09080503ac006201804090e8bd800060137c12140cb0018606010243a2f60013812140c07458c006f01804090a075800060137412140eb0000c02048745eba600018e08c048503ac000300812dc0a0658001203024322f16300024060b02428196002d80c02048501ec0009008121409b6d8002703008121425b0180409190503a5a7
  | 6, 0, 9 => 0x48044d048745ec000300812140eb918002703025c61d163000c202298d4281d6000480c7b048503ac0027018041d1792980006010503a46253001a206010243a2f6000480c022207408c007101812140e8b1800e10300812140eb0000c70048503a2c60004804140e9285cc007000812140e8b98004e0300812770eb000c8060102428196
  | 6, 0, 10 => 0x480cb1108383ac00011c124090a075800120302420140eb00024060484028046002d80c0204851d6c001380812140c8b980002298503a4a1730000c0204ba83ae960009d5402048503ac0009019d0320a075800122c008121d17b001ce0601024281d6000480c02048504ac0003008281d252558000601024281d733000240672824281d6
  | 6, 0, 11 => 0x184409190503ac000314c12100a07580006013c012140eb0000cef01024281960001854023c0503ac002781804090a0758000601110de140eb001dc060102428196003b404090a0745cc000300942140e929800000300812141da8002406010745e4a6000000c39048503aa0003008281d25275800ec0300812140eb000240601024ee1d6
  | 6, 0, 12 => 0x180409120203ac005681804140e92980006013d812140eb000246d010603a4a6003d40c02048503ac004c81804140e9298001203024280e06b0004e0601024322f60001804530e8bc94c00033d004090a07580012012989a0b0eb0004e0601024280d60001804140e96894c000901812f30a075800f203008121d17b0000c0204bc4281d6
  | 6, 0, 13 => 0x3f80c02048503ac000901804b40a0018000601050324a0630004e0601025fa1d6001380c63048503ac006181812140c8b1800fc01024280f1730002406010243a8760001804094b0503ac0009019f6090a075800060102428fa0cb0002406013e4281d6000180409148503ac005b00812140c8b9800120300812f80eb0000c020485032f76
  | 6, 0, 14 => 0xc00c02048503ac000901804570a065800b603008121917b002080611024281d60000812140e8ba06c001f01804150a075800060102530142d30000c090a4083a2c6000191809120503ac00090180409080118010103008121d17b0002458048503a1b6000480c020087400c000900812140ec018000601024281d03b0000c02048503aff6
  | 6, 0, 15 => 0x280a671048503ac00030a864140e83180006048503ac61630000c020a03c324a60000812140e8b818c007e0180409078bd800120300a0c14003000240631824281d6000480409040745cc000300842140e831800068280812140eb0000c020485032d76000000602048503aa000900888140e8b98000604890281d16300024020491c28196
  | 6, 1, 0 => 0x480c02220745ec000300812140ec298001203008121d84b0004e0601024b81d6003d40c020485076c006881804140e929800f5030e412140eb0000c5331824281d6001380c020485032c000124812240a07580012030c8281d8430002406010241c0d6003100c020a07494c000300812140ec1d8001203024ec140eb00024060a064942c6
  | 6, 1, 1 => 0x480c020485222c000300829100e92980006150c8281d07b00004090a0741e2e60000812140e8ba1ec0003008121d17831800122c008281d2530021c060102428196000480c210a07458c008681804090a0758000601084281d07b0000c0204850b4136000ac04090a0745ec000923012140e8b98000601024281d8630021606048503a2c6
  | 6, 1, 2 => 0x5602048503aa000901812148bc598001203024281b8ab0009c8001024281d60014c12140e8b05cc000300813140a07580006011e0281d0030002406049f8281d60000024060111008a008980812140e8b9800e2010503a4a173001a206588241c1d60001804097505032c006181812140ec498000670008281d25300024060102428196
  | 6, 1, 3 => 0x43804090a075eec008e01804090a0758000601025b8140eb0004e0601050324a6000480c020485236c008d01812140e8b1800061c024281b0630000c02048741e2f60001804530485032c0003008121d17c3d800060146412140eb001080229824281360001813180a07458c00090180409008658006d01024301d0630002406460243a2f6
  | 6, 1, 4 => 0x1804090a07648c009181804090a075800120300a441490b000252001024291f60001a2602048745ec0071018041d179298000601024481411b00024068f0503a2c6002440c240a07458c0009019620e0e9298000601024281974b0017e02048d4281d6001900c02048503ac000300a3a090a075800060137c12140eb0000c025302c3a0c6
  | 6, 1, 5 => 0x480c210a0383ac000901a5a090a075800060102658140eb000240601024292b60004a5402048503ac009481804090a075800270300842140eb0002528048503a2c60001804090a0764ec000900812140ec9980006011306a140eb0000cb111024281d6001b404090c0741ec0001024281d1749580006298243a2f1630000c530b024281d6
  | 6, 1, 6 => 0x3b80c02048503ac005b01804140c9298002801024281d1730000c02260503a006000185432980503ac000300812140ecc5800060102506140eb0020206010503a4a60000813300a0745cc009181804090e075800120300a5e140eb0000c025302c3a0f6004b80c02048503ac001381854320a07580002048745e2e4eb0004e02048503a2e6
  | 6, 1, 7 => 0x1804090a075eec001401804090e8bd801370300812140eb00000120300802005000180409980745ec001381804090e8bd80006010266c140eb0026a0601024281d60004804090a08c5cc007a80812140c075800fc03008280f253002680601024281d600019de02048503ac000901a66320a0758000699008281d2530000c3889824281b6
  | 6, 1, 8 => 0x480c020488c5ec0001024281d172f5800c303024281d1630000c021102428196004e40c02048503ac00139b404090c0758001203008101d2530000c02048516e196001380c022b8503ac0009018120e0e8358001201054281d1730000c029c024281d60004804090c0742ec002c00812140e831800b601024281d173000240204a60082e6
  | 6, 1, 9 => 0x2d80c02048745ec007a81804092e075800060489020140eb000244d048503a2c6000480c020580008c0009018053e0a07580027030094c0b0eb0027a066f824281d6001380c140e92858c006881812140e8b18000601024293c0eb0000c0204cec3a2f60004954020485032c0009018133a07075800c403024281d1630000c020a074940c6
  | 6, 1, 10 => 0x480c02a10503ac0003008281d0792980006010503a4a87b0007c060102428196000480c020587682c000901918140e929800841f008121409b0000c0204d00281d6000480c020a8745ec000916012140e8b18013f0300812140eb001a60601024281960000c04090a07400c000102474140e8b98001203008ae140eb000b002048503a0f6
  | 6, 1, 11 => 0x3880c020485032c000300812140ed2d80006011c012140cb0000c53048503b4a60009e9202048503ac00a401804090a0758000601024281da3b0002471048503b466000180545048745ec000114c12470a07580012030094c0b11b0009c020485030196005100c090a07458c000901804570e075801430300812080eb00024060a074942c6
  | 6, 1, 12 => 0x9cb002048503ac00a801804140e92980012010745e4a17300004140e9285c9d600018054f048503ac00270180409008758014e0300812140eb000254d01024281d600018a6140e92858c000300812140e9fd80012308086a1d17b0004e0601025c6196003c80c090a07458c0009018054c058758000601024741d17b0000c024985000fa6
  | 6, 1, 13 => 0x1804440a07418c002701804930a001800120300aa8140eb0000c6304890281d6000180409a98503ac00090186414a9075800640102428180eb0004e06010503a4a600009be090a0603ac0032aa804090a075800f501024281d173001860629824281d6000180551048503ac00090180409008758006103008f0140eb0000c970102428196
  | 6, 1, 14 => 0x480c024985000c007a81804090e8bd8000632808121406b0009c0601024283b6005540c02048503ac002701872090a0758000601025b81d0230000c0229824381d6001b40c021f8503ac001396c04090a075800060114c12010eb0005006010503a4a60001804090407418c000300812140eba580006014c0281d25300024022682428236
  | 6, 1, 15 => 0x1804090a076b0c000901804090a0ed800060155c12140eb0002463048503a2e60018588021a8503ac000901872090a075800120300926010030016c06010503a4a6000480c024c01094c003e01804090a0758004e0355812140eb0000c02048203a0f6000480c440a07458c000323012140e83180006010503a4a57b0000c02220503a0f6
  | 6, 2, 0 => 0x480d56048503ac000300abe090a075800120300812142ab0009c0204850322e60000812140c075eec00af01804090a0658015d0300812140eb000240601024284b60001804090a0658cc000901ab8090a0758001203008281dadb0000012030241c0d50001ab402048503ac000300812140ed65800f53680812180eb0000c0229a4c28006
  | 6, 2, 1 => 0x944090a0745cc00b301804090a07580002048745e2e0630009cd90102428196000480c0204d9408c000300812140ed91800120318c121d17b0000c021d0503a4a6000480c02b185000c000300812140ed89800d503008281d2530000c02048645ed76005840c02048503ac00033800409070758000646024281d07b002c0060102428196
  | 6, 2, 2 => 0x1804090a0652ac001381804090407580012b580812140eb0000c0204da8281d6005a40c02048503ac001381804440a0758000689824281d163001c4060a074942c6000480d680485036c002701804090c8bd800060102428460cb000249246024281d6000480c2a1905032c000900812140c8b9800270359c12140eb0000c0211024281d6
  | 6, 2, 3 => 0x49000204876dcc000900812470e811800060128412140cb000c802048503a2e6000480c02048645ec000137c12140e8b9800060102428194eb000248401024262f60000812dc0a0745cc00030081214b68758000601288121d17b00004090e83c5e2e600008a6090a0645cc00035b004090a0758000601024280f0bb001a40601024281d6
  | 6, 2, 4 => 0x480c0204876e2c00091b404090c0658000601025b81d17b00132060102428196000480c024c11008c0003008a6090c8bd800a04c80812140eb001080601024284660001804090a16832c00091c412140edc18000015808121d17a8009c80010243a2f6003880c02048503ac001381918090a075800910300848140cb0000c02048503b6f6
  | 6, 2, 5 => 0x18043a220503ac0013808121d178b980012030242823163000240601298161960001804150a07418c00035cc12140e8b18006403008121d17b0000c0204a60080c6000480c020a8203ac00030094ca20587580012030c8281db930000c026f8243a2f6002440c023c0503ac005681804090a065800f503008281d2530000c0238024021d6
  | 6, 2, 6 => 0x480c090a07036c000300812140ede18001203054281d1630000c02048503b7760018404350a07418c00035d804090a0758000601054281d07b00024a0388503a4a60000812140e8b9eec000300812980781180006ba80812140eb000c88401024281d6000180409478503ac000300812140edd18000601090ae140eb000244d31824281d6
  | 6, 2, 7 => 0x1380c020a06494c006881804090a065800120304088140eb0000c02048745ef76003f00c02048508cc006201804090a0658000601086fc140eb0002406be824281d600008281d250b818c00091e404350a0758017c0300812140eb0002406048503b7b60036404090a075eec000901870090a5e980002048503afa173002f20601024281d6
  | 6, 2, 8 => 0x9c0c0204a6008c00af01804090a07580012030082819253000248401050264a6000ac0c02048503ac000901804140ee018000601024281d60300024140e928582e60001804a20a07494c00010503a0f250b980006010745e4a063000245801024281960001804090ebe85ec0001024281d6b8b980006015fc12140eb000c2021a8503a0f6
  | 6, 2, 9 => 0x1804dc0a07494c00090183a2f250b180012c280812180eb0000c020e83c5e4a60043804090a0745cc000901804090e06d8001203024281dc2300050060102530046003f00c0204850b4c0003008121d17b5d8000601024281dc1b00024020491c3a2f60001805820485032c001381804150a0758004e030a864140eb0030206010243a2f6
  | 6, 2, 10 => 0x1804090a0752ac0003008121d179fd8001203008138c0eb0000c02048501f8b60001804931205000c001398404350a0758018a0300812140eb0009c06010243a2f60001804090a0748cc000300812140ee258000204ba8281d1730000c02048508c0460026404090a07426c000901854320a0758001203008121dc430002406c38243b866
  | 6, 2, 11 => 0x180409750745ec000300942090a07580002048503a2e74b000259001024281d6000480c02048745ec008081804090a065800f52080812140eb0031e060102428196000480c8c0a07400c000300812140ee3980027010503a4a1730000c2a298c8281d6000180424c68503ac000114c12140e8b98010e03008121d17b0002402048043a2e6
  | 6, 2, 12 => 0x480c022205032c005500812240a0758004e01024281dc93000240601298161d60001804140e929eec0003008121d17ba58000632808281d253000240601026740460009c0c020e8bc94c002700812180e811800990300812140eb0000c02298243a2f60001804090e8bf22c000300812981d0118000601024281d2d30009c0601298161d6
  | 6, 2, 13 => 0x844090a0745cc000300812140cc3d8008401024280f09b00004090a0756e2e60001804140eb5c94c00090088e140e92980012030a8281dcab0000c02ca024281d60001804090a07726c000901804092b07580006010242819063001080204850260c6001b40453048603ac0009018040904065800120300812900eb00024840102410136
  | 6, 2, 14 => 0x812140c8b93ac000337c12140e8b18010e03008281d2530007c02048503a2e6000180422048745ec000901804210a03580006010243ab717b000240601027379a600018a6090a06458c00090180409cce61801970300812140eb0009c06010503a4a600008136a0a0745cc006881804090a0758004ecb00812140eb0000c02048501e196
  | 6, 2, 15 => 0x480c020e07494c00090180409d08758003e03008121d17b0004e840102428136000480c020087494c00d001804090a11980012cf824281d1630033c0601024285a60009c0409718745cc000916004090e0758019d0300812140eb0000c02750503a4a6000480c020a07494c00090081219178b98000601024281dce3000c806048503a2c6
  | 6, 3, 0 => 0x4804090407426c000337c121407075800065894c120e0eb0000c2a4b8c8281d60025c04090a0745cc00a181804090a0758002b010243a2f6bb0000c0204e8c281d60001804090a07744c007681804090a07580006010503a4a74b000500601024281960001804099805032c002700812180e8bd8000204850301d2330004e060102428196
  | 6, 3, 1 => 0x1804091d05032c00090182c150a075800020491c281d07b000242b010243a2f6001380c02048203ac004c80812140c075800064b808121d17b0000c140e928580c60001812140ebe858c005b01804090a065801a603008121d17b0000c02048503ba56006900c02048503ac005701804090a065800061980812140eb0000409238503a0c6
  | 6, 3, 2 => 0x1804090087418c00d901804090a075800060102762140eb0000c020aec0281d60004b5e06190503ac000300812140eeb9801ad0300812140eb0000c02048503bac60001804090a07756c000300812140eea98000601024281dd4b000240601024101d600018281d0792858c00138180409d4075800120300812690eb0002402048603ba76
  | 6, 3, 3 => 0x480c02048136cc00da81804090eb5d80027030503a4a163000240601025304360001804090a07768c002736404090e8bd80002048503a2e4ab0000c02048043a0f60001804090a07766c001380812470a0758004e010243a2f17300004090a0748c2e6001b40c020485076c00090a864140e8b98002b03008121d17b00004090e8bdae2e6
  | 6, 3, 4 => 0x1804090a0776ec0003008121d230bd80012030a8641d17b0002402048745e2e60001804090a07476c000300812e30eba5800f50300812140cb00024060102428486
  | 7, 0, 0 => 0x4b740601024281d7000480c2a048503a2c7000004e0601024281d6000480c02dc824281d7000185402048503a0f7001380c02048503a46700003700601024281d6000480c02b4024281d7000480c02048503b707000180409120c8281d7001382402048503a2e7000480c02048503b8b7003082406010243a2f70004804094c0503a2e7000180409120503a137006d42406010243a2f7
  | 7, 0, 1 => 0x6f8240601024281d7001382406010243a2f7000480c02048503a4670004b7a0601024281d7000480c0204a603a2f700048c20238824281d70001804090a074360c70004804090a0383a2e700000500601024281d600048c202048503a2e7000480c020a02c3a007000480c0204853781d7000000c0204cc0281d60004962aa01024281d7000480dbb01024281d7000480c02048745ed77
  | 7, 0, 2 => 0x16c0601024281d6000494006010503a4a70000024060102530046000480c02048383a2f700048c206010243a2f7000480c090a07459c17000480453048503a2e7000000c02048503aaf6000480409190503a2e7000480c0204853801d7000480cb101024280d7000480c02048503a957000480c020a38c3a4a7000480c02df824281d70000024060102428236003f024060102428197
  | 7, 0, 3 => 0x480c02048c83a2f7000480c02e1024281d7000180493048503a0c7000480c02048503a5a70030c0c02048503a2c700048da060102428197001380c02048503a1970009c0c2a01024281d7000480c0204874262f7000480c0204850324a7000480c0250824281d7000000c02120503a4a6000480c38010242819700000240601054281d6000480c090a074362c70001804090a0741e1b7
  | 7, 0, 4 => 0x480c2a048c8281d7000480c02048503b4a7000480c02048503a197000480c020485008197000480c0204850021d7000490802048503a137000480c0204884281d7000002461010d4281d6000480c02048503bc37000480c0299824281d7002b4240601024281d7000000c02048e8281d6000480c02048503b9a700049320601024281d7000480c02298243a2f70001804091a8503a0c7
  | 7, 0, 5 => 0x4b8c0601024281d7000480c091a8503a2c700018045338824281d7000480c93048503a2c7000480c020a074942c70001804091a8503a0f7000480c0204850320c7000180493048503a0f7000180453048503a2e7003d44e0601024281d70000024020a074942e6002fc0c0204890281d7000480c02048538a1d7000480c02048503bc47000480c9346024281d7000480c020485016197
  | 7, 0, 6 => 0x30c240601024281d7000480c09190503a1b700049080601024281d7000480c090a07459127000480c02048501e19700185880601024281d70004b8e0601024281d7002440c0204890281d7000002406010745e4a600048049349024281d7000480c090a074002c700000240604840281d6003082406010503a4a7000180453048503a19700139080601024281d70009c0c02048503a1b7
  | 7, 0, 7 => 0x9c0c02048d4281d70009c0c0249824281d7000480c0253024161d7000480c02048503b987000480c02048603a047002100c0229824281d7002800c02048503a0c70001804096e0503a0f70001805c9048503a0f700001ea0601024281d600019620204890281d7001382406010503a4a700344240601024281d7000480dc801024281d7003440c02048501c1d7000480c024c0503a4a7
  | 7, 0, 8 => 0x496202048503a2e7000480c02190503a4a7003c8240601024281d7000480c02048503a437000480cb101084281d7002800c02048503a0f70004b0a0601024281d700139f80601024281d7000480c020a074264a7000480c0204d94281d7000480c02048503b927000480dca01024281d7002442402048503a2e7000480c020a0383a4a700048c206010503a4a7000480c020485032eb7
  | 7, 0, 9 => 0x1380c02048503a4a7000480c0204852a41d70001804090a074580c700018040912050301d7003f0240601024281d70001804a604890281d7001380c3801024281d7000480c02048503bcc70000004090a0745c0c6004f49c0601024281d700000240631824281d6000480c02048503bcb7000000c09120503a2c60009c24060102428197000480c02298503a4a700019c00229824281d7
  | 7, 0, 10 => 0x4090a0741e2e6000000c02048745e0c6000480c3801024281d70009c0c0204851c61d700404240601024281d7004f4240601024281d7003f00c0229824281d70001b9c0229824281d7000480c02048503bcd7000480c0219050161d700138da0601024281d7003080c02048503a0c7000480cb1010243a2f70004b2c0601024281d7000009c060102428196000480c0204850322f7
  | 7, 0, 11 => 0x3082406048503a2c700018700229824281d7000480c3801024381d7003080c02048503a0f700048da0601024281d70009d400601024281d70001804094c0503a0c7001380c0204850161d70000024060102428196001380c02048503a04700000248401024281360001804090a0741e2c7000480c02048503a4a7000480c024c110281d7002d824060102428197000000c0251024281d6
  | 7, 0, 12 => 0xc80601024281d60001804090a0383a0c7000000c026f824281d6002107c0601024281d7000480c0204850161d7000480c02048503a047000480c02e8024281d7000000c0204b70281d6001b40c0229824281d7001380c0204850b81d7000000c02048741e2f6000000c022982428196000480c020a07495cf7000180453048503a4a70004a40060102428197001380c02048503a0c7
  | 7, 0, 13 => 0x9c0c02048503a2c7000480c02048503acf7000180409190503a0c7000004e02048503a2e6000480dd201024281d7000480c0204850b81d700018045304850161d7000180453048503a0470001804090a074260c7001380c02048503a0f7000480c09e88503a2c7000480c02048603a2f7000480c0204b40281d70001804094c0503a0f7000494006048c8281d7000494a06010503a4a7
  | 7, 0, 14 => 0x4e06010243a2f6000480c021a8503a007000480c02498503a007000480ccb048503a2c700754240601024281d70001804090a0741e137000480c029102428197000480c0204f50281d7000480c020485033217003084e0601024281d7000480c02048503b0f7000480c090a0383a2c7000480c02e9824281d7000480c0283024281d7000480c2a01024281970001804090a0383a0f7
  | 7, 0, 15 => 0x1804090a0745ed77000000c02048503afa6001384e0601024281d7000480c02048503bd8709018040919050301d8000480c02048503bd770004804090a0745c9d7000480cb1010503a4a70009c0c0204a60281d7000480c0204910281d7000000c02048503af7600018047104890281d7000480c53048503a2c7003882406010503a4a7000180409190503a0f7007584e0601024281d7
  | 7, 1, 0 => 0x4804090a074322e7000a0240601024281d70009c0c02048503a137000000c02048503ad760000024020491c281d60009c240601024281d70000024060115c281d6001380c02048503a2f7000480dda01024281d70009c0c02048501c1d7000480dd901024281d7000480c0204850331f7000480c02048503b727000000c020a074940c6000018606048503a2c6000480c020485036197
  | 7, 1, 1 => 0x480c02388243a2f7006809c0601024281d7000480c02048d4281970009c0c02048503ae97000480c02048745e2e7000480c020a0603a4a7000480c02530503a4a7000009c0601024281d6000180409194c0281d7000480c02048503a2f7000480c02048503b7a70009c0c0229824281d70009c0c02048c8281d70000024060a074942c600678240601024281d7000000c020a0741e4a6
  | 7, 1, 2 => 0x480c0253050161d700680240601024281d7000490802048503a2e7000000c0204ba8281d600000240601024281d600048da0204850301d7000480c0204ce8281d7000480c02048745fc47002d8240601024281d7000180453048503a2f7000480c0204874322f7000480cd9010243a2f70001804094c0e8281d7000021c0601024281d6000480c02048503a0d7000480c090a45c3a2c7
  | 7, 1, 3 => 0x196202048503a0f70000024060124c28006000480c0204851c6197000480c020482c3a0470004804090a0745d927000490806010243a2f7000480ddc01024281d7001380c2a01024281d70076c240601024281d7000000c02048503ae96000196202048503a0c7000004e06010503a4a6000000c0229824281d6000480c02048503ba7700000240601024021d60004a400601024281d7
  | 7, 1, 4 => 0x1380c02048503a1b700018540229824281d7003f02402048503a2e70004804090a0745dcc7000480c02048503b217003d49c0601024281d7000480c3801024281b70004804090a0745dcb7000480ddd01024281d7000180409120503a4a70004940060102428197000480c0204854281d700018700204890281d7000480c2a01024281d70009c0c0211024281d7000480c02048745f987
  | 7, 1, 5 => 0x480cd9010503a4a70004804090a074942e7003f02406010243a2f7000000c0211024281d6000480c02048503a1b7000480c020485036047000000c02048503ab76000487002048503a2e70001804090a07400fa700018040912050161d7000480c020a074942e7003d4240601024281d700048c202048d4281d7000480c0204e6c281970001bba0229824281d70001804090a0603a0c7
  | 7, 1, 6 => 0x48da06010243a2f700000240601024322f60004804090a074082e7000480c02048745e4a7000007c0601024281d6000480c38010243a2f7003082406010242819700001a60601024281d6000180453048503a1b7000480c0204f78281d700048da02048503a2e70009c0cb101024281d70001804090a0603a0f700000240204850322e60000024aa01024281d6000480c020a074324a7
  | 7, 1, 7 => 0x780240601024281d70004804090a0741e2e7000480c02ef824281d7000480c02048745e0c70009c0c0204850301d7000480c0204874082f7000480c02e80243a2f700138240601024281970001804090a07418957000004e0601025c61d6000480c0204a602819700001c40601024281d6000490806010503a4a7000000c0238024281d60004804090a0745c0c7000009c0204850301d6
  | 7, 1, 8 => 0x480c0204f90281d7000480c02048741e2f7000480c022982428197000480c02048c828197000480c02048503be370001804090a0745c0c7001380c0204851c61d70004bc40601024281d7000480c020485026197000180453048503a007000480c0204850101d7000480c02048503b417001380c026f824281d7000000c9701024281d6000480c0204853321d70004bc20601024281d7
  | 7, 1, 9 => 0x18549701024281d70001804090a0741e197000480c71048503a2c700049400601024281d70009c2402048503a2e70001804090a0741e2e7002640c02048503a0f7003f02406010503a4a7000480c02f3024281d700048c80601024281d70001804090a074320c700139400601024281d7000480c026f824281d70001804090a07419e57000480c02a6024281d7000480c0204b70281d7
  | 7, 1, 10 => 0x9c2406010243a2f7000480c02048503be87000480c0204e6c281d7000009c02048503a2e600048da06010503a4a70004804090a0745e2e700000240601050324a6002800c0229824281d7002100c02048503a0c7000480de701024281d7000000c02048503ac66000480c02048503a497000480c02048745f6e7000480c02048503bb6700049080601024101d7001380c02048503af77
  | 7, 1, 11 => 0x480c020a074940c70009c0c02048503a2e7000009c06010243a2f6000000c02048503a466000002406150c8281d6000002402048503a2e6002100c02048503a0f7000480c020a074084a7000480c0246024281d70009c0c02048503a5a70004804094c11c281d700049000601024281d700139840601024281d7000480c02048503af77000009cd901024281d6000000c02048745ed76
  | 7, 1, 12 => 0x1220601090281d6000480c020a0741e4a70004b5e0601024281d7000000c0250824281d600758240601024281d7000002406010243a2f6000000c02048503a9d6000480c0204ab0281d7000000453048503a2e600018049338024281d70009c0c02048503a197001380c0204a60281d700308240601024281d70009c0cd901024281d7000000c02048503a956006d4240601024281d7
  | 7, 1, 13 => 0x240601298161d6001380c02048c8281d7000480cb1010242819700018045304a60281d70009d080601024281d7002d80c02048503a197000485402048503a2e7000015a0601024281d600000246d01024301d600001320601024281d600138240601024281d7000000c02298243a2f6000000c02048503a5a6000480c0204a60281d7000480c0204a6028047003f00c02048503a0c7
  | 7, 1, 14 => 0xc02048501e196000480c02048503ae970004804090a074362e70001804090a074080c7000480c38048503a2c70009c2406010503a4a7000480c02048c8281d70004bd20601024281d7000480c2a010243a2f7001840c0229824281d7000480c0265824281d7001b40c02048503a0c7000000c0204850320c6003f00c02048503a0f7000480c020a07495d87001380c0229824281d7
  | 7, 1, 15 => 0x480c02048503bcf7000002406010503a4a60001804090a074190f700000245801024281d6000480c0204874362f70001804090a0741e0470009df80601024281d70004bd40601024281d7000480c020a07494a47000480c020485030197000009c06010503a4a600001a20601024281d6000480c020a0745e4a70001804a651024281d7001b40c02048503a0f700049080601054281d7
  | 7, 2, 0 => 0x1380cb101024281d7000480c0204e643a2f7000016c06010242819600002020601024281d6000a00c02048503a0470009c0c02048503a0c70009c0c02048503a047000480c02f6024281d7000480c02048503b957000480c0204853d61d7000480c0211024281d7000494a0601024281d70001804090a07419d770009cda0601024281d7000004e060102428196000480c02048503a177
  | 7, 2, 1 => 0x1804090a0741e2f7000480cd90102428197000000c02048503a0c600000240601024101d6000480c02048503bee7000480c0204850322e7000480cb101024281d7002440c0229824281d7000480c0204850339a7000480c0204a603a0470009c0c02048503a0f7000480c0204fb4281d70004804090a38c3a2e70001804090a0745e0c700001f80601024280f600138240204850301d7
  | 7, 2, 2 => 0x4bde0601024281d7000480c02048503adb7000480c02048503b087000002402048745e2e60009c0c02048503a2f70000004090a0745c9d6003d4da0601024281d7000480c0204853501d7000185402048503a0c7000490006010243a2f7006784e0601024281d70009c0c4101024281d70004908060102428197000000c02048503a0f6000480c0204b8c3a2f7
  | 8, 0, 0 => 0x138480c02048503ae120300812140e83dc240601024281d0638480c0204850161d70901804090a07408e123681804090a075c00120300812140cb0480c02048503a4a7090187002048503aefc0901804090a075c24840300812140eb8480c02048503a19709019b202048503ae1203008e2090a075c240601024281d1738004e0601024281d6
  | 8, 0, 1 => 0x90180453048503ae120300812320a075c240601024281d09b938240601024281d70901804094c0503ae000901804090e8bd984120300812140eb8002402048503a2e6092800c02048503ae1203008121471875c240601024281d0db8480c2a01024281d7000180453048503ac000901804090a0758004e0300812140eb0480c02048503a2f7
  | 8, 0, 2 => 0x480c0204850301d70001804090a0741ec000300812140e831824065880812140eb8002406010503a4a6
  | 9, 0, 0 => 0x240601024281d6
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
  | 0, 0 => 0xcd0c00cd0000000000000000000000000000000000000000000000000000000fff000fff000000000000000000000000000000000000000000000000000000003cc3803cc1000000000000000000000000000000000000000000000000000000000070000070000000000000000000000000000000000000000000000000000fff018fff0000000000000000000000000000000000000000000000000000000fc0fc0fc0fe00000000000000000000000000000000000000000000000000000030c27030c17000000000000000000000000000000000000000000000000000000c01800c388
  | 0, 1 => 0xcd0df0000000000000000000000000000000000000000000000000000000000300d00300c4000000000000000000000000000000000000000000000000000000c00c70c03a70000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000030c20030c10000000000000000000000000000000000000000000000000000000c01f00c0070000000000000000000000000000000000000000000000000000c3ce38c3cf980000000000000000000000000000000000000000000000000000332007332007
  | 0, 2 => 0xcd0070cd0070000000000000000000000000000000000000000000000000000fc00c0fc03a00000000000000000000000000000000000000000000000000000c3c018c3c3880000000000000000000000000000000000000000000000000000332d27332c5700000000000000000000000000000000000000000000000000000cd0000cd0000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000c3f23fc3f01f00000000000000000000000000000000000000000000000000003c0dc03c0fe0
  | 0, 3 => 0xfc0fc0fc000000000000000000000000000000000000000000000000000000000f1ce00f1c3000000000000000000000000000000000000000000000000000000cd0df0cd3af0000000000000000000000000000000000000000000000000000300d07300c4700000000000000000000000000000000000000000000000000000c00c00c03a000000000000000000000000000000000000000000000000000000c00c00000000000000000000000000000000000000000000000000000000000f32f20f32c500000000000000000000000000000000000000000000000000000332000332000
  | 0, 4 => 0xffffff332c570000000000000000000000000000000000000000000000000000c3c018c3c00000000000000000000000000000000000000000000000000000000000070003870000000000000000000000000000000000000000000000000000c3ce38000000000000000000000000000000000000000000000000000000000000c01f00c38f0000000000000000000000000000000000000000000000000000fc0fc0300c400000000000000000000000000000000000000000000000000000c30e20c30f9000000000000000000000000000000000000000000000000000003322d83323a8
  | 0, 5 => 0xccd2d8ccd3a80000000000000000000000000000000000000000000000000000000fff000fff0000000000000000000000000000000000000000000000000000c3ce38c3c018000000000000000000000000000000000000000000000000000003f03f03f01f0000000000000000000000000000000000000000000000000000fff2d8fff0000000000000000000000000000000000000000000000000000000ffcff8ffcff80000000000000000000000000000000000000000000000000000c00e00c000000000000000000000000000000000000000000000000000000000ffffff000007
  | 0, 6 => 0xfc003ffc001f0000000000000000000000000000000000000000000000000000fffe38332c100000000000000000000000000000000000000000000000000000c3c000c3c0000000000000000000000000000000000000000000000000000000f32f20f32ff80000000000000000000000000000000000000000000000000000ffcff8330c500000000000000000000000000000000000000000000000000000c00e00c00f800000000000000000000000000000000000000000000000000000cf1ee7cf1c370000000000000000000000000000000000000000000000000000fff0c0fff000
  | 0, 7 => 0xc3ce38c3cc100000000000000000000000000000000000000000000000000000fff0df0000000000000000000000000000000000000000000000000000000000fc0fc0f00c400000000000000000000000000000000000000000000000000000000d27000fff00000000000000000000000000000000000000000000000000000cd0df0cd00700000000000000000000000000000000000000000000000000003ffdff0000000000000000000000000000000000000000000000000000000000fc0fc0fc0c400000000000000000000000000000000000000000000000000000fcdfdffcdfef
  | 0, 8 => 0x3ff0003ff00000000000000000000000000000000000000000000000000000000cd0df0cd0000000000000000000000000000000000000000000000000000000fff018fff000000000000000000000000000000000000000000000000000000003cc3803cf980000000000000000000000000000000000000000000000000000fffff8fffff800000000000000000000000000000000000000000000000000003c0dc03c0c400000000000000000000000000000000000000000000000000000fff0003320000000000000000000000000000000000000000000000000000000000fe7000fff
  | 0, 9 => 0xfff0dffff0070000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000f3e000f3e0000000000000000000000000000000000000000000000000000000c3ce38030c1000000000000000000000000000000000000000000000000000000cd0df00c38f00000000000000000000000000000000000000000000000000003c31c73c30670000000000000000000000000000000000000000000000000000fcf3dffcf3ef00000000000000000000000000000000000000000000000000000cd0d80cd3a8
  | 0, 10 => 0xc0ce18c0cf8800000000000000000000000000000000000000000000000000003000073000070000000000000000000000000000000000000000000000000000ff3fe0ff3c700000000000000000000000000000000000000000000000000000c3ce383c30670000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000030c20030f900000000000000000000000000000000000000000000000000000fc0fc03c0c400000000000000000000000000000000000000000000000000000fc0f00fc0c40
  | 0, 11 => 0xffffff030c10000000000000000000000000000000000000000000000000000030e11830e3c80000000000000000000000000000000000000000000000000000fff0d8fff0000000000000000000000000000000000000000000000000000000332d273320000000000000000000000000000000000000000000000000000000fff0003ff00000000000000000000000000000000000000000000000000000000cd0df0000070000000000000000000000000000000000000000000000000000ffffff030c170000000000000000000000000000000000000000000000000000fcd000fcd000
  | 0, 12 => 0xc3ce38c30f900000000000000000000000000000000000000000000000000000fff000ff20000000000000000000000000000000000000000000000000000000ff2fe70000000000000000000000000000000000000000000000000000000000ffffc0fff0000000000000000000000000000000000000000000000000000000f00f00f00fc00000000000000000000000000000000000000000000000000000ff2fe7ff2c570000000000000000000000000000000000000000000000000000fffe38ffff980000000000000000000000000000000000000000000000000000c3c018c3c000
  | 0, 13 => 0x3cc380000000000000000000000000000000000000000000000000000000000fc0fc0fc00600000000000000000000000000000000000000000000000000000fffd27fffc570000000000000000000000000000000000000000000000000000cfdeff030c170000000000000000000000000000000000000000000000000000c3cc38c3cc100000000000000000000000000000000000000000000000000000fff218fff0000000000000000000000000000000000000000000000000000000000c07000c0700000000000000000000000000000000000000000000000000000cdf200cdc50
  | 0, 14 => 0x332d2733200700000000000000000000000000000000000000000000000000000c0cc00c0fa00000000000000000000000000000000000000000000000000000ff3fe7ff3c770000000000000000000000000000000000000000000000000000c30e20c30c1000000000000000000000000000000000000000000000000000003fc1f83fc0780000000000000000000000000000000000000000000000000000ffffc0fffc400000000000000000000000000000000000000000000000000000fc0000fc00000000000000000000000000000000000000000000000000000000cfdeff000000
  | 0, 15 => 0xccd2d8ccd00000000000000000000000000000000000000000000000000000003c00c03c03a000000000000000000000000000000000000000000000000000000cd01f0cd0070000000000000000000000000000000000000000000000000000fff0df3320070000000000000000000000000000000000000000000000000000fc0fc03c0fe00000000000000000000000000000000000000000000000000000fff000000fff0000000000000000000000000000000000000000000000000000fff018fff3880000000000000000000000000000000000000000000000000000c3ce38c3c000
  | 1, 0 => 0xcff2f8cff3b80000000000000000000000000000000000000000000000000000c03e07c03f8700000000000000000000000000000000000000000000000000003c31c73c33ef0000000000000000000000000000000000000000000000000000fff0dffff3af00000000000000000000000000000000000000000000000000003ffdff3ffc570000000000000000000000000000000000000000000000000000cf22e7cf23b700000000000000000000000000000000000000000000000000000cd0dff32c500000000000000000000000000000000000000000000000000000fff2d8fff3a8
  | 1, 1 => 0x3ffdff3ff00000000000000000000000000000000000000000000000000000000c00c70c00070000000000000000000000000000000000000000000000000000332d27ccd3a80000000000000000000000000000000000000000000000000000cc0ec0cc0fa000000000000000000000000000000000000000000000000000003ffdf83ffff8000000000000000000000000000000000000000000000000000000c01f0000000000000000000000000000000000000000000000000000000000c00207c0000700000000000000000000000000000000000000000000000000000cd0df00c007
  | 1, 2 => 0xffcff80000000000000000000000000000000000000000000000000000000000c3ce38c30c1000000000000000000000000000000000000000000000000000000000000cd3af0000000000000000000000000000000000000000000000000000c3ce3800c0000000000000000000000000000000000000000000000000000000cfdeffcfdfbf0000000000000000000000000000000000000000000000000000cfd000cfd0000000000000000000000000000000000000000000000000000000ffffffc3cf980000000000000000000000000000000000000000000000000000332d20332c50
  | 1, 3 => 0xcc0df0cc3af0000000000000000000000000000000000000000000000000000ffff3ffffc570000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000fe7000ff7000000000000000000000000000000000000000000000000000003cc38030c100000000000000000000000000000000000000000000000000000332d27332c570000000000000000000000000000000000000000000000000000fff0dffff00000000000000000000000000000000000000000000000000000003ffdff3fffff
  | 1, 4 => 0xfffff8fff0000000000000000000000000000000000000000000000000000000f3ef3ff3efdf0000000000000000000000000000000000000000000000000000fff1c7fff06700000000000000000000000000000000000000000000000000003c30003c30000000000000000000000000000000000000000000000000000000000000000fe00000000000000000000000000000000000000000000000000000f3ef3f0000000000000000000000000000000000000000000000000000000000f3ef3f332c570000000000000000000000000000000000000000000000000000ffffc0ffffe0
  | 1, 5 => 0xc3cf980000000000000000000000000000000000000000000000000000ffffff332c500000000000000000000000000000000000000000000000000000ffffff33200000000000000000000000000000000000000000000000000000003ff0df3ff3af0000000000000000000000000000000000000000000000000000332d27ff2ff70000000000000000000000000000000000000000000000000000ff2000ff20000000000000000000000000000000000000000000000000000000332d07332c47000000000000000000000000000000000000000000000000000003f01f03f00f
  | 1, 6 => 0xf32f20ffffff0000000000000000000000000000000000000000000000000000fffffff32c500000000000000000000000000000000000000000000000000000c30e20030c100000000000000000000000000000000000000000000000000000c3ce3fc3cf9f0000000000000000000000000000000000000000000000000000cc0ec00000000000000000000000000000000000000000000000000000000000fff018fff0080000000000000000000000000000000000000000000000000000ff2fe7ff2ff70000000000000000000000000000000000000000000000000000cff2ffcff3bf
  | 1, 7 => 0xfffe38fff0000000000000000000000000000000000000000000000000000000fffffffc0c400000000000000000000000000000000000000000000000000000000fff000c570000000000000000000000000000000000000000000000000000c3ce3803cf980000000000000000000000000000000000000000000000000000ffffff332c57000000000000000000000000000000000000000000000000000003f03fffffff0000000000000000000000000000000000000000000000000000c00e00c00f800000000000000000000000000000000000000000000000000000c3ce18c3cf88
  | 1, 8 => 0xffffff0cd00700000000000000000000000000000000000000000000000000003c31c7ffffff0000000000000000000000000000000000000000000000000000f32f27332c570000000000000000000000000000000000000000000000000000fffe380000000000000000000000000000000000000000000000000000000000ffffff03f01f0000000000000000000000000000000000000000000000000000fffffffc0fe0000000000000000000000000000000000000000000000000000033f13f33f05f00000000000000000000000000000000000000000000000000000cd0df0c1027
  | 1, 9 => 0x3021073020470000000000000000000000000000000000000000000000000000c0c2180000000000000000000000000000000000000000000000000000000000ffffff330c50000000000000000000000000000000000000000000000000000003ff3f03fc5f0000000000000000000000000000000000000000000000000000c3fe3fc3ff9f000000000000000000000000000000000000000000000000000003c03803c018000000000000000000000000000000000000000000000000000000000000c3880000000000000000000000000000000000000000000000000000fc0fc03c0060
  | 1, 10 => 0xccd2d80000000000000000000000000000000000000000000000000000000000fc33c7fc30670000000000000000000000000000000000000000000000000000fffffffff0670000000000000000000000000000000000000000000000000000fffdfffff0000000000000000000000000000000000000000000000000000000fffffffc00000000000000000000000000000000000000000000000000000000ffffff33fc5f0000000000000000000000000000000000000000000000000000ffffff300c4000000000000000000000000000000000000000000000000000003f3de73f3c77
  | 1, 11 => 0xfc0fc0fc00000000000000000000000000000000000000000000000000000000ffffffc30c100000000000000000000000000000000000000000000000000000cfdeffcfd00000000000000000000000000000000000000000000000000000003ffdff332c570000000000000000000000000000000000000000000000000000000f20000c500000000000000000000000000000000000000000000000000000ffffffff2c570000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000000ff2ff7
  | 1, 12 => 0xffffff0000000000000000000000000000000000000000000000000000000000000000cfdfbf0000000000000000000000000000000000000000000000000000fc0dc0fc0fe0000000000000000000000000000000000000000000000000000003f03fcff3bf0000000000000000000000000000000000000000000000000000332d270000000000000000000000000000000000000000000000000000000000ffffff3c30670000000000000000000000000000000000000000000000000000ffff3ffff0000000000000000000000000000000000000000000000000000000ff2fe7332c57
  | 1, 13 => 0xff2fe0f32c500000000000000000000000000000000000000000000000000000fffffffffc500000000000000000000000000000000000000000000000000000ffffff000c570000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000f32f200000000000000000000000000000000000000000000000000000000000332d27ffffff0000000000000000000000000000000000000000000000000000000000ccd3a80000000000000000000000000000000000000000000000000000ff0fe0ff0ff0
  | 1, 14 => 0xfff0000000000000000000000000000000000000000000000000000fc0000fc0fe00000000000000000000000000000000000000000000000000000fffffffffc570000000000000000000000000000000000000000000000000000ffcfc0c3c0000000000000000000000000000000000000000000000000000000300d00300fc00000000000000000000000000000000000000000000000000000ffffffc3c0000000000000000000000000000000000000000000000000000000c3ce380300000000000000000000000000000000000000000000000000000000f3ef3ff3ec57
  | 1, 15 => 0xd01f0cd3af0000000000000000000000000000000000000000000000000000ffffff332c100000000000000000000000000000000000000000000000000000332d27300c400000000000000000000000000000000000000000000000000000ffffff0cd3af0000000000000000000000000000000000000000000000000000fc0fc0fc0fe0000000000000000000000000000000000000000000000000000000c0180000000000000000000000000000000000000000000000000000000000c3ce38c0cf880000000000000000000000000000000000000000000000000000330d27330c57
  | 2, 0 => 0xc10c0ccd3a80000000000000000000000000000000000000000000000000000cfd0dfcfd3af0000000000000000000000000000000000000000000000000000fcdfdf300c470000000000000000000000000000000000000000000000000000ffffffff2ff700000000000000000000000000000000000000000000000000000000df00000000000000000000000000000000000000000000000000000000000ff0ff0000000000000000000000000000000000000000000000000000000000ffffff0cd0000000000000000000000000000000000000000000000000000000000fdf000fef
  | 2, 1 => 0xfc0fe00000000000000000000000000000000000000000000000000000fff000ffffff0000000000000000000000000000000000000000000000000000ffffff03201000000000000000000000000000000000000000000000000000000cd0df0c00000000000000000000000000000000000000000000000000000000ffffff0320170000000000000000000000000000000000000000000000000000000000fcf3ef0000000000000000000000000000000000000000000000000000ccd2d8ccd3a800000000000000000000000000000000000000000000000000000cc0d80cc3a8
  | 2, 2 => 0xff0ff0ff3bf000000000000000000000000000000000000000000000000000000d01f00d00f0000000000000000000000000000000000000000000000000000032020032010000000000000000000000000000000000000000000000000000033ed3f332c570000000000000000000000000000000000000000000000000000fcdfdf000000000000000000000000000000000000000000000000000000000003f03f00000000000000000000000000000000000000000000000000000000000cd0df0cd3af00000000000000000000000000000000000000000000000000003cf1df3c3067
  | 2, 3 => 0xf32000f320000000000000000000000000000000000000000000000000000000c3fe38c3ff980000000000000000000000000000000000000000000000000000fc0e00fc00000000000000000000000000000000000000000000000000000000fff000ffffe000000000000000000000000000000000000000000000000000000cd01f0cd38f0000000000000000000000000000000000000000000000000000ffffff03f0000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c3ce3803c018
  | 2, 4 => 0xc0c3880000000000000000000000000000000000000000000000000000000dff000fff0000000000000000000000000000000000000000000000000000000e380000000000000000000000000000000000000000000000000000000000000000c00f800000000000000000000000000000000000000000000000000000ffffff300c470000000000000000000000000000000000000000000000000000f3ef38f3efd80000000000000000000000000000000000000000000000000000c30e20c30c100000000000000000000000000000000000000000000000000000ffff20fffc50
  | 2, 5 => 0xc3ee38c3ef980000000000000000000000000000000000000000000000000000ffffff3c00600000000000000000000000000000000000000000000000000000fc1fc0fc1fe00000000000000000000000000000000000000000000000000000c3ce38c000000000000000000000000000000000000000000000000000000000f32f20f32c500000000000000000000000000000000000000000000000000000fff1c0fff0600000000000000000000000000000000000000000000000000000fffe38fffc100000000000000000000000000000000000000000000000000000fff038fff018
  | 2, 6 => 0xffffdffff00000000000000000000000000000000000000000000000000000003ff0df3320000000000000000000000000000000000000000000000000000000ffffff00d00f0000000000000000000000000000000000000000000000000000fffdff332c570000000000000000000000000000000000000000000000000000cfcef8cfcfb80000000000000000000000000000000000000000000000000000fc3fc73c3067000000000000000000000000000000000000000000000000000000c01f0000070000000000000000000000000000000000000000000000000000c00e00000000
  | 2, 7 => 0xffffff0c10200000000000000000000000000000000000000000000000000000c0c018c0c3880000000000000000000000000000000000000000000000000000ffffffffffe000000000000000000000000000000000000000000000000000000ff0ff03f01f0000000000000000000000000000000000000000000000000000ccd2df00000000000000000000000000000000000000000000000000000000003f2de73f2ff70000000000000000000000000000000000000000000000000000fffffff3fc5f0000000000000000000000000000000000000000000000000000c3fe3f03f01f
  | 2, 8 => 0xcd0df000000000000000000000000000000000000000000000000000000000000003f00001f0000000000000000000000000000000000000000000000000000cfdef80000000000000000000000000000000000000000000000000000000000ffffff03c0180000000000000000000000000000000000000000000000000000ffffff3320070000000000000000000000000000000000000000000000000000c3cf38c3cfd800000000000000000000000000000000000000000000000000000c10c00c102000000000000000000000000000000000000000000000000000003cdddf300c40
  | 2, 9 => 0xfc00c0fc00000000000000000000000000000000000000000000000000000000ffffff3020470000000000000000000000000000000000000000000000000000fff200fff0000000000000000000000000000000000000000000000000000000f32f27f32fd7000000000000000000000000000000000000000000000000000003c038c3cf98000000000000000000000000000000000000000000000000000000000003f01f0000000000000000000000000000000000000000000000000000fff000f3e0000000000000000000000000000000000000000000000000000000fffe00fff000
  | 2, 10 => 0xf3cf38300c400000000000000000000000000000000000000000000000000000fc0fc0fc03a00000000000000000000000000000000000000000000000000000ffffff00001f0000000000000000000000000000000000000000000000000000c3ce20c3cf900000000000000000000000000000000000000000000000000000c00e00000c000000000000000000000000000000000000000000000000000000330d20330c500000000000000000000000000000000000000000000000000000cfde380cd0000000000000000000000000000000000000000000000000000000ffffff0c1027
  | 2, 11 => 0xfc0fc0000c000000000000000000000000000000000000000000000000000000fffffff32c570000000000000000000000000000000000000000000000000000ffffe7332c570000000000000000000000000000000000000000000000000000fc0fc0fc0fe000000000000000000000000000000000000000000000000000003cf1df3cf06f0000000000000000000000000000000000000000000000000000ffefff332c5700000000000000000000000000000000000000000000000000000000070cd3af00000000000000000000000000000000000000000000000000000000000003af
  | 2, 12 => 0xfc0fc0f00fc00000000000000000000000000000000000000000000000000000fffffffffc1000000000000000000000000000000000000000000000000000003cdddf3cdfef00000000000000000000000000000000000000000000000000003c31c73c3fff00000000000000000000000000000000000000000000000000000fdcff0fdfbf00000000000000000000000000000000000000000000000000000001c7000fff0000000000000000000000000000000000000000000000000000ffffff3ffc570000000000000000000000000000000000000000000000000000fffffff32000
  | 2, 13 => 0xc0180000000000000000000000000000000000000000000000000000000000ccd000ccd0000000000000000000000000000000000000000000000000000000030c20c3cf980000000000000000000000000000000000000000000000000000ff2fc03320000000000000000000000000000000000000000000000000000000fff000fff0000000000000000000000000000000000000000000000000000000332fff332c570000000000000000000000000000000000000000000000000000ffffff0030070000000000000000000000000000000000000000000000000000ccdedfccdfaf
  | 2, 14 => 0xfffff80000000000000000000000000000000000000000000000000000fcd0dffc00000000000000000000000000000000000000000000000000000000ffcff8ffc0000000000000000000000000000000000000000000000000000000000000ffff980000000000000000000000000000000000000000000000000000c3fe3f00000000000000000000000000000000000000000000000000000000000030070030070000000000000000000000000000000000000000000000000000ccd0d8ccd3a800000000000000000000000000000000000000000000000000000cd0c00cd3a0
  | 2, 15 => 0xf3ef3ff3e0000000000000000000000000000000000000000000000000000000c30e200000000000000000000000000000000000000000000000000000000000fc0fc0fc0fe00000000000000000000000000000000000000000000000000000ffffff000c50000000000000000000000000000000000000000000000000000003d03f03d01f0000000000000000000000000000000000000000000000000000f3ff3ff3fc5f0000000000000000000000000000000000000000000000000000ffffc0332c400000000000000000000000000000000000000000000000000000000f20000fff
  | 3, 0 => 0xfcdfd8fcdfe80000000000000000000000000000000000000000000000000000cc02c0cc03a00000000000000000000000000000000000000000000000000000fff007fff007000000000000000000000000000000000000000000000000000003f03f03f01f0000000000000000000000000000000000000000000000000000000000fff3af0000000000000000000000000000000000000000000000000000f3ef380000000000000000000000000000000000000000000000000000000000fff2d800000000000000000000000000000000000000000000000000000000003c21c73c2067
  | 3, 1 => 0xfffffff00c4000000000000000000000000000000000000000000000000000000cd0000cd3af0000000000000000000000000000000000000000000000000000c3cc20c3cc100000000000000000000000000000000000000000000000000000332d27030c170000000000000000000000000000000000000000000000000000000000f32c500000000000000000000000000000000000000000000000000000fff000fff3a80000000000000000000000000000000000000000000000000000f32f20fffff80000000000000000000000000000000000000000000000000000ccdff8ccdff8
  | 3, 2 => 0xfffffffff0070000000000000000000000000000000000000000000000000000fff0c0fff3a000000000000000000000000000000000000000000000000000003ff1ff3ff07f0000000000000000000000000000000000000000000000000000c3ce3f00000700000000000000000000000000000000000000000000000000000000000cd3a80000000000000000000000000000000000000000000000000000000d27000c5700000000000000000000000000000000000000000000000000000cd0d80000000000000000000000000000000000000000000000000000000000fff020fff010
  | 3, 3 => 0xc3f000c3f0000000000000000000000000000000000000000000000000000000ffffff3fffff0000000000000000000000000000000000000000000000000000ffffff3ff07f000000000000000000000000000000000000000000000000000000000003ffff0000000000000000000000000000000000000000000000000000f32f27f32c570000000000000000000000000000000000000000000000000000332d20332c500000000000000000000000000000000000000000000000000000ccd2dfccd3af00000000000000000000000000000000000000000000000000000cd0d80cd3a8
  | 3, 4 => 0x2d80003a80000000000000000000000000000000000000000000000000000ffffffccd00000000000000000000000000000000000000000000000000000000cd0df0000000000000000000000000000000000000000000000000000000000fffdfffffc570000000000000000000000000000000000000000000000000000332d273fffff0000000000000000000000000000000000000000000000000000000000f32fff0000000000000000000000000000000000000000000000000000332f27332c570000000000000000000000000000000000000000000000000000fffffffff3af
  | 3, 5 => 0xfffff8fffff800000000000000000000000000000000000000000000000000000c00c00c00000000000000000000000000000000000000000000000000000000fff000fff3af0000000000000000000000000000000000000000000000000000f32f20f32fff0000000000000000000000000000000000000000000000000000c00200ccd3a800000000000000000000000000000000000000000000000000000000000003a80000000000000000000000000000000000000000000000000000000000ccdfff0000000000000000000000000000000000000000000000000000332d27000007
  | 3, 6 => 0x3fffff0000000000000000000000000000000000000000000000000000c00200c000000000000000000000000000000000000000000000000000000000ffffffccd3a80000000000000000000000000000000000000000000000000000000000ffcff80000000000000000000000000000000000000000000000000000f00f00fc0fe00000000000000000000000000000000000000000000000000000ffffff000c000000000000000000000000000000000000000000000000000000332d27332fff0000000000000000000000000000000000000000000000000000c3c018000000
  | 3, 7 => 0xcfdeff0cd3af0000000000000000000000000000000000000000000000000000ffffffcfdfbf0000000000000000000000000000000000000000000000000000fffe38c3cf980000000000000000000000000000000000000000000000000000332d00332c400000000000000000000000000000000000000000000000000000ff2fe0ff2ff00000000000000000000000000000000000000000000000000000fffe00ffff800000000000000000000000000000000000000000000000000000fc0e00fc0f800000000000000000000000000000000000000000000000000000ffffc0000000
  | 3, 8 => 0xfffc20fffc100000000000000000000000000000000000000000000000000000fffeffffffbf00000000000000000000000000000000000000000000000000003cf1df3cf3ef0000000000000000000000000000000000000000000000000000c0c218c0c38800000000000000000000000000000000000000000000000000003021003020400000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000320270320170000000000000000000000000000000000000000000000000000332d27030c10
  | 3, 9 => 0x3c01c03c00600000000000000000000000000000000000000000000000000000fcdfdf0cd3af00000000000000000000000000000000000000000000000000000001c700006700000000000000000000000000000000000000000000000000000000df0003af0000000000000000000000000000000000000000000000000000000fc0000fe00000000000000000000000000000000000000000000000000000fc0fc7fc0fe70000000000000000000000000000000000000000000000000000cfdeffc3cf980000000000000000000000000000000000000000000000000000ff2fc0ff2fe0
  | 3, 10 => 0x332c570000000000000000000000000000000000000000000000000000fffffff3efdf0000000000000000000000000000000000000000000000000000ffffff00c38800000000000000000000000000000000000000000000000000003ffdff0cd3af0000000000000000000000000000000000000000000000000000f3ed27f3ec570000000000000000000000000000000000000000000000000000ff2fe7fc0fe0000000000000000000000000000000000000000000000000000033fd3f33fc5f0000000000000000000000000000000000000000000000000000cfdef8cfdfb8
  | 3, 11 => 0xf3cf38f3cfd80000000000000000000000000000000000000000000000000000c3ce3800c3880000000000000000000000000000000000000000000000000000ffcff8c3cf980000000000000000000000000000000000000000000000000000fcdfdffc0fe00000000000000000000000000000000000000000000000000000ffffffc00f800000000000000000000000000000000000000000000000000000ffcfc0ffcfe00000000000000000000000000000000000000000000000000000ffdfffffdfff00000000000000000000000000000000000000000000000000000c10c70c1027
  | 3, 12 => 0xffefffffefff0000000000000000000000000000000000000000000000000000fc0d00fc0c400000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000c3ce38c00f8000000000000000000000000000000000000000000000000000000cd0df0c03a00000000000000000000000000000000000000000000000000000fffd27fff0000000000000000000000000000000000000000000000000000000fff0df0cd3af0000000000000000000000000000000000000000000000000000ffffffffcff8
  | 3, 13 => 0xfffd27332c57000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffd273ffc570000000000000000000000000000000000000000000000000000cfde38cfdf980000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000ffff3fffffdf0000000000000000000000000000000000000000000000000000fffdffffffff0000000000000000000000000000000000000000000000000000000000000380
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5df7d65df3040000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000ebceb9ebcf99000000000000000000000000000000000000000000000000000015756f1574ff0000000000000000000000000000000000000000000000000000fffebdfffb040000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000b77d6fb77cff000000000000000000000000000000000000000000000000000049c6b949c799
  | 0, 1 => 0x5df7ff0002000000000000000000000000000000000000000000000000000000b60d42b60ce200000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000000000fffdff0000000000000000000000000000000000000000000000000000a34c29a34c9900000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000b77d6fb77cff
  | 0, 2 => 0x5df56f5df5ff0000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000b77d6fb77cff00000000000000000000000000000000000000000000000000005df0045df1040000000000000000000000000000000000000000000000000000ffffff000200000000000000000000000000000000000000000000000000000001702d01701d0000000000000000000000000000000000000000000000000000fe8fd2fe8fe2
  | 0, 3 => 0xfe8fd2fe8fe20000000000000000000000000000000000000000000000000000a34c29a34c9900000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000b77d6fb77cff00000000000000000000000000000000000000000000000000005c87d25c87e200000000000000000000000000000000000000000000000000005c87d20002000000000000000000000000000000000000000000000000000000a20800a208000000000000000000000000000000000000000000000000000000b77804b77804
  | 0, 4 => 0xffffffb77eff0000000000000000000000000000000000000000000000000000ebceb9ebcf9900000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000ebceb900020000000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000fe8fd2b60ee20000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000b77a94b77a04
  | 0, 5 => 0x48829048830000000000000000000000000000000000000000000000000000000007fb0006fb0000000000000000000000000000000000000000000000000000ebceb9ebcb19000000000000000000000000000000000000000000000000000001702d01701d0000000000000000000000000000000000000000000000000000fffa94fffb040000000000000000000000000000000000000000000000000000ffcffbffcffb0000000000000000000000000000000000000000000000000000ea8e90ea8b000000000000000000000000000000000000000000000000000000ffffff1576ff
  | 0, 6 => 0xfe8829fe89190000000000000000000000000000000000000000000000000000fffebdb77e9d0000000000000000000000000000000000000000000000000000ebc800ebc9000000000000000000000000000000000000000000000000000000a20800a208000000000000000000000000000000000000000000000000000000ffcffbb74efb0000000000000000000000000000000000000000000000000000ea8e90ea8f800000000000000000000000000000000000000000000000000000b63946b638660000000000000000000000000000000000000000000000000000ffffd6fffb04
  | 0, 7 => 0xebceb9ebcf990000000000000000000000000000000000000000000000000000ffffff0002000000000000000000000000000000000000000000000000000000fe8fd2fe8fe2000000000000000000000000000000000000000000000000000000056b0004fb00000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000ffffff0002000000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ffffffffffff
  | 0, 8 => 0xfff804fff90400000000000000000000000000000000000000000000000000005df7ff5df3040000000000000000000000000000000000000000000000000000fffebdffff9d0000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000ea8a90ea8b000000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000fff804b7780400000000000000000000000000000000000000000000000000000001420004fb
  | 0, 9 => 0xffffffffffff0000000000000000000000000000000000000000000000000000fffffffffb040000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000ebceb9a34e9900000000000000000000000000000000000000000000000000005df7ff5df7ff000000000000000000000000000000000000000000000000000014314614306600000000000000000000000000000000000000000000000000005cb3d65cb36600000000000000000000000000000000000000000000000000005df7ff5df7ff
  | 0, 10 => 0xebceb9ebcf990000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000a20800a208000000000000000000000000000000000000000000000000000000ebceb91432660000000000000000000000000000000000000000000000000000fe8fd20002000000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000fe8fd2fe8fe2
  | 0, 11 => 0xffffffa34e99000000000000000000000000000000000000000000000000000049c6b949c7990000000000000000000000000000000000000000000000000000fffa94fffb040000000000000000000000000000000000000000000000000000b77d6fb778040000000000000000000000000000000000000000000000000000fff804fff90400000000000000000000000000000000000000000000000000005df7ff1576ff0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000fff804fff904
  | 0, 12 => 0xebceb9ebcf990000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000ffffff0002000000000000000000000000000000000000000000000000000000ffffd6fffb040000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffebdffff9d0000000000000000000000000000000000000000000000000000ebceb9ebcb00
  | 0, 13 => 0xebceb90002000000000000000000000000000000000000000000000000000000fe8fd2fe8b620000000000000000000000000000000000000000000000000000fffd6ffffdff0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000fffa94fffb040000000000000000000000000000000000000000000000000000b77d6fb77cff00000000000000000000000000000000000000000000000000005df0045df104
  | 0, 14 => 0xb77d6fb77cff0000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000b63946b638660000000000000000000000000000000000000000000000000000ebceb9ebcf99000000000000000000000000000000000000000000000000000015416b15407b0000000000000000000000000000000000000000000000000000ffffd6ffffe60000000000000000000000000000000000000000000000000000fe8800fe89000000000000000000000000000000000000000000000000000000ffffff000200
  | 0, 15 => 0x4882904883000000000000000000000000000000000000000000000000000000fe8fd2fe8fe200000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000fff8040004fb0000000000000000000000000000000000000000000000000000fffebdffff9d0000000000000000000000000000000000000000000000000000ebceb9ebcb00
  | 1, 0 => 0x4882904883000000000000000000000000000000000000000000000000000000eabe94eabf8400000000000000000000000000000000000000000000000000001431461430660000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000049f2bd49f31d00000000000000000000000000000000000000000000000000005df7ffa20a000000000000000000000000000000000000000000000000000000fffa94fffb04
  | 1, 1 => 0xfffffffffb0400000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000b77d6f4881000000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ea8a90ea8b0000000000000000000000000000000000000000000000000000005df7ff000200000000000000000000000000000000000000000000000000000015756f1574ff00000000000000000000000000000000000000000000000000005df7ff5df7ff
  | 1, 2 => 0xffcffb0002000000000000000000000000000000000000000000000000000000ebceb9a20a0000000000000000000000000000000000000000000000000000000000005df5ff0000000000000000000000000000000000000000000000000000ebceb949c3000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000ffffffebcf990000000000000000000000000000000000000000000000000000b77d6fb77cff
  | 1, 3 => 0x5df7ff5df7ff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000007fb00020000000000000000000000000000000000000000000000000000000007fb0006fb0000000000000000000000000000000000000000000000000000ebceb9a34e990000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000fffffffffb040000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 4 => 0xfffffffffb040000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff946fff966000000000000000000000000000000000000000000000000000014300414300400000000000000000000000000000000000000000000000000000000000004e20000000000000000000000000000000000000000000000000000ffffff0002000000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ffffd6ffffe6
  | 1, 5 => 0xebcd990000000000000000000000000000000000000000000000000000ffffffa20a000000000000000000000000000000000000000000000000000000ffffffb77a040000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b77d6ffffdff0000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000b77d6fb77cff000000000000000000000000000000000000000000000000000001702d01701d
  | 1, 6 => 0xa20800fffdff0000000000000000000000000000000000000000000000000000ffffffa20a000000000000000000000000000000000000000000000000000000ebceb9a34e990000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fe8fd20002000000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000049f2bd49f31d
  | 1, 7 => 0xfffebdfffb040000000000000000000000000000000000000000000000000000fffffffe8fe200000000000000000000000000000000000000000000000000000007fb0006fb0000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000ffffffb77eff000000000000000000000000000000000000000000000000000001702dfffdff0000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000ebceb9ebcf99
  | 1, 8 => 0xffffff5df7ff0000000000000000000000000000000000000000000000000000143146fffdff0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000fffebd0002000000000000000000000000000000000000000000000000000000ffffff01721d0000000000000000000000000000000000000000000000000000fffffffe8fe2000000000000000000000000000000000000000000000000000001702d01701d00000000000000000000000000000000000000000000000000005df7ff143266
  | 1, 9 => 0x14314614306600000000000000000000000000000000000000000000000000004882900002000000000000000000000000000000000000000000000000000000ffffffb74efb000000000000000000000000000000000000000000000000000001702d01701d0000000000000000000000000000000000000000000000000000ebfebdebff9d0000000000000000000000000000000000000000000000000000014029014019000000000000000000000000000000000000000000000000000000000049c5990000000000000000000000000000000000000000000000000000fe8fd2140262
  | 1, 10 => 0x48829000020000000000000000000000000000000000000000000000000000001431461430660000000000000000000000000000000000000000000000000000fffffffffb660000000000000000000000000000000000000000000000000000fffffffffb040000000000000000000000000000000000000000000000000000fffffffe8b000000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ffffffb60ee20000000000000000000000000000000000000000000000000000b77d6fb77cff
  | 1, 11 => 0xfe8fd2fe8b000000000000000000000000000000000000000000000000000000ffffffa20a000000000000000000000000000000000000000000000000000000fffffffffb040000000000000000000000000000000000000000000000000000ffffffb77eff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fff8040000000000000000000000000000000000000000000000000000000000000000fffdff
  | 1, 12 => 0xffffff0146990000000000000000000000000000000000000000000000000000000000fffdff0000000000000000000000000000000000000000000000000000fe8fd2fe8fe2000000000000000000000000000000000000000000000000000001702d49f11d0000000000000000000000000000000000000000000000000000b77d6f0000000000000000000000000000000000000000000000000000000000ffffff1432660000000000000000000000000000000000000000000000000000fffffffffb040000000000000000000000000000000000000000000000000000ffffffb77eff
  | 1, 13 => 0xfe8fd2a20a000000000000000000000000000000000000000000000000000000fffffffffb040000000000000000000000000000000000000000000000000000ffffff0006fb0000000000000000000000000000000000000000000000000000ffffff0002000000000000000000000000000000000000000000000000000000a208000000000000000000000000000000000000000000000000000000000000b77d6ffffdff00000000000000000000000000000000000000000000000000000000004881000000000000000000000000000000000000000000000000000000ffcffbffcffb
  | 1, 14 => 0x4fb0000000000000000000000000000000000000000000000000000fe8800fe8de20000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffcfd2ebcb000000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ffffffebcb000000000000000000000000000000000000000000000000000000ebceb9a34a000000000000000000000000000000000000000000000000000000ffffffffffff
  | 1, 15 => 0x1702d5df5ff0000000000000000000000000000000000000000000000000000ffffffb77e9d0000000000000000000000000000000000000000000000000000b77d6fb60ce20000000000000000000000000000000000000000000000000000ffffff5df7ff0000000000000000000000000000000000000000000000000000fe8fd2fe8fe2000000000000000000000000000000000000000000000000000049c6b90002000000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000b77d6fb77cff
  | 2, 0 => 0x4881000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000007fb00020000000000000000000000000000000000000000000000000000005df7ff0002000000000000000000000000000000000000000000000000000000ffffff5df30400000000000000000000000000000000000000000000000000000007fb0006fb
  | 2, 1 => 0xfe8de20000000000000000000000000000000000000000000000000000fff804fffdff0000000000000000000000000000000000000000000000000000ffffff00020000000000000000000000000000000000000000000000000000005df7ff5c83000000000000000000000000000000000000000000000000000000ffffff01721d00000000000000000000000000000000000000000000000000000000005cb166000000000000000000000000000000000000000000000000000048829048830000000000000000000000000000000000000000000000000000005dc7fb5dc7fb
  | 2, 2 => 0x5df7ff5df7ff000000000000000000000000000000000000000000000000000001702d01701d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ffffff000200000000000000000000000000000000000000000000000000000001702d00000000000000000000000000000000000000000000000000000000005df7ff5df7ff00000000000000000000000000000000000000000000000000005df7ff143266
  | 2, 3 => 0xa20800a208000000000000000000000000000000000000000000000000000000ebfebdebff9d0000000000000000000000000000000000000000000000000000fe8e90fe8b000000000000000000000000000000000000000000000000000000fff804fffde600000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000ffffff0172040000000000000000000000000000000000000000000000000000fe8fd21406e20000000000000000000000000000000000000000000000000000ebceb9014219
  | 2, 4 => 0x48810000000000000000000000000000000000000000000000000000000007fb0006fb00000000000000000000000000000000000000000000000000000006b90002000000000000000000000000000000000000000000000000000000000000ea8d800000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000a20800a208000000000000000000000000000000000000000000000000000000fff804fff904
  | 2, 5 => 0xebceb9ebcf990000000000000000000000000000000000000000000000000000ffffff1402620000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ebceb9ea8b000000000000000000000000000000000000000000000000000000a20800a208000000000000000000000000000000000000000000000000000000fff946fff9660000000000000000000000000000000000000000000000000000fffebdffff9d0000000000000000000000000000000000000000000000000000fff82dfff91d
  | 2, 6 => 0xfffffffffb040000000000000000000000000000000000000000000000000000ffffffb77a040000000000000000000000000000000000000000000000000000ffffff01721d0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ffcffbffcffb0000000000000000000000000000000000000000000000000000febfd614326600000000000000000000000000000000000000000000000000005df7ff1576ff0000000000000000000000000000000000000000000000000000ea8e90000200
  | 2, 7 => 0xffffff0002000000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000ffffffffffe600000000000000000000000000000000000000000000000000005df7ff01721d00000000000000000000000000000000000000000000000000005df7ff0002000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffa37a1d0000000000000000000000000000000000000000000000000000ebfebd01721d
  | 2, 8 => 0x5df7ff1406e200000000000000000000000000000000000000000000000000000000290000190000000000000000000000000000000000000000000000000000ebceb90002000000000000000000000000000000000000000000000000000000ffffff0142190000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ebceb9ebcf9900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffb60ee2
  | 2, 9 => 0xfe8fd2fe8b000000000000000000000000000000000000000000000000000000ffffff1432660000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000014029ebcd99000000000000000000000000000000000000000000000000000000000001701d0000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000fffe94fffb04
  | 2, 10 => 0xffcffbb60ee20000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000ffffff0002190000000000000000000000000000000000000000000000000000ebceb9ebcf990000000000000000000000000000000000000000000000000000ea8e90a20e800000000000000000000000000000000000000000000000000000b74d6bb74cfb0000000000000000000000000000000000000000000000000000fffebd5df3040000000000000000000000000000000000000000000000000000ffffff143266
  | 2, 11 => 0xfe8fd2a20e800000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000ffffffb77eff0000000000000000000000000000000000000000000000000000fe8fd2fe8fe200000000000000000000000000000000000000000000000000001431461430660000000000000000000000000000000000000000000000000000ffffffb77eff000000000000000000000000000000000000000000000000000015756f5df5ff00000000000000000000000000000000000000000000000000000000000004fb
  | 2, 12 => 0xfe8fd2fe8fe20000000000000000000000000000000000000000000000000000ffffffffff9d0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000001431461434ff0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000001420004fb0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffa20a00
  | 2, 13 => 0x49c6b901469900000000000000000000000000000000000000000000000000004880004881000000000000000000000000000000000000000000000000000000a34c29ebcd990000000000000000000000000000000000000000000000000000ffffd6b77a040000000000000000000000000000000000000000000000000000fffd46fffde60000000000000000000000000000000000000000000000000000b77fffb77eff0000000000000000000000000000000000000000000000000000ffffff0032040000000000000000000000000000000000000000000000000000ffffffffffff
  | 2, 14 => 0xea89000000000000000000000000000000000000000000000000000000fffffffe8b000000000000000000000000000000000000000000000000000000ffcffbffcb000000000000000000000000000000000000000000000000000000000000fffd9d0000000000000000000000000000000000000000000000000000ebfebd0002000000000000000000000000000000000000000000000000000000003004003004000000000000000000000000000000000000000000000000000048829048830000000000000000000000000000000000000000000000000000005df7d65df7e6
  | 2, 15 => 0xfffffffffb040000000000000000000000000000000000000000000000000000ebceb90002000000000000000000000000000000000000000000000000000000ffcffbffcffb0000000000000000000000000000000000000000000000000000ffffff000200000000000000000000000000000000000000000000000000000001702d01701d0000000000000000000000000000000000000000000000000000a3782da3781d0000000000000000000000000000000000000000000000000000ffffd6b77ee600000000000000000000000000000000000000000000000000000000000004fb
  | 3, 0 => 0xfe8fd2fe8fe200000000000000000000000000000000000000000000000000004882904883000000000000000000000000000000000000000000000000000000fffd6ffffdff000000000000000000000000000000000000000000000000000001702d01701d0000000000000000000000000000000000000000000000000000000000fffdff0000000000000000000000000000000000000000000000000000ebceb90002000000000000000000000000000000000000000000000000000000fffa940002000000000000000000000000000000000000000000000000000000143146143066
  | 3, 1 => 0xffffffa20a0000000000000000000000000000000000000000000000000000005df0045df5ff0000000000000000000000000000000000000000000000000000ebcc29ebcd990000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000000000a208000000000000000000000000000000000000000000000000000000fff804fff9040000000000000000000000000000000000000000000000000000a20800ea89000000000000000000000000000000000000000000000000000000488290488300
  | 3, 2 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffd6ffffe6000000000000000000000000000000000000000000000000000015716f15707f0000000000000000000000000000000000000000000000000000ffffff1576ff0000000000000000000000000000000000000000000000000000000000488100000000000000000000000000000000000000000000000000000000056b0004fb00000000000000000000000000000000000000000000000000004882900002000000000000000000000000000000000000000000000000000000fff804fff904
  | 3, 3 => 0xebf804ebf9040000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff15727f00000000000000000000000000000000000000000000000000000000000174ff0000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000a20800a2080000000000000000000000000000000000000000000000000000005df7ff5df7ff0000000000000000000000000000000000000000000000000000488290488300
  | 3, 4 => 0x2900002000000000000000000000000000000000000000000000000000000ffffff48830000000000000000000000000000000000000000000000000000005df7ff1572040000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000b77d6ffffdff0000000000000000000000000000000000000000000000000000000000a20cfb0000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000ffffffffffff
  | 3, 5 => 0xffffffffffff00000000000000000000000000000000000000000000000000005c87d25c83000000000000000000000000000000000000000000000000000000fff804fffdff0000000000000000000000000000000000000000000000000000a20800a20cfb0000000000000000000000000000000000000000000000000000000000488100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004885fb0000000000000000000000000000000000000000000000000000b77d6f1574ff
  | 3, 6 => 0xfffdff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff4883000000000000000000000000000000000000000000000000000000000000ffcdfb0000000000000000000000000000000000000000000000000000a20800fe8de20000000000000000000000000000000000000000000000000000ffffffa20e800000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000ebceb9000200
  | 3, 7 => 0xffffff5df7ff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffebdebcf990000000000000000000000000000000000000000000000000000b77d46b77ce60000000000000000000000000000000000000000000000000000fe8fd2fe8fe20000000000000000000000000000000000000000000000000000fffe94ffff840000000000000000000000000000000000000000000000000000fe8e90fe8f800000000000000000000000000000000000000000000000000000ffffd6000200
  | 3, 8 => 0xfffc2dfffd9d0000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000005df7ff5df7ff000000000000000000000000000000000000000000000000000048829048830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000001702d01701d0000000000000000000000000000000000000000000000000000b77d6fa34c99
  | 3, 9 => 0x1401421400620000000000000000000000000000000000000000000000000000ffffff5df7ff000000000000000000000000000000000000000000000000000000014200006200000000000000000000000000000000000000000000000000000007fb0006fb00000000000000000000000000000000000000000000000000000007d20006e20000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffebcf990000000000000000000000000000000000000000000000000000ffffd6ffffe6
  | 3, 10 => 0xb77cff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffff49c7990000000000000000000000000000000000000000000000000000ffffff5df7ff0000000000000000000000000000000000000000000000000000fffd6ffffdff0000000000000000000000000000000000000000000000000000fffffffe8fe20000000000000000000000000000000000000000000000000000b77d6fb77cff0000000000000000000000000000000000000000000000000000ebceb9ebcf99
  | 3, 11 => 0xffcffbffcffb0000000000000000000000000000000000000000000000000000ebceb949c7990000000000000000000000000000000000000000000000000000ffcffbebcf990000000000000000000000000000000000000000000000000000fffffffe8fe20000000000000000000000000000000000000000000000000000ffffffea8f800000000000000000000000000000000000000000000000000000ffcfd2ffcfe20000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000143146143066
  | 3, 12 => 0xffffffffffff0000000000000000000000000000000000000000000000000000fe8d42fe8de20000000000000000000000000000000000000000000000000000000000fff9040000000000000000000000000000000000000000000000000000ebceb9ea8f8000000000000000000000000000000000000000000000000000005df7ff5c87e20000000000000000000000000000000000000000000000000000fffd6ffff9040000000000000000000000000000000000000000000000000000ffffff5df7ff0000000000000000000000000000000000000000000000000000ffffffffcffb
  | 3, 13 => 0xfffd6fb77cff00000000000000000000000000000000000000000000000000000144290144990000000000000000000000000000000000000000000000000000fffd6ffffdff0000000000000000000000000000000000000000000000000000fffebdffff9d0000000000000000000000000000000000000000000000000000a20c00a20c800000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000488690488780
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 496 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 496 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 496 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 496 then wireAt i else 0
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
  | 5 => 2
  | 6 => 185
  | 7 => 107
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x417c5e0b32ab05a8
  | 6, 0 => 0x45701e2243b89a5d424e8253408a0596405b72513f313b653da13db43d7b1e3a3d4cb9023d3209773c3ea6853c394efb3b305b4839b36bea3741517d371fff31344e166f33c6beda31180eb22da362162bf0eb49293a4a2328d427a826290669223769d320f0ba561fbbaa661ea65d111e8569621e377bea1dd2e05f1db48e521b30be7f1a9951631a15fd5119b9c86819264f94178028051658ec56155c3de514c746c714498cb911465b4811418fe4105e17d50d7be6840ce919930c5be1980c12d1f90baab2fc088b9c37075016a506a5dad80644bf3306259b0005ecc2ee05eb7938046755160330b3530306fda901d92c6d017ce86501766d810035ca78
  | 6, 1 => 0x902d5b0c8f1d7bc08ecc3bc28e6a85208e2278f18cd7daf68a7a9a9d8990c85b88d6051288ad1ada84689b4d83c714aa828431897e2ece907d35861679265e9d78b944807854385f7603a2dd744fee3073fbe2cc736c3eab6ff442ca6fa458616e4243826e37ac586c375dea6a498d1169f194fb69904ec9684ea6b86817ae0e66ea28f066c490a26624a08366030d44650679ec64f83f646356820c618ea79e600d32ae5ef5b1065e199a5c5d3edab75c173fbb5a2cc3f4571cea8357050dfa55e273725416fb6f53334e99527c9356509b8e21506d52fe4fce462c4ccd68b54bfbcd8a4b8302974b225d2b4aa4fd7149ee7a494817ca0d46f8474e46c1b2c8
  | 6, 2 => 0xffe602bdfd373359f943fd5ff56a71faf36d449cf1d10e6fef6b2279ee12c54dea6be848e6527f1ce59a4bdce4db98e8e458c67ce41fa419e2295a12de3480bcdcc9e4eed78489b0d11892cecfd29977cf2c69f5cf171212ce3e72c4cc7cf22ecb7a0fdfcadec611c8b74ff0c7c08386c4374b3abdbc8780bd15572dbcd4bababc2067d6b9653685b95247afb6db8a70b68c65c3b6142983b574c2ceb55ccfa5b25bf2acb0cbf90fb03b1c5faf81c9c5ad209d4facd99b96ab94a992aa014fa2a99d6bb8a85bc329a62bfff7a39ac362a2d58b6ca190249aa1745b989c9ea1b197942172
  | 7, 0 => 0x6986998d6724e6de639e21dd637ad317603fd0126001d5a75eec2d245e4f53365e4e7aea5ab5abb15a24f22f59bf3e1358871ddb55e7a0d652e2f8d7526f455b50d632f74e31041e4d8180284cfebf194c6505a34b8b4c2a4b550f71479295b946d95771443331984125de8a40fd5c89400015073f1911403cd4cbae3c05e1c63bbd9fd83b9517d9375c328c36c151b13578c84e2cbbaac62870b3da2563fe1925029ba32358f6eb21da3c201e08fcca1dbf2e791c91f0b519570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a9116ab8e31044ef600f52f7e70c0c577e0ae68dfb07f8bba505a02dba03490f6b0346c6ec0122554d
  | 7, 1 => 0xfba0a51cf9554771f31b7ab4f29bf981f05ab396eee8ad45edbd194fe8f3ed30e3412cc1de7c5035ddc8da88db4ac3add71460e3d2b37aa2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14be01f3a8b6e02c80b0316723afe37ca7a86c13e6a6ea9da8a5937c4ea5312b42a3bebdf8a0e18795a07a6a939dd97e9594ffe11f91869cbe911bcb6185cf5b4385a3bc0f7dc3c7c377d5519e6f1f7e7a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000
  | 6, 1 => 0x100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000
  | 6, 2 => 0x1000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000
  | 6, 3 => 0x100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001
  | 6, 4 => 0x10000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000
  | 6, 5 => 0x100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001
  | 7, 0 => 0x1000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000
  | 7, 1 => 0x10000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000
  | 7, 2 => 0x1000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000
  | 7, 3 => 0x10000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 160 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 840 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 559 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 559 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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

def target (x : Fin 6 → Bool) : Bool := (16755827685242472576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77161__k10_aux

theorem PEqualNP.Outside.V_meta_77161__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827685242472576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827685242472576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77161__k10_aux.upper, PEqualNP.Outside.V_meta_77161__k10_aux.lower⟩
