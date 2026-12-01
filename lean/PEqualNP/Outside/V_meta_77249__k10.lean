import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77249__k10_aux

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
def goal_31 : Nat := 0xeac0c000eac0c000eac0c000eac0c000eac0c000eac0c000eac0c000eac0c000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8c8e8c8c000c000e8c8e8c8c000c000e8c8e8c8c000c000e8c8e8c8c000c000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeac8e8c8eac0c000eac8e8c8eac0c000eac8e8c8eac0c000eac8e8c8eac0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (7, 15), (7, 23), (9, 25), (10, 14), (11, 15), (11, 27), (12, 14), (13, 15), (13, 29), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [6, 6, 7, 7, 9, 10, 11, 11, 12, 13, 13, 17, 18, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28]
def r2sG : List Nat := [14, 22, 15, 23, 25, 14, 15, 27, 14, 15, 29, 25, 22, 23, 27, 22, 23, 29, 25, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [12125013087758, 20920971890198, 14324069897742]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xda86b9b4
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0x63870f00000000000000000000000000000000000000000000000000000000001870ef00000000000000000000000000000000000000000000000000000000007ff80000000000000000000000000000000000000000000000000000000000007c07f0000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000036edc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x73b76f000000000000000000000000000000000000000000000000000000000059f3ef00000000000000000000000000000000000000000000000000000000007ffc9a00000000000000000000000000000000000000000000000000000000007e4ff5000000000000000000000000000000000000000000000000000000000051b36f00000000000000000000000000000000000000000000000000000000002f6edc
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 35), (6, 14), (6, 38), (7, 15), (7, 39), (10, 14), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 6, 6, 7, 7, 10, 11, 11, 12, 13, 13, 33, 34, 34, 36, 37, 37, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [35, 14, 38, 15, 39, 14, 15, 43, 14, 15, 45, 35, 35, 38, 38, 39, 45, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [14324339647246]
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061c71e00000000000000000000000000000000000000000000000000000000001830ff0000000000000000000000000000000000000000000000000000000000078ed9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc9500000000000000000000000000000000000000000000000000000000007f07ea000000000000000000000000000000000000000000000000000000000075e77e00000000000000000000000000000000000000000000000000000000005afbff00000000000000000000000000000000000000000000000000000000002f9ed9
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
def pairsG : List (Nat × Nat) := [(3, 35), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (9, 25), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (13, 45), (17, 25), (18, 22), (19, 23), (19, 27), (19, 51), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (34, 38), (36, 38), (37, 39), (37, 45), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 6, 6, 6, 7, 7, 7, 9, 10, 11, 11, 11, 12, 13, 13, 13, 17, 18, 19, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28, 33, 34, 34, 36, 37, 37, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [35, 14, 22, 38, 15, 23, 39, 25, 14, 15, 27, 43, 14, 15, 29, 45, 25, 22, 23, 27, 51, 22, 23, 29, 25, 27, 30, 29, 30, 35, 35, 38, 38, 39, 45, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [14324607030798, 7946010564134, 45338649497133, 20938084453913, 23120028700182, 14521605495085, 64000317263395, 14341586625294, 20920971890198, 14521404165677, 6846498150670, 45307728891449, 6786939033870, 66220496595726, 45135931051565, 6718221001486]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 54
  | 6 => 506
  | 7 => 594
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfaf09d9ef71c1030f566c45af323ba41e7e199aee5fc05cee22d262ade56981fddf081a3dd1a5b1cd82dcd65cd1e4830cba49ca0c8373744c1cb4bcfc10efda3ba346190b5a82bdcb434601dab23472da7ab54d8a2ff17439f36a40599bd0b2a8ff2190b8f4176b687d6888e84bfcb26837da6367d4f84c87bf01e4d6a0153b266b457f65ee1c97e5ede46e959df37c558f6514c50e74e134a16eb8948efd44b457a83133b41f1dc377c4b013420ed1027ef1b2f202215df1d15426a1a077bf217ce5d19178c17900e71d7630d213aee0ca3b5de0a070029
  | 6, 0 => 0x1d815c911d7550671cb356241bdc203c1b8989a61af080381ae554351a679cc019f7a8a218a1f77718917f94185ae16017b900e11789bd0c1783d36c173fcca6167b58e815ead3ea153315f2151b48d3146dd67813e889c513b13c8e126c23b31182c6e910fafe6d10ee9665108dfb000fb57c4d0eccb7400ea563de0db0d3410da2053a0d8687440d8147990d3c50b30cd408630c76b2fc0a5a9dcf0a3edfed0a077844097f425508eb11d108e5298e082a1dbb0816162107f0940f071ebcc6070b6e2706b6b95906a21a9605c54fb80573298d0567fa510524aa2c0496165b03fe10b503e84179036c1df302d338cd027b432e0084b00c0012918d0010041b
  | 6, 1 => 0x417ae7e741777e73405999613fa021c53f592e863ebf5c103e51fe3b3cc117773bcc4b8e3b7a7d2d3a728eb639a6d15b395f96ae394fcac636d1397b36948cac3628707535823129354550b735389f973508d2c834bd92e3340c055d3376f89932a284ca329818b03281ed5132008a29310d147d3020be7a2f364e4c2eb1aa0b2e80e4e22d7eac952cfd4cb22c05dd8b2ba8843d2aa184d629c4b9f8298caa2529676491285367de27bf8f032791efa1270995442608ac4425b515bc25999f732431381523a8da94228dce7421f40ce021d6d258212acd6b2090380e2062120c204765262039fdd7201ddecc2014b8841fe205301f8294af1eef54901de8e629
  | 6, 2 => 0x62d8cb5d628562b161d2dd3a6147e0bb60c081b7602bb2d35fae7b465f4a5e6d5f16df6a5e71f8f65dd275755d915def5d6eca4c5d03b9ec5c32b0175b99107d5a85e4375a1ac1b1592a4abf58d7e68458bcfd2358a5bb2858814a3c557784d654aaacd3547ca7b253ddd8b053b9ba0952b7de0e50fcb6f25051ca7b4f852c6d4f5a6fd74ecd1a174ce69ba94cd1cab54c7d48184ba07d3a4b3060ba4a553b434a5305234a4de9fd499b5245494735504926b51048bfad1f47a969a64798997145eb319d45d63c9844e317154479c3844421a80f43cfd02243a5743a439cf8a6439c6158433fa33f42a5c751421efd3341f9bbd44197cdb141814761417c5d42
  | 6, 3 => 0x8577d88584fccbd184bd5b55849fcae683b6318782e41c9182771924819b4b088103242c80f382ad80e86ade80a2987a7fefa5537f5d02fb7f3bfced7e6b005c7cc86c177c6b304c7bc583277bb3936c7b901b097acc2fde7a98c0657a2269da7a1a3cad7976ef167891b1e478734632784a37a4772d50a8764d3db5760b20f2755c77a175346f6c74391d8f7361579772d87a3471fe05ed71faf6d8706fc19e6ff14a9a6e6a04f06e238d186df384186d89a1566d5d4dc16c5e9d666c39e43b6c1c3b6c6b4274146b1dec386a36bc49689eda766821124f66e4cb6d667b89e2661766a56539ae4664ef0a7e64818a936415575464127297635783f2632c3492
  | 6, 4 => 0xa76b4f4da6e386d1a6768364a655fa48a63ffba9a60b524da4c3d7bca4bc745ba406231da2dee76ea296fa28a22d274ca14b3ead9f67cab99ea165819e2dbe589e1316ff9dd91c739dccd3d09d1ecbc39cc04a059c8b5c7e9c029e899babfd5e9b5bb1f19b52b2589b27740c9a3c8602995be1e198f5ebb898b5e8a796793360958ffed79582637995225003934f2dc49309a0c392f9ae429291bd319237841891d7069f9180cfe59129b39190fb28698f6a7ab58f1475508ea69d0e8e26e5f78ce6acb38c0b847c8bb2a3ce8b34a47b8b3305c98b047cde8ae435ad8a7a9db889f2d53c88fcfe5588b703e6885c07c387f329e7875886638614974685a4a126
  | 6, 5 => 0xc52d6e65c406c3f6c3a85e1ec3248b03c2fa457ac2e7811ac2d474bfc23ae89fc1fd94bec1438dfbc0aefa8cc060a091bff74d00bfb4dfb5bf1a8222bebd2cbbbe3bf042bcf80b4bbce537febb9554cdbb61a7a0bb514704bb37a523b9bd8043b8fe78c3b80fdac9b75e26bbb749d50ab6187b80b5ed3c51b53b688ab533f09fb40a363cb4081b57b369e4f5b334208fb2a179deb2a00218b1a7c4f6b194ccd3b0b62913b0167aacb0041179afedb434af5aa227aef48215aecae8e0aebbf6c4aeb1faadae7a07f8ae651889ad81abe0ad2c0b55acbd3eedac637b96abb88a4aaaf860f8aa4ba25ea8fc3611a8cc5a0fa89a1b07a87daad0a8255610a7b0e629
  | 6, 6 => 0xe9c4d5cfe65553bee6163fdce542f83be3e26edde3879866e2fd77ace2ba5319e2923d9de1c1513be12b8cdfe0b0c46fe0a41ba4e017b384df9bd708ddb0c131dd580b4fdc4f5ac1dc240b61db2c04c2d8ec8c0ad8cca263d8326b5dd8078597d7bf8d9ad72ca6dad6d828a2d666a11bd540a216d51552b6d45296d2d43a869fd3ca8f6fd2b65212d29d8d76d23889ebd222218ed1ddd35fd0973915d02ede41d000bef7cf6ae6fbcf16e621cdb5173bcd4223a3cd029b64ccc5c1a9cc90497ccc7d1510cb5b9707cb458160cad7f953ca011952c9ccce99c949a14ac8bf4a13c8897092c85246a6c85012d2c7e9128dc75cace6c6fa342cc5c9a184c576664e
  | 6, 7 => 0xffa3c156ff99db15ff3a2dc7ff2ee50eff0d80a2ff0316fafea365bffe6faf54fdf4a2a0fdaefc54fd93ab53fd03f230fccebbc2fcae0856fc02cecffba0428cfad792e2fad3ffe0facfb439fa9321d7f9e348d9f997bd61f9400c56f914bcf6f794c018f760f6a9f6b5bc52f6af865bf65e2a99f61649e1f6045146f5ece40cf5dd3d9ff59f4fabf4fbad49f4e87bcaf3ea6d26f3c7c120f35752b0f2ab5983f202be39f1dfc445f1b74c4bf0ffaaaef0792bf4f07657baefa703a7ef12d323eeb6c0aeee58d852ee05fc0dec41d777ebed4b1aebb2e6e3eb9e1ad9eb1a9bc8eaa1b528ea76f9e3
  | 7, 0 => 0x18bc18ae18b98c20189246be17c2485d1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147be17a14445611141f8fdd140ddc3213ec0a3313b478a212374acd11f546a611c9fc59108cbea2106602d20f88aeee0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c56f7340c11c00d0b8bbf6b0b5d6d290a6e47250a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f7406c8af810626d891058c8cb80544cdf6052b8f990499b2c1046cf47e0451cc9a0402104d03edab4902fbbdeb02f5fddb02c7e1c60253480f01dd076b01c0cf2f00f26ece002f4827
  | 7, 1 => 0x33ac494933513a60332ee49d32ba0bc331c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941483092a0e2301873802ff00c9c2ee5f83b2eb1aa0b2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482b3beed92ad82ba32ad2a9b42aa95048292e66d928f2496d28a5bcb426c74c0626b609292572009524f1d90e24c4815c24bad1af242a74e0241a19e722f2b390225227cd2232fccd21f40ce0216845b4212bd53220bd10b42039fdd71ed943511eb180c41d0c61251c7f660e1c1160c61c02e4e51b9b06e31b96e8611ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b4
  | 7, 2 => 0x4d2f3c8a4d2885244cd3f7294cae6cf64c8d80f44c50a0f34c1021324b36c4a04b0d465449d837ae49c137dd48bfad1f48be36e948a30f4847f7376147e5621747c09368477294e6470ecdb246f3f1d646e757da46cd9c5045d1eda14541e848452bb7f644efaef644aae862448b58424488eff643cfd02242a809fe417604ab409f8ab4408d44063fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d084ce73cc117773ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a2919be391c69b53913ae5c3889bf72386dc67538495668376a4f693661bf2535db2393358f846f35895b0434d1c21a34bd92e3
  | 7, 3 => 0x6ad542766a75398c69da458569904ec969415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206438425e63ff7f4763d8096f62a89ff762125aeb61d2dd3a60c081b7608a602b6013f4555fecffb25faaa4325e6214035db7a25f5d3edab75d017f515b8b47325b1760205a910ab55a0f56b158bcfd2357c4634856713ef9563a3637560409b255fdc57d555e780a54bb11625391b86c538ed0be537f76e65310cae852b2351452652dd55164663951529dc450c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54def43ed
  | 7, 4 => 0x87263362868acfaf861a5c8185db428985b3ccb1859d96c6857f377784fccbd184d2c17584689b4d84135e9584013fe783b31a7d83490ab08302b3d682e694cb824f20f6824ebd76813e6f728130b34b8128f3f380b185228077f719804dee4d7f2d59fd7dd7bdf57db0481d7c3a52057b901b097b7c8fb07ac3e1087a98c0657a5ac63379ff8fe979fc07f679e8d72b795af53878e4f5a278ba6f2e78101b4377cbd182773a3b4c770282c076abcfae764d3db575a33707748bed82739f2b397278be2071e3fb2171cfa26f7128b497711403f870f150466f36b6b86f014b916ee55b736d7b8cdc6d5d4dc16cb455396c96dad26bf88c416bbf6b7e6afb3f02
  | 7, 5 => 0xa022680c9f57d0349e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad89a79e24f9a31aaa699d4553f9972845b98fd6fd7988b180e9839f57d97e41072977c745d967edfc8966e67f095feb81b956af0e495546bd094ea215094dbd1b494acc9529492ddb29437159c935864a69353153f92a935379244de839242763790dec3a290943691902d5b0c8f8b65ae8f66a91b8f0950aa8ed4acb68e95d4808e6a85208d8425078cac4f718c8c40a78c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8ae474e18ac1d328895dd9a188c8f86088ad1ada878389bf
  | 7, 6 => 0xbd15572dbc1d1430bb5f66ffbab4727aba47a138ba2b822dba11faf3b9653685b95ca379b8db3bf4b8b93da7b7f96484b7794bf6b749d50ab5e0fc76b5c668b8b4659c05b40748eeb275c1e6b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b084e60eb03b1c5faf99e6ccaf359018af0a244eaef48215ae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96ac719787aba7945fab7128a0aabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a7de7870a77db8c7a6bea662a64e8b36a5ef21d7a5dd0329a42a80b8a4234630a3ac4ce7a304b735a1f4e361a1ea2ffda0c6aa12a039bc45
  | 7, 7 => 0xdae1e332dabcacbbdab6ff36da067d68d982c8fbd80e38fad7fdd228d7fb8f7bd7c3a15ed6363344d5f72ec6d4b5a9d7d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed111535ad0e21cd5d0bc3a17cff609b7cedaf033ce16f6e3cdef810bcde6a237cdc54d36cd52d7cdcbd6d1cbcb78c448cad7f953c9d81675c9ad816cc98e47ffc972257ac90dcec6c8357a45c82a4e78c7abb727c68acfd0c66c1ee5c629c73fc5ca4838c58557c3c5825014c4cca2acc3753fb4c2d474bfc2157f87c18ac36bc169a7a0c1645d2cc11b76cfc0a94172c060a091c02871dec026c9e4bff74d00bf75efa6bf1a8222bebd2cbbbe769f18be620e8c
  | 7, 8 => 0xf8037aa5f75ba0adf61649e1f542c7dcf46969daf3caa704f3c7c120f303c3f4f1dccc71efb5a3deef2e9b0feeca28f2ee9b0dd6ee18b783ee12c54dedacebaced6973f8ece046c1ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aeb406b8feace13c6eac36ef1eab44034ea5d0618e9e3dfc4e9a376e3e9877a69e9430aa7e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e4386609e2760958e1f09bdde1edd638e183f5d5e173acfee010dfbadfb8f64bdf1b03fdde53bb01de355179ddb2f137dd44ebefdcf66048dccedae9dc851221dc5b1b28dc06615adb7c6105db2c04c2db27b5cb
  | 7, 9 => 0xffb3f673ff123350ff0a3806fee73185fee14d72febb539efdf4a2a0fd76da79fd1304b1fcd4c3e5fc4e4806fbadfa39fb6d2ecffab21684faa3a2ccfa359d84f92dd199f8ec2452
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ccccccccc0c0c0c00000000000000000000000000000000000000000000000005555555555555555
  | 0, 1 => 0xcccccccccccccccc0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000fcccfccc00000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 2 => 0xff00ff00ff00ff000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000333333333f3f3f3f000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000f8f8f8f800000000
  | 0, 3 => 0xff00f000ff00f000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000cccccccc00000000
  | 0, 4 => 0x3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000fffffffff0f00000
  | 0, 5 => 0x33cc33cc33cc33cc000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff00000000ffff0000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000eaea0000eaea00000000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000aaaa5555aaaa5555
  | 0, 6 => 0xf0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ff00ff0000ff00ff00000000000000000000000000000000000000000000000055aa55aa55aa55aa0000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000fffffcfcffff0000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 0, 7 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c
  | 0, 8 => 0xcdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000fafafafafafafafa00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000aaaaaaaaaaaa000000000000000000000000000000000000000000000000000003030303ffffffff
  | 0, 9 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000000000000000000000000000000000000000ffcc0000ffcc
  | 0, 10 => 0xf0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ffffccccffff00000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 0, 11 => 0xf000f000f000f000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccccccccccc0000
  | 0, 12 => 0xf0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000000000ffccffcc0000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ffff5500ffff5500000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000f0fff0fff0fff0ff
  | 0, 13 => 0xff00ff00ee00ee00000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffff00ffffff0000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000
  | 0, 14 => 0x5555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 0, 15 => 0xcccc0000cccc0000000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000003333333330303030000000000000000000000000000000000000000000000000ff55ff00ff55ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff55555555
  | 1, 0 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000ccffccff00ff00ff000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8
  | 1, 1 => 0xff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000fff0fff0fff0fff00000000000000000000000000000000000000000000000005555555555005500
  | 1, 2 => 0xffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000f3f3f0f0f3f3f0f0000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055
  | 1, 3 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000aabbaabbaabbaabb0000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050
  | 1, 4 => 0x303030303030303000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3
  | 1, 5 => 0xc8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fcccfcccfcccfccc0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 1, 6 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000f0f0000ffff000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000555555555555ffff000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000000033330000ffff
  | 1, 7 => 0xffffffff55550000000000000000000000000000000000000000000000000000ff11ff11ff11ff110000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033
  | 1, 8 => 0xff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000aaff0000aaff00000000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff
  | 1, 9 => 0x1515151515151515000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000fffff000fffff0000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 1, 10 => 0xaa88aa88aa00aa00000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa00000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 1, 11 => 0xff000000ff0000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ccccccccccc0ccc00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff
  | 1, 12 => 0x5555555500000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 1, 13 => 0xff55ff55ff00ff00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000ccccccccc8c8c8c8
  | 1, 14 => 0xffff0505ffff0505000000000000000000000000000000000000000000000000aaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000ff00f000ff00f00000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000cccccccccfcfcfcf
  | 1, 15 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ccccc8c8ccccc8c80000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffff5555ffff0000
  | 2, 0 => 0xffffffff33330000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000005555555555ff55ff000000000000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 2, 1 => 0x33003300ff00ff000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f3000000000000000000000000000000000000000000000000ffffffffaaaa00000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88
  | 2, 2 => 0x5577557755775577000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000ffffffffc000c0000000000000000000000000000000000000000000000000003737373737373737
  | 2, 3 => 0x505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff3333333300000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000007777777777777777
  | 2, 4 => 0xfffffffffafafafa000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000d5d5d5d5d5d5d5d50000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000005555555555550000000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0
  | 2, 5 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa8888888800000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa
  | 2, 6 => 0xffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffff8888ffff88880000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffccff00ffccff00
  | 2, 7 => 0xeeeeeeeeaaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0
  | 2, 8 => 0xfff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000000000000cccccccc0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 2, 9 => 0xfff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888
  | 2, 10 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc
  | 2, 11 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ffffff00ffff000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 2, 12 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 2, 13 => 0xc000c000c000c000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0
  | 2, 14 => 0xfc00fc00fc00fc000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 2, 15 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000008800880088008800
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x187818050ea81c08090e06d408030d03c0aa040c8600a17503810121602a81c06150a04d408030101424a07088241e0550200c200c02a81c08030783940803068300aa0b01824020550200c140102a81c06090401540e04018180aa040180802005
  | 5, 0, 1 => 0x3810120517a8100609078b94081e060142ea2d018241e0550200c300516280c122b1503d408030c86000a070203c0a2950180802050ea81c0609078a1408030f0144ea2612824480550381012230da81c080307889408030f08418a200f8241e055
  | 5, 0, 2 => 0x200c123e02a81c083d0d8f1408091588c1ea070200c123b50200c3c0c002810063a0601540e040483c72a070200c0a3850200802050ba81c0837120d9408350483c0aa07020241e34503810060919a81c083207815462030f0300aa07018c01e055
  | 5, 0, 3 => 0x8420483c82a0702070281350186430050ea810060c0290140e1f0503c0aa07018fc363c5
  | 6, 0, 0 => 0x1c0651060143ac0003940060f0293d80007018241e4e0eb0000e03048841e1d60001c9a4c0483c00c000392c120f25075800070200c120f24b0000e0b0483c0a1760001c06090781490c0003810060923815800000200c3c0c02a8000e042283c781760001c06092305426c00038108a3d078f180004018641e0522300086030103c0a1d6
  | 6, 0, 1 => 0x1cb8030483c0ac0003810b60902969800072c80c125802b00008030483c304160001c080304884a4c0003810960925149800070200cae0f02b0000e56018241e0560000c12550a83c0ac00018241e000e91180025018241e052230000e1f049501e0560001c06451f83c78c0003810320f0285d800072980c120f0030008604018080a526
  | 6, 0, 2 => 0x1c080307814cac000381006511083180064020241e050bb0000e63018241e0060001c080331014c2c00038242a1c0781580007021801e052fb0000e040483c0a5e60001c120f0005c3ac000200c3c090780180007128241e050bb000080304800a4446000100609078d888c000381006092304d800070200cba0c02b0000e04018249c526
  | 6, 0, 3 => 0x1c081f0483c00c0003810e20907815800700202430050bb0000e04378241e0560001c08030a01426c00021b0120f0285d800070183c0a670eb000dc07020241e3660001cda09078142ec00021b07a0907815800070202400520bb0000e030483cd66a60001c0809078d82ec000200c12190c015800693400c1e0533b00008030483c0a666
  | 6, 0, 4 => 0x1c087b0483c00c000381006510289d80007021e8e60f02b0000e0401814a46760001cb609120143ac003c810060907815800070216c6e2402b000dc04018241e4160000cd83f0483c0ac0003810121c078158000702024380f09b000f004018241e7760001c08760483c0ac003a81006020781580007021d0e60f02b00008030483c0a726
  | 6, 0, 5 => 0x1d0a030483cd6c000200c1e003391180084018241e830eb0000e04410241e0560001c08094083c0ac0003810060f2719d800070200c420f33b0000e0401825000560001c084b07928cec0002098060907801800072c80cfe0533b0000e043f0241e0560001c0809078906cc0003810067d07815800200200c12052930000e04018240a7c6
  | 6, 0, 6 => 0x1c08091183c0ac00038101e003385d800000200c040102a80008893983c0a446001a40e1f0483c0ac00018241e050e911800840200c128329300008031b83c0a4460001c08030483d10c000380c280f028758000701824422a07b0000e03048541e0060001c0803438300ac00020241e860285d800070200c36051e30000e04018241e416
  | 6, 0, 7 => 0x1c08090792920c000381006210a03d800073180c120f02b0000e044783c0a8e60001c08030483d1ac0046010120f02a2d800070200c120f0030000e09078142e1d60001006090294888c00038106e0f0285d800071e8241e050eb0000e04018500a526001a4d009078142ec0003810060902a29800070200c8a1407b0000e040182402006
  | 6, 0, 8 => 0x10c0802078142ec0003810b6240299d8000401944180522300008030483c9c446001b92a09078143ac000381012052905d800070200c120f4a30000803048841e4460001c080349814a4c000212c120f25111800200200c1e0533b0000e040182436006000100609108ac1ec002c80c127f0291180007020f412052930000e040483d24916
  | 6, 0, 9 => 0x10120f0005c88c0003810069d07815800070214418050bb0000e0b018241e0060001c0809079382ec000381012210785d8006e02254120529301c08030503c180570001c08030483d38c0003810060907a6d800072c824fe050bb0000e030483c0a9a60001c063f04814a4c00038103e0907815800070200d320f4c30000e97018241e966
  | 6, 0, 10 => 0x1c0803520300ac000200c320f0c015800071280c120f0030000e0404a8c4805600010060f0299c88c0003810b60951015800070200c12a102b0000e0304918261d60001c08030781458c00038100609028498006e02254120f2730000e0401a801e0560027c08030483d06c0042010060f4199d800070200c320f0030000e044f1cc1e056
  | 6, 0, 11 => 0x112a090781556c0003930120f02aa9800070200c120102b000d2030483d066b60001c080f0299c2ec000380c120f02aa5800042d82448052230000ea8018281e0560001c0803060154ec00038107a0f0299d800070200c120f5330014a04018241e0560019008030483c00c0001824aa0f02875800070200c3c0c02b000d2040182402056
  | 6, 0, 12 => 0x1c06090781560c00038100609578158000702114121c07b0000e040483d5c1760001c06052919c3ac00370112a0f0299d80007048701e050eb0000ead018241e0560001c063f07814cec0003aa0065402949800700200c121800300040040483c0a1760001c0803560300ac000200c1255029498000702108120f0030000803360241e006
  | 6, 0, 13 => 0x1c0609079043ac00020980609078d980004018081e055bb0000e030483c0ab6600210080907a0c2ec0003a256a7307815800693400c120f20b00008030a03c0a4460001c08035a03c0ac001309406090781580e0401825440c02b8000e04048700a5260001c08030483d66c000381006090d8158000702025640558b00008030f02418056
  | 6, 0, 14 => 0x1c08be0483c0ac0003810060920949800070200c1e055eb0000e04018241ebc60001c08030c83c0ac0003810060907aed800040483c0a172230000e045d0241e0560001c08032286c78c000381006460999d800075a80c12052930000e040a03c0a176000107a090781488c000381006b907815800070200c8a0f1e30017004018241e056
  | 6, 0, 15 => 0x1c08893983c00c000380c120f00075800070483d84050bb0000e030483c0ac160001c08031b83c00c0001878120f028758000304814a41d223000d268018241e00600010065507814cec00038100621078f1800072980c12052930000e04018241ec060000c7e090781488c005f810060907801800750200c121802b0000e4d260240a526
  | 6, 1, 0 => 0x1d94030481592c00038100609001498000702024422307b0000ec801824d65260001c08030483c6cc00038118e090781580007020701e0533b0000e09029482e1d600010061e04814a4c000200c120f02b198000702314120f02b000d204210241e0560001c7e09078142ec0003810060907b11800070230c120f2530000e3f1e8241e056
  | 6, 1, 1 => 0x1c08030483d9ec0003ad4060f0299d800070200ca20c003000080304918264460001006510f0300ac0003810e60f02b39800430200c140f02b000080336024360560001cb203049fc00c000380ca80f02b35800070200c8c1409b0000ecc260241e0560001c3e09078143ac0003810060f02b2d80e04019cc420f0638008604018081e006
  | 6, 1, 2 => 0x100609010040ac000394c060f0299d800070212c120f69b0000e04690241e056001a5a2030483c0ac0003810120f68129800a8019501e05223000860b018241e0560001c9a4c07814cec000381012460985d8000401914d80f1e30004c030483c0a1d60001c080307904cec00020980637078158000401954280f02b0000e040f8240a526
  | 6, 1, 3 => 0x1c1e053385c3ac000200c3c0f0299d8000401814a4672230000e04018241ed860001c08030483daec00038940609078d9800070200c12d607b00008090e03c0a4460001d5054078142ec0002024aa0f0285d8000702070280f02b000e0040186430056000104c0304814a4c000183c0a670e91180007020241e056ab000d0030483c0ad46
  | 6, 1, 4 => 0x1c08e304815c4c00038100a523385d80007020241e0570b0000ee00483c0adf60001c080306015bcc001001006090780180007020241e056eb0000e0401824364a60001c06090a814a4c0003810064507b71800070200c1e0033b0000e0401b6c1e0560001c080304b680ac000380c120102875800076400c1e6b33b0000e040183c0ad96
  | 6, 1, 5 => 0x1c08030483dd2c000380c121b02875800070207c1e0533b00008030483c824460001c080304ba00ac000200c120f41b9d800430200c040102b0000e040483c0ae660001c08893983c0ac000381012e5079298000702390120f2530000e042d82448006002d406090781488c000381006370781580004018781e0c02b00000040186430055
  | 6, 1, 6 => 0x104c0307814cec000380c8a0f1e075800070200c12a309b000080304918aa1360001c080304bc00ac00038103e0f0601580007020241e410bb000d204018241e4e60001c08ef0483c00c0003810060907bb9800075a8241e050bb0000e04018240a5260001c08ed0483dd8c007581006090780180007023a8120f02b0009a4c0483c0a446
  | 6, 1, 7 => 0x10b626048900ac000381006451e149800f30200c120f02b0000e040183de4f16001b8080907a0c94c000381006091086d80004018241e002230000e030c83c0a1d6003200609079ac88c000483c0a170e911800070200c280f0030000e0401944180560001c08030483c9cc000394c120f0285d800070200c122107b0000e04258241e4a6
  | 6, 1, 8 => 0x1c080300814cec0003810060907bd98000702108120f6bb0000e040483c001760001d9009079ac2ec0003894063707815800070200c3205293000081e0483c0a1760001c083d0483c00c00020240a520b911800205400c120f02b0000e030a83c0a6760001c080907815eac0003811120f02bd1800070580c12052930000e040491838136
  | 6, 1, 9 => 0x1c080304bf80ac000380c12002907580004018241e057eb000dc044a8241e0060001c4a0304814a4c000380c120f1b075800070200c6e0f1b30000e031f8241e0060001c080304bf1f6c000381006097d3e5800077c00c120f0030000ef7018241e056000103e090781488c0002024aa1c0781580004019b0120f2530000eb5049cc1e056
  | 6, 1, 10 => 0x1c08091201606c000381084090294980004019b012052930000e042d824480560001c0803048d8a4c0003810060907c0980004018241e0580b0000e040186c0a6760001c0803800300ac0032010060907bb9800700182430050eb000c804018240a5260001c8409078143ac00019b0120f028758006e023fc120f02b0000e040183c0a676
  | 6, 1, 11 => 0x1c1215078142ec000200c120102911800078480c120f02b000080f0299c2e4460001c08030483e10c0083810060902949800070200c12460db0000e0b0183c0a6760001c98098303c0ac00018242a0f02911800eb0200c120f02b0000e0401c140b046000100602078040ac0002098120f0285d8000701854280f02b0000e04018241eae6
  | 6, 1, 12 => 0x44408030483c0ac0003810060902c4180007020241e0587b0000e04870241e0560001c060f0019c3ac0003894060f0299d800070200c122109b0000e04048040a1760001c08038683c0ac0003aa0065407801800070200c280f02b0021804018241e8360001c06093f81616c000200c125507801800070580c1e0c02b0000e0401c281e056
  | 6, 1, 13 => 0x1c080300148cec0003aa03e5407815800070200c131602b0000e040483c0a1760001cb625048900ac0003810071507815800070200c1e3633b0000e031b83c0a1d60001c08090e03c00c0003812280907929800070200e260f02b0000e041e8241e05600190080307814cec0003810071207815800070200c1ec433b00008030486c0a446
  | 6, 1, 14 => 0x4780803078163ac000200c121802c71800070216c12241b30000e04018dc0a5260001c08030484e36c008d010060902c65800700200c300533b0000e04018248d186000100645078f088c00349a0060902949800070202436050bb0000e04018241f1760001c084207814cec000200cd80f0299d80007020f4121b02b0000e893983c0a1d6
  | 6, 1, 15 => 0x70200c132407b0000eb5018241e0060001c063f0486c0ac0003810060f02c8d80004018241e059130000e04018241f2160001c08039003c0ac000381112730294980007018240a520eb0000e040183c791f6
  | 7, 0, 0 => 0x1cb625018241e0570001c08ed018241e0570001c0803228248c0f70001c080304814a51970001d9804018241e0570001c08890483c0a1770001c08030f8241e057001a40e03260241e0570001c0803618241e0570001c08030483c0b257001a40e030483c0a1d70001c9a040483c0a4a70001c08030483c0ae77001b80e04018240a5270001c06092303c0a1d7004680e04018240a527
  | 7, 0, 1 => 0x1c085b018241e3670001c08030483c0b2970001c0803078600a6770001c0803940241e057001b80e04018241e4e7002100e04018241e0070049c0e04018241e057001a40e04018240a5270001c08030483c0a4170001da204018241e0570001c0803049180a52700010060907814944470001c0609078900a1d70001d50030483c0a1d70001c0803078300a3c70001c08030483e4c057
  | 7, 0, 2 => 0x1c08030483c0b2a70001cb204018241e007001b80e040483c0a4a70001c080304814d65270001c08030483c006770001c0803800241e0570001c084b018241e0070001c080907814941770001c9a040183c0a677000000e04018248c1360001c0803048900a5270001d5004018240a5270001c0809078142eb170001c06950483c0a1d70001c06093983c0a1d70001c08030483c02057
  | 7, 0, 3 => 0x1c08030483c3605700010060907814784470001d90030483c0a6b70001c0803048dc1e057000000ea8019501e0560001c08030483c0b1f70001c08034f0241e057004b00e04018241e057000000803049541e0560001c08030483c0afb70001d0a04018241e0570001c08034a8240a5270001006092a03c0a4470001c0803049cc0a5270001c0803958241e0570001006450483c0a447
  | 7, 0, 4 => 0x1e5c04018241e0570001c08092a03c0a1770001c08450483c0a1770001c080307814ce1770001c08030483c004470001e5a04018241e057000000e0307814ce1d60001c08030483de40570001c08030483c0b0470001c08451e8241e0570001c08030483c180070001c0889049cc1e0570001c08030483da00570001c08030483c0aab70001c08030483c0a0070001c08030483c26007
  | 7, 0, 5 => 0x1c0930018241e0570001c08032303c0a677002300e04018241e0570001c08093983c0a4a70001d9004018241e0570001c0809078142e8b70001c08030483d060070001e5e04018241e0570010c0803048081e057000000e0401814a46760001c06451f8241e0570001c08030483c0ae270001c08090781478177000000e04048701e0560001c0809078900a4a7001b80e040183c0a677
  | 7, 0, 6 => 0x1c0809078600a1770001c080304b941e0570001c08030483c0b3370001c08e4018241e0570001c0932018241e0570010c0e030483c0a1d70001c0803078900a677001a40e59018241e057000000eb5018241e0560001d50040183c0a6770001c08030483c007770001c080328824180570001c08030483c0af970013408030483c0a447001a40e040183c0a677004c40e04018241e057
  | 7, 0, 7 => 0x10c0e04018240a5270001c08030483c0b357000000e53018241e0560001d50040183c18057001c00e04018241e0070001c08034a83c0a6770001cb6030483c0a1d70001c08033983c0a677000800e04018241e057000000e4d260241e0560001c9a040483c0a1770001c08030483c0b1870001c085b018dc1e0570001e6804018241e0570001c080307814d6677000000e04018241e416
  | 7, 0, 8 => 0x1c008030483c30057004300e04018241e057004e80e04018241e0570001c08030483c0acd70001c08033983c180570001d12b5018241e057001b808030483c0a4470001c085b018240a5270001e7204018241e0570001c08030483c005270001c08030483e70057000100609078142e447002100e04018241e0570001c0937018241e0570001c08030483c0b367000000609078143a446
  | 7, 0, 9 => 0x1a408030483c0a447001b80e040483c0a177001b808030483c0a8370001c06510483c0a1d70001cb204018241e0570001006092303c0a447000000e04018241e0060001c08030483d44057000000ec8018241e6b60001c08030483c0a677000000e09078142e1d60001c0803230501e057001e00e04018241e0070000008030f0241e05600000080304814a44460001c084b018241e057
  | 7, 0, 10 => 0x1e7604018241e0570001c08032e8241e0570001c0803049fc0a5270001c0803049881e0570001c0803288240a5270001c08092303c0a1770001ca0040183c0a6770001c06090103c0a1d7000100609078900a4470001c08030483c18057002a008030483c0a4470001c08030483c0a1370001c0803828241e057000000e0404814a41760001c080307814ce8e70001d2e04018241e007
  | 7, 0, 11 => 0x1c0809078900a1770001c08039e8241e0570001c08039e0241e0570001d50040483c0a1770001c0889018241e0070001c0803048080a527001d40e04018241e0570001c08030483c0a6170001006093983c0a4470001c0842018241e0570001c08030483cb0057000000e040f8241e05600010060907814d6447001a40e040483c0a177001a408030483c0a8370001c08095903c0a177
  | 7, 0, 12 => 0x826018241e0560001c08950483c0a1770001c0943018241e0570001c08093983c0a1770001e8404018241e057004780e040183c0a6770001c08032283c0a3c70001c08600483c0a1770001c080907814d61770001c0941018241e0570010c0e040183c0a677005000e04018241e0570001c08034c8241e0070001c080304cfc1e0570001c08030483c009870001c08030483c0b3e7
  | 7, 0, 13 => 0x38100609078300a4a80001c08e3018241e057000000e03048541e056001c00e04018241e0570001c0947018241e0570001c0946018241e0570001c08030483c009670001c08030483c0ace700000080307814ce4460001c08030483c940070001c08030483c0af170001c08030483c0b4570001c080304c181e0570001c0609078143b4470001c085b0183c0a6770001c0803048501e057
  | 7, 0, 14 => 0x1c08030483c0b4a70001c080907a480a1770001c0803260240a5270001c0803049501e0070001c0803228241e0070001c080304814a41d70001c0803079fc0a6770001c08032883c0a6770001c08030483c0a5270001c08030483c0ad37000000e040182402056000000e0407814ce176005240e04018241e0570001c060907814001d70001c088f0183c0a677005200e04018241e057
  | 7, 0, 15 => 0x1d90030483c0a1d70010c08030483c0a4470001c0803438241e057000000e04018241e0560001c08030103c0a6770001c0809078142e5f70001c08030483c780070001cb2030483cfe0570001c080304a8c1e0570001c08030483c0a9170001c080304814a5047001e00e04018241e0570001c080304814005270001c0868018240a527000100609231541e0570001c08030483c0a367
  | 7, 1, 0 => 0x10c0e040483c0a1770001d9004018240a5270001c0914018241e0570001c08030103c18057005300e04018241e0570001c0809230701e05700010b6030483c0a447001c00e04018641e0570001c080304814a4e270001c08030483c0b0b7000000e0401824360560001d2e04018241e0570001dc0040483c0a1770001c0889019cc1e0570001c08032883c180570052c0e04018241e057
  | 7, 1, 1 => 0x1c08030483c0a9870001c084b018241e4a70001c0609078143b357001b80e042d8241e0570001c094f018241e0570001c9a04018241e0070001c080304d381e057000000e0b018241e0560001c0889018241e0570001c085b0483c0a1770001c094d018241e0570001c080304814a4f97000000e04019141e3c60001c08030483c300070001c0803048300a1370001c0609078143b337
  | 7, 1, 2 => 0x1c96030483c0a1d70001c08032603c0a677001a40e04018241e4170001c08030483c0ab170001c080307814ce1d70001c08030483c0b517005400e04018241e0570001d5003049501e0570001c080304bf01e007000100609079fc0a4470001006510483c0a447002100e030483c0a1d7000000e04018641e0560001c0609078143b3670001c08034c8241e057000000809078142e446
  | 7, 1, 3 => 0x1c080304d481e0570001c085b0483c480570001c08030483c001770001c0809079fc0a1770001c08510483c0a1770001cb2030483c0a1d70001c08030483c00ec7000000e030483c001d60001c080307bc80a677000000e25018241e0560001c080307814006770001c08680183c0a6770001c060907814ce1d7002100e04018240a5270001c08030483c0a4a70001c08030483c94137
  | 7, 1, 4 => 0xe04210241e056000000803360241e0560001c0609078143a4470001cb204018240a5270001c08030483d064a7000000e0401824005260001c0609078300a1d70001c060907814261d7000000e04018241e3660001c08090103c0a1770001c0954018241e0570001c080304814a46770001c084b018240a527001b80e04018241e00700000c804018241e0560001ea604018241e057
  | 7, 1, 5 => 0x1c060907815061d70001c0803aa8241e0570001c080304814a44470001c08030483c0a3c70001c080322824360570001c080304a901e0570001c0803048300a5270001c080304814265270001c0803828240a527001a40e04018241e007000100609078148929700000e00401824300560001c0803228241e0573701c08030483c180580001c0803049181e0070001d90040183c0a677
  | 7, 1, 6 => 0x1a408030483c300570001c0803048841e0c70001c0803048841e0570001c084b0483c0a4a70001ca604018241e0570001c08030483cd60070001c9a030483c0a6b70001c08030483eb00570001c08030483c0aa773481c08030483c180580001c08030483df40570001c085b01824480570001eae04018241e0570001c08030483c48007005580e04018241e0570001d5004018241e007
  | 7, 1, 7 => 0x1c0803af0241e0570001d50040f8241e0570001eba04018241e05700010060907814004470001c08037f8241e05700010060907814895c70001c0803560241e0570001c080304d6c1e0570001c0803ad0241e05700010064c0483c0a4470001c080304d641e0570001c080304815065270001c08034a8241e0070001c0803049cc1e0070001c08030483c0a4e7000100609078143a447
  | 7, 1, 8 => 0x1c0960018241e0570001c08030483c0a2770001c080304814a4c970001c08030483c0b1b70001c08030483c0b5f70001c084b0183c0a6770001c080907814001770001c08680483c0a1770001c084c0483c0a1770001c9a04018241e057001c00e030483c0a1d70001c0809078142e1d70027c0e04018241e0570381006093983c180580001c08030483c0ab77002100e040183c0a677
  | 7, 1, 9 => 0x5880e04018241e0570001c0609230541e0570001d9404018241e057001a4dc04018241e0570001c08030483c0ad4700000d268018241e056001a40ea8018241e0570001c080307814cf1d70001c08e3018240a527001c00e04018240a5270001c08030483c0b6170001c080304bf01e0570001cb2040183c0a6770001c060907814a41d7000000e040183c006760032008030483c0a447
  | 7, 1, 10 => 0x100645360241e057001b80e04018241e057004680e04018241e0570001c08033103c0a6770001c080307814ce4470001c08030483c0a177002300e040483c0a1770001c08030483c0aec7000000e04449cc1e0560001d90040483c0a177001a40e030483c0a6b7000000e030483c0a1d60001c0803078300a6770001c080307814266770001c08031e8241e057000000e04018dc1e056
  | 7, 1, 11 => 0xe5901824fe056001a40e04018241e0570001c080304ac81e0570010c0e04018241e0070001c0803049181e0570001c0803049181e1370021008030483c0a447000008604018081e0560001c084c049cc1e0570001c08030781506677001b808034a8241e0570001eca04018241e057005900e04018241e057000000e04018240a5260001c080307814ce6170001c080304d8c1e057
  | 7, 1, 12 => 0x8030483c00446002100e040483c0a17700010060907814ce4470021008030483c0a83703810e8030483c180580001c080307814cef170001c08030483c48057000000e0401944180560001d5004018241e0570001096030483c0a447000000e04018241e4e60001c085b018241e007000000e0401824420f6000000e04258241e4a60001d12030483c0a1d70001c08030483c0a907
  | 7, 1, 13 => 0x1c08030483c0b1c70001c060907814941d70001c080907814ce177000100609078300a44700010060907814264470001c08030483c0adc70001c084b0483c0a177001c00e040183c0a6770001c0803049cc1e0570001ed204018241e0570001c08030483ed00570001c080304d9c1e0570001c0889018240a527005980e04018241e0570001c0803300241e0570016408030483c0a447
  | 7, 1, 14 => 0x10060907814893e70001c096b018241e0570001c0809078300a1770001c080907814261770001c080304860180570001c080304814945270001ed404018241e0570001c080307814ce4f70001c08030483cfe0070001c0803288241e0070001c0803228241e4a70001c08030483d066b70001c080307814a46770001006510f0241e0570001cb2040483c0a177000000e040483c00176
  | 7, 1, 15 => 0x1c060907814781d700010060907814894570001c080907815061770001c08ed018241e0070001c08030483d240570001c08030483c0b6d70001c08030483c0a8e7000004004018241e0560001c0803048281e0570001c06450483c0a1d70001c08030483c0aaa700010b626018241e057000000e040183c0a6760001c0809078142e4470001c0803048081e007005b00e04018241e057
  | 7, 2, 0 => 0x1900e04018241e0570001dc004018241e057001a48604018241e0570001c0803228241e3c70001c1604018241e0570010c0e0401824020570001c0803049500a5270001c0803228240a5270001c0803b80241e0570001c08030483c0af470001c08030483c0a5f70001c08030483ede0570001c0803b70241e0570001c0803048701e057000000e042d824480560001ca004018241e057
  | 7, 2, 1 => 0x1c0973018241e0570001c080304dc81e057004780e04018241e0570001c0609078600a1d700010060907814a4447000010804018241e8360001c0874018241e0570001c08030483c0ade70010c0e04018241e0570001c0809078142edf70001c0803048641e0570001c080304be80a5270001c08890183c0a6770001c080304814785270001c080304dc41e057001c008030483c0a447
  | 7, 2, 2 => 0x1c0609078143b5f70001c08030483c0b0370001c0803260241e0070001c08030483c0b7670001eea04018241e0570001c0803ba0241e0570001c9a03260241e057000000e04018501e0560001c08030483c001d70001c9a030483c0a1d700010060907814894a70001c085b018241e0570001c08030483c00fb70001c0803049180a1370001c087a018241e057001c00e040483c0a177
  | 7, 2, 3 => 0x1c0609078142e1d70001c08030483c0b7a7000000e040483c0a1760001c088f018241e0570001c0809078142e9170001c0803bc8241e057000000e041e8241e0560001c08030483c0a5a70001c9a04018240a5270001c08030483c0b7870001c080907814a41770001c0803bb8241e0570001c0803048600a5270001c0868018241e0070000008030483c0a4460001c08030781494677
  | 7, 2, 4 => 0x1c08030483c0a6a70001c0803bf0241e0570001c080307814786770001c08030483c0b7d7000000e0304814a41d600000dc044a8241e0560001c08030483ef80570001c0803bd8241e0570001112030483c0a4470001d9404018240a527000000e031f8241e056001b80e030483c0a1d70001c08032a03c0a6770001c08032283c0a6770001c0803288241e0570001d9004018241e007
  | 7, 2, 5 => 0x1efe04018241e0570001c080304814a4177
  | 8, 0, 0 => 0x3810060907814a4e7003810060907815c0e04018241e0541b81c08030483c0a447038100609078300ae070200c120f0284dc0e590200c120f02b8000e04018241e00603810060907814cee070212c060907815d08070200c120f02b81d9004018241e0570381006090781400e07021a0060907815c0e0401930120f02b81c08030483c0a1d7
  | 8, 0, 1 => 0x38100609078900ae0754010060907815cd2070200c120f02b81c0803049181e0570001c080304814a4c6e03810060907815c0e04018241e050bb8000e030483c0a1d60393408030483c0ae070200c120f0c015c0e04018241e051e381c0803049501e0570381006450483c0ae070200c120f02929c0e044480c120f02b8000e04018241e056
  | 8, 0, 2 => 0x70200c120207815c0e04018241e7f02b81c0803288241e0570001c0809078142ec000200c120f0291180e042d80c120f02b90c0e04018241e0570001c080307814cec070200d2a0907815c0e0401824e60f02b81c08030483c0a6b7
  | 9, 0, 0 => 0xe04018241e056
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3fffffe000000000000000000000000000000000000000000000000000000000020c38210100fe00000000000000000000000000000000000000000000000000018c3e20ddeef1000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000003e03f81f00ff800000000000000000000000000000000000000000000000000031c30700000000000000000000000000000000000000000000000000000000000c30c0c000007e000000000000000000000000000000000000000000000000003e73c1df22110e
  | 0, 1 => 0xc30c0c61e0f7f00000000000000000000000000000000000000000000000000304f39383d1e8f000000000000000000000000000000000000000000000000003c33c0c0000000000000000000000000000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000000003fff071fff00000000000000000000000000000000000000000000000000000031c30718e000000000000000000000000000000000000000000000000000000031c30718e0f07e000000000000000000000000000000000000000000000000000c333f261ef080
  | 0, 2 => 0x1fc07e0ff007f000000000000000000000000000000000000000000000000000dccc726e10f00000000000000000000000000000000000000000000000000000dbc0006df00000000000000000000000000000000000000000000000000000001800600c0e07e00000000000000000000000000000000000000000000000000000000001c0e710000000000000000000000000000000000000000000000000033cf3f3fffff81000000000000000000000000000000000000000000000000003e0007ff00007f0000000000000000000000000000000000000000000000000031c30700000000
  | 0, 3 => 0x3e03001f00f000000000000000000000000000000000000000000000000000003df3c7c0000000000000000000000000000000000000000000000000000000000003ffe000ffff000000000000000000000000000000000000000000000000000c00f80600ef8000000000000000000000000000000000000000000000000000000000001c0e7f0000000000000000000000000000000000000000000000000031c307071f0f810000000000000000000000000000000000000000000000000031c3070000007e000000000000000000000000000000000000000000000000000c30c0c0000000
  | 0, 4 => 0x3fffffffffff81000000000000000000000000000000000000000000000000003e33f8c0000000000000000000000000000000000000000000000000000000003e30001f1e0000000000000000000000000000000000000000000000000000000c00c006000f00000000000000000000000000000000000000000000000000000000380000ee80000000000000000000000000000000000000000000000000000fb0c6c7c2e17000000000000000000000000000000000000000000000000000018c3e20ddeeff000000000000000000000000000000000000000000000000003ffffff8e00000
  | 0, 5 => 0x323338d91ef0ff00000000000000000000000000000000000000000000000000018c3e3f22110e000000000000000000000000000000000000000000000000003ffc000000ffff000000000000000000000000000000000000000000000000000e3cf8ffffff8100000000000000000000000000000000000000000000000000018c3e2000000000000000000000000000000000000000000000000000000000018c0000dd0000000000000000000000000000000000000000000000000000000fc0ff07e00ffe00000000000000000000000000000000000000000000000000018fc1c0dd110e
  | 0, 6 => 0x3003001800f07e00000000000000000000000000000000000000000000000000000038001ceef1000000000000000000000000000000000000000000000000003e03f800ff007f000000000000000000000000000000000000000000000000003f8fc63fdd117100000000000000000000000000000000000000000000000000324301193c1e7100000000000000000000000000000000000000000000000000303f00f81ff001000000000000000000000000000000000000000000000000003fffc7dfff00000000000000000000000000000000000000000000000000000031c0f8f8e00f81
  | 0, 7 => 0x31cc0018fd0000000000000000000000000000000000000000000000000000000c30c0d9e1f080000000000000000000000000000000000000000000000000003003381800fe800000000000000000000000000000000000000000000000000001800600c0e070000000000000000000000000000000000000000000000000000dbcfee6c3e18e000000000000000000000000000000000000000000000000000db0c6c000000000000000000000000000000000000000000000000000000000007039c022ee8e000000000000000000000000000000000000000000000000003df3c7defeff01
  | 0, 8 => 0xe30c0c71e0f7f000000000000000000000000000000000000000000000000000dbcfee6dfefff0000000000000000000000000000000000000000000000000031cf3f38fdfeff000000000000000000000000000000000000000000000000000000001fffffff000000000000000000000000000000000000000000000000003ffffff8e0f07e000000000000000000000000000000000000000000000000003e33f8df00ff8000000000000000000000000000000000000000000000000000018c3e20dd000000000000000000000000000000000000000000000000000000020c383fffffff
  | 0, 9 => 0xe3c00071f000000000000000000000000000000000000000000000000000000018c3e2000ee80000000000000000000000000000000000000000000000000003ffff81fffff80000000000000000000000000000000000000000000000000003e00001f000000000000000000000000000000000000000000000000000000003f8ffe3fddfff1000000000000000000000000000000000000000000000000000000380000ee800000000000000000000000000000000000000000000000000001803e00dceef1000000000000000000000000000000000000000000000000000003f8c000ffff
  | 0, 10 => 0x31c3071800f07e000000000000000000000000000000000000000000000000003ffc00ffff0001000000000000000000000000000000000000000000000000000dbcfee00000000000000000000000000000000000000000000000000000000031c00018e00000000000000000000000000000000000000000000000000000003ffcc0dfff00000000000000000000000000000000000000000000000000000033cf3f39e1f080000000000000000000000000000000000000000000000000003df3c7defeff7f000000000000000000000000000000000000000000000000003ffcf8ffff0f81
  | 0, 11 => 0x1c00700e0007e000000000000000000000000000000000000000000000000000ffcc7e7ff017f0000000000000000000000000000000000000000000000000031c30718fcfe7f000000000000000000000000000000000000000000000000003ffc073fff0000000000000000000000000000000000000000000000000000003e33f8df1effff0000000000000000000000000000000000000000000000000033ff3ff9fff0ff000000000000000000000000000000000000000000000000003ffcc0dfff0f7f000000000000000000000000000000000000000000000000000c30c0c61e0000
  | 0, 12 => 0xe3cf8e71f0f81000000000000000000000000000000000000000000000000000000001f1effff000000000000000000000000000000000000000000000000003e7ff9ff3f1f81000000000000000000000000000000000000000000000000003fffffff000000000000000000000000000000000000000000000000000000003fffc01fff1100000000000000000000000000000000000000000000000000000e3cf8e71f0fff000000000000000000000000000000000000000000000000000c30c0c61e0f010000000000000000000000000000000000000000000000000031ff07f8fff07f
  | 0, 13 => 0x3e03f80600ef80000000000000000000000000000000000000000000000000003fffffff00ff80000000000000000000000000000000000000000000000000003ffc07ffff00000000000000000000000000000000000000000000000000000031cf3f2000000000000000000000000000000000000000000000000000000000018c0000dd0000000000000000000000000000000000000000000000000000000003c1c000110e000000000000000000000000000000000000000000000000003fffffffff0000000000000000000000000000000000000000000000000000003ffc0000000000
  | 0, 14 => 0x3e73c1c0000000000000000000000000000000000000000000000000000000003e03381f00fe80000000000000000000000000000000000000000000000000003fffffe000007e000000000000000000000000000000000000000000000000003e03f81f00fffe000000000000000000000000000000000000000000000000003003001800f0000000000000000000000000000000000000000000000000000000000018fdfeff000000000000000000000000000000000000000000000000003e00f81f00ef80000000000000000000000000000000000000000000000000003fffffe61e0f7f
  | 0, 15 => 0xc3000061e0000000000000000000000000000000000000000000000000000003e03f8ff00ff810000000000000000000000000000000000000000000000000031c30718e0f0000000000000000000000000000000000000000000000000000033cf3f38e0f000000000000000000000000000000000000000000000000000003e73f81f22ff80000000000000000000000000000000000000000000000000003fc3071fe0f07e000000000000000000000000000000000000000000000000003ffffff9201000000000000000000000000000000000000000000000000000003fffffff22110e
  | 1, 0 => 0x3df3c7d8e0f07e0000000000000000000000000000000000000000000000000001fc3fe0000000000000000000000000000000000000000000000000000000003ffc3e3fff0000000000000000000000000000000000000000000000000000003fffffe0ddeef100000000000000000000000000000000000000000000000000018c3e20000000000000000000000000000000000000000000000000000000003c03f81e00ff80000000000000000000000000000000000000000000000000000dfcc7e0ff007f000000000000000000000000000000000000000000000000000c00c0061c0f7f
  | 1, 1 => 0x3e3ff8ff1fff81000000000000000000000000000000000000000000000000000e00f807000f8000000000000000000000000000000000000000000000000000018c3e20ddee81000000000000000000000000000000000000000000000000003fffffe0ff007f0000000000000000000000000000000000000000000000000001fc07e00000000000000000000000000000000000000000000000000000000031cf3f38e1f080000000000000000000000000000000000000000000000000003fc3ff1fe0fffe000000000000000000000000000000000000000000000000003e73c1df001100
  | 1, 2 => 0x3fffc1dfff110e000000000000000000000000000000000000000000000000003e70001f220000000000000000000000000000000000000000000000000000003e03f80000000000000000000000000000000000000000000000000000000000018c0600ddee710000000000000000000000000000000000000000000000000033cf0719e1f07e0000000000000000000000000000000000000000000000000001fc3fe0ffeeff00000000000000000000000000000000000000000000000000018c0620dd007100000000000000000000000000000000000000000000000000007001c022000e
  | 1, 3 => 0x3fffffe000ee800000000000000000000000000000000000000000000000000031c33f18e0fefe0000000000000000000000000000000000000000000000000031830618c0f07e000000000000000000000000000000000000000000000000003e33c0df02110e0000000000000000000000000000000000000000000000000001cc3f20fdeef1000000000000000000000000000000000000000000000000000000fee000efff000000000000000000000000000000000000000000000000003ff3c7dfe2f17e000000000000000000000000000000000000000000000000003043011820100e
  | 1, 4 => 0x20c382101008000000000000000000000000000000000000000000000000000018c3e20dde070000000000000000000000000000000000000000000000000003fffffe1010080000000000000000000000000000000000000000000000000000db0c6c6deef7f000000000000000000000000000000000000000000000000000c30f8c61eefff000000000000000000000000000000000000000000000000000c30c0c6000f00000000000000000000000000000000000000000000000000000c30c0c61e007e0000000000000000000000000000000000000000000000000031c30719e1f0fe
  | 1, 5 => 0x7e0000000000000000000000000000000000000000000000000001cc3f20fdeeff000000000000000000000000000000000000000000000000003fff011fff1000000000000000000000000000000000000000000000000000003c33c0de1eff7f0000000000000000000000000000000000000000000000000000000000ff007f00000000000000000000000000000000000000000000000000000007e000007f0000000000000000000000000000000000000000000000000000033f2000feff000000000000000000000000000000000000000000000000003fff071ffff07e
  | 1, 6 => 0x71f0f81000000000000000000000000000000000000000000000000000000f8e000ffff000000000000000000000000000000000000000000000000003fc0001fe000000000000000000000000000000000000000000000000000000031c30018e0f07e000000000000000000000000000000000000000000000000003e73c1df22ffff000000000000000000000000000000000000000000000000000dfcc7e6ff0f7f00000000000000000000000000000000000000000000000000003000c01e007f0000000000000000000000000000000000000000000000000000033f2000ffff
  | 1, 7 => 0x3fffffff220000000000000000000000000000000000000000000000000000003e43f91f20ff80000000000000000000000000000000000000000000000000000ffcffe7ff0f8100000000000000000000000000000000000000000000000000018c3e20ddee8000000000000000000000000000000000000000000000000000018c3e20dd0e71000000000000000000000000000000000000000000000000003e03f81f000f000000000000000000000000000000000000000000000000000031c30700c0e07e000000000000000000000000000000000000000000000000003fffffe0e10000
  | 1, 8 => 0x3e33f8df02ff80000000000000000000000000000000000000000000000000000000001efeff7f000000000000000000000000000000000000000000000000003e03f81f00f00000000000000000000000000000000000000000000000000000000c38201dee8100000000000000000000000000000000000000000000000000318f3e38ddfef10000000000000000000000000000000000000000000000000001fc0000ff0000000000000000000000000000000000000000000000000000000003ff0000fffe00000000000000000000000000000000000000000000000000018c3e20ddffff
  | 1, 9 => 0x3e73c1df22110000000000000000000000000000000000000000000000000000003c00e01f0001000000000000000000000000000000000000000000000000000000f8e0000f81000000000000000000000000000000000000000000000000003fff001ffff000000000000000000000000000000000000000000000000000000e3cf8e61e0f01000000000000000000000000000000000000000000000000003fff3f3ffff0800000000000000000000000000000000000000000000000000033cc0019e10000000000000000000000000000000000000000000000000000003ffc3e3fffeef1
  | 1, 10 => 0x380000ee8000000000000000000000000000000000000000000000000000018c3e20ddeef10000000000000000000000000000000000000000000000000001cc0720fd007f000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000003fffc7ffff117f000000000000000000000000000000000000000000000000003e03f81800fe80000000000000000000000000000000000000000000000000003fff0718e0f07e000000000000000000000000000000000000000000000000000c00c0061c0f71
  | 1, 11 => 0x1fc0000ff00000000000000000000000000000000000000000000000000000001800600dcee710000000000000000000000000000000000000000000000000001bc06e0df007f000000000000000000000000000000000000000000000000003e7ff9ff3f1f8f0000000000000000000000000000000000000000000000000031c00618e0e07e000000000000000000000000000000000000000000000000000c30c0c6000f7e000000000000000000000000000000000000000000000000000e30f8c71e0f8100000000000000000000000000000000000000000000000000018c3e20ffeeff
  | 1, 12 => 0x1f22110e0000000000000000000000000000000000000000000000000001fcffe0ff0fff000000000000000000000000000000000000000000000000000d8cfe26ddeff1000000000000000000000000000000000000000000000000003e03f81f1cfff1000000000000000000000000000000000000000000000000003fcfff3fe1ff80000000000000000000000000000000000000000000000000003203381900f0800000000000000000000000000000000000000000000000000033ff07f9ff107f000000000000000000000000000000000000000000000000003ffc07ffff007f
  | 1, 13 => 0x3e73f9df00ff8000000000000000000000000000000000000000000000000000018c3e20000000000000000000000000000000000000000000000000000000003e73f9df22ff8e000000000000000000000000000000000000000000000000003e03c01f001100000000000000000000000000000000000000000000000000003fffffff001100000000000000000000000000000000000000000000000000003e03c01f00ff0000000000000000000000000000000000000000000000000000018c3e20c0eef0000000000000000000000000000000000000000000000000000c30c0c01c0e7f
  | 1, 14 => 0x3ffcc0dfff010000000000000000000000000000000000000000000000000000018c3800ddeef10000000000000000000000000000000000000000000000000001fc0700ff007e000000000000000000000000000000000000000000000000000ffcffe7ff0fff000000000000000000000000000000000000000000000000003fffffe7020100000000000000000000000000000000000000000000000000000fbcfee7dfeff100000000000000000000000000000000000000000000000000000c38201d0e81000000000000000000000000000000000000000000000000000c30c0c71f0fff
  | 1, 15 => 0x3e03f81f000000000000000000000000000000000000000000000000000000000c3000061e0e7f0000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000003e73c1df3e1f7f000000000000000000000000000000000000000000000000000c30c0c602010e0000000000000000000000000000000000000000000000000033cf3f39fdfef100000000000000000000000000000000000000000000000000018c3e20c1e080000000000000000000000000000000000000000000000000003fffc1dfff0000
  | 2, 0 => 0x3ffffff9e100000000000000000000000000000000000000000000000000000031c30018e0f0000000000000000000000000000000000000000000000000000033cf3f39e1f0fe0000000000000000000000000000000000000000000000000031c30718e0f0000000000000000000000000000000000000000000000000000001cc0720e10000000000000000000000000000000000000000000000000000003e73c1dfff117f00000000000000000000000000000000000000000000000000000000071fffff000000000000000000000000000000000000000000000000003df3c7c61e0f7f
  | 2, 1 => 0x1cc0720ff007f000000000000000000000000000000000000000000000000003003001800f0000000000000000000000000000000000000000000000000000031cf0738e1f07e000000000000000000000000000000000000000000000000003fffffe0dd00000000000000000000000000000000000000000000000000000000033f2000f080000000000000000000000000000000000000000000000000000000000000e07e000000000000000000000000000000000000000000000000003ffc001fff000000000000000000000000000000000000000000000000000000018c3e201ceef1
  | 2, 2 => 0x3fffc7ffe3110e000000000000000000000000000000000000000000000000000c30c0c61e0f000000000000000000000000000000000000000000000000000031c30718e0007e000000000000000000000000000000000000000000000000003f8ffe3f00ff80000000000000000000000000000000000000000000000000000180060000007e0000000000000000000000000000000000000000000000000033c30719e0f07e000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003fffffffe3f180
  | 2, 3 => 0xe30c0c7020100000000000000000000000000000000000000000000000000003fffffe71f0f81000000000000000000000000000000000000000000000000000e3cf8e00000000000000000000000000000000000000000000000000000000000000019e1f0800000000000000000000000000000000000000000000000000032430119201000000000000000000000000000000000000000000000000000003ffffff9e1f0800000000000000000000000000000000000000000000000000033cf3f20000000000000000000000000000000000000000000000000000000003fffffffe3f18e
  | 2, 4 => 0x3ffffff8fdfeff000000000000000000000000000000000000000000000000000c30c0061e0f0000000000000000000000000000000000000000000000000000018c3800ddee80000000000000000000000000000000000000000000000000003e73c1df22117e000000000000000000000000000000000000000000000000000c3cf8e61f0f810000000000000000000000000000000000000000000000000000000006dfefff000000000000000000000000000000000000000000000000003e73c1df220000000000000000000000000000000000000000000000000000003003000000007e
  | 2, 5 => 0x3ffc001fff007e000000000000000000000000000000000000000000000000003fff3f3ffffeff000000000000000000000000000000000000000000000000003ffff81f00ff80000000000000000000000000000000000000000000000000003fffffe61e0000000000000000000000000000000000000000000000000000003dfffffeffffff00000000000000000000000000000000000000000000000000018c3e201c0e710000000000000000000000000000000000000000000000000000000000ddeef10000000000000000000000000000000000000000000000000031cf3f20ddeef1
  | 2, 6 => 0x3f8ffe20ddeef10000000000000000000000000000000000000000000000000000003e2000eef1000000000000000000000000000000000000000000000000000003f80000ff80000000000000000000000000000000000000000000000000003ffc001fff0e71000000000000000000000000000000000000000000000000000000c0c0000f7f000000000000000000000000000000000000000000000000003e33f8c61e0f7f000000000000000000000000000000000000000000000000003fffffe6000f00000000000000000000000000000000000000000000000000003e33f81f1eff80
  | 2, 7 => 0xdbcfee0ddeef1000000000000000000000000000000000000000000000000000000001f00ff80000000000000000000000000000000000000000000000000003df0c0defe0f7f0000000000000000000000000000000000000000000000000031cc3e38fdeef1000000000000000000000000000000000000000000000000003ffc061fffe070000000000000000000000000000000000000000000000000003fffffffffff80000000000000000000000000000000000000000000000000003ffc381fffee80000000000000000000000000000000000000000000000000000c00c006000f7e
  | 2, 8 => 0x3fc3f81fe0ff80000000000000000000000000000000000000000000000000003fcfff3ffdffff00000000000000000000000000000000000000000000000000000000061e0f7f000000000000000000000000000000000000000000000000000003ffe0000000000000000000000000000000000000000000000000000000003f8c3e3fddeef1000000000000000000000000000000000000000000000000003ffffe3ffffff1000000000000000000000000000000000000000000000000003fbffeffdfffff000000000000000000000000000000000000000000000000003fffffe0c0e070
  | 2, 9 => 0x3fc3ff18e0f07e0000000000000000000000000000000000000000000000000031c00618e0e070000000000000000000000000000000000000000000000000003f83fe1fc0fff0000000000000000000000000000000000000000000000000003ffffff800f000000000000000000000000000000000000000000000000000003fffffffffeef10000000000000000000000000000000000000000000000000000000018e0f07e000000000000000000000000000000000000000000000000003fffffe6dfefff000000000000000000000000000000000000000000000000003fffffe01c0e71
  | 2, 10 => 0x3ffc3e20ddeef1000000000000000000000000000000000000000000000000003fffffffe0fffe000000000000000000000000000000000000000000000000003dc3c71ee0ff7e000000000000000000000000000000000000000000000000003fc3ff1f00ff80000000000000000000000000000000000000000000000000003ffcc01fff0f000000000000000000000000000000000000000000000000000031c30700c0e07000000000000000000000000000000000000000000000000000018c0600dde070000000000000000000000000000000000000000000000000003fffffffff0f7f
  | 2, 11 => 0x3070000f07e000000000000000000000000000000000000000000000000003e00c01f000f00000000000000000000000000000000000000000000000000003ffff81fff0000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000000000000000000000000000dbcfee61e0f7f0000000000000000000000000000000000000000000000000031cf3f38e0f07e0000000000000000000000000000000000000000000000000031c3071800f000000000000000000000000000000000000000000000000000000c3000061e0e71
  | 2, 12 => 0x31830618c0f070000000000000000000000000000000000000000000000000003ffffffffff07e000000000000000000000000000000000000000000000000003fffff1ffffffe000000000000000000000000000000000000000000000000003ffffffefeff7f000000000000000000000000000000000000000000000000000dbc3e26dfeef1000000000000000000000000000000000000000000000000003fffffffddfff1000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000003ff3ffdffeffff
  | 2, 13 => 0x3e03f806000f0000000000000000000000000000000000000000000000000000018c0000dd0e71000000000000000000000000000000000000000000000000003fffffff1effff000000000000000000000000000000000000000000000000003e30c0df1e0f7f000000000000000000000000000000000000000000000000003fffc7dfffff7f000000000000000000000000000000000000000000000000003ffcfeffffefff000000000000000000000000000000000000000000000000000c3000061e007e
  | 2, 14 => 0x3c03c01e00ff000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000003ffff8dfffffff000000000000000000000000000000000000000000000000003e03f80000ee80000000000000000000000000000000000000000000000000003f8ff81fddff80000000000000000000000000000000000000000000000000000dbcc0c6df0f7f0000000000000000000000000000000000000000000000000031c00018e0007e0000000000000000000000000000000000000000000000000031cf0718fdf07e
  | 2, 15 => 0x3ffcc0c61e0f7f000000000000000000000000000000000000000000000000003e00381f00ee800000000000000000000000000000000000000000000000000001803e00c0eef0000000000000000000000000000000000000000000000000000c30c0c01c0e71000000000000000000000000000000000000000000000000003e03f81800f00000000000000000000000000000000000000000000000000000018c3e20c0e070000000000000000000000000000000000000000000000000003df3071efef07e0000000000000000000000000000000000000000000000000000000000000e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffe0108849000000000000000000000000000000000000000000000000002aeaa3956733fe00000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000003ffc201fff44a4000000000000000000000000000000000000000000000000003f0bfc1f89ff920000000000000000000000000000000000000000000000000039e39780008048000000000000000000000000000000000000000000000000002cf6cbf4763b7f000000000000000000000000000000000000000000000000002862819422110e
  | 0, 1 => 0x2cf6cbf67e3f7f000000000000000000000000000000000000000000000000002e7ee9f73b1d8f000000000000000000000000000000000000000000000000003df7dfe01088490000000000000000000000000000000000000000000000000028e2839466337e000000000000000000000000000000000000000000000000003fffb79fffc4ec0000000000000000000000000000000000000000000000000039e3979ce6c06c0000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000002cf514167e8424
  | 0, 2 => 0xf403e076006d000000000000000000000000000000000000000000000000002c02c816083f12000000000000000000000000000000000000000000000000003ffc201fff44a40000000000000000000000000000000000000000000000000039e3979ce6f37e0000000000000000000000000000000000000000000000000004944a625c2e71000000000000000000000000000000000000000000000000001309340b89c480000000000000000000000000000000000000000000000000003f0823ff8944c9000000000000000000000000000000000000000000000000003df7dfe0108849
  | 0, 3 => 0x3f0bb41f89f792000000000000000000000000000000000000000000000000003df7dfe0108849000000000000000000000000000000000000000000000000000003dfe000bb5b000000000000000000000000000000000000000000000000003f0bfc1f89ff92000000000000000000000000000000000000000000000000002cf6cbf67e3f7f0000000000000000000000000000000000000000000000000039e397830984c80000000000000000000000000000000000000000000000000039e3979466b37e000000000000000000000000000000000000000000000000002cf6cbe0100849
  | 0, 4 => 0x171d7c6b99cc81000000000000000000000000000000000000000000000000003fffffe0108849000000000000000000000000000000000000000000000000003ffc201fff44a4000000000000000000000000000000000000000000000000002c02c816083f12000000000000000000000000000000000000000000000000003f0bfc1f89ff920000000000000000000000000000000000000000000000000011811608c4e270000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffffcf6c86d
  | 0, 5 => 0x13fd37e9f7c0ed00000000000000000000000000000000000000000000000000179d7e74329947000000000000000000000000000000000000000000000000003ffc200010331200000000000000000000000000000000000000000000000000061c686b994c81000000000000000000000000000000000000000000000000003fffffe0108849000000000000000000000000000000000000000000000000003ffc201fff44a40000000000000000000000000000000000000000000000000006e86b836f0cec00000000000000000000000000000000000000000000000000179ea18bdd55aa
  | 0, 6 => 0x39e3979ce6f37e00000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000003f0bfc0066882400000000000000000000000000000000000000000000000000289682745411630000000000000000000000000000000000000000000000000004944a625c2e71000000000000000000000000000000000000000000000000003917947c90f313000000000000000000000000000000000000000000000000003fffffffffcced0000000000000000000000000000000000000000000000000039e0487ce64825
  | 0, 7 => 0x3ffc201fff44a4000000000000000000000000000000000000000000000000002cf6cbe99148c9000000000000000000000000000000000000000000000000003f0bfc1f89ff920000000000000000000000000000000000000000000000000011811608c4e270000000000000000000000000000000000000000000000000003b6bb59da3d18e000000000000000000000000000000000000000000000000003df7dfe01088490000000000000000000000000000000000000000000000000017697d8babee9c0000000000000000000000000000000000000000000000000015155c6a98cc01
  | 0, 8 => 0x2cf6cbf67e3f7f000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000000001fef77b6000000000000000000000000000000000000000000000000003ffffffcf6fb7f000000000000000000000000000000000000000000000000003fffffff99ffdb00000000000000000000000000000000000000000000000000179d7e6bddcce1000000000000000000000000000000000000000000000000000208201fef77b6
  | 0, 9 => 0x61c200319048000000000000000000000000000000000000000000000000000179d7e6b99eed1000000000000000000000000000000000000000000000000003ffffc1fffffb6000000000000000000000000000000000000000000000000003f08201f894480000000000000000000000000000000000000000000000000003f9ffe7fddfff30000000000000000000000000000000000000000000000000017097c0b89ee9000000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000000003dfe000bb5b
  | 0, 10 => 0x39e3979ce6f37e000000000000000000000000000000000000000000000000003ffc207fff44a5000000000000000000000000000000000000000000000000003fffffe01088490000000000000000000000000000000000000000000000000039e0001ce64024000000000000000000000000000000000000000000000000003ffeebffff4ced000000000000000000000000000000000000000000000000001309340981c080000000000000000000000000000000000000000000000000003df7dffefeff7f000000000000000000000000000000000000000000000000003ffc687fff4ca5
  | 0, 11 => 0xe0038066006c0000000000000000000000000000000000000000000000000000f403e076006d000000000000000000000000000000000000000000000000003df7dffefeff7f000000000000000000000000000000000000000000000000003ffc201fff44a4000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000013fd37e9f7c0ed000000000000000000000000000000000000000000000000003ffeebffff7fff000000000000000000000000000000000000000000000000002cf6cbf67e0c6d
  | 0, 12 => 0x61c6863190c81000000000000000000000000000000000000000000000000000000001fef77b600000000000000000000000000000000000000000000000000061c6863190c81000000000000000000000000000000000000000000000000003fffffff99ccc9000000000000000000000000000000000000000000000000003ffea01fff55a6000000000000000000000000000000000000000000000000002efeebf77f3fff0000000000000000000000000000000000000000000000000004144862180c010000000000000000000000000000000000000000000000000039f797fcf6f37f
  | 0, 13 => 0x3f0bfc1f89ff92000000000000000000000000000000000000000000000000003fffffff99ffdb000000000000000000000000000000000000000000000000003ffc23ffff44ed000000000000000000000000000000000000000000000000003fffffe010884900000000000000000000000000000000000000000000000000179c200bdd44a0000000000000000000000000000000000000000000000000000002818000110a000000000000000000000000000000000000000000000000003fffffffffcced000000000000000000000000000000000000000000000000003ffc2000100000
  | 0, 14 => 0x28628180000008000000000000000000000000000000000000000000000000003f0bfc1f89ff92000000000000000000000000000000000000000000000000003ffffff476bb7f000000000000000000000000000000000000000000000000003febff9feffffe000000000000000000000000000000000000000000000000003903941c80f312000000000000000000000000000000000000000000000000000000001fef77b6000000000000000000000000000000000000000000000000003f0bfc1f89ff92000000000000000000000000000000000000000000000000003ffffff67ebf7f
  | 0, 15 => 0x2cf400167e0424000000000000000000000000000000000000000000000000003f0bfc7f89ff930000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000001309340880c000000000000000000000000000000000000000000000000000003f6bfc1fabff96000000000000000000000000000000000000000000000000003febb79feff7fe000000000000000000000000000000000000000000000000003fffffe0108849000000000000000000000000000000000000000000000000003ffffff432994f
  | 1, 0 => 0x3df7dffcf6fb7f0000000000000000000000000000000000000000000000000017fd7fe0108849000000000000000000000000000000000000000000000000003ffd7e7fffcce5000000000000000000000000000000000000000000000000003fffffebddeef900000000000000000000000000000000000000000000000000179d7e60108841000000000000000000000000000000000000000000000000003f0bfc1f89ff92000000000000000000000000000000000000000000000000002cf6cbe076086d000000000000000000000000000000000000000000000000002cf6cbf67e3f7f
  | 1, 1 => 0x3f1ffc7f99ff930000000000000000000000000000000000000000000000000006086803090c8000000000000000000000000000000000000000000000000000171d7c6b99cc81000000000000000000000000000000000000000000000000003fffffe076886d0000000000000000000000000000000000000000000000000000f403e0100049000000000000000000000000000000000000000000000000001309340981c080000000000000000000000000000000000000000000000000003febff9feffffe000000000000000000000000000000000000000000000000002862819400110a
  | 1, 2 => 0x3ffea19fff55ae0000000000000000000000000000000000000000000000000028600014220004000000000000000000000000000000000000000000000000003f0bfc0000880000000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000003bebb79de7f3fe0000000000000000000000000000000000000000000000000017fd7febffeefd0000000000000000000000000000000000000000000000000000940260540061000000000000000000000000000000000000000000000000000060018022000c
  | 1, 3 => 0x3fffffeb99eed9000000000000000000000000000000000000000000000000003febff9feffffe0000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000002862819422110e00000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000000003dfe000bb5b0000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000002862819422110e
  | 1, 4 => 0x208200101008000000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000003fffffe11188c9000000000000000000000000000000000000000000000000003df7dffefeff7f000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000002cf6cbf6183f5b000000000000000000000000000000000000000000000000002cf6cbf67e3f7f0000000000000000000000000000000000000000000000000039e3979de7f3fe
  | 1, 5 => 0x2cf6cbf4763b7f0000000000000000000000000000000000000000000000000017fd7febffeefd000000000000000000000000000000000000000000000000003ffc201fff44a4000000000000000000000000000000000000000000000000003df7dffefeff7f000000000000000000000000000000000000000000000000000000000066002400000000000000000000000000000000000000000000000000000003e0000049000000000000000000000000000000000000000000000000000003dfe000bb5b000000000000000000000000000000000000000000000000003fffb79ffff7fe
  | 1, 6 => 0x30904800000000000000000000000000000000000000000000000000000004860003b13000000000000000000000000000000000000000000000000003fe8201fef44a40000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000002862819422331e000000000000000000000000000000000000000000000000002cf6cbf67e3f7f0000000000000000000000000000000000000000000000000000f403e076006d000000000000000000000000000000000000000000000000000001140000b312
  | 1, 7 => 0x3ffffff432884d000000000000000000000000000000000000000000000000003f0bfc1f89ff9200000000000000000000000000000000000000000000000000061c6863190c8100000000000000000000000000000000000000000000000000179d7e6bddeef100000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000003f0bfc1f89ff920000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000003fffffe0108849
  | 1, 8 => 0x3f0bfc1f89ff92000000000000000000000000000000000000000000000000000000001eee7736000000000000000000000000000000000000000000000000003f0bfc1f89ff9200000000000000000000000000000000000000000000000000171d7c6b99ee91000000000000000000000000000000000000000000000000003f9ffe7fddfff30000000000000000000000000000000000000000000000000017fc200bff44a4000000000000000000000000000000000000000000000000000003df8000bb5a00000000000000000000000000000000000000000000000000179d7e6bddfff3
  | 1, 9 => 0x1400601000010000000000000000000000000000000000000000000000000000004860000801000000000000000000000000000000000000000000000000003fffb41ffff7b600000000000000000000000000000000000000000000000000061c6862180c01000000000000000000000000000000000000000000000000003ffd341fffc4a40000000000000000000000000000000000000000000000000013082009814080000000000000000000000000000000000000000000000000003ffd7e7fffeef5
  | 1, 10 => 0x179d7e6b99eed1000000000000000000000000000000000000000000000000003f9ffe7fddfff30000000000000000000000000000000000000000000000000000f403e076006d00000000000000000000000000000000000000000000000000000000000033120000000000000000000000000000000000000000000000000028f683f476116f000000000000000000000000000000000000000000000000003f0bfc1f89ff92000000000000000000000000000000000000000000000000003fffb79cf6f37e000000000000000000000000000000000000000000000000002c96ca765c3f73
  | 1, 11 => 0xf400007600240000000000000000000000000000000000000000000000000015955e6adcee710000000000000000000000000000000000000000000000000000f403e076006d000000000000000000000000000000000000000000000000002e7ee9f73b1d8f0000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000002cf6cbf67e3f7f00000000000000000000000000000000000000000000000000061c6863190c8100000000000000000000000000000000000000000000000000179d7e6bffeef5
  | 1, 12 => 0x142211060000000000000000000000000000000000000000000000000000f44be076086d000000000000000000000000000000000000000000000000003f9ffe7fddfff3000000000000000000000000000000000000000000000000003f9ffe7fddfff3000000000000000000000000000000000000000000000000003f0bfc1f89ff92000000000000000000000000000000000000000000000000001309340981c0800000000000000000000000000000000000000000000000000000f403e076006d000000000000000000000000000000000000000000000000003ffc23ffff44ed
  | 1, 13 => 0x3f6bfd9f89ff9a00000000000000000000000000000000000000000000000000179d7e6b99ccc1000000000000000000000000000000000000000000000000003f6bfd9fabff9e0000000000000000000000000000000000000000000000000028028014001102000000000000000000000000000000000000000000000000003ffffff410994b000000000000000000000000000000000000000000000000003f0bfc1f89ff9200000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000002cf6cbf67e3f7f
  | 1, 14 => 0x3ffc201fff44a400000000000000000000000000000000000000000000000000179d7e6bddeef10000000000000000000000000000000000000000000000000000f4038076006c0000000000000000000000000000000000000000000000000006fc6be37f0ced000000000000000000000000000000000000000000000000003fffffe010884900000000000000000000000000000000000000000000000000179d7e6bddeef100000000000000000000000000000000000000000000000000061c6863190c81000000000000000000000000000000000000000000000000002cf6cbf77f3fff
  | 1, 15 => 0x3f0bfc1f89cc80000000000000000000000000000000000000000000000000002cf6cbf67e3f7f0000000000000000000000000000000000000000000000000000000000663336000000000000000000000000000000000000000000000000002cf6cbf67e3f7f000000000000000000000000000000000000000000000000002862819422110e00000000000000000000000000000000000000000000000000179d7e6bddeef1000000000000000000000000000000000000000000000000001309340981c080000000000000000000000000000000000000000000000000003ffea19fff44ac
  | 2, 0 => 0x3fffffe991c8c90000000000000000000000000000000000000000000000000039e3941ce6f336000000000000000000000000000000000000000000000000003bebb79de7f3fe000000000000000000000000000000000000000000000000001101140880c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002862819466112e0000000000000000000000000000000000000000000000000000000003093792000000000000000000000000000000000000000000000000003df7dff67ebf7f
  | 2, 1 => 0x660024000000000000000000000000000000000000000000000000003f0bb41f89f7920000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000003fffffebddcce900000000000000000000000000000000000000000000000000000114000080000000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000003ffea01fff77b600000000000000000000000000000000000000000000000000179d7e6bddeef1
  | 2, 2 => 0x2862819422110e000000000000000000000000000000000000000000000000002cf6cbf67e3f7f0000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000003f9ffe7f99ffd30000000000000000000000000000000000000000000000000039e3979466b37e0000000000000000000000000000000000000000000000000039e3979ce6f37e000000000000000000000000000000000000000000000000003ffffff410bb5b000000000000000000000000000000000000000000000000001309340981c080
  | 2, 3 => 0x3fffffe3198cc900000000000000000000000000000000000000000000000000061c686010080100000000000000000000000000000000000000000000000000000000098140800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe991c8c90000000000000000000000000000000000000000000000000013093400008000000000000000000000000000000000000000000000000000003b6bb59da3d18e
  | 2, 4 => 0x3fffffffffffff000000000000000000000000000000000000000000000000002cf6c8167e3f3600000000000000000000000000000000000000000000000000179d7c0bddeeb00000000000000000000000000000000000000000000000000028e2839466337e00000000000000000000000000000000000000000000000000061c6863190c81000000000000000000000000000000000000000000000000000000001fef77b6000000000000000000000000000000000000000000000000002862819422000c0000000000000000000000000000000000000000000000000039e3979466b37e
  | 2, 5 => 0x3ffea39fff77fe000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffc1f99ff92000000000000000000000000000000000000000000000000003ffffff67e8c6d000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000179d7e625cae71000000000000000000000000000000000000000000000000000000000bcd66b0000000000000000000000000000000000000000000000000003fffffebddeef9
  | 2, 6 => 0x3f9ffe6bddeef10000000000000000000000000000000000000000000000000000015e6000aa51000000000000000000000000000000000000000000000000000003dc0000bb12000000000000000000000000000000000000000000000000003ffc6a7fff6ef5000000000000000000000000000000000000000000000000000002cbe0003b5b000000000000000000000000000000000000000000000000003ffffff67ebf7f000000000000000000000000000000000000000000000000003ffffff618bf5b000000000000000000000000000000000000000000000000003ffffc1fffffb6
  | 2, 7 => 0x3fffffebddeef9000000000000000000000000000000000000000000000000000000001f897792000000000000000000000000000000000000000000000000003df6cbfefe7f7f000000000000000000000000000000000000000000000000003ffd7e7fffeef5000000000000000000000000000000000000000000000000003ffd361fffe6f4000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffd7c1fffeeb4000000000000000000000000000000000000000000000000002ce2cb966e3f7e
  | 2, 8 => 0x3febfc1fefffb6000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000000000166e3736000000000000000000000000000000000000000000000000000003dfe0008849000000000000000000000000000000000000000000000000003f9d7e7fddeef1000000000000000000000000000000000000000000000000003ffffe7ffffff7000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffe8d4ea79
  | 2, 9 => 0x3febff9ce6fb7e0000000000000000000000000000000000000000000000000039e1161ce6e274000000000000000000000000000000000000000000000000003f8bfe1fcdfff2000000000000000000000000000000000000000000000000003ffffffc90fb5b000000000000000000000000000000000000000000000000003fffffffffeefd000000000000000000000000000000000000000000000000000000001ce67336000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffe25cae79
  | 2, 10 => 0x3ffd7e6bddeef1000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003de3df9eeeff7e000000000000000000000000000000000000000000000000003febff9f89ffda000000000000000000000000000000000000000000000000003ffee81fff7fb60000000000000000000000000000000000000000000000000039e39788c4e27800000000000000000000000000000000000000000000000000179d360bdde6f0000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 11 => 0x3978000b35a000000000000000000000000000000000000000000000000003f0ae81f897f92000000000000000000000000000000000000000000000000003ffffc1fffcca4000000000000000000000000000000000000000000000000000000001fef44a4000000000000000000000000000000000000000000000000003ffffff67ebf7f000000000000000000000000000000000000000000000000003ffffffcf6fb7f0000000000000000000000000000000000000000000000000039e3979c80f35a000000000000000000000000000000000000000000000000002cf44a767e2e75
  | 2, 12 => 0x3983961cc4f372000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffff9ffffffe000000000000000000000000000000000000000000000000003ffffffefeff7f000000000000000000000000000000000000000000000000003ffd7e7fffeef5000000000000000000000000000000000000000000000000003fffffffddfffb000000000000000000000000000000000000000000000000001101140880e210000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 13 => 0x28028014003312000000000000000000000000000000000000000000000000003f0bfc1608bf1200000000000000000000000000000000000000000000000000179c6a6bdd6ef1000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffeebffff7fff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000002cf683967e377e
  | 2, 14 => 0x3d03dc1e88ff120000000000000000000000000000000000000000000000000000800200442270000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003f0bfc0b89ee90000000000000000000000000000000000000000000000000003f9ffc1fddffb2000000000000000000000000000000000000000000000000003ffeebffff7fff0000000000000000000000000000000000000000000000000039e2839ce6737e000000000000000000000000000000000000000000000000003fffb79ffff7fe
  | 2, 15 => 0x3ffeebf67e3f7f000000000000000000000000000000000000000000000000003f097c1f89ee900000000000000000000000000000000000000000000000000017897e0bcdeef0000000000000000000000000000000000000000000000000002cf6cbe25c2e79000000000000000000000000000000000000000000000000003f0bfc1c80fb1200000000000000000000000000000000000000000000000000179d7e68d4ea71000000000000000000000000000000000000000000000000003df7979efef77e0000000000000000000000000000000000000000000000000004004802082e10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 384 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 384 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 384 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 384 then wireAt i else 0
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
  | 5 => 12
  | 6 => 129
  | 7 => 119
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcc31c74d3c17c7baebbf6c4785a8c9843c51d313eb4e79137d08b52354550b731cf417a271648e11dcd90e3036c1df3
  | 6, 0 => 0x8e6a85208e0be2db88d6051288ad1ada85eb68b784689b4d8341e6cc807da9b379e2078078973e2378101b437603a2dd736c3eab6ff442ca6fa4586169f194fb69904ec9684ea6b866c490a26624a08364f83f645ff2ebbb5d3edab75a2cc3f459cbf0e0569ac1eb55e27372540d75f75391b86c509b8e21506d52fe4fce462c46f8474e43b89a5d40fb2d0a3f313b653d7b1e3a3d4cb9023d3209773c394efb371fff31344e166f332ee49d30b17a1b2cd85ddb2bf0eb492ad82ba3223769d31fcc26941ea65d111a6ff7b11a3d0b5f19b9c868178028051658ec5613184b040f84eaa20ce919930c5be198088b9c37078288e805eb793803ea3e7401766d81
  | 6, 1 => 0xfeff5658fd76da79fc9291c7fb6d2ecff9963cc4f837603df36d449cef8bcdfbee12c54ded41d198ecde4c59ec6f887bebb11d6be8197b1de6527f1ce59a4bdce4db98e8e458c67ce2c64f63e07885e0deea4cc4de3480bcdcf7b9f8dcc9e4eed7fb8f7bd78489b0cfd29977cf57e870cf171212cc636159cb7a0fdfc89d7b8fc7e502ffc6d23c35c463bb14c16c8c4cbf0907cebd15572dbce92dbfbc2067d6bbf07120b9720104b9653685b95247afb8852f28b7b15b21b574c2ceb532e0c3b2003480b187c3e5b03b1c5faf81c9c5acd99b96ab94a992aa939139a99d6bb8a70aed3fa4549052a39ac362a1745b989ed629319347c939902d5b0c8e95d480
  | 6, 2 => 0xffe602bd
  | 7, 0 => 0x85cf5b4385a3bc0f84613cd4831991367dc3c7c36f1f7e7a6bee9c076a801d696986998d6430b85d61b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb563d6c9d55e7a0d6526f455b50d632f74e31041e4cfebf194b8b4c2a4b550f71479295b946d95771443331984125de8a40fd5c89400015073f1911403c05e1c63b9517d9375c328c36c151b13578c84e2cbbaac62563fe1925029ba323bebf212358f6eb21da3c201dbf2e791c91f0b519570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a90f52f7e70d16e72c0ae68dfb05a02dba0346c6ec0122554d
  | 7, 1 => 0xff33d146fe971ab2fe64aba8fba0a51cf9554771f29bf981f071128bf05ab396eee8ad45edbd194feaac3b0be8f3ed30e7311744e3412cc1de7c5035dd21c15adb4ac3adda5e734ed916e5cfd7ca020fd71460e3d6a4388cd2b37aa2cdc8ba32ca94fea2c87c4895c708d5a6c5e70d4cc43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14b7aa7e56b6e02c80b0316723afe37ca7ac584a90a6ea9da8a5937c4ea3dc3944a3bebdf8a0e18795a07a6a939dd97e9597941ecf96f519d994ffe11f91ffdd0791869cbe911bcb618ff96af68a713de3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4810000000000481000000000048100000000004810000000000841000000000084100000000008410000000000841000000000048100000000008410000000000841000000000084100
  | 6, 0 => 0x10000000000000000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000048100000000000000000000000000000000000000000
  | 6, 1 => 0x84100000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001
  | 6, 2 => 0x1000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000100000000000000000000084100000000000000000000000000010000000000000000000000000000000000000000000000000000
  | 6, 3 => 0x10000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001
  | 6, 4 => 0x0
  | 7, 0 => 0x1000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000
  | 7, 1 => 0x10000000000001000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000
  | 7, 2 => 0x10000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000
  | 7, 3 => 0x10000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_496 : ∀ i, 496 ≤ i → i < 506 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 496 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 506 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 594 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 594 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16918027949846872064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77249__k10_aux

theorem PEqualNP.Outside.V_meta_77249__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027949846872064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027949846872064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77249__k10_aux.upper, PEqualNP.Outside.V_meta_77249__k10_aux.lower⟩
