import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126439__k10_aux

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

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222777700000000222277770000000022227777000000002222777700000000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a5f5f000000000a0a5f5f000000000a0a5f5f000000000a0a5f5f00000000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x202575700000000020257570000000002025757000000000202575700000000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa22777788000000aa22777788000000aa22777788000000aa22777788000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa0a5f5fa0000000aa0a5f5fa0000000aa0a5f5fa0000000aa0a5f5fa0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaa025757a8000000aa025757a8000000aa025757a8000000aa025757a8000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (17, 49), (48, 32), (35, 33), (35, 34), (50, 34), (48, 49), (51, 49)]
def r1sG : List Nat := [0, 1, 2, 17, 48, 35, 35, 50, 48, 51]
def r2sG : List Nat := [32, 33, 34, 49, 32, 33, 34, 34, 49, 49]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [56294994092064]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xed24b62fd8bf2c60cc3cd03a9e9958d19a4086d674635c274213af5933c1537129c5ac2a23682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000000000000f0000000fc000c00000000a000a000a000af000f00000000f0000000f0000c000c000c000c5000500050005
  | 0, 1 => 0x8000800080008f000a000f000a00000000f000f3000300030003a000a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x324c43b144214a432494321843714431464325443214432104
  | 5, 0, 0 => 0x32144
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4067b826afc398b9195
  | 0, 1 => 0x260fe80f46e60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc20f73132afff08310d5
  | 0, 1 => 0xca800cef2a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

def isoMv_53 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 33, 35)] (by decide +kernel) (by decide +kernel) low_53

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (8, 40), (9, 41), (10, 42), (11, 27), (17, 49), (19, 27), (25, 27), (25, 57), (26, 27), (48, 32), (35, 33), (35, 34), (50, 34), (56, 40), (43, 41), (43, 42), (58, 42), (43, 59), (48, 49), (51, 49), (51, 59), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 1, 2, 8, 9, 10, 11, 17, 19, 25, 25, 26, 48, 35, 35, 50, 56, 43, 43, 58, 43, 48, 51, 51, 56, 58]
def r2sG : List Nat := [32, 33, 34, 40, 41, 42, 27, 49, 27, 27, 57, 27, 32, 33, 34, 34, 40, 41, 42, 42, 59, 49, 49, 59, 57, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464407113760]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 2
  | 5 => 38
  | 6 => 21
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x46b2882c072e6d80
  | 5, 0 => 0xf0e9bf22f0a9b8b8efef908cec490353c62be9b5c488fe9bc1f2c1f0bc0ce33dbbaac6c8bb78fa15b1259e0cb0b5f857a828d88ca576a76f9b397c4a8f5fb4df826ea744797e9de3795292f676ae97097025b56a688421cc641c84cb5ffd09795bf39d3a531edaa049ce25c849a5ccad44c40fa43a86e47f38c9eb1637bc70d833a9b2a931a80ded2f4793971c2b91e01af15dc119da4062
  | 6, 0 => 0xe4fac21bdf9b2bafdd329d31dabd96f6cf7e460ebc640ccdbc5f363ebb341e12a967b5099d544d899374a8b289a9dbc07d6da21878f12a1a6ecbae43638b81de5bafac8c4638bc033d562263104786800d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0c0c0000f0f00000f0f0000f000f000f000f00a0a0a0a0a0a0a0af0f0f0f00000000f0500000f050000c0c0c0c0c0c0c0c505050505050505
  | 0, 1 => 0xf0f0f0f0c0c0c0cc0c0c0c00000000a0a0a0a08080808c0c0c0c080808080000f0f00000f0f00000000f0f0f0f303030303030303f000f0f0f000f0f
  | 0, 2 => 0xa0a00000a0a0000c0c0c0c0c0c0000a0a0a0a0a0a0000202020202020202f0f0f0f0a0a0a0aa0a0a0a00000000f0f00000c0c0000808080808080808
  | 0, 3 => 0xf0f00000a0a0000f050f050f050f05f030f030f030f03f0f0c0c0f0f0c0cc0c00000c0c0000c0c08080c0c0808a0a08080a0a0808f0f0a0a0f0f0a0a
  | 0, 4 => 0xe0e0e0e0e0e0e0e707070707070707f0f0f0f08080808d0d0d0d0d0d0d0df0f0f0f0f0f0000f0f000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc204440c20404
  | 5, 0, 0 => 0xd81415d4318558450c6141554318511454c61414943445044514110b294614440a53c614e114318504d50c614c114314424b5185040294318500950c620111471850445
  | 5, 0, 1 => 0xc678111431855d058c6144414614424a50c6162014314440b5860141114314100b50c615001437c504450c6781014319d04450dc15b114318568450c614165431854905
  | 5, 0, 2 => 0xc80442d4318588458c6141114318595050c674425431851245
  | 6, 0, 0 => 0xc614111060c614110060c61416c460dc18504463c318504464c318504460c614111260d818504460c6805044600614110a50c6141384600318510950c614110a60c6141109684318504460c61650446
  | 6, 0, 1 => 0x314110b50c614110b60c6141117600318511050031850405
  | 7, 0, 0 => 0x31850445
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe403e99f80c7c39e0d667d2fffc003299e00b7ba59329982d
  | 0, 1 => 0xfffe592dee0003598502dee14005981fc000fff4845a6f1f6e7f
  | 0, 2 => 0x3001e02dee9003599e00000692fffdf48d66000fa66400d66140
  | 0, 3 => 0xfa65e033f9e7dcfc7befffffe4b222402dee9403599f03ffffd2
  | 0, 4 => 0xb7bbfdb299ebffffc503fff96dffffe03e99000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00fc0e7c3de3f22fd2fffd2ff900f40a732d900dd02d
  | 0, 1 => 0xffffffe9cc024fc8bf4a9ccb6403fc0fc000b4058cd26f9fff7f
  | 0, 2 => 0xfc03f029ccb64fc8bf49622492ffffffff22492fc03f02900b40
  | 0, 3 => 0xfc03f039fdf7dffcffeffccfe4a402d02900b40fc03f03f22fd2
  | 0, 4 => 0xffbbfd96ff4bfffffffe9ddb6dffffffff00480
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 35
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9d48034f0dd32cceff65784e3c4be77e1adeda6de9de427ddc13115dae0c7d6d770c281d460b902cc317199c921681aab56daf5a119afd095da5ee88e23c4497e9837927c705a9077f3e2926b7ed9ce6905cf39686ed04f670f24d1670c46a46325046a5fa284fe5ccf1b7f5862d8175552ce98518fca9736385fd83527c71d34c10575220bc5660f0260ba
  | 6, 0 => 0xff8168a2ff13f26aebb17d13d55e7994b5f0be629113e5437a230fa4771306257407ca1a6cb2dc4843cbfcf30f0260ba0bb58c4508a582c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc410081100c81000a100c0100021000e100401000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6610224462409873030650211403210
  | 5, 1 => 0x30
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (4, 36), (6, 38), (8, 40), (9, 41), (10, 42), (11, 27), (12, 44), (13, 29), (14, 46), (15, 31), (17, 49), (19, 27), (21, 29), (23, 31), (25, 27), (25, 29), (25, 57), (26, 27), (28, 29), (30, 31), (48, 32), (35, 33), (37, 33), (35, 34), (50, 34), (37, 36), (52, 36), (39, 38), (54, 38), (56, 40), (43, 41), (45, 41), (43, 42), (58, 42), (43, 59), (45, 44), (60, 44), (45, 61), (47, 46), (62, 46), (47, 63), (48, 49), (51, 49), (53, 49), (51, 59), (53, 61), (55, 63), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 25, 25, 26, 28, 30, 48, 35, 37, 35, 50, 37, 52, 39, 54, 56, 43, 45, 43, 58, 43, 45, 60, 45, 47, 62, 47, 48, 51, 53, 51, 53, 55, 56, 58, 60, 62]
def r2sG : List Nat := [32, 33, 34, 36, 38, 40, 41, 42, 27, 44, 29, 46, 31, 49, 27, 29, 31, 27, 29, 57, 27, 29, 31, 32, 33, 33, 34, 34, 36, 36, 38, 38, 40, 41, 41, 42, 42, 59, 44, 44, 61, 46, 46, 63, 49, 49, 49, 59, 61, 63, 57, 59, 61, 63]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [51879700602912]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 46
  | 5 => 696
  | 6 => 608
  | 7 => 198
  | 8 => 19
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6de3cfc818518c60
  | 4, 0 => 0xff87d4a2f7147e86f688252ff221f759eb189e0ee6b37fabe572454de4b4098ee1559bdde1176f20e107976ddb5ef992d3d26389cb49d4a1ca123132c6e3a6cbc1d8c96db5c946dfae4fb2ce9f82c30983e3414683dd7001833a0153826878657591f7bb747b159a72a850e2728f124a70a8dac56d9f80d56599a2a35c2f8d885a6aeb9958e6f75b426130472f2c9b0b2987656228006973231c1aac1656ee9c152dfcc511d42aa60f89279f0c55bfae0ab26851069d4a20
  | 5, 0 => 0x183596da181394d417933e3f17521d6d171c11b4164c273315af09fd154ff2811515f7f514dd67f3144025f21326a32f12f48f1e1279bf23124d065a123b24af11f1614410e883ab0fcf50ec0f8aa03f0e5e865d0e21985b0d6b5e630cb4fcc20c1e29f90b494c670ac17f960a9399d10a5a23c009fff9b709636b120954000208a1fdef089b0cfd08529d85083cdd5507e914e307c686db07aca86907506eb107095d8c06f786ca0691003305c1336b05c08d880581170c056e0997051eda0304fa768604be5c790490aadc048f03c20385350d02ff7471027bb60b01f1226a0156a07200eb49d800b63bcb00abb7ce00a105ba0079af90006b89660009d982
  | 5, 1 => 0x300613002f0a733b2ea5122a2e714c242e10f3b32dcabed02d9f9e6e2d222caa2cad907a2cad87782ca492372c71d4982bf945aa2bbae7b22b3af4da2b10d11e2af2bb602ac053102a6adcae2a5339582a47349c2a3e756f298f132c28f27fab28e1e40328dfc5da28924eb22833a95f279ab45a27570904268370f1265b386b264fd04c260c452425c73a3c250088e324ab189f2364d09c23347bae2320ad9222ad911f2270a5aa2201058f21c6ebe3204698a71f8c76571f5384701eb782591d7858cb1d77c4e91d4667b41d2f610e1ce4aa131cdd6f2c1c7872611bd6932b1b586b3b1b1c60da1a9989631a3ea94319ed976e19c5956f199eaff318f5052a
  | 5, 2 => 0x478b474947395d6446f0ae7846810257462d0dff45d7d9f145c33eb4459657e545720aed451e244c4432c7e94412ec5343b240f84398dc59439836764373e7684343e29f42ec799c42e6e031427498004261304742562fbf40b3633f406b96ab3fed31ee3fba400b3f629e4d3e1b872b3d87ce943d6e86593d569afe3d3a1aab3cb47f963c9a36463bc8ce0b3b64ea213b18c9b43aa12b523a8263333a5855443990a5a639874cc5398639d839821d7738eb4aae38a9ad9a384e0d9538351e1f37f597223794a7b1377e97d236a896be369338443645bb11362ddafa346f6a5e331455b232dec13332de5ef432d4cfde31a7001d31173a0330b2c5dc303f522c
  | 5, 3 => 0x5f6079de5f1334035e9dbf4b5dcca4ae5dcbfecb5d64a76b5d4872fd5c6ccf815c2f9c195c26aebe5ae43b085a6df2a059248cb958f7d3f058d5587d5833701957f0caf457b0252657a24eae578219795747818f573f745456e847eb56e6d63455a17c70554c31465495446054716bcc543d93fe53dc05eb537d887d519a60f850fe966d506a89dd4fe85cc34fd8e3064fa925fa4f6166c24eeee0dd4ee4c3574ea3212a4e8edb7b4e7154714e0f0ef64dee5d7b4db0164d4c32571e4b9c60ed4b888a0f4b84feac4b72b5304b4b02584ae68e314ade8b304ab76a654a8ca5b04a32e7bc4a2cd6c449f5d2e749c7e6f84920f555491503e748d8da7f47afa5cc
  | 5, 4 => 0x76a77a9d75e14082756b2752744a40067440b94f741a12a17358550e73239fe7722eff067185bf137175702c7112a22b70b961b87085d195707d08396f92bd5e6ede36376ebccac56e8487ec6e2aca2a6df880fa6dddbbee6dc5e0f86d9f80d56d8728f06d196c0a6c4815f76b5fb29d6b3c3ab36ab5e8796a8d925b6a27235a6a0153b269585eb568c78e9c689a2fd8686ff788683cfafb67dc331167c4a0e76723d87e6682b6726669f7a06651a87965f688ba65f5795765ad57416596a5d2652a128e64c884e764c06e0564299b3c63ba527a62d9597f62c2985b62b8f8116290303b627a5d9d626d257262001ce060f40ea25fd8ae7d5fc9b8175fadbaec
  | 5, 5 => 0x8df7489f8dd2d31a8dce80c98dbeacd08db8ae2b8da2e1958cf3b8848ca089058c82a7878c48fd5f8b9e6c368b04096a8a89e75e8a7c83618a03ed04890ddcd087ab200f879c78b0877ed542875e30d5875acff387007699867a8f108646c42d861bdac7861293d685956d8d84f033f08418066e83ebd20a82eb3b0282e386d0828cc168824e275382130c3181af28478189e9e680f1feca808a81d47f9e54287f7a68267ef4b4237eacba367e9018187e2b4ac87e2965687dea7db57d91e8f97c9bbc7a7c387e987b3301b27b26ad517b1733947ac2b3637a748fca7a7408957a25fb7979b9b73579a076f978dd28457802c7b6775727bb7756248276b105be
  | 5, 6 => 0xa4150f77a407dbd0a3005827a2cefc0fa2b6ed48a1a3e947a16f2005a15c6d39a068f0389fd51e419fa229b09f23fc459ed301729dfddda19d3822cc9cf9ef429cf46f4f9c7568399c53fad29b85aa1f9af6e9d19af3aa479ae40dca9ad10dec9acbde9e9a350bd599bd0b2a99b83c5099602e43990bb7ac98fbba1c98bd2df6987707ee980bc1d697dcf96b97cf792397c5b14e96ee066a96795bb79592d89b952aba039520003194e181fb94bff0d994be7f229461c1039459c3ce944c81f3944239ea9416976193d76f6493cbd2fb93659caa93008f6392f0c14492b0ddba9175947b9083a12a9057210d9041f00f901b31b68f4176b68ec68d508e17aa0d
  | 5, 7 => 0xbf1665d5be1cf4dcbd34207cbca08889bc15f4e8bbc6e10aba21ebb8b93d1350b8bb8ef8b76beb21b6a9308eb6770eeeb5b9dc29b52ed0a9b4d08849b47f238bb352bc65b2d599f0b290f0ccb23ec727b1e8397eb15a2b55b12e910bb1034533b0ac10eaafcaa094af90f61faf30611daef24777ae7ca0acae1f15e0ae1673c7ae137665adf44d61ac9473b3ac33d560ac0e1824abe1d099abe12ab6abbde37eab79c3caab6b3b9bab62cf79aab8b8b4aa229ba6a9f1d67da963c5a7a9252b33a8dd9667a8a4d005a89d4916a86e3e4da79639f6a71d6537a68e5a9aa6074489a5f0c8cda5d8a41ba5b77a99a54daef4a4fd73d6a4bdee02a45a9abda430a158
  | 5, 8 => 0xd4637bc1d440f418d425bcd2d3e32093d3da2090d39b2931d25dd509d2316cbcd1c922d4d1bdfdd6d1710612d13d4598d0db77ebd0c9d8d4d06a7b8dcff9e280cfa1599dcf6298fecf4d3d69cedad53fceca7a2fce9089aece84c654ce827887ce280ba2cd85d9dbcc9e363ecc7f8bf2cc342f8ccae07a3ecadfd93fcacb6172ca653467ca5a5075ca18ce69c9fe68e9c9dfafe7c90fe819c7f65decc7afe09ac73f3a7ec706138bc700cc0ac6f03eacc6c83c08c60a2f2cc58f38dfc58b6dfec5735c63c56c2309c3b84010c3419d38c3098b0cc306e970c2b5aaedc26938e9c1d17ae7c16d80f9c11f5d60c0aa5f7cc078836ac00c6c70bff37296bfeab51f
  | 5, 9 => 0xebe8b00aebe1461eebacc50deb710dedeb65c944eb405247eb219f00ead41efdea4abaf6e95b456ae9516cb8e942e489e8fa92f1e7ef914ee72040fbe70eb5cce6fcd421e68c33d9e5dadd39e5603c46e4ff29c7e4fdb810e4e8802de438d786e30cd4b1e2e6e3c4e2d51cc4e29596f0e26eefb9e22a2641e1db0669e1a1b767e13a9608e0dfd96be0be9beddfdb6610dfa502b6df45f6eede7db073de15af74ddf3730adde6ef58dd8a6e7ddd646d00dd371124dcfba533dcd1c604dc88364ddc447d55dc2d1913dbb1564cda2ba3c0da23f2f4da1e7d74d9d48ea3d956af30d730098bd6baca1cd5e36ac4d577eb3dd51c6b3cd4c7a79cd4a21635d46861f7
  | 5, 10 => 0xffaa4d7bffa923d5ff74c597febccc08fe1ace1bfdc972dcfda39375fd0c3ca3fcd3aca1fcc95f45fc5c63ccfc415935fc138a15fb8377bafb615c8afb0bc96afb003981facdf496fa985a84fa210620f9ed9dd6f9c0c915f90f7275f9010fcbf772801af7248507f6abcd68f63001bbf617dd09f5c370c3f45f6c15f3a5b530f33f9115f2dea2f6f2db1ceef2d5a5b8f25764f3f242042cf22e8f3af22d57a5f20d9d0ff1ea44c7f1280846f0cd693cf0bf03b9ef0058b5eedd3046ee91d867ee496bcfee219cbcee1cfb4eed775bbaed6be873ed392830ed380d07ec929cbe
  | 6, 0 => 0x18b5ac48187778be18667dc9185ef77b185ae16017f4ab0f17f2f1b517dad0ec178f9dc817483aea173fec1f16e61008167f671f1672243c155e724d146e61721412f7fc12865704125d8f2e124d065a1231effa1182c6e9116fa9b610d0fbc910c4ee8a104cc34f103d7a550f3077e90f19bbc80c5fa28f0c4fb53d0c05282c0bed3f3a0b099d750ac4302109a428fb097f425508f516a208a714d30839f5c107c686db07abed0306a21a96063e36ac0626d5b6061ec7a905933dc305810d2f054040420508aa2204c7ee690439e9fb03b17acc0342a663031f267d02ba592d02b873cd01857cc601404cde0114adaa00f0d7cc006dbd6c00286f0800206cd1
  | 6, 1 => 0x2e80e4e22e46c0512df2d40c2d33de6a2cfd4cb22cb070d42c781cc42c299a662c25485b2c2161932bf7b44e2bac739c2ba258be2b61a4f32b482a102a67b2802a5fd974297927e7294cfc6728e9a92228e2288d287ae08b284a8d312811fd2f27d1f798278f668c25eb7b9e25bc113a257c20c32459708f24313815241ddcff228cec06225b8f4321c7313121837db4216e52492160137221562d97214df4c42104769e207a4aeb2028aac42014b8842002d1331ff89f891fb5a8551f601c511f2faf931ec41a3a1e7de1a31e75a8d01da213231d5630fb1c43a54d1c167c901beb5c2e1b086a1c1a795ca61a2fc45119b9c86819af0e96195c8ede194a7030
  | 6, 2 => 0x49363ed148e063b1481bbfba4798997146f86fa246f8474e4648eaee45d7d9f145b7ad34448e9c83448280fb4479c38443ed3a304373e768424a957c41c9463d416a5cf83f94fa9a3e51a5543e45665a3e38cefb3d9186213d8671223d6fb5013cda993b3bfbd40d3bf949e53be80ad13b97bb7f3b683e9b3b21acaf3b061d533ae5b5f33a48ea8e3a4402e639d30027395f96ae38326616371fff31362bdd6a35bd9f703582ec8e356c306d353b1f4f3459aef933bf6f8233905733337e3885337b2de3336beccd3351206a332d34c532a284ca327e85a931fe90ef31c8e1ae3123821830e2468830c2e3c530a5ec91304cf1e32ffcad072ee471112eb1aa0b
  | 6, 3 => 0x646a7475645230ea6434111b62c7134c62a4bdd9627a5d9d6244b31061c370b7618d50ba610087e5605add0760548a285ed18f555ebf70a75eb21e5c5e639d085e52a6405d3ce17d5d3482145c558a915be724b35bacc44b5a22c19f59ffcfa35987f8735931249a58792eaf58722ef85851059457df0342571ba05056e4a15056bbb548564f21ac5627f0d155cc53fd55cb83d455a92d3c55776f03543c01a1543068025369e3a452875b395206103a5168206151653f1f5160f4404fb6b4e34f9ff8c24f6f88a34f5a6fd74ed044244e246c3d4daef6384d7898224cbbc96f4cbacf144cad02654c3eeeff4b9521f04acac6e54a1e47444a026ac84939abcd
  | 6, 4 => 0x80b5bf9180a2987a7f5d02fb7ebb187c7e66ef767e38d3617d901e307d4df9067c5bec3c7c345b077c0a6a907bb3936c7b26ad517af7ed057ae130e47aa6eb6e7a7b29a179afe60979950b2778f8c83a7834c395782f84fe77e7068477ce9f7a776db15b776a2b53768952e67623081f75f5baf375bf2435756b2752755c77a1754c34597500c6f1745d15ed73adefdc736c3eab730dacf072d87a34721abcf072066a1f71faf6d871c71b6c718503ec703bd3726fcf60ac6ed9c95b6ea0d4996d89a1566b13987e6af3bac96aa4515c6a7246dd6992dd766989a91e685834926724a55566d0439266b15d2a663f0561656ee7d064c06e0564b3fc426499d45b
  | 6, 5 => 0x9729542797121513970bf87e9708cd889707d9fc95be07aa9577921094f3493e94da2b6d949ae1919419aea49403385993dc80f793996cb492ed94c2926d3a249211c8e8918bc9ce915ce495911a3f7090ad385e90a12d238fe479638eb5f3ee8e8f081c8e8e2cef8df7489f8de30e678db8ae2b8d89cb6e8ce1abea8ca4f6328c66d13f8c41c0078bd6f46d8b986bf18b92dab68ac3e9828a4f9bed89dc0fd9892fcb8a87b1f20787abec038799cd558782b1a886577f9685df38c085c2257c85ab695b857a583d8539c42a84c1816184bb83458498e7e783ba66d1838f5622826255218232a1da81a5831e819b4b08819364708162bb06814c925a81111f55
  | 6, 6 => 0xb13c9edfb11d1473b10bd519b10168adb09fe5d3b07a2ad2b042b3b5b02e847eaf81c9c5af4f6175af271193af15b3d0aed64301ad818e10ad70f268ac94c37fabe61769aadedeb1aa9b5389aa229ba6a9b78726a996fd31a97a6efaa87bfa4aa814fb8ea7f3df01a7c38a13a772ab95a68e5a9aa655fa48a622e113a61a41e3a416ae4fa3e292d5a3e0afbfa3d249b3a3bb8d92a34690bea2076730a20405dfa1be6f73a144c3b8a142d3969fdafd259fab6f3f9eec406a9e63a52b9e2dbe589ddcb3df9dcbe0ce9db524ad9cf6cdd29c224ca49be12bd29bc422239bab20199b6f6d719adb35989ad10dec9a350bd59a2d8e599966b69397d77891976409ab
  | 6, 7 => 0xce84e14cce2e7962ce2326afcde036f6cc472492cc32ad18cb82cee4cb1010bcca624cd3ca011952c86fb0b4c82744dbc7b3b8c7c6f03eacc6a062b9c60a2f2cc5a9429ac5735c63c54271a4c49e7ed1c4631270c42f2884c41400e3c36828fcc2fdc423c2afc29fc260acf2c240c785c1fd94bec1438dfbbfa42333bf9a2fd7bf7038a9bf1665d5bf159694beb6394dbe4a76a4bce6f646bc84a587bc73c962bc107c4fbc0da637bbab9487bb37a523ba8a02dbb8fe78c3b8ec0fd5b8320912b7cdc22cb776d361b76cb415b763de43b66d607db660ddd1b60dceb5b5a64868b541d441b51c1cb5b440ab0fb3fab10db334208fb2cd2427b2b7f361b2a00218
  | 6, 8 => 0xf217e06df01faf97ef841707ee9daaecedf02910edc08357ed40940aec09ea5cebb2e6e3ea1d3a2be95b456ae82546d4e816b17fe7a92c0be7480676e71f3ea0e68f2b45e66c309de6463411e5eca47ce5d44878e532822ce4f78b28e458c67ce43cc951e3ef8843e32ccdb0e30c12bae1e7811ce1b6f898e0fe7710df7efb9dde62f0d9ddb39b1edd6466e2dd4c7908dbb0c1addb84e5f0db72c742db5637f9da6849b5d92452c5d9007a31d8cca263d7ecf66ad7b9428ad73e8168d64444a4d63b4f0ed601fc50d5755cc1d4a21635d4269af9d3322f8fd2222ba6d1a07c6ad16eb718d1589271d0c16583d07f2087d0179874cfe971d6cf9b9187cebc4d17
  | 6, 9 => 0xffc21017ff18711eff0316fafdcb685afdc01291fd3c3d7efd077362fce1b48cfcaf610dfc91d61bfa6cd373f9c0c915f90f7275f8cfc7b4f8bb3338f7ab43a0f794877ff6ed814bf614cd78f609b200f5fe1e12f5a384f5f59ae029f51e0075f45df0d5f455e73df421cbc3f36d449cf34bd92af30a1a39f2f7fb8bf22e8f3a
  | 7, 0 => 0x417604ab4102d7c7409f8ab43facb2003f1911403d7b1e3a3cc117773c5cd0913c05e1c63aefec363a9cdd1a39ab2b1a3889bf72378e05cb375c328c352ef43834d1c21a34bd92e332ea3d913123d1e42f783a892eb1aa0b2bac0dfa2aa9504828a5bcb42861581823f983c622f2b390226bc2441f9437cb1f601c511ec41a3a1b9b06e31b96e8611a4d160f196939d2189246be186b8f5c16fc4889161ad83315303b88147387c81355020d131d3b541286570411f61ac01070d2ba106602d20f52f7e70e6b1e3e0dbed9ef0c3afa680c28dbba0c11c00d0ae68dfb0a6e47250a5133e109c8d28f09508fc605a02dba0544cdf602f5fddb02c7e1c601dd076b
  | 7, 1 => 0x9deb9d439dd97e959d44baad9cee05e09c82001a9b0e75849b0132a198fd6fd795feb81b94dbd1b494da185a94c7f9ac93bf864e91efadb890dec3a2909436918f9081788d84250788c8f86085cf5b4385a3bc0f84fccbd183b77f3d825a76bf824f20f6813e6f727c3a52057b7c8fb07a98c06578e4f5a27799289e778709f074aebdfc71cfa26f71873b7c6cb455396afb3f026ad542766986998d6983b6e8679b211f616a2df8603fd0126013f4556001d5a75bcd8fcd5a910ab55931249a55fdc57d55e7a0d652b23514526f455b50d632f750c1bb7d4cfebf194c42c72c4b66fb524a026ac848be36e948a30f4847f7376144333198434547b243314243
  | 7, 2 => 0xf8ec2452ee18b783eb5f51f7eb406b8feace13c6e9430aa7e6527f1ce3412cc1e0e498f6db4ac3addab6ff36da067d68d7d3140dd5f72ec6d3ce8f10d35f5289d2b37aa2d1ccab28d149dd79cdc8ba32cdc54d36cad7f953c9a1f5b9c87c4895c2d474bfc24a490cc2157f87c169a7a0c08ae272c088584ac026c9e4bff74d00bfb0bb14bf74c458be620e8cba11faf3b9c2efd6b71544fbb70d940eb100760ab0e9b9e9b0b8a8cbb0b06ff8b0316723afd73875aef8b75faeeee7d9aee5b794ae08364cad7136f2acd99b96aca10b94ac6105fda8aceb64a6ea9da8a5ef21d7a5e53bfca5dd0329a5095950a3bebdf8a30cf008a304b735a07a6a939f9b667b
  | 7, 3 => 0xff0a3806fe3ef46efcbe9363fab21684fa4e329af9db42be
  | 8, 0 => 0xf61649e1ee12c54de5014064c7c050a8c43bc065bc1d1430b40748eeb03b1c5fa42346305c6222724e31041e46d957713e51fe3b3ba45360358f846f242a74e0196926bf19570811167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00fcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaff000000ff000000aaaaffff00000000ffffffff00000000fd550000fd550000a8a8a8a8a8a8a8a8
  | 0, 1 => 0xfdfdfdfdfdfdfdfdaaaaaaaa555555555656565656565656ffff0000ffff0000fcfcfcfc03030303ff550000ff5500000303030303030303ffff00000000ffff
  | 0, 2 => 0xfcfc0303fcfc0303a9a9a9a9a9a9a9a95555555555555555ff555555ff55555555550000555500000000ffff0000ffffa8a8a8a8ffffffffa800a800a800a800
  | 0, 3 => 0xaaaaffffaaaaffff55555555aaaaaaaa5555aaaa5555aaaa0303fcfc0303fcfcaa02aa02aa02aa02fc00fc00fc00fc005757575700000000ff570000ff570000
  | 0, 4 => 0xaaaa5555aaaa5555575757575757575700aaffff00aaffffaa02aaaaaa02aaaa00000000ffffffffff550000ff0000000000ffffffff0000fd55fd55fd55fd55
  | 0, 5 => 0xfcfcfcfc00000000ffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaaa8a8a8a8aa00aa00a800a800ffff0000ff00000003030303fcfcfcfcfdfd0000fdfd0000
  | 0, 6 => 0xfffffffffcfcfcfcfcfcfcfca8a8a8a800ff00ff00ff00ff000000000303ffffffffaaaaffffaaaafc54fc54fc54fc54ff57ff57ff57ff57ff00ff00fc00fc00
  | 0, 7 => 0xff00fc00ff00fc00ffffffffa8a8a8a800fe00fe00fe00feaa00aa00aa00aa00fcfcfffffcfcffff0000fcfc0000fcfcff01ff01ff01ff015555555554545454
  | 0, 8 => 0x202020202020202ff030303ff0303030000555500005555f0f0f0f0f0f0f0f0ccccccccccccccccaaaaa8a8aaaaa8a8ff00aa00ff00aa0000ff000000ff0000
  | 0, 9 => 0xaaaaababaaaaababffff0000ffff5555a8a8a8a8a8a80000ff55ff55ff55ff55ffff0000fffc0000aaaaaaaaaaaa0000f5f5f5f5f5f5f5f5fcfca8a8fcfca8a8
  | 0, 10 => 0xff00ffffff00ffffff00ff00a800a800aa00ff00aa00ff00ffff0000ffff00ffffff000000000000ffff0000fcfc0000ff03ff03ff03ff03aa00a800aa00a800
  | 0, 11 => 0xffff00000000aaaa0000aaaa00000302030203020302fefefefefefefefeffffffffffff000000aa00aa00aa00aafffffcfcfffffcfcfcfc0000fcfc0000
  | 0, 12 => 0xa8a8fcfca8a8fcfcaaaaaaaaaaffaaffffffaaaaffff0000fcfcfcfcfcfcfffffca8fca8fca8fca8ffff0000a8a80000000000000000ffffffff0000aaaa0000
  | 0, 13 => 0xaaaaaaaaaa00aa00fdfdfcfcfdfdfcfcab00ab00ab00ab00ff00ffffff00ff00ffffffff555500000303030357575757ff00ff00ff000000fca8fca8fc00fc00
  | 0, 14 => 0xffff0000ffffaaaaaaaaaaaa00fc00fc00fc00fcff000000aa000000aaaaa8a8a8a8a8a8fefeaaaafefeaaaaff00ff00aa00aa000000000003030303
  | 0, 15 => 0xff03ff00ff03ff00fcfcfca8fcfcfca800000000555555555555ffff5555ffff0000ffff0000ff00fcfcfcfcfcfc0000fe00fe00fe00fe00ffff0000ffffffff
  | 1, 0 => 0x3030303ffffffff0000ffff0303ffffaa000000aa0000000000030300000303aa00ffffaa00ffffff03ff03ff00ff00fffffffffcfc0000ff55ff55ff00ff00
  | 1, 1 => 0xffffffffa8a80000ab03ab03ab03ab03a8a8a8a8a800a800aa00aaaaaa00aaaaffff0202ffff0202fcfcfcfcfc00fc00fcfcfcfcfcfcfc00ffffa8a8ffffa8a8
  | 1, 2 => 0xfffffcfcfcfcfcfcaaaa000000000000aaaaaaaaffffffff5555545455555454fc000000fc000000fffffcfc0000000000a800a800a800a8a8a8a8a8fcfcfcfc
  | 1, 3 => 0x55555555000000005555555555ff55ffff00a800ff00a800fefefefeaaaaaaaa0357035703570357aaaaaaaaa8a80000ababababababababff000000fc000000
  | 1, 4 => 0x303ffff0303fffffcfcfcfcffffffff0303ffff00000000ff030000ff030000ff02ff02ff02ff02ddddddddddddddddfcfcfcfcfcfffcff0000ffffffffffff
  | 1, 5 => 0xfcfca8a8fcfc00000303030300000000a8a8a8a800000000fcfcfcfca8a80000030302020303020255555555fffffffffffffffffcfca8a8ffffffffaaaa0000
  | 1, 6 => 0xfc00fcfcfc00fcfc5555555555550000fc00fc00a800a800ffffaaaa000000000303030303030000ff00ff55ff00ff550000ffff0000fcfc0000aaaa0000aaaa
  | 1, 7 => 0xfc00ff00fc00ff00ffff0000ffff03035555575755555757fc00fc00ff00ff00fdfdfdfdfcfcfcfcff55ffffff55ffffff005500ff00550000ff00ff00aa00aa
  | 1, 8 => 0xaaaaaa00aaaaaa00fcfc0000ffffffff010101010101010100fc000000fc0000ff000300ff000300fd00fd00fd00fd00ffff0000fefe000000ff00aa00ff00aa
  | 1, 9 => 0xfcfca8a8a8a8a8a8ffffffff030303030000ffff5555ffffff00ff00ff00ffff00ff00ff00fc00fc00aa000000aa000055555555575757570303030303000300
  | 1, 10 => 0xff00ff00ff03ff03fcfcfcfcfdfdfdfdff00ff00fc000000aaaaaaa8aaaaaaa8aaaaaaaaaaaaa8a8ff55ff00ff55ff00ffffffff55555555ff00fffcff00fffc
  | 1, 11 => 0xaaaaaaaaff00ff00ff55ff550000ffff0000aaaa5555555555005500ff00ffaaff00ffaafc00fffffc00fffffefe0000fefe0000fcfcfcfcfca8fca8
  | 1, 12 => 0xffff5555ffff5555fefefefe00000000ffffffff0000ffff030303030303ffff00000000fcfcfcfcaaaaaaaaaaa8aaa8fc00a800fc00a800ffff00aaffff00aa
  | 1, 13 => 0xaaaaaaaaababababff00ff03ff00ff03fefefefefcfcfcfcaa00aa00aa00000000ff00fc00ff00fcff54ff54ff54ff54ff000000ff00ff00fffffcfcffff0000
  | 1, 14 => 0x5454545454545454fcfcfdfdfcfcfdfdfcfcfcfcfcfca8a8fcfdfcfdfcfdfcfdaa00aa00ff00ff000000000057575757fefefcfcfefefcfca8a80000a8a80000
  | 1, 15 => 0xffff0303ffff03030303000003030000ffff0000ffaa000000ff00ff00ff000003035757030357570000ffff00ffffff555555555555ffffff03ffffff03ffff
  | 2, 0 => 0xffffffffff00ff00ffa8ffa8ffa8ffa8aaaaa8a8aaaa0000aaaaaaaaaaaaffff0303030303ff03ffaaaaaaaaaaaaaa00fc00fc00fc0000000303030302020202
  | 2, 1 => 0xf5f5f0f0f5f5f0f0ffffffffffaaffaafffffffcfffffffcddddddddccccccccffaaffaaffaaffaafffcfffcfffcfffcffffff00ffffff00f0f0f0f0f0f0ffff
  | 2, 2 => 0xf0f0f5f5f0f0f5f5aaa8aaa8aaa8aaa8000000ff000000fff0f5f0f5f0f5f0f5f0f0f0f0f0fff0fffffefffefffefffeff00ff00ffffffff0055005500550055
  | 2, 3 => 0xf0f0f0f0f5f5f5f5fffffffffffcfffcffffff00ff00ff000000000000ff00fffffcfffc00000000ffaaff00ffaaff00fffffffffffffcfcfffffffffefefefe
  | 2, 4 => 0xffffffaaffffffaaffaaffaa000000000003000300030003fcfc000000000000ffffffffffffff00ffaa0000ffaa0000fffcfffcff00ff00fffcff00fffcff00
  | 2, 5 => 0xfffc0000fffc0000ffaaffaaff00ff00fcfcfc00fcfcfc00ffffffffffffaaaaffffff0000000000fffffefefffffefe
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80300180802003
  | 4, 0, 0 => 0x101c2e0540201806054010280a004010300e164010280c1540102800154010500c1340380c001240601422104010281e0540601c0c0e4010300e0d40601c16054010280a0940401c0c054010040c054
  | 4, 0, 1 => 0x10300c244050182a234060680a114010880c154038180a21401010001340103040004010600c054010103e0040601c0c1e40101c0c1d40101c0a1c40103036004060680a194010600a004010280c054
  | 4, 0, 2 => 0x601c0a2940101c50004010180a254050180a234010281e15401030362640101c0c274010600a2640601c06004010282a094010880c054010040c1540601420194010182a254
  | 5, 0, 0 => 0x10300c051ea808183c00055404071d81474a02060e40c05501030600504a8081807030e146e0c178146aa02060d80a3550601c0c051a28086604030554040c030c80aa02060c40a26501030602f02a8b81807168254040c030b056a021501c0c155
  | 5, 0, 1 => 0x1f0300e2d0028089607030154040c0312878a0c030682a235010300e490028081807240154040c0291c6aa02061180a095010100c0522a8300e44218794040c1680020a020381884125011040c050928081805001014040c1f8182aa3e060100c055
  | 5, 0, 2 => 0x1f030ac0602a8080c052a8494040c0d0144ca022a01c0c05503014781211a808a6040280140452030680aa02288180a125011300c050928080805000494040c1f81884a020601884505010300e0627a8089c07030154040c038149aa02260280c055
  | 5, 0, 3 => 0x11480e060aa80854070280145c60038185aa02020180a5f5010cc0c5e1e281c0c03028494040c03814baa020601cb82652d94c0e0500280818050016940459021600aa3e0601c58005010300e0009a830ae060288d47c0c038180aa0c0383c0a235
  | 5, 0, 4 => 0x10280c050aa808183f028014040c0310878a02328100c055010300e6402a8081807318554040c038008ea3e0601c0c2d501030345e00296ca604030154040c038982aa020603c0a355011880e050028081806168414a60703014c2a02198100a005
  | 5, 0, 5 => 0x11b00c050929ac180703015418072e00046a0c0381400195010300e053528081814030554040c3481894a020601cd0055010300e0533a808181a0a825404071680024a020601c0c665060680a0011a808182f0d0554c0070301446a0c260182a235
  | 5, 0, 6 => 0x3c01c0c053ba808ec07031794040c03054eaa3e060140010501180e80602a8081807031cd4040c039c800a2e061c40c2d5010280e0602a8300e2f029c1404051e02424a020601cde005010300e6e02a808c006028d54040c3681412a3e0601c0c2c5
  | 5, 0, 7 => 0x101cf405092808180707801418070312846a020601cfc0550601c0c2d3ea808185c000d54040c03800f8a023101c0c0550101c0c053da8081857028254b653039e80aa020603c34155061e40c0511a8b818060d0b540460038d80aa0c038002a235
  | 5, 0, 8 => 0x10cc0c5e42a8080e5802a114040c0301506a02060189435501031040504a808a4040301550259039600aa02062000c1550103000151aa81c88430288540453039e80aa02061a40c15501030fe0504a83008060a88d418710301446a022901c0a005
  | 5, 0, 9 => 0x30146a1211a80818711b015404074501424a021501d14055010300e8902a80910072c0154040c0d0150ea0211110861550103060060aa808c007028254040c168f000a02061442a09501030981504a80818040289940407030150ca0c038180a195
  | 5, 0, 10 => 0x4094c0e0602a808184c078554040c4701412a0206014007550000814060aa008180702a354040c0301518a81038180a1251b8305e1a02a8080e06160494040c1b0680aa024581c0c0551f0300c050828cc0e062f08d404070f80024a5b2901c0c055
  | 5, 0, 11 => 0x1030f4051e28f8c407028014040c100182aa5b060185a3c501030f20504a80818070289947c070280024a020601c0a905010cc0c5e1aa808181a0291d4040c0217800a8f0601c0a0050101400100928300e062108d418410301446a022901c0c055
  | 5, 0, 12 => 0x60192a3c11a8081807451bd414442185446a02060102a09501030e20504a80818690280146e0c038bc2aa0c288180a235010300e064a280818071b0554184c0301446a810601926055060100a0011a80924072c0154040c0392812a020601400915
  | 5, 0, 13 => 0x10300e054da8081807032694040c038548ea022210c2a255010300e9923a80818071689940433021200aa07028242423501030280602a8b8180716801404072401424a02292600c0550125c0e5802a80818074b0014f0040301446a020601884355
  | 5, 0, 14 => 0x408300c051e2808180f0d015404330397812a022901c0c2c5478300e0602a8081806160f140405048d424a020301420125010300e9500280818040785545c0c020185aa0206018789f5010300e064f2808189d028014040c03a7000a02060c00a005
  | 5, 0, 15 => 0x10180a4009280818a403015404061e05424a020601c8409501030820504a80818a30291d47c0c028f000a02051114415501030a20523a8081807508154040c0301522a3e3101c0c0552b8180a1211a8f80e0602849404040301540a812901c0c055
  | 5, 1, 0 => 0x408300e064d2808c0060d0154040c2881412a02061300a09501030b8790028080e0f1405541807030154aa020615c0c155010100c1509a8081807078554040c349e80aa02301c40c055010300c050da8300e2d0008d4b6070301540a02062000c055
  | 5, 1, 1 => 0x101c884313a8080e053384946e0c020bc0aa02061180c055010300e0055280818041b0154040c168006aaa90601c0c055540300e0616a808b20702a9d418051e02446a0206298340550103090051e280818a30282546e0c038150ea021111086055
  | 5, 1, 2 => 0x101c0c1f5828080c052d0494040c03abc0aa02061301e05501030080523a8300e7a0288d4040c0d0155ca00010280c05401030340556a808b23f2c01545c0c0381858a020601d5805501030b81a00280910072f00146e0c038d80aa020601c0aab5
  | 5, 1, 3 => 0x10147800092808187a028d54040c038d80aa0c038142200501031640602a80818060d129404570282424a3e0601c0a26501030400602a80808060f815404592c24c0aa0206014202650101c0c0558a808181a0005547c0c0301478a023001c0c155
  | 5, 1, 4 => 0x1030bc000828081879030554040c0301570a020601c0a47501110860512a8081857028014040c032dc0aa020601c0cb65030680a1211a80818365a815418074501446a02060c00c2c5012d00e062f28087e06028494040c0381566a0a2210c0a235
  | 5, 1, 5 => 0x10300e065ea8300cbc0288d40407031bc24a021501c0c6f506014001011a8081871030554040c0203c0aa022c9600a3c5010300ebb0aa80818071b0b547c0c0397800a02062e80c0550103172060aa8080c05418494048803818bca0c0381858235
  | 5, 1, 6 => 0x102888a202a808c00702801418070301422a020301518125010300e482f2808184c000554b6530301478a81060180a355010301ec20aa8098207030154040c030b06aa070305424235010300c056028080cbf02849404be038180aa0219818345e5
  | 5, 1, 7 => 0x1030ae0602a8300e0663015404040301426a020601c00c55010300e0f02a808c00403015404060a8d424a02060c40a0050101c0a260928300e480288d47c0c028006aa02060180ac45548300e4802a80818c30282546e0c038bc58a020601834425
  | 5, 1, 8 => 0x1030f20500280818042e0014040c208182aa0203818bc455010185a3c0928086641031794040c3f8180aa02060180aca5010bc340509280818071311d4040c0381992a020601c0ac85010300ec70028200e4421815404073181424a020383c50055
  | 5, 1, 9 => 0x408300e0504a8080e5e000494040c410180aace0601c0aae5010300e2c04a80818072500140407030159aa810601c5e055010cc0e063e280818cc030154040c038bc58a0c028246a235060180a1011a808180602b2d4041a0282424a02061200a355
  | 5, 1, 10 => 0x103008062528300c3c0a88d40406029d424ad10601c0c9f501031a00602a8081872030f1404530397800a023001c0c05501030a2060aa808184c03055418072210c1ca020601d9e0550103008000aa8300e05130654040c3881400a020601cde8d5
  | 5, 1, 11 => 0x10300ed602a80818051e099408060284846a81063540c0551f0300e3602a808a406028f14040c03819a8a5b299a40c055010300e0669a8081831030154040c690182aa0203854121251f0300c051aa808ec0403015418060290046a070280024235
  | 5, 1, 12 => 0x10300ed9002808180a030554040c03b600aa2e038185a1250114cd20602aaa0a607030154040c038002aa020635c0c0552c81cb00511a94c08060288d404330397800a02060685a005010140035092808d2060284940460038185aa02060191c055
  | 5, 1, 13 => 0x10300e066e2808b258028d5418060296846a020636c0c055010305e050828081807210014040c2081400a02198100c5e5010c00c05092808a205048494040c033680aa020601d76055010300e06252808ca0703179404570305424a020383c2a125
  | 5, 1, 14 => 0x1030f41a02a8081851028014180703255bea02061300a005010300806212808180f610154040c6f0180aa3e0601c0a095198100c0511a8a80e060288d4040c2f0f000a02038180add5010300a1004a80818073d12947c0c038bc0aa020a11086135
  | 5, 1, 15 => 0x10300e0621280818073d055404040282424a37038bc0a1250101c6c050928300ea602b8d40407140182aa020601c0ce250103090e102a8081805049014040c1e05412a02700180a5a501030e20616a8307e060288d4b653030146aa0c028f000235
  | 5, 2, 0 => 0x1030980602a80818072f0995020c030680aa02290c00c0550139c0e0609a80818060d0b14040c03b9800ae5038180a5f50101c0a47092808ae0500049404065b81424a020603c78155010300e05722808a6040282545c0c030b478a0c03818de235
  | 5, 2, 1 => 0x101834150928300e051308d4180702a4046a021501c0a095010300e8a0aa8f8181a028014a4070301446a023c0100c05501031460602a80818064a8f14b6530381412a020511086155010300a092d2808185103015418e90301446a027401cb0055
  | 5, 2, 2 => 0x601c0c0302a808183f028254182f0d01446a020601894ec5010300aad0828f818072e0014040c039289aa810601c0c15501030082d002808180602bad418073181446a02061700010501031d4060aa80818d203015404330201412a0c030546a235
  | 5, 2, 3 => 0x101c1e0509280916070291d46e0c1781478a02060280c0551f0300e000aa8081836028f14040c028986aa0c0d014122350103000100aa80818480d0154040c2b01400a0c030b4782351f0300e0556a8081807768014040c2f21400a02290180a355
  | 5, 2, 4 => 0x1f0300c1a02a80818043d0154043303920bca0c03014ea2350601d2a0011a8081807378254040c030f154a020601478475012200e057828081807033bd418072f00046a0206018641552d8300e2d00280818ee03015404570301424a372901c5e055
  | 5, 2, 5 => 0x10300ef402a80898060a849408442180c0aa0c03015e623501030d80602a808a4071781546e0c039e80aa02260280c155012200805002808185e000d54180702801e4a02063080c155010300ef10028300e150488d4048b0381412a020601c90155
  | 5, 2, 6 => 0x601c1e1511aa041807028014040c038b000a02038a00c055010302a091aa8081806080554040c0383deea020601dec055010300e004fa80818077a81541805000d446a0c348180a235010680a00092808a407028254040c209200aa02680180a125
  | 5, 2, 7 => 0x10301e051e28081804030b14040c03015f8a02060b47809501164b01a02a8096804030154040c03815f6a0c530680a2350101c0c057d280818073d015418300301446a0c2881412235010300e067ca8080e5c000494040c7c0180aa3e0601c0c155
  | 5, 2, 8 => 0x1019b4050928f818040280140488020180aa0203818941250601c0c05792808180f0a8d545c0c0381954a020601c0b005170300c2d1aa808f20602849404ff03815fca02060182a4052d94c0e062528080e000a849404fd038180aa81060100c055
  | 5, 2, 9 => 0x1031d40602a8081807034094040c0387c00a022c81cb01550114c08060aa8dc1830178154040c02824eaa022981c0c4a5010100c15092809b60602849404710301424a5b0601c0c2c501030f50102a96ca6060d0154040a2210c0aa2e0601c6c2d5
  | 5, 2, 10 => 0x10300c152d28081869028254040c039b82aa020601c0d055010300e06822808b2072c1094040c0396084a0c0201412235010300e0581a9ac1807030554040c021200aa0203910861d50601c6c0511aa041807030154040c0381858a02300180a3c5
  | 5, 2, 11 => 0x10300a1b04a8300e052388d4040c2e0f000a3e061580a005408300e7a02a80818a4028254040a038182aa5b2981c0c155
  | 6, 0, 0 => 0x10cc0e062c0158040c038186c05601030084921815a0e020601c0c156010320c07028018040c020185e056010317444218158040c5c91086156011108605418498b6020601834056010300e060284d8040c3001c0c056010300c584981580002038182a125010300e0602a1d8040c0381400096
  | 6, 0, 1 => 0x11108605460498b6532210c0a3c6010300e060291d8040c030680a5e60391086150908d80407030142423601030884302b018000c03814122350000818072401546e020601c0c1560101c8843378498042a03910866f6010300806028258040c03c20860561b8300e06178158040c3891086156
  | 6, 0, 2 => 0x601cb8060288d8040c2b910860560101088430284d8003e0601c0c0550118008442181580444218546a126011d81807030158040c0381412fe60103214070280180407030145a126000081805048d545c02060180a3c6010300c58028f1805090601c0a0062d808180703055818070301446df6
  | 6, 0, 3 => 0x8180602901400020381400125010308244218558180703014467760101c88432f11580444218b4781260000818061e0554040c039c80c056010cc8244219798040c038180af7601030884302b298040c8301c0c056010300e06029bd8180703014242360116418060d0158040c03818bc156
  | 6, 0, 4 => 0x10cc1807031798040c2611086156000080806028494040c030146a126010300e44860558040c0383c0c056838081807028018040c2e0180a356010300e06029f1804072210c0acd60101c88a20a8498040c8581cc6056010cc0e44219f18040c66110860560601c0c050a88d81853038180a236
  | 6, 0, 5 => 0x11d80844218159ca02038180a1260611086052008d8040c02110864a600008b2072c0154040c030142a35600008a604030154040c298180a35606110863c0a88d8040c0301478236011641807030559a20c03910869f601030a207028258040c0381400ad61b808180702801804600391086056
  | 6, 0, 6 => 0x2d808180403015a1c020601c0c056011a48843028498046003910862d6010300e06029858050d0601c0c0560016ca6070301540002060180a5a5010300c05168f18084421814242362d94cd2442181586e02060100c056011641807031098b6020601c0a00601031a444218558660c038180a236
  | 6, 0, 7 => 0x11940e44219798040c039700a0960115c88430a8498040c05110861561701c8843168498b6370601c0c056010300e052f00180002198100c0550114cd2442181580433060180a356010300ea6030159505303910860560101c0c1f028498040c030680a006000085407030154a6042210c0a236
  | 6, 0, 8 => 0x300c1a0288d4040c038180aae6010300e99028258040c038180aad6010300e4421b718040c020180a5e60103088a21e05599c020601c0c0560611086052d08d8040c039700c00601031b644218158040c0381412126010cc084421979800020601478005010300f0f218558040c03910864a6
  | 6, 0, 9 => 0x1030ae06028498040c38910862d6010300e05003c18040c038180b1062d94c8843028d5804590601c0a0060601c88434ab7d8040c038180015601031bc442181585c0c038180a2360601c0c580288d866042210c0a2361501c88430288d804072210c0add6010300e050a8258040c2981c0a096
  | 6, 0, 10 => 0x1700818071b015a0e020601d14056010cc1807028258000c038182a235011641804030158040c0383c0a156170081806028d58040c031600a356170300e06028b58040c038180a966064440e060288d8b6020601cf40560642c0e060288d800020601c0c6f5011e0180703015804e02210c0a5a6
  | 6, 0, 11 => 0x10300e06169798040c039121805600008180731815404e703910861361b8081807030b19ca072210c0a5f60000818060a8d5400020601c0a2650101c88a2028498040c03c4c86056170308843168f1818072210cde236010300e064a815800022901c0c055010322407030158040c03a700c056
  | 6, 0, 12 => 0x10300e58028258040c69110860560611086151a88d8040c030146a2360601c0c051688d80002060680a095010300e0602bc18040c038bcb0056000081806168f14040c03c5086056011e00844218158040c2210d2a3c600008182f0d015418e92210c0a236010309844218158040c2b81c0c056
  | 6, 0, 13 => 0x10300e0602aa98000c0381400235010300c05168d581844218b4782360103216070282580002060180a755010309807030558040c020180a0060601c8843018158040c2210c94ec6408081807030158040c2e1e40c056010300e0602c55804880601c0a0060000818072f00145c020601c0a096
  | 6, 0, 14 => 0x81805000d54040c222880a3c6010300e0602b8d8000c020180a235010300c1a028498040c038180b166010300f0f2181580407030141212601030b8060d015804572210c0a1260000818070a8254040c05110860560601c88a20a88d87c020601c0a0060101c0c2f02849804ff0601c0c056
  | 6, 0, 15 => 0x611086057988d8040c039700c15601030d84421815a32020601c0c05601130144421855800020601c1e1558c0081807030158002e0601c0c2d5010300e0602a118040c0381412236010300f17218158040c222882a356010300c1a028558040c2981834056012d01807030158040c2210c78aa6
  | 6, 1, 0 => 0x10300e4421be587c020601c0c056010300e06168018050a038180a126010300e3b0301580433060183405601030a607030558040c038145a096061a488430288d85c023001c0c056010300e060a84980509038180a1260113088430a84980002061440a09501032340703015804880601c0c056
  | 6, 1, 1 => 0x10309806028558040c038180a3a6010cc1807030558040c0383c92156170300e4421aa9804920601c0c056170308843168d58040c038180afe60103088430a9018b65303910864a6013f40e44218158040c030147809601030884302bf1804b402110860560101c884302be98040c030bc0a3c6
  | 6, 1, 2 => 0x10300e060291580433061040c0561b8080e06028498040c03818f40560114c0e442192985c02061c40c0560125c180703015804042210c2a1260136c884302849804712210c0a1260000818040282560e02038180a126000dc18071781560e021501c0c0560000818071b015404072210c94126
  | 6, 1, 3 => 0x10309807030158040c0391087046358300e44218558040c0381400126010300e0602b1d8b602038180a126011808843028f18040c038180a7d6010300e5c028018040c0392544156010300e0602b158040c03910870260000818070291d45c020601834056010300c580d015804530211086156
  | 6, 1, 4 => 0x10300e062c055804330211086156010300e06029298040c020180a126010300e06450158042a03910861560000818060d05541807222880a23601030085c030158040a0391086156010300e05000558b653039108615601030a607028018040c2210c2a5a601030a207030158b6022981c0c056
  | 6, 1, 5 => 0x10cc1807028018040c030680a23601032160703055804042210c0a4560103088a2028d58040c038180a5f6011048843028498000203014781250114c0e0602979804590601cb0056010300806028558040c298100c056010300e0602b7d8040703014bc126838081807031bd85c020601c0c156
  | 6, 1, 6 => 0x11640e06028498040c1501c0c0561b808a4070301586e02060180a3c601130884302849804650601c0c0560115c0e060284987c0c038180a006011380e44218158b60c2981c0c056000081857030154044c0511086056000081807078154040c8d81c0c056010308843250f18040c0301400106
  | 6, 1, 7 => 0x10300ed90301580459060fc0c056010300e060a88d818572210c0a236014741807030158b602060180a3c60111086052a84981807030bc0a236010300e0602c718040c0381932056011500e442181580433038180a5e6010300e06029dd8040c030680a2d62210c0a3c0908d80433060100c056
  | 6, 1, 8 => 0x10300c052f0f185c020601c0a006010300e58028018040c030bc0a356171800e44218b5804042210c0a5f600008181a02801404332210cbc3c6010300f1f2181580e442180c0a12600008c0070301540002061300c155010300e0602909a3c020601c0c0560601c0c050488d8040c0381890056
  | 6, 1, 9 => 0x848300e060288d8c0072210c0a2360103216070280185c02060100c0560103008062c0158184c2210c2a236010288843028558040c9081c0c05601194084421815800020601cb8005010324007030158040c03014123562d94c0844218158040c0383c92056010300e06168558a6072210c0a616
  | 6, 1, 10 => 0x11808843028d58046c2210c0a126358300e4421815800020601c0c4a501030a4070301580459060180a3c6010300e050491d8190a038180a2360101c0c05000498040c0a1108615601030d244219298040c0392544056000081807000554040c03910866661b8b81807030158040c038182a9f6
  | 6, 1, 11 => 0x101c8843029ed804071d8180a126011640e062c0158040c03b980c0562d80818690301581807530180a236010300e0602ac18000703014242353c01c8843029dd8047603910865e6010300e2f028258040c038140023601180e8442181585c0c38910862d6010280e442181580002060100c155
  | 6, 1, 12 => 0x688081807030558040c8881c0c0561b8300e060288d8040c3491086156010300e0516801950020601c0c05691808180703015818042210c2a236061c488430288d8040c020180a23601030984451055a0e0c038180a2360601c88432508d8040c9101c0c0561b808183003015818072210c5a7d6
  | 6, 1, 13 => 0x1b8081806028d5800020601c0c425010300eed030158040c03014bc85601424180702825804e70601c0c156010cc88432f2158040c020180a2d62d8300e060288d8040c2210c0a8360101c0c05090e98040c2210c94356170081807030b58040c40110861560000866070317940002030146a125
  | 6, 1, 14 => 0x408300e062c01580002061300c05501030884302a3180002060100a005010300e0602c958180703014bc2362d8081806028d58b60c038180a2d6010300e06920158040c8501c0a096010cc1807240158040c03814002661981c88432f08d88843028d4242363c0300e060288d8040c0301478006
  | 6, 1, 15 => 0x613088430288da0e020601c0a0960149c1807030158040c9301c0c056010300e0602a818040c03014bc356010300ef1030158b60c2210c5a3c6000080e0504849404332210cbc3560601c0c950288d818412210c0a236000300c051e08d4000205110861550103008445105580002061440c055
  | 6, 2, 0 => 0x101cb806028498040c038182a136010300e0602899800022b8180a125010300e06028b18040c0a11086056010300e0504ab986e020601c0a0960101c0c050917d8040c038180a9f63c01088430288d99c020601c0a0960611086951e08d8b20c038180a236014a018070301586e020601c5e056
  | 6, 2, 1 => 0x10300e052f0258ae44218142423601010884302a818040c030680a0967280818070301580407030142a1260114c0e0602849800020601c5a005010300c2f0d01585c0c02110862d60103088431e27d8040c03910869e6011641806028d58040c03818c6056014a41807030158b6020601c0a096
  | 6, 2, 2 => 0x1180e24421815a54020601c0c056010cc0e0602849818070301400236010300e06029c18040c038185e156010300e060f8158b6072210c0aa060103100442181580444218148012601110863c0a8499a2020601c0c0560000818051e025418070301446e36010300e062f0018040c2611144056
  | 6, 2, 3 => 0x10300e0f030558040c0301478126013a01807030158040c9681c0c056010300c05000d58040c2e0180a3c6010325807030158040c038182af76540300e44218b5804590601c0a0960000818073d015404e70601c0c056010300e060a8258040c0381a5605601030ae4421855804042210c2a136
  | 6, 2, 4 => 0x101c0c5802849804070301424b060101088430f8158000c030146a235010300e0602a9d80002030680a125013fc180702825800020601d1405501030a20602825805090601c0c156011800e4421855804072210c3eb060111086052d0498040c030147815601030a606028f1800020511086055
  | 6, 2, 5 => 0x1030884302ae18003e0601c0a005010300e4421ad980433060180a3c60142c0e06028498040c038bc0a0060000818050004146e0206018340562d808180703129804b403910865e60114c0e062c015800810601c0c055000081807030b14040c59110860560103214070305585c02038180a126
  | 7, 0, 0 => 0x10300e4421814bee000111086051e049804530391086052f380818042210c0a15701030a6042210c0ae020601c884302b7dc04072210c0a5e093c1c040c03910866f71700818072210c2ae020601c884302929c040c02110860509396c045303910860570103098072210c0ae020601c884302b1dcb60203910860509380818072210c0a7d7
  | 7, 0, 1 => 0x10300e442185446e028e8300e4421815cb6020611086051e380818072210c0b1c7010cc0e4421814bce020601c8843029ddc043306010884302b808182a03910860570119418072210c0ae022b81c884302849c00020601c0c0504b16c185303910860570000818572210c0ac00010300e4921815800020601c0c2f02b008190b0391086157
  | 7, 0, 2 => 0x10300e442181560e000391086050908d80037010300e0602b000040c02110861560041c040c038180ac00010300e4421929800000101c0c0509280818072210c2a9f7848300e442181446e2e01030084421815c0002064280e0602b00818072210c5a1570103088430297878e0001424180703015800023001c884302b000040c2611086156
  | 7, 0, 3 => 0x139c18072210c2ae02060108843028b5cb60c03910860511b800040c038180a5e61700818072210c5ae00010cc0e4421979800022210c0a35093344040c03910861570103222072210c0aea8010300e4421815e46020601c884302b80818042210c0a237838300e442181446e002d8081807030158040c9101c884302b96c040c3491086057
  | 7, 0, 4 => 0x101c884302848bee020601c884302a7dc05270601c884302b80819260391086057010300e442181540e020611086052f0d5c18072210d2a0511b8001844218147823600008b20c038180ac0001030984421815818072210c0a5e11b96c040c2210c0a3572d8300e44218145ae780601c88430288dc040c2210c0a5e42b8000002060180a3c5
  | 7, 0, 5 => 0x10308843028f024e02064b00e4421815c0000010300c051aa809ce0c03910860579500818072210c0ae021981c884302849c040c03910861f02b800000c038180a2356880818072210c0ae00010300e06028019ca020601c884302b8080e44218142a1270114c0e442181424e02948300e4421815c040c03910861509b80004572210c0a126
  | 7, 0, 6 => 0x818072e0180ac020391086050908de0e020601c88430ab80818072210c0a13701030c0072210c0ae000101c88430a84980000010300e0504a808660c2210c0a3c70142c0e442181424e5b010300e4421929c5c020391086050938080e442181424b07000308843028d446c02848300e4421855c040c2210c0a3c0ab80818532210c0a3c7
  | 7, 0, 7 => 0x601c88430285446e0c2981c88430288dc00020611086052030300e442181446777000081844218f02ac020601c8843029bdc18072210c0a1211b80818072210cbc157011d818072210c0ae0203910860516849c00020601c0c050ab000040c2981c0c0561700818442181478e00010300e06028498b6020601c88430ab8300e442181446df7
  | 7, 0, 8 => 0x8700818072210c0ae020601c884302985c005b2981c884302b000040c2210c0a5a6010308843028b478e330601c88430288ddca020391086050938081844218142a35700008a6042210c0ac020614c8843028d5c040c2210c0a3c11b808660c03910865e70000808442181424c020611086051a849c040c0391086053e380004330601c0c056
  | 7, 0, 9 => 0x11e018072210c0ae020615c884302849c040c0391086058838b818072210c0a23700000040c038182aa00010321607030158040c0211086052f38005c020601c0c056000081807031600ac00010cc084421815804330611086051ab8080e442187c0a1270000854072210c0ac000000818060d0154b60206010884302b8081807222880a157
  | 7, 0, 10 => 0x601c8843028b446e00000081807028014000206110862d1e300818570391086057010300e44218b4bce000103088430a8d5800020601c0c0516b00818072210d2a057000300e442185446c00010300e060288d85c020611086051ab8b818072210c0a2d7010300e44218152ce0c8881c88430288dc190b03910860511b800040c03910866f6
  | 7, 0, 11 => 0x10cc18072210c2ae020614c0e4421855c5c023001c884302b80818072210c2a127014240e442181424e02064680e4421815c002e0601c884316b009680c03910860570003008442181446c020601c884302aa9c040c2210c0a2d1ab808184c039108615700000040c020180aa020601c884302c55c00020601c88a20ab0081844218146a237
  | 7, 0, 12 => 0x40c03910860522b808660c20910860571700818712210c0af070101c884302849e0e021501c884302b808184c2210c0a157
  | 8, 0, 0 => 0x818442181478c020601c884302979cb6020601c884302bc1c040c0391086057000080e442181424c02848300e4421815c000206010884302b00818072210c0a2d7010300e442181446e00010300e44218558040c8581c884302b8b8040c0391086057010cc18072210c0ae020601c884302855c040c2981c884302b80818072210c0a127
  | 8, 0, 1 => 0x10308843028d58000c03910860511b00000020601c0c055
  | 9, 0, 0 => 0x40c0391086056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03ffc01f87f83beffeff71df9c0fadb95c3fd50bc0491007e00000fadb95c000003fffffff800000f05246a3c000003eb6e5701d500
  | 0, 1 => 0xffffffffc77ef43eb6e57700abde01242a1f8ab7bff491a8ffe000efbffbfc38818fc1491a8fe00001040040238818fff491a8801fff
  | 0, 2 => 0xef9242a1c7018c7fb6f5781d521f05246a3c02af7c1491a8fe0abdf05246a3c0000000b6e57001fff0fadb95dfffffc00b6e00001500
  | 0, 3 => 0xfadb95c3fffffc1491a88ff542f07fffffc0550841b6f578e3f9c002db80038d50b80ffe00701f80f05246a2000003c1491a8fe2000
  | 0, 4 => 0xf8000003faaf7c1491a8fe2aff0fadb95c07fffc00b6e570e354200000001ffffffc1491a8fe0000002db95dff8003c1fffa8f01fbd
  | 0, 5 => 0xefbffbfc000003fffffff8ff5420fadb95c0000003eb6e5701d500002db800005403ff491a8fe000010400403c77e73ff491a8f1c000
  | 0, 6 => 0xffffffffc77e73beffeff01d5000fc003fe07807c00000000e3fffffffffffffd50b80ffea8701f9cf07ffea3f8ffffc0fff00701f80
  | 0, 7 => 0xf03ffc01f87e03fffffff81d5000f8003fc07807800b6e000e1540efbffbfdc77ffc00b6e57001f9cf07ffc03f87f87c1491a8f00a9c
  | 0, 8 => 0x38810bc149100fe206300000000002af734fc4f2619e18aab8eb354566503eb6e570ff500f03ffc01f855003f000a881e000
  | 0, 9 => 0xfadb95c3fd58fff491a8ffeabd0fadb95c070003c1fffa8fe1ffdffd246a3ff00003eb6e570fe000fd7f57ebc67af7beffeff71d500
  | 0, 10 => 0xf03ffd5df87fffc0fff00001500002db800387f83ff491a8ffe01fffd246a2000003ff491a8f1c000f07ffc03f8ff8c00b6e000e1500
  | 0, 11 => 0x2db95c0000003e000000fe0001000040038818bbeffeff7fffdeffffffffff80003e0005701e002fffffffffffe73be490a871c000
  | 0, 12 => 0xfadb95c077e703eb6e570ff55fffffffffff8003beffeff71dfffefbff95dc77e03ff491a881c00000000000007fffff491a88fe000
  | 0, 13 => 0xfadb95c385503ffffffff1df9c102dbc00385583c0fff577e1fe0ffffffffc000004100100fe2afff03ffc01f80003beffe57701f80
  | 0, 14 => 0x1ff8003fffffff8ff5420f8003fc070073c0491000e00000fadb95c075403beffeff7ff542f03ffc0038550000000000e2063
  | 0, 15 => 0xf07ffc03f8ff83beffeff71df8000000001c02af7c1ffffff01fff002db95c007f83beffeff71c000e03ff801f87f03ff491a8ffffff
  | 1, 0 => 0x10400403fffffc00b6e570e3fff000000003800000000000000063002db95c387fffc1fff00fe1fe0ffffffffc70003c1fffa8fe1fe0
  | 1, 1 => 0xfffffffe07000041b6f008e35630fadb95c00540000b6e570e1542ffd246a3ff810bbeffeff701f80efbffbfdc77e03ffffffffff500
  | 1, 2 => 0xffffffffc77e703e000000000000fadb95dffffffc1491a8f00a9ce0124001c00003fffffff8000000f80015c0700003eb6e5771df9c
  | 1, 3 => 0xf05246a2000003c1491a8f1eabff03ffc01f85403beffeff0ff542104006a23881fc3eb6e5701c0001fedbd5e3fd58fc049100700000
  | 1, 4 => 0x106dbd5e38ffffbeffeff7fffff106dbd5e000003c149100fe2000f03ffc01f8ff8bebebbedf15bbdefbffbfdc7fe7c00b6e577fffff
  | 1, 5 => 0xefbffbfdc7000041001008000000fadb95c000003beffeff01c0001040040238810bc1491a8ffffffffffffffc75403fffffff8fe000
  | 1, 6 => 0xe03ff95dc07e73c1491a8f00000e03ff800005403fffffff80000010400402388003c0fff007e1ffd002db95c007e7000b6e57001542
  | 1, 7 => 0xe03ff801c07f83ff491a8ffe063f05246a3c02bff80ffe007e1fe0ffffffffc77e73c1ffffffe1ffff0124401f82a803f000ff81e002
  | 1, 8 => 0xfadb8003fd503be490a87fffff104004020000843e000a801c000f0124401f80183c0fff00701fa0ffd246a3ff80003f000ff81e002
  | 1, 9 => 0xefbffbfc075403fffffff8e2063002db95dc07fffc0fff007e1fff0fc003fe0700703e0000001e000f05246a3f8abfc41001008e0060
  | 1, 10 => 0xf03ffc01f8ff8fbeffeff71dfbdf03ffc01c000003eb6e570ff5400fadb95c3fd403c1fffa8fe1fe0ffffffffc02af7c0fff577e1ffc
  | 1, 11 => 0x3fd50bc0fff007e1ffd002db95c00550bc1491a8f00aa0f03ffd5df87f8b80ffe57701fffef9242a1ff8003beffeff71df80
  | 1, 12 => 0xffd246a3ffaaf7beffeff000000fffffffe007ffc41001008e3fff00000001c77e703eb6e570fd540e03ff801c05403ff491ffffe002
  | 1, 13 => 0xfadb95c3fd58fc0fff007e1fe3efbffbfdc77e7000b6e000e00000fc003fe078073c0fffa87e1ffcf0124401f87f83fffffffffe000
  | 1, 14 => 0xe01242a1c02a73beffeff71dfbdefbffbfdc75403bfffefff1df9d002db801f87f8000000007e2affefbffbfdfffe703e0000001c000
  | 1, 15 => 0xffd246a3ff818c41001008e2000ffd246a3ff80003f000ff81e0001040040238abfc00b6e5701fffff05246a3c07fffc1fff57fe3fff
  | 2, 0 => 0xfffffffff87f83fefff577fdfe00fadb95c3f80003eb6e570fffff104004023f81fc3eb6e570ff540e03ff801c0000041001008e2042
  | 2, 1 => 0xfd7f57ebc67863fffffffffffe2fffffffffffff3ebebbedd15994ffbffd5dffff8bfefffff7fdffcfffffea3ffff8334fc4f2619fff
  | 2, 2 => 0xcd3f13c9867af43eb6e570fd5400000015c00007f35fc4fae19e1dcd3f13c987f87ffefffff7ffffef03ffc01fffffc01000a880001d
  | 2, 3 => 0xcd3f13c9c67af7fffffffffdffcfffffea3f87f80000000001e01fffbffffc000003fefff007fffe0fffffffffffe73fffffffffffde
  | 2, 4 => 0xffffffffffff8bfefff570000000040000200800fbe490a8000000ffffffffffff83fe491007fe000ffbffffdf87f83fefffa87fdfe0
  | 2, 5 => 0xff9246a1ff0003fefff577e1fe0efbffaa1c77e03ffffffffff542fffffea2000003fffffffffffde
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe3ffc01ff7f83b8ff8fc77df9cffe4980dffd50bf8920007fd500fffffffe20abfffffffff882affee248001df5403b89200077d500
  | 0, 1 => 0xee3fe7f3df7ef7ff9260308204211db7bfc20ab7bff920007ff500ee3fe3f0002a73f8920007fd50011c01c0e20818fff92000082000
  | 0, 2 => 0xee249c0fdf558fb892100f7d521001b67f2002af7f8ff9fcffdfbd00000000000000006dfff800affee248001df5403b89200077d500
  | 0, 3 => 0xfffffffffffffc006d9fcf7dfbd0000180c000108476d8fc082a9cffe4980dffd50bb8ff80077df8011db7ffe20abffff920007ff500
  | 0, 4 => 0xffffe7f3fffef4476dfff882aff01db7ffe00abffff926037ff54200000001df5403f8920007fd500001b7fffdf7fffb8ff9fcf7dfbd
  | 0, 5 => 0xee3fe3f0002a73fffffffffffffffe4980c20810bff926037ff542fe249801ff5503ff920007ff50011c01c0fffd58fb89200077d500
  | 0, 6 => 0xffffffffffffffb8ff8fc77df9c01c003fe00807c0000000000000ffe4980dffd50bb8ff8fc77df9cfffffffffffffff8fff007fdfe0
  | 0, 7 => 0xfe3fe001ff7e03fffffffffffff01c003fc00807bf8926007fd540ee3fffffdf7ffc006d8fc000a9cfe3ffc03ff7f84006d9fc800abd
  | 0, 8 => 0x11c0180c20810bff92703fff563001b67f2002af730fc0f0659e18aa38e3314d6653ff920007ff500fe249801ff55000700000002000
  | 0, 9 => 0xffe49c0fffd58fff920007ff500ee248001df5403f8ffffcffdffdffe48001ffd403ff926037ff542cc3f67f3967af7b89200077d500
  | 0, 10 => 0xfe3fffffff7ffff8fff007fdfe0fe3ffc01ff7f83ff920007ff500ffe48000208003ff920007ff500fffffc0fffff8ff8920007fd500
  | 0, 11 => 0x1b7ffe002bffff920007ff50011c01c0c20818bffffeff7fffdefffffffffffffc0700003002002ffffe3f1fffe73b89200077d500
  | 0, 12 => 0xee3fe3f1df7e73ff926037ff542ffe4980dffd50bb8ff8fc77df9cee3fe001df7e03ff920007ff50000000000000003ff920007ff500
  | 0, 13 => 0xffe4980dffd50bb8ff8fc77df9cfe249c01ff5583f8fffffffdffffffffffe20abfc4700703882063fe3ffc01ff7f83b8ff80077df80
  | 0, 14 => 0x1df5403ff926037ff542000003f0000073f8920007fd500ffe48001ffd403ff926037ff542fe3ffc01ff7f800000000000000
  | 0, 15 => 0xfffffc01ffff83b8ff80077df8000000000000000006dfff800aff001b7ffe002bffb8ff8fc77df9cfe3ff801ff7f03ff920007ff500
  | 1, 0 => 0x11c01c0fffd58c006dfff800afffe248001ff54000000703800063fe3fffffff7ffffffff03ffffe3fffffffffffffff8ffffcffdffd
  | 1, 1 => 0xffffffffffffffff92703fff563ee248001df5403f8926037fd542ffe4980dffd50bb8ff8fc77df9cee3fe3f1df7e73ff920007ff500
  | 1, 2 => 0xffffe3f1fffe73ff92000082000ffe4980dffd508006d8fc000a9cee248001df5403ffff8fc082a9c00000000000003b89200077d500
  | 1, 3 => 0x1b67f2002af4006d9fc800abdfe248001ff5403ffffeff7fffde11c01ffe2081ffff926037ff542ffe49c0fffd58ff8920007fd500
  | 1, 4 => 0x11db7ffe20abffb8ff8fc77df9c11db7ffe20abffff920007ff500fffffc0dffff8aa8ef9fcd35bbdee3fe3f1df7e70006dffff7dfff
  | 1, 5 => 0xee248001df54004700703882063ee248000000003b8ff8fc77df9c11c0180c208108006d9fcf7dfbdfffffffffffffffffffffffffff
  | 1, 6 => 0xee3fe3f1df7e70006d9fc800abdee3fe001df7e03ff9260308204211c01c0e20818ff8ffffcffdffd001b7ffe002bfc0000603000042
  | 1, 7 => 0xee3ffc01df7f83ff920007ff500001b7ffe002bffb8ff80077df80ee3fe7f3df7ef7f8fffffffdffffe3fe401ff7e8007000ff80201f
  | 1, 8 => 0xffe49801ffd503b89200077d500000004020000840000000000000fe249c01ff5583b8ff90077dfa0ffe48001ffd4000700003002002
  | 1, 9 => 0xee248001df5403fffffff882aff001b7ffe002bfff8fff007fdfe001c003fe00807c0700000002000001b67f2002af44700703882063
  | 1, 10 => 0xfe3ffc01ff7f83b8ff8fc77df9cfe3ffc01ff7f83ff926007ff540ffe4980dffd50bf8fff007fdfe0fffffffe20abfff8ffffc7fdffc
  | 1, 11 => 0x1df5403f8fff007fdfe0001b7ffe002bfc006d9fc800abdfe3ffc0dff7f8bb8ffffff7dfffffe48001ffd403b8ff8fc77df9c
  | 1, 12 => 0xffffe7f3fffef7ffffeff082adefffffffe20abfc470070388206300000001df5403ff926037ff542ee248001df5403ff920037ff502
  | 1, 13 => 0xffe4980dffd50bf8fff03ffdfe3fffffbfdffff7bf8926007fd54001c003f0008073f8ffffc7fdffcfe248001ff5403ffff8fc7fff9c
  | 1, 14 => 0x1b63f0002a73b8ff9fcf7dfbdee3fe3f1df7e73b8ff8fcf7df9dfe249801ff55000000000000000ffffe3f1fffe73b89200077d500
  | 1, 15 => 0xffe49c0fffd58c4700000082000ffe48001ffd40007000ff80201f11db7ffe20abfc006dfff800aff001b67f2002af7fffffffffffff
  | 2, 0 => 0xfffffffffffffff8fff007fdfe0ffe48001ffd403ff926037ff54211c01c0e20818fff926037ff542ee3fe001df7e004700703882063
  | 2, 1 => 0xcc3f03c1967863ffffffffffffffffffff1fffff2a8ef9fcd35bbdfffffc0dffff8bf8ffffc7fdffcfffffc01ffff8330fc0f0659e18
  | 2, 2 => 0xcc3f67f3967af7f8926007fd540000003fe00007f30fc0fce59e1dcc3f03c1967863fffffff7ffffefe3ffc01ff7f8000000fc80001d
  | 2, 3 => 0xcc3f03c1967863ffffffffffffffffffc01ffff800000000000000fe3ffff0202bf3fffff007fffe0fffffffffffffffffffffffffff
  | 2, 4 => 0xfffffc0dffff8bfffff03082ae201c0000e00800fb892000000000ffffffffffffffff920007ff500fe3ffff1ff7ff3f8fff007fdfe0
  | 2, 5 => 0xfe248001ff5403fffff037fffe2ee3fe001df7e03ffffffffffffffffffc0020ab83ffffeff7fffde
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 302 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 302 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 302 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 302 then wireAt i else 0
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
  | 5 => 171
  | 6 => 343
  | 7 => 237
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x640ac7b163ccb5535b58ef8c5ab15a9a59feba1655a92d3c534e025451b52b2b5140043350f9105150d632754daef6384da97b864b459c0f4ad8aa8f481bbfba43314243410cc25b4072f9a83fe8157b3e8095ef3de268a83d4104743b683e9b3aed936338cc772338a299bf35085e473315276331896d1b30a4e23a307e74602e3a12442c58d1882c299a662bca76292bac0dfa2b482a102811fd2f26f9891a2676da9d256e048323960de72240e95821d3c90b21cacdc61e7de1a31e19fdb918fe4bc218b5ac4817f2f1b5179e0aed14a9c4ed121336b5103c089e0f0c541c0d64493109ca0db909b979fd08a2bd8e055fb59603ce98ec02c1068a01b067e8
  | 5, 1 => 0xbf96c930bf9299aabf2eb5c0bf157770beb094dabd251043bcebd982bba68685b9c2efd6b98ad4cbb8614e0ab7ce2528b2835572aef8b75fad8de13bab40ddecab2ef68faab59547a9699b56a707b395a6c35fdca64bc199a60bb184a4fe4587a449656e9d489dac9b3844b59998407a98edd67a985ff8c1980c48b0975424249606b87695f648818e0f735e89a4b95489782bef895ee4a089048c2588c93f3787f8280c87cd321887ccd33383b77f3d81a3fb8d80e41b2880d8ebec80914bea806088077f4d67557e8b77d17d8258157c01e9ff7bb32bdd74776714731bb25871873b7c70596d656d9454826983b6e868ebb6ee68764ec867109b2765b336d8
  | 5, 2 => 0xff18711efebd069bfe2a2368fdcbb0cffd077362facc79aefaaaa712f70298caf53fa10bf51e0075f1749478f06b6a04ef9c67f2ef012d6eedfd5fedec5d5755ebc64488e94fd047e88d3e35e7efd41ee4a59b4ee2d5ee75de49bcf8ddf6544cdd9e624adc5dfa0ad8e45d2fd7d3140dd758d898d637a1afd5c7dfb8d4a1bad2d474a945d3be9d20d2e4af8ed1ccab28d0da6dcdcf4eca4bcd7e4dbfca3db615c7ee39b3c7e3bf99c0f72831
  | 6, 0 => 0x1f0363ba1e274edf1cef07261b62e0a11b0a25251a81704b1995db1f1995096e1955839a18fc4ac618e348b818917f941797edbf1783d36c17744cf8174b436a1746a36f173b76b316cb576f165408be15eebda8156289c7154546da1355020d12f061ee12660b74121efe8811f61ac011ea49e2119abe88112a40c3108f73d2108dfb001080d782103c089e101984b40e1bc7b70e073a540dd9288a0db727de0db0d3410d223ba40c5be1980bdb6b5308f1596608c0717607fe25ca07fd324207eef28307b4557e0784074c072c37f006e534f1060d2a130573298d0567fa5105205a4f039ed4340302d21d02be7c8f018b4e1c00f0291200e61c05002afec6
  | 6, 1 => 0x46d5cc5c4605f03d451e73074421a80f43bdc42543b78a88439b4013433fa33f422295904192594c417ae7e73efcc9ff3e51fe3b3e075cca3d6fdc7d3cf05c6f3c71c0f03c5d338d3bb34e653a2e1e563956138c3917791838d7c3e638a299bf353adac635085e4734715073342a2f4234173658340c055d340384923385f826321cefa031cbb61431be316230ac5a2530817f0f2f4532052f44a3ac2ef51c0f2e9e1f372e4122ab2df8a9bb2cc99eaa2cbb6e0f2c2e79a02baf016a2b694f542b526e412ae868082a9abfe929ae6dab2675e9362608ac4422e4e374224a0e322240e95821b9d61d20ffcf5a20d3d932201159621fc7531a1f4d2adf1f21d40d
  | 6, 2 => 0x7603a2dd73746c407291a95671b03900715da1146fda5b756eb29c216e7a0c1f6d1c4c9a6d19a2926d175cc66c7da07b6c5d560369904ec9693b83b467d726ad67be3c876772b2866764cee465cca1a365033ab064e5f09364cef6346459d16f640ac7b163fc363362d8cb5d62b93254628562b1622d70af61c7aebf6185b90f60c01070607e0a8e603fdd455fafa1015f1dbb385ed778485e5b00a55e5377f15e4de8975e13206c5c6222725c24a47f5ac6b0145a56ee1d5773bdf3570685515487d76a54869aee53ddd8b052552df25214eb31520d5c2451b52b2b517449f950042a014fb672424efc5add4eccc47a4e6058c64de2ac0c4c7d48184b0b2c6f
  | 6, 3 => 0xab05e902aade6832a9e718a4a8251c4ca776cf26a7132ca2a6eaaadba6cff7bda43604e3a3a74f86a30cf008a2dae39ea2a90c1e9f8b0b829d718b829d44baad9d29e44a9c82001a9b1a9d6d99fc4d6d97bbf1099575e2c79508b3e094f760ae94da185a9415f05891efadb89118537990dfc3778f653fac8e4888628da83c688cb0f9de8b34a47b8a7a9db88a23f3df89a3748f892494d7885da751874ba7eb84ad754a82f61bf582771924822985a581d04d8b81837290811877d2810cbbf680c0b7fd7fe0e1ff7f5b88137edd58257dc439aa7d937e807d7d2cbe7c886ef97c6b304c7b95d6db7b91a72f7a58232079e743ee79836004796125a878e7cc14
  | 6, 4 => 0xe76bfd94e5014064e31c951ee17ef874e179b5aee130061adfe7fdf1df4068ffdc9890c5d9c044d1d69761b5d6443990d5881eb6d3ce8f10d33554e3d2b65212d23889ebd1ae5e38cdab5ae8cd25dcf5cb7fdd83cb7e6bccc9603588c85246a6c7c050a8c6fc3dc5c6efaa1ec59bd0c0c502080dc4c73bebc24a490cc1c23c2ac19cda02c0c5fa01bff74d00bf15bff2bddc73e8bd5b8588bbfe35a1ba423870b8be36e1b849d690b6187b80b5a0a8acb588955cb533f09fb38b389fb2c920a9b2b7d949b23f27e3b14c152eb0e7dfedb0e5e823b0b8a8cbb07f7edeb059848eb03b1c5fafd73875af16b136aec22bfbaca10b94ac304f58ac226bb6ac1a32e3
  | 6, 5 => 0xffc96202fac99626f96fb184f9067579f7aac0bdf61649e1f5708184f56cf991f4e87bcaf22362e7f04ac175eebd9111ee12c54dedf0fac1ed7ac553ec75e128ebeebd53eb3f1035e993c1a4e98baec6e899d616e85bc3b8e807cc6d
  | 7, 0 => 0x2fda20902f1086872e7627092d6782ad2cf45da32cc99eaa2c9d909e2b180f5425b2886d2563fe19241a19e72290b61e20bd10b41fe30b431e5873bd1e586d1a1e3b22fd1dbf2e791db36f6a1daf03d91d0c61251ce606691c91f0b51c7f660e1c1160c61ae5543519ce3c5219b15e6819728323196926bf194d07b418b98c201877a317167ebc1d159b56a61579d6e914e281d5147be17a140ddc3213b478a212374acd11f546a611c9fc59100a04a90feca8e60ecd7e060db6ae630db3a33c0a4a180909d69a71093db68008b257fc08a31ba208692cc307852a5a07540f0806d33f740626d8910253480f020c3b2301c0cf2f00f26ece002afec60024e540
  | 7, 1 => 0x652bc2fb64bb1a68644d15206438425e61279f2a5e4f53365cfc81f05cc71c915ab5abb1592b668a57c4634857854950575dd37856c7b294563d6c9d563a363753c6b36c509f8ca34fd352fa4f85907a4f1c75a54def43ed4cae6cf64c8d80f44b8b4c2a4b550f7149c137dd4905654b48f3469d47e56217479295b946d9577146514a8f461afaa94541e848452bb7f644aae8624422c4e743cfd02243a4ce574279c74140a0da55408d44064038e3474026c499400015073fd89f2f3e22f7d83d4e78a53bcc4b8e3b9517d937c1829f375d2beb3746e7ae35db239333513a60333c7658326fbc0131c49cd931c32ec3315f0dca30bf5dbd30b17a1b30a94148
  | 7, 2 => 0xa2bb5a21a05bcc139de491ff9c31e4e49c26fc249bea8a5f9bca85189b384ec699d4553f984600d196f519d996ae0ced96795847956af0e495546bd09492ddb29479d44293b35b3e9315773b8c8c40a78c0b847c8b9a7c8c8b3625d889995133895dd9a18861fe1387263362861a5c818614c0f085b3ccb1857f37778458706783b31a7d83490ab082cb3e9f825d39578077f7197df614bb7db3707d7db0481d7ac3e10879ff8fe979fc07f678ba6f2e75e0497975a3370774cad6bb739f2b397278be2072141cea71e3fb216f36b6b86ef5db166c96dad26bfb0bf96bee9c076b4091ec6a75398c6a3b1a8d69904ec96722ad0067108e526608c41365fc46bb
  | 7, 3 => 0xfee73185fe73a571fd76da79f8037aa5f46969daec663512ec01c0ebebffa542ebf3dd49e899d616e50d18f3e2a22ed1dcf66048dabcacbbd916e5cfd6443990d44580a7d271ba71d175aa0ed14e23decdef810bca94fea2c9ad816cc98e47ffc972257ac82a4e78c51c98aac18ac36bc182a07dc0425ccabebd2cbbbd66d24bb8b93da7b7f96484b158ad0fb14a7c74b0bd8805abff088baa1ba8b3a87a7848a77550a7a6d91c97a6cff7bda3dc3944a31fb0d5
  | 8, 0 => 0xf92dd199c708d5a6c0a94172b749d50ab158ad0fa0e187958ff96af68f8b65ae8302b3d677cbd18269904ec95d017f514dcf06ac44efaef6448b58423ef2c9303d084ce72b694f5417a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4544020200434852000045485200004048520000320122020010012202000081220200210122020030485200d825402303000181220200430852000021501200000281220200214c020000450852000020012202000508520000350852000021412200003548520000214c12000003812202002140e200002150c200d8254023020050085200002150d2000021500200002140220000058852000000000001
  | 1 => 0x4350c203005210d202000500a203004241220200320022030000006102005010d203000008510000404c820300430c820300501092030020012203000010c1000015402202003200e20300501092020040500202000001210000000000020042402203003500a2030053101202002000220300000000030000002100000000e10000000000000053101203002540220300304c820300400802020000002103
  | 2 => 0x304c0202000280e202000540e202004040e203005048520000434c82030032002202005010d202000000210200254022020030480202000080e20300434022030002812203002540e202002000e20200304c8202003040e2020020402203000000a102004340a20200000c11000040402202004341220200304c0203000280e2030000100100002540e203005310920300038122030052101202000080a202
  | 3 => 0x8010200000c0102000010010300000c91030000101103000010d102000010c1030000012103000008010300000c1103000000e103000010910200204122030005412203000080e202004348020300520c120200000121020030402202004340e2030040080203004040a203002040e20300404122030040500203000000e102000080a20300008122030040480203004240e203003040a2020030412202
  | 4 => 0x10010200000c0103000010d103000010910300000c11020000081102000010c10200000c8102000008110300000c81030000101102000000a103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3030a0309070005020507020506080706000201060505050202040003020100
  | 5, 1 => 0x1107000a0500100805030501020001050f000706050500030e02010d02020c0b
  | 5, 2 => 0x51700000717101600000c151002080001081400000813001203030908000005
  | 5, 3 => 0x50807100c0c0201190c0a0705180700160800100c0e0a08000e070305080510
  | 5, 4 => 0x11d001e1d001c0c10000c0c080310011b010c080e1001001a10030700031001
  | 5, 5 => 0x1f01050005000002071008
  | 6, 0 => 0x191b003534333231302f2e23012d2c032b1b2a29281027262524232202022120
  | 6, 1 => 0x2145262244433805044241400c3f3e3d3c0238322f3b383a39383832382d3736
  | 6, 2 => 0x33014d00340526011b23254c380228282e4b4a38492848383847462d1d33112d
  | 6, 3 => 0x540708263353382e513227021950444a523338385132383850383238392f4f4e
  | 6, 4 => 0x593851322b52293858001b502e26250503584557283338382d382a25560c4555
  | 6, 5 => 0x2608224360383f3d2e2a5f565e2d54023613385d5c31000938382e5b26455a20
  | 6, 6 => 0x655f5e3635082731640c0938352b383829052559382d38635838270a62436138
  | 6, 7 => 0x276a38330064512535692668333838250127670f56382d225743663f3d2d2538
  | 6, 8 => 0x6d5f4500382738383805276c6b2e3845383f0c45084a38450933650825003838
  | 6, 9 => 0xa2d38733801254a07087225455702712738017001050c120f0c6f2533286e38
  | 6, 10 => 0x383838252512380845450d0c093826380b051038253338
  | 7, 0 => 0x7f662d7f6e787857257e207d287c4c267b7a797877762e66752d252574662025
  | 7, 1 => 0x8283254c2d3875784c6e2520808377288266816e764c2d8080757b572d575778
  | 7, 2 => 0x2566756e78774c25388225578566662d666e288484252e25287d845766252525
  | 7, 3 => 0x8120206633262877287b277f7f7a252d87868420202580202e752d57854c6e6e
  | 7, 4 => 0x758182827a89886e20252628885777668075876e28254a788678382d5785257c
  | 7, 5 => 0x7f89257d2e8b2777258825252557886e7584384557666677867c28278a4c2725
  | 7, 6 => 0x6e2525252e4c82572526806e25847889252525257c4c252577848a872525257f
  | 7, 7 => 0x2538252625272584252525258a
  | 8, 0 => 0x2d252d2d252d282825282d2d282d2d2d282825
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 46 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 46 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 688 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 696 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336))))) (range_split (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416))) (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512)))) (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))) (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 608 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 198 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 198 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192))))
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

def target (x : Fin 6 → Bool) : Bool := (12250449970393513984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [10, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126439__k10_aux

theorem PEqualNP.Outside.V_meta_126439__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250449970393513984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250449970393513984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126439__k10_aux.upper, PEqualNP.Outside.V_meta_126439__k10_aux.lower⟩
