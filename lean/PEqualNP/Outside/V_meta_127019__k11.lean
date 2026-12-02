import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

-- RunD engine adapted from V_meta_126460__k10 and V_meta_126403__k10 by foudress, Apache-2.0.
namespace PEqualNP.Outside.V_meta_127019__k11_aux

theorem engine_credit_foudress_V_meta_126460_k10_Apache2 : True := trivial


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


def rootCheck (dm T : Nat) (pairs : List (Nat × Nat)) (pool : List Nat)
    (S : Nat → Nat → List Nat) (htAt idxH : Nat → Nat → Nat)
    (count : Nat → Nat) (ori : List Nat → List Nat)
    (cutHitH : Nat → Nat → List Nat → Bool) (seed s : Nat) (ws : List Nat) : Bool :=
  decide (s + 1 < ws.length) || !(coversP pairs s ws) || scr dm T s pool ws ||
    (let zs := ori ws
     let h := hk seed zs
     cutHitH s h zs || foundH S count htAt idxH s h zs)

theorem lower_dag {dm T k : Nat} {roots : List Nat}
    {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH}
    (hd : dm &&& mask256 = dm)
    (hnc : isConstB dm T = false)
    (hnodup : (roots.map (· &&& dm)).Nodup)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd)
    (hm : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (ho : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hdag : ∀ s ≤ k - 1, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true)
    (hroot : ∀ s < k, ((roots.map (· &&& dm)).sublists.all
      (rootCheck dm (T &&& dm) pairs pool S htAt idxH N ori cutHitH seed s)) = true) :
    Lower dm roots T k := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst dm T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run hd hnc' hr ha
  let full := roots.map (· &&& dm)
  let zs := full.filter (fun x => decide (x ∈ ws))
  have hzsub : zs.Sublist full := List.filter_sublist
  have hp : ws.Perm zs := by
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnodup)).2 ?_
    intro x
    simp only [zs, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  have h := Run.perm hp hrun
  have hc := List.all_eq_true.1 (hroot s (by omega)) _ (List.mem_sublists.2 hzsub)
  have hl := run_len h
  simp only [rootCheck, show ¬ (s + 1 < zs.length) by omega, decide_false, Bool.false_or,
    coversP_ok hd pairs hpairs h, Bool.not_true, scr_no pool h, Bool.or_eq_true] at hc
  rcases hc with hcut' | hfound
  · exact hcut hcut' (ho h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd hr1 hr2 hm hSD hpairs ho hcut hdag s (by omega) _ hfound.1.1 (Run.perm hfound.2 (ho h))

theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

def stateWires {α : Type} (read : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, ids => read (fld ids width 0) :: stateWires read width n (ids >>> width)

theorem stateWires_map {α β : Type} (f : α → β) (g : Nat → α)
    (h : Nat → β) (heq : ∀ i, h i = f (g i)) (width n ids : Nat) :
    stateWires h width n ids = (stateWires g width n ids).map f := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp only [stateWires, heq, List.map_cons, ih]

def dom_60 : Nat := 0x4040404
def goal_60 : Nat := 0x4000004
def roots_60 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_60
def pairsG : List (Nat × Nat) := [(18, 26), (10, 26), (10, 2), (18, 2)]
def r1sG : List Nat := [0x12, 0xa, 0xa, 0x12]
def r2sG : List Nat := [0x1a, 0x1a, 0x2, 0x2]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xa0a0a020202, 0x121212020202]
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd852e6085f69bf650047d3ce
  | 3, 0 => 0xd852e608c784a06d5f69bf65
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000100010000200020000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 27 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_60.map (· &&& dom_60)).sublists.all
  (rootCheck dom_60 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_60 roots_60 goal_60 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 4 := S_60.noCircuit

def dom_63 : Nat := 0x404040400000000
def goal_63 : Nat := 0x400000400000000
def roots_63 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_63
def pairsG : List (Nat × Nat) := [(50, 58), (42, 58), (42, 34), (50, 34)]
def r1sG : List Nat := [0x32, 0x2a, 0x2a, 0x32]
def r2sG : List Nat := [0x3a, 0x3a, 0x22, 0x22]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2a2a2a222222, 0x323232222222]
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9d9761e32467c0261b3272d3
  | 3, 0 => 0x9d9761e32467c0261159174e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000000100010000000000002000200000000000040400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_63.map (· &&& dom_63)).sublists.all
  (rootCheck dom_63 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 4 := S_63.noCircuit

def dom_64 : Nat := 0x404040404040404
def goal_64 : Nat := 0x400000404000004
def roots_64 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_64
def pairsG : List (Nat × Nat) := [(18, 26), (50, 58), (10, 26), (42, 58), (10, 2), (18, 2), (42, 34), (50, 34), (18, 58), (10, 58), (10, 34), (18, 34), (50, 26), (42, 26), (42, 2), (50, 2)]
def r1sG : List Nat := [0x12, 0x32, 0xa, 0x2a, 0xa, 0x12, 0x2a, 0x32, 0x12, 0xa, 0xa, 0x12, 0x32, 0x2a, 0x2a, 0x32]
def r2sG : List Nat := [0x1a, 0x3a, 0x1a, 0x3a, 0x2, 0x2, 0x22, 0x22, 0x3a, 0x3a, 0x22, 0x22, 0x1a, 0x1a, 0x2, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a020202, 0x121212020202, 0x2a2a2a020202]
def goalM : Nat := goal_64 &&& dom_64
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x61c7e897
  | 3, 0 => 0x451286980c4ed1b3
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000808000100010001000100002000200020002000040400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99a3665c99a3665c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x4f409547
  | 3, 0 => 0x4f409547364b6a63
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_64 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_64 == dom_64) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_64 goalM u ys) : RunD dom_64 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_64 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_64.map (· &&& dom_64)).sublists.all
  (rootCheck dom_64 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_64 roots_64 goal_64 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_64

theorem low_64 : Lower dom_64 roots_64 goal_64 4 := S_64.noCircuit

def dom_93 : Nat := 0x505050505050505
def goal_93 : Nat := 0x501000505010005
def roots_93 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_93 : Lower dom_93 roots_93 goal_93 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 16, 18)] (by decide +kernel) (by decide +kernel) low_64

def dom_114 : Nat := 0x5050505
def goal_114 : Nat := 0x5010005
def roots_114 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404, 16, 18)] (by decide +kernel) (by decide +kernel) low_60

def dom_117 : Nat := 0x505050500000000
def goal_117 : Nat := 0x501000500000000
def roots_117 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_117 : Lower dom_117 roots_117 goal_117 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040400000000, 48, 50)] (by decide +kernel) (by decide +kernel) low_63

def dom_202 : Nat := 0x202020202020202
def goal_202 : Nat := 0x202000202000000
def roots_202 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_202
def pairsG : List (Nat × Nat) := [(1, 33), (41, 57), (9, 25), (17, 25), (17, 49), (41, 33), (1, 25), (9, 57), (17, 57), (1, 49), (41, 49), (9, 33), (17, 33), (41, 25), (1, 57), (9, 49)]
def r1sG : List Nat := [0x1, 0x29, 0x9, 0x11, 0x11, 0x29, 0x1, 0x9, 0x11, 0x1, 0x29, 0x9, 0x11, 0x29, 0x1, 0x9]
def r2sG : List Nat := [0x21, 0x39, 0x19, 0x19, 0x31, 0x21, 0x19, 0x39, 0x39, 0x31, 0x31, 0x21, 0x21, 0x19, 0x39, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929212121]
def goalM : Nat := goal_202 &&& dom_202
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9d5d613c2f7e6ed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000020200000202000080008000800080002000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x24221118aca65359
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdfb3e7de61ce9e31
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_202 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_202 goalM u ys) : RunD dom_202 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_202 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_202.map (· &&& dom_202)).sublists.all
  (rootCheck dom_202 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_202 roots_202 goal_202 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_202

theorem low_202 : Lower dom_202 roots_202 goal_202 4 := S_202.noCircuit

def dom_232 : Nat := 0xa0a0a0a0a0a0a0a
def goal_232 : Nat := 0xa0a00020a080000
def roots_232 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_232 : Lower dom_232 roots_232 goal_232 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 17, 19)] (by decide +kernel) (by decide +kernel) low_202

def dom_242 : Nat := 0xa000a000a000a
def goal_242 : Nat := 0xa000200080000
def roots_242 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_242
def pairsG : List (Nat × Nat) := [(17, 19), (1, 33), (3, 19), (35, 51), (17, 49), (35, 33), (3, 51), (1, 19), (17, 51), (1, 49), (3, 33), (35, 19), (17, 33), (35, 49), (1, 51), (3, 49)]
def r1sG : List Nat := [0x11, 0x1, 0x3, 0x23, 0x11, 0x23, 0x3, 0x1, 0x11, 0x1, 0x3, 0x23, 0x11, 0x23, 0x1, 0x3]
def r2sG : List Nat := [0x13, 0x21, 0x13, 0x33, 0x31, 0x21, 0x33, 0x13, 0x33, 0x31, 0x21, 0x13, 0x21, 0x31, 0x33, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323212121]
def goalM : Nat := goal_242 &&& dom_242
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f7fd5fb4f34c37f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000a0000000a000080008000800082000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28281111ac6c5393
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf77aebdd49cdb632
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_242 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_242 goalM u ys) : RunD dom_242 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_242 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_242.map (· &&& dom_242)).sublists.all
  (rootCheck dom_242 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_242 roots_242 goal_242 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_242

theorem low_242 : Lower dom_242 roots_242 goal_242 4 := S_242.noCircuit

def dom_289 : Nat := 0x303030303030303
def goal_289 : Nat := 0x303000303010001
def roots_289 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_289 : Lower dom_289 roots_289 goal_289 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 0, 1)] (by decide +kernel) (by decide +kernel) low_202

def dom_305 : Nat := 0x30300000303
def goal_305 : Nat := 0x300000001
def roots_305 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_305
def pairsG : List (Nat × Nat) := [(1, 33), (1, 0), (41, 33), (8, 0), (40, 32), (1, 32), (9, 33), (40, 33), (8, 32), (9, 0), (41, 32), (40, 0), (8, 33), (9, 32), (41, 0)]
def r1sG : List Nat := [0x1, 0x1, 0x29, 0x8, 0x28, 0x1, 0x9, 0x28, 0x8, 0x9, 0x29, 0x28, 0x8, 0x9, 0x29]
def r2sG : List Nat := [0x21, 0x0, 0x21, 0x0, 0x20, 0x20, 0x21, 0x21, 0x20, 0x0, 0x20, 0x0, 0x21, 0x20, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x10101000000, 0x80808000000, 0x90909000000]
def goalM : Nat := goal_305 &&& dom_305
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x30300000000c0000000c020200000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x13253fee6667
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7d400010c5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 42 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 3 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 0 = true)
def wireS (i : Nat) := if i < 3 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 3
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_305 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_305 goalM u ys) : RunD dom_305 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_305 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_305.map (· &&& dom_305)).sublists.all
  (rootCheck dom_305 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_305 roots_305 goal_305 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_305

theorem low_305 : Lower dom_305 roots_305 goal_305 4 := S_305.noCircuit

def dom_313 : Nat := 0x3030303
def goal_313 : Nat := 0x3010001
def roots_313 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_313
def pairsG : List (Nat × Nat) := [(9, 25), (17, 25), (8, 24), (1, 0), (17, 16), (8, 0), (8, 25), (1, 25), (9, 24), (17, 24), (8, 16), (1, 16), (17, 0), (9, 0), (1, 24), (9, 16)]
def r1sG : List Nat := [0x9, 0x11, 0x8, 0x1, 0x11, 0x8, 0x8, 0x1, 0x9, 0x11, 0x8, 0x1, 0x11, 0x9, 0x1, 0x9]
def r2sG : List Nat := [0x19, 0x19, 0x18, 0x0, 0x10, 0x0, 0x19, 0x19, 0x18, 0x18, 0x10, 0x10, 0x0, 0x0, 0x18, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x10101000000, 0x80808000000, 0x90909000000]
def goalM : Nat := goal_313 &&& dom_313
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3c0299e3d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00030003008080809010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1212a565fb9b0464
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd743c700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 26 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_313 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_313 goalM u ys) : RunD dom_313 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_313 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_313.map (· &&& dom_313)).sublists.all
  (rootCheck dom_313 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_313 roots_313 goal_313 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_313

theorem low_313 : Lower dom_313 roots_313 goal_313 4 := S_313.noCircuit

def dom_316 : Nat := 0x303030303030303
def goal_316 : Nat := 0x303000303010001
def roots_316 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_316
def pairsG : List (Nat × Nat) := [(1, 33), (41, 57), (9, 25), (17, 25), (8, 24), (40, 56), (17, 49), (1, 0), (17, 16), (41, 33), (8, 0), (40, 32), (8, 25), (40, 57), (8, 56), (1, 25), (9, 57), (17, 57), (1, 49), (41, 49), (1, 32), (9, 33), (9, 24), (17, 33), (17, 24), (41, 25), (8, 16), (40, 48), (40, 24), (40, 33), (1, 16), (41, 56), (17, 48), (8, 32), (17, 0), (9, 0), (41, 32), (40, 0), (8, 57), (1, 57), (40, 49), (1, 24), (8, 48), (40, 25), (9, 56), (17, 56), (8, 33), (1, 48), (9, 49), (17, 32), (9, 32), (41, 48), (40, 16), (9, 16), (41, 24), (41, 0), (8, 49), (1, 56), (9, 48), (41, 16)]
def r1sG : List Nat := [0x1, 0x29, 0x9, 0x11, 0x8, 0x28, 0x11, 0x1, 0x11, 0x29, 0x8, 0x28, 0x8, 0x28, 0x8, 0x1, 0x9, 0x11, 0x1, 0x29, 0x1, 0x9, 0x9, 0x11, 0x11, 0x29, 0x8, 0x28, 0x28, 0x28, 0x1, 0x29, 0x11, 0x8, 0x11, 0x9, 0x29, 0x28, 0x8, 0x1, 0x28, 0x1, 0x8, 0x28, 0x9, 0x11, 0x8, 0x1, 0x9, 0x11, 0x9, 0x29, 0x28, 0x9, 0x29, 0x29, 0x8, 0x1, 0x9, 0x29]
def r2sG : List Nat := [0x21, 0x39, 0x19, 0x19, 0x18, 0x38, 0x31, 0x0, 0x10, 0x21, 0x0, 0x20, 0x19, 0x39, 0x38, 0x19, 0x39, 0x39, 0x31, 0x31, 0x20, 0x21, 0x18, 0x21, 0x18, 0x19, 0x10, 0x30, 0x18, 0x21, 0x10, 0x38, 0x30, 0x20, 0x0, 0x0, 0x20, 0x0, 0x39, 0x39, 0x31, 0x18, 0x30, 0x19, 0x38, 0x38, 0x21, 0x30, 0x31, 0x20, 0x20, 0x30, 0x10, 0x10, 0x18, 0x0, 0x31, 0x38, 0x30, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x80808000000, 0x90909000000]
def goalM : Nat := goal_316 &&& dom_316
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0a8eabe37ae7a6f
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x8c84ad14
  | 5, 0 => 0x8d14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c0c000c0303030300000000c0c00000c0c00030003000300030080808080808080803000300030003
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdfd5d7abe697e368d80930ba082a22002200501820148dfd5d7abe697e36eefb29dc3ff83cf202a285419681c9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x74fffd3bbfffa7f70ff5d3a8bf6a63f79bfc1df4ff17e2403ac09343f03e10149c022afb24fdbfc53f6cbc0fc1
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 6 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 0 = true)
def wireS (i : Nat) := if i < 6 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 6
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 3 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 3 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfda35008e5c35109bea61f73bc812ecca7f82d979f1f72ba4b3af45d3aad8827
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc086
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_202 roots_202 4 s ws hint
  | 1 => checkCutEntry dom_289 roots_289 5 s ws hint
  | 2 => checkCutEntry dom_305 roots_305 4 s ws hint
  | 3 => checkCutEntry dom_313 roots_313 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_316 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_202 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_289 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_313 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_316 goalM u ys) : RunD dom_316 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_316 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def RootG (s : Nat) := ((roots_316.map (· &&& dom_316)).sublists.all
  (rootCheck dom_316 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_316 roots_316 goal_316 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_316

theorem low_316 : Lower dom_316 roots_316 goal_316 6 := S_316.noCircuit

def dom_372 : Nat := 0xc0c0c0c0c0c0c0c
def goal_372 : Nat := 0xc0800040c080004
def roots_372 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_372 : Lower dom_372 roots_372 goal_372 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_64

def dom_380 : Nat := 0xc000c
def goal_380 : Nat := 0x80004
def roots_380 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_380
def pairsG : List (Nat × Nat) := [(18, 19), (3, 19), (3, 2), (18, 2)]
def r1sG : List Nat := [0x12, 0x3, 0x3, 0x12]
def r2sG : List Nat := [0x13, 0x13, 0x2, 0x2]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303020202, 0x121212020202]
def goalM : Nat := goal_380 &&& dom_380
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf6c0351f7d5b48bf1a3a5c73
  | 3, 0 => 0xf6c0351f1a3a5c7307d64e88
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe220b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000080008400040000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 20 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_380 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_380 == dom_380) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_380 goalM u ys) : RunD dom_380 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_380 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_380.map (· &&& dom_380)).sublists.all
  (rootCheck dom_380 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_380 roots_380 goal_380 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_380

theorem low_380 : Lower dom_380 roots_380 goal_380 4 := S_380.noCircuit

def dom_383 : Nat := 0xc000c00000000
def goal_383 : Nat := 0x8000400000000
def roots_383 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_383
def pairsG : List (Nat × Nat) := [(50, 51), (35, 51), (50, 34), (35, 34)]
def r1sG : List Nat := [0x32, 0x23, 0x32, 0x23]
def r2sG : List Nat := [0x33, 0x33, 0x22, 0x22]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x232323222222, 0x323232222222]
def goalM : Nat := goal_383 &&& dom_383
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xadfb4a010c86c458068a8c99
  | 3, 0 => 0xadfb4a01131150f1068a8c99
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000800080000000040004000000000000c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_383 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_383 == dom_383) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_383 goalM u ys) : RunD dom_383 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_383 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_383.map (· &&& dom_383)).sublists.all
  (rootCheck dom_383 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_383 roots_383 goal_383 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_383

theorem low_383 : Lower dom_383 roots_383 goal_383 4 := S_383.noCircuit

def dom_384 : Nat := 0xc000c000c000c
def goal_384 : Nat := 0x8000400080004
def roots_384 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_384
def pairsG : List (Nat × Nat) := [(18, 19), (50, 51), (3, 19), (35, 51), (3, 2), (18, 2), (50, 34), (35, 34), (3, 51), (18, 51), (35, 19), (50, 19), (18, 34), (3, 34), (35, 2), (50, 2)]
def r1sG : List Nat := [0x12, 0x32, 0x3, 0x23, 0x3, 0x12, 0x32, 0x23, 0x3, 0x12, 0x23, 0x32, 0x12, 0x3, 0x23, 0x32]
def r2sG : List Nat := [0x13, 0x33, 0x13, 0x33, 0x2, 0x2, 0x22, 0x22, 0x33, 0x33, 0x13, 0x13, 0x22, 0x22, 0x2, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0x121212020202, 0x232323020202]
def goalM : Nat := goal_384 &&& dom_384
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaa71cd2d
  | 3, 0 => 0x17604b04041b64f9
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c0000800080008000840004000400040000c0000000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9a63659c9a63659c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf0f0f0ff0f0f0f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x4f7b891d
  | 3, 0 => 0xc40555c94f7b891d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_380 roots_380 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_384 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_380 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_384 == dom_384) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_384 goalM u ys) : RunD dom_384 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_384 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_384.map (· &&& dom_384)).sublists.all
  (rootCheck dom_384 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_384 roots_384 goal_384 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_384

theorem low_384 : Lower dom_384 roots_384 goal_384 4 := S_384.noCircuit

def dom_395 : Nat := 0xc0c0c0c
def goal_395 : Nat := 0xc080004
def roots_395 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_395 : Lower dom_395 roots_395 goal_395 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_60

def dom_397 : Nat := 0xc0c0c0c00000000
def goal_397 : Nat := 0xc08000400000000
def roots_397 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_397 : Lower dom_397 roots_397 goal_397 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080800000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_63

def dom_452 : Nat := 0xf0000000f
def goal_452 : Nat := 0x700000005
def roots_452 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_452
def pairsG : List (Nat × Nat) := [(1, 33), (1, 0), (3, 2), (35, 33), (35, 34), (3, 33), (1, 32), (1, 2), (3, 34), (35, 32), (35, 2), (3, 0), (1, 34), (3, 32), (35, 0)]
def r1sG : List Nat := [0x1, 0x1, 0x3, 0x23, 0x23, 0x3, 0x1, 0x1, 0x3, 0x23, 0x23, 0x3, 0x1, 0x3, 0x23]
def r2sG : List Nat := [0x21, 0x0, 0x2, 0x21, 0x22, 0x21, 0x20, 0x2, 0x22, 0x20, 0x2, 0x0, 0x22, 0x20, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x232323000000]
def goalM : Nat := goal_452 &&& dom_452
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000c0000000ca0000000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1186379e7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcde4aca0029
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 36 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 3 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 0 = true)
def wireS (i : Nat) := if i < 3 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 3
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_452 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_452 goalM u ys) : RunD dom_452 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_452 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_452.map (· &&& dom_452)).sublists.all
  (rootCheck dom_452 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_452 roots_452 goal_452 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_452

theorem low_452 : Lower dom_452 roots_452 goal_452 4 := S_452.noCircuit

def dom_458 : Nat := 0xf0000
def goal_458 : Nat := 0x90000
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_458
def pairsG : List (Nat × Nat) := [(18, 19), (17, 19), (17, 16), (18, 16)]
def r1sG : List Nat := [0x12, 0x11, 0x11, 0x12]
def r2sG : List Nat := [0x13, 0x13, 0x10, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x111111101010, 0x121212101010]
def goalM : Nat := goal_458 &&& dom_458
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7e8f1726418a14ca23781c5c
  | 3, 0 => 0x7e8f17266c43245e23781c5c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000a00005000030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 20 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 4 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 0 = true)
def wireS (i : Nat) := if i < 4 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 4
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 2 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 2 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_458 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_458 == dom_458) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_458 goalM u ys) : RunD dom_458 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_458 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_458.map (· &&& dom_458)).sublists.all
  (rootCheck dom_458 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_458 roots_458 goal_458 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_458

theorem low_458 : Lower dom_458 roots_458 goal_458 4 := S_458.noCircuit

def dom_459 : Nat := 0xf0000000f0000
def goal_459 : Nat := 0xb000000090000
def roots_459 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_459 : Lower dom_459 roots_459 goal_459 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000000000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_458

def dom_462 : Nat := 0xf000f000f000f
def goal_462 : Nat := 0xb000700090005
def roots_462 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_462 : Lower dom_462 roots_462 goal_462 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_459

def dom_465 : Nat := 0xf000f
def goal_465 : Nat := 0x90005
def roots_465 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_465 : Lower dom_465 roots_465 goal_465 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c, 16, 18)] (by decide +kernel) (by decide +kernel) low_380

def dom_468 : Nat := 0xf000f00000000
def goal_468 : Nat := 0xb000700000000
def roots_468 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_468 : Lower dom_468 roots_468 goal_468 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_383

def dom_469 : Nat := 0xf000f000f000f
def goal_469 : Nat := 0xb000700090005
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_469
def pairsG : List (Nat × Nat) := [(18, 19), (17, 19), (1, 33), (50, 51), (3, 19), (35, 51), (17, 49), (1, 0), (3, 2), (18, 2), (35, 33), (50, 34), (17, 16), (35, 34), (18, 16), (50, 48), (3, 51), (1, 19), (17, 51), (18, 51), (1, 49), (3, 33), (35, 19), (50, 19), (1, 32), (17, 33), (1, 2), (1, 16), (18, 48), (18, 34), (17, 48), (3, 34), (35, 49), (50, 49), (17, 0), (35, 32), (18, 0), (50, 32), (35, 2), (3, 0), (50, 2), (50, 16), (1, 51), (1, 34), (1, 48), (3, 49), (18, 49), (18, 32), (17, 32), (50, 33), (3, 32), (17, 2), (35, 48), (3, 16), (50, 0), (35, 0), (18, 33), (17, 34), (3, 48), (35, 16)]
def r1sG : List Nat := [0x12, 0x11, 0x1, 0x32, 0x3, 0x23, 0x11, 0x1, 0x3, 0x12, 0x23, 0x32, 0x11, 0x23, 0x12, 0x32, 0x3, 0x1, 0x11, 0x12, 0x1, 0x3, 0x23, 0x32, 0x1, 0x11, 0x1, 0x1, 0x12, 0x12, 0x11, 0x3, 0x23, 0x32, 0x11, 0x23, 0x12, 0x32, 0x23, 0x3, 0x32, 0x32, 0x1, 0x1, 0x1, 0x3, 0x12, 0x12, 0x11, 0x32, 0x3, 0x11, 0x23, 0x3, 0x32, 0x23, 0x12, 0x11, 0x3, 0x23]
def r2sG : List Nat := [0x13, 0x13, 0x21, 0x33, 0x13, 0x33, 0x31, 0x0, 0x2, 0x2, 0x21, 0x22, 0x10, 0x22, 0x10, 0x30, 0x33, 0x13, 0x33, 0x33, 0x31, 0x21, 0x13, 0x13, 0x20, 0x21, 0x2, 0x10, 0x30, 0x22, 0x30, 0x22, 0x31, 0x31, 0x0, 0x20, 0x0, 0x20, 0x2, 0x0, 0x2, 0x10, 0x33, 0x22, 0x30, 0x31, 0x31, 0x20, 0x20, 0x21, 0x20, 0x2, 0x30, 0x10, 0x0, 0x0, 0x21, 0x22, 0x30, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x111111000000]
def goalM : Nat := goal_469 &&& dom_469
def NN : Nat → Nat
  | 2 => 1
  | 3 => 17
  | 4 => 278
  | 5 => 427
  | 6 => 97
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3a255577
  | 3, 0 => 0xf5992d87dff72223aead4524a9449e52a2e7158b8f7a61e683756862815c82717028680669f7f4e3568372f44139d8fd2e2c93052aa18cc4291bda840a3e42ac044e0e8d
  | 4, 0 => 0x365a1c1a355552703541168b350cab83350472b433b95a5d32a994a231b6104a314d6137301425b02e554afe2e5311b02e4d18c82e2eba8f2d2d61452ad22e2929097a54289dc16d27c8025d2778110227537f0b26c8984b251cdde62474a5621f2db8731ebf551f1e3b19951e09c1f61aabd2541a65264a17ba734617b00b5b14afd607144e498d13407f491205230311ccd18b11ae6fcf11528294112490a510784d451056ebf50e9753700e85a9010d1127e20b6f48c40b459d4d0b2809a10a6524ac09cdb6a509b2d28309826b3e0963dd0d0961459308c544d90812b227067151f005d540fa04ca80da04586bff030544070303bccc02e2036a01b52960
  | 4, 1 => 0x730002c071357f7f6fb508a06ec1ce036eb129876e8acc7b6d9651676b763a8d6aa31cec6a595b1a69ffb85d692d5cfe68fbd9446853a0c067954d4565c0ea4a65489f5e645e15ed64459425642fa594629e507d60a49f535f934f1b5f3e05505f13d0535aeae6cf595e801058b6478c5736568855dbdc5d53affeaa5300f74952dd7e88528328f2524870c351c4633350ef3f8850ecdbf94fbce7234de948644c25a02b4ba312584b542c674ab81b714a504d4e49b43c584950a5a5491003ab4767fdd946fb546746a13cd645f7754e45268ecc44d3e6fc44b54c094356b39142b27ae44223ff7a416b76d53dd6da633ab2f41a3a51211c3a16e324384eb8f7
  | 4, 2 => 0xad8812caad480d2dac0e754bab8a6d77a9eba878a984471ea86e114da7f0ac4ba7d2c287a741a4eaa5f43453a5b0ec84a562ebe9a366c0bda326be57a3026736a2c1c53ca265791e9c643c759b00f5ff99613e3f983bd00a968ee56c94fa09fe94cfc22193e2f80a92adae3a918649bc9142364d9125cbfe910194538eb35b248df2de228dd0f19e8dace6558d871a058d856f438aa40b8c8a6b2049887cd3c3882a3ae58807d067869b45578691764285236ae584afaa4483fdba7a8295f89f821f4afc80ca92e5805644687d33aa9b7cebdd477c9b2dc27c45c2237a8788a8795d8b8777a3246f772c5eb776f41d0e751f56ca741c66f8737653d27318162f
  | 4, 3 => 0xed6bf552ec8ed3deec000b5eea8e294ae6a0c09ae3e29ae5e04337d3df47b0e1de34197fde2d4aa2d87ec93cd7036766d5e46ecad5831766d3d10ffdd2584214d0a5de9fd0003a55cebab74dce8306eacde75464cd738736cd52970cccc2e712cc2074f6caedb6f2cad76003ca8da015ca22901fc9e86f64c5e58a6cc5c2ec2fc5824a35c57d7475c4c1a490c47f6e5ec2993347c2681ca5c24693c2bf24c16ebee5adb6be96b4adbe4065febe1040d9bd3c86e5bc21aec5bc18f893b99ca002b9819e57b7f1da00b7e2dd37b6defe1eb682c6d6b678b3ecb63f237cb3a595f4b381e972b2fd5d70b1e7f63eb089d339b05921d8afa0f8bbae6c74e1ad9f2db1
  | 4, 4 => 0xffda03e4ff77b833fe45803afae32d7dfaba79f9fa37078df9c3ec5ff8c2a4c0f80fa47cf613b80af5cf7045f483d332f4156af9f3c97e19f37ff419f3666398f2651bf9f1b21bb5f03caab0ef71e77eeece82efedcaa3d6
  | 5, 0 => 0x2136159120ec09db20cd48e1209c83ea20663e6b205be1f01fd6acb61f9e99441dc04d801d3590f61d29f7eb1c6e89a61c643fef1b4279041b36b9981b17f89e1a05de4619fe592919aa8ab518d939ae186ee2df16dee19816ad6212160747cf15bd67d41547c30113a8557f139d1b8c12705c5f110e1328110a40511080ca6a104fbe3e0fe547db0fbd3ba00f7ceb510f2a0dd30eb30fe20e27d0e60ccedab70cc59cb60c61ee430c5b1cc90beb04350bb7fa480b2809a10acb37f10ab08a610a6fe8670a07eb5d09c758d8085ffdf40855871b06e719e1067151f0062771f504ca80da046daf2a04125fa00369d01102c9f56f00c9f5f80089911a0020dfb0
  | 5, 1 => 0x4ef2245d4ee3eddd4e4ee3c54e3ffb534dc586a04d72e71b4c337cc94b671e1c4ac056814a504d4e47f15afe47c8ff9c47454bec46a8e1584600a8d445a5aee045696cea4524b63a44f67d1644825901437ac0e6429e89fd416b76d541107ce1404b58913ecacb843eb18a913ddc35b33dda00283d9af0ed3bb626923b61fb7b3ab2f41a3945cc763903092b385401ca3824afe537e5a0aa373d682635cc13b634e2350a34b09a77348c435631de17f131b9c0d0318817e33089630f301d92502f4b89a82f2ce4c72e5311b02e440a492e2eba8f2bd282d42ad412cc29553fcd28ee00e1288eba062819c8d725f8a5dd241dd6472368236322031ded21758165
  | 5, 2 => 0x750e38b8727d993b722305a771d8bdd070ff77557000dec36f58a63f6ef425966c6db5646bb195e96b5c80a669a355fc69352977692694586680790f665fea6e659b8e17643add4e62c90b916289a2616285ac7361383bdc6022f0485f84b5225f3e05505f0c8ce35e426eb15e3941c25ddd54875d4480455cd05c305be1fa4e5b2225635affedf45865a1e157b2db9457575ffc574cc84f570ae5465659d8e2564b80b055941e7455430814554176a45523914e5514c2bd549d841a547a45c953b8219f5378fe2a53200a8c5310b6c5525ab89f51b1b52e51a20fb9515552cd50ef3f8850add6154fedf7e94fcef0b94f9015fa4f6cd55d4f52c2de4f3695ad
  | 5, 3 => 0x9d6315409cd102099bf50f6f9bb46d759b5792c59b119b349a777a1e9a7047fc9a2fb7b4994c7ce2983bd00a979fbf14977c4b3c976dfe4b97058c7996a4b1739684eb7395dcddba9556e4ae94fa09fe94cd3c8e94ac8ee894aa595d946becee946b4a2294310c3e93e2f80a93972c9f9386265a92824741919da5499142364d90cf9b3090bd5862905187628fb979498f942d138f84bf588f628efe8ef2cfcc8e9bc0518e0e64278e0dc15b8d14e8ba8a62448a89dedcd08759bc4485ddecf88514637e8438b01a83ca96b3836d926882e4ee0d822244cd80bb9183801c20157e40e23d7a74d6977863cdea77bc63107769ac3c775d001c76cd5ba475b62f06
  | 5, 4 => 0xc416da72c2c1f4dbc2500651c20ec18bc1d02774c030c60dc027b284c00e8863bfdf271ebf8ad4b3bf36ee9abd4dcff5bd0ca498bc9cac43bc3fda93bbb138c4bb7c8dffbb3bfb7aba593820b9ca29bdb98987c3b9819e57b959fb96b95605a8b71f844fb6e75c00b6e42d0db68f6e6fb63f237cb5fe8182b5f54381b4de72b3b4201f38b414d97ab3e0312cb3d43780b32bfefcb2457698b21497cdb089d339b049313fb03ff33eafa0f8bbae2ae0e9ae27b931ad76aeb9ad2f7146acf6233eacd1cc1dabc8d743ab9ea246aa8373c0a9eba878a85b421da541197fa4ecda8da4d2448ba232eb4ba1339b28a0a62f7ba08546069f68507b9e9958d19e4f3526
  | 5, 5 => 0xedcb29ededcaa3d6ed5544a8ecaa67b1ea4023acea3bd132e9200568e8e3c66fe81ca887e76da126e6f5176ee6648648e491a246e48ad369e3e29ae5e3718402e2952a4ee2863da8e2675844e1b850e3e1733a86e15a9414e06dc9fddfc65b87df6fb3c4dedc5203de2d4aa2dde116dedce5803fdb33e5d2da104136d94ec765d935e00cd8106498d6807fc0d57ca0a7d507a5b6d47cf8fed2a47eb2d23c1ab4d20378f4d1ed5f85d1b31688d0d20239cfd39a9bcf925116cf20ca92ceaa3398ceaa1cefcc86883bcc15f8a9cb1f2d57cad54d5cca747972ca746339ca0a2faac9cc2ab5c99886d8c8f35edcc8d09416c800de81c628ff74c5e85d7ac5df4773
  | 5, 6 => 0xffdf921dff7229fcfe72aedffe711d6ffe6c623afd688321fd57d6bffce3f3cbfc61d2d8fc4dab01fc405d90fc01deb1fbd05bb2fae15bf9fa29ffa4f9e380a8f9dd7ce0f9b71fd4f914a135f8c2a4c0f8bd5e9cf8bbcd2cf82a4a16f70afa5af69f299bf69acc33f68b0d4df67a5edef64a770ef5f2ff34f52c0bb6f47b7e3ef4282c9df3effd4cf3cc76ddf37ff419f314235af155aa17f09959f9f01cd617ef5c5166eed555abee67d4ac
  | 6, 0 => 0x9c3a6681983bd00a97fb2e1097f1f00f95dcddba919da5499129212b8b559d7781a6b237818bc7f7816d06fd7c8394677b492970788198017190d9a15e6bb8f05d686e0d5ce01bac5c480d935ae0b2af59d686f1598abaa157b2db94564b80b0541fb235515552cd4fe937dc4f7909b54d4a25cd4c5e319b4b5405dd4a33e79947c8ff9c46a8e15844f67d1644864eef448259014213af59416b76d53f412cd33bb6269239540c8a2e5ade292a6be8d129c5ac2a27fd5562272162c8236823631fd8e2411fd6acb61f979d7b1d78ca63193a14b416dee1981695019d147fef4812860f9d1040b6d70e5af9670ddb712f09277e36082cefc902e8b66902c9f56f
  | 6, 1 => 0xfe9f69c0f1b9e82ef033eb2fe06f5b6de06dc9fdde3d0a1edda4fc05dbda296ed5eca9dad57ca0a7d0d20239cff8645bcea7143fcc3cd03acb2380d3c68e4ed4c5df4773c3998ea4c329607dc00e8863bde43e61ba593820b226600aabc8d743a79123efa5c47456a32e8ad0a2e4aad5a20b34f1a1339b28a0cf98809e9958d19e7bf3cf
  | 7, 0 => 0xa20b34f12e5ade2929c5ac2a23682363
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x14192
  | 3, 0 => 0xc0e501b96698dcb3506e5420384a041f472a4dca904680c92372cd39c24060e1a032771ca8300e541554014fa2b326a0a083
  | 3, 1 => 0xe56203
  | 4, 0 => 0xed099994b8c50144f909ca04db0998e4ed36133484cd7994b952133496e59844e9710144e9899944dae55a04b880a024e8fdca0484bd0194dae548d496e50044
  | 4, 1 => 0xe5090084daad019484e50014e70900849f09cb34f4e59a9496e57a04dacd58c4fb090084b9057a04db01ca04daf59aa4b908d8249f09ca0484d10084dae59ab4
  | 4, 2 => 0xdb714144f1090084b94e1334e908d884c57d0144a909cb34e8cca084e8e50144db1e11a4e880a0849b0998b4e97212e4dacd5994e509ca04e709ca0496e59af4
  | 4, 3 => 0x72cd4844db41cab4b90dca04b9559a94b9490144c480a044db750144010dca03f5090094b8d90144f480a084f109ca04bf710144db1a1204e909c9b4e8e59944
  | 4, 4 => 0xdb0900c4ece59a94cf72133472cd7a94e971b944e9714944db710114c4bd0144e9090054b9096204db09ca04f1090194b880a04440509084c4cca044f0f9ca04
  | 4, 5 => 0x72cd4a54f12dcb34f5090054eae59ab4db090194b8f17a04b90999c49b099834f12dca04db1dcab4ed710144ed899944b8bd0144c4cd7944da80a054e9099854
  | 4, 6 => 0xe909cab49d09ca04b8a10144b8e501245e80a08400e50123e9095884db2dca0472cca044daf90194665040447280a044b8950144f571ea04a4cca08440504044
  | 4, 7 => 0xe8e55a04e5710144ece59944db2d019472cd7944e77101449acca04484e51204b8cd4144efb5ca94eccca084f105ca0466bca08472bd0144db29ca0484890084
  | 4, 8 => 0xdb25ca04f0e59a949b099a249acd794499097a04f5090074db05ca04b8f50044e8e59ab4a50998540172128384802844db2d9994db161204e309ca04cd09ca04
  | 4, 9 => 0xed099854f71a1204db6d0144b9098204dae54a04e98a1204b7098a04db25cb34db710154eb09ca04a509986484bd0054f1710144db790144e970d944f4e55a04
  | 4, 10 => 0xe91a1334db359a94e91a1204da80c854db0900f4db71014487090084b9098a04dafdca04dae59a94db710134ed71eb34db890144db360b34e98a1334df710144
  | 4, 11 => 0x84e5002484c50084b9099a1484e58204e9090084f0e5994484e50174a4e59ab48480402472ad0044b9555a04b9090a0484804004dacd4994f0e50144db190144
  | 4, 12 => 0xf50900848480c974ece55a0472bd5a04b9099a74db721244dae5014484cd8884db09009484e58a0484e59b04da80a08486e59a04e909ca04ed728b3472cd5844
  | 4, 13 => 0xe909999484809084db350144dae500d4dacca0c49b099824b8890144e9090194c5090044db1e11d4ece59ab4db41ca9472cd7ab49acd5844e9715944e8f9ca04
  | 4, 14 => 0x8d090044e9721294f5090194c5097a04b9094824e92dca04f371ea04ed359ab4daccc944b7097a04db321204db719a4472cd5a54cd710144db21ca04da80c944
  | 4, 15 => 0xb93e120484e9ca0401714143a50998c48d099af484e500448d097a0472cd0124a509ca0484804044a50900848d099844ed8a1334d1721204e92dcb34db710164
  | 4, 16 => 0x84ccc8449b099844f0e59ab4daf5ca04b9099a84ed09ca04a5099994b93e133484e57a048480c8449b090044f0e55a0484cc6044b9094204ed09008484bd0084
  | 4, 17 => 0x84cd78c4e9890144e971cab4ab09008401d1cab3db850144
  | 5, 0 => 0xe9721335abb6bb356216e4266bd5a809b099af4db71cab40bb63c272cd4074b880a274b909f20501b5cab409dae4256817a5c84b502dc84bd5a05db7212028bb72c266a976c784e502edb9121205
  | 5, 1 => 0x1e2e42409b7133405176d772cd5adc84cd7aa501d2e42369b6e3966ad6e4266801280e9719944db71f2028bb754266a976dc7acd5adc9b099af5b9099a000a036b966ad3b5c84cd5aedb8b50145
  | 5, 2 => 0xf5721335abd2e4b8481406d9acd5a00db6e1204db1212010bb6e3340516e4266ad2a80f5710144f57213e40beadc266817d5c84b502dc84cd8a05db7244240bb6e335a5176dc84806af6b9099aa5
  | 5, 3 => 0xdb7213b40bb6139401176c27280a2edb92d0145db72cc240bd2e4b84cd7d5c84cd02edb9561205b90901d08bb6e4d66ad76c26a804280db8a1204db72dc240be2e5784cd76c2402022ed8480a085
  | 5, 4 => 0xf5721333ebb59a02821407884e5027484e59a0501b634240972133404976c25e8042edb92e11b5f5721203ebd2133402176dc84b902dcaf099835b90999d08a036dc8481005c4050926d84cca085
  | 5, 5 => 0x171014089e2bc272cd6e5284cd6adc84b50045f5099a010bb6133362176c27280daed9b099845dae59a028a03c4272cd006d8d099a78b909ca05db7234240bb6120362176c272bd02eda5361335
  | 5, 6 => 0xdb361335ebb7242728176dc84e502dc84cd0045e9b6e2028bb6e427a81406d84e50200b8cca044db5e12010bb5cb356a96e4266b422edd909ca05f509cb340bb6139666d406d84804200b9499944
  | 5, 7 => 0xdb71f3940bb6e2940516e4266bd6adc9709004501b613318802e4244813a6db908da80daf9ca04dbaae2028a02e2f40512e425eb50280db09cb3401d2e42569b6bc2662176d784e502dcaecca045
  | 5, 8 => 0xf5aae4240bb6e4d848176c266802afadb710145db5e13318a03b5c665136c2407842edb9095a0501b612032802e335e51006d9b09027ab9098a05e97213f40bb6e4252357b5c84cd6aedb8dd0145
  | 5, 9 => 0xdb7214040bb6e4240416e5784cd12edb9099ab5db09ca03ca036c2666536dc84a902edaef9cb3501b66c2669b6e3766516e5766bca2edb8cd4945ed7213340a0335c84812e4b84cc22edb9090195
  | 5, 10 => 0x1b65b9669725c266bd76dc96e502ffdb09ca0584e59a008b72ac2668176e3b90902edb946120501b65b9409b6e202849406db905027ab9099a95b92e12f40bb613940216133402022edaf099995
  | 5, 11 => 0xdb09caa40bb61394065613966bd02ed84cc5085e97212028bb6133562176c272ad02eedb09008584cd7a010bb6e33526d7c6d84e502ed84ad0085db72bc166bb6e4b72cd76e3b9099aedb95e1295
  | 5, 12 => 0xe9719a028bb66c266ad7b65b9099aed72cd5a05b9099a908bb6e4246817a5c84bd02dcaf09584501721c2409b6e5766a5755c848022edb880a045ffb66c266bd2e4266517edc84cd02ed84e59ab5
  | 5, 13 => 0xefb612010bdae5784ad7d5c84bd02dcaf097ab5db6213940a02e4240093b6ab9099af8b9099a05e972cc240bd365c848176dc406ca280b9090004dbaee4240bb6c42402176dc5e80a2edb880a0d5
  | 5, 14 => 0xefb613940bb6e425a817a64b9090280b9098a04db8ae2028bb765c40517d5c6680a2f4d9721335db7199b28b72bb35611406d72cd4a6d8480e885ed7213352b721335ea54074b9090200db890144
  | 5, 15 => 0xf57213336bb6e57405176e4b880a2f4c97213350172133629b714266816e5784cc12ed848d0085f572dc240bb61394075406db880a200db899944db6e13340bb6e3966a57d5c8480da80f56e1204
  | 5, 16 => 0xdb1a13340bb6e4b84816e42665022edb96a120501d2120109b6e5684cd6e42405022fac9721205ed72bb356ba6e425e81407ab909025c6680a125db09cb840b721335295406db8cca275b9099ab5
  | 5, 17 => 0xdb7254240bb6e20282176c272b502f4b9099885e97213940bfb6cd84cd76e572cd5a80da80a08401d2133109b613e4021407484e5026d84b50085db7101e28bd2e424021405c8480927884e59a05
  | 5, 18 => 0xdb5d99410b721335e5176c2668042edb8e50145e97213966a03d4240213fedb880a2dc6680a045f5721203ca036b328213bedb9094aed971a120501b5ca028803a4272cd36c27ce502dc84bd0145
  | 5, 19 => 0xdb2e12010beae427281765c848022dc84ccd845dae59ab52a02e52848136dc72cca2ed84e59a0501ea133109d2e425681407a84e5026db9099205f57212010a036b966513b5c84cca2dc8480d845
  | 5, 20 => 0xdb724c240bb6e3356516e4266890280db359944db3613e66b72bc2401176cb84cc42ed7ce59a05db2e13940b92e4240116e335e80a2edb90a0a05db7101414bb6e2b40517a5c84cd5a80b9090044
  | 5, 21 => 0xc97212f40a036dc7a810076b9090200b9097a04db724c266a036c24015386db880a2edb8cd5145db7213140bb2e425e816e5584bd02dcaf099845db7101420bb613340657d5c84ad02edb9359945
  | 5, 22 => 0x172ac2409b6e4784816e5284cc42dc84804045ed72bc266bb6e427e8176dc84cd4af4b9621205db5e1330aa02942662100424020226d96e59a05db720b340beae4266a976dc84a502f6d9721335
  | 5, 23 => 0xb909cb308a0212f40213bedb880a2f4db09ca050109cb3089b684272816bc2662022edb91e1335b94a13966b7213940117a6d848042edb9610145014a139668021331011004272802257a5099885
  | 5, 24 => 0xdb7199d28b72bc2662d76d784ac4280ed099884b94a13356a021335e2136ea84e502dc84ad00450109caf4080294d84cd2e425e8042eda109cb35db7101d28beae5884816bc272cc22edaf099865
  | 5, 25 => 0xb90998a08bb71424051407684e59a5c84cd5845db09ca034a0213966bd0073b909027ab90901d501361330895e1335e2176c266a44280fb721204b909caf40b7294d84cd7fdc84bd02fadb090085
  | 5, 26 => 0x17213354117d5c84ccead784e59af5db09cb352bdae4272cd6e4272cd7ad79b099845b90e13340a0395c84812e4d84cc22fadb09ca05
  | 6, 0 => 0x1b765c8481407ab9099a0501b6e42666d76dcaf099af601b6e42406d406db8cd0145db7213e6681b6dc84cd6a0601b6e425e814074b9099a05db7213356a5b6dcaf09984601b6e42665176dcaf4a133601b6e424011406db9090145
  | 6, 1 => 0x36c272cd006daf09988501b6e427281407fdb721205017213340114000db09988400036c27281006db909008500036c24021006db90901e501b6e5784cd76dc97099a0600036dc84cd006db95e120501b725c84814000db721204
  | 6, 2 => 0x1b6e4266a97d6db9099a06db72bc266ad806daf36133501b6e4d84cd406db90998a501b6e4266ad4000db36133401721335e81406db9095a05db72bc272cdbfedb95e1336e9b6e426681806daf09cb3501b6e4272cd76dcaf099886
  | 6, 3 => 0x1b6e4266b54000db7101440003a5c84cd006db909f20501b6e425a814000e9721204db721335e81b6dc84cd5aa601b6e42667576dc84cd0046db721334051b6dcb15e133601b6e4240754077db72120501b6e58848176dcaf361336
  | 6, 4 => 0xdb721396681bfedb9099a0601b6139668176dc84cd008601b61334021406db92e133501b6e4b84814000f5721334db92e426681806db95d9945db72bc27ccd806db9099a050003d5c848136dcaf099ad600036dc665136ecb9099a06
  | 6, 5 => 0x1b6e5766ad76dcb1099a060172bc266bd406db9099a9501eb6dc8481406db95e12b50002e4266bd006dd57212050002e425e81005caf099845db7213356818074db7212050002e426611005caf4a13350002e5284cd0000b9090044
  | 6, 6 => 0x36e5b9099ab6
  | 7, 0 => 0xdb7213340bb6e5784cd406db9099a00db721204
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2000f0002000f2000e0002000e20002000200021000f0001000f10001000f000f10001000100010000f0003000f0000f0000000f0000f0000000c0000e0000000e0000c0000000c00000000f000f00000000e000e00000000a000a000000003000f0000000030003
  | 1 => 0x50005000400045000500000000500000005000040004000e000e400040004000440000000400003000f0003000f3000f0000000c3000f000000003000700030007300030003000f30003000300033000300030000300030000000030002000300023000000030000
  | 2 => 0xa000a00000000a0008000a0008a0000000a000080008000a000a800080008000880000000800007000700070007700070005000570007000400047000700040000700070000000060006000600065000f0005000f50005000f000f50005000700075000500050005
  | 3 => 0xc000c00040004c000c00000000c0008000c0008c0008000c0000c0004000c0004c0000000f000fc0000000c0000c000000000000b000b000b000bb000b00000000a000f000a000fa000f00000000a000a000a000aa000a000a0000a000a00080008a000a00080000
  | 4 => 0xe000a000c0000e000a00000000e0000000e0000e0000000c0000d000d000d000dd000d000c000cd000d00050005d000c000d000cd0005000d0005d0000000d0000d0000000c0000c000f000c000fc000c000f000fc000c000c000cc000c000c0000c000c00080008
  | 5 => 0xf000300000000f0002000f0002f0001000f0001f0000000f0000f0000000c0000f0000000a0000f000000050000f000000000000e000e000e000ee000e000e0000e000e000c000ce000e000c0000e000e00080008e000e00000000e000c000e000ce000a000e000a
  | 6 => 0xf000f00010001f000f0000000ff000f00000000f000c000f000cf000c000c000cf000a000f000af000a000f0000f000a000c0008f000a00080008f000a00000000f0008000f0008f0005000f0005f000500050005f0003000f0003f0003000f0000f0003000c0000
  | 7 => 0xf000f000f0000f000f000e0000f000f000d000df000f000d0005f000f000d0000f000f000c000cf000f000c0008f000f000c0000f000f000a000af000f00080008f000f00080000f000f00050005f000f00050000f000f00040004f000f00040000f000f00030003
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xebd3ccdcf7735f6ebd3ccdcf7735f62091c044f1610c6cb43cc98d7325b472dfc94ff3f53d7000000000000000ebd3ccdcf7735f6cb43cc98d7325b4cb420c980612530cb43cc98d7325b4cb420c98061253072dfc94ff3f53d772dfc94ff3f53d762d3c84cf3711d662d3c84cf3711d62091c044f1610c6
  | 1 => 0x142c3323088ca09042032200808808142c3323088ca0976fffb6ffbfdbdf142c3323088ca09142c3323088ca09ebd3ccdcf7735f6cb420c9806125308900049004024202091c044f1610c662d3c84cf3711d62091c044f1610c62090004420410420000000000000002091c044f1610c6209000442041042
  | 2 => 0x890004900402420ebd20cdc2653572209000442041042ebd3ccdcf7735f6cb420c98061253000000000000000034bdf367f9edacf142c3323088ca09142c3323088ca09142c3323088ca0904203220080880834bdf367f9edacfdf6fffbbdfbefbd76fffb6ffbfdbdf34bdf367f9edacf142c3323088ca09
  | 3 => 0x9d2c37b30c8ee298d2036b00c0ac28df6e3fbb0e9ef399d2c37b30c8ee29142c3323088ca0976fffb6ffbfdbdf142c3323088ca09042032200808808ebd3ccdcf7735f6890004900402420ebd3ccdcf7735f6890004900402420ebd3ccdcf7735f6a99004d42443462cb420c980612530890004900402420
  | 4 => 0x9d2c37b30c8ee298d2036b00c0ac2834bc336728cda4b142c3323088ca09df6e3fbb0e9ef39df6e3fbb0e9ef399d2c37b30c8ee29df6e3fbb0e9ef39142c3323088ca09142c3323088ca09142c3323088ca09df6fffbbdfbefbdfffffffffffffffdf6e3fbb0e9ef399d2c37b30c8ee29cf623eb80e1ad38
  | 5 => 0x4203220080880834bdf367f9edacf34bc336728cda4b34bc336728cda4b142c3323088ca0924b03264284984a142c3323088ca09042032200808808fffffffffffffffbdbc37f72ccfe6bdf6e3fbb0e9ef399d2c37b30c8ee29cf623eb80e1ad388d2036b00c0ac28fffe3fff2edff7bfffffffffffffff
  | 6 => 0x8d2036b00c0ac28cf63feb8df3adbc8d2036b00c0ac28fffe3fff2edff7bdf6e3fbb0e9ef39fffffffffffffffbdbc37f72ccfe6bdf6e3fbb0e9ef39cf623eb80e1ad388d2036b00c0ac28fffe3fff2edff7b34bc336728cda4b142c3323088ca0934bdf367f9edacf34bc336728cda4b142c3323088ca09
  | 7 => 0xbdbc37f72ccfe6bbdbc37f72ccfe6bdf6e3fbb0e9ef399d2c37b30c8ee299d2c37b30c8ee29df6e3fbb0e9ef39df6e3fbb0e9ef399d2c37b30c8ee29eff3fefcff7bdfecf623eb80e1ad388d2036b00c0ac289d2c37b30c8ee299d2c37b30c8ee299d2c37b30c8ee299d2c37b30c8ee29adb1f6f4fd6bcee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3cfe9ffa7302fc430a6943a6302f44102600302300444fff9bfcff20ff84cfd93fc5dc2d393cf592bc5900d080bef8bfcaf207f843cf89fca7202f8430f8968a7202f0430a0940a6202f042080940a4002b008e803d40cc25393008014004c20313000000000c200138e803d40c0053808e0029408005080
  | 1 => 0x61d9968f500ab006159828f100a800c3012005800d0002080940a4c22b132080940a4002b00000000000000000ffffbffff30ffc471ff96bf730af44717f82bf330ac44ffffbffff30ffc4dfff3ff5f30d7c4df7f2bf5b30d4c4d37f22b5b30d444517f02b53308444d3272035a30d444c3072035810d040
  | 2 => 0x1026403023d046c000640300df007b000640300df007b000040000cf003b000040000cf003b000040000cf003bffffbffff30ffc4ffffbffff30ffc471ff96bf730af44717f82bf330ac44717f82bf330ac4430a6943a6302f44fff9bfcff20ff84efd9bfcfdc2fb93efd9bfcfd00fb80efd9bfcfd00fb80
  | 3 => 0x2080d40a40d2b282000c00a00d2828000040000cf003b000040000cf003b2080d40a4cf2b3b8e807d40ccf53bb000040000cf003b0000400000d0028df7f6bf5bffd4ff517f42b533d846c3cfedffa7ff2fff307ec2ba33d2c6c102640302ff047f102640302ff047f102640302ff047f102640302ff047f
  | 4 => 0x102640302ff047f1026403023d046c000640300df007b000640300df007befd9ffcfdcffbbb61d9d68f5cfab3befd9ffcfd0dfba8e381f40fccffb3befd9ffcfdcffbbbc30160058cfd03b410140050cf803b3cf8dfca7ef2fbfae80fd4accf7bbb2080d40a4cf2b3b2000c00a0cf283b2000c00a0cf283b
  | 5 => 0x517f42b533d846cd3276035affd47fcf5f6bf59dfd0fbc30760358dfd07b410740350df807b410740350df807bc307603581dd0684107403501d806830a6d43a6ff2f7f3026c03a2ff2c7f30a6d43a6ff2f7f3026c03a2ff2c7f3026c03a2ff2c7f3026c03a23d2c6c2086d43a4df2b7b102640302ff047f
  | 6 => 0xff7febffb3dfcec7dffdfff73dafec717fc2bf33dac6ce387f43fcdffb7b6187d43f4dfab7bd3276035affd47fd3276035affd47f512740352ff847f512740352ff847f5127403523d846cc30760358dfd07befdfffffddffbfbefdfffffd1dfbe8df7f6bf5bffd4ffd37f62b5bffd47f517f42b53ff847f
  | 7 => 0xf37fe2bfbfffc7f717fc2bf3ffac7ffffffffffffffffffffffffffffffff37fe2bfbfffc7f71ffd6bf7ffaf7f717fc2bf3ffac7f717fc2bf3ffac7f717fc2bf3ffac7f717fc2bf3ffac7f717fc2bf3ffac7ffffffffff3dffecf37fe2bfb3dfc6c71ffd6bf73daf6c717fc2bf33dac6cff7febffb3dfcec
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x30820001840c000c202000410600010830000841400042080002103000108080000018000000a000000400000018000000800000020000000
  | 1 => 0x1c2410282120814009a20800491030024083001204140090208000e104000608200028418001420a000a10400050818002040c000c20c0006105
  | 2 => 0x268104072004206
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 128 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 128 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 128 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 128
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 7 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 7 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 10 0 (NN s)
def CN : Nat → Nat
  | 2 => 2
  | 3 => 39
  | 4 => 358
  | 5 => 517
  | 6 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x7d53a4c02aa18cc4
  | 3, 0 => 0xfaba79f9f8a19408f172499dec000b5eea343d2ee50671a1e3d6b467c9de76b3bbee3f79abb929689c3560b595d7d7ee952fb22994347f9d8dd6f6d685398549772c5eb77685f0cd72abc3c5710d6b2c6702281a61471ec660a49f53588a632454cc53c1479761c44737da78443603e340da51b13eb2235a381399113812622c31b6104a2f79634b256879221f0af05b1baec55f16d2b15609cd8bf9
  | 4, 0 => 0x22cc126d22031ded21670cf7216373de2149b33620ed760020c40beb20c2af111f36c2751f07de9e1c8b264f1c6e89a61c64d0961b0d5ece1b0984301b05eb171a8fed3919aa8ab5199e081018d939ae18aa55d717942c1716d5d60c16ad4705162d9d88160747cf1578879b14e5abf3134d01ee1136a350104fbe3e102b3f6c10105b4a0fdbfd9d0fb898810f2aa8c90f2a0dd30f0dae120ccedab70b785e1a0ab5f4c60a03483e0962ccce0879116c087608bc085ffdf408461e28079f2708076f942806f6068706c5419006c3861a05c0d48902f0e14202bf5b9f0202752d01e8956101689a220140b644010e35d700b992c100987dc00067b8c90014a89b
  | 4, 1 => 0x564b80b05592fe3754e67b3a546ce55c53d06fe251c4a6e351b1b52e50add6154fedf7e94fae2e6c4f3575704e0f5c954de13d044dc586a04d72e71b4c7c493e4b671e1c4b2a098c47c8ff9c47454bec4663fa264645e67e456edb28452c65fb4434632a43331b8b4213af5941107ce140aea9e34006715f3f66c7503eda0ffc3dfd1b903d0b32103ca8cb103bb626923b9e9f523ac6570f3a5db4ca39b1770d394e2084388b3a73387c87353813991137c3e8ef36bf0f213671ae7734b2d3c534b09a77348c4356346861be340a9b4134002c033061865a2e8016e02db107d22c1c550729d1047229c5ac2a2860a6b426795c2e25becc402368236322d4e0f5
  | 4, 2 => 0x8d14e8ba8ceeff098c49c6bd8bb2fa5d8b80f3ac8b7d2d4c8a6abddb8a0466ee88f38166870ebb94849e6b04840ab09b83fe5570830a5a7282f8b6898285ff057e53693f7e40e23d7e1f96847d51a5d57d49b5637a3916727a271501791f904977930846769071e075b6b2a074e855427477c3c7735b7f8472c2078271f34b1571d3c35471675bb36f8ae5c56ebf7f406dc086646d62c5ec6cfdf6bd6c1e73116b95c24e6abb9eb46a8d2e5b6a047cf56839975267e7d0016702281a66aa94d26688f1b6659b8e17649ff778635d834961486f965f4be2eb5ea64f545e426eb15dc65fbc5d93df4f5b724b8459654eed58a5f98a5768d6f5574cc84f56585dec
  | 4, 3 => 0xbb505dbeba68f125b95ae637b8b983f8b6e75c00b674c190b6732d5fb5fe8182b3e59b91b38cfa0db33dc914b2d0c837b27fd264b257bb1bb1243f8ab049313fb01738c9ae304b4eadd1f0b9ad2f7146ac51bd1aabfa3254abc074b0ab92bbc8ab2de397ab183c2ca95feffda8e01eaea79123efa635d789a5353301a5153517a40b9710a2a1be76a15e7ec6a1339b289fc066f69fbec7069e9958d19dae0e499d023a3a9cec6e339c4435af9c3560b59be71ff19b5792c59aa997389a3a016b99f1e4c597fb2e10979fbf149776027a96a4b1739637208595e2481f942e7a6593e4a2cc93c2ac6b9372718192108324919da5498f84bf588d6c445b8d6523a4
  | 4, 4 => 0xe27dc74fe262a9e1e19e6cb1e0bf5190dedc5203de6ded5fde30d24bde1c9decde016aa3dd097d15dcde0887dcc8770cdbda296edada81c5da61c8c9d9cc46bbd95f7839d93ecfabd83e9dbcd8106498d7d34984d7a34bbbd6807fc0d57ca0a7d5184014d4e90933d4e08fb1d47cf8fed416f875d36ebdf4d2d5795ed28917d8d0ad91bad052e225ce8b806ccdb96faecc77f097cc3cd03acbdafd3ccbbf07f9cb90fe65cb32c4b8cb1f2d57cadcf725c8a41c89c80d3894c7f37213c68e4ed4c5df4773c5947761c543367dc4c81314c47a73ddc034fecbc030c60dbffa28c9bfdf271ebf38793bbf36ee9abf3695b8be4f62c7be2379cfbe1ceb16bc9cac43
  | 4, 5 => 0xfecfb5fdfe87d2ddfd7b9b60fd76329cfc7140d1fc61d2d8fae15bf9f9dd7ce0f9b71fd4f97217abf82a4a16f53d2bd7f52c0bb6f4282c9df3f8e928f3148ee4f2ec5ca5f2ad0624f20d07d8f1b5450ff05e67c7ee8d498dedde422ced9b6061ecb69a93ebf8967cebaf7f11eb57bc48ea4023ace9d2a2ade8f2b315e8c032a8e535b263e491a246e48ad369e37519e6e36705dce2952a4e
  | 5, 0 => 0x245e1b7723a556e5238780b222cc126d219b113c2194425f216373de215094582074fbe5203d37441ff98fe71fd8e2411f979d7b1ecc6ba61e3fbcb41d45a50d1ce9c4a61c64d0961c46a1cc1be5c0f91af8bc1119e7777d193a14b418e3986418cde5261767c91816ad47051627f86115e9190514b7051214980a871407fdb113d1d55b1389eeb61323257d12860f9d11a87d991120676b1040b6d70cf52ff30c84fabc0b9f37e50b4af4d20b397d830a2ad08b09463f3009277e3608d4d87d08d00727087608bc0799493406bce00e05abac1d04dbf4bc0397bdca02e8b66902bf5b9f029de657022de47900e406e400b157d5009e45700041096f0014a89b
  | 5, 1 => 0x42ee5c1c4213af59412138fb3ff72d7a3fc8ca953fb195513f767e913f6f65f73f412cd33ed3d79b3e2e521f3d6a2bf63d1e17913c90d3553b9141d33b181b803ac3b0343aa58a1c3a69141f396b41ce39540c8a3918f5ca383ba0b83826e57038174997370ca32f36e6ebd636c08eca35ad52bc3533b90c351a939133bb2f7b335102e8328fae2331f77d2531b3fbc531319b9330734a602ff1d7cf2fabd10b2ebd0aca2eb1dd072e5ade292e293ea42d7eeb8f2d5da6b42cf5d8b32cf37a212ac6d9eb2abba43e2a9615452a15c19929f680c829c5ac2a29944f082860a6b427fd5562274992a2272ad1a8272162c826fa0cb1265718ae26366b0825c9a19e
  | 5, 2 => 0x5cc923925b7073ca5aebbce25ae0b2af5ad7ce905a15aa6659d686f1598abaa1596e3f8c57ff988057f5aea85702290a56a62267562c798055ed9ec155dc6ad055a59637554fad24548e341b548329e8544698cd541fb23553d06fe253b6b5fb532d31da52d014cb52bc3f8e5278a8ac51c4a6e3519825e151508ce1511ddf48500245bb4f7ee2094ea060354e9cda914e89c82c4e47583c4d592d344cfad06b4c728c044c5e319b4c2d6ca44b823f014b5405dd4b33e6b74ae3d7b64addb1524a7fb4874a066d5349d849ad483f51ca482c3f6547e9cf75479041c845cfe3dd45cceebe459eb59a457f77b244d65df044864eef4439be7a44222bc043bb71ab
  | 5, 3 => 0x844ebae28281f29482631d9a81d4eb5b81a6b23780b42e2e80956d34808afdf67f609a3d7edf20c87ec156b17e19ebd77dd661677b7762947b6bc17f7b4929707b0f9cb27a6d9eaf7912d54b78db220278a726fa78819801786b6a7177ee626877d9da63778e0e13777bc116775d491c765bd66575b6713c7562db257551ae5d7371f4f572499e3372248a2071d66c3171ba096d7190d9a1711e384f706205bc6f855ff36f05525e6e95b5e86db2012a6c8d1b9e6c4d749f6a151a6b68e72b28686a731c66d7cb5b65e23de9656a15aa642e5ad2641efe0a63a2090c61707de6615d76bb5e6ce2d45dd0d20b5dc175435db4e8c35d686e0d5d46a63a5cd4521e
  | 5, 4 => 0xa08d407b9ff51d9e9faa05a99e4f78d69e2ff6329da45a069d023a3a9cff5a819ce2743a9c90600f9c3a66819c34f1139b2ac5559b111cd29b0a17af99f4b56697fb2e1097f1f00f97b2ef42972d23f796a1d1ba9632d74895f1b5da95e2481f94f9491894639c019372718192eecc199268126f921e31b391e26eb690d9ded88fdf5b028f73f55e8f23feec8e828ad88e655c0b8e5eafe58e06133a8dcd1f618db7450b8c9143528c45e6ba8c3b75bf8b795e188b64e1ef8a94eb0f8a7c561189339d0389166c9788df7b5b88c0a661887fcd948801271e879e9d89876f969a87191a4a86f2f5fb86e886bd867c2a4086108f2785bfa21285075928849e6b04
  | 5, 5 => 0xc3bcfaddc36a2d5fc35d74d3c2ff0db2c2c4c4b5c251c6b4c1f87b21c131de42c0f29b75bfb7845dbf91cad3bd7d0d16bd3d9e8fbcecf736bc52cc48bb4a5133ba726241ba3db9f3b95cb998b919599cb69d7c05b5ac3b0eb5882720b4fd33adb48869b0b48541f8b41fa1a9b38cfa0db2ff30d1b2bbd0d5b226600ab18011e3b16ed5b2ae712043ade71737ad6b74b2ac2655eeabf665d1abd6b4deab64f54eab4d4c84ab4a6354ab22891ca9c6c3b9a8907412a79123efa7898e70a6e2cecda60ee1daa5f020e0a5c8cd27a598dd0aa589bdeca4efc3bda47436eea404c79fa401e2cda3ce6572a3693af2a32e8ad0a2529836a20b34f1a16ea599a0cdd0c3
  | 5, 6 => 0xdd369f56dcde0887dc991eb9dc4a32a1dbe02d36dbda296edbcb309adb863ee5dada81c5da62e906da11d2a6da0b0f3dd9020779d8ac2a74d84ae84cd8109f4fd807ff3fd7dfce02d7a1feb6d7563266d6d9168fd6312362d61ae2fed5eca9dad57e5359d5049d06d416f875d3ae2069d2960687d1ac1abfd1366992d1260728d0b23a56d029b37cd01bdb6acff60f9fcfb45f56cea7143fce910977ce5e6748cc8e2e4ecc3cd03acc387dc0cb8756afcb4e91f8cb3add1acb2380d3cad8e0cbca54b18fca29a960ca1e57b0c91f7da2c8c03b07c8ad8f18c863e8f4c7be7703c707e43bc6b1e6f4c68e4ed4c5ef539ac5947761c4c5f80cc474591dc43370c2
  | 5, 7 => 0xfb09cac1fa53cf0efa4d8613f8914cf0f7b332def7a95559f7750d0cf6b38b35f6535d4bf64d0fc6f60e008bf3f87f39f3b2cd6ff307f078f233c429f1c61295f1b9e82ef1b5450ff1178445f100ec3cf0966903f090664df056026ef01e6e07efdc341dee3aad09ed87e514ed5da8eeed52a035ecc20f0fecb63afceb6889ceeb5c5f67eb526ad6ea38e03cea32dd86e9d2a2ade97eab56e95dff93e926d445e8f2b315e8c032a8e838b165e815d9aae7ac7a60e70f74eae6fd72ffe6b719e7e658b235e623e44ee49a92e5e30076cce2f6a780e23db5fde228b961e0c071cde0b1ec23e06f5b6de0689804df9368d3de9bb5ccde3d56c9de3d0a1edda4fc05
  | 5, 8 => 0xff1bdb0dfe87d2ddfd3a3503fce89614fba84f77
  | 6, 0 => 0xf9ec3afef724a98fe92fc4e4e49a92e5e0df64a0dc4a32a1d5049d06d0b23a56b7f71e18ac2655eea6a066f09e4f78d697dd2642837452c77edf20c877ee62685e1feca0548fbb68531efa2b4e89c82c4ae3d7b6459eb59a3fb195512d7eeb8f2acb9d0726366b0818e39864163daf9811a87d990dbcb03509463f300397bdca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x69e
  | 3, 0 => 0x2081e1c11c715e7da78769e78a7da1da81e0607da1de41a79e85a79e787
  | 4, 0 => 0xc704604659b69c6c84561cb2c06cb2da59c1c704101e2c16c868a0074474556ca28044b20105a2c71801da3552c71c6
  | 4, 1 => 0x1004515a45000e1ca28228778b64c04000c0825103476da29b04868005645679a80140d6c10471c718e6831106de25e
  | 4, 2 => 0x2d24c844828704b1421cb70b14a2934470414481d11d11c56806de0081d529a68b2816934010ca7de3880500c1707087
  | 4, 3 => 0x2cb04738501b6c518720105629630a0475812c705e7471c169a38b6823de1951da4863072863812d11421851832cb18a
  | 4, 4 => 0x6ca80554368b2c71965c328305a20878b2ca3454880481803002872d854034704141b18529b4cb18b29b7051c50802c1
  | 4, 5 => 0x20678a0cb6da2d02cb59218768d18521a78b00b2ca68314545a4c8047
  | 5, 0 => 0x28a0c36951831462080030080011552c60050411852c518a20b40a1810001802c30450410062080c014a19b046152086
  | 5, 1 => 0x14318118518820000018a1852c028b28b08808068b04b14014018255305b28000c0c004a04500a5841c101a0480430c5
  | 5, 2 => 0x118009c0804550062c618021a2c020014600604168008e0002c50c62c22c10030c30c200a44a20b2000c328020300a
  | 5, 3 => 0x30a20000b1c72054d008008000100214b4030811800c21432ca0886ca2c604b2050ca2031430501850c10462ca682188
  | 5, 4 => 0x1830851471866c00c138b38218a1962c068618318104a00514628009220040728118520a04b143080200181051006285
  | 5, 5 => 0x19c38114b28130e20514168a38218654520a0d01852cb0400400060402800dc00648601a1411c00080827002c1380702
  | 5, 6 => 0xc60030052810c000b44148520804120120804604b0001400c10d304b0012c500500500a2012c1093203281143040343
  | 5, 7 => 0xa0c048014300b00045b0050052d31402080080435900ca0002800c01410452931432cb20614a0001402001921432c1
  | 5, 8 => 0x18a581
  | 6, 0 => 0x460031830010050001850000030c3143043140181145
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_242 roots_242 4 s ws hint
  | 1 => checkCutEntry dom_384 roots_384 4 s ws hint
  | 2 => checkCutEntry dom_452 roots_452 4 s ws hint
  | 3 => checkCutEntry dom_459 roots_459 5 s ws hint
  | 4 => checkCutEntry dom_462 roots_462 6 s ws hint
  | 5 => checkCutEntry dom_465 roots_465 5 s ws hint
  | 6 => checkCutEntry dom_468 roots_468 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_469 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_242 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_384 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_452 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_459 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_462 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_465 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_468 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_469 goalM u ys) : RunD dom_469 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_469 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_216 : ∀ i, 216 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 264 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_264 : ∀ i, 264 ≤ i → i < 278 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 264 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 278 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120))) (range_split (range_split z4_144 (range_split z4_168 z4_192)) (range_split z4_216 (range_split z4_240 z4_264))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_168 : ∀ i, 168 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_216 : ∀ i, 216 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_264 : ∀ i, 264 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 427 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 408 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 427 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288)) (range_split (range_split z5_312 z5_336) (range_split z5_360 (range_split z5_384 z5_408)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 97 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 97 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 4 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 0 = true)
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
def RootG (s : Nat) := ((roots_469.map (· &&& dom_469)).sublists.all
  (rootCheck dom_469 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_469 roots_469 goal_469 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_469

theorem low_469 : Lower dom_469 roots_469 goal_469 8 := S_469.noCircuit

def dom_470 : Nat := 0xf0f0f0f0f0f0f0f
def goal_470 : Nat := 0xf0b00070f090005
def roots_470 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_470 : Lower dom_470 roots_470 goal_470 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_469

def dom_474 : Nat := 0xf0f00000f0f
def goal_474 : Nat := 0x700000005
def roots_474 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_474 : Lower dom_474 roots_474 goal_474 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 33, 35)] (by decide +kernel) (by decide +kernel) low_305

def dom_483 : Nat := 0xf0f00000f0f0000
def goal_483 : Nat := 0xf0b00000f090000
def roots_483 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_483 : Lower dom_483 roots_483 goal_483 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000000, 17, 25)] (by decide +kernel) (by decide +kernel) low_459

def dom_486 : Nat := 0xf0f0000
def goal_486 : Nat := 0xf090000
def roots_486 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_486 : Lower dom_486 roots_486 goal_486 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000000, 17, 25)] (by decide +kernel) (by decide +kernel) low_458

def dom_490 : Nat := 0xf0f0f0f
def goal_490 : Nat := 0xf090005
def roots_490 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_490 : Lower dom_490 roots_490 goal_490 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_114

def dom_491 : Nat := 0xf0f0f0f
def goal_491 : Nat := 0xf090005
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_491
def pairsG : List (Nat × Nat) := [(18, 19), (17, 19), (11, 27), (3, 19), (9, 25), (17, 25), (8, 24), (18, 26), (10, 26), (1, 0), (3, 2), (10, 2), (18, 2), (17, 16), (18, 16), (8, 0), (17, 27), (9, 27), (1, 19), (18, 27), (8, 26), (10, 27), (3, 27), (8, 25), (1, 25), (9, 24), (17, 24), (8, 16), (1, 2), (10, 24), (11, 19), (18, 24), (8, 2), (1, 16), (11, 26), (11, 25), (17, 0), (9, 0), (11, 2), (18, 0), (10, 0), (3, 0), (1, 27), (8, 27), (10, 19), (9, 19), (1, 24), (3, 26), (10, 25), (18, 25), (17, 26), (3, 25), (9, 26), (11, 24), (9, 2), (17, 2), (9, 16), (10, 16), (3, 16), (11, 0), (8, 19), (1, 26), (3, 24), (11, 16)]
def r1sG : List Nat := [0x12, 0x11, 0xb, 0x3, 0x9, 0x11, 0x8, 0x12, 0xa, 0x1, 0x3, 0xa, 0x12, 0x11, 0x12, 0x8, 0x11, 0x9, 0x1, 0x12, 0x8, 0xa, 0x3, 0x8, 0x1, 0x9, 0x11, 0x8, 0x1, 0xa, 0xb, 0x12, 0x8, 0x1, 0xb, 0xb, 0x11, 0x9, 0xb, 0x12, 0xa, 0x3, 0x1, 0x8, 0xa, 0x9, 0x1, 0x3, 0xa, 0x12, 0x11, 0x3, 0x9, 0xb, 0x9, 0x11, 0x9, 0xa, 0x3, 0xb, 0x8, 0x1, 0x3, 0xb]
def r2sG : List Nat := [0x13, 0x13, 0x1b, 0x13, 0x19, 0x19, 0x18, 0x1a, 0x1a, 0x0, 0x2, 0x2, 0x2, 0x10, 0x10, 0x0, 0x1b, 0x1b, 0x13, 0x1b, 0x1a, 0x1b, 0x1b, 0x19, 0x19, 0x18, 0x18, 0x10, 0x2, 0x18, 0x13, 0x18, 0x2, 0x10, 0x1a, 0x19, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x1b, 0x1b, 0x13, 0x13, 0x18, 0x1a, 0x19, 0x19, 0x1a, 0x19, 0x1a, 0x18, 0x2, 0x2, 0x10, 0x10, 0x10, 0x0, 0x13, 0x1a, 0x18, 0x10]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x80808000000]
def goalM : Nat := goal_491 &&& dom_491
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 15
  | 5 => 7
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa90e2b51
  | 3, 0 => 0xfb2c556add53ad2193712a236dca6517550b318e1555902a
  | 4, 0 => 0xf75f87ebddfdde50da11c9f0d1518193c72b2bd0c152966793b9f5ed8ef4dde76773ba435999fd2653ad7edd2c762d9022ee22a41633c7fd0fb77a28
  | 5, 0 => 0xf27bfa63c681b630c1bc9e2a86753f20662339ca4184facc3d98e66c
  | 6, 0 => 0x9d277db12543baa6
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x412
  | 3, 0 => 0x22e11b9a23735870100c0e1128c13
  | 4, 0 => 0x8a8c546a8804828c040460238ad4640394638a0c344986048b94648c1a248988348a88245188048bd4648c1ac4
  | 5, 0 => 0x22930d011520c80524c04045462245494194116a88808c1464
  | 6, 0 => 0x8a92748a9264
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0c0f00f0c0000f0a0f0af0a0000f030f03f000f00c0c0c0cc0c0000a0a0a0a50505053030f0f303030300f000f00500050030f0f0000f0f
  | 1 => 0xf0f0000f0c0f0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9b7339edeabad9d50002008080085081fffdff7f7ff7af7e0084001004012022bbf57d7f7fb7ab769b71396d6ab28954ce2b93cce0685d8d0002008080085081edfce67e5747263e12031981a8b8d9c1fffdff7f7ff7af7e31d46c331f97a272648ec692954d76ab0002008080085081fffdff7f7ff7af7eff79ff6f7bf68f5c
  | 1 => 0x860090840970a3df7bbbedeafadddd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x703ffc0ce7ff01ff703ffc0ce7ff01ff703ffc0ce7ff01ff703ffc0ce7ff01ffef3fcfbeaffbe3f4603fcc0ca7fb01f430d4bc45507f1d8f3014bc04407f018f100b3c0841ef003feff4c3f7be10ffc0cfeb43fbbf80fe70cf2b43baaf80e2709fc033f35804fe0b8fc003f31800fe008fc003f31800fe0008c003f110009e00
  | 1 => 0xf73ffc0eefff61ff70fffc4df7ff1dff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x9104000000810000000061040000006102000000510100000051000000002104000000210300000021020000002101000000210000000000040000000003000000000200000000010000000000
  | 1 => 0xd412409304003404920400230052000012409204001240920300038052010000848202000004c1040000049104000000e104000000a104000000a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 18 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 0 = true)
def wireS (i : Nat) := if i < 18 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 18
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 5 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 5 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 33
  | 5 => 40
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x6a19feca
  | 3, 0 => 0xe6604ecfc1529667c0110680bf55fcb59df3dedf8e8ad624393659720d01e0ee
  | 4, 0 => 0xfe59022bf4b34bedeebc1990ee378d87e0537652dfe00461d51fd3bcd1a8b259b57ca977a322fea8a2e4485b9e5de6a29d277db1987ce8d38d16831c8cb86e05823ae77c794945c76a5fbd6e67536f716316879862fa99b4510f9bfb3e65793b3b9c4cba39a06135376cd33f2c586b592543baa61a3a2ee40ebd3a890ad12629069fad65
  | 5, 0 => 0xfe59022beedc9529e4c32cb3e2cc862ce1267e66e0c836d4e0537652dfc18511de06fcd5dd3a6a06d6088455cf1dc305c60a764cc3c5b4beb57ca977a2b9f1eb9dfa85c59d824dfa9d277db17ce430df7ca810b76a603d986a5fbd6e67ddc206663132ad5ca6efbe551e2d114dec47603e65793b39a06135358f743d2616c2ba259e8aef256ff9442543baa61a9db4f60650cdc405d02eb904c44dac01e5031e
  | 6, 0 => 0xc60a764c6a603d9805d02eb9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1b
  | 3, 0 => 0xc66d9cd756
  | 4, 0 => 0xd5b16faacd371e043ad6c3456545e8a920c9530eb
  | 5, 0 => 0x80e058043098e00002808480100480082118c0630002000e0
  | 6, 0 => 0x400
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_395 roots_395 5 s ws hint
  | 2 => checkCutEntry dom_465 roots_465 5 s ws hint
  | 3 => checkCutEntry dom_486 roots_486 5 s ws hint
  | 4 => checkCutEntry dom_490 roots_490 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_491 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_395 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_465 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_486 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_490 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_491 goalM u ys) : RunD dom_491 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_491 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_491.map (· &&& dom_491)).sublists.all
  (rootCheck dom_491 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_491 roots_491 goal_491 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_491

theorem low_491 : Lower dom_491 roots_491 goal_491 7 := S_491.noCircuit

def dom_493 : Nat := 0xf0f0f0f00000000
def goal_493 : Nat := 0xf0b000700000000
def roots_493 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_493 : Lower dom_493 roots_493 goal_493 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_117

def dom_494 : Nat := 0xf0f0f0f00000000
def goal_494 : Nat := 0xf0b000700000000
def roots_494 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_494
def pairsG : List (Nat × Nat) := [(43, 59), (41, 57), (50, 51), (35, 51), (40, 56), (50, 58), (42, 58), (35, 33), (42, 34), (50, 34), (41, 33), (35, 34), (50, 48), (40, 32), (35, 59), (50, 59), (40, 58), (42, 59), (40, 57), (41, 59), (41, 49), (40, 34), (40, 48), (42, 56), (43, 51), (50, 56), (40, 33), (43, 57), (41, 56), (35, 49), (43, 58), (50, 49), (35, 32), (50, 32), (42, 32), (43, 33), (43, 34), (41, 32), (40, 59), (41, 58), (40, 49), (42, 51), (35, 57), (42, 57), (41, 51), (50, 57), (35, 58), (41, 48), (43, 56), (42, 33), (50, 33), (41, 34), (35, 48), (42, 48), (43, 49), (43, 32), (40, 51), (35, 56), (42, 49), (43, 48)]
def r1sG : List Nat := [0x2b, 0x29, 0x32, 0x23, 0x28, 0x32, 0x2a, 0x23, 0x2a, 0x32, 0x29, 0x23, 0x32, 0x28, 0x23, 0x32, 0x28, 0x2a, 0x28, 0x29, 0x29, 0x28, 0x28, 0x2a, 0x2b, 0x32, 0x28, 0x2b, 0x29, 0x23, 0x2b, 0x32, 0x23, 0x32, 0x2a, 0x2b, 0x2b, 0x29, 0x28, 0x29, 0x28, 0x2a, 0x23, 0x2a, 0x29, 0x32, 0x23, 0x29, 0x2b, 0x2a, 0x32, 0x29, 0x23, 0x2a, 0x2b, 0x2b, 0x28, 0x23, 0x2a, 0x2b]
def r2sG : List Nat := [0x3b, 0x39, 0x33, 0x33, 0x38, 0x3a, 0x3a, 0x21, 0x22, 0x22, 0x21, 0x22, 0x30, 0x20, 0x3b, 0x3b, 0x3a, 0x3b, 0x39, 0x3b, 0x31, 0x22, 0x30, 0x38, 0x33, 0x38, 0x21, 0x39, 0x38, 0x31, 0x3a, 0x31, 0x20, 0x20, 0x20, 0x21, 0x22, 0x20, 0x3b, 0x3a, 0x31, 0x33, 0x39, 0x39, 0x33, 0x39, 0x3a, 0x30, 0x38, 0x21, 0x21, 0x22, 0x30, 0x30, 0x31, 0x20, 0x33, 0x38, 0x31, 0x30]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x232323202020, 0x282828202020, 0x292929202020]
def goalM : Nat := goal_494 &&& dom_494
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 10
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xed2a0d62
  | 4, 0 => 0xef7070fee28c2e96de2f8a29d4e7d9218004814d79c2a242798ec6785839fd52
  | 5, 0 => 0xf58ee5b9ebd6a33c9a69aeda8928c8057fe116fd5f7daf1955c56c9c55abd9602171052403333b2e
  | 6, 0 => 0xa088239596cfe118
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xec33
  | 4, 0 => 0x95204e8414d950485104eb984e5214ea95498404
  | 5, 0 => 0x985040986040e95240ed9540e8514e98505e98605fe9855e987550e9844
  | 6, 0 => 0xe9854e9864
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0f0000000000f0f000000000000f0c0f0c00000000f080f0800000000f040f0400000000f030f0300000000f000f0000000000c0c0c0c00000000c0c000000000000a0a0a0a000000005050505000000004040404000000003030f0f0000000030303030000000000f000f000000000000f0f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdefbbfedfffb777004200282009224fffffffffffffffffbdffd7dff6ddbdefbbfedfffb777deb9bfc5dff2553deb9bfc5dff2553ef76e1feb82dbed004200282009224ad9d4b979184c8b5262b4686e7b3744262a0682829364ffbdffd7dff6ddb10891e0147d24122146403a200daacffbdffd7dff6ddb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf71ffc0fbdfd07ff71ffc0fbdfd07f3097ed05bafcb7f3017ec05b8fc07f2096cd05aafcb73ef7edeffedff4f32016cc05a8fc07310852d0412bcb6d10052c0410bc06d5463f48ad1ec48fab9c0b752e13b70008409040210b60effad3fbef43f92ef7ad2fbed43492dfe933fa5703f8c08e003f04202f80
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1c2062840c50810a101142001840c28808510004206084081080821000000600008000080000
  | 1 => 0x49103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 16 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 0 = true)
def wireS (i : Nat) := if i < 16 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 16
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 4 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 4 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 33
  | 5 => 37
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd14c673f58ee5b9f58ac6f6ebd6a33cebd3df9ee5b82e81e449e021e0e6ba03d47b64e8d47747acd1f40bc8cb2f96a4c33a7e13a5c8a2eaa08823959fe1c28596cfe11890b16c5d7ff243c47f7085887d2f415f7628d480742761e56eb15cef6881bb6d5c326dfc50affdd54c207f57495d344c1f86b7de12cfbf4a116d42a1042041ab
  | 5, 0 => 0xfba93bb1eef2cffee9373903e53a8d81ddb1e929dd91928bd3f9a6acd3d9500ed2087484ca7ff5bab8a708ccb82c53d8b1365cf5ac8b0ad6a8873b8ea08823959ecef91197a6ac7596cfe11890b16c5d8dee69f88bdff7df8792f8b18008f9347f7085887628d4806250e2b74cbb8bc14cb0b1354bf396e3452770c042f86eb84079956439a439de1b2f9e9b17b8c2a7068772e5
  | 6, 0 => 0xac8b0ad61b2f9e9b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5591e562169615a929cc3526097212622d25694c1
  | 5, 0 => 0x2802530440100000180228c2100001100061002000020
  | 6, 0 => 0x20
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 5 s ws hint
  | 1 => checkCutEntry dom_397 roots_397 5 s ws hint
  | 2 => checkCutEntry dom_468 roots_468 5 s ws hint
  | 3 => checkCutEntry dom_493 roots_493 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_494 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_397 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_468 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_493 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_494 goalM u ys) : RunD dom_494 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_494 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 2 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_494.map (· &&& dom_494)).sublists.all
  (rootCheck dom_494 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_494 roots_494 goal_494 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_494

theorem low_494 : Lower dom_494 roots_494 goal_494 7 := S_494.noCircuit

def dom_495 : Nat := 0xf0f0f0f0f0f0f0f
def goal_495 : Nat := 0xf0b00070f090005
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_495
def pairsG : List (Nat × Nat) := [(18, 19), (43, 59), (17, 19), (1, 33), (41, 57), (50, 51), (11, 27), (3, 19), (35, 51), (9, 25), (17, 25), (8, 24), (40, 56), (18, 26), (50, 58), (17, 49), (10, 26), (42, 58), (1, 0), (3, 2), (10, 2), (18, 2), (35, 33), (42, 34), (50, 34), (17, 16), (41, 33), (35, 34), (18, 16), (50, 48), (8, 0), (40, 32), (3, 51), (17, 27), (9, 27), (35, 59), (1, 19), (18, 27), (50, 59), (8, 26), (40, 58), (10, 27), (42, 59), (17, 51), (3, 27), (8, 25), (40, 57), (18, 51), (11, 59), (8, 56), (1, 25), (9, 57), (17, 57), (18, 58), (41, 59), (10, 58), (1, 49), (3, 33), (35, 19), (41, 49), (50, 19), (43, 27), (1, 32), (40, 34), (9, 33), (9, 24), (17, 33), (17, 24), (41, 25), (8, 16), (40, 48), (1, 2), (10, 24), (11, 19), (42, 56), (43, 51), (18, 24), (50, 56), (40, 24), (40, 33), (43, 57), (8, 2), (1, 16), (41, 56), (18, 48), (11, 26), (10, 34), (18, 34), (17, 48), (11, 25), (50, 26), (3, 34), (35, 49), (8, 32), (42, 26), (43, 58), (50, 49), (17, 0), (9, 0), (35, 32), (11, 2), (18, 0), (50, 32), (10, 0), (42, 32), (35, 2), (3, 0), (42, 2), (43, 33), (50, 2), (50, 16), (43, 34), (41, 32), (40, 0), (18, 59), (8, 58), (10, 59), (1, 27), (17, 59), (9, 59), (1, 51), (8, 57), (3, 59), (1, 57), (8, 27), (40, 59), (10, 19), (50, 27)]
def r1sG : List Nat := [0x12, 0x2b, 0x11, 0x1, 0x29, 0x32, 0xb, 0x3, 0x23, 0x9, 0x11, 0x8, 0x28, 0x12, 0x32, 0x11, 0xa, 0x2a, 0x1, 0x3, 0xa, 0x12, 0x23, 0x2a, 0x32, 0x11, 0x29, 0x23, 0x12, 0x32, 0x8, 0x28, 0x3, 0x11, 0x9, 0x23, 0x1, 0x12, 0x32, 0x8, 0x28, 0xa, 0x2a, 0x11, 0x3, 0x8, 0x28, 0x12, 0xb, 0x8, 0x1, 0x9, 0x11, 0x12, 0x29, 0xa, 0x1, 0x3, 0x23, 0x29, 0x32, 0x2b, 0x1, 0x28, 0x9, 0x9, 0x11, 0x11, 0x29, 0x8, 0x28, 0x1, 0xa, 0xb, 0x2a, 0x2b, 0x12, 0x32, 0x28, 0x28, 0x2b, 0x8, 0x1, 0x29, 0x12, 0xb, 0xa, 0x12, 0x11, 0xb, 0x32, 0x3, 0x23, 0x8, 0x2a, 0x2b, 0x32, 0x11, 0x9, 0x23, 0xb, 0x12, 0x32, 0xa, 0x2a, 0x23, 0x3, 0x2a, 0x2b, 0x32, 0x32, 0x2b, 0x29, 0x28, 0x12, 0x8, 0xa, 0x1, 0x11, 0x9, 0x1, 0x8, 0x3, 0x1, 0x8, 0x28, 0xa, 0x32]
def r2sG : List Nat := [0x13, 0x3b, 0x13, 0x21, 0x39, 0x33, 0x1b, 0x13, 0x33, 0x19, 0x19, 0x18, 0x38, 0x1a, 0x3a, 0x31, 0x1a, 0x3a, 0x0, 0x2, 0x2, 0x2, 0x21, 0x22, 0x22, 0x10, 0x21, 0x22, 0x10, 0x30, 0x0, 0x20, 0x33, 0x1b, 0x1b, 0x3b, 0x13, 0x1b, 0x3b, 0x1a, 0x3a, 0x1b, 0x3b, 0x33, 0x1b, 0x19, 0x39, 0x33, 0x3b, 0x38, 0x19, 0x39, 0x39, 0x3a, 0x3b, 0x3a, 0x31, 0x21, 0x13, 0x31, 0x13, 0x1b, 0x20, 0x22, 0x21, 0x18, 0x21, 0x18, 0x19, 0x10, 0x30, 0x2, 0x18, 0x13, 0x38, 0x33, 0x18, 0x38, 0x18, 0x21, 0x39, 0x2, 0x10, 0x38, 0x30, 0x1a, 0x22, 0x22, 0x30, 0x19, 0x1a, 0x22, 0x31, 0x20, 0x1a, 0x3a, 0x31, 0x0, 0x0, 0x20, 0x2, 0x0, 0x20, 0x0, 0x20, 0x2, 0x0, 0x2, 0x21, 0x2, 0x10, 0x22, 0x20, 0x0, 0x3b, 0x3a, 0x3b, 0x1b, 0x3b, 0x3b, 0x33, 0x39, 0x3b, 0x39, 0x1b, 0x3b, 0x13, 0x1b]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x80808000000]
def goalM : Nat := goal_495 &&& dom_495
def NN : Nat → Nat
  | 4 => 3
  | 5 => 72
  | 6 => 179
  | 7 => 93
  | 8 => 15
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbb05acc87f23bd552b3ce07d
  | 5, 0 => 0xde6d0b07dbe4c7dbdae032c7d8131cb3d64ea574d1f52a98d05c958fcac2993eca87dcc9c01a0ddeb7942e5eb70648b7aac99161a934f8a6a92b5bf4a908d250a8c7baaea217b251a1e89e32a02039649cb9f22096f3c9e696126f3f955e60879517b60894a1fcf692c69b3187517981821621a17f787a127bd3e2e279410409743577ca7402e1e46fd6007b6a9e718569fbfe05692191ea66250252642b48566267735157fe27ec56f3ffbc5521f57851ed40ca4ceaf7444cc379144c7db94c47118000417783af3edfbe593c075a553298a6d62da29a872d355c8f268ade48230ea9de21a36e4f17b8e08213eed2e61382dfff0df8fc86080c1951029b35fd
  | 5, 1 => 0xfe0663f2f9070b3ff76601daf05caed4eff5ee7aebcb2181ebbd8e7ce559bdef
  | 6, 0 => 0x5a82bf6158bcaf23576afdaa573cfb2e56fbf01255de4e64549361945372ed9252d8538251a864c7502f1eb1493c76ae48b114b5489276a14740106543517e4943306c31421f50a941ee819d41188c933f564a8c3dfabfa938f3410c372a7c5d3466ecb93455a1863409ff2032a52d4f32197c18307b20c230146a7a2db3f02429e43b732474b3f52328b4a92289387d21b53aa61f892b981eea70ac1dd968d71dc91e3d1d8a274f1d5f1f0b1a97ee6d19e9044f15d2c02013f3210a12f44c1b126119a211cc8e3711794544114ebebd0e66b3870d1e07a30c19aed80abdb1d80a0a754a085cecca07e2540a05d4d86f053ff4f8049a06e60327629f0048af41
  | 6, 1 => 0xb677a5d7b334bc0cb0c6c284af2254e4ad7e7560a9ec2541a9bb8dcda9b3f16ca9450e6ca8bef18ba8a5ac96a8488ff0a8298665a7aa54ffa3e303fca346162aa274cad4a10c74fda0dd87ac9df3df1e9db2d4f59daac0cd9cdb76109c6d09759a6273a999dd9f1a994f6e21948e9e009329308991715b76912db88d8f58c91d8c6f11f08c11c50a8c03965e8c01d3f88a96d33e89c0bed589a9368c877dd29586a23d8c86a18bee80ffccf980f99949800a20b97c03ec477bf4df69768557eb73ec407f73a6e3e67317d14d6dfa5ab46d555b306cb1906a6a0fdda168d5cf9968c475445e1c458f5d9b55405d575b645c97c29a5c5b867e5be3ad045ade58fd
  | 6, 2 => 0xffe05e8cffd84a64fd77d00efd56765ffbfcc937fbe52acff4ce667bf295616cf225bbb7f223f341f220e528f1f08148f0f5ccfcecc45cd5eb4fad25ea5bce57e88cecfce6df2e23e5e5ea91e4296e8ce32d5690e19bccfde13be9d2e0c4c812df795fb5df04e371dca93faadb7950efd677e492d4e27b33d4d13000d3ca6918d3c32c6cd31070efd2cf594dcf82e4c7c9ace7e6c674a814c515ec3abff1611fbf65ff26bec18a79bddaeb48bcd78f84bccff323bcce39d0bb45881cbb35572cb9e556a2b690e62fb688f10a
  | 7, 0 => 0x9c1bdd469bdfa12a96800abe94177c4092cc13e3925c6e2e9257979f912c7f738cfcd7c28cf8013388352f618823e42e8715e09a8663251d82d598f581729c497cdff2217bb0036676ae97097344154d72b8b3546d380ad069e39a5d6890f3965e6e8b585e119dbf5d0e41fb5d06a59a5b7c3a935a1c091956c48a8d50fd74fb4db527d74d3053484ca2224f4bbcd94547e1077644c40fa442ab7d4b4117d9d83f6479383de9876c3cfbeaba3b80e3e334c550773452812731a80ded2f4793972c4877812acf4e2b29dfe90320a80f5e1c2d5a561c2b91e01c2883c71afd6b9b161143ed134e83c412948b9b0e310d2b0deeed580b865eda09310292090c8210
  | 7, 1 => 0xfeea19d2fdd207b7fab971d8f61500dbeab2f7e7e8c92918e3671ea8e0908fa9de07883cdd36efa1db9ef9bed929f383d2dbdfc6d2ad4b35d2502e8fd0b1d339cdeaa29bca1aedeabb78fa15b6097297b32afe92b1857134b0a92a8dabc163c1a60b8ae6a576a76fa01711039dae82859d1f6fec
  | 8, 0 => 0xe4fac21bdf9b2bafdd329d31cf7e460ec5e73fc9bc640ccdbc5f363ebb341e12b23cce00a967b5097d6da2186ecbae435bafac8c3d5622630d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xcf14024ad23424d123464
  | 5, 0 => 0xf34bab35745d03465ef47ce196cad90805d30a99017ed1f6455e9f6450974b2b4005d2b7da657cceb4025eb47d01576d2b7d0564d1820173ad74025eb4c24657ad2b40b5
  | 5, 1 => 0xe90346097ad2a6455ad960d097c64d1825d2cad7416b40d3025eaeacd0971adf4025fb07d9097ad1f1435657346097cd103465ad0342017ed307d05d2b7d9057ac1f4025
  | 5, 2 => 0xeb0a990974ae57d05d2b64b0176d2b64d5eacad00974ade4005eb0819096b5d03425ef4b6b7d72acd0805eeb7ce095f4060805ef4ceb396cad95c25d1f645116eadf0805
  | 5, 3 => 0xf1f4060974adf6485d31ad03572ad73425d307d0016ba5f4025f2eadf095f5d01825ceb402017ad308195ae57d909747d91405eeb40d097ed30a995034ad2353cad03425
  | 5, 4 => 0xd10346016b7da6425f6b40d0971ad93425d2eacd01707d90805f32acd0974ad95cb5
  | 6, 0 => 0xf34adf6516eb4ae27d0602ba5f6425d2b7d03806eb4ae46536e34adf5d06d2ba5f6426eab7d92426eb9d307d96eb4ae77d06f37adf6556d2b7d91c0602b7d00805f34adf64f6eb4ae47d06adf6d95c26
  | 6, 1 => 0xdf4ad93406eb7d307d9602b7d96025ef8d2b7d06aeaa1f6426eb5d2b40d6d2b7dd5d06eab9df6426d2b7d96026eab7db4026eab8193426eb4aea40d6034ade6575034c1f6405f2b7db6426adf6550806
  | 6, 2 => 0xaea7d9080603ad2b64b5eb4ad03496df4ad934c6d2b7d95ca6f34adf6d96d2ba994c0603ad2b7905adf7595c26ef4adf7506eab99f6426d74adf4006d2b8df6406ae07d90806eaba993426d2ba9f4006
  | 6, 3 => 0xd2b81f6406ef4adf4026eab64d242603ad1f6455f34adf4026e34ad93406f34adf5506036d2b7d95eab7d34026eab7dd4026eb4ae17d06f2b7d9402602b7d74025d2b64d2806eb4c2f7d96d2b7d74026
  | 6, 4 => 0xae07d95c26eab7d54026adf64d0806d2b7d03c06df4ad95cd6eb4c1f6456f2b7d95426d2b6503406eab8df402603badf4025d2b7d03406eb4ae37506eb4adf40a603cadf4025eb4adc64d6eb4ad03cd6
  | 6, 5 => 0x3ed307d95d2b64d0806d2b65734a603ac1f6425eb7d2b40d6f35d2b7d06d2b6553406eab7d03826eb4c1f6426aea7d95c26f37d2b64d6d2ba247d96d2b65034c6eab7d91c26034ad0340503ad307d05
  | 6, 6 => 0xd2b91f6406d2b7d740d6d2b65534c6d2b81f6576df4adf4006eb7ad954d6eb4ae37596eab8194c26eb4ad93cd6034ad960d5e34ad95cd6d2b7d92406034ad034c502b64d0805eab81f4026eb4ae464d6
  | 6, 7 => 0xef4adf40d6eb4ad03476deb7d95406eaba994c26d2b7d93c06df4ae97d96eab6d93426eb4ad958d6eb4ad034a6eab7d9502602b64d3025eab8df6426eb4ad944d6d2b9df6406eaba9f4026d2b64d3026
  | 6, 8 => 0xd2b6573426e34adf4006eb4ae06536f34adf40f6f34ad940d6034ad740d5eab64d2826d2b99f6406adf6d90806d2b7d9580603bd2b7ce5d2b7d94406eb4ae07d06d2ba993406eb8d2b40d6adf6573426
  | 6, 9 => 0xeab7d03c26f34ad93426034ae57d95d2b64d2406f34ad954d6eb4ae340d6eab6503426d2b7d34006d2b7dd4006034ade640502b657342503bd2b40d5eab7d03426eb4adb64d603cd2b40d503ad30a995
  | 6, 10 => 0xd2ba995cd6034ae97d05d2b7d92806f37d2b7d06d2b8df4006adf653080603aad03425adf6500806eab7d14026adf7590806eb4ad03426f34ae76556eb4ad540d603cad93425d2b7db6406d2b91f6576
  | 6, 11 => 0xd2b7d00806eab6553426d2b7d54006
  | 7, 0 => 0x3ad2b64d09badf4adf653703ad2b6553580df4adf6576034adf653018003ad2b40d5034adf6500180d2b7dd6406eb4ae77d955c0eab7d93426000f34ad93540eb4adf40f6eb4adf64d09fad2b7d954d7038d2b7d90180eb4ad940d6
  | 7, 1 => 0x3ad2b7d93d80034adf6585038d2b7d95d80d2baa87d9603ad2b9df658002b7d9080503ad2b91f65bad2baa47d97034adf6420180eb7d2b7d06034adf6550180034ae97d9503ad2b7d92580f37d2b7d96000eab64d0940034adf4005
  | 7, 2 => 0x3ad2b7d34180eb4adf7506000eb4ade6540f34adf6506000d2b7d74140d2ba9f640603ae34adf41bad2b7dd6507034adf7595d80eb4ae67d9603aadf6d90980eb4adf656603ad2b7d94580eb4aea64d6eb8d2b7d941c0eb7adf6556
  | 7, 3 => 0x3ad2b7d9298003cadf642503cd2b7d90980f34adf655603ad2b8df4180eab7d94c2603aadf6500980eab7dd6426eb4adf65309fad2b7d94027000adf657094003bd2b7d0503ad2b7db658003cd2b7d05034adf6570980eb4ad93496
  | 7, 4 => 0xd2b64d3140eb4ae37d9603aae07d90980eb4aea7d0603adf4ad93580034ad93405000eb4c1f6540eab7d9542603ad2b7d03980d2ba9f6576eb7d2b7d935c0eb4adf6476000eab7d00940eb4adf402603ad2b7d54180d2b7d93406
  | 7, 5 => 0x34ad95cd503ad2b7d03580eb4ae07d9603ae34ad935bad2b7d940d703ad2b64d2980eaba9f6426034adf65735bad2ba9f6427037d2b7d901bad2ba9f655703ad2ba994d80eb5d2b7d06
  | 8, 0 => 0x3aadf6425eb4adf6426eb4adf655603ad2b7d0503cd2b7d95eb4adf6536eb4adf6506eb4adf7596034adf6575eb8d2b7d96eb7d2b7d96034adf640503ad2b64d5eb4adf64d6eb4aea7d96
  | 9, 0 => 0x3ad2b7d95
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x505000005050000404040404040404303030303030303303030300000000303020203030202303000003030000202020202020202101050503030f0f10101010101010100f000f000f000f0070007000700070070007000000000020002000200020000f0f00000f0f00005050303070700000000f0f0f0f
  | 1 => 0xc0c0c0c0c0c0c0cc0c08080c0c0808c0c00000c0c0000b0b0a0a0b0b0a0aa0a0f0f0a0a0f0fa0a0f0f08080c0ca0a0a0a0a0a0a0aa0a0a0a08080808a0a0a0a00000000a0a08080a0a0808a0a00000a0a00008080a0a08080a0a8080808080808087070707050505055050f0f05050f0f505050505050505
  | 2 => 0xf0800000f080000f050f050f050f05f040f040f040f04f030f030f030f03f000f000f000f00e0e0e0e0e0e0e0ee0e0e0e0c0c0c0ce0e0e0e00000000e0e0c0c0e0e0c0ce0e0a0a0e0e0a0ae0e0a0a0c0c0000e0e00000e0e0000d0d0d0d0d0d0d0dd0d0c0c0d0d0c0cd0d00000d0d0000c0c0f0f0c0c0f0f
  | 3 => 0xf0f0f0f0f080f08f0f0f0f0f000f00f0f0f0f0c0c0c0cf0f0f0f05050505f0f0f0f00000000f0f0f080f0f0f08f0f0c0c0f0f0c0cf0f0a0a0f0f0a0af0f0a0a0c0c0808f0f05050f0f0505f0f00000f0f0000f0c0f0c0f0c0f0cf0a0f0a0f0a0f0af0a0f0a0f000f00f080f080f080f08
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x80046061049030001020806031206021c01469e144d0350010a0866031b360213beb0006210ec0ffc95e6996c6049e1c200300000008c050884041008400101009e10006010c009f495c08160604861c004000020100000c001008020200840409e10006010c009f495c08160604861c7ffa0d966b66c7efc39f7f97c29f9ecc320a00002002c06080026180c00018008d64666b1d94308c5734987b3b6ce5ad896460630594308c513488723324e42d80006041040020001000004021004020096000020104008c411408120204840c7fbb9f9cfa6fcff3efcf779dccdf1bda7bfa09866146c5efc19e6f96c2979e0c5ffc04b62bf613af43bfbab7523daecd
  | 1 => 0xc414fff9def13f0036a1966939fb61e38404f6799eb13a0036219069396861e3800460610490300010208060312060210de1961e9b2d0a9f6f5d181f0e4c87de7ffb9f9efb6fcfffefdf7f9fcedf9fde64139f98da69cf50aec157098cdb11d20de1961e9b2d0a9f6f5d181f0e4c87de040196189a290a102e4110090c4801d200019208900908102c4000080c4001120440961a9b210a0c2611180b0a4885c6004000020100000c00100802020084040da1961c9a2d0a936f4d101d0c4c03da040096189a210a0026011009084801c2f21f69e164daf57098e2e7e0f5b37831ffbffffdfefffff3ffeff7fdfdff7bfbf21e69e164d2f56090a2e7e0f1b37821
  | 2 => 0xf29ff9f5e6fbff73b8ebe7e4f5b37a73f29ff9f5e6fbff73b8ebe7e4f5b37a737bfb9996e36fcfffe9df6f96c6979e5e729b9994e26bcf73a8cb6784c4931a52cdf5ffffdffd3f9f7ffd9e7f3fffe7ffc415fff9def93f103ee196693dfb61f38001fb49d4092c103c4004482dc24132c454fffbdff13f0c36b19e6b3bfbe5e78de5f67f9fbd3a9f7f7d987f3f6ce7ff8005f269949938103c6080683d606133804460630590300c103088623320e425f61efff9fef3ff60b6a3f7e9f9fb79e3c414fff9def13f0036a1966939fb61e380046061049030001020806031206021ffbffffdfefffff3ffeff7fdfdff7bfb
  | 3 => 0xf69bffddfe6bef73becb77cdeddb5bf2f29bfbddf66bef73bccb67ccedd35b72e417fff9def9ff50bee1d769bdfb71f3f21ffbe9f4dbfd70bce2e7e8fdf37933a003fb49d409ec50bc404548adc25132f6dffffffffbff7fbefbffeffffbfff7c454fffbdff13f0c36b19e6b3bfbe5e78de5f67f9fbd3a9f7f7d987f3f6ce7ff8405f6799eb93a103e6190693d6861f3f25e69e365d2f56c90b2efe2f3b3fc25804460630590300c103088623320e425f69ffffdfefbff73beebf7edfdfb7bf37ffb9f9efb6fcfffefdf7f9fcedf9fde729b9b9cf26bcf73accb678cccd31b52769b9f9cfa6bcf73aecb778dccdb1bd2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x84000c53c756a00a20180320378000008aa10cce2008080a0018009bb60000a0355ef331df57f4b1e6000f6449e180a0111493119a4454b1a4000a44090180a005001131df57f0b1e600036409e180a004001131d757a091e600032009e100a001001120180150b1c6000044086180003effe2bde75fac0062000fbbc1e00000345ee211c756a40020000f20418004103ffff39d68ae5df008811fffc81ad0003ffff39d680e5cb000000fffc80080001914939d08045cb000000adc0800800001001100080050b000000044080080003bffe28c28085c2000000cdfc00080003effe2ac651bac0042000dbbc0e00d0226eb6462653ba340432b6523d2ec5
  | 1 => 0xf5fcaa10cce20a80b4e19fff09bb61e7f5fc0000c4200a0034e19fff000361e7f5fc0000c4200a0034e19fff000361e7fff45001131dff7f3f5ffe7f36409ffffff7bfff3ac38a95ff5dfe7fcdfc87fffff5bb5938c38a85ff59de7f8df881fffff4100112018a153f5dfe7f044087fffff4100110018a053f59de7f044081ff2fd41001100188050b59cc490440813afff4000112010a103d5dfe7f000087f7fff4000112010a103d5dfe7f000087f7f5f4100000008a0536419e7f044001eff5f4000000000a0034419e7f000001e70a0bfffffdfff5efcbba4180fffff818000bfffeedfef5efc2a20180ffff7808000beffeedfe75eac0a20180fbbf7800
  | 2 => 0xfffc0000c6297f1a34ffffff00037ff7beffeffeefff75fae0ff77eefbbf7e52befcaa10ceeb759aa0ff77ee09bb7e52beff55eff73df57f6bff77eef647fe5abefc0000c629751a20ff77ee00037e52fffcba11dee38a95bffdffff0dfbe7fffffcba11dce38a85bff9dfff0dfbe1ff2fdc900198c188058bf9cd490dc2c13afffcaa11dee30a90bdfdffff09bbe7f7fffc1001d6218a153ffdffff0443e7fffffc1001d4218a053ff9dfff0443e1fffffc0001d6210a103dfdffff0003e7f7f5ffeffeedfe7feaf4e39ffffbbf79e7f5fcea10cdfe7feab4e39fff3bbb79e7f5fc4000c53c7f6a34e39fff320379e7f5ffbffeece28a85f6e19fffcdff61ef
  | 3 => 0xfffd9149fff9ff5fffffffffadc3ffffbffd9149fff9fd5febffffefadc3ff7afffdbb59fdfbaec5fffbdfffadfbf1ff2fdffffffdfffdefcbfbcdc9fffff93a2fdd9149b9d9ac45cbfbcd49adc2d13afffc4001d73d7f7a3dffffff3203fff7fffcea11dfff7ffabdffffff3bbbfff7fffc5001d73dff7f3fffffff3643fffffffc1001d539ae453ffbdfff2443f1ffffffefffffff7ffafdfffffffbbffff7fffc4001d73d7f7a3dffffff3203fff7fffcaa10ceeb7f9ab4ffffff09bb7ff7fffc1001d629ff1f3fffffff0443ffffbffc1001d629fd1f2bffffef0443ff7afffc0000c6297f1a34ffffff00037ff7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083800000084140000004208000000210300000010810000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308380000018414000000c2080000006102000000308000000014424000000a21000000051050000002882000000144040000008212000000410800000020828000001041000000042120000002108
  | 2 => 0x6882800000304240000018210000000c1070000006082800000304100000018204000000a10400000050818000002840800000142000000009104000000408200000020400000000c2120000006108
  | 3 => 0x2608480000130420000009820a0000049104000002408200000120408000002420a0000010105000000708480000038420000001c20e000000e105000000708200000038408000001a212000000d108
  | 4 => 0xa06102000040148100001098410000084820400004091028000203081000010104080000805204000040210200000144414000009a212000004d108000002688380000134414000009a208000004d102
  | 5 => 0xc2690200006124810000302440a00018102050000c0710400006038814000301c408000180c2040000c0510200006024810000301040800018052040000c0110480006008820000300440a0001802204
  | 6 => 0x1c021020000e008824000700441000038022050001c011020000c1208100005090408000280c20400014041020000a0148100005008408000280220400012061020000902081000048044080001851205
  | 7 => 0x202490200010018810000800a40a00040022050001c289028000e130820000709240800038482040001c091028000e040814000701440800038092040001c041020000e018824000700a4080003804209
  | 8 => 0x2a0710280015018814000a0a240a000504d2050002807102800140188140009098410000480820400024029020001201082400090084080004448204000220510200011018824000809a412000404d204
  | 9 => 0x9a051020004d024810002681040800134042040009a0110200049030810002480440800058512050002c2690280016130814000b02040a000580d2050002c0610280016014814000b00840a000544c205
  | 10 => 0xaa0110280054034814002a00440a001440e208000a2061048005103081c0028818408001440a204000a204102000510088140028804408001400d209000a0069040005002481000280044120014002204
  | 11 => 0x1a202102000d100881000688044040034006208001a003102000d0014810004a80840a0024404209001220210400091008810004800c4080024005204001200110200055040814002a81c40a001540c205
  | 12 => 0xd0a20118286810038c14340800c60a184544c3050c0a20718286016144c142c48808612141340a3040a09a0318200115008814008a00c40a0035404205001aa01102800d4018814006a00a40a0035002205
  | 13 => 0x6a00c0518235006008c112a0201c612594500d3052c82c0818296416034c14b20801c60a58034123052c01a071829540c028c10aa06004608540240e3042a0120618215009008c10348a00a60a1a1440e305
  | 14 => 0xac8a201182d6006040c16b00301a60b190080e3058c80403182c6006038c16300300460b15030483048a09a0498245006024c11aa01014608d500806304
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 63 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 63 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 63 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 63
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 6 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 6 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 312
  | 6 => 1448
  | 7 => 490
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd841fc6e073be79d80b803069bed4085c7e102257c681e853c15ad33c1782d82301a91e1873dabe0cd058fa07f116d7
  | 5, 0 => 0x2ed2e9992e4918cf2d6a36fa2d61c35e2b78ff5f2b66eb112ab7311f29cef798296b4ef328a1acb627f89be127e2e438275e2c7d272838382691c99226595629248a2cdf23b8e7c923932bc023642d602328b4a921c842af20f430e91db5a8e61d416dda1d19a5cf1c84e2ff1c7446181c2b91e01bef23a31bb65f6f1b5f8a3319639ebe190361a018bad5631817b20a17e54751172aee52153ab51214a9e6c414554aac137fab07132af3301327eeb413261ca112948b9b11794544111d754b0f0db0d20f0260ba0e60bc6f0e21da3d0d23bfcd0d22ddbe0c2fca25097b85a208a3d7bc076b6779072a3f9a06d6500604cb4afa0401ffd102ecdfdf02221756
  | 5, 1 => 0x5c02235d5bf860c45b0e08415a79adde5a6d9cae5a59846e59e3a934593b2e4758ae61405889691b5714e8c756fa597156e2b48956a38f12568d1b795688317855537fb853839bd8533bab755304e64f52f4abfa51b6f9c15149bbc9512fd6d74fa3e2984e9eff134e91cb7e4d3053484ca6f86a4b55927d4aed68e948d23f1148aa150947615f42467be4b745918c34454ff22944c40fa444739df9444f65a64331e53342e6b307421f50a941109f6c3dbf2f683dacd5ea3c6c8af63bcd3fbc3bb1f1713b80e3e33af1b5ca36d7f7993670acf6356337f034b4210633670e37330e1c3b32626a8a31a80ded3053ff792f4793972f3c413e2f2af60b2ee01acb
  | 5, 2 => 0x9a6063149a5aab7599eaee5998efb2e29858c6619833b506960c4c249558626093f6584b938ac9cd934b3ea1932930899322ebdb909da7f38f9fb3708f3275788f1e465d8e301e7e8c76503c89db0712895444818846192388352f618823e42e8663d7418663251d85578475821e38ae81ce20877f672edf7e0e4dc07da66fce7d0c84ee7b80356b79c4820b79a1ca5076e60d3a76ae97097609c69373e6a3e772b8b35471f4226271d810e26ffdd8486ff629eb6f6025416e0e52e26c12cc736b6c26ec6b6876a86990b5fb68c8678b6671eae8664d23446608fc0b63ad5186639dbf13637d3f3b62800bf25f31ca3b5e2691165e211c1e5e1c458f5c0ca45f
  | 5, 3 => 0xd21d54a0d18e2ce1d116a616cedca1c3cbf71b21ca3823bcca34ee11c7e357efc6d37fd1c553e984c430d532c3442fabc332a3bdc2e560eac23b53a5c144b108bf827e53bf23e916beb17ac5bea16e34bdd533c9bcb223c6bb78fa15bb1f23e1bb045017b9489cb7b93c00e6b91cef52b837bd1db6ca9f55b6bc1f49b677141cb65a9b80b6097297b4bba7afb04e8717afdcdf21ad68e4ddad570339ad259767ac7045f3ac511555abd64e16ab2b8b6ea934feb8a8a5ac96a708e9eaa6e3b4cea576a76fa53a3932a444d7e6a3ea4700a32d1a32a2aeb44da21bd582a0ce59809f57831f9dfa7e4d9da0603b9d8d40559d0e409a9bfa88d89bdfa12a9b90bf0b
  | 5, 4 => 0xfeea19d2fd0498affc8a2af3fa776874f9042fb8f8e44062f796085df4812d41f3275baff317d20ff1eeeb6cf1aec0d0efe165b0efd01a7defc7ca65eef14acdeece52f6ee68386cee0f5b6cebbfd0e8eb3032e1ea4dac0de8709c7ae70daee6e4cc6e7de45e0c3be3c4c36de3a499fde05e07a1e02dca18ddd52a9cdda42135dd9b5602dd347b80dc3fc189db1aa7f1db159aa4dad06591daa05a4bda64e9a3da4b4e58d9a88612d96f0905d91c5dc2d8af1fcad7dce10dd6c12d15d677e492d5fffacdd584721bd4d13000d4a0a80cd3bb9062d37a72f7d2bf9ea7d2ad4b35
  | 6, 0 => 0x901260308e013d808da61fb08a031c80874a9a608383f6907f3651c07cc46dc0776e76e074a470c073c1a1f0700501406cd22f406b4a15706a4f58b069897850658a6b006579a7d065734db06476028063ff75905f8c1fb056cd5c005616578055960d80551f82605294d3604e71d7e04d8043004b207f804ac6109046f30c0040f2ac003f0469503ecae35038420d203316f3d032722fd031416500313938302d5aabb02cb5f3402b6be6902a61d4b0294f83d0291afc70243d28b021abb52021146ca01f75ba501e47fac01b062c6019e4829014c0b05010a35cf00e50a8a00c8cbb400957d07005be59c0055e6650050dc39004112e0003f035a00332a44
  | 6, 1 => 0x14554aac144346f91418201413eb84a913e1e8cd139c3db213731bc4136793af134e83c4133e03fc12fd0fa812de679412783b19126c4ef7125ffa72124e5c66122b0b5311ea0a2011af919611795a4f1104c11610e3ee1610b7458d1097565910262df80f92c8ef0f6570cf0f39ebef0f3661320f0260ba0efe88930e614a540e60bc6f0e572a460e4e90a90e310d2b0dcc620c0dac389c0d874cda0d6ebd470d28ef470caa99c80c61a4120c3d95280c3d23900c38be990bfe31b40b7b35cd0b70506b0aa6ca250a9293bb0a91ce750a7c10cf0a4ae2880a46b3ea0a3568b70a0ed7b90a0bf77509d6099f09ca308909b1205a09276523091e0dfe090c8210
  | 6, 2 => 0x1edfc0371eb61a391eb258871e9259a21e8d83131e56de081e2e0d1b1e2d61cf1df125b31de947ad1de8f2771dab1b571d828aee1d70b7a61d5d66971d1f70ae1ca126e01c311d641c2883c71bf81fe71bb3d9c91b80b92f1b74ee211b608fbf1aa538101a67f7231a644d731a2042c619d56eae19d4347c19cf690419a710fc1977b680197221b919692a42194266c418f3d89918d0f23418a3deac18918f471890925d17ce322617780f8117694329172d69d017172a3b16ee3d4f169c3030169803fe168167b0167f254416455ccc163c2190162900c915ccc0cc15c52d1b15a1cd6e1548b9f21524e27914f67cce14dd986c147d4920146df2b714691c28
  | 6, 3 => 0x28e3934428aa4f66282f8be9281d0f6f2791ed1b27882bf8273e44c22699a8ff2695f9bc2691c99225ea48ac258680452529cf2d24ad098f248bbf1a24235ad22410431c240b6c8d23e703fe23d8b0de23c5c68023b6732923af95f123ad893823899f8023826cce235985902348de19233a1b8722f9503d22e0944b22e0546122cda0f022bd7f9b229a83b0225629cc224e8d6b2229f4022228958c222715d5220bbc1d22023d2821b99f9d2197c5a4216da0792148cd0b2144faba2100ed8120c8796c20c4226420c14186207e637520468c92201e22751ff83bf71fd327d51fc69b7f1fc0070e1fb09a1a1f5dfbd61f5925471f46ac961f30f4751efd7a61
  | 6, 4 => 0x346ee1de3416765833f7029633dda83e33c8943e33c4d13033b3b60b3396f5bd3377e2b333656e84335cd4e732ff06fb32ed33b332baaf1632ab765b3294e275327ff2a131a4d21a318a861a31749bf43173061830b0ed9d305f391c304eb647303841552fe473302f8d0a9b2f7919012f2b822e2f238d092f21f79c2f1241d62eee9dc62ed2e9992ec8de562dec53182db8c6b32da3d0452d9376182d5182c52d108a832cf47e7e2c9e4a622c994e662c4877812c089b282bffebcb2ba2c2622b9275932b78a3ef2b787f182aa970922aa15e862a504de02a4967b92a46a1f92a29c1942a1381ff2a0eab7029edc5f629e8ef6729d664f229ccd3fb28fd76b8
  | 6, 5 => 0x3fdbfbbe3f6479383f60ea063f35d7db3f22f0e13eb185633debe11d3db6d7b23daf5b303d8a7e9e3d8976753d5622633d41e4f83d3291cf3d2dbb403d11641f3d07e0063cb40ec83c2242ff3c19786f3c0e5f793c046e2a3b80e3e33adf63a63abdf0a03aa8d5a13a8e2f413a7bba8f3a65af693a31799b3a083b273a075f1039ed407039e3e82b39e1dfc43963800b391adaf5388bfd1e38685b0e38577b583801582138009b2537f5f1f737b2b495378322a737454767373ca02136ea1c863644f579363d7ee1363550a7360681293596db74359204e53589534f358590413545f5b93543178c353c831b350faa3434d8af6d34d5a15434c550773482c89a
  | 6, 6 => 0x4bb1ccb44bab0cee4b9cafd54b71b2034b11a8f64afd35bf4ae212634a0f375949dac67449b0f2f2497e799e4945f82c49414d3d493e937a4917f17f48ddf57d48b9f726481d80c648115e8247f4b12447ed8be447e1077647e0507d47d8612247b56ecb4791c5ee4777d1cb476b39a24766bdaa47650536475e27d447490c79474761fe472c593846dceed746a6b790467be4b7462120fb45dc1ecb45c41205458662524586417e44e325f044ded380445b5f664449c24c43dbd31b43947e86432b960542cdfed242ab7d4b42951ab84270fa8b4227d9f24208fff341ebb1ac418fe6e0413cdcac411f3e6f40f7eb37409fa29d4043c02f402c8c3a3fe17050
  | 6, 7 => 0x5674674456656bd8565420a5563f839455c46cb7556e89b054ed644f54dabbbe54bfde7a54becfbe54b253e8548bf8c65461b31854303bda53e85fe85361ed29535db362535478315342b099530515575300bc5552f7367052ce356c52c357c252aa374d52900cad52845c13518b372d5154eee25150a8e3511be4315105c44d50f52e1950e5c95750d2d96950b95ac150a5782c506ec6e65067279d5060f4c84ffc27244fd2c3cf4f71fcbc4f674d0d4eed7ac54e91cb7e4e8861714e47c7014db527d74dad310a4d9aca5f4d7d17324d6bcbff4d4aa0e14d3053484d23160f4ca9105a4ca6f86a4c6505174c6215484c5dc86b4c54b94f4c2c72734c0a5664
  | 6, 8 => 0x6163c51761423f3f612788fb60ff380460cce7b760be492c60bd697e60784b95603ee37b6037471a5fc6c7c15fb324ef5f99a3845f95c87d5f5e17b25f48742a5f0d46445efaf5ab5ee4a8225ebbbfa55eacdc135e5ad1ea5e3a34e55e3673335e119dbf5dcd21f35dc0a5215d4caa995d2b39105d15bada5d0e41fb5d06a59a5cf7d03f5cf069f55ce7b5af5c8867465c5a95315c4348035bf860c45bcde4b55bc7f28f5bafac8c5b7c3a935b5a05995b54f2e65b3b780c5b361aaa5b1a7daf5b08402e5ae0715f5aa5b37d5a5b9e1859d2667e595f64115943dfdd58e7b96a58550ce05813fbb457a455ff579f7f70576961fd570c62ed5699bb655698ca58
  | 6, 9 => 0x6cee51a66c14712e6b5372b76af1cfe96adaada16abe8f406a963e496a2b0f546a0ac8bc69d4a58c695a7f9e68de693668daa628689a5c57686a5043682e6a12681c55f067d7138267c1cfa367aab76d672d9ef166fabf3d66e5f27266c028b966bc1cb766ab59c6668c46c96687703a6671aa26667079e86635d6ce6621170e661f6d8b660ef8f465e3a3aa658c647165878de26578a331655ef8d46521c88b646c32f3645c75b66431d15f64112fd063ef833263dc1fb063831814636b1eaa6366481b6365cc796353ac586337bb3c62f66a5662a2143262834ec4626757bd625050946248b433623b2fef620d532961d22e4b619f2cd8619a1df16186d271
  | 6, 10 => 0x78a69db278a2ec167872e6637846c1117826856477f3bccf77bf20407799f4fb774eaa58773851a776e22d0576cd590576ae970976a4443d7674b6cd765bf09476164d0c75f1125e758a9bd5750d6dfb7504d45e74fc75fb74f5078874cfa66074b0ecc97468ed187464168973d9bc327361c2ea73499e007344154d725bed09722947fb72143ea771f9652871d316c871c6c122716ad64a7129e67071250fe171053fa570b4b304707312527068ac50704fc10a704a801c702fb8a06ff69e666fd7207b6f9eb6576f8de01d6f267e8c6f25a8f66efe234c6ee73d616edd81b96ecbae436ea1ab9f6e9211f76e5704456e5160eb6e2441e56d9c1d256d129f84
  | 6, 11 => 0x85fbd3968515a6e084cf81aa84a33dc98440437f843c374b8439af0e82d598f582b5ffdf82a9e1d48291771f82321c3c8225c3c8822200ba820530d381f9ef8181729c498130fb4080fb9e5b80f211ff8094ba188031056080252e858012ba567fe38c407f8a982c7f6ef0ba7e6b1a5d7e6600e87e1851f97da240927d6da2187d434a147d40a7707d0d91217d0c1f4c7ccaf6617c6460c97c27d5d37bf0a5a27bb1ae3a7b9be9987b85c2767b8414f17b5c8d817b515a687b360c1d7b1e32797aa5aef67aa531067a9e44987a6872bf7a59ca247a511c1779e8bef979df388979dc0d6e798dabdd796eebac7927fa5a78ff942178c6313b78b7157678b43749
  | 6, 12 => 0x92e31c7992d0ea7292ce6ccd92cc13e39257979f9054c1e3904291b4903d756d902ca0f1902992d8901e14b38fb3395d8f58897b8f27fd448eb64bc58ea0b3598e73d1928e32e6f58e2319bf8dcd8a558d6d6b188c8aed638c5ea9128c57ef338c20c04a8bf132da8b939b4f8b8e71108b817de68b65d0e18b42871b8b268e888b1e06998a4c226d8a46821a89e0929689ceed6c89bac38e8993520589350d9e88c38353886da772885445ad883e11d2882e2fb58828babd8823e42e87d883a087b2e2e48798d8878796b248875e1704874c40ca87362d318715e09a86cd272586b4aae2869040bb8687e30e865af4d586312f11861a5b4086063a7585ffff63
  | 6, 13 => 0x9c1f488e9c1bdd469c045f1b9bfeb7769bfe256b9bc2aca79b96d74d9b1bb5e89b0cde449af512d39ade20459ab4da3e9a6842819a4eab9c9a4bfdb799fdc88a99b8b35899b0ac3e99a5d8d79967c3e09905c1eb986a25179840c9cf9823c797980e227c97ef37ec97bcd79e97aea6de979e7cc79799a638979816609758390297481dc096d30ce696c7e9bf96ad774d96800abe966e8e0c965a0c089607701d95fb970795f9bb0a95f88d8495f5af57958d0fae9588391f9560084d950bc87994a61024948fdb08948e53489462ba9d945d20f3944cfcf7943b4790941697e99415261493dfc3e193cfa04e935f27f7933509f593328a6c932cc93292e607d5
  | 6, 14 => 0xa7ee6aefa7c109b2a78dbd31a78636c2a6db7267a6d39c6ca6bbcd35a6a192cda69fc1e7a69ca420a6995da1a62f7472a61b0447a60b8ae6a5f46e81a5d8777aa595bdbba58d6115a5591f9ca50258b2a42f900ba3e7da8ba3af6302a391894ea34ba89da348a2a8a2f0911ea2b993e7a27ed772a1baec9aa15debdfa1394498a0aaffbaa09dd9d8a09c58cda08b4f63a0864d43a050116ca0171103a0134f4b9fcbb4ee9fae08279f8e981c9f4c7ec69f1042aa9e4fcc969e3ededf9e3d16699e3a08509e30911b9ddc4ec19da0603b9d66a6939d5a2d559d54ffad9d1f6fec9d0ef0249ccc103a9cc8bcd79cb2a93e9caf53bc9c5794769c49d3fb9c2bbfc7
  | 6, 15 => 0xb19e50e7b19561a2b1857134b17d7fd4b17aa178b16b7a71b165b5a3b1591820b1518b80b0a92a8db08a9207b06b75e0b0249487b01bb922afe4be8eafdcf8fbafd2b5e1afab2d67af91fa99af415530ae59fc0aae341e43ae163d04ade4f252ad6bb3f9acd4b50fac4f88f3ac4bc5e5ac4ac59cac46ef56ac4465ccac3e3dc0ac24f7dfac048e53abf801fdabf16d8cab970bbdab8a8bc5ab783342ab6a3a31ab4d997fab1bd72aab1126b5ab059795aabee991aab8b608aa7d7eafaa0c5715a9e199a5a9c97904a99236cba991a221a981c8c3a98018b1a974f90ca967b509a93c2c66a92371d4a91798bea8d44127a8af0679a872b8fca8680696a81e7703
  | 6, 16 => 0xbde482a3bd92686cbd3ca894bd2a8a7abd24d668bd0d2cfcbcfecb9abc640ccdbc5f363ebc4c0229bc1dcfc6bba6faa4bb9b94a6bb466b4dbb341e12bb2cc156bac25656baa54692ba172355b9ec5b28b99ee04ab99c19abb997431cb93a1417b92ec065b925e4fcb8bf89eeb8a9ab4ab86d0d2bb86c2af0b8510232b81e5a69b8025fd4b7d428e0b74e985db6df0ef9b6d6d500b6c77fcdb69714ebb6891b2ab6765515b66405b0b65ba012b61a55e5b60789a7b540f8b3b4e370a9b4b6e6c6b475cf24b453c10cb446ca96b3d9cc0db3b99276b3a280efb3785050b358a598b35399aeb32f5102b2e322a0b26c6766b23cce00b235bca8b1ea967db1c33376
  | 6, 17 => 0xc999f352c9930639c98d3df3c95f92b3c95f21bec944d981c9394684c8d85f2dc89fea0bc85d4f38c7a7fedac794def4c7766985c73faf83c73715e6c72311b3c701ed41c6d6ab4bc6d5942dc6d48c04c6d3aed9c6c190bfc69cceeec6907778c6335e66c61b0191c6080e36c601265cc5e7f1edc5e73fc9c5cddd7ac5bdd40ec5a11094c57fee42c5597508c4bd01d4c425224bc3d9274fc335e68fc3346c33c32c531dc319ef88c2f55b28c2bedce5c266b725c2606500c1de2ef0c1b22030c175fdc1c14110b2c0df3078c0885b81c0304897c00f0ebcc00159a9bffb0bf5bff9fabcbf20900abf0d6f43bee59579bea99b95be863be8be2d286cbdea1b94
  | 6, 18 => 0xd7745f4bd7024a1fd6de7660d635f13fd60c2cf2d5f3e1d2d5e63832d5ddecb5d5afe01cd582b8dcd580d00fd568b773d4eb5da4d48cb3fbd475e7e2d45f1297d45d1269d459ef53d3e274b9d3bc4a13d378f4fcd35a4ce8d32cb134d32b1073d30ef984d2faac93d2dbdfc6d2c6902ad2ad4b35d289a909d27d4aa1d2502e8fd12376b1d119a7c2d0c2e75ad0b1d339d0a93d63cffc0d20cfc6ac60cf7e460ecf5cfc83cf47125dcf41d7d1cf3f7905cee91731ced6d9b0cecf0dfdceb3a6d8ce78ea63cdd5338bcdce5dcecdc14d5ecd4b8f6acd406720cd1a5649ccf19c38ccb652eccc235e2ecc0d623ccbdec72fcbbfc493caf02a97ca3362d3c9f28bff
  | 6, 19 => 0xe2704521e26f418be232cef9e1c4da61e1c0e00ee1754227e1706b98e123f4b2e09d6069e0908fa9e0800fe1e0679121e045536ce038572ce02c7f6ee0232248e00f6a0fdfe30ab0df9b2bafdf90684bdf75aac7df2963f3df1fc684df182a23df0f8246df09ba00dec0696bdebf3c74de9e3e57de90f6c8de6c021cde52f39edde4a96eddd9cb45ddd9623eddc4a83ddd8dbf1cdd329d31dd068bc1dcd3388ddcad02b8dc5a9503dc3e0cccdc2d8da2dc1ae5c0dbb40069dae3da88dac958bfda9c281ada6aaa0fda5625b6da4043a8da162a98d9e47dc0d8966b95d87c835bd87aa96ad83bbce2d81dee5fd7ffbdbdd7dce10dd7d3da5ad7be1cb4d7923d28
  | 6, 20 => 0xed50258ced3fcde0ed3d852eed3a98c1ed369c59ed294d8eececff89eca4aa4dec94cabdec949191ec7fa74eebf9ca98ebf51ee6ebc2586cebb26d4cebaa2f86eb8db9c2eb7e4c23eb688e7deb57be99eb1d174aeb1b74bceae53380ea899a93ea37e736ea36db3ce9a14d7be9282ea9e9203f3de8e28ff6e8ddb967e8c92918e8b91964e8a92d41e8585bd3e8075f5be7d27049e7b2a13be795a797e79171ace749b6c4e745245ee6b9c265e6b8a1d7e697c028e67e7a07e660c62de6256e65e5eff72fe5c53092e5396fcce519d867e4fac21be4f2db4ae465933ee45d3440e459a6e4e45355bde3c13129e3a67ee9e35c799fe2e8438de2cb21e3e2706806
  | 6, 21 => 0xf8e44062f8daae39f8d91680f8d8f5acf8c01b92f8703af2f7fa9e89f7ecc12ef76e710ff6a070bff68f258cf5fbc083f55599d6f5460c5af54135cbf5155268f4ca37ddf497fd62f4925bacf48f7b68f48c7e6ef46b40c1f43fc25bf43ce578f43b0172f437e241f41eb0f0f3cae542f3af46b9f355de4bf3449318f33ada14f334247ef2dcc044f2b8d6b8f2a788aaf220b76ef1d06bc4f183d407f156120ff1098be0f0ef951df0e10132f0dab8cef0d4d936f09d9971f045d4ccf042964ef0348999f006c2f6efd2a1c3efb47e92efb11277ef6921baef56d08def498f59ef161545eefbab82ee92aeb3ee762d9cee73ca88ee2cc0eaee0b37b1ed61a48a
  | 6, 22 => 0xfffb8071ffa76d7dff5097f8fef176aafec5e685feb6a7d9fea846abfe337613fe32bd06fdfed752fdea1358fdd207b7fdc187effd36a623fcd1e059fca8f114fc80537efc30a9abfc24f33ffc141f36fc0ac34afbe2aa0dfb8f7a26fb677209fb570f74fb20df01fab971d8fab5ebd9fa9c2bf6fa91ff5bfa8d28ccfa6f5757fa64342efa0d3848f9ffc893f99a68f8f996c049f9905c5af96210a0f945a25b
  | 7, 0 => 0x22e0944b21f45fcd21eb28ab2169762d21649f9e203987721f67255c1e4484171dfc70dc1d5d7cea1c311d641a4d736b1a14885b1a0fb1cc1a053ebc19da406219c45e5418e499a017d2f667177e87ac1742376016d186f8163fe2eb15ba0beb14ecd21f148863f31468f87a1464c7e813567e6912b0cbe0125ffa7211fc396a11785a7410ed2df110e85762109f5ec71041971e0fbd3f360f0260ba0eb3e30d0e6d31dd0e6d1e690e5af45c0cc750e90c3a6d980bbf8ee70a435b17091bc92c091720e50911589f07e169e40718309706b4a15706a72c5f0657c9850645ab6b0620e99a058c315d0489176f0447e24702ba013b029e0a3401e47fac01dfea10
  | 7, 1 => 0x3e70bac73d5622633d4ba73d3d45a29b3ce606333c55fb053c1cffa13bc27ef03aeb8cb53ae318bf3a9ef4f83983e33f396d0f6e38685b0e385ec8e537b9a1d8378eeb79370b87d33706b14435db991834996d143483af6e344e528934244cd3341676583413961431bbbe553107eeb33060454f305ed37a2e16c95f2df7e5342dd9fd012dd52a4b2d67b4132d2ec19c2cc19fda2c1b9e9a2c18e5692b7939922b11d46e2aeca9292aca779c29ac770a299f5f7028a459e92784bbb7277fe528271756642654ccfc2652d62d264dff9e25f3c55f2522e77224bd8a782476f5f62474b238246fdba9245bffc0240f300f240767322344c37d2329e705231b1766
  | 7, 2 => 0x5a42a6b55a1cbe7159f7ac1559ec11cf592b2ba858f63c6558550ce057da183757aeab8f56c9611c5599726154a8fd2553f5649553f08e0653de03915391208553660379518fca9750d7a08f505612b1501b71054faa48a44ee98b7b4e066d0d4d507cb84d0b67864c71e21e4c2eb4744bc13e3c4b9dde8f4abbda994ab5f99c4ab1230d4a25c1144a002b7b4989f50f49860ae1495a244b494e4b35485e7ca748534c1b47f8c45247abd11a472166914638bc034543429c44a5189044a0950f43fa8ddf43e9a7ca437f551f4370c8e142b589e942ab3da9429830fc423859804238069140d654c540d17e3640bef3c14086c3e33fa6660a3e9b48293e759156
  | 7, 3 => 0x7c8bfab27bd9fea57a007ffe788f6c317797f1807784b5d1775d86a7766ca3b675b96b53757f62b27504d45e74be4a5f7493c4e0748c7dac73f2fc8a7361c2ea734caeea7348ebdc727426a7721fbe9c7218fd2171fc4fc36fe1fc7f6eaf9cda6ded187e6decaa006d7f33c86cd59d716c78992a6b848a006b26dd0e6b1f38d569c0e2516993399b696d0a136895ca25670c46a4640fd9c6640d73a7636b1eaa63526a75634d93e66319122062227bba61f7de6b61acb03861a4e52960f1bb25604c94185fa23d215f9e7a135f99a3845f90f1ee5f5742815f4ab62b5f4421ba5ee04e0c5edd3ff35ebcee5f5e63dae35dd032dd5d6d0d235cf4d2525af908cd
  | 7, 4 => 0xa3954a7ca30732c0a2bbd5e8a27a8502a25b8bc3a24e5fb0a1738f4da15648f7a10c80aea0863de99f150c9a9e90b7339e6661649d790b7a9d513c9f9bc0aa169b069df199e6bcf1997946b999132926990e529797e33a6b961dd61194c62ddf93621e3d92e607d591e1053f91df4387907948c5903d756d8feb42498f8041d08be91fc38bcce9078bc0cecc8b8e71108b2f279a8a9449448a8f72b589645a89895ee1208902944a883e11d28816384d8749fe0e86ef544e868989578616d16285ffff6384d4feab8420fad982fcbece82afb0b181abf49e81a71e0f8114018c809e4398807c05e3806d0a777fad04137f60166a7eb9f2877eb2c7de7cb1d5ec
  | 7, 5 => 0xc4539c56c3c051f7c1c86a5bc1a9de74c1a61b66c1a144d7c0b515ecc0762cabbffd4df6bfbccff6bf94ae4dbf8fd7bebf67a6ecbe913716be64bf92bda93293bda45c04bc7943d8bc5f363ebc4a4808bad0695abacb92cbb9e1b98ab9cc79abb9a07a9fb960281ab8ac1506b82ab85eb7fd9d69b66647b1b6285ee9b5f8d179b56d6f80b4a3fd61b45d1aefb453c10cb3e83135b2373e51b0895a51b038cdb0aea9c3a2adcb6826ace314b5acde3e26ac985689ac759e7dac70c7eeac2d6267abb325faab45afc2ab29c3e5aaacdacfaa42a9ecaa1a58f5a876d14da7d41196a744ebc3a62f7472a5a38837a566c7cea4e31380a4a5e337a477e773a3f04d9f
  | 7, 6 => 0xe63fe7e1e57e4783e519d867e4dd3a48e444800be2ff063ee2cbcd2fe274abcae2730b78e178226be13f0746e0e05175e09e1052e0633eb1e021f484df9b2bafde77c2f7de315142ddc13115ddbd1ad3dceac13fdc502ae6db824017db1e1da6da90f8f0d9ec5d2dd9921e6cd7bb76b2d7735298d6f0947ad6dc53aed6572792d64c046bd57ca830d579ca03d50c53cbd4c054a7d413f5b4d3d117a3d39940c0d2b6a518d1f6c33cd1d8a209d0c36bd4d01a3397cfacbd5fcf1251a3cdf7ec3ecdef792acdb701a1cdb1a519cd442ee1cccf1c41cba80f32cb523ccdca6f9eefc917e149c7a7fedac75c9e4cc6d05b76c6c04e3ec6ba47ddc60bfdbac59e75ec
  | 7, 7 => 0xff7f26a1fe8f0ff1fdf0d62dfdedc52ffd804ef7fd61eb87fd5a6acffc9147a8fb2b1550fb11fd5bfafda435faca85f9fab0dc02fa4921e0f8151d1ef76bf9e9f6a95330f43b0172f39a6816f3959187f26a795bf1474e22f12da906f128d277f1098be0f0dd32ccf0dc2aa3effdba4befef908cefa8af33ef6113a7eab7ce76ea42dbb7ea3cd0b4ea1dd9a0ea01995be987dfbbe88e5102e82b639be7ec2142e75c6b78e7066a39
  | 8, 0 => 0xff8168a2ff13f26aebb17d13d44a488bb5f0be629d544d899374a8b29113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf314446f531233023a104786800f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb80ac92510ddbd0ac920dd0c
  | 5, 0 => 0xeb290b27b76ddfe24332111232aaeac85bb8dde1cb1c11026ed3856d51c70902526fe31f0c3aded6e79c70206e60d9165205d01c000f0cbd3627deca6e126edc
  | 5, 1 => 0x82e67252850adeb87ad4e440e0e3260aa321df5be0bf6529d26dcd8dd7c737e00ce2e553e277c7374d26e90bdeccd24711b2a1b837d3270a36d35a254b25005b
  | 5, 2 => 0x10aa10da6dac0a2953d600e5265bbf6572260b530bb776c66ea6bc53b8e0d50b205310530bae00d47c86a1d55bdfb729161ca31c036eace4bca132b72770e811
  | 5, 3 => 0xe111016e0baa02216d52e2000b36acd50cb8d6bd20255d4321dbd203890002d1b8b90c6e3610292135b8dfd2d5e60ae46cc8031c296d52e37240e826c7d37b09
  | 5, 4 => 0x5c295b1b03cf520910270c372c2236d4c9520b021072c852e4a46d2532e181000c25e16f3e5bb72210d4084026ced6d84ee3e7c84e2129c5
  | 6, 0 => 0x37bc4a079b20b408bb6a009fa54b112e643636be1132590020018868205475337a9f6b7e6164505f2010025f02687358372c95032a01369fa92007ba19004341
  | 6, 1 => 0x218064030f00b3215a69b3288006c326029a4900ba6709640f206d020105bc2c375750c010006418a7507929500101020471b757644368be07750f0d0083a551
  | 6, 2 => 0xd110f02016878b59f36100600533703bb774b00112d0b00201158119b36084a640d7504290b069f576301a82c45002c370257629f9d025f43411102a5b46564
  | 6, 3 => 0x3f0f218707642159302007a0b50a4c0802010b63036a2006590484360721960208092c837f1d645743085704500000030c885859206db7646b49086f6b285903
  | 6, 4 => 0xfc4200f6e0b58a029361007724f080b7100570603b7080f2037bb57996855be28112c203207029b559b02685a7ea90fa99e2c073701b643291511706e6d0226
  | 6, 5 => 0xf77061043a9a9028059501e8015119f103263352010b2babb9d59b80b00697e03020826089b9802084a7ebb9e04335743090b0025256e003375676157758a08
  | 6, 6 => 0x269b0000a7252e50640c1001261d08580f682675b4b02a2159015f0b03375f110701b60f1002b4091d263507b82808ac619fc1759f4700486b4e074c099f7320
  | 6, 7 => 0x692500625f10b61f00bb3608a52d0252a25e200202b320a8374436002803000850b3320b6b021080489a3257ba202d09c002b868be378da7ba076409830a560f
  | 6, 8 => 0xb5849f2000880909837f02377c1554741f361a0388310907900b87546b088f8c1203265f333e36079f1e930d034e012054090100099d0059aea5656403751136
  | 6, 9 => 0x2218720b56452005829365b32100b079a021132a25820a2210b0b0157792632505936141066640d6d3e0f6b58b811b90036844a49587559837f0245536a2007
  | 6, 10 => 0x10be67685ea4205f72099ba0ae109b0b004f0037c620090b5614103f8b26a60b3506b350012029006e52037130a91d000d20024499264408392003090471ac02
  | 6, 11 => 0x1210c7e6f5000763e3209b3644711808a50584c0202295b502c00060b2eb72fbb0b5020a80026a2105783290412091a745f2808041f6aa250751d1037212a68
  | 6, 12 => 0x290b02af6c11b38e506b590657a20314104a362908339f83369f84970068795850268336a0091d0336782c940315c6110155273650118f097e000b2d5b5268c5
  | 6, 13 => 0x32c2264311025b02112104736b142720579f00bb020337b6a50d44196564a56b9d5211577b69be1f1da80d64656457585f4a0359696ba14a103502b52648005d
  | 6, 14 => 0x29b212026316ea979a22191129268580f836402012668a9126b49637410b5205e534a52a9596c1f2a0200b59f686f506b0d7e370b7f375d780f5737331f4426
  | 6, 15 => 0x34fadb33700366b087d1f110bb475100d3e0010571f3ea328755b29260a375301575955bb59a21f87291d21026453689a752936be5801428735330f66015008
  | 6, 16 => 0x57a9025f110d68130e203711009b3d9b3220023e9f6f6b12125f330767788032081fb8207ea01910019e6772be80190b02c59b4f5750070b0235263038806111
  | 6, 17 => 0xa59b0b1121432002060bc6020b371199260075640b5010be0229083e37460102260136b406786432bb5002bb0210430a75561137361fa8617275731159353302
  | 6, 18 => 0x1408576b57a803bb2032a5101f0755a27402a835b3644835620fc300c52836af37029fb19f2ab30e5600800f1048029a7980ba5956110a006b4f1f6a083526a7
  | 6, 19 => 0x10a97531006f6b00a35c6a7478031084201134290435837f9f2610a208074e3b99264a36882b0f756d4e575402a29e4a117311644e0857b5a21fb60036584aa5
  | 6, 20 => 0x8b70d6802be08a9112c3eb599217502105f9b353100367e36a731754c2900c2a9660735bb2903a3209b4a3266200709631110ae34473602016658410ba42103
  | 6, 21 => 0x11500426a2023636262c00219b0200504a810f6bab300336600080410768be0208020306009d9ba3ad004710075b6859be3237214c58047100584d029b01b5a8
  | 6, 22 => 0xa8000247030080290b20a8514c720b09102abe03580729495ea4b136002900659b7e6d9e1003295e
  | 7, 0 => 0x20802120d3b0908022a362a120d1d09283b07232a361d33083c2d28441707233c1410173b3e051a083c1717333102234102023c103c021d0807310d281d0831
  | 7, 1 => 0xd1e283b04023e0223230d3610091d450d14103e1d0d2a3607332d410d083e41451d1d0d0414093c08410100073b120d303b1410073e0812120d2444103b1902
  | 7, 2 => 0x362428092a04022d0702020915111002070d3b3c280736070828111d1d072815111028363f07042a2341282d3923192807000d3324281d17231511101d3f2112
  | 7, 3 => 0x8010717072a190d02170015242007073702171d02333c3c37242441412e071700013702283b3702120d023b19282e1d03360000112833231d33070411082102
  | 7, 4 => 0x33092a231d2a1a213c440936013f021a1d3c3c120d3b090d08201a201d0208172807200741000006280807191d02283c0812232124120d33243b000007083109
  | 7, 5 => 0x31d2128120d1d3b0d00120d1d023b15113f0e2802012345021d0808204108412a301702082437203c07120d3c120d0d3b3b374528201d0320021d1d28040136
  | 7, 6 => 0x372407281d24282324020837442321342e3c1d0d020709240933070204073320090428280d2a33081730121128280208022a2323242107024109091d07090220
  | 7, 7 => 0x242d4417170d280409011741412e3007070214103e09120d02330d3b090208020d2817210224281d302a
  | 8, 0 => 0x40404040409090408040804040408080404040905
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 5 s ws hint
  | 1 => checkCutEntry dom_232 roots_232 5 s ws hint
  | 2 => checkCutEntry dom_316 roots_316 6 s ws hint
  | 3 => checkCutEntry dom_372 roots_372 5 s ws hint
  | 4 => checkCutEntry dom_469 roots_469 8 s ws hint
  | 5 => checkCutEntry dom_470 roots_470 9 s ws hint
  | 6 => checkCutEntry dom_474 roots_474 5 s ws hint
  | 7 => checkCutEntry dom_483 roots_483 6 s ws hint
  | 8 => checkCutEntry dom_491 roots_491 7 s ws hint
  | 9 => checkCutEntry dom_494 roots_494 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_495 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_232 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_316 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_372 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_469 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_470 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_474 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_483 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_494 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_495 goalM u ys) : RunD dom_495 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_495 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 179 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 168 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 179 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_72 : ∀ i, 72 ≤ i → i < 93 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 21 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 93 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 15 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 0 = true)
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
def RootG (s : Nat) := ((roots_495.map (· &&& dom_495)).sublists.all
  (rootCheck dom_495 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_495 roots_495 goal_495 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_495

theorem low_495 : Lower dom_495 roots_495 goal_495 10 := S_495.noCircuit

def dom_496 : Nat := 0xffffffffffffffff
def goal_496 : Nat := 0xffbbf0b7ffa9f0a5
def roots_496 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_496 : Lower dom_496 roots_496 goal_496 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_495

def target (x : Fin 6 → Bool) : Bool := (18427586973375525029 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_496.testBit r.val = true →
    roots_496.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_496.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_496, Avail mask256 roots_496 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_496 hfan 0 roots_496 roots_496 rfl hsup0
  set out := (execN C.gates roots_496).getD C.output 0
  have hout : out &&& dom_496 = goal_496 &&& dom_496 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_496.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_496 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_496 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_496).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_496)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_496).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_496 &&& mask256 = dom_496 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_496 = goal_496 &&& dom_496 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_496, hd63, hout]
  have hncT : ¬ IsConst dom_496 goal_496 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_496 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_496 roots_496 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_496, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_496 roots_496 0 roots_496 from rfl) hwsD
  have hL := low_496 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127019__k11_aux

theorem PEqualNP.Outside.V_meta_127019__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427586973375525029 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427586973375525029 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127019__k11_aux.upper, PEqualNP.Outside.V_meta_127019__k11_aux.lower⟩
