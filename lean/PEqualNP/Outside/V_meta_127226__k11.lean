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
namespace PEqualNP.Outside.V_meta_127226__k11_aux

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

def dom_19 : Nat := 0x1000100010001000
def goal_19 : Nat := 0x100010000000
def roots_19 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_19
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (60, 28), (60, 44)]
def r1sG : List Nat := [0xc, 0xc, 0x3c, 0x3c]
def r2sG : List Nat := [0x1c, 0x2c, 0x1c, 0x2c]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3c3c3c1c1c1c, 0x3c3c3c2c2c2c]
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe4f7d36f850d751b7194ab17
  | 3, 0 => 0xce27b316850d751b7194ab17
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x383348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800000000004000000040000000000200000002000000000010001000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_19.map (· &&& dom_19)).sublists.all
  (rootCheck dom_19 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_19 roots_19 goal_19 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

def dom_20 : Nat := 0x1010101010101010
def goal_20 : Nat := 0x10101010100000
def roots_20 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_20 : Lower dom_20 roots_20 goal_20 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000, 52, 60)] (by decide +kernel) (by decide +kernel) low_19

def dom_26 : Nat := 0x1111111111111111
def goal_26 : Nat := 0x10111010100000
def roots_26 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_26 : Lower dom_26 roots_26 goal_26 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 16, 20)] (by decide +kernel) (by decide +kernel) low_20

def dom_33 : Nat := 0x1100110011001100
def goal_33 : Nat := 0x110010000000
def roots_33 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_33 : Lower dom_33 roots_33 goal_33 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000, 24, 28)] (by decide +kernel) (by decide +kernel) low_19

def dom_48 : Nat := 0x1111111100000000
def goal_48 : Nat := 0x10111000000000
def roots_48 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_48
def pairsG : List (Nat × Nat) := [(32, 40), (48, 52), (32, 36), (56, 40), (60, 44), (60, 52), (32, 44), (32, 52), (56, 44), (48, 40), (56, 52), (48, 36), (60, 36), (60, 40), (48, 44), (56, 36)]
def r1sG : List Nat := [0x20, 0x30, 0x20, 0x38, 0x3c, 0x3c, 0x20, 0x20, 0x38, 0x30, 0x38, 0x30, 0x3c, 0x3c, 0x30, 0x38]
def r2sG : List Nat := [0x28, 0x34, 0x24, 0x28, 0x2c, 0x34, 0x2c, 0x34, 0x2c, 0x28, 0x34, 0x24, 0x24, 0x28, 0x2c, 0x24]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3c3c3c242424, 0x383838282828, 0x3c3c3c282828]
def goalM : Nat := goal_48 &&& dom_48
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9b772c7241f6f83a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000004400440000000002020202000000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3ab5383030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4a26359ddf62209
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_48 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_48 goalM u ys) : RunD dom_48 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_48 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_48.map (· &&& dom_48)).sublists.all
  (rootCheck dom_48 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_48 roots_48 goal_48 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_48

theorem low_48 : Lower dom_48 roots_48 goal_48 4 := S_48.noCircuit

def dom_49 : Nat := 0x1111111111111111
def goal_49 : Nat := 0x10111010100000
def roots_49 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_49
def pairsG : List (Nat × Nat) := [(4, 20), (32, 40), (8, 40), (48, 52), (12, 28), (4, 36), (16, 20), (12, 44), (24, 28), (32, 36), (56, 40), (60, 28), (60, 44), (60, 52), (0, 36), (32, 44), (8, 44), (4, 28), (16, 52), (0, 20), (32, 52), (4, 44), (8, 28), (16, 28), (0, 40), (4, 52), (12, 20), (24, 40), (56, 44), (48, 40), (56, 52), (12, 36), (12, 40), (24, 20), (48, 20), (48, 36), (56, 28), (60, 20), (60, 36), (60, 40), (0, 28), (0, 52), (0, 44), (16, 40), (48, 44), (24, 44), (24, 52), (8, 20), (4, 40), (32, 20), (12, 52), (48, 28), (16, 36), (8, 36), (56, 20), (56, 36), (16, 44), (8, 52), (32, 28), (24, 36)]
def r1sG : List Nat := [0x4, 0x20, 0x8, 0x30, 0xc, 0x4, 0x10, 0xc, 0x18, 0x20, 0x38, 0x3c, 0x3c, 0x3c, 0x0, 0x20, 0x8, 0x4, 0x10, 0x0, 0x20, 0x4, 0x8, 0x10, 0x0, 0x4, 0xc, 0x18, 0x38, 0x30, 0x38, 0xc, 0xc, 0x18, 0x30, 0x30, 0x38, 0x3c, 0x3c, 0x3c, 0x0, 0x0, 0x0, 0x10, 0x30, 0x18, 0x18, 0x8, 0x4, 0x20, 0xc, 0x30, 0x10, 0x8, 0x38, 0x38, 0x10, 0x8, 0x20, 0x18]
def r2sG : List Nat := [0x14, 0x28, 0x28, 0x34, 0x1c, 0x24, 0x14, 0x2c, 0x1c, 0x24, 0x28, 0x1c, 0x2c, 0x34, 0x24, 0x2c, 0x2c, 0x1c, 0x34, 0x14, 0x34, 0x2c, 0x1c, 0x1c, 0x28, 0x34, 0x14, 0x28, 0x2c, 0x28, 0x34, 0x24, 0x28, 0x14, 0x14, 0x24, 0x1c, 0x14, 0x24, 0x28, 0x1c, 0x34, 0x2c, 0x28, 0x2c, 0x2c, 0x34, 0x14, 0x28, 0x14, 0x34, 0x1c, 0x24, 0x24, 0x14, 0x24, 0x2c, 0x34, 0x1c, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x3c3c3c141414, 0x3c3c3c1c1c1c, 0x3c3c3c242424]
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 3 => 1
  | 4 => 27
  | 5 => 52
  | 6 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x58f68931
  | 4, 0 => 0xffc6d56dfbcd02a0facbcc5ce584c918e2ed7cbcc5439669bd4c7769a8afd6c4a8a681cf9d2723029a3a510a8fc6fbeb8ab12f137d9d3c7075ac7ee96e3f21926e141a796b02ea8d473af4a1462b10b03db7fe313bbb95d42fc2b4011d98f4861c31af421564832b138ae465
  | 5, 0 => 0xfdd0010bfdc3c559f6a4031aefd3d9ffebd62e85ebd4995ee943dc03e8951503e77f3358da06ee80d71a1c88d371df1bce5726d3c93072b3b80723a7b3e7f889a5624b44a1f2c312987d3d158a6aa1578890cd19872987d585a3fb2182bc8f72804b5e4a7b30a60279ba716377e0d29d6f3bdb976de255266906e68767c4e58562fc07aa56a84b0455280a215145408c4eb78d7d455e035a39d77b0937fddc4333762705321a78e3319c883f2e5b6ebd2aad1b8c27253feb25d41cc81fcd483a180b6b910ef6cc6d079b595902990aaa
  | 6, 0 => 0xd3febf1a90cbf55b729331ec4211f51b1edfd11c19c518d4037515a8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x52703
  | 4, 0 => 0x78c20a03758bd01ea18280fee86406e8f7203dba9901bb98080f6e23406e913a03dbc51016884080d9840406e860203d488501eb4e080f6e024
  | 4, 1 => 0x3dbc8d01b88c09edda255077748a022208101b8bc680fd271407b78b203db30d016304080a45e14
  | 5, 0 => 0xfeed17aeed17017d69c5cbedc5c25f5a710affdbb197db8882a0f44414f6ecf7283768813dba45cbedc4405f5a2c0afb7a88941edd229edda275
  | 5, 1 => 0x6ec60203d688501ba45e9ed5a2e5f6ed33283db3093feb4e2bff6e225f6ed15aeed48bd41edd0c9edead15f73768afad17857dbb450bedda865
  | 5, 2 => 0xf6ec60afb768b57db8bc4a0f58c14f6ed152fb763017dba45ebbb4e20506e22027b7ab197768b00bedd2715f5a2e0afbbbb457dba458bedda215
  | 5, 3 => 0xf6ed28afb768a57768bc0bedda245
  | 6, 0 => 0x3dbb193dbb45ca0f6ed14f6ed17afb769c541edc449edda2c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000004040000040400002020000000000001000100010001000800080000000000400000004000000022202220222022210111110101111108080808888888884040404040404040222222222222220111111001111110088008888888888044004400440044000222200002222000000011111111
  | 1 => 0x88888888888800044444444000000022222020222200011111000111110008888000088880004444000000000002220222020202021101110101010101880088008888888c4004400440044022002200220000011001100000000008800000088000004400000000000002020202020202021010101010100000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe00000380000000e00000380000000e00000380000400e18400389000000e00000380000000e000003800ffbff1e7bffc76ffffff1fffffc7fffffff1fffffc7ffffaff1e79ddc74ef3fff0fafffc3ff73f9f0da7ffc2fff3fff0fafffc3ff51b1f0c23bec26b6278701877bc2b7b35ef038fef41f5
  | 1 => 0xdda78fe7894bf4a4ca10fc7010be0a9d878fe78843d489dc78fffc843dd89d878fe78843d480c810fc70003c080c500f1d6223cb1ffafffe79ddff4ebf5eff3dfef7df5ae4e0f3dc413d948c060f258003d000c000f050003c008c060f258003d000c000f050003c0000500e1862238b100000e000003800
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbb47648d235f2a864ec33646de2959204420042142008508351010e39990100340010219080408011000c20910af7caefef1c666f9b13cc9b921d6a644b89b72dca0d57001088129000406fffffffffffffffbf7feefff3df6efefec37ec6de6b79af6c26ec61c62699b13cc9b921d6a644a813604ca0951
  | 1 => 0xfffffffffffffffbb57ec9fb35f6aeffef77ed6fffbf974ef73656ffb9d964ec33646de2959204420042142008fffffffffffffff1013c813921948654bbdb73deb9dd75093d9139e39d965093d9139e39d961013c8139219486408011000c20910000000000000000ffef77ed6fffbf9ffef77ed6fffbf9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1c2022840850808a100102001840830808610008200084081080821000000600008000080000
  | 1 => 0x4c101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
def wireS (i : Nat) := if i < 32 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 32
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 38
  | 5 => 59
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xafeb0383
  | 4, 0 => 0xef2d57e3e8951503e70f884fd3febf1ace5726d3cbf965d6c16e938ec0273a25bc2d6758ba08db4cb670dc8e9679bf7588e35b8f8890cd19872987d585a3fb2181696dda729331ec6d33a4076c58fd7d6906e6874fe5819f4e11066c3e2fdbed3ccd9a5f39914ccb36f13e692e5b6ebd27253feb1e14446e19c518d41440f1bb133874f10d2f5c1d0ca88d4b09975d5f079b5959009f0f2a
  | 5, 0 => 0xfcfdb681f5ff46c5f2378289f19bdbdef07aa1cdefd9b35ee80d8f0be6e3490be44b1b27de3ec524d3febf1ad0aeebb5ce11fda8c8ceb981c87296bec611b804c5146995c2524ec8b0ce4300aaa6fc90aa3a25e5a37d82499f1d17f99ea483859559ec08922042d390cbf55b81c3f81a7ddc8d88789b6152771d835676b5875f729331ec6fb2496b69d022d764e0a2d6636f00075d9ae0fc589d4e1e526b494851e62efb4a69f4f64211f51b361811cd2f7d8ad62dde68021edfd11c1d9ec3f11b2067e01aa89ecf19c518d414f038611273ac8e0c537b990c28b798099c5c1803bb8e51037515a8020372d9
  | 6, 0 => 0xf07aa1cdce11fda869d022d74a69f4f61b2067e0099c5c18020372d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x3
  | 4, 0 => 0xe8595cb5ac6630c0c6ac0150d6302c03029e048cee1ba02
  | 5, 0 => 0x6020842200001886010084108025804010062104400184201800018e2100020006000002
  | 6, 0 => 0x84000002
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_20 roots_20 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 6 s ws hint
  | 2 => checkCutEntry dom_33 roots_33 5 s ws hint
  | 3 => checkCutEntry dom_48 roots_48 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 52 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_49.map (· &&& dom_49)).sublists.all
  (rootCheck dom_49 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_49 roots_49 goal_49 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 7 := S_49.noCircuit

def dom_50 : Nat := 0x5555555555555555
def goal_50 : Nat := 0x50555010500040
def roots_50 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_50 : Lower dom_50 roots_50 goal_50 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_49

def dom_75 : Nat := 0x4040404040404040
def goal_75 : Nat := 0x40404000400040
def roots_75 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_75
def pairsG : List (Nat × Nat) := [(14, 46), (30, 22), (62, 54), (62, 46), (14, 6), (14, 22), (30, 46), (30, 54), (14, 38), (62, 22), (30, 6), (62, 38), (14, 54), (30, 38), (62, 6)]
def r1sG : List Nat := [0xe, 0x1e, 0x3e, 0x3e, 0xe, 0xe, 0x1e, 0x1e, 0xe, 0x3e, 0x1e, 0x3e, 0xe, 0x1e, 0x3e]
def r2sG : List Nat := [0x2e, 0x16, 0x36, 0x2e, 0x6, 0x16, 0x2e, 0x36, 0x26, 0x16, 0x6, 0x26, 0x36, 0x26, 0x6]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0x3e3e3e060606]
def goalM : Nat := goal_75 &&& dom_75
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfc9dfd3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x101010100000000020200000202000004000400040004000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x128337677fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7349530049
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_75 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_75 goalM u ys) : RunD dom_75 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_75 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_75.map (· &&& dom_75)).sublists.all
  (rootCheck dom_75 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_75 roots_75 goal_75 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_75

theorem low_75 : Lower dom_75 roots_75 goal_75 4 := S_75.noCircuit

def dom_76 : Nat := 0x4444444444444444
def goal_76 : Nat := 0x40444000400040
def roots_76 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_76 : Lower dom_76 roots_76 goal_76 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 2, 6)] (by decide +kernel) (by decide +kernel) low_75

def dom_86 : Nat := 0x444400004444
def goal_86 : Nat := 0x444000000040
def roots_86 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_86
def pairsG : List (Nat × Nat) := [(34, 42), (2, 6), (34, 38), (10, 42), (14, 46), (14, 6), (10, 46), (34, 46), (2, 38), (2, 42), (34, 6), (10, 6), (14, 38), (14, 42), (2, 46), (10, 38)]
def r1sG : List Nat := [0x22, 0x2, 0x22, 0xa, 0xe, 0xe, 0xa, 0x22, 0x2, 0x2, 0x22, 0xa, 0xe, 0xe, 0x2, 0xa]
def r2sG : List Nat := [0x2a, 0x6, 0x26, 0x2a, 0x2e, 0x6, 0x2e, 0x2e, 0x26, 0x2a, 0x6, 0x6, 0x26, 0x2a, 0x2e, 0x26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606]
def goalM : Nat := goal_86 &&& dom_86
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb68a364747859b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000110000001100202000002020040400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x485b8783030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3dd62d9ddf62209
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_86 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_86 goalM u ys) : RunD dom_86 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_86 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_86.map (· &&& dom_86)).sublists.all
  (rootCheck dom_86 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_86 roots_86 goal_86 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_86

theorem low_86 : Lower dom_86 roots_86 goal_86 4 := S_86.noCircuit

def dom_97 : Nat := 0x4444444400000000
def goal_97 : Nat := 0x40444000000000
def roots_97 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_97
def pairsG : List (Nat × Nat) := [(50, 54), (34, 42), (34, 38), (58, 42), (62, 54), (62, 46), (34, 54), (34, 46), (58, 54), (58, 46), (50, 42), (50, 38), (62, 42), (62, 38), (50, 46), (58, 38)]
def r1sG : List Nat := [0x32, 0x22, 0x22, 0x3a, 0x3e, 0x3e, 0x22, 0x22, 0x3a, 0x3a, 0x32, 0x32, 0x3e, 0x3e, 0x32, 0x3a]
def r2sG : List Nat := [0x36, 0x2a, 0x26, 0x2a, 0x36, 0x2e, 0x36, 0x2e, 0x36, 0x2e, 0x2a, 0x26, 0x2a, 0x26, 0x2e, 0x26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3e3e3e262626, 0x3a3a3a2a2a2a, 0x3e3e3e2a2a2a]
def goalM : Nat := goal_97 &&& dom_97
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd585f17f0cadb9df
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000000110011000000000020202020000000000404040400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff39b3383030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x15156aaebf5140a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_97 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_97 goalM u ys) : RunD dom_97 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_97 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_97.map (· &&& dom_97)).sublists.all
  (rootCheck dom_97 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_97 roots_97 goal_97 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_97

theorem low_97 : Lower dom_97 roots_97 goal_97 4 := S_97.noCircuit

def dom_98 : Nat := 0x4444444444444444
def goal_98 : Nat := 0x40444000400040
def roots_98 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_98
def pairsG : List (Nat × Nat) := [(50, 54), (34, 42), (2, 6), (34, 38), (10, 42), (14, 46), (18, 22), (30, 22), (58, 42), (62, 54), (62, 46), (14, 6), (10, 46), (34, 54), (34, 46), (18, 54), (2, 38), (2, 42), (2, 22), (58, 54), (58, 46), (34, 6), (14, 22), (50, 42), (10, 6), (18, 6), (50, 38), (26, 42), (30, 46), (30, 54), (26, 22), (14, 38), (14, 42), (50, 22), (62, 22), (62, 42), (30, 6), (62, 38), (2, 46), (2, 54), (26, 46), (26, 54), (50, 46), (10, 38), (18, 38), (18, 42), (14, 54), (10, 22), (34, 22), (50, 6), (26, 6), (58, 38), (30, 38), (58, 22), (30, 42), (62, 6), (18, 46), (10, 54), (26, 38), (58, 6)]
def r1sG : List Nat := [0x32, 0x22, 0x2, 0x22, 0xa, 0xe, 0x12, 0x1e, 0x3a, 0x3e, 0x3e, 0xe, 0xa, 0x22, 0x22, 0x12, 0x2, 0x2, 0x2, 0x3a, 0x3a, 0x22, 0xe, 0x32, 0xa, 0x12, 0x32, 0x1a, 0x1e, 0x1e, 0x1a, 0xe, 0xe, 0x32, 0x3e, 0x3e, 0x1e, 0x3e, 0x2, 0x2, 0x1a, 0x1a, 0x32, 0xa, 0x12, 0x12, 0xe, 0xa, 0x22, 0x32, 0x1a, 0x3a, 0x1e, 0x3a, 0x1e, 0x3e, 0x12, 0xa, 0x1a, 0x3a]
def r2sG : List Nat := [0x36, 0x2a, 0x6, 0x26, 0x2a, 0x2e, 0x16, 0x16, 0x2a, 0x36, 0x2e, 0x6, 0x2e, 0x36, 0x2e, 0x36, 0x26, 0x2a, 0x16, 0x36, 0x2e, 0x6, 0x16, 0x2a, 0x6, 0x6, 0x26, 0x2a, 0x2e, 0x36, 0x16, 0x26, 0x2a, 0x16, 0x16, 0x2a, 0x6, 0x26, 0x2e, 0x36, 0x2e, 0x36, 0x2e, 0x26, 0x26, 0x2a, 0x36, 0x16, 0x16, 0x6, 0x6, 0x26, 0x26, 0x16, 0x2a, 0x6, 0x2e, 0x36, 0x26, 0x6]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0x3e3e3e060606]
def goalM : Nat := goal_98 &&& dom_98
def NN : Nat → Nat
  | 3 => 3
  | 4 => 10
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbe42a8f4233c81b920ec1a19
  | 4, 0 => 0xfdd74377efa99cc6d9ae9778d14b1000c9a08709b35ec6fbb0cf80f096935a698ee8d17217194da7
  | 5, 0 => 0xd82e20d39d766b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8413c843b973
  | 4, 0 => 0xda844eb844b8404db534b8754d8644d8424db434b8744db984
  | 5, 0 => 0xdb854db844
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x111111111111000022222222000000004444000044444444888800008888000111100000000000022022202220222024400440044004400880088000000000110000001100000020202020202020200404040404040404008800880088008800011110000111100002222000000000000000044444444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdff373e7eb8e7cb8ab042e04b8670bffeffffffdf9ff5dfe373e7e9887c18aa042e04980701fffffffffffffffefccb3df9581fb08a8002c00180700cfc033c781807800d0403db0400ea0f2fbfc24fbff15f10334c206a7e04f201c8c18167783e00100000020600a754fbd1fb4798f4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x779ffeffcdff7fb7587fe9bc9bf73baa7c296636caac5221c286604ca2c120042802008a201140254918925532140254918925532140254918925532000000000000000fbfdff6f77dfeed040200908820112ebfdab6e76daacddde3d799fb35d3e5583d699c93553a8a78016436408c4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 15 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 0 = true)
def wireS (i : Nat) := if i < 15 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 15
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
  | 4 => 8
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3345f89ee167c92eb873687d82e20d39d766b3c388ef90e2a61525d14664d0f
  | 5, 0 => 0xba354bf9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x292b
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_75 roots_75 4 s ws hint
  | 1 => checkCutEntry dom_76 roots_76 5 s ws hint
  | 2 => checkCutEntry dom_86 roots_86 4 s ws hint
  | 3 => checkCutEntry dom_97 roots_97 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_98 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_75 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_76 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_97 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_98 goalM u ys) : RunD dom_98 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_98 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_98.map (· &&& dom_98)).sublists.all
  (rootCheck dom_98 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_98 roots_98 goal_98 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_98

theorem low_98 : Lower dom_98 roots_98 goal_98 6 := S_98.noCircuit

def dom_108 : Nat := 0x5050505050505050
def goal_108 : Nat := 0x50505010500040
def roots_108 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_108 : Lower dom_108 roots_108 goal_108 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 4, 6)] (by decide +kernel) (by decide +kernel) low_20

def dom_114 : Nat := 0x5000500050005000
def goal_114 : Nat := 0x500010000000
def roots_114 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4000400040004000, 28, 30)] (by decide +kernel) (by decide +kernel) low_19

def dom_133 : Nat := 0x50505050
def goal_133 : Nat := 0x10500040
def roots_133 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_133
def pairsG : List (Nat × Nat) := [(4, 20), (4, 6), (12, 28), (30, 22), (30, 28), (14, 6), (4, 28), (4, 22), (12, 20), (12, 6), (14, 22), (14, 28), (30, 20), (30, 6), (12, 22), (14, 20)]
def r1sG : List Nat := [0x4, 0x4, 0xc, 0x1e, 0x1e, 0xe, 0x4, 0x4, 0xc, 0xc, 0xe, 0xe, 0x1e, 0x1e, 0xc, 0xe]
def r2sG : List Nat := [0x14, 0x6, 0x1c, 0x16, 0x1c, 0x6, 0x1c, 0x16, 0x14, 0x6, 0x16, 0x1c, 0x14, 0x6, 0x16, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0x1e1e1e141414]
def goalM : Nat := goal_133 &&& dom_133
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xafb3870c70442728
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000140014002020202010101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3018ff3cbc3843c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdddd085466aa9955
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_133 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_133 goalM u ys) : RunD dom_133 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_133 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_133.map (· &&& dom_133)).sublists.all
  (rootCheck dom_133 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_133 roots_133 goal_133 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_133

theorem low_133 : Lower dom_133 roots_133 goal_133 4 := S_133.noCircuit

def dom_144 : Nat := 0x5500550055005500
def goal_144 : Nat := 0x550010000000
def roots_144 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_144 : Lower dom_144 roots_144 goal_144 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 28, 30)] (by decide +kernel) (by decide +kernel) low_33

def dom_155 : Nat := 0x555500005555
def goal_155 : Nat := 0x555000000040
def roots_155 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_155 : Lower dom_155 roots_155 goal_155 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 4, 6)] (by decide +kernel) (by decide +kernel) low_86

def dom_168 : Nat := 0x55555555
def goal_168 : Nat := 0x10500040
def roots_168 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_168 : Lower dom_168 roots_168 goal_168 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 2, 6)] (by decide +kernel) (by decide +kernel) low_133

def dom_171 : Nat := 0x5555555500000000
def goal_171 : Nat := 0x50555000000000
def roots_171 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_171
def pairsG : List (Nat × Nat) := [(32, 40), (50, 54), (34, 42), (48, 52), (34, 38), (32, 36), (56, 40), (58, 42), (62, 54), (60, 44), (62, 46), (60, 52), (34, 54), (34, 46), (32, 44), (32, 52), (32, 38), (32, 42), (48, 54), (58, 54), (56, 44), (34, 36), (48, 40), (58, 46), (60, 54), (50, 42), (56, 52), (50, 38), (60, 46), (56, 42), (50, 52), (48, 36), (34, 40), (62, 52), (60, 36), (62, 44), (60, 40), (62, 42), (58, 40), (62, 38), (32, 46), (32, 54), (48, 44), (50, 46), (34, 52), (48, 42), (48, 38), (56, 54), (34, 44), (56, 46), (50, 36), (60, 42), (60, 38), (58, 38), (58, 52), (58, 44), (56, 36), (50, 40), (62, 40), (62, 36), (48, 46), (56, 38), (50, 44), (58, 36)]
def r1sG : List Nat := [0x20, 0x32, 0x22, 0x30, 0x22, 0x20, 0x38, 0x3a, 0x3e, 0x3c, 0x3e, 0x3c, 0x22, 0x22, 0x20, 0x20, 0x20, 0x20, 0x30, 0x3a, 0x38, 0x22, 0x30, 0x3a, 0x3c, 0x32, 0x38, 0x32, 0x3c, 0x38, 0x32, 0x30, 0x22, 0x3e, 0x3c, 0x3e, 0x3c, 0x3e, 0x3a, 0x3e, 0x20, 0x20, 0x30, 0x32, 0x22, 0x30, 0x30, 0x38, 0x22, 0x38, 0x32, 0x3c, 0x3c, 0x3a, 0x3a, 0x3a, 0x38, 0x32, 0x3e, 0x3e, 0x30, 0x38, 0x32, 0x3a]
def r2sG : List Nat := [0x28, 0x36, 0x2a, 0x34, 0x26, 0x24, 0x28, 0x2a, 0x36, 0x2c, 0x2e, 0x34, 0x36, 0x2e, 0x2c, 0x34, 0x26, 0x2a, 0x36, 0x36, 0x2c, 0x24, 0x28, 0x2e, 0x36, 0x2a, 0x34, 0x26, 0x2e, 0x2a, 0x34, 0x24, 0x28, 0x34, 0x24, 0x2c, 0x28, 0x2a, 0x28, 0x26, 0x2e, 0x36, 0x2c, 0x2e, 0x34, 0x2a, 0x26, 0x36, 0x2c, 0x2e, 0x24, 0x2a, 0x26, 0x26, 0x34, 0x2c, 0x24, 0x28, 0x28, 0x24, 0x2e, 0x26, 0x2c, 0x24]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x3c3c3c242424, 0x3e3e3e242424, 0x3e3e3e262626]
def goalM : Nat := goal_171 &&& dom_171
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd65b332e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x15554000000000002a802a80000000000505050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffeecfeffdc0fcaadfa80fe35980fc0f3e7ff41eefff0ff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x409202450c990a568b2d7932d266c506082071224200c5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def CN : Nat → Nat
  | 3 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x3e83fa6e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_48 roots_48 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_171 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_171 goalM u ys) : RunD dom_171 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_171 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_171.map (· &&& dom_171)).sublists.all
  (rootCheck dom_171 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_171 roots_171 goal_171 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_171

theorem low_171 : Lower dom_171 roots_171 goal_171 4 := S_171.noCircuit

def dom_172 : Nat := 0x5555555555555555
def goal_172 : Nat := 0x50555010500040
def roots_172 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_172
def pairsG : List (Nat × Nat) := [(4, 20), (32, 40), (50, 54), (8, 40), (4, 6), (34, 42), (48, 52), (12, 28), (2, 6), (34, 38), (10, 42), (4, 36), (16, 20), (14, 46), (12, 44), (18, 22), (24, 28), (32, 36), (56, 40), (30, 22), (58, 42), (60, 28), (62, 54), (60, 44), (30, 28), (62, 46), (60, 52), (14, 6), (0, 36), (10, 46), (4, 38), (16, 22), (34, 54), (34, 46), (18, 54), (32, 44), (8, 44), (4, 28), (2, 38), (12, 46), (0, 6), (2, 42), (16, 52), (0, 20), (32, 52), (32, 38), (4, 22), (8, 42), (4, 44), (32, 42), (8, 28), (16, 28), (48, 54), (2, 22), (0, 40), (4, 52), (12, 20), (24, 40), (58, 54), (56, 44), (26, 28), (34, 36), (12, 6), (48, 40), (58, 46), (60, 54), (34, 6), (14, 22), (50, 42), (18, 20), (56, 52), (10, 6), (12, 36), (18, 6), (50, 38), (60, 46), (26, 42), (14, 44), (14, 28), (56, 42), (50, 52), (12, 40), (24, 20), (30, 46), (30, 54), (48, 20), (26, 22), (14, 38), (48, 36), (10, 40), (14, 42), (50, 22), (56, 28), (34, 40), (62, 52), (60, 20), (60, 36), (62, 44), (62, 22), (60, 40), (62, 28), (30, 20), (62, 42), (58, 40), (30, 6), (62, 38), (2, 46), (2, 54), (0, 28), (4, 46), (0, 42), (0, 38), (4, 54), (0, 52), (8, 46), (0, 44), (32, 46), (0, 22), (32, 54), (16, 54), (12, 38), (10, 28), (24, 22), (18, 28), (16, 40), (26, 46), (48, 44), (26, 54)]
def r1sG : List Nat := [0x4, 0x20, 0x32, 0x8, 0x4, 0x22, 0x30, 0xc, 0x2, 0x22, 0xa, 0x4, 0x10, 0xe, 0xc, 0x12, 0x18, 0x20, 0x38, 0x1e, 0x3a, 0x3c, 0x3e, 0x3c, 0x1e, 0x3e, 0x3c, 0xe, 0x0, 0xa, 0x4, 0x10, 0x22, 0x22, 0x12, 0x20, 0x8, 0x4, 0x2, 0xc, 0x0, 0x2, 0x10, 0x0, 0x20, 0x20, 0x4, 0x8, 0x4, 0x20, 0x8, 0x10, 0x30, 0x2, 0x0, 0x4, 0xc, 0x18, 0x3a, 0x38, 0x1a, 0x22, 0xc, 0x30, 0x3a, 0x3c, 0x22, 0xe, 0x32, 0x12, 0x38, 0xa, 0xc, 0x12, 0x32, 0x3c, 0x1a, 0xe, 0xe, 0x38, 0x32, 0xc, 0x18, 0x1e, 0x1e, 0x30, 0x1a, 0xe, 0x30, 0xa, 0xe, 0x32, 0x38, 0x22, 0x3e, 0x3c, 0x3c, 0x3e, 0x3e, 0x3c, 0x3e, 0x1e, 0x3e, 0x3a, 0x1e, 0x3e, 0x2, 0x2, 0x0, 0x4, 0x0, 0x0, 0x4, 0x0, 0x8, 0x0, 0x20, 0x0, 0x20, 0x10, 0xc, 0xa, 0x18, 0x12, 0x10, 0x1a, 0x30, 0x1a]
def r2sG : List Nat := [0x14, 0x28, 0x36, 0x28, 0x6, 0x2a, 0x34, 0x1c, 0x6, 0x26, 0x2a, 0x24, 0x14, 0x2e, 0x2c, 0x16, 0x1c, 0x24, 0x28, 0x16, 0x2a, 0x1c, 0x36, 0x2c, 0x1c, 0x2e, 0x34, 0x6, 0x24, 0x2e, 0x26, 0x16, 0x36, 0x2e, 0x36, 0x2c, 0x2c, 0x1c, 0x26, 0x2e, 0x6, 0x2a, 0x34, 0x14, 0x34, 0x26, 0x16, 0x2a, 0x2c, 0x2a, 0x1c, 0x1c, 0x36, 0x16, 0x28, 0x34, 0x14, 0x28, 0x36, 0x2c, 0x1c, 0x24, 0x6, 0x28, 0x2e, 0x36, 0x6, 0x16, 0x2a, 0x14, 0x34, 0x6, 0x24, 0x6, 0x26, 0x2e, 0x2a, 0x2c, 0x1c, 0x2a, 0x34, 0x28, 0x14, 0x2e, 0x36, 0x14, 0x16, 0x26, 0x24, 0x28, 0x2a, 0x16, 0x1c, 0x28, 0x34, 0x14, 0x24, 0x2c, 0x16, 0x28, 0x1c, 0x14, 0x2a, 0x28, 0x6, 0x26, 0x2e, 0x36, 0x1c, 0x2e, 0x2a, 0x26, 0x36, 0x34, 0x2e, 0x2c, 0x2e, 0x16, 0x36, 0x36, 0x26, 0x1c, 0x16, 0x1c, 0x28, 0x2e, 0x2c, 0x36]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0x3e3e3e060606]
def goalM : Nat := goal_172 &&& dom_172
def NN : Nat → Nat
  | 4 => 4
  | 5 => 212
  | 6 => 499
  | 7 => 109
  | 8 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe13d4e752562fe431bd872cf12d3b4e1
  | 5, 0 => 0x3f6de0e93f0f915c3f054d243e289afc3dcadaba3c9e5bc13be3b171372022f9362aad0335768ec834660f4f32b4d30732a41dab3297b0f531b34851300ad86e2faf02862faa5c5f2f901d7f2f687b5d2b18093b2af038d12a05f11927ee6e2326a58db226307d9c24e29030240480f522bb4bfe2231645021005b1620302baf1f8c9e691f14c46a1d0b0f751cbd96dc1c6f7f051badcbcd1a49e79c1a42f9b2188591d717b28ed013c8a1a212041d7811a15d7010cd23340fe2db7c0f89da7a0f5d5b0c0f5caf2f0ef13db90ecaf87e0d5a8e610ccfa5e10c5d82800b8cd496099ade79092e36ea06cdd10704f1aecd046599270354cf0a00a2eb8d0026d1ff
  | 5, 1 => 0x8fba9f078f9ad7318ddf988e8d7392ff8d0d73018bc681eb898ed1ae875b3b558670f39d85d94fee85006c79845970a783f03baa806f8379804d2bd87ed64b557e6cb6ce7cfbe4af7c6379707b7fc6ee7b7931b87b2030b67961aec276b4ea207577c19473e8a09773507d6270f962fd708805096f8753f06e0ca2726d94562d6bbd283b6add56dc69b472e968b2aad368046dc367f7d71a66e035496305ab7062f6481b62c5624061801c53603e1a9d5f1ea2975e7d2d4e5d962f255d0015355688d8ad55d53b3a54043700535d68c9534a0e535135b1d8501a49d24fc599474e68559f4d279adb486f92eb483a1187465cf19244c89b5b4485a5bd406290cc
  | 5, 2 => 0xe3fbff9bdee6d39edeb370dadd08a4b6dccf50a8daf42864dac69b56dabaf916d9a2f8aed930b9dbd84c9d2ed6d10be8d673ad18d546ccadd3793b20d150430acf497573cf367bc5cf2a0f0fce5bb87ccdf4f6f9cd534785cb4c8e97c6c66866c435bf49c2cd765ac1ed3a8fc0b801b3bffdd3fdbf575f65bc1efc83bb5bef83b9897cb4b9460f03b8350f55b812dfbdb771d8e6b5ba61fab2f25888b1b2d8deb021b9c9b0177591af1e0342af0e21cfae33bb8aac1c3894abf8e708abd8e623a930d145a8f6878da8324b66a5437dd2a3f80afea3428edba0beb14e9e77b20d9e28d6249c61e1ff98cf42eb974ef0149724256996e4567c9384c45f90844f9d
  | 5, 3 => 0xfc6e1787fb218421faadc3d4fa27e0b9f73796f3f6f26645f4faceeff4a7c461f38141eff2f76412f2b85dcff1e5d887efefc6e3ee67a84dec05d9b5eb3df1a0ea030d0ae9de9583e7c7128de726d19f
  | 6, 0 => 0x204fc9ba1e5dafe41e20ac6f1e03f1c71dec13431ddee2301dca61691ca9f0671c353c071c0e46851a49e79c19ead2ba19b565d917dfa02516c23c9a165ffa6e15cadb42159e7cc313f3141713f1ffef13677a9712e7204b128ba5281285a1eb125de978113d7a2210faba9710f149690fe14c9c0fcf02680fa916d70f968ca50f745b9f0f6688ee0f369c960efa62fd0de7bff10de22c090d448b8c0c9e732b0b49a4bb0aec4a4a0aa6bade09e2d5320838bf6e0790e7d606c6225406b59ce006a139a906141f5f05f1af87043edab1042c53340378f85203289cad02b74c7b023e54f5022eb16c01e553f301d0424901b6650400bd45660095fe580026d1ff
  | 6, 1 => 0x4136ab9c4121e2c04062f2df3fff155e3f5c160c3ea55e613d64c3f13d6144b03be4ac673bc3e5603a550ab037a414b136f9648336e6dd0636cd060435e61fde35dcc6233537c3d8352026043494fb79348acc1b3464542733576b5f3340f30232c1b63e32be0a4532117f9c31c95a6231a452b3310fd5dd30d7a01830a2e4e03090d5f6305ed2f22f5661fa2e7864cd2dfe3c352dbb551d2d4f1bbe2c74e5c42bd5441f2ba595682b145f062af271ae2a8b6b7e29e206dc29186e5428d6cd9d27b6cc9c27965c082783d48b2742a8a0267e9664255adc75255616f82527c3a023e19586233e2f1322e7fc8a22cc6696226651e721ebcea720e09dd1206b5fae
  | 6, 2 => 0x65899ecc641054e8639473e56358fc69630c3c2d61917c20608a9f4d60681beb601d232e5e934d325e8fcdf15df53c005d62ad095d38d0555cf26ea15c4358d95c03f8d95bf2c7a35bf046185ab52f685a72549f5a38725a597cd536584ba104581a250b581566475810a0ca57bbd57e572e0e8b55d613b355a2865c5592dd6855871a7b5520dbb95485f4a0546f7c43535880db52347b9e51dcef9551ae2e8a5084eb3b5052b05a4f2cc5764e7949704e60acb84e0866dc4bb9f4bf4b598c7048e9f6c248b25dcc4822e58747540b3b46c2f73a46b0444e46587244463f7de144832e7f446cb8544450174f436a1e0d422112c04199e8ef417e52fb41782dc6
  | 6, 3 => 0x85eceefd84e71e788484817e841247878396d89b82b430ee8126802c811a3bbf7ea9e3507e9604e97e1bf8277e18c1f77e1416427db789827d9f836b7d543a757d4cefea7c879fa57bbc33ca7a2fde80797e162d797a2a4578ec984e78ea5ebf78228bab7779fb3477049cf476b4ea2075f9406275a30410750af48174870a1c7381f9a5735440ee730b78d672fd750b72cafcf272981496725c789072437aa0719696317181399b7149d73871055cc970c8304770ba73f76fc7bc226f69d80a6eb10dc76e9323da6e0347bf6cf5bf7d6c8815b16bbd283b6b486acc6a4ff642699b7ad567d33b0d67c33f516786fb856742e997671eddf96711bd6265abf6db
  | 6, 4 => 0xa248c500a1ae3550a173797ea14dadaca07f917a9fd86c919fc48e2a9f429f839f1064a29e77b20d9e02f49e9d1c90549d0a80149ceabd0b9c3fb7a69ab12b329a95dfbc9a8dc4df9a1b218f99f2e1fe99cc4734998aa67d98a8847596d18d5196aba9fd9639ec0d9560467f9401cc9e9391758493787a54937203e19325af7d931a2ac7927860799233e60a91eaa531919d10d191577ea7914a00fb911c88ff910581ec9098614b8fdf97088f31d1008ed4854f8e9fec238e5e24428df030768c7b4dc38c76f40d8c742f398be7ff488b2abc648acf041a8ac78e468a693eb989f7925d88f1c892884d673a884046a387fc34b5877f618a86b8280d861c1907
  | 6, 5 => 0xc5be8701c5132b72c3abbc83c341ea25c28d1a22c138dc98c03eede3bf91896abf317ddfbf09dc3abebc3fbcbea2891abe08ac89bd4a6355bd1c6af5bbdfb473bbc468fdbb84537dbb114feabafad075bab92fbeb9d7929eb9bfc0bcb99dcfa2b907b6a1b8d6be67b7c4c3bdb70bceb5b6cffbabb55e8770b4bffec5b448b408b427bc99b321e187b2cb9a12b2a04a6fb28a5633b2340b2db22c06a6b1d5d41db13690b0b0d681f9b0030e90aff71865afce7564afb786ceaf9bf0daaf593741af422977accd01d8ac988547ac389fffaba7b36dab97c7faab261b9eaa4a9a5ca7691d01a750ca0fa71b783ea4eaa3e3a3eaf04fa3d032b2a27d3342a272ef0a
  | 6, 6 => 0xe64ada2ae4905defe4707366e3c53872e3105170e24a6f11e12916b5e0c012abe09f28bde07ec8a4e04f7684dfeac8fddf9ed77adf3735cadf0ad03bde68d141de4030c5de022bc8dd996b19dd933323dc3fd92bdb268b2edb20e30ddb1eafaedacc58e3da363fe2da228c06da0f3190da0547a8d8a212d2d7fad515d79c51a5d5b4560ad5a49964d45336fad4455e9cd40833a5d3ced3b0d35a8fe7d359958dd26519f1d087c082d024832fcfaf19ffcf541458cf2aca21cf10f076ce36b0cdcdc70e88cdc2c10acd6bb504cd34ee5fcd2214cfccf731b9ccb0eb11cb6a272acb4a9ac7cb262d7fcab08b7dc8cdfdebc666839dc6330426c5d4b499c5bf74da
  | 6, 7 => 0xffb21490ff975a82ff30b509fda3951ffd4f6edffd381974fd2f26a3fc9bd828fc3ce4d1fb7b6726fa720a2df9d87793f9d09c13f89656f3f882a432f879feacf7cdb544f7a03326f74d2846f70f6671f6e2df4bf65de482f4d5c5ecf4ac69c5f48fafdcf4881ecef3b645f8f2d4eca9f2824b78f238f156f03f79b7eec99100eea07927ee9a3e45ee680364ee25bafaee081355edcbd9bceda33940ed5a9411ecd8ac25ecca297eec54b6c0eb776096eb69d69beafd6beeeadc3d09e9fc872ce8b44bf1e707fc9ee7033dda
  | 7, 0 => 0x9409aec993b1d1539196cede916bde1b8b03fdee8af176718895658688911e0385d3f3cd8360fb658159b5297d2307bf7cbc990a7b4d420b78da622075cfcb6c74685c7d69d574ad650554026304fc6860bfae8a60921c7d5decdf255a1eb8ca55efed5e52feffc14c8498174bd84eaf4a759e844a70dfc049656ec447fdffd542a4d7b041d6732741add2ab40d4c2e94031f7c53b0dd74538fce69d389af75a36c831cd345551e233f56268339225153182827d2942567f21764e6f20b8053b1a3d9d9119df4e0417b655ee1599a88c15437603133c174a12c6d92712ad228510c9375f0f0569e00c9289f5064f7d6204e11b64036994cd034cc2e20043396a
  | 7, 1 => 0xf9219bcdf687ccadf5584717f48a2ae5f34d38eef2824b78f20d8e09f115197ff0da5903eea23994ee985e4aedd6e09fead57825e96adfeae3097015dc5800a5d9e520bad72cca32d612b6f2d459facdd21eafadbe012b86bda61440bb297764b88e7d9fb81aee53b4fb7aabb3a0afafb29a675cb0278771af6a0245ac1fffb2ac1b3a35a9ad1fc7a9a85a4aa92b7524a544bec8a4e5cfaca48f84a6a21ca4bba213004799ac4388988dc7ea98029d5f962bac2b
  | 8, 0 => 0xc872f5e89e7b792b9c0899407d4cefea3ee011900c99170a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x91756054492756154490755f5a490755a194
  | 5, 0 => 0x9e90755a2459e91725a2458f8b756f5a5918d755a2458b75645a245755a423e025756e5a2d0a5917556542458b755742325755a412f0a58b5a442d135928b75241c5908b5a241358b756e52325918b75605a5918b75241c5
  | 5, 1 => 0x91755a5942592755a542458b422c1c13575645a420a5918d75241c58b7a5a4213591755a542458b75421c025908d75421c5915a24130a5905a42130a58b75625a425755a423f0a58b75241c0158b753f241c59175421c0a5
  | 5, 2 => 0x8b756442365756d5a3c325918b75241b58b5a422d1058b755a420b5755a5424015755a543f245917554241c59e7a755a4258b755f5a325908b5542135907554421c58b7555423f58b5a42311356b5a422d0a575421c0a015
  | 5, 3 => 0x42321c130a55a2f24130a58b7a755a245915a42131159082755a425917554423658b75635a42590755a240a590755a423559591755a245755a54420258b756e645a59e915a504258b755a422658b755a3f3a58b32241c135
  | 5, 4 => 0x8b755a2f25591755a240559187755a2459e915a421356d5a422d1358b6f5a2c1359087755a42575422c1c0a57a755a420a5908b75421f59186755a245908b75552458f8b5a42135928b75615a59086755a4258b752c241c5
  | 5, 5 => 0x918b5a241358b75412f1c58f8b755a245918b75241e5905a423e1359e9175562459176755a2458b7a5a423a59076755a4257532241c0a591755a241155a2d24130a55a51422f0a58b79755a42590755a42115918b5624135
  | 5, 6 => 0x8b7564421c5756d52423258b5a24130159e92755a2458b5a3f24135915a42130a5918b241c1359e91755a245908b421c1358b5a42301358b75423f1c575645a423e5928b5a24135918b755f5a58b756e2d1c5908b756e555
  | 5, 7 => 0x917556240a5905a54421358b755a2f195755a54423f5755a422d0755a42130a015735a422d0a59e755a240159e755a3f2458b5a4213025755a54412f59e9175241c5756f5a2c0a59e9075421c55a51422d0a58b705a412f5
  | 5, 8 => 0x8b755a240258b755a423159075421c0a5908b75421a58b42372d13592755a240a58b2f241c13591755a240a58b753b2f1c58b755a42185908b75241c591755f5a5455a45422d1358b755f5a2f5915a54241358b755a3b2f5
  | 5, 9 => 0x8b89755a4258b75422d1d590755a594258b755f5a2d59187755a4258b5a50412f590755a542458b755a3b2d5422f1c130a58b7a75421c5755a240a0158b755a2d195755a3f240a59175241c0a58b5a2c24135907555423e5
  | 5, 10 => 0x8b5a422d1259e915a502458b755a262455a3224130a5917561542458f755a423e59e905a50425755a422d16591755e5a2455c5a422f1358b2d241c13590755a422758b58422d1358b753b2d1c591755a592455a422c130a5
  | 5, 11 => 0x5c5a422d1358b5a423f135755a2c240a58b5a422d145918b421c13576755a420158f8b75421c5915a24131158b6e5a2d1359175543624590756e5a545905a42131158b5a412f13590755442365752f241c0a5422d1c130a5
  | 5, 12 => 0x90755a42205915a54421359e75645a425752d241c0a58b75563f24590755a424157558422d0a5918b75605659e915a2413591755a240059e905a421358b73422d1c58b645a421359e755a423f59e9175421c58b5a422d175
  | 5, 13 => 0x9075423e1c591755a242058b755a423059a91755a245
  | 6, 0 => 0x918b755a54246755a423a2f0a68b887552423268b5a423e2d136008b422f1c1358b755a422d2b6008b755a24015908b755a54426008b755a3f2458b7e5042321c60091755a420a58b5a5242321368b83755a3c3268b887542362f69a8b755a4232600918b75241c5
  | 6, 1 => 0x9e8b705a422f6008b5a422c1359e755a423e2d688755a422d0a68b754842321c68b755a4232036978b5a422d136008b755a420258b755a42320f68b755a50422c68b5a54422f1368b755a423d2d6755a42320a0568b736a5a423268b75423e321c69e8b755a422c6
  | 6, 2 => 0x755a423e2f0a69e755a54422f68b755a42240169d8b755a423268b755a42332d68b5a4b423213600755a420a0158b75423c321c68b7e5a42322268b675a4232136756a5a32240a6918b7542241c68b755a422f2268b755a422d0868b755a422f2969c8b7554422d6
  | 6, 3 => 0x8b755a422f0e68b7f755a422d68b5a4232130a6755a43422d0a68b755a50322469e755a4b423268b5a42362d1369e8b75422d1c69e75675a423268b81755a422d60091755a542458b755a42320d69e8b755a322468b755a3a2d2468b78755a2d2460090755a54425
  | 6, 4 => 0x8b7c755a423268b755a3e2d246008b752f241c5755a423a2d0a68b705a423c326008b422d1c1358b835a422d1368b755a52322468b5a46422d1368b75422f1c0a68b7e42321c1368b7e5a42320e6008b5a32241358b887542362d68b7550422d1c68b75422f1c136
  | 6, 5 => 0x8b80755a42326918b75705a246755a42362f0a68b755a422c0a68b755a542f2468b755a4d42326755a5042320a6908b75705a4268b5a54422d1368b755a422c13691755a5442246918b755a56246755a422f0a036755a42320a0869e755a42320a68b5a4232130e6
  | 6, 6 => 0x8b755a3e3a2f68b75665a423268b75655a322468b75675a32246755a5242320a68b705a422f1368b5d5a422f1368b755a59422f6918b755a423a6008b755a2c245755a42320a066005a4232130a5918b78755a4268b755a422d2268b755a422d2969e8b705a422d6
  | 6, 7 => 0x8b7b7542321c68b755a362d2468b755a422f0c697755a422d0a69e75705a422f68b755a3224136938b755a422f6755a54422f0a6958b755a423268b755a422f2769c8b755a422c69b8b755a42326755a423e2d0a60075422f1c0a59e755a54422d68b75615a2d246
  | 6, 8 => 0x8b5a4232130c6008b752d241c58b82755a42326918b755a241c6008b7558422d58b756f5a3c3269e8b5a50422f68b7e7532241c675655a42320a68b75422d1c0a68b7e755842326908b755a421c600755a422c0a58b75422d1c1368b755a422d0e68b755a32240a6
  | 6, 9 => 0x8b7554524232600755a32240a58b5d5a422d1368b755a59422d68b756e5a542f68b755a423f3e68b5a422f131168b755a4232096755a42362d0a68b755442362f68b755a542d2468b754942321c6988b755a42326755a4232130a6755a422d0a0368b5a422f1c136
  | 6, 10 => 0x918b755a423668b755a42322a68e8b755a422d68b88755a422c68b87755a423268b7e705a322468b75422d241c68b755a42392f68b757042321c60075422d1c0a583755a422d0a68b75705a2f2468b84755a423268c8b755a422f67e7542321c0a68b705a422d136
  | 6, 11 => 0x8b755a422f0065a4e4232130a600918b75421c5908b755a504269e918b755a2468b755a422d0c69e75705a422d6008b756e5a2d5755a42320a046938b755a422d6755a54422d0a68b7e756e5a3268b5a50423c326008b755a412f58b755a422d2768b755a4232056
  | 6, 12 => 0x8b755a2f241c68b5a4238321368b755a42412f68b756c5a423268b5a422d1c13600918b5a241358b5a50422f1368b6f5a422d1367e705a42320a600908b5a421358b75423a2f1c69e8b5a50422d6918b755a5024675705a422f0a69e8b5a422f136008b755a423f5
  | 6, 13 => 0x8b7e775a423268b755a53422d68b5a422d131168b755a423a2c6009e90755a4258b7e6b5a423268b5a423e321368b755a422f2068b755a42322b68b755442362d69a8b755a422f68b77755a422f6008b75645a4258b756a5842326978b755a3e2d68b887550422f6
  | 6, 14 => 0x8b755a422f2e6918b5a42241368b705a423a2f68b78755a422d68b5a4842321368b755a42392d6755a422f0a0568b75705a2d2468b83755a3a2d68b75423e2f1c68c8b755a422d6009e91755a2458b755a42322168b755a42402f6008b6b5a422d58b756e5a542d6
  | 6, 15 => 0x8d8b755a422f68b75645a544268b5a4232130f6908b755a421368b7e745a423268b755a423e2c68b7e7742321c68b75745a422f68b7775422f1c68b755a422f0368b5a423c321368b755a4c42326755a422f1c0a60091755a544258b887548423269e755a423e326
  | 6, 16 => 0x8b7f755a423268b5a50422d1367e765a42320a68b5a42363213600908b755a245918b755a240a69e8b7542321c69e8b755a2f24676755a422f0a68b75423a2d1c675705a422d0a69e8b5a422d136918b755a241369e91755a422468b755a422d0068b755a4232066
  | 6, 17 => 0x8b5a2f241359a8b755a422d68b77755a422d68b755a3832246755a54423e2f6908b75715a4268b756b5a422d68b7e5a50322468b7542362f1c68b887550422d68b755a2d241c68b755a42412d68b5a422f130a68b755a502f2468b8a755a423268b755a58422d6
  | 6, 18 => 0x755a422f0a0860090755a420a5755a422d0a0568b5a5442321369e755a422f0a68b5a422f130e68b75423e2d1c68b755a42402d69c918b755a2468b755242321c6755a423a320a68b756f52423268d8b75422f1c6008b42321c1358b755a422d2068b5a4232130d6
  | 6, 19 => 0x8b75745a422d6978b75422d1c68b755a3c32246755a4238320a67e5a5042320a68b7775422d1c68b755a422d036755a422d1c0a68b7554422f1c60091755a240a5755a50422f0a6948b755a42326756f5a422d0a68b705a423a2d68b755a42362c69c8b5a422f136
  | 6, 20 => 0x91755a42240a68b7b5a4232136958b755a422f6755a4842320a600908b75554259e8b755a2d24676755a422d0a68b755a54422c6918b75725a2468b754b42321c68d8b755a422d69e755a54423268b75695a42326008b75422c1c5005a422f130a5008b7a755a425
  | 6, 21 => 0x8b755a4232046908b88755a426755a54423e2d68b5a50423a2f68b7542321c0a68b7542362d1c68b755a2f240a68b7e5a32241368b755a42352f6755a423c320a68b5a422d130a6918e8b755a2468b755a502d2468b7542321c1368b755a42320e68b755a2f24136
  | 6, 22 => 0x755a422d0a0868b7e5a42321568b885a422f1369e755a422d0a68b5a422d130e6755a42320a0368b8375422d1c68b5a422f130c68b755a422f1568b82755a422f69e7b755a42326918b88755a246008b7532241c58b755a4a423268d8b75422d1c6008b5a2d24135
  | 6, 23 => 0x8b7e5a4f423268b5a422d24136005a422d130a58b755a4f422f68b755a59423267e5a4232130a68b7554422d1c68b86755a422f6755a50422d0a68b7d755a42326755a422f130a6755a4236320a69c8b755a2f2468b755a54322468b756f5a3a2d69c8b5a422d136
  | 6, 24 => 0x958b755a422d69e8b755a412f69c755a422f0a68b75544842326008f8b755a4258b755a422f056938b755a42326908b755a423a68b7e7042321c68b87755a422f6918b755a504268b7570422f1c68b756d5a422d6007542321c0a500755a2f240a58b4e42321c136
  | 6, 25 => 0x755b5a422f0a69e8b5a5042326998b755a423268b755a42343268b75705a422c68b5a50423a2d68b755a2d240a68b5a423a2f1368b755a42352d68b755a2d241368b7b755a322468b755a42320c6918b755a3a24600918b5a421358c8b5a422f136918b78755a246
  | 6, 26 => 0x8b6a5a32241368b76755a422f6008b735a422d58b755a42322368b885a422d1368b7e735a42326908b755a423e68b7e5a42321168b5a422d130c68b755a422d156009e91755a42500756d5a422d58b82755a422d68b755a422f116008b756f5a2c57e756d5a42326
  | 6, 27 => 0x8b7547422d1c67e755a32240a68b755a4f422d600918b75562458b5a423e2f1368b755a422f2b68b5a4232131168b86755a422d68b755a3e3c3268b7e765a423268b7a75705a426755a422d130a68b755442363269c8b755a2d246918b755a3e2468b88755a2f246
  | 6, 28 => 0x8b755a422d0569e755a423e2f688755a422f0a66a5a4232130a6918b75615a2469e8b655a42326755a4942320a68b87755a422d68b85755a42326918b755a421368b755a422c1c68b755a42322868b7570422d1c68b755a423d2f68b75705a3224600755a2d240a5
  | 6, 29 => 0x8b75423a321c6755b5a422d0a69e8b5a42321368b755a4232006908b755a42366918b7556422468b5a423a2d136908b755a423f6908b755a5542600918b755a2458b755a42332f68c8b5a422d1360090755a423e58b755a422f0869c755a422d0a69c8b7554422f6
  | 6, 30 => 0x755a42320a0968b755a4241326968b755a423268b7f755a422f68b5a42362f13600908b75421c59e8b75422f1c68b75685a423268b75735a422d68b755a422d116918b755a362468e8b755a2d246754e42321c0a6755a422d240a6918b755a3f24600928b755a245
  | 6, 31 => 0x8b7550422f1c68b88755a2d2468b76755a422d6
  | 7, 0 => 0x8b7542321c500008b755a2f24500008b5a422d135008b755a422f0a6008b7e5a4232136008b755a50422d6008b755a422f136008b755a42363268b7e755a5042327009e8b755a422d69e8b7e755a423278b75706a5a42327008b755a423c3268b88755a4e4232700918b755a42246008b755a4842326
  | 7, 1 => 0x9c8b755a422d6008b88755a422f6008b6a5a4232136008b755a49423269c8b7e755a4232700008b755a2d2459e8b756a5a42327008b7e755a32246008b755a422d0a68b7e755a42320a7008b755a422d136008b7b755a423268b7e755a42321370000755a422f0a5009c8b755a422f6008b755a5442326
  | 7, 2 => 0x756a5a42320a6008b755a423e2f6008b756a5a32246008b88755a422d68b756a5a42320a78b887e755a423278b756a5a4232137008b755a423a2f60000918b755a4258b755a544e42327008b754e42321c6008b755a422d246008b75705a423260000755a422d0a58b7e755a4232247007e755a42320a6
  | 7, 3 => 0x978b755a422d68b755a4e42321c7978b7e755a42327008b755a54422f6008b755a423e2d600008b75422f1c5008b755a52423268b7e755a423e32700008b5a4232135008b755a42362f6008b755a5042326009e8b755a423268b75705a4e42327008b755a423a2d68b7e755a423a3278b756a5a4232247
  | 7, 4 => 0x8b7e755a54423279e8b755a4e4232700008b75422d1c5008b83755a422d6008b7e7542321c68b837e755a4232700008b755a322458b756a5a423a327008b755a42320a6008b755a42362d68b7e755a4236327008b755a4232136008b755a4b42326008b75655a42326008b75675a4232600008b755a422c5
  | 7, 5 => 0x8b755a423a3269c8b755a4e42327008b75705a422d68b7e75705a423278b755a4e42320a78b83756a5a423278b755a4e4232137008b755a422f1c6978b756a5a42327008b7e705a42326008b75705a422f60000755a42320a5008b5a4e42321368b756a5a423e3278b755a504e42327008b755a54422d6
  | 7, 6 => 0x8b755a423e32600008b5a422f135008b755a4238326008b7e5a5042326008b755a422d1c60000918b755a245008b755a50422f6008b756f5a422d68b7e755a42321c78b7e756f5a423270000908b755a425009e8b755a422f600755a4e42320a6
  | 8, 0 => 0x8b756a5a42326008b755a422d58b7e755a42326008b755a422f58b755a4e42326008b755a42325
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa880000aa8800015400000154000002a2a00002a2a000050500000505000002a2a2a2a2a2a000000015555555400000002aaaa222000000005555000000000000aaa0aaa0000000015511551000000002a802a80000000005454545400000000a0a0a0a000000000545454540000000088888888000000000005555
  | 1 => 0xaa00aa2aaa2aaa015401544554455402a802a82aa82aa805500550055005500aa00aa0088008801540154010001000280028282828280015001515151515000aaaaa000aaaaa00140015555555540002aaaaaaaaaaa80005555050555550000aaaa0000aaaa00015554000141400002aaa800000000000555000005550
  | 2 => 0x8080808080808081000000010000000088888888888888890101010101010100aaa0aaa0aaa0aaa1454145414541454282aaaa8282aaaa85051515050515150a0a0a0aaaaaaaaa141414145454545428282828282aaaa850505050505050502aa02aa02aa02aa015555540155555402a88aa802a88aa8055005555555555
  | 3 => 0xa0a0a0a08080808141414140000000028282800282828005050404050504040a0a000a0a0a000a141400001414000028280000000000005040504050405040a000aa00a000aa0140014001400140028002800000000005000400050004000a0000000a000000111111111111111120202aaaa02020204040554040405540
  | 4 => 0xaa000000000000015151515151515152a2a2a2a2a2a00005454545454005400a8a8a8a8000000015151500151515002a2a00002a2a00005400540054005400a0aaa0aaa0aaa0ab41415555414155568282aaa800000005050555050505550a0a0a0a0aaaaaaab41414141414141428282828282800005050505050005000
  | 5 => 0xaa0aaa0a0a0a0a0b5415541400000002a802aaaaa802aaad500555500000000aa00aa00aaaaaaab5401540154015402a802a802a8000005500550050005000aa00aa00a00080015401540110011002a802a80200020005500550000000000aa00a000aa00a0015401100154011002a8000002aaa80005500000055000000
  | 6 => 0xaaa0aaa0aaa0aaa15541554141414142aa82aa8000000005550444055504440aaa00000aaa000015511551155115512aa22aa22aa200005544554450405040aa88aa88000000015511410155114102aa200002aa200005540554040404040aa808080808080815441544040404042a82aa82aa82aa82d505550545054505
  | 7 => 0xaaaaa000aaaaa0015555111155551112aaaa2222a8022005555444450504040aaaa8888000000015555010101010102aaa8808080808085555050555550505aaaa00aaaaaa00ab5554000155555556aaa80002aaa80005555000055000000aaaa0000a0a000015554000111100002aaa8000202000005555000000000000
  | 8 => 0xaaaaaaaa202020215555555414141416aaaaaaa802a802ad555555500005555aaaaaaaa000000015555551155540002aaaaaa0202020205555550055555500aaaaaa00aaaa00015555540000000002aaaaa2a2aaa80005555540055555400aaaaa0a0aaaaa0a15555414155540002aaaa828000000005555504055555040
  | 9 => 0x15555555555540002aaaaaaaaaa200005555555555005500aaaaaaaaaa0088015555555554000002aaaaaaaaa2a00005555555554005400aaaaaaaaa0a0a0a15555555541410102aaaaaaaa82800005555555550405040aaaaaaaaa000a0015555555515151516aaaaaaaa22222225555555540404040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3040c002682618c612482d3280067a80304000006826188410480902800648803012c002682618c61a142e368006fb10101200004826108418140a048006891bffffc00224613a473effffff003dfbbbfaffd2006de73a853edcff4f909fd99be800d2006dc72a812280644a909b500bc800120005c12201208040481099000a705212006de71885385c0b069096c99af040d2006de73a8532482d42909e588a704012006de71885304809029096488ab012d2006da73a851a142e46908ed9101012120049a6108418140a049086891bfaffc00024613a053edcff4f001dd9915aff0000006010043cdcdb0d0015899032ffc000682618841e5cbf078006d99
  | 1 => 0xfffffc002b6717b4f3fffffff003dfff5dfffc0029270734e3ffffffd003dbfffefffc002b6516b4b2ffff7ff0039f7f58fbfc0029210634a0fb7f6fd0029b7748500c0029210634a032324f000283664050000029210414a012300b0002026601012120049a6108418140a049086891fffffc002b6717b4f3fffffff003dfff5bfffc002fa367bce1fffffff802fffffffffd202fff77bcf3fffffff90bffffbffffd2026de73ac73effffff90bffbbbffffc0026c673ac73effffff803ffbb037ffc002682618c61e7fbfb78026fbb015120002482610c618370ab48026ab300500000200000042002300b0002022203052000068261884185c0b068006c99
  | 2 => 0x37644986008000000000b4820000000037640180000000000000348000055fff00991268942cbdffdb8d4a758db0101200980020902418140a044a04891fefffc803b6596f5beffff7ff0179f7ffefffc803b6596f5beffff7ff0179f7ffffffc803fe7f7fdfffffffff817fffffffffc803b6797f5fffffffff017dffffffffda03ffff7fdfffffffff91ffffffffffc803b6797f5fffffffff017dffffffffc803fe7f7fdfffffffff817fffffefedc803b6596f5be7ebf5fb017976e5cfffc0039258674aaffff7fd0079b7f5bfffc002fa367bce1fffffff802ffff59fffc0029230734e1ffffffd002dbfffffffd202fff77bcf3fffffff90bffff
  | 3 => 0x37fc498680a000000000fe820000000025fc00008020000000006e000000100037fc49a690a410000800fe860800000037fc498680a000000000fe820000001237fc01808020081402047e808110000037fc01808020000000007e800000000025fc00008020000000006e000000100037fc49a690a410000800fe860800304037fc69a698a410480902fe864880100037fc49a690a410000800fe860800000025fc00008020000000006e000000000037fc498680a000000000fe820000000037fc01808020000000007e80000aa000ff66ed976bd342002472b58a724005003766498600c2002300b0b4a222203040376469a6188410480902b486488
  | 4 => 0x2dfd00088430c00000006f40000ab012fffeedb7fbf75a142e76ff8efb5a80003ffe8591e373400000707f88224a30003ffeedb7d9f750000832ff866a4000002dfe8010c172400000306f00224ab0003ffcedb7fbb550000842ff8e484a80003ffc8591e331400000407f88004a30003ffc6da798b550000802ff8648059fbff7fedbb6f3ee1fb7fefdfeafbf7037fff7fe69a698e61e7fbfb7fea6fbb0050025fe00008062002300b06e202220305237fc69a698a4185c0b06fe86c99bfafff7fc6de7baa53edcff4ffe9fd990101237fc49a690a418140a04fe868910000037fc01808020000000007e800000100037fc49a690a410000800fe86080
  | 5 => 0xfefededffb659ef7be7ebf5fb6f7976e405002dff9218c57ac12300b06f60266a77ffffff6def9cf7fe7fbfb7fff6fbb005002dff00088472c02300b06f60222bfafffffd6defbeb5fedcff4fffdfd99a70403ffd6def9cb5f0480902ffd6488a40003ffd05c98431e00000007fd0000010003ffd49ae94b4d0000800ffc6080000003ffd498e84b0c0000000ffc2000a20003ffd6d8f8cb1c0000002ffc2400000003ffd498e84b0c0000000ffc2000000002dfd00088430c00000006f40000a50003ffd4def94b5f0000800ffd6080a60003ffd6dcf8cb1e0000002ffd2400bc8003ffd05c9a631e08040487fd9000a40003ffd05c98431e00000007fd0000
  | 6 => 0xa70523ffd6def9cb5f85c0b06ffd6c99010123ffd49ae94b4d8140a04ffc6891000002dfd00088430c00000006f40000a60003ffd6dcf8cb1e0000002ffd2400a40003ffd05c98431e00000007fd0000af040ffffedfffff7f2482d72ffde7acac0003fff85d9e773e00000707fd8224010003fffc9bed5f6d0000830ffc62a4000002dff8018c572c00000306f40224ad0003ffdcdfff7b5f0000840ffde084ac0003ffd85d9e731e00000407fd8004000003ffd498e84b0c0000000ffc2000000003ffd498e84b0c0000000ffc2000010122dfd00289434d8140a046f44891fffedfffffffffffff7ebfdfbffff7eefefedffffffdfeffbe7ebf5fbfffb76e
  | 7 => 0xfd8003ffddffff7bdf1804848ffdf0c4fe800ffffffdfeffbe380647affdb764e60003fffffdfcdfbe1000032ffd2664400003fffdb9ec5fac1000030ffc2264400002dff9218c57ac10000306f40264400003ffddb9ec5b8c1000000ffc2044410122dfd9238d53cd9140a046f448d5fefedffffb7d9ef7be7ebf5fb7ff976efcfbfffff97d9e77befb7f6fd7ff9b77ffafffffdffffffbdffdcff4fffdfdddfc8003ffd97d9e739e18040487fd9044e40003ffd97d9c539e10000007fd0044400003ffd9398c538c10000007fc0044e80003ffd9799e739c10000407fc8044400003ffd9398c538c10000007fc0044400002dfd9218c538c10000006f40044
  | 8 => 0x415122dff9238d57ed9370ab46f64af7fefededffb659ef7be7ebf5fb6f7976e58fbfedff9218e77acfb7f6fd6f69b77437ffedfffa3eddfedf7fbfb7ef66fff405002dff9218c57ac12300b06f60266fc8003fff97d9e77be18040787fd9264400003ffddb9ec5b8c1000000ffc2044ff8403ffdffffffbdf1c8494affdf4ccfc8003ffd97d9e739e18040487fd9044400002dfd9218c538c10000006f40044fc8003fff97d9e77be18040787fd9264ff8003ffdffffffbdf180484affdf4c4fd8123ffddffff7bdf9944a4cffdf8d5fc8003ffd97d9e739e18040487fd9044400002dfd9218c538c10000006f40044fd8003ffddffff7bdf1804848ffdf0c4
  | 9 => 0xfcd003fff97d9e77be1a340f87ff9266ec5003fff97d9e77be12300f07ff8266e75403fffffffddfff16b09b2fff66eee65003fffffdfcdfbe12300b2fff2666e45003fff97d9c57be12300b07ff0266e85003fff9799e77bc12300f07fe8266e35003fffffbfddffd12308b2ffe66e6415123fffdbbed5fed9370ab4ffe6af7405003fffdb9ec5fac12300b0ffe2266405003fff9398c57ac12300b07fe0266415003fffdbbed5fed12308b0ffe62e6415003fffdbbed5fed12308b0ffe62e6fefedffffffdfeffbe7ebf5fbfffb76eea500ffffff9feffbc32324f2ffea766405003fffdb9ec5fac12300b0ffe2266
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x711ce7ca268abe95ca43a3da6a94673a701c64ca260ab8118a43829a2294642a611ce7430588bf956803a3da7a926f30611ca70301882f85680121da7a826b105a0850fbb726f130bb4f8a3811b75cab0e201134986442ac512c4920892991910e201134986442ac512c4920892991910e20103498644028112c4820812990810e201134986442ac512c4920892991910e2011141840428c502c4120892981900a00101010004000100c0020012100800e201134986442ac512c4920892991910e201134986442ac512c4920892991910a00103090244020110c0820012110810a00103090244020110c08200121108100000100000002844000010008000110
  | 1 => 0x8fe39b35d9f547ee75bc7d65dd6b9bd58fe39b35d9f547ee75bc7d65dd6b9bd585e38b25c9f507ee65b07d45dc4a9b5585e38b25c9f507ee65b07d45dc4a9b5585e38b0549d107ce64b07545dc4a8b5485e38b0549d107ce64b07545dc4a8b548fe39b35d9f547ee75bc7d65dd6b9bd50a021031d1254160318c1c20152318c1711ce7cb278abf95ea43a3da7a966f3a0e201134986442ac512c4920892991917f3cf7ffbfeeffbdfb6febfafbbfffbb711ce7cb278abf95ea43a3da7a966f3a711ce7cb278abf95ea43a3da7a966f3a711ce7cb278abf95ea43a3da7a966f3a711ce6cb278abd11aa43a2da72966e2a711ce7cb278abf95ea43a3da7a966f3a
  | 2 => 0xa5f5af0408d80e8f443061c7ea48a314000000000000000000000000000000005a0a10bbf3276160bbcd1c3815a758cb4a0a1033d1256160398d1c3815a358c195e3cbedeff797fee7f2ff45dc5e9f7f100240e9e7279170a3c29e0014161c6b711ce7cb278abf95ea43a3da7a966f3a500840cb2702b110aa43821810964c2a1e2051fcbe66d2bcd36ecb20893d95bb1a0050f8b626d030934e8a20013514ab100041c826029294c24283000814053a100040c826029010824282000014042a95e38badebf707eee7f07d45dc4e9b5ff5ffefefefffbfffeff3ffdffedeff7fd5eb8bafebf727eeeff17d5ddccedb5f8fe39b35d9f547ee75bc7d65dd6b9bd5
  | 3 => 0xe5ffaf0749d92fcf6cb175dffecaeb54e1dfae0341992d432c9134df76c26a44eeff3c36d87d686b1dbd5cbfa7e9f0c5aff7bf34d8fd4eef55bc7de7ef69b3d58fe39b35d9f547ee75bc7d65dd6b9bd58ee31834d875406a15bc5c25856990c580c30800401100420490140504400044effdbf1618d86e8f5c3d61ffebe9e3947a1c74da360af8119a4f82ba23b564aa6a1c341210086801180d00ba23a16080601c2402000828010801009a228060002a14341010084801100c00a2232120800a00101010004000100c002001210080a5f5ef440cd89e9f4432e3c7ea58a734f5fdefcf2fdabf9fee73e3dffadeef3ef5fdefce2edabe9fce73e3dfeadce73e
  | 4 => 0xefffff77ddfdffff7dbffffffffbfff5effffe77ddfdfd7b3dbffefff7fbfee5ebdffe535599fd533c9fb6ff77f36ee4e1dfee434599bd532c93b6df76d26e64eeff7c76dc7df87b1dbfdebfa7f9f4e58ee31834d875406a15bc5c25856990c56a1c74521408f811180f82ba23b164a0efffbf37d9fd6fef7dbd7dffffebfbd5fffffffffffffffffffffffffffffffff1dfeecb679bbd53aed3b6df76d66e6effffffffffffffffffffffffffffffffefffbf37d9fd6fef7dbd7dffffebfbd5efffbf37d9fd6fef7dbd7dffffebfbd5efffbe37d9fd6d6b3dbd7cfff7ebfac5ebdfbe1351996d433c9d34ff77e36ac4
  | 5 => 0x701c64ca260ab8118a43829a2294642a701c64ca260ab8118a43829a2294642a7b1cf7db378aff95fa4fa3fa7bb76fba711ce6cb278abd11aa43a2da72966e2a7e3c75febe6efabddb6fcbbaabbdf5bb7a1c74da360af8119a4f82ba23b564aa7a1c74da360af8119a4f82ba23b564aa7a1c74da360af8119a4f82ba23b564aa7a1c74da360af8119a4f82ba23b564aa701c64ca260ab8118a43829a2294642a701c64ca260ab8118a43829a2294642a701c64ca260ab8118a43829a2294642a6a1c341210086801180d00ba23a160802a1474501408d811100e82a2233124a00e20103498644028112c4820812990810a00101010004000100c002001210080
  | 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1dfeecb679bbd53aed3b6df76d66e6eaff7ff74dcfddeff55beffe7ef79b7f58ee31834d875406a15bc5c25856990c5fffdffde3edafe9fde7fe3ffebfde7befffdfede3edafc1b9e7fe2ffe3fde6aefffdffde3edafe9fde7fe3ffebfde7bef1ddeeca269abc138e53a2df62d4662eeffdbf1618d86e8f5c3d61ffebe9e3948ee118141850400a143c402581698084f5fdefce2edabe9fce73e3dfeadce73ea5f5af0408d80e8f443061c7ea48a3147a1e74fbf72ff971bbcf9eba37b77ceb7a1c74da360af8119a4f82ba23b564aa701c64ca260ab8118a43829a2294642a
  | 7 => 0xeeff3c36d87d686b1dbd5cbfa7e9f0c5aff7ff74dcfddeff55beffe7ef79b7f5abd7fe505499dc53149eb6e7677126e4aff7ff74dcfddeff55beffe7ef79b7f5a1d7ee4044999c530492b6c766502664a5f7af0448d90ecf44b075c7ee48a354cacb1833d13561623d9d1c3d15e358c59ee358fcfe77d07a97fede25857d94ef8fe39b35d9f547ee75bc7d65dd6b9bd58ee31934d87542ee55bc5d258d6991d58ee31834d875406a15bc5c25856990c58ac3181050114042149c1425056100c48ee31834d875406a15bc5c25856990c584e308044851004a04b054058448804484e308044851004a04b054058448804480c30800401100420490140504400044
  | 8 => 0xfbdffefbf7bffd73bfdfbeff77f77eeff1dfeecb679bbd53aed3b6df76d66e6ef5ffefefefffbfffeff3ffdffedeff7ff1dfefcb679bbfd7eed3b7df7ed66f7ef1dfeecb679bbd53aed3b6df76d66e6efffffefefefffc7b9ffffeffe7fdf6eff5ffefce6edbbedfcef3f7dfeedce77efeff7cfefe7ff87b9fffdebfa7fdf4effeff7cfefe7ff87b9fffdebfa7fdf4eff0df6cca661bb8538ed3969f26d4646eeffffe77ddfdfd7b3dbffefff7fbfee5eeff7c76dc7df87b1dbfdebfa7f9f4e5efffbf37d9fd6fef7dbd7dffffebfbd5efffbe37d9fd6d6b3dbd7cfff7ebfac5e1dfae0341992d432c9134df76c26a44efffbf36d8fd6eef5dbd7dffefe9f3d5
  | 9 => 0xfffffefffffffd7bbffffefff7fffeeffffffedf7fdbfd5bbefff6fff7ffeeeefbdffedb779bfd53bedfb6ff77f76eeefbdffedb779bfd53bedfb6ff77f76eeefbdffedb779bfd53bedfb6ff77f76eeefffffefffffffd7bbffffefff7fffeeffbdffedb779bfd53bedfb6ff77f76eeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffd7bbffffefff7fffeefffffffdf7fdbffdffefff7ffffffeffefbdffedb779bfd53bedfb6ff77f76eeef5ffefcf6fdbbfdfeef3f7dffedeef7ef5ffefcf6fdbbfdfeef3f7dffedeef7ef5ffefcf6fdbbfdfeef3f7dffedeef7e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x82080001040400020800000210400004206000084080001080800021000000000e000000180000002800000040000000600000008000000080000000
  | 1 => 0x142040002840400050800000910100012200000204040004080000061040000c206000184080003080800061000000a20800014408000288080005100
  | 2 => 0x242020004440400080808000e1040001c2060003840800070808000e1000001a2080003440c00068808000d100000182020003040000050820000a103
  | 3 => 0x11a2000023040800460808008c100000a22020014040400268808004d10000098204001304040026080000491010009220000120408002408080048100
  | 4 => 0x50224020a01880414031000280420105004402060108040c011008080e20001014400020188000068880800d0101001222020024040400468810008d101
  | 5 => 0x901440212018804240210084802201089a2402112408042226100044062010811a4000e0448041c051008380a2000700c4020e0188001c0210083802201
  | 6 => 0x4801a40090014800aa48100950112012a00440250234800a006900140022040b0224021501880428289008504d2010a0924021404880424089008480e201
  | 7 => 0x454042018a092402d4144805a824900b400a2026800a400941448052808900a440e202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 159 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 159 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 159 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 159 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 159
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 8 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 8 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 10 0 (NN s)
def CN : Nat → Nat
  | 5 => 333
  | 6 => 902
  | 7 => 124
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x36e6dd06341aa4e4334037c531c95a6231b0d287318ca19a316298df3152bb412fda52152fd705c82e5d9c592dd7856a2da249b92d62091f2bd49f032bb6e2482a7eab5d2a3472a62942567f25d4b3bb25946df92583e21c255e65f1255adc75226651e721fdd016213ed4db1f6894031d742be71c53d9cd1a3d9d9119df4e0419d4c67b17b655ee16bfcba8165ffa6e155a149913e67ce1139a4e54138e8d7a1374df91128ba52812564c5e11dbcc60119d529b112740e010a42fb70c99170a0ae10b500aa9acd908af99fa087d1dac06b030c1052bd00f043745d9042c533403c066ad038a213c03289cad023e54f501e553f301601b1200ea749600cf46d5
  | 5, 1 => 0x685f50b366963e9365fac19765abf6db64cdbcf8644db27e639473e562a40fee6118262b60681beb5e8f26075d95829f5d38d0555c4837445abaca2c5a5310a25a15fcd858184eeb5815664757c5e5cf579d1a0256d5bca65697b91c55efed5e5520dbb954a8528a53dc6b4052b6dd5d52b55c6d51eb4e0c51d54a3351b51db050778ed84f0e3a704cde19314c09f59f4bfdb7264bb708f84b8245e04b52b9404a70dfc04a6fb50f4a5df82d49d8306c48f3329548b25dcc482ccf6f47c0968d4790c82a4732da5846f429f046c2f73a460958be42b858803fa42c423e732a3a3d7e4ceb3b50c5eb3b0dd7453b0ad9bd3aaef6a8395b68cf381e33f537c0969b
  | 5, 2 => 0x95c9c4d6939f19449394468e93787a5492fdbf6591947fc091247d9490d111d38f6e54ea8f05854a8eaa6c298e5ddab78ddc34cd8d92f4448d66023a8d0d9a748cd52b178c780d538b5c10098b5bef1a8b2abc648af176718a889f5b88cc07d788253e4f85d3f3cd848fbb8483524b6c833387ef82f04fd182af7b0882826650825621e480397d5a7fdd20eb7fc17bb37ec47f717db789827d72229c7a2bc93379177b6476a18faa757c755b75496e46750af48174eb6ee6743ac51a72ca51157195ff2770f6cdce70f1843670c2264b6f6176f66efa767c6ebcacb26e4d773b6e3cfe696df224436d3c39e16cbb27816c646b036b52ead26b1d591c6a84b376
  | 5, 3 => 0xce85b9cace843eb5cc2a405fcb657900ca4dd72fc9e92e55c9adc84ec8494062c6330426c539e0d3c4edbe39c3abbc83c38798d8c2c7461dc22e0f58c1c4b991c09eaa1ac06db71bbe47c29abc6ae1d8b942dd20b8e0a84fb893d9c0b88e7d9fb8746f6db6cffbabb5d6d858b522bf96b510abb6b4e09519b448b408b404b0cfb2869ec2b2085ddcb1ec72b3b19faefab085010ab02cac6eaeadb2d1ae8a506bac3833baac1fffb2aa4b6cf0a95eefe3a92b7524a4f1bf0ba463d755a43a91c2a37cb01da27d3342a1608c44a087860f9e0d74a49d4728c39d3e538c9d12db719bfbd4509ab4aaea98f603cf98e430ae98532ea0978846ca96ac3098962bac2b
  | 5, 4 => 0xf63df38bf56b25aff4e8992af4921f7af46b89a7f32840edf2824b78f0e41255f093e7ebeec99100eebcba66ee985e4aee844b09edb1ac9deb7ec669eb5da889eb2ef93fead0dbeaeac8dd3bea7dbb1fea31aa91e8901540e849c584e7f48ce0e7b3b817e7033ddae59f5b9ce59f47c6e45a38cce3c53872e386c55fe3555554e3289260e31b9d4ee0dfc482e0739f63dfefe290dfd11b56dfce4a27deed68d4dd996b19dd888f41db1c1704daa53efdda5302eeda228c06da0f3190d733ed3bd732b7a3d6ba482bd5499e19d513268ad3f5a6efd36f4f91d3106d25d1c0cb63d1bf6490d19117d3d105dcdbd0d45058d0a9dbc7d001b295cf694018cf2aca21
  | 5, 5 => 0xffbc9496feee5d3afeebcd65fe56065bfdaa8445fda6bd88fbb09223f94b10d5f93766bcf8fc5876f74d2846f7481fd5f687ccad
  | 6, 0 => 0x12c6d92712ad228512461eb011c8a4ad119de6b2113a7a9f10c692c610c1981e10bc82da10aba0561094d0c310452d5c102fa63b0fcbd32f0f9f7bc20f8197190f30fde90f0569e00df60a700d603d620d3050e80d270bb80c99170a0c8c108c0c69868c0bce46440bbe3da60bafa0820b8871bd0b281df30b1203990b085aea0ae767d10ad6bee70a601c680a375cd409f3cc5a0941a0ca091b452108b6763f0857f35908179fb0073cabaf06fcea940667d2c7064abe9e0636fc400577b48a046f0760043745d904278db7034cc2e202fccd9e02e8ae7602bfb1cd02b30c4502587f5e02274ca8019b2e28018fa1c00171c4a70132943e00ccb45000220c82
  | 6, 1 => 0x226cf8c421597d40214c2bb021307d332121729a20f8cee720f6269620e937f120cabb1120b8053b2065f0f12051a90c1ff3597f1fc044ab1f9f9ad51f8c55aa1ed08c1d1eb1c31f1e19899d1ded97821dc06ee41ceac5301cdd1df91c9359631c7d3fda1c62e90c1bc1fa9d1af76f701aabc73e1aa4217b1a79709b1a77c7a71a60f8a71a3d9d911a38d81419b22eb91943b97d1903200418fbc58e18c456a21842e4be180e345517b936b617b72a4317b655ee1794c085172ce09d16d4ca3316c101f216bb062b15e83f131599a88c154434ba154376031501bd4314dabd0514b7969d139a4e541364ba4b1355d8d11352fa22133c174a1326348a1308cc5f
  | 6, 2 => 0x3235777932150cfc31d1340a3173b69d3135129530ecd8fe309c0ce330592f113043c7ea301ebccc3005780d2f8dc5592f5d5ce72f265e2d2f1ad4f62ef0b2372eef5e252e5c8bc22e59ed202df307d52debba182d8b32a72d2ffca62d2095b22ca8d1e42ca4a10f2c2e6afc2c0fc8bf2be2d4772bcc83902bb6e2482bb691f42b8ea5a92b5dd8fd2b3a08d42aa9c56e2a702a0b29fd525229e4ff8029d7667529c2915f29beef7529a42bec2957f7c72942567f28fa8eab28cec73327dd5e9b27c2b0d6270d8fe726d2e27b265d9e80259bb13e252c0337252bc5f32518072024dc54e8244abdba240c4c002390d139235c2e09234c314a22dd9ca422db36ae
  | 6, 3 => 0x4476b09f43ff1d2d43f803f4438881af437c21f042befb0e427872214224afd74212625441ec718f41dabdb841c788de41add2ab4131fe9e40d83ead4082b7d04075ad4b3fdb46ce3f3992aa3f1c20c33f087e6b3eeef8253ee011903eaf1d6b3e4ef0c73dfba2d23de101393c9cb1393c7fe1103c512cd83c2f2c4e3b9b5a913b90409f3b8f81e83b4d48c63b0dd7453ad4832d3a21a54239538910389bb611389af75a3874fde73864d237384e4bf53822ba4f37dccaa437bbdcd83727700136fc7e4e36e2178936c831cd36a1b97c363ea1a23584a3573430462c342c4e793419197533f562683330c951331edb2b32d04c7a32af39c532a51daf3280db6f
  | 6, 4 => 0x508a330050790f2650495e37503b520a501ca85d50040a144febac854fd4a9d74f97a7cb4f8876614f7af9ae4f5259324f3be4cf4f0549ef4ed7556c4ea037d74e9932e14e37f1b84e2c780d4df53c0e4db1f9424dacbfe74d6f78384d5eab4d4d54d3a94d53f2ec4ce1e6e64c89cfa04c8498174bd84eaf4b98e6564b7f6d5a4b7e22fc4aed78b64ac8185b4a759e844a74304f4a70dfc04a5d770a49fd507449aeb0bd49aa798f499a0fbe497959324968b5bc493dea9349216d0148f3329548ad984f4853ddc147febe8c47fdffd547c2f37d4732da584708af1f46bb4e75467ea7a8460e017545ca288345c740d645a1aa1d45631431451bebcc44ad8d1d
  | 6, 5 => 0x66963e93662b986d660c1ff765eb532365aa6f5a653e03c56505540265007d2a638fae6863891b3c62a5bcad62723de962528db2620f562461f9b5fe61d8caba616ad6cd6118262b5f8dc6625f32b75e5f224eff5e9a4c575e5d17965dfddcce5ddfd8915dce554d5d392c2e5cb7dc245bf81cc45b8951055b0dd50c5afa38845adb316a5abaca2c5a866d6d5a1eb8ca5a117ffd5a0cd42e59fb86ad59bda9ff5920845058d91696589215215879016a58563b10583577ed582b078f5821cf9757cb001856f4026a562a26dc55efed5e54ad4c6d547c4b6f54687809542d6c8254232e2f539ebd5652d24921528e114551965fdf50e001f150d807ea50c835f7
  | 6, 6 => 0x7d4264927d2307bf7d1800dc7cf2181a7ce8fb697cb7da467cae3f287bdbf6d37bc3d5f07b62296b7b4d420b7b35d1fe7b02626b7a5f98b67a3e4c2579c09e62796d09da7881bafb76e208fb76a859d576523c357594f4447551b77075496e4674efdf0c74685c7d742f89417424393a739d482173557bac730c583e72a9da89720e8b327169db4b7132935570f7124a70ea57b870ab744370aa6f7570a982ef6f5b014e6dfa3c5a6db8f33a6db4f8616d738d916d4e52e86cadf69b6bc883536bb439126a90c1b56a8b993a6a6c73d46a0edb8f69d574ad69920e3c692c775568f17cbe68cf341767ee39f267ad30e967a4e7bf67705ff166aea64e66a04211
  | 6, 7 => 0x8d8711048cc75e008c83f8ac8c6e8efa8c26b56e8c218fa68be7640f8bb9e1c98b32a04a8b04a8ff8b03fdee8af176718a2b993d8a016f8989782f8289329d5b8885a90688253e4f8767d63f875a101387527926873aa9388730977f86e516ec86e09c9386864e8d867730d6866c8d068634cdb6862d93e385fd3e0485f74ee385d3f3cd84dfda798499764084921bca83f7088283d392d7839291bc8360fb65830753fb82f9f79082a3ebd38275eeb3826ad798820ce30481f1cdae818518768159b52980b958e98090ad85807fac0f8053948b800e7cbe7fc17bb37f6299947f0e61d27ee9505e7e4279557deca0477dd706e87db42a847d6455857d4cefea
  | 6, 8 => 0x9f2d73bc9ef53df79ec082bf9e8d53559e7b792b9e3f0b879dd321c39dab63389d678a469d54de909cd597849c5a6d279c0899409bf533ce9bede1b49be701279b89bde99aa8c2489a5804cc9a13158199ffdb2c9956548e9953c1c498e9593e98b6ebee9891377b9833d0159786bb5b96f5f5e296c37d859643a50e95fc6ae495db6e6b95b86a1695b3f9e794fe969a94a2b47b9490e4e7945e59b7943ae17f93cc74d893ad2cc49373b4d792c1bccf92259b8b92084f0391ff3365916bde1b9154d629912c2a6b90d5854690cb0ee8909e7e1790096c868ff3b6008f89ddaf8f4240e98efe3bb08ef284458ecd627d8eb5e6a08e6013948e53c1018da77799
  | 6, 9 => 0xaf0dcb3fae74d64bae5c2a56ae1cb33dadf05bd0ad39bea2ad23b591ad0c9604ace3052eacbdf133ac401158ac1fffb2ab31d17aab0e3e9baac1ad21aaa6b8c3aa64a06caa28f05ba9ceb22da9ad1fc7a962e3a7a94ed03aa9321c01a92b7524a8898db2a8889954a81ea07da7f0f797a7e99d21a7a956c1a76cbf13a725d824a66ad969a6324e71a5a723e6a59251bda5816f39a52b41e2a5170262a503cea2a4e5cfaca4e41f0ca48f84a6a48ee01ca483a891a445fdf5a403bdbda3e4a231a3cb6d35a3612f1aa3491564a2e32719a2b6cfaca2b6c478a292d48aa256d3e9a2130047a1ef0a19a16944b8a10d2983a099e5e9a0683bbda02e17639f7b0c90
  | 6, 10 => 0xc173dfacc12a65c3c102e48fc0bf0b9dc07fc2acc073d515c06c9811bf6d94c8bf31cfc7be85b9d8bdca8772bdbf32d1bda61440bd934d47bd3870f7bcb43c9abc7c23c6bc76a782bc0e6d45bb868e0dbb297764bb26647eba1c8e9cba0f9facba055b02ba009585b9f5ec8eb972ba21b931baa8b90b1695b8b1d8b5b88e7d9fb8817721b869af75b81aee53b7e8663eb777ca62b7540012b74ca59cb6ae9b28b652e896b62d1fdbb616ed11b522bf96b4646f9ab40538a5b378d4a3b29a675cb27bb531b274dff6b261ab8bb25ab3acb24a059cb2087639b1a3da30b1889bc9b146c7bdb0c2758fb0588846affe8408affcee64affbebbeaf611934af3f809f
  | 6, 11 => 0xd7541af1d7457652d70f1a9dd69f2c03d5d8d7b3d5b92ce2d59c78a9d54d5e5cd4c2563fd49e79c1d49b80c5d47ef07fd39034ccd327a0b7d2cf18dcd2b7250ad21eafadd2170171d1ec3bdad1e1a053d1229a47d112f85ad0fecb09d073d3fad065ed0ad0221418cea83d2cce891920ce85b9cace399999ce118e6fcd5a1765ccad6bd0cc5f1ea4cbae1164cb7175c0cb100c80ca7d597bc9c25ac0c9993a53c930e0dcc87ea608c872f5e8c7f99dbdc7a494d5c79a7315c74b6eb9c679de13c62e3ea9c61cc3a9c5cda1a8c5748736c530244fc51c50e9c40f57a6c3d96c69c3c15dcbc3b825d3c3b07b47c35a0dadc306bfb8c2a3927fc1ad0e17c1893b6f
  | 6, 12 => 0xeb243947ead57825eac01b0cea3d5bf5e9744500e96adfeae916f631e8c54c7fe8108116e7de3c41e797c824e790c126e718df22e70fa72ae7068e69e65ead90e640298ae5486162e541b1aee5223ad3e51c355de4bf69e9e42693e8e3fe4f6be36f554fe30319dce2a4a7fbe2203333e1e49e3ee1bd9cb0e15973b3e11833dfe106bd8ae0dfc482e02c2911dfe98311df8881bcdf878baadf503134de839a4ede66fa38dde55a01dd8b16c5dd789f2ddd672103dd2e4048dc6585dedc5800a5dc4a21ccdbc130ccdb4b17dddacb947adaa5b390da4faae1da3f6721d9e061f6d930c24dd925633bd8a653a3d88a11b3d86d9421d83b799ed82ed874d7c1ea25
  | 6, 13 => 0xfeb5ff2afdfd34e7fdae581bfd9ea53ffd962119fd6d7d12fd420b28fd38dddbfd1ed0fcfcd56886fc9732f4fc7971e2fc381f54fc34d453fafa2682fa9491ecfa3e2452fa194be3f9fa44e7f9ead65df9ea173df96a02dff9493e66f93aa627f9219bcdf8d74d7bf88a7adef7f2c500f7874988f6e7b623f6c9e178f6ba532af6b116e4f687ccadf67be79df672afa5f66b0519f65152c7f5aa9909f593b359f50221a6f48a2ae5f438b0cef37928e8f34d38eef303f61bf2180e0ff20d8e09f1e2ab49f1a2d5f2f149d6b3f124f1daef945754ee767df2ee3ca600edd6e09fed2bffb1ecdc9aa5ecaf0677ec6dc420ec2820d5ec16024beb97a809eb92e035
  | 6, 14 => 0xfff4aff3fff1a061ffca45a6fefa74cffee2f735feb9a006
  | 7, 0 => 0x7f28e16c7f03d98a7d4cefea7ccd7b8e736dd1a1731bbd6f72db2588709df2ce6c9c546d68e5567067a4e7bf616ad6cd5f32b75e5b9ef24d5a55580957e336d557e2781e5467a6c853dc7c3d4ce1e6e64c7fd29a4ad47ae34a8681084a7d491044f41d0b3f2ed2b23ee011903da594033d3394073926cec837f56e21346e472e3441efc1328a33f030d8c6ee2fb477982deafb612d2ffca62b6896532aa9c56e2957f7c7267fab5424708675242cad8321db51da1f7c0f2b1d44b5ab1bb1da701b5608241b0c963c1a38d8141804e7bc15b7a78211c9cc3c0d3c54130cbc72200c99170a0b5e997d0b573f0706605fe605ae739b040787cf02274ca801faf53b
  | 7, 1 => 0xfd6d7d12fb08b190fab9f06ef438b0ceeff19a92ef945754ec3ce714ea4e3e79e55f6f94e531d6a5e3fe4f6be0d1f76bdc91e419dc51691cdb726faad9f6033ed79d2b27d6177c6fd5e93bbcd4191629d1229a47d0c273b1cfe6903ece870163ce4f93c6cbf33e0ec872f5e8c738785bc301a74bbdd4d419b9f5ec8eb9475bf0b8c779fdb3e008abb13225f5b0c2758fb0128facaf93ea70ac60d47bab6e3632a3a24136a1bc92ada16944b89fd82e499e7b792b9c0957f79c0899409786bb5b94509d9a9179b1e4916a77718cfc79258cdcff488aecb0f48836e7e486b9d3308463c87c83a8330482f9f79080af3a7a
  | 8, 0 => 0xfd6d7d12f438b0ce4a8681082957f7c7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa4ae6e0281d3c10e00eb518485620edee8bd3bc44da62e90b0420f4aaf40b3500a940b82a03c616a85810e1c59f551844d541c526c282083
  | 5, 1 => 0x2d9e96c3e027c85164307ae9811d162e91f0e0232ebda77073e1c3880608b9d05d8380b89b4c1111bba0afc45e92d0430be05a480014ba1f
  | 5, 2 => 0x2e293552c28507d02c437142ca28a8013a61132b80cca400015b86373fa13e2516a38b0e2e094dc80b41000a0c710d69593e0040b067401f
  | 5, 3 => 0xda1cb410c1c3c8bea83540452380107cfef0fcd42f413850055ca3d96e5841f4d2150b072d4002b50100915152a50741681600587c6a83eb
  | 5, 4 => 0xe0a40214aac640488a789aa37c156760873e28a731923420542b50beaa8e94007f9c1de77280a96f9aa00745a83ed41021750f8200a0a56
  | 5, 5 => 0x142d5c048160c3963a29451
  | 6, 0 => 0x3ac4005040001d00f1103145ca0000fc22c10dc08082e180344aca0504091000cc013500981be06a1a880421026080c12006ec3063e501a6
  | 6, 1 => 0x3e74002602c4062d09304061c008560818306fcfa80ee1a9d047d3b02879c800c58a0304a1a8b3a2820d162c8283e7442806a03802cc0126
  | 6, 2 => 0x658a0b4c345a800c001d1a147945011e0b280c01416ad982000141d44101886085a856a3c20e5050e9700080193a0020a0810002282020b
  | 6, 3 => 0x322830b50083080614e803a98206320018b3a2c882102993c642c2002851a88283580a10d411726a000428ad400062042a107503508a1804
  | 6, 4 => 0x70a060f040da8454f07a16008f850608782501542a3074d8028201034c3184406a109d3e64119083d00816155280608da61ef9e130c11328
  | 6, 5 => 0x4286ab04c042c4c74285000000f3ca01340e7c2a81e00fac04a01030c08b1908740080a0819450a8a14040c12e400cba21ea8005000cea7
  | 6, 6 => 0x3b1563204a182b6a80c9d040800b28c131d48646141aa043f0414198163058d662010c18886983a18594168800c0c8a09d167430c0098103
  | 6, 7 => 0x6aa040210ad40b107d1140474199040d58f14340071000eb050fc19d520cf9d009940d180018244b05057a0851700a0006187ca05501040e
  | 6, 8 => 0xa14308120d39d3af01964a981a8501c79610146223a5c30000654412c4018f4c74a0b0cf10071a51035543c308281153f0410e830408b8b
  | 6, 9 => 0x2ce052b500c1031e001147e1938b169841450201154c30e8a100811d3a1020078503005e206b550f01a016180034418ebe5291fb5100d403
  | 6, 10 => 0xcd45086a0818b780812a78a8a19005040c78a0785286ca80501142f507ce8806a94143a3078004640350034e8c10015192d0c037502ca03
  | 6, 11 => 0x6301ab16201281a346863a2c0192820100800800254a028306006050c2c1a80c204026e14e03165d407567cebc065ce823a742bc7c85402
  | 6, 12 => 0x54a013c14d8b8b4c0c2a8102018c0608a055065333080831d0450100007419f0018180280cb84062d83c0028603429942804a0584403dfa8
  | 6, 13 => 0x86021d288d8143aadf804c74a05609d9b2403183c74a8514102140006754280ccc00304c0d1d285803000581045a5033f082c5352880502
  | 6, 14 => 0xea8064038c
  | 7, 0 => 0x400000040818008000040600002000810206000000608002080010300081000000183000010000002030010182000800002080000400180
  | 7, 1 => 0x800000001800400100080818000101000800184000800204001800008104000000004001020008000040c004000c1000000003
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 31 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 7 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 8 s ws hint
  | 2 => checkCutEntry dom_98 roots_98 6 s ws hint
  | 3 => checkCutEntry dom_108 roots_108 6 s ws hint
  | 4 => checkCutEntry dom_144 roots_144 6 s ws hint
  | 5 => checkCutEntry dom_155 roots_155 5 s ws hint
  | 6 => checkCutEntry dom_168 roots_168 5 s ws hint
  | 7 => checkCutEntry dom_171 roots_171 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_172 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_171 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_172 goalM u ys) : RunD dom_172 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_172 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 212 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 212 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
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
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 499 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 480 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 499 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216)))) (range_split (range_split (range_split z6_240 z6_264) (range_split z6_288 (range_split z6_312 z6_336))) (range_split (range_split z6_360 (range_split z6_384 z6_408)) (range_split z6_432 (range_split z6_456 z6_480)))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 109 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 109 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) := ((roots_172.map (· &&& dom_172)).sublists.all
  (rootCheck dom_172 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_172 roots_172 goal_172 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_172

theorem low_172 : Lower dom_172 roots_172 goal_172 9 := S_172.noCircuit

def dom_173 : Nat := 0xffffffffffffffff
def goal_173 : Nat := 0xfafffa32fa22ea
def roots_173 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_173 : Lower dom_173 roots_173 goal_173 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_172

def dom_224 : Nat := 0x808080808080808
def goal_224 : Nat := 0x8080800080008
def roots_224 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_224
def pairsG : List (Nat × Nat) := [(11, 43), (27, 19), (59, 51), (59, 43), (11, 3), (27, 51), (11, 19), (11, 35), (27, 43), (59, 19), (27, 3), (59, 35), (11, 51), (27, 35), (59, 3)]
def r1sG : List Nat := [0xb, 0x1b, 0x3b, 0x3b, 0xb, 0x1b, 0xb, 0xb, 0x1b, 0x3b, 0x1b, 0x3b, 0xb, 0x1b, 0x3b]
def r2sG : List Nat := [0x2b, 0x13, 0x33, 0x2b, 0x3, 0x33, 0x13, 0x23, 0x2b, 0x13, 0x3, 0x23, 0x33, 0x23, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xb0b0b030303, 0x1b1b1b030303, 0x3b3b3b030303]
def goalM : Nat := goal_224 &&& dom_224
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9edf8e44
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000808000008080000800080008000800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x128337977fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe6b49330109
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_224 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_224 goalM u ys) : RunD dom_224 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_224 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_224.map (· &&& dom_224)).sublists.all
  (rootCheck dom_224 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_224 roots_224 goal_224 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_224

theorem low_224 : Lower dom_224 roots_224 goal_224 4 := S_224.noCircuit

def dom_268 : Nat := 0xa000a000a000a00
def goal_268 : Nat := 0xa0002000200
def roots_268 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_268
def pairsG : List (Nat × Nat) := [(11, 43), (11, 9), (57, 25), (59, 43), (57, 41), (27, 25), (11, 41), (57, 43), (11, 25), (27, 43), (59, 41), (27, 9), (59, 25), (57, 9), (27, 41), (59, 9)]
def r1sG : List Nat := [0xb, 0xb, 0x39, 0x3b, 0x39, 0x1b, 0xb, 0x39, 0xb, 0x1b, 0x3b, 0x1b, 0x3b, 0x39, 0x1b, 0x3b]
def r2sG : List Nat := [0x2b, 0x9, 0x19, 0x2b, 0x29, 0x19, 0x29, 0x2b, 0x19, 0x2b, 0x29, 0x9, 0x19, 0x9, 0x29, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b090909, 0x1b1b1b090909, 0x393939090909]
def goalM : Nat := goal_268 &&& dom_268
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcc7f2728813d8f770a31e436be62c6c3777b8f02494040d
  | 4, 0 => 0x2494040d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3ea7a33d51d60f327ab3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0008000800a000a0000000000a0000000a000000a000000000000008000800080008002000200020002000000a0000000a0000000000a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb49cfebcb49cdf6b209401434b63
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46d946d9112400000289fd76eedbb926
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 8 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 0 = true)
def wireS (i : Nat) := if i < 8 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 8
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_268 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_268 goalM u ys) : RunD dom_268 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_268 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
def RootG (s : Nat) := ((roots_268.map (· &&& dom_268)).sublists.all
  (rootCheck dom_268 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_268 roots_268 goal_268 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_268

theorem low_268 : Lower dom_268 roots_268 goal_268 5 := S_268.noCircuit

def dom_269 : Nat := 0xa0a0a0a0a0a0a0a
def goal_269 : Nat := 0xa0a0a020a020a
def roots_269 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_269 : Lower dom_269 roots_269 goal_269 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 3, 11)] (by decide +kernel) (by decide +kernel) low_268

def dom_321 : Nat := 0xaa00aa00aa00aa00
def goal_321 : Nat := 0xaa0022002200
def roots_321 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_321
def pairsG : List (Nat × Nat) := [(15, 47), (11, 43), (61, 29), (15, 13), (11, 9), (61, 45), (57, 25), (31, 29), (59, 43), (57, 41), (27, 25), (63, 47), (11, 47), (61, 47), (27, 29), (15, 43), (59, 47), (11, 41), (57, 43), (57, 29), (15, 29), (11, 13), (31, 47), (11, 25), (15, 45), (27, 43), (57, 45), (59, 41), (31, 13), (63, 43), (61, 41), (27, 9), (31, 25), (61, 13), (63, 45), (59, 25), (15, 9), (63, 29), (57, 9), (61, 25), (11, 29), (27, 47), (11, 45), (57, 47), (57, 13), (59, 45), (15, 25), (59, 29), (31, 43), (27, 41), (27, 13), (31, 45), (15, 41), (61, 43), (59, 9), (63, 25), (63, 13), (61, 9), (63, 41), (31, 9), (27, 45), (59, 13), (31, 41), (63, 9)]
def r1sG : List Nat := [0xf, 0xb, 0x3d, 0xf, 0xb, 0x3d, 0x39, 0x1f, 0x3b, 0x39, 0x1b, 0x3f, 0xb, 0x3d, 0x1b, 0xf, 0x3b, 0xb, 0x39, 0x39, 0xf, 0xb, 0x1f, 0xb, 0xf, 0x1b, 0x39, 0x3b, 0x1f, 0x3f, 0x3d, 0x1b, 0x1f, 0x3d, 0x3f, 0x3b, 0xf, 0x3f, 0x39, 0x3d, 0xb, 0x1b, 0xb, 0x39, 0x39, 0x3b, 0xf, 0x3b, 0x1f, 0x1b, 0x1b, 0x1f, 0xf, 0x3d, 0x3b, 0x3f, 0x3f, 0x3d, 0x3f, 0x1f, 0x1b, 0x3b, 0x1f, 0x3f]
def r2sG : List Nat := [0x2f, 0x2b, 0x1d, 0xd, 0x9, 0x2d, 0x19, 0x1d, 0x2b, 0x29, 0x19, 0x2f, 0x2f, 0x2f, 0x1d, 0x2b, 0x2f, 0x29, 0x2b, 0x1d, 0x1d, 0xd, 0x2f, 0x19, 0x2d, 0x2b, 0x2d, 0x29, 0xd, 0x2b, 0x29, 0x9, 0x19, 0xd, 0x2d, 0x19, 0x9, 0x1d, 0x9, 0x19, 0x1d, 0x2f, 0x2d, 0x2f, 0xd, 0x2d, 0x19, 0x1d, 0x2b, 0x29, 0xd, 0x2d, 0x29, 0x2b, 0x9, 0x19, 0xd, 0x9, 0x29, 0x9, 0x2d, 0xd, 0x29, 0x9]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xb0b0b090909, 0xf0f0f090909, 0x1b1b1b090909]
def goalM : Nat := goal_321 &&& dom_321
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def SW : Nat → Nat
  | _ => 0
def SB : Nat → Nat → Nat
  | _, _ => 0
def WB : Nat → Nat
  | _ => 0
def W1 : Nat → Nat
  | _ => 0
def W2 : Nat → Nat
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 0 → wireOK i = true := by omega
def wireS (i : Nat) := if i < 0 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 0
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 1 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 1 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2ff7d696
  | 4, 0 => 0x70daa1902ff7d696
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_268 roots_268 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_321 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_268 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_321 goalM u ys) : RunD dom_321 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_321 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_321.map (· &&& dom_321)).sublists.all
  (rootCheck dom_321 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_321 roots_321 goal_321 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_321

theorem low_321 : Lower dom_321 roots_321 goal_321 5 := S_321.noCircuit

def dom_322 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_322 : Nat := 0xaaaaaa22aa22aa
def roots_322 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_322 : Lower dom_322 roots_322 goal_322 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 3, 11)] (by decide +kernel) (by decide +kernel) low_321

def dom_337 : Nat := 0x3333333333333333
def goal_337 : Nat := 0x32333232322222
def roots_337 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_337 : Lower dom_337 roots_337 goal_337 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_49

def dom_346 : Nat := 0x300030003000300
def goal_346 : Nat := 0x30002000200
def roots_346 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_346
def pairsG : List (Nat × Nat) := [(8, 40), (24, 25), (8, 9), (56, 40), (57, 25), (57, 41), (8, 25), (8, 41), (24, 40), (56, 25), (24, 9), (56, 41), (57, 40), (57, 9), (24, 41), (56, 9)]
def r1sG : List Nat := [0x8, 0x18, 0x8, 0x38, 0x39, 0x39, 0x8, 0x8, 0x18, 0x38, 0x18, 0x38, 0x39, 0x39, 0x18, 0x38]
def r2sG : List Nat := [0x28, 0x19, 0x9, 0x28, 0x19, 0x29, 0x19, 0x29, 0x28, 0x19, 0x9, 0x29, 0x28, 0x9, 0x29, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939090909, 0x393939191919, 0x383838282828]
def goalM : Nat := goal_346 &&& dom_346
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b36814050f67b36
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000030000000300000080008000800080100010001000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba38ff3a3030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x59a90252eef61109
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_346 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_346 goalM u ys) : RunD dom_346 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_346 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_346.map (· &&& dom_346)).sublists.all
  (rootCheck dom_346 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_346 roots_346 goal_346 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_346

theorem low_346 : Lower dom_346 roots_346 goal_346 4 := S_346.noCircuit

def dom_347 : Nat := 0x303030303030303
def goal_347 : Nat := 0x2030202020202
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_347 : Lower dom_347 roots_347 goal_347 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 32, 40)] (by decide +kernel) (by decide +kernel) low_346

def dom_357 : Nat := 0x303030300000000
def goal_357 : Nat := 0x2030200000000
def roots_357 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_357
def pairsG : List (Nat × Nat) := [(32, 40), (48, 49), (32, 33), (57, 49), (56, 40), (57, 41), (32, 49), (32, 41), (56, 49), (48, 40), (48, 33), (56, 41), (57, 40), (57, 33), (48, 41), (56, 33)]
def r1sG : List Nat := [0x20, 0x30, 0x20, 0x39, 0x38, 0x39, 0x20, 0x20, 0x38, 0x30, 0x30, 0x38, 0x39, 0x39, 0x30, 0x38]
def r2sG : List Nat := [0x28, 0x31, 0x21, 0x31, 0x28, 0x29, 0x31, 0x29, 0x31, 0x28, 0x21, 0x29, 0x28, 0x21, 0x29, 0x21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939212121, 0x383838282828, 0x393939282828]
def goalM : Nat := goal_357 &&& dom_357
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe360adf06a107a91
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000030003000000000080808080000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3ab9383028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x14a5ab1edee1211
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_357 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_357 goalM u ys) : RunD dom_357 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_357 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_357.map (· &&& dom_357)).sublists.all
  (rootCheck dom_357 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_357 roots_357 goal_357 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_357

theorem low_357 : Lower dom_357 roots_357 goal_357 4 := S_357.noCircuit

def dom_389 : Nat := 0x3300330033003300
def goal_389 : Nat := 0x330032002200
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_389 : Lower dom_389 roots_389 goal_389 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 8, 9)] (by decide +kernel) (by decide +kernel) low_33

def dom_411 : Nat := 0xcccccccccccccccc
def goal_411 : Nat := 0xc8ccc800c800c8
def roots_411 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_411 : Lower dom_411 roots_411 goal_411 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_98

def dom_414 : Nat := 0xc0c0c0c0c0c0c0c
def goal_414 : Nat := 0x80c0800080008
def roots_414 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_414 : Lower dom_414 roots_414 goal_414 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_224

def dom_424 : Nat := 0xc0c00000c0c
def goal_424 : Nat := 0xc0800000008
def roots_424 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_424
def pairsG : List (Nat × Nat) := [(34, 42), (10, 42), (2, 3), (11, 43), (34, 35), (11, 3), (2, 42), (34, 43), (10, 43), (2, 35), (11, 42), (10, 3), (11, 35), (34, 3), (2, 43), (10, 35)]
def r1sG : List Nat := [0x22, 0xa, 0x2, 0xb, 0x22, 0xb, 0x2, 0x22, 0xa, 0x2, 0xb, 0xa, 0xb, 0x22, 0x2, 0xa]
def r2sG : List Nat := [0x2a, 0x2a, 0x3, 0x2b, 0x23, 0x3, 0x2a, 0x2b, 0x2b, 0x23, 0x2a, 0x3, 0x23, 0x3, 0x2b, 0x23]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b030303]
def goalM : Nat := goal_424 &&& dom_424
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1e229df93d4bff4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000c0000000c008080000080840400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x20919d2a1428ebd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7db45cbfbbc0443
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_424 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_424 goalM u ys) : RunD dom_424 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_424 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_424.map (· &&& dom_424)).sublists.all
  (rootCheck dom_424 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_424 roots_424 goal_424 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_424

theorem low_424 : Lower dom_424 roots_424 goal_424 4 := S_424.noCircuit

def dom_435 : Nat := 0xc0c0c0c00000000
def goal_435 : Nat := 0x80c0800000000
def roots_435 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_435
def pairsG : List (Nat × Nat) := [(34, 42), (50, 51), (34, 35), (58, 42), (59, 51), (59, 43), (34, 51), (34, 43), (50, 42), (58, 51), (58, 43), (50, 35), (59, 42), (59, 35), (50, 43), (58, 35)]
def r1sG : List Nat := [0x22, 0x32, 0x22, 0x3a, 0x3b, 0x3b, 0x22, 0x22, 0x32, 0x3a, 0x3a, 0x32, 0x3b, 0x3b, 0x32, 0x3a]
def r2sG : List Nat := [0x2a, 0x33, 0x23, 0x2a, 0x33, 0x2b, 0x33, 0x2b, 0x2a, 0x33, 0x2b, 0x23, 0x2a, 0x23, 0x2b, 0x23]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b232323, 0x3a3a3a2a2a2a, 0x3b3b3b2a2a2a]
def goalM : Nat := goal_435 &&& dom_435
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9cc900fc141c444b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c000c0000000000808080800000000404040400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3ab6383030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x25255a9eef61109
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_435 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_435 goalM u ys) : RunD dom_435 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_435 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_435.map (· &&& dom_435)).sublists.all
  (rootCheck dom_435 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_435 roots_435 goal_435 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_435

theorem low_435 : Lower dom_435 roots_435 goal_435 4 := S_435.noCircuit

def dom_436 : Nat := 0xc0c0c0c0c0c0c0c
def goal_436 : Nat := 0x80c0800080008
def roots_436 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_436
def pairsG : List (Nat × Nat) := [(18, 19), (34, 42), (50, 51), (10, 42), (2, 3), (11, 43), (34, 35), (58, 42), (27, 19), (59, 51), (59, 43), (11, 3), (2, 19), (34, 51), (2, 42), (18, 51), (34, 43), (10, 43), (2, 35), (11, 42), (26, 19), (27, 51), (50, 19), (50, 42), (58, 51), (11, 19), (26, 42), (18, 3), (58, 43), (10, 3), (11, 35), (34, 3), (50, 35), (27, 43), (59, 19), (59, 42), (27, 3), (59, 35), (2, 51), (2, 43), (10, 19), (11, 51), (34, 19), (18, 42), (26, 51), (50, 43), (26, 43), (18, 35), (10, 35), (27, 42), (58, 19), (26, 3), (27, 35), (50, 3), (58, 35), (59, 3), (10, 51), (18, 43), (26, 35), (58, 3)]
def r1sG : List Nat := [0x12, 0x22, 0x32, 0xa, 0x2, 0xb, 0x22, 0x3a, 0x1b, 0x3b, 0x3b, 0xb, 0x2, 0x22, 0x2, 0x12, 0x22, 0xa, 0x2, 0xb, 0x1a, 0x1b, 0x32, 0x32, 0x3a, 0xb, 0x1a, 0x12, 0x3a, 0xa, 0xb, 0x22, 0x32, 0x1b, 0x3b, 0x3b, 0x1b, 0x3b, 0x2, 0x2, 0xa, 0xb, 0x22, 0x12, 0x1a, 0x32, 0x1a, 0x12, 0xa, 0x1b, 0x3a, 0x1a, 0x1b, 0x32, 0x3a, 0x3b, 0xa, 0x12, 0x1a, 0x3a]
def r2sG : List Nat := [0x13, 0x2a, 0x33, 0x2a, 0x3, 0x2b, 0x23, 0x2a, 0x13, 0x33, 0x2b, 0x3, 0x13, 0x33, 0x2a, 0x33, 0x2b, 0x2b, 0x23, 0x2a, 0x13, 0x33, 0x13, 0x2a, 0x33, 0x13, 0x2a, 0x3, 0x2b, 0x3, 0x23, 0x3, 0x23, 0x2b, 0x13, 0x2a, 0x3, 0x23, 0x33, 0x2b, 0x13, 0x33, 0x13, 0x2a, 0x33, 0x2b, 0x2b, 0x23, 0x23, 0x2a, 0x13, 0x3, 0x23, 0x3, 0x23, 0x3, 0x33, 0x2b, 0x23, 0x3]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xb0b0b030303, 0x1b1b1b030303, 0x3b3b3b030303]
def goalM : Nat := goal_436 &&& dom_436
def NN : Nat → Nat
  | 3 => 3
  | 4 => 10
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf2cc13a9b0c04d5767f38370
  | 4, 0 => 0xa5822508990663ff98fb1b027b74c5de70dca5f54d502f0737547db12bfab5fe2299dcc318aaaff4
  | 5, 0 => 0x4de2b88c193d3979
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8413c843b973
  | 4, 0 => 0xb8744d8424b8404db984b8754db434d8644eb844da844db534
  | 5, 0 => 0xdb844db854
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c0c0c0000c0c0c0c00000000c0c00000c0c0c0cc0c00000c0c0000c0c000000000000c040c040c040c04c000c000c000c00c000c0000000000c0000000c00000080808080808080840404040404040400c000c000c000c0000c0c00000c0c0000c0c0000000000000000c0c0c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xefefc3f9df1a7c78e4242d91c126c6ffffbff7ffedfbdefef83f1df087858e4202d11c00684fffffffffffffffddf533e773a0fa88c4002c11000680cde503e15300780092023e42280f20f6dfdc1bdd7f0df220acc188c5f05710107c0e20f787a00004008001204271bdbd26e3ed939
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x757ffef57fff7ef753faeb55afe6ee9ac1754ab70bb1510417440370b30510012400120a204202688a148b44aa202688a148b44aa202688a148b44aa000000000000000ffdf7f7fb77bf7500208080488408adfd9775eb74bb55efbe8bbfc8f4cfa653e8ab548f44ea8ac0514aa501911
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 15 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 0 = true)
def wireS (i : Nat) := if i < 15 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 15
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
  | 4 => 8
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf75536ebedf45db06f00db346460e4ec64559bef4de2b88c193d397902aefe9e
  | 5, 0 => 0xfb44649f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa2c6
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_224 roots_224 4 s ws hint
  | 1 => checkCutEntry dom_414 roots_414 5 s ws hint
  | 2 => checkCutEntry dom_424 roots_424 4 s ws hint
  | 3 => checkCutEntry dom_435 roots_435 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_436 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_414 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_424 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_435 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_436 goalM u ys) : RunD dom_436 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_436 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_436.map (· &&& dom_436)).sublists.all
  (rootCheck dom_436 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_436 roots_436 goal_436 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_436

theorem low_436 : Lower dom_436 roots_436 goal_436 6 := S_436.noCircuit

def dom_465 : Nat := 0xcccc0000cccc
def goal_465 : Nat := 0xccc8000000c8
def roots_465 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_465 : Lower dom_465 roots_465 goal_465 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 2, 3)] (by decide +kernel) (by decide +kernel) low_86

def dom_482 : Nat := 0xf0f0f0f0f0f0f0f
def goal_482 : Nat := 0xa0f0a020a020a
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_482 : Lower dom_482 roots_482 goal_482 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_269

def dom_485 : Nat := 0xf000f000f000f00
def goal_485 : Nat := 0xf0002000200
def roots_485 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_485 : Lower dom_485 roots_485 goal_485 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 8, 9)] (by decide +kernel) (by decide +kernel) low_268

def dom_500 : Nat := 0xf0f00000f0f
def goal_500 : Nat := 0xf0a0000020a
def roots_500 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_500 : Lower dom_500 roots_500 goal_500 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 9, 11)] (by decide +kernel) (by decide +kernel) low_424

def dom_514 : Nat := 0xf0f0f0f00000000
def goal_514 : Nat := 0xa0f0a00000000
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_514
def pairsG : List (Nat × Nat) := [(32, 40), (48, 49), (34, 42), (50, 51), (32, 33), (34, 35), (57, 49), (56, 40), (58, 42), (59, 51), (59, 43), (57, 41), (32, 49), (32, 35), (34, 51), (48, 51), (34, 43), (32, 42), (32, 41), (56, 49), (48, 40), (34, 33), (50, 42), (58, 51), (57, 43), (48, 33), (56, 42), (58, 43), (57, 51), (50, 35), (50, 49), (56, 41), (34, 40), (59, 41), (57, 40), (59, 42), (57, 33), (59, 49), (58, 40), (59, 35), (32, 43), (32, 51), (48, 35), (34, 41), (56, 43), (48, 42), (56, 51), (50, 43), (48, 41), (34, 49), (58, 41), (57, 35), (50, 33), (56, 33), (57, 42), (58, 35), (50, 40), (58, 49), (59, 33), (59, 40), (48, 43), (56, 35), (50, 41), (58, 33)]
def r1sG : List Nat := [0x20, 0x30, 0x22, 0x32, 0x20, 0x22, 0x39, 0x38, 0x3a, 0x3b, 0x3b, 0x39, 0x20, 0x20, 0x22, 0x30, 0x22, 0x20, 0x20, 0x38, 0x30, 0x22, 0x32, 0x3a, 0x39, 0x30, 0x38, 0x3a, 0x39, 0x32, 0x32, 0x38, 0x22, 0x3b, 0x39, 0x3b, 0x39, 0x3b, 0x3a, 0x3b, 0x20, 0x20, 0x30, 0x22, 0x38, 0x30, 0x38, 0x32, 0x30, 0x22, 0x3a, 0x39, 0x32, 0x38, 0x39, 0x3a, 0x32, 0x3a, 0x3b, 0x3b, 0x30, 0x38, 0x32, 0x3a]
def r2sG : List Nat := [0x28, 0x31, 0x2a, 0x33, 0x21, 0x23, 0x31, 0x28, 0x2a, 0x33, 0x2b, 0x29, 0x31, 0x23, 0x33, 0x33, 0x2b, 0x2a, 0x29, 0x31, 0x28, 0x21, 0x2a, 0x33, 0x2b, 0x21, 0x2a, 0x2b, 0x33, 0x23, 0x31, 0x29, 0x28, 0x29, 0x28, 0x2a, 0x21, 0x31, 0x28, 0x23, 0x2b, 0x33, 0x23, 0x29, 0x2b, 0x2a, 0x33, 0x2b, 0x29, 0x31, 0x29, 0x23, 0x21, 0x21, 0x2a, 0x23, 0x28, 0x31, 0x21, 0x28, 0x2b, 0x23, 0x29, 0x21]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x393939212121, 0x3b3b3b212121, 0x3b3b3b232323]
def goalM : Nat := goal_514 &&& dom_514
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4bff0271
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f000000000000f000f0000000000505050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffdf4feffd88fcaaeec50fe9d880fc0f3b7ff41eefff1bf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20242205088d24a5945b94f8d570d850940204d04520185
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def CN : Nat → Nat
  | 3 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x4246bff4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_357 roots_357 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_514 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_357 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_514 goalM u ys) : RunD dom_514 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_514 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_514.map (· &&& dom_514)).sublists.all
  (rootCheck dom_514 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_514 roots_514 goal_514 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_514

theorem low_514 : Lower dom_514 roots_514 goal_514 4 := S_514.noCircuit

def dom_515 : Nat := 0xf0f0f0f0f0f0f0f
def goal_515 : Nat := 0xa0f0a020a020a
def roots_515 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_515
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (18, 19), (0, 1), (16, 17), (48, 49), (34, 42), (50, 51), (10, 42), (24, 25), (2, 3), (32, 33), (11, 43), (34, 35), (8, 9), (57, 49), (56, 40), (11, 9), (58, 42), (57, 25), (27, 19), (59, 51), (59, 43), (57, 41), (27, 25), (11, 3), (0, 9), (2, 19), (32, 49), (16, 49), (32, 35), (34, 51), (0, 33), (16, 25), (2, 42), (8, 25), (18, 51), (48, 51), (34, 43), (8, 42), (10, 43), (0, 3), (32, 42), (32, 41), (0, 17), (16, 19), (8, 41), (0, 40), (2, 35), (24, 40), (2, 1), (11, 42), (48, 17), (26, 19), (27, 51), (24, 17), (56, 49), (50, 19), (10, 9), (48, 40), (34, 33), (50, 42), (56, 25), (58, 51), (11, 19), (11, 41), (57, 43), (26, 42), (18, 3), (48, 33), (56, 42), (58, 43), (10, 3), (11, 35), (34, 3), (26, 25), (57, 51), (8, 1), (11, 25), (50, 35), (16, 1), (27, 43), (32, 1), (10, 40), (18, 17), (50, 49), (24, 9), (56, 41), (34, 40), (59, 41), (57, 40), (59, 19), (57, 17), (27, 9), (11, 1), (59, 42), (27, 17), (59, 25), (57, 33), (59, 49), (57, 9), (27, 3), (58, 40), (59, 35), (0, 41), (0, 19), (0, 42), (2, 51), (8, 43), (32, 43), (0, 25), (16, 51), (2, 43), (32, 51), (0, 35), (0, 49), (24, 49), (10, 19), (11, 51), (10, 41), (16, 40), (48, 35), (34, 19), (32, 17), (8, 17), (2, 9), (34, 41), (48, 25)]
def r1sG : List Nat := [0x20, 0x8, 0x12, 0x0, 0x10, 0x30, 0x22, 0x32, 0xa, 0x18, 0x2, 0x20, 0xb, 0x22, 0x8, 0x39, 0x38, 0xb, 0x3a, 0x39, 0x1b, 0x3b, 0x3b, 0x39, 0x1b, 0xb, 0x0, 0x2, 0x20, 0x10, 0x20, 0x22, 0x0, 0x10, 0x2, 0x8, 0x12, 0x30, 0x22, 0x8, 0xa, 0x0, 0x20, 0x20, 0x0, 0x10, 0x8, 0x0, 0x2, 0x18, 0x2, 0xb, 0x30, 0x1a, 0x1b, 0x18, 0x38, 0x32, 0xa, 0x30, 0x22, 0x32, 0x38, 0x3a, 0xb, 0xb, 0x39, 0x1a, 0x12, 0x30, 0x38, 0x3a, 0xa, 0xb, 0x22, 0x1a, 0x39, 0x8, 0xb, 0x32, 0x10, 0x1b, 0x20, 0xa, 0x12, 0x32, 0x18, 0x38, 0x22, 0x3b, 0x39, 0x3b, 0x39, 0x1b, 0xb, 0x3b, 0x1b, 0x3b, 0x39, 0x3b, 0x39, 0x1b, 0x3a, 0x3b, 0x0, 0x0, 0x0, 0x2, 0x8, 0x20, 0x0, 0x10, 0x2, 0x20, 0x0, 0x0, 0x18, 0xa, 0xb, 0xa, 0x10, 0x30, 0x22, 0x20, 0x8, 0x2, 0x22, 0x30]
def r2sG : List Nat := [0x28, 0x28, 0x13, 0x1, 0x11, 0x31, 0x2a, 0x33, 0x2a, 0x19, 0x3, 0x21, 0x2b, 0x23, 0x9, 0x31, 0x28, 0x9, 0x2a, 0x19, 0x13, 0x33, 0x2b, 0x29, 0x19, 0x3, 0x9, 0x13, 0x31, 0x31, 0x23, 0x33, 0x21, 0x19, 0x2a, 0x19, 0x33, 0x33, 0x2b, 0x2a, 0x2b, 0x3, 0x2a, 0x29, 0x11, 0x13, 0x29, 0x28, 0x23, 0x28, 0x1, 0x2a, 0x11, 0x13, 0x33, 0x11, 0x31, 0x13, 0x9, 0x28, 0x21, 0x2a, 0x19, 0x33, 0x13, 0x29, 0x2b, 0x2a, 0x3, 0x21, 0x2a, 0x2b, 0x3, 0x23, 0x3, 0x19, 0x33, 0x1, 0x19, 0x23, 0x1, 0x2b, 0x1, 0x28, 0x11, 0x31, 0x9, 0x29, 0x28, 0x29, 0x28, 0x13, 0x11, 0x9, 0x1, 0x2a, 0x11, 0x19, 0x21, 0x31, 0x9, 0x3, 0x28, 0x23, 0x29, 0x13, 0x2a, 0x33, 0x2b, 0x2b, 0x19, 0x33, 0x2b, 0x33, 0x23, 0x31, 0x31, 0x13, 0x33, 0x29, 0x28, 0x23, 0x13, 0x11, 0x11, 0x9, 0x29, 0x19]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xb0b0b010101, 0x1b1b1b010101, 0x393939010101]
def goalM : Nat := goal_515 &&& dom_515
def NN : Nat → Nat
  | 3 => 8
  | 4 => 41
  | 5 => 152
  | 6 => 94
  | 7 => 8
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc215ef7d1dc4b1aceb41566b8be6ef5af8242246fec99b338864caf0ac39ca7
  | 4, 0 => 0xec7245fae44b7488e39b2891e01cc95cd29e3ca5cdae9a38c6feed37c5d6b595c4532bb9c05b318cba0660abb90dd245b7c46297b6e8de76aa814e689f7e2be498928f558ee9306d8b0bb55988f4e4887e2d17f57cf126fc6911d136680f6f04649d499563d34ad7628deb4e4f3c3d0d48dd9bc246c6caf144346125401e41b039faf90e31e88dc0300a69cb22637b7d224ae2f320b062401b017595133e2fd5092d06ce
  | 5, 0 => 0x7691eff0711efa1970df173b70ce69906e5fb3296bf99643690e5af1690095c767c7acfe651b3c8d632062415a1d60f255962a4a5326644c5274df6752221e6751417a26503984954ede100a4d0f90e14bb7ff3d4acc6c694ab800df499093e148fae8af483b7750469a832444c40fa4426c63693d8a7e9e38239e0136f9662536e7e4d93477112733d75e67337e6ca232c77ce031f93a72319a48c33107b1532ef0e0822e98dd2d2e96dda12c5e76b62bba153d2af9ff422ac759e128e935ec27882bf82548b2b924524c242004ce7c1f6eefc418f0778f1598dc7f107f45e00df2d9a50da2c7300a74f8840a598b970989e5a6084d5e5a053ff4f8026d2ad4
  | 5, 1 => 0xdcdcf473dbf30a8fdb0f7688da5625b6d35782aad1d34a73d04f6490d04e8517cc1d7b4bcbc53e22caf0472ec846deedc51013a8c43e5006c372770dc34d2613c29a2df4c0de2a63bc986908bbae89d6b8c1ccaab7eb7bbbb731886bb6a7732db5d8afc9b3b99276b2fc8327b1d26b09b1591820ae00cb26abf23783ab8c2087a9d5444ba9a217c3a84f3334a7f72056a601d50ca4235e5aa26effae9f12f4079f12b8e69e95f3639e3d16699cb7cf6e9cb510389a815ffc968af21593d367fe91715b768f2dad498e622ab68d7953d18d00c40f8b79f1ac8a6990e7899bcdb782c279fa81c173277fb0ffcd7ece82187e82c0b37cc5c3a67bf4df697b4628ff
  | 5, 2 => 0xfebeea37fe3b418ffddc6c82fd5dcf46faefe641fa541369f9f0c630f945f51cf87d4f20f5140bd7f37f994ff29d1b9af223f341ef51c8bfef14c281ed42a15aed1c2bc5eb781cd2e999f8dde81c455be50fd4f0e1cc0136e072c325de1a0e0f
  | 6, 0 => 0xa3954a7ca01711039b2698b89317d48892e607d5925c6e2e907948c589de14297e50c0867c29bd067bb003667b0a16d17302874e6ecbae4366acd64463760aff610104c45fa23d215f4421ba5cf4d2525ccf1b7f5ba1e76259092ccc58f87f2155c1b3dc518fca974a0bf6c2482dd2cd4638bc0344ac605642ce3c6142a77a9b3ecca5da3e7591563cfbeaba3cee81e53a9ef4f83a86e47f396d0f6e386e1284378eeb79365552b834167658330ef52231a80ded30d9886e2f4793972d2ec19c2c4877812c18e5692bb26c992a9678fa29dfe90329d448a4240767321c2d5a561c2b91e019c45e54132414d311f3f23f104786800fed498e0bbb604906b4a157
  | 6, 1 => 0xffd1ac94f8f83b8cf7ceb243f71a1797f5ccdcc1f18240daf07773ebe9732949e5b62875e4fac21be1f31a5addc13115dc02bcbcd9518d6cd6572792d0c36bd4cafe0c58c91fe863c75c9e4cc59e75ecc488fe9bc3c051f7bb78fa15b960281ab381f3c6b31a5cbfb0b5f857abeef6d2ab5661eba576a76f
  | 7, 0 => 0xdd329d31dabd96f6cf7e460ebc640ccd89a9dbc05bafac8c43cbfcf30f0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6abd41b35080d51b086d500a3563821a84880d4200a6d958e3
  | 4, 0 => 0x6a6c98a400d542037aa939b46aad40e4507070546aa101f47aad30e47ad542047acd58e47aad38e46aac702466a111c47ab100545090d9347aa929b46a88e0a4
  | 4, 1 => 0x509111c47acd62047ad57ab47aa8d8546aa070d46ab100247ad4d8947aac70547ad470846aad42245088e0545090e0e466a0d93488b070446aa941b46ab941c4
  | 4, 2 => 0x8ad558e47ad57ac4506c985466a0e0e47eb0d8446aa101c46a7070a46aa0d96488d960e4
  | 5, 0 => 0x7a7c7070aaf5ab0586d5aac364812bd586c60457ad562136af5c33586d5aac36500aac365028257ab0d8c16a01aa8364d1eb35888e2b5587c701584f5aac1cb11aa8365d561f1c1412c46ab140e5
  | 5, 1 => 0x7ad559b2ead5928365d5eb3586c92be7ad560e57a6ca070aaf56273649541f365c2abd6ab158e57ab0e0e0aaf5b2c3e6d5ab258a072bd6ab101f558a0f8e0aad541c366559ac363012ac4e6c6025
  | 5, 2 => 0x66b141b18af5aac546d5b2c3e3812bd666c607584f5aac44ad56283649403d6ab102355cb141f57cf561b0aaf5aa838395eb536483aac3e6c28256aa0d9726ad4d8c0e095aac363052ac506ca055
  | 5, 3 => 0x587cd9908af562238155aa83e6c82806aa0e0e458a121b28afdaac506d5eac486c62a8487cd9757ef5a9b0eaf59ac364d5628487c72b6586ca0256ab0d9304afdeac4e6d5aa83e7072c47ab07055
  | 5, 4 => 0x586c60504af5aaa36515b2c3e6c12bd6ab070057ab0d9416af59ac1c315eb55088e2bd589c70c57add9ac36af561f1c2d5eac363032bd586c60356aa0e1b30af5aab36655aac1c3012bd6cb0d8c5
  | 5, 5 => 0x66b0d9404af5c35586d5aa8365c62ac4e6ca0258b11aac1caf5aac36455aac503862bd6ab070d57ab0d9408acd61f1c095eb51c303aac4e7c70257ad561b34af561b24155aac36300abd587c7045
  | 5, 6 => 0xf5aab1c8f599f1c1d5a9b281c12bf7ab0d8556ab0e0e04ab141b18155aac365052bd68b0d9457ad562038af4d8c0e1540355088e2353e6cb8a56a7c70704af5aac36595aac3e3852b560b141b5
  | 5, 7 => 0x7ab121f1cb11aac1c095b2c363012c36ab0f8e57ab0f9b08ad961f366559ac506ca2bd6aacd9857accd940eaf561b261559a83e6cbabd66b0e0e566b141f1cad58ac50315eb5547cdabd6ab961f5
  | 5, 8 => 0x7a7cd9706af9eb5361d5eac3e3832bd587c70357ab070c0aab142436315eb6587c72b5583810056ab562836b11eb35839623d589c72bd5890d9457ad541b26a01eb5546d1f3d589cdab3587cd825
  | 5, 9 => 0x7ab0d940cb11eb51c1d5eac36501abd78cd60e56ab111c04af5b2c36515eb558a4dabe6ab141b5
  | 6, 0 => 0x7ad561b1815a0bd6ab0f9b67acd61f36519eb5586cb9367ad561b30319eac4e7cd9467ad561f3c399aac3e6ca02600f5aac1c315eac3e6cb8567ad561c36659eb5586ca0268af5aac3e6d9aac507cd9967ad4f9b321d9eb5587c7026
  | 6, 1 => 0xf59ac3e395eb53e6ca0766ab0f9b3009803d589cf8e57ad561f38398035586ca0257ad59ac3e399eb558a0d9467ad56273e39a23d6ab0d9967ae5aac3e6d9eb5507cd97600f561b18155eb5587cd95600d561f1c095eb558a0f8e6
  | 6, 2 => 0xd562836515eac3e6cc8567ad4f9b301da2bd6ab0d8c600f5a9b281d4035507cd9757ad561f3641803d6ab0e0e500d56283e39403d6a7c707500f59ac3651403d589cd9457ad561f36099eb566b0d9467ad562736519aac507cd946
  | 6, 3 => 0x6ab0f9b2e099eb5587c705600f5aac44715fbd6ab0d9467ad561b18099eac3e6ca0567ad561b2e31a23d6ab0d98600f59ac3e6d40447ad560e57ad561f3a399ebb6ab0f9b600f9eb5586d4035587cd8257ad561c36619aac507cd986
  | 6, 4 => 0x7ad561b3231a2bd6ab0f8e600f59ac3631403d589cd8c57ef5aac3e6d9eb566b0d8c600f5aac36495eb5589cd8c600d561b18095eb558a0d8c68ad561f36659eb3587cd97600f561b28155eb5588cd9967ad561b2815803d587c7055
  | 6, 5 => 0x7ae5aac36519eb3587cd99680f5aac3e6d9eac4e7cd99600f5aac364d5eba6ab0f9b688f5aac365d9aac3e6cc82600fdeb5586d403d587cd85500d56283631403d6a6c60758af5aac36519eb5587cd8f6
  | 7, 0 => 0x7ad561f3661803d6ab0d94500f5aac3e395eb5587cd9467ad561f3665803d6ab0d8c57ad561f365d803d6ab0f9b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x50505050f0f0f0f50505050505050530f030f030f030f30303030303030300f0f0f000f0f0f00f000f0f0f0f0f00f000f070f070f00f000f030f030f00f000f000f000f0000f0f0f0f0f0f0000f0f00000f0f0000f0f000000000000f0000000f0000000000f0f0f0f00000000f000f0000000000c0c0c0c
  | 1 => 0xc0c0c0c0c0c0c0cc0c0c0c00000000c0c00000c0c0000c000c000c000c00a0a0a0a0a0a0a0aa0a0a0a02020202a0a0a0a00000000a0a00000a0a0000a000a000a000a00a000a0008000800a000a000000000080808080808080880008000800080070707070707070770007000700070050f050f050f050f
  | 2 => 0xf050f050d050d05f050f0505050505f030f0303030303f000f000f000f00f000f000c000c00f000f0008000800f000f0003000300f000f0000000000f0000000f000000f0000000c000000f00000008000000f00000000000000e0e0e0e0c0c0c0ce0a0e0a0e0a0e0ae0a0e0a0c000c00d050d050d050d05
  | 3 => 0xf0f0f0f08080808f0f0f0f03030303f0f0f0f00000000f0f0c0c0c0c0c0cf0f0a0a0f0f0000f0f0a000f0f0a00f0f08080f0f0808f0f080808080808f0f030303030303f0f00000f0f0f0ff0f00000f0f0000f0f000008080000f0f000000000000f0c0f0c0c0c0c0cf0a0f0a0a0a0a0af080f0808080808
  | 4 => 0xf0f0f0f0f0f0000f0f0f0f0c0c0c0cf0f0f0f0c0c0000f0f0f0f0c000c00f0f0f0f0a0a0000f0f0f0f0a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffff6161ffeffbffffffffff177fffffbfff4001fdadf8ffb7fffffc056fffff1fff1415f5b4747b97fefffc89eeff9b1ef71414c530644992feab7489ca3bffefff00413de7333e1dfffffe027dffffffff21617fef3b3effffffff127fffffbfff00017dad383eb7fffffc006fffff1fff000175a4303a97fefffc006effef0fef00013584303a15be77fc002cfd7dffff21615f6f1b14efffdfff127f5f7cef7f00410c6703140ddfcdde027d4b4c0220000104040010000c40d000284110e0100040086303040841880202510231fddf21605b6b1b04eff39f2f12571e10f01021604a6b0b04ea41880312530220e10821601a4b1b046d01140b121504
  | 1 => 0x64e108ebeb3acf9bb66d01548b7635c4440000ca8b208480b2000040806420c0000000ebaa328898a26000100174008400e000ebea0a4b8b8468010003761100004000bffe0252070048000003fa90000000009e9e0010040000000000e880000000009e9e0010040000000000e88000000000bfbe0210040040000001f88000004000bffe0252070048000003fa9000004000bffe0252070048000003fa90000000009e9e0010040000000000e88000004000abea0242030048000003721000004000abea0242030048000003721000ffbfff5415fdbdfcffb7fffffc8defff10b0105414c839ccc5a24188008dc302ffbfff4001fdadf8ffb7fffffc056fff
  | 2 => 0xffffffffffffffffffffffffffffffffffbfffde9ffdbdfcffb7fffffcedefff9b1ef7de9ec530e4c992feab74edca3b10f010fffeca7bcfc5ea418803ffd30200e000fffe8a5bcfc568010003ff9100004000fffe8252c7c148000003ff9000101010de9ec030c4c182408800edc202000000de9e8010c4c100000000ed8000001000ffbec218ccc1e2000001fd8200000000ffbe8218ccc160000001fd8000000000ffbe8210c4c140000001fd8000000000de9e8010c4c100000000ed800064e108ffff3adf9fb66d01548bfeb5c400e000fffe0a5b8f8468010003fe910000e000fffe0a5b8f8468010003fe9100ffffffebebffeffbffffffffff777fff
  | 3 => 0xce4220ffffa6d6e7fb580c60d3ffb8e1df1ef7de9fe5b4e4fb92feebf4edeafbce0220de9fa494e4fb100c60d0eda8e1e6e108ffffbadfffff7d01748bffb5e4831080ffbef398fcebf2203221fd82b4835080fffef3daffebfa203223ff92b4835080fffef3daffebfa203223ff92b4824000fffea2d2e7eb58002003ff90a09b1ef7de9ee5b0e4eb92feab74edcabbb3fddffffefbfbffeffff3bf2fffd7be831080ffbef398fcebf2203221fd82b4820000ffbea290e4eb50002001fd80a0820000de9ea090e4eb10002000ed80a064e108ffffbadfdff76d01548bffb5c4004000fffe8252c7c148000003ff9000004000fffe8252c7c148000003ff9000
  | 4 => 0xcf12a0ffbff79cfcfbf22c72f1fdaaf5eee328ffffbedfffff7d0d74dbffbde5ce0220ffbfb69cfcfb700c70d1fda8e5cee220ffffaedfefff780d60d3ffb9e1ce0220ffbfa694e4fb500c60d1fda8e1ce4220ffffa6d6e7fb580c60d3ffb8e1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbd204673fd5d6d596ebeb68e0f1f475f0100044085080048280a848400050143fffecbff7ffdff33dff7fa3bffbbeebff998415f77fd68225d96d80b358bca3b7fffbffdffffb7ffbffffff5fef7fdffbe7ecabf7875ff31d7f5323bff3aeebcbe7ecabf7875ff31d7f5323bff3aeebcbe7ecabf7875ff31d7f5323bff3aeebc1e7e8aad5835b73193f53231fa30acbcffa577f7ffdfefff7ebfffcf4fdf7f5f638535f4e7cfa7fe3c0fcfc546c77d4b438535c4878a82ee380bcdc540c5394361813550a7ca00ce2c0acdc404c75143bc20423378556d1146b4320a0f1a461ca0004012204048004400000a050a42000420022008000511022022000a100404
  | 1 => 0x667bea0880297dda26927f4ca7435c40247bc80800292cca04905f4c06431c004628a0008001001826020308830008400013400800200cc200805c400441140fefffbbf7af7ffb7d7f57b7bfffafebcfadff99f72f7faa6d5d5597bf5eafab842dfb98c02a292a691414971f0e0b8a09c7aca0b18305801c3f0303ab93882b4e081711222c248864400494a05ca520040813100028200860000494000c0100040813100028200860000494000c010000667baa00802979582612370ca70348400013000000200840000014000401000f998455ff7fd686a7d9edc8f358fcb7be1804552a7c8484a6c0acc8e058f43431f7e8eeddd3db779bbffb6b5fa35adff
  | 2 => 0x41813540878a00ce280acdc400c5114341813540878a00ce280acdc400c51143f999755ff7ff68ee7d9eddcf35cfdb7be1817552a7ca48ce6c0acdce05cf534341813540878a00ce280acdc400c5114341813540878a00ce280acdc400c51143e1817552a7ca48ce6c0acdce05cf534341813540878a00ce280acdc400c5114380004002000048004000000a0108020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046ffbfac8aa297ffb3696ff5faf4bde4feffffbffaf7fffff7fd7ffffffefffc42dfbd8c82a292eeb1494df5f0e4b9e001013440850a00cc280a85c400451143
  | 3 => 0x47ffbfec8faa97ffbb6beff5faf5bde7fbdffddff7fffaeefddfddfff5effbfb43dfbdcc87aa92eeb94bcdf5f0e5b9e3067fbea8882297dda36927f4fa74b5e4defffb8f1ab2daa7d3f1797bf9f8bab4fcfbfb1b3af25887c7f0797abdfad2b49e7ffaab1832df95c3f1337afb78b6b4067fbaa80822979583612370fa70b4a4f9dac95f77fd7822ddd6d83bb5abcabbbc7aca3b78757d11c7f4323abf3ac6bc9c7aca0b18305801c3f0303ab93882b4047a8a080820100183602030b83080a4005a88080020100081400030b02080a047e7bfe08f8a97dfaa6beff4caf535c7ffffffffffffffffffffffffffffffff47e7bfe08f8a97dfaa6beff4caf535c7
  | 4 => 0xdfffffcf9fbadaeffbfbfdfff9fdbbf747ffbfec8faa97ffbb6beff5faf5bde747ffbfcc8faa92efbb6bedf5f8f5b9e743dfbdcc87aa92eeb94bcdf5f0e5b9e3dfffffcf9fbadaeffbfbfdfff9fdbbf7e3dffddea7eadaeefd4bcdfff5effbe3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840000051040001041000041030001040000021040000840c00021020000840000000060000001400000040000000c0000002000000040000000
  | 1 => 0x12040c004810200120400001210300038410000e10300038408000e10000034400000a1040002840c000a1020002840000061040001840c0006102
  | 2 => 0x9012080d44022045003480130042001001881000d01030024040c008d10200230410008c10300230408008c1000014440c004c10200130404004c100
  | 3 => 0x3400a2029414480e440e202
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 70 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 70 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 70 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 70 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 70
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 32
  | 5 => 161
  | 6 => 128
  | 7 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x628deb4e379bc7ab
  | 4, 0 => 0xf916f80defedfcdce2bd8d65e1cc0136d0fb6eadce1eac84ccc98568c41736e2c29a2df4b8283cb6b052843ca895ebe2a247e68aa1d761c58d36191385066e7c7970ea7f765861aa51bdae32511a61024ab800df47c7bf8f41954ebf2ddf97281fc5dd3c1e2f8ffc0feac0d20ba4193c053482ec04c8478b03d74665021e48a0
  | 5, 0 => 0x6268d3a760a8933c5fa284fe5db4304f5bafac8c5b1f93d255048841531edaa050ec1ac34f6356314d4827ef4c6f57834b316cec4a0bf6c249dda643457f75fe434c3a7042f6eb3141dbf6f73ecca5da3dfae2383ded1d0e3ce1e9f23a86e47f39e7c3c337cbabe237690bda33a9b2a9333722953303b3fb3221364631a80ded2f8224ba2f4793972e2ef2f72cc6bc062afc377e2a0c9cab29173c01275d1d9e24998182217cea18216a06862073fdd81ecd4bc31e95d9e31d4b00d31d381d411c610f1f1c1dccb61b77253b13741a2e10eeeb950f8e407b0f0260ba0a87dc1608b2151208a9b8210896d48f07caf999073fdd2d04942e5401574ea10062450f
  | 5, 1 => 0xce71409bcd9b38f0ccfd6e7dcafe0c58ca3f5756c99da8dac668baf8c331efb3c26d3a6cc1a004acc08f1677bf00066ebd08cca2bbadd7b2bb78fa15bb047343b78ae99ab7732938b6cd28f9b648c215b53a273db3590055b2e82829b0b5f857aafeb241a8536fd3a6320dc9a576a76fa426c7d9a095db989eb7b7a39a263ec899681012987c99cd96049beb9545ce8893439eb3927b6e6091a639139113e5439110c9558f5fb4df8e0f6f7a8df8408088f095bb871dff6d8504e3ef80d59f667fa29d8e7e50c0867ca72e877c729c917c104a8f79e00cb477de614a76ae97097131ddab6ecbae436e74fb2e6b3e2fe9670c46a466d8bdf764049ee3633d1898
  | 5, 2 => 0xfeb087f8fd93345cfd6afe28fb02c9d3f845e756f814d663f5cde974f3713710f0dd32ccef493d07eeaad84bed5e987decb655a5eaec3cf1e69e265ae5ece2a2e5e5f2cce585efb8e4fac21be4c00265e312894de250e71ae1410d9edf3becefdc3bea1adb0a03aadabd96f6d962486ed7d33865d7191417d5305f29d2cbd4d7cf7e460e
  | 6, 0 => 0x7cdff2217c729c917a230fa478f12a1a774fc68e77130625766ca3b675b96b537522eb457407ca1a71eaaaae6cb2dc4869e39a5d690f83c5638b81de60ed8bab5f90f1ee5f2fdeee5ebcee5f5dd032dd5bafac8c5b7c3a93556511fc53de0391531edaa050fd74fb4c80fcfd4c2eb4744bc13e3c4aa2d9084a7528c34a25c114494e4b354928d85447e1077646fc9e7345de45e045d96f5143cbfcf34174a18f3fc300563d5622633c55fb053aeb8cb53a63e2f4385ec8e536af15f834996d143483af6e31477bcc305ed37a2f46b81a2476f5f6213b33881ceee1c512edf1a30f87332f0f0260ba0e310d2b0d6ebd470911589f090c821006e7db2b0447e247
  | 6, 1 => 0xff8168a2ff13f26afdd207b7fd61eb87fac9d792f0dc2aa3f0322c32ebb17d13e8c92918e021f484df9b2bafdd329d31dceac13fdabd96f6d929f383d7735298d2dbdfc6cf7e460ecdef792acd463606cb3c9edecacf28a6ca1aedeaca0f6ac1c5dd817cc5700b44c0b515ecbffd4df6bc640ccdbc5f363ebbadd7b2bb341e12b76cb34fb5f0be62b32afe92b1857134b13c38cab1259e0cac2d6267aa1a58f5a967b509a8edd36da62f7472a5a38837a5240f61a32e88d4a15648f79dae82859d544d899b397c4a987c99cd9545ce889374a8b292cc13e39113e54389a9dbc0888e2b7d881a6c7a880788e886ef544e81abf49e81729c497eb9f2877d6da218
  | 7, 0 => 0xff13f26abc5f363eb5f0be629374a8b27d6da2183d5622630d6ebd47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xb2b
  | 4, 0 => 0x86cb2dbacbadb6ebf2b6baedc30b062c6186af2b0686dc31
  | 5, 0 => 0x520214681872125224a46c68170a41e09582c88003c559409808694d5205e03a429d3ce9e06416060e481d3a75271a7
  | 5, 1 => 0x34506534a28a94678a02366188120b0506534885d312578619f0690415156402195d31cd4aa1a63423404dc59658148d
  | 5, 2 => 0xd88861b2c629b848041165020a1a78d18129b28c88a650189
  | 6, 0 => 0x40850842010840442020810000080850000801521c504014008004b0013420841120022821411002c20030000872c0
  | 6, 1 => 0x1002000803440871401c00010000043401c410048a0000823421401002820800421010800801040001002c02c1082040
  | 7, 0 => 0x2000080
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_269 roots_269 6 s ws hint
  | 1 => checkCutEntry dom_347 roots_347 5 s ws hint
  | 2 => checkCutEntry dom_436 roots_436 6 s ws hint
  | 3 => checkCutEntry dom_482 roots_482 7 s ws hint
  | 4 => checkCutEntry dom_485 roots_485 6 s ws hint
  | 5 => checkCutEntry dom_500 roots_500 5 s ws hint
  | 6 => checkCutEntry dom_514 roots_514 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_515 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_269 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_436 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_500 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_515 goalM u ys) : RunD dom_515 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_515 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 41 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 41 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 152 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 94 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 22 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 94 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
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
def RootG (s : Nat) := ((roots_515.map (· &&& dom_515)).sublists.all
  (rootCheck dom_515 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_515 roots_515 goal_515 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_515

theorem low_515 : Lower dom_515 roots_515 goal_515 8 := S_515.noCircuit

def dom_517 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_517 : Nat := 0xf0f0f030f020e0
def roots_517 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_517 : Lower dom_517 roots_517 goal_517 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 4, 5)] (by decide +kernel) (by decide +kernel) low_108

def dom_526 : Nat := 0xf000f000f000f000
def goal_526 : Nat := 0xf00030002000
def roots_526 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_526 : Lower dom_526 roots_526 goal_526 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 12, 13)] (by decide +kernel) (by decide +kernel) low_114

def dom_541 : Nat := 0xf0f0
def goal_541 : Nat := 0x20e0
def roots_541 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_541
def pairsG : List (Nat × Nat) := [(4, 6), (4, 5), (12, 13), (15, 13), (15, 7), (14, 6), (4, 13), (4, 7), (12, 6), (14, 7), (14, 13), (12, 5), (15, 6), (15, 5), (12, 7), (14, 5)]
def r1sG : List Nat := [0x4, 0x4, 0xc, 0xf, 0xf, 0xe, 0x4, 0x4, 0xc, 0xe, 0xe, 0xc, 0xf, 0xf, 0xc, 0xe]
def r2sG : List Nat := [0x6, 0x5, 0xd, 0xd, 0x7, 0x6, 0xd, 0x7, 0x6, 0x7, 0xd, 0x5, 0x6, 0x5, 0x7, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f050505, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_541 &&& dom_541
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe3243071a7885240
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000c0c0a0a05050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3cb6383018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x44c53b1eede1121
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_541 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_541 goalM u ys) : RunD dom_541 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_541 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_541.map (· &&& dom_541)).sublists.all
  (rootCheck dom_541 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_541 roots_541 goal_541 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_541

theorem low_541 : Lower dom_541 roots_541 goal_541 4 := S_541.noCircuit

def dom_542 : Nat := 0xf0f00000f0f0
def goal_542 : Nat := 0xf0f0000020e0
def roots_542 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_542 : Lower dom_542 roots_542 goal_542 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_541

def dom_566 : Nat := 0xff00ff00ff00ff00
def goal_566 : Nat := 0xff0032002200
def roots_566 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_566 : Lower dom_566 roots_566 goal_566 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 8, 9)] (by decide +kernel) (by decide +kernel) low_144

def dom_578 : Nat := 0xff00ff00ff00ff00
def goal_578 : Nat := 0xff0032002200
def roots_578 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_578
def pairsG : List (Nat × Nat) := [(8, 40), (12, 28), (10, 42), (24, 25), (14, 46), (12, 13), (15, 47), (12, 44), (11, 43), (24, 28), (8, 9), (61, 29), (56, 40), (15, 13), (11, 9), (58, 42), (61, 45), (57, 25), (60, 28), (60, 44), (30, 28), (31, 29), (59, 43), (62, 46), (57, 41), (27, 25), (63, 47), (12, 29), (10, 46), (8, 13), (11, 47), (8, 44), (12, 46), (8, 25), (12, 45), (24, 29), (8, 42), (10, 43), (8, 28), (14, 47), (8, 41), (24, 40), (56, 44), (11, 42), (61, 47), (26, 28), (27, 29), (60, 29), (10, 9), (58, 46), (60, 45), (15, 43), (59, 47), (14, 13), (56, 25), (11, 41), (57, 43), (12, 9), (60, 46), (26, 42), (14, 44), (14, 28), (56, 42), (57, 29), (58, 43), (12, 40), (30, 46), (15, 29), (11, 13), (31, 47), (26, 25), (11, 25), (15, 45), (27, 43), (30, 29), (10, 40), (57, 45), (14, 42), (24, 9), (56, 41), (15, 46), (56, 28), (62, 47), (59, 41), (57, 40), (31, 13), (63, 43), (61, 41), (27, 9), (62, 44), (31, 25), (61, 28), (59, 42), (61, 13), (63, 46), (63, 45), (60, 40), (61, 44), (59, 25), (62, 28), (15, 9), (63, 29), (62, 42), (57, 9), (58, 40), (61, 25), (31, 28), (12, 47), (10, 47), (8, 43), (8, 29), (8, 46), (8, 45), (10, 28), (24, 13), (10, 41), (26, 46), (11, 29), (14, 43), (24, 44), (12, 42), (27, 47), (60, 47), (11, 45), (26, 29), (12, 41), (56, 43), (11, 46)]
def r1sG : List Nat := [0x8, 0xc, 0xa, 0x18, 0xe, 0xc, 0xf, 0xc, 0xb, 0x18, 0x8, 0x3d, 0x38, 0xf, 0xb, 0x3a, 0x3d, 0x39, 0x3c, 0x3c, 0x1e, 0x1f, 0x3b, 0x3e, 0x39, 0x1b, 0x3f, 0xc, 0xa, 0x8, 0xb, 0x8, 0xc, 0x8, 0xc, 0x18, 0x8, 0xa, 0x8, 0xe, 0x8, 0x18, 0x38, 0xb, 0x3d, 0x1a, 0x1b, 0x3c, 0xa, 0x3a, 0x3c, 0xf, 0x3b, 0xe, 0x38, 0xb, 0x39, 0xc, 0x3c, 0x1a, 0xe, 0xe, 0x38, 0x39, 0x3a, 0xc, 0x1e, 0xf, 0xb, 0x1f, 0x1a, 0xb, 0xf, 0x1b, 0x1e, 0xa, 0x39, 0xe, 0x18, 0x38, 0xf, 0x38, 0x3e, 0x3b, 0x39, 0x1f, 0x3f, 0x3d, 0x1b, 0x3e, 0x1f, 0x3d, 0x3b, 0x3d, 0x3f, 0x3f, 0x3c, 0x3d, 0x3b, 0x3e, 0xf, 0x3f, 0x3e, 0x39, 0x3a, 0x3d, 0x1f, 0xc, 0xa, 0x8, 0x8, 0x8, 0x8, 0xa, 0x18, 0xa, 0x1a, 0xb, 0xe, 0x18, 0xc, 0x1b, 0x3c, 0xb, 0x1a, 0xc, 0x38, 0xb]
def r2sG : List Nat := [0x28, 0x1c, 0x2a, 0x19, 0x2e, 0xd, 0x2f, 0x2c, 0x2b, 0x1c, 0x9, 0x1d, 0x28, 0xd, 0x9, 0x2a, 0x2d, 0x19, 0x1c, 0x2c, 0x1c, 0x1d, 0x2b, 0x2e, 0x29, 0x19, 0x2f, 0x1d, 0x2e, 0xd, 0x2f, 0x2c, 0x2e, 0x19, 0x2d, 0x1d, 0x2a, 0x2b, 0x1c, 0x2f, 0x29, 0x28, 0x2c, 0x2a, 0x2f, 0x1c, 0x1d, 0x1d, 0x9, 0x2e, 0x2d, 0x2b, 0x2f, 0xd, 0x19, 0x29, 0x2b, 0x9, 0x2e, 0x2a, 0x2c, 0x1c, 0x2a, 0x1d, 0x2b, 0x28, 0x2e, 0x1d, 0xd, 0x2f, 0x19, 0x19, 0x2d, 0x2b, 0x1d, 0x28, 0x2d, 0x2a, 0x9, 0x29, 0x2e, 0x1c, 0x2f, 0x29, 0x28, 0xd, 0x2b, 0x29, 0x9, 0x2c, 0x19, 0x1c, 0x2a, 0xd, 0x2e, 0x2d, 0x28, 0x2c, 0x19, 0x1c, 0x9, 0x1d, 0x2a, 0x9, 0x28, 0x19, 0x1c, 0x2f, 0x2f, 0x2b, 0x1d, 0x2e, 0x2d, 0x1c, 0xd, 0x29, 0x2e, 0x1d, 0x2b, 0x2c, 0x2a, 0x2f, 0x2f, 0x2d, 0x1d, 0x29, 0x2b, 0x2e]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xb0b0b090909, 0xf0f0f090909, 0x1b1b1b090909]
def goalM : Nat := goal_578 &&& dom_578
def NN : Nat → Nat
  | 4 => 29
  | 5 => 157
  | 6 => 91
  | 7 => 8
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcdf747cec5a1496dcf95d66dbc5ee18d93502c9d67b99f5c19b3b96bba484139b37610f9156261d80d0c63778caf4ec74e65ce4732e5183672b085e6460fcfe62a8f19d6115c8b45d83cebc5611ed374331d5e23cd2f27c39a223fe37ea189d26de3d9a23917932183d964c07b8366604b8c000
  | 5, 0 => 0x75afd8ab756043d373993a397016c7466fcd06f36f315a9e6ee1c5c66a80697f693977c868961848683fab6366b4e14965fae51365ace0276573a64f652a78c564dae3ed64250df663d5791e63785a1a5eabfab85e5c65e05dbe58465d6ec36e58c4137558747e9d5571075951b8cc464ab978824a69e3aa48db1ac5488b85ed45946748451fe66a3ea1685d3dd73f483dc1336f3bf60cee3b845b653b3c0c133ab4cd4f3a6b9fc53a1c0aed3789cc55344a7fc733ed21b8339d8ce02ec4f9b02e0fb77b2afefb7f2af727f32aa7931b297aa58d273bf398240d3d0c23c51fe120bd758b1387dd26101c6b190d8137e40cf39ced053b3a520205acc00040227f
  | 5, 1 => 0xd1ee9ad0d1af6407d064324ccb4b72b2c9f7016cc9e5b43fc8f811cdc4226325c3fdccfcc38b4029c33bab51c1b324f7bfd00bcebe40ec06bca7ed72ba85b7abb9518dc1b5f33209b55246f7b549b878b51c6aaab414d44cb407399eb3cac730abf05d04a9608da7a9466f53a910f8cfa8faecf6a68f7caea5a5594ca4c45892a383e449a250dbdc9ff7cf539f26db3f9d99f2759b0151ee96f44bf796cbf339967c5e619630e17a94084c5b93b8b78392fe8463917e05ef8f6b6b428da869dd85fdb16885ae1c908382ec758333579d82fcb3207f417ec57eee59717ee60b5c7ba5b9787b5624a07a057f92791b782e78c300b8773a45d4768044f975f90635
  | 5, 2 => 0xff4205e2fcb8e2dffc6e3d07f90646e1f89bbf97f6a776f2f6008c62f4b5da6cf1376aeff0967fddf060a390eebca5fcee366ca7ec934e6ee8c90426e84f80b5e7c97b03e4a4c68de45531b5e399fb38e1e3025fe0e99232de287f7edba1d239da6b1425d8de2b5bd41f66a7d3cfd1cfd23884dd
  | 6, 0 => 0x96a8d24f9290f37991cdfca88db3d8e78cca2d648b52d6868a162ded89c69915865af99283c361b581489cc27fdc7b857b1f3e7979437d3178a3bcc9785b979b7730bd5376e1287b7665e6bc737588f86cf70aeb6a50fca867d637b567d21a79674ffe6066ab5d6d665bc89565e086d662f029125ff904b85dbe58465d6ec36e5c71ab055a0323eb5384a5de4d38f8604ce963884b082c89497dc405487859364469ffdb42ff45f84211a3863d5f83e33d175eb53b21add63a17464a3407fd802f0cc3c22d2e6605267098aa23cb204f22969ac8227a1f60222a8a8822147eaf2159f22f1ebeeb0518406cf815eb38c40f4a73330d66d9a70bd28f1d063dca1a
  | 6, 1 => 0xfb4d2f37f8240432f5e62e25f54fe774f4bf4b31f46fb659eb2c5fc4e68055b6e26a76dadd3e9fafdcef0ad7d1e516f4d08e5637ceec0cedc8f811cdbd718b95bc069c53b872b1e7b487b617adc41ceba7de8b69a5f0e013a4b36d42a316535fa2d38208a29437469ce3ad0a
  | 7, 0 => 0xd9129671c191eaef6e69792d5b8408934afea8ad4211a386318c43a006cd6aa0
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xdf5d274d729d84c564894df59d64db19524c709524d719504c654824e759d14c524094df59d049d13474d676044d74c664d719964c674404
  | 4, 1 => 0xd2548749564874d719904c6548c4cf19d14d3194f49524074c513484c6540f4d74c654d719564eb19524d314894
  | 5, 0 => 0xc63692457bd719d65c584880975c676025d2760f1d719d74825d319e5497cd676165c6748b09719e55925d7161121719d84415d318d74974c5948859da4911d7bd719d05
  | 5, 1 => 0xe319d20976c675d25db19d22d75c584085c5d44f21719e04905ef5d319d719d8401503195241315d24085d719d741719e14825f35d2761714902c85d719d02d676123075
  | 5, 2 => 0xd719d7595d4912075d677511d78db19d25c5648b2175c6758b5d316122175d319d85e314902178d719d05c677124571b677515c614902175c678505db16122176d719d85
  | 5, 3 => 0xd315d22175d319d75c6749129677511c35c6760f0974c522c85d74c672d674911c65c6d9d84575c5858859d2407157144f2c85c6761605719d8484503195649315d64885
  | 5, 4 => 0xd318522175d319e15e315922178d719d65c5840f21719d740f5e719d2457195649156124481d759d84475df19d24175d316085c6740f2d74c678125d319d80540d319524
  | 5, 5 => 0xd274871571ae549150319d135274902c75e319d03d74b276125c6d9d841716924485d719da45676121c25e34c522178d74c6759d648715719d84d25d3195245719174915
  | 5, 6 => 0xc6748c2d6785240759d84070d77d319d25c6779241769d84875d319cf2d7cd677515c6f9d845584902075cb19d849759d840759dd44f1d71aa749159d74901d77c675925
  | 5, 7 => 0x9d13cb1d718d749059d75921d7cd676115c5949021675922c75d276121d759d85955e274901d716123085d719d83171b676165c675d23174c583c85c699d84574c675cf5
  | 5, 8 => 0x9d848711719e54905c677d245719db4915d184881d75d276075c6749119719e24915d275d21d78c6748c5c676913d749d22c75e34c673d585922075d676161d74c6d9d85
  | 5, 9 => 0x38d274875c6761139718d75925f359d84175c5d4485d3191749719dd4415c5959221749e14875d276070d74c677925e275921d676103c75
  | 6, 0 => 0x319e14905036c676125d319d84876c679184916c678dd49160316124085035c6761050319dd44f5c6b8d849160319d749050319d240b5c6761648760319d84825f319d84916d319d84886c676165526
  | 6, 1 => 0xc6759244b6034c675d25034c6748b50316164885035c6761650319d13cb50319d759250277524475c6761449160319d648b5034c676125c6e9d84906038c674905f319d84906c678d84916d719dd4916
  | 6, 2 => 0xd316124486d74c676116f34c676126d319d74916d319d244b6034c678525038c675925c678d849060319d840f5c585924486d719d85916f319d85926c675d649160276124475034c584885035d319d85
  | 6, 3 => 0xc6b9e14916c678d85926e34c6749160276124075d319e46126c677524486c6b6124486d71ae76116c6b9d74916d319e14916e319d64916c6b9d244b60319da4915d719d84906d31ba76126038d319d25
  | 6, 4 => 0x9d85924476c676124086c6b9d844f60349d84875c676124476d319d844f60276164875d74c676126c6761549160319d848c5c677524476e31ae74916d319e36126c676124486034c6760f5c676165126
  | 6, 5 => 0xc676164886c6e9dd4916f319dd4916ae761244760316124485035c676115c676124076c689d84916d2761244760317524485035c677515
  | 7, 0 => 0x319d849150319dd4915c6b9d84916d319d84916c676164916034c6761250319d859250319d84905
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x33003300330033003300220033002200320032003200320011001100110011000f000f000f000f000500ff000500ff000000ff000f00ff000000ff000000ff0000000000ff00ff0000000000fa00fa0000000000f000f00000000000ee00ee0000000000cc00cc00000000005500550000000000330033000000000032003200
  | 1 => 0xfc00a800fc00a800fc000000fc000000fa00fa00fa00fa00fa00fa00fa000000fa00c800fa00c800fa000000fa000000f000ff00f000ff00f000f000f000f000f0000000f0000000ee00ee00ee00ee00ee00ee0000000000ee000000ee000000cc00cc00dd00dd00cc00cc00cc00cc00aa00aa00aa00aa005500550055005500
  | 2 => 0xff00ee00cc00cc00ff00cc00ff00cc00ff00cc00cc00cc00ff00cc0000000000ff00aa00ff00aa00ff00aa00f000a000ff00aa00cc008800ff00aa0000000000ff000000ff000000ff000000fc000000ff000000f0000000ff000000aa000000ff00000000000000fe00cc00fe00cc00fc00fc00fc00fc00fc00cc00fc00cc00
  | 3 => 0xff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00aa00ff00ff00fa000000ff00ff00f000f000ff00ff00f0000000ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0032003200ff00ff0011001100ff00ff0000000000ff00ee00fe00ee00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6585ea832892d002c744975fa90f1eab448402832892d000c5449608010f1a0825000a832890100287049005090f08a26585e8010002c0024644875fa80c16abdabff184111adad1c9d36f7af342d70df9fff9100003e9db7aeb2ffff800f7ffbbfff81001016bda3aa96bfffa0067ffa96bf8100001299a32a909f7f80065f7bbfffc1005216ffe3aa96bfffa3067ffab600c10052127be32a848854a3061f221400c100421252e32280085083020f29a7a141005212ffc38a968a0523061549a7a141005212ffc38a968a05230615431dff80000006c463a2123ffb81006bf2185e800000040020200035fa80006ab210008000000000202000005080000a2
  | 1 => 0x9e30077fffed07fd0c9ef80046fde9401610076fffec06650c16f00006fd8800af600efffffd37beb7bcd8854fff69f2060006effffc16248514d00007ff08008e6006fffffd37bcb5bcd88047ff6950060006effffc16248514d00007ff0800ad6bfe7beee52dbe36ad99f7fcbd6df725400e7beee5252e362c90850cbd28f20400066beee404240404900004bd08009a7a17fefffd3ffdb9bb78a057f3e954000003eefadc10018112100005c38800121007eefffc16658912700007f38800bbfffd7cd76d6fff3abb6bfffef0e7ff9a7a157cd76d2ffd38bb68a056f0e1548a2006b6fdf913b8819858004763694075dff9490206ec477e67a7ffb89c96bf
  | 2 => 0xde7a17ffffffbffdfdfffca057fff954defe17fffffffffdfdfffea857fffb5cde7a17ffffffbffdfdfffca057fff954440003effade9001c556940005cf9800deb407ffffffd7fdcddefe0847fffb48440007fffeff952dc55e940005ffb840de3007ffffff97fdcddefc0047fff940440003effade9001c556940005cf9800569407effffed665cd56f60807ff9a08561007effffe9665cd56f40007ff9800440007effefe9425c556940005ff9800460007effffe9221c556d40007ef9800440003effade9001c556940005cf98009e7a17fffffd3ffdbdbff8a057ffe954bf7a1f7fffed2fff3ebff8a55efde9f69e7a177fffed2ffd3cbff8a056fde954
  | 3 => 0x569407effffed665cd56f60807ff9a08ff7a1fffffffbffffffffca55ffff9f6ce2007ffffff97bdc5dedc0047fff940460007effffe9625c556d40007ff980065400ffffeffb52ff77e94850dffb8f2440007effefe9425c556940005ff9800de7a17ffffffbffdfdfffca057fff954de7a17ffffffbffdfdfffca057fff954ce2007ffffff93b9c5dedc0047eff94065000beffade9003c75694050dcf98a26585ebeffaded003c756975fadcf9eab440003effade9001c556940005cf9800de7a17ffffffbffdfdfffca057fff954
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x38af47bfafbadddab2e5e74eab3f7eab382f46bcadaad5d8a2e5e14e2b376e2a38af46beafaad5d8b2e5e54eab3f6eaa0082050b0a12080230002640801c1283614823d515d8eac34bc90b320342d50defddb9d3f3fdfb375fbf1fb5f5c9f5f5efddbbd7f7fdfbf75fff1fb7f7cbf5fdefddb9d3f3fdfb375fbf1fb5f5c9f5f5102646bc2d2244d8a261e04a2a366e2a102646bc2d2244d8a261e04a2a366e2a1026442828220418a020e04828342a22102442b4252044d88261c00a2a226c280000000000000000000000000000000000020408080200002000204000140202102646bc2d2244d8a261e04a2a366e2a102646bc2d2244d8a261e04a2a366e2a
  | 1 => 0x5e677c28a8661739a13cf0ec6c752b621022442808020408a000e04808340a02fefffebeefefd7fdb7fff5efffff6ffafefbfe2ececf97edb5def5efdfff0bdad672fe2c4c4706eda55af0eb5ef60b5a1022462c0c0204c8a040e04a0a360a0afffffdfbfbffff3fffbffffdfdfdfff79eb7dc2aea27153cb436f4cdfcbd2af21022442808020408a000e04808340a02ff7dfaf4f5edf7fdcfffd9bf7fe3ed7cef59b840d0cdb3254d9e19b555c1815410204224040004c88040c00a0a220808c752bc48584722256d1a38f154d48356c750b840504522254d1a18b154c081547e6d7ab4a5ecd7f983fdd1ae6f636d688192854b5a1328067c022e51909c9297
  | 2 => 0xef59b840d0cdb3254d9e19b555c18154d772fe6c5c4726eded5af8fb5ef68b5ec750b840504522254d1a18b154c08154c750b840504522254d1a18b154c081547e6f7ebcadeed7f9a3fdf1ee6f776f6a7e6f7c28a8ee9739a1bcf1ec6d752b626e49380080cc9321019c11a4454101406e49380080cc9321019c11a4454101401022462c0c0204c8a040e04a0a360a0a1022442808020408a000e04808340a021022442808020408a000e04808340a0210204224040004c88040c00a0a22080800000000000000000000000000000000d772fe6c5c4726eded5af8fb5ef68b5edff7fc6afa67373dfd3efcfdfcfdabf6d772fc685847262ded1af8f95cf48b56
  | 3 => 0xfffbff6fdedfbfeffddeffffdfff9bdffffffd6bfaffbf3ffdbefffdfdfdbbf7fffffffffffffffffffffffffffffffffffbff6fdedfbfeffddeffffdfff9bdffffffd6bfaffbf3ffdbefffdfdfdbbf7fffbfd6bdadfbf2ffd9efffdddfd9bd7fffdfbf7f7fdffffdfffdfbfffebfdfdefd9b943d2ddbb275d9e1fb5d5c991d5fffdfbf7f7fdffffdfffdfbfffebfdfdffffffffffffffffffffffffffffffffefdbbd4bdadfbb277d9e3ff5d5dd93d7efd9b943d2ddbb275d9e1fb5d5c991d5ff7ffefcfdeff7fdeffff9ff7ff7ef7e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1441000051030001440800051000000841400021040000840c00021020000840400021000000001400000040000000c0000002000000040000000
  | 1 => 0x34404000d10000028414000a1040002840c000a10200028404000a1000002441400091040001841400061040001840c0006102000184000005105
  | 2 => 0x134408004d10000124414004810200120400001210500044414000e10500038410000e10300038408000e10100038400000d1040003440c000d102
  | 3 => 0x350912059013480a404d2005100880d400220015230814444820211018800009110500230414008c10300230404005110500134410004d103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 61 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 29 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 61 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 61 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 61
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
  | 3 => 1
  | 4 => 44
  | 5 => 271
  | 6 => 174
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x202220b4
  | 4, 0 => 0xf50114c4ef208170ec5a5e1debf1648be7e91136e52e8d00dd303895cee26705cdb2a382cca1eb06cbc5d250cb5957a5c5f63a0fb92482459f4ad71f9ad98a3896070d8892c0a7be90274767848d643d75f906357340cc647303903a6ecf7f7d6573a64f4deac8be4d9b33e649a9a22a486ba4f6450bfdb33f57036b3ab4cd4f3a1c5ef6323e13fe2d0800731bdc4d021524aeb1117ed7610cf9f92008f6dc68080712dd07b77e050395c5f60346311e
  | 5, 0 => 0x36cd635b35b84cde3568b806346a9667323e13fe318c43a031453d0d310ada6b30e2292a2f0afe2a2e8d9dff2e80ceb72e6bd8b02d2e66052c90cefb2b093f462ab9aa6e28e955dd26d4cf62268e84d5227a1f602276f1c7222a8a88211ee99620273b7d1ebeeb051dfb6ed11cfea4531c9d760218f545a7178740171746eaae1660c27d15adba83157cbc1a152d274214d79fd1144cc2a413e168c711e38f04106988d40fa1db970f5c8a860f4a73330cb0cb960c6136be0c18161c0af973de0aa9df060a7e4ea3097ca524093d7b5108611f290829c37806cd6aa006a95a2506324d8905e2b8b105d6cdd405ccc32a03ae152d015b76430151ef9300b10481
  | 5, 1 => 0x716c07106df669496db2e7106da6d4716ae8f5926aaa173a6a5a83586a50fca869b0119668c603bc6823ba4966b4e5ee647de2f9641eb4e862cf146f6261ea5e61465f895ff904b85fe60dc25f8c7fe15e9784a95e4670595cd512a25c3fe4b85c21332d5ace70ee5a97a8ba5a4ba32a5a131f825a0323eb592ab1b059231d5e58d38886579355bc5710068c556dbf275541def15384a5de51f199885186aa965145583a4fcf52de4fba92d44f90fb8a4f071ffb4efd627a4d38f8604d27c7ea4bb0790b48c1950048785936463dacc445ee17ec44ab4e9544a087ab4449cbb84211a38641bfdfc23dcb4dab3ca268043a84d73439952a3139743812375a2f48
  | 5, 2 => 0xc3044fa0c191eaefc0b77fd6c07b9878c03acb9ebde7154ebdba1964bc1b3ce2b872b1e7b4af8620b44bb131b39e68edb17b9d9db177664bae4a4cacadbb8c20ac38b0e2ab3467feaa0057c5a8da12a8a68ff007a42a263aa3f48fd8a3c6514ba381d9b8a2943746a0f20665a01171fa9df8fc5e9d7d0bf99c3c2d3d9947a0e4972a9eca96a5fa5a9642f8cd958fdc10955758689289d8cd91e862f28f8f57828db3d8e78db0f9c58b138bc48ad78e3088385dda879772c88695aa528646157a859283fb850a7c2a847f3dda80b675a1808f787d792d225a7907784b785b979b77ec997877ea851d779d04a0771dc42076332d6575b48509757851827431651d
  | 5, 3 => 0xf2b04e5af1cf63d9f10416d6f066e1a0efa44bf9ef94b767ef45228fef1fa789ef0a770aed654c14ed054aa0ec5a5e1dea8598c9e9b8421be98e8592e93058ffe7e91136e77ce9c8e6da15e2e6cd7341e571a4d8e4e30297e480d94de41e4b8ee32652ffe1593d1ce13d4c02e0b20b09e0111ff7df007073de0c312add3e9fafdcef0ad7dbc5ee1eda8999a0d93022d0d9129671d90925acd7b68f12d6f789e2d6d529d3d53ac4e6d3e802a7d398eba8d36f06f4d2854e50d01de48bce5b2233cdf9426bcd28525dcb93a9d4cb798f93cb6b8952cb65213fcb4414fccad39068c858cb75c794f6bac5a86fa3c558dacbc460ce89c45cd6e5c362a2c1c353e478
  | 5, 4 => 0xffa5076ffcea00c2fc9a6beafa33b02bf9442972f92ecc67f8b81b6bf75f75c8f703bc28f588f517f4bf4b31f46fb659f3d69b45f3c6c544f33c95d1
  | 6, 0 => 0x6bbc19966ae8f592681e5ce365f73570615e61635f37eb865e4c709a5c3fe4b85b8408935b48631259cb9cc257356d6c56e8cdab56ca88615249b4894dfe97dd4bdd62d04b88a9024afea8ad4aa6b00648992d774839fb3d47b74004478019d046a0cb1244035d113f49dcdf3d76689e3d122bef3cfe12743aedb94339952a31376d81e134b0675b348f42f4337dfd2b33260484318c43a0311881f530e283ae2c584b532a90f80428bcd840286a853e26e821fb203fcfad1fed17361e8c6bf61de770a31aec58d11a0b981e19f5616b19ca9da5135e80ec131f3ffe127658030fa4afb40f5c8a860d7d88410ce1761b08bf242b06cd6aa004a1b0bf0151ef93
  | 6, 1 => 0xb07f26e5b062cb17afe6f514af9fd827af443590ab813c6daa2032e9a9fbbae3a91bc137a810d4afa802ad90a7a72fb8a678450ca4570fffa4025631a36d1df4a13f2c24a112daa6a0b3a86ca083e2c39ff9c6ff9f1a78419daa4d109c70ed1d9c244d5c9a70e9a59a11dfbc9702ae02920ed76091bbe55590ae1cda8f42fe9b8e9e6fa28c0744c9893edcc288d8a03a878b790b867828c082f46e8080c2636d7f0effb67c5d8e017c1570417bb96c0c7b8e08bf7b7565187a77f52b7a0b0b19799836ff792d715878b97cdc77061925753aedff73e114ac738457f5733e01cf72ee576e72c90e94726f0e9a6eb618ee6e69792d6d9218bc6c570b8d6bd82e1b
  | 6, 2 => 0xfc2948fbfbddd56afaa4ce17faa12cd1f9d0075af9ad29eff10416d6ef759068ef4cbf1eee6d0464ed5a67b4ea8598c9e927ca09e3f3d1bce13d4c02dd9774b2dc83650adbc81ba9d9fc2173d9129671d7b52603d7688642d55618a2d406ebb5d3e802a7ce6e74cccbfe0524cb42bbc3c8d4248dc836f89bc7e37699c74b7dafc72fc61dc6e3265cc4d0b8bcc191eaefc150f076c09913febe68f109b7b198b5b6fda4f2b6c61dc9b4e8638eb4dc6fe5b3fdb5c2b1983a8c
  | 7, 0 => 0x5f37eb8648992d77203fcfad1e8c6bf619f5616b135e80ec
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x3b
  | 4, 0 => 0xea4e38874e01e811c1f66cf38b8f018a4f24f5bc161f707c0f9f07f3df8765f65f
  | 5, 0 => 0x8d97c70d005f9e29a122011cc443d26017818ab49a865b81001731349bca1afd816f03987943222132e06f00813c1b42
  | 5, 1 => 0x99945fb980608018ec95e8ab3aa061c418408e4d0a2210997cd4e06a10ac0469e13806a2ac08d97d48eca4648f995022
  | 5, 2 => 0xc1782510000a94184312429a244b2bb01d0e4a09121cc72e1039e282e8888e01c39657310cf3271012626267868d66ab
  | 5, 3 => 0x467d733d97ce48604177188d0613d650a7018c902595339878112414f44e0808818f120429c6045087a0bc17312643db
  | 5, 4 => 0x2161e01aacf881b28ca1289
  | 6, 0 => 0x4408e08008000d08d0040430820040010030401010810828421001020220810403803408400400400420840c00000c2
  | 6, 1 => 0x8440013c20441864c338208028004838108801628008108008a00288000650004902018020d00f2460c20420020000c0
  | 6, 2 => 0x2400801200c40000430820028a00858018940433c21001220813c00442008420e0040
  | 7, 0 => 0x4000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_144 roots_144 6 s ws hint
  | 1 => checkCutEntry dom_321 roots_321 5 s ws hint
  | 2 => checkCutEntry dom_389 roots_389 6 s ws hint
  | 3 => checkCutEntry dom_485 roots_485 6 s ws hint
  | 4 => checkCutEntry dom_526 roots_526 6 s ws hint
  | 5 => checkCutEntry dom_566 roots_566 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_578 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_321 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_389 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_526 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_566 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_578 goalM u ys) : RunD dom_578 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_578 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 157 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 157 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 91 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 91 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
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
def RootG (s : Nat) := ((roots_578.map (· &&& dom_578)).sublists.all
  (rootCheck dom_578 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_578 roots_578 goal_578 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_578

theorem low_578 : Lower dom_578 roots_578 goal_578 8 := S_578.noCircuit

def dom_580 : Nat := 0xffff0000ffff
def goal_580 : Nat := 0xfffa000022ea
def roots_580 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_580 : Lower dom_580 roots_580 goal_580 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_155

def dom_583 : Nat := 0xffff
def goal_583 : Nat := 0x22ea
def roots_583 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_583 : Lower dom_583 roots_583 goal_583 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_541

def dom_586 : Nat := 0xffff0000ffff
def goal_586 : Nat := 0xfffa000022ea
def roots_586 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_586
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (4, 6), (0, 1), (34, 42), (4, 5), (2, 6), (34, 38), (10, 42), (4, 36), (14, 46), (12, 13), (2, 3), (15, 47), (12, 44), (32, 33), (11, 43), (34, 35), (32, 36), (8, 9), (15, 13), (11, 9), (15, 7), (14, 6), (11, 3), (0, 9), (0, 36), (10, 46), (4, 38), (0, 5), (8, 13), (34, 46), (11, 47), (32, 35), (32, 44), (8, 44), (4, 37), (2, 38), (12, 46), (0, 6), (0, 33), (2, 42), (12, 45), (34, 43), (32, 38), (4, 13), (8, 42), (10, 43), (0, 3), (4, 44), (2, 7), (34, 39), (32, 42), (32, 41), (14, 47), (8, 41), (32, 37), (0, 40), (4, 7), (2, 35), (2, 1), (11, 42), (34, 36), (12, 6), (10, 9), (14, 7), (15, 43), (4, 1), (34, 33), (34, 6), (14, 13), (10, 6), (12, 5), (12, 36), (11, 41), (12, 9), (14, 44), (15, 39), (12, 40), (10, 3), (11, 35), (11, 13), (34, 3), (8, 1), (14, 38), (15, 45), (32, 1), (11, 7), (10, 40), (14, 42), (15, 46), (34, 40), (11, 1), (15, 3), (15, 6), (15, 5), (15, 9), (2, 46), (12, 47), (0, 41), (0, 37), (10, 47), (4, 46), (32, 39), (0, 42), (34, 47), (8, 43), (32, 43), (0, 38), (4, 45), (0, 7), (2, 39), (2, 43), (8, 46), (0, 35), (0, 44), (4, 39), (32, 46), (0, 13), (32, 45), (8, 45), (12, 38), (10, 41), (14, 39), (14, 43), (2, 5), (34, 37), (4, 33)]
def r1sG : List Nat := [0x20, 0x8, 0x4, 0x0, 0x22, 0x4, 0x2, 0x22, 0xa, 0x4, 0xe, 0xc, 0x2, 0xf, 0xc, 0x20, 0xb, 0x22, 0x20, 0x8, 0xf, 0xb, 0xf, 0xe, 0xb, 0x0, 0x0, 0xa, 0x4, 0x0, 0x8, 0x22, 0xb, 0x20, 0x20, 0x8, 0x4, 0x2, 0xc, 0x0, 0x0, 0x2, 0xc, 0x22, 0x20, 0x4, 0x8, 0xa, 0x0, 0x4, 0x2, 0x22, 0x20, 0x20, 0xe, 0x8, 0x20, 0x0, 0x4, 0x2, 0x2, 0xb, 0x22, 0xc, 0xa, 0xe, 0xf, 0x4, 0x22, 0x22, 0xe, 0xa, 0xc, 0xc, 0xb, 0xc, 0xe, 0xf, 0xc, 0xa, 0xb, 0xb, 0x22, 0x8, 0xe, 0xf, 0x20, 0xb, 0xa, 0xe, 0xf, 0x22, 0xb, 0xf, 0xf, 0xf, 0xf, 0x2, 0xc, 0x0, 0x0, 0xa, 0x4, 0x20, 0x0, 0x22, 0x8, 0x20, 0x0, 0x4, 0x0, 0x2, 0x2, 0x8, 0x0, 0x0, 0x4, 0x20, 0x0, 0x20, 0x8, 0xc, 0xa, 0xe, 0xe, 0x2, 0x22, 0x4]
def r2sG : List Nat := [0x28, 0x28, 0x6, 0x1, 0x2a, 0x5, 0x6, 0x26, 0x2a, 0x24, 0x2e, 0xd, 0x3, 0x2f, 0x2c, 0x21, 0x2b, 0x23, 0x24, 0x9, 0xd, 0x9, 0x7, 0x6, 0x3, 0x9, 0x24, 0x2e, 0x26, 0x5, 0xd, 0x2e, 0x2f, 0x23, 0x2c, 0x2c, 0x25, 0x26, 0x2e, 0x6, 0x21, 0x2a, 0x2d, 0x2b, 0x26, 0xd, 0x2a, 0x2b, 0x3, 0x2c, 0x7, 0x27, 0x2a, 0x29, 0x2f, 0x29, 0x25, 0x28, 0x7, 0x23, 0x1, 0x2a, 0x24, 0x6, 0x9, 0x7, 0x2b, 0x1, 0x21, 0x6, 0xd, 0x6, 0x5, 0x24, 0x29, 0x9, 0x2c, 0x27, 0x28, 0x3, 0x23, 0xd, 0x3, 0x1, 0x26, 0x2d, 0x1, 0x7, 0x28, 0x2a, 0x2e, 0x28, 0x1, 0x3, 0x6, 0x5, 0x9, 0x2e, 0x2f, 0x29, 0x25, 0x2f, 0x2e, 0x27, 0x2a, 0x2f, 0x2b, 0x2b, 0x26, 0x2d, 0x7, 0x27, 0x2b, 0x2e, 0x23, 0x2c, 0x27, 0x2e, 0xd, 0x2d, 0x2d, 0x26, 0x29, 0x27, 0x2b, 0x5, 0x25, 0x21]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xb0b0b010101, 0xf0f0f010101, 0xb0b0b030303]
def goalM : Nat := goal_586 &&& dom_586
def NN : Nat → Nat
  | 4 => 7
  | 5 => 92
  | 6 => 55
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeebb89b1e7e97ce1a0050d006a3d82ec59d2bba5248313c50adbfd54
  | 5, 0 => 0xc03967cec00361f4be3d9487bd5c0f4cbd2e560bab55258ca835d8cba5047a27a42af012a3ae23709c2738bc9b8f49e198fa57c198ba3df8907824a98a3bd7e08766cbf785321a0b7c986e8c7c1ba1ea7b0b2a0e758d9b787167d63b6ce020e06658f89465c7bfcd640f930e63e50e3b63ab36f862f2b3e45f5d58e05d77bd7049b4a8a746d0e478465417d64617139e434207b5419d3de43ba04c27371896cc30f2740130c5508d300148c22e1d84272de3ace42a4bfacf2995cecc2222272120b4cdd01e8492181d9a71c61baf862f19fcdcbd19d4a1ec1929691918b0ebd616c721fa112f477a0f49110e0c7405250c299451050325c201f5bbf101c6490e
  | 5, 1 => 0xfef13d25fe3ac309fdae0f0efafdc679fa39beaefa23f5bdf92659b3f336fe24ec99d77fec5a9d0de8bd0804e7d2e7b2e5e7fc1be43a963ce43552a9e16046c0ddfd62dfd98186fad6ac7b11d48c2794d1eec2d0cbfebefaca553ef4c929b311c804d00fc7e684fac44398a1c35ecf9f
  | 6, 0 => 0xf69f542de9475e4dde5a4849ddfd62dfd975ad84d628af5acfc0bdb8cf99e309cec1e1d5c8a5e75ac13f19d5b6522288b37fd439a892be35a835d8cba7be4e76a3ae23709db35b6198fa57c1958f6af28b778fc186e300407f7c32bb7bde9db2790991c973774c1c71f6c4626eef96c16d13ab906bca2ef067219c70643bcb12626ee82d60e5074d5b081aa8578aea254b8a6aaa49b4a8a74970cc8e4617139e434207b53f84ea353b576e793602a4dc315a125c2540909421c3601114f61bf8115886ef0e837b0609bd6021097b227806a6168f0641460f058fe465
  | 7, 0 => 0xd0d157b63b576e79058fe465
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xd2fa0f40349de3d00d288504034a213d00ba854f4034be84134c974095
  | 5, 0 => 0x34a1f3c050347d02055032a174025037d1f40550287d02025034a224cf50287cf0815032ba85cf5034ce85cf5034a1f60f5034a102075037d284075034ca854f5037a267cf5037d2878f5034a102c85
  | 5, 1 => 0x34ca85cf50345cf144501f5cf1425034a1f3c85037d287cf5034a173c650345cf1c550285cf1c25034a1744f5034aa85d05035d287d050345cf2c55039d325cf5037d277cf50285cf2c25034c974055
  | 5, 2 => 0x37d32a0f5034a1f64f50345d0144501f5d01425034a1f3c15034a173cd50345d01c550285d01c25034b287cf5034a223c85034a685cf50345d02c55039d325d05037d2888f50285d02c25034a1f6975
  | 5, 3 => 0x36d288975034ca84085034c5f5cf5034a205cf5037d32a105034a1740d50347d73c55034a235cf5034a173c450287d73c25034c9750f5034a224085034a173c75037d288905d287d74096034ca83c85
  | 5, 4 => 0x37d1f3c55034a173c350287cf2025037a1f3c250347d74055034a0f2075037d283c7502ea1f5cf5034c975105034a0f2c85034a226d35037d283cb5034a1f54f50348973c55034a1e5cf50288973c25
  | 5, 5 => 0x37d2840b5034a247cf50348974055034aa85cf5035d287cf5034a1f4cf50288974025034c285cf50349df5cf5034c973c550347cf2055032a173c25
  | 6, 0 => 0x34a1f3c85037d287cf5d287d740a6034a1f5d05db4a1f5cf6d2ba1f5cf6034a225cf5d287d750f6d32a1740f6d287d03c86df4a1f40f6d287d73ca6d287d73c86df4a1f5cf6d2da1f5cf6034a1f5cf5
  | 6, 1 => 0x34a1f4085037d287d05d1f5d03c56d287d73c56a1f5d03c26d2899f5cf6db4a1f5d06d2ba1f5d06d285d03c76d2889f5cf6d287d73ce6034a225d05d287d75106d287db5cf6034ca85cf5d287d73c26
  | 6, 2 => 0xe34a1f5cf6034a174075d287d73cb6034a1740b5d287d748f6e74a1f5cf6d287d73cc60347d73c55d287d740560287d73c25d287d758f6034a173c75d2895f5cf6034a173cb5d32a1f5cf6034ca85d05
  | 6, 3 => 0xd287dd5cf6e74a1f5d06d287d740c60347d740550287d74025d287d73c76d287dc5cf6
  | 7, 0 => 0xd287d740f6034a1f5d05034a1f5cf5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x55550000555555550000000055500000555055000000550050500000505044440000444433ff000033ff3333000033330f0f00000f0f05050000050500ff000000ff00f0000000f0000f0000000f00000000ffff00000000cccc000000003333
  | 1 => 0xf0f00000f0f0f0f00000c0c0f0f000000000f0000000f000eeee0000eeeeeeaa0000eeaadddd0000ccccddcc0000ddcccccc0000cccccccc00000000ccc00000ccc0cc000000cc00c8c80000c8c8c0c00000c0c0afaf0000afafaaaa0000aaaa
  | 2 => 0xfff00000ccc0fff000000000ffcc0000ffccffcc0000ccccffaa0000ffaaff500000ff50ff0f0000ff0fff000000ff00ff000000cc00ff0000000000fcfc0000fcfcfcfc0000ccccfcf00000fcf0fafa0000fafafafa0000c8c8f5f00000f5f0
  | 3 => 0xffff0000ff00ffff0000f0f0ffff0000ccccffff0000aaaaffff00003333ffff00000000fffa0000fffafff00000fff0fff00000ff00fff00000f0f0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffe0b5cdbfbdffffffefe8edfff40a00a800844003041381806800680919f1224640318dbcb84c2e45858884f261f0204240318dbc380c0c44848884d029a10204402105b4a8442245010804e247c0182220b1490f3584c8a20888215d0e3ffffde084c4b38dfbf7ffef60edaff83fe7ddc00484b0887b375de760cca2f65efdfba19cf84b17bbddbafef2f91db65efdfba094c80b15bbddbaeee0e91dbe0fdfbda084400385f3f3bb6b60692fd8010204000000008040220101000022460eddb9a084400305b3d1ba6a60690d9bf5ff57ff7bbffcfbec7e7f97ff97f6e3c018023f7b3b4c73844822109f13540835e755c00084b08868365d876084a2e
  | 1 => 0x9a102045e6307b4e8442245010d06e2418000001e63030460040000000d02400000000000000000000000000000000001a000005e6307b468040044000d06c007c018223ffb7b4f7784c8a2189f335d01c000021f7b3b4c72040800109f125007ca18aa3fff7b4f7797c9a2789f7b5d17f038627ffbffff7f8ccce69c9fb7dd27c018223ffb7b4f7784c8a2189f335d0400002000804003040080800800200901c000021f7b3b4c72040800109f125001c000021f7b3b4c72040800109f1250018000001f6b334462040000101f1240018000001e63030460040000000d0240065efdfbbfdefa4b57bbddbafef7fb1db00000001f4a324042000000101712000
  | 2 => 0x1c000021f7b3b4c72040800109f12500000000000000000000000000000000007f038627ffbffff7f8ccce69c9fb7dd27c018223ffb7b4f7784c8a2189f335d01f020425f7bbffc7a0c0c44949f96d029f122465f7bbffcfa4c2e45959f96f267fefdfbffffffff7fbfddfefeffffddb1f020425f7bbffc7a0c0c44949f96d021c000021f7b3b4c72040800109f1250000000000000000000000000000000000fe11a267ffb7fffffc4eae7199f37ff47c018223ffb7b4f7784c8a2189f335d09e102065f7b3ffcfa442a45119f16f249a102045f6b37f4ea442245111f16e2418000001f6b334462040000101f124009f122465e738fbcf84c2e45858d86f26
  | 3 => 0x5fa20ea5fffffff7e1f8dc4fc9ffed93dab02ac5ee747b7ec57a3c5690d6eeb57ca18aa3fff7b4f7797c9a2789f7b5d140a00a81fce72434613818078177a091c3fe7fdc084c4b38c7bb7ddef60ecabf40a00a800844003041381806800680919f122465f7bbffcfa4c2e45959f96f269f122465f7bbffcfa4c2e45959f96f261f020425f7bbffc7a0c0c44949f96d029a102045e6307b4e8442245010d06e24
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x22a11424f1052a0e21252ec9c8447d7022a11420f1052006212526c9c044793022a11424f1052a0e21252ec9c8447d7002a01420f0050002212424c88004513022a1042441012a0c00210ec9c8446c402221142461000a0a01052e0988005d4efdcf099f9fffffbdfaf35be77fedaefe5c82019996a5f5953a2251c663cca2b94050d093b4dcc1d3ab1cb02032b911b000001000b0040002210420000000113ea14d090f0dda3badd0d11b235c692ec6a10d090c09023a2c50c10b034c402e480040000304d8018180101020102900820404001f0ce89eb9405208063f8186c00004000608480a28405008001c0104420400001904a09491000200062380828
  | 1 => 0x6bfaf2f6c4b233e2c54e34fdfcd46ee44bbaf2f644b032a2c54e14fd9cc466c44bbab2f604303200414a147d9c04668001ea2266042210400042244dc8106c00fff7fffff6ffadffbdfdfff3fbfbbdfcfdf7efffb6efad5f3dfdef53eb7bbd381a3fdfe66f95f2a6ee5fdaef9dc777d71a3fdfe66f95f0a6ae5fdaef99c375d71a37dfe66695a0a6ac5ddae399c335d41a379fe6061120042858da63980325901a33dfe6469020a6a45cdae198c125d410230f66060000042050ca41880125101a37dee66495a0a68c4d98e399c334c40a32d2e6449020a2844c10e198c024c4fdd5efbdbbefed5f3ffdef13637bb93bfdd5eebdb0efad5f1dedad13637bb828
  | 2 => 0x5fbbfffe4fb076a6e7fedefd9cc567d75fbbbffe0f30760463fade7d9c0567931fffffef6fb7fce7aefffeefdbfb7dd71fbfffee6fb5f4a6aeffdeef99c375d7fdffefffbfeffd5f3fffef5feb7bfd3b17eb3f6f4f325ee5e2f2feeddebd6fd795ef2f6f3f6fdc5d3af3ef4fcb3bfd1b15eb2f6f0f225c4522f2ee4dca396d1315ab2f6e0f20540422f2ce4d8801651315ab2f6e0f20540422f2ce4d880165137bfffff6e6b7b3e6ed5ffefffdd77ff45bbffff666b5b2a6ed5fdeff9dc777d47bfbfff6c6b233e6e55efefdfcd56ff4fffffefff4ffbfffddefbdfffffffeecdfbffefe64b5b6b6cdef9dff9dc7f6c46bfaf3f6cfb273e2e75e76fdfcd46ff7
  | 3 => 0xdfffbfff0f337e556bfaff7fde3fef93fffffffecfb377f6effefffffcd7eff7dfbffffe6fb5f6b6efffdfff9dc7f7d7ffffffffbfffff5f7fffff7fff7fffbbffffbfff9f7b7f5d7bfaff7ffe3fefbbdfbfbffe0f3176146bfadf7f9c07e793ffffffffffffffffffffffffffffffff7ffbffffcfb27fe7e7fefefdfefd6ff75ffbbfff0f327e4563fafe7dde3d6f937ffbfffecfb277e6e7fefefdfcd56ff7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x144040028004000600080008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 58 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 58 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 58 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 58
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 5 => 38
  | 6 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf367965ff3239960dacc043bd9f27a26d975ad84d5c12d9ccec1e1d5c68b9890c13f19d5b9c0d36ea57aa85c99d71d228b778fc17f7c32bb7bde9db2790991c97764c7f866b9fe15601384e35b081aa8567c57e452dcaa4c4f9c2c004ef0f32d4e7875ea4c8eac0e46f6d18e42730a5741f11e653b576e793acaafd637bd4605254090941a0220501727d0d416485cd509dad15e058fe465
  | 6, 0 => 0xfe6d716efb1f86a4f08203e5ee03d179ec19ac9ce2354b11df321008df16e2f0db303c9fd7c2ee4fd37ae575d0d157b6cb56f506bcaa8a54b83c4765b56b9880ac6dc0fda568b28ba2db35a4983672419774e46f96ac91618f977ff88151f4be7fa40e6c7f3856a256b903123f42ac8c3c6da0a33c08d02330e710b82c66de4114f99a1c14de6d040d8a78630bf0396e058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x36ae40008325a20a75b21ca43b80
  | 6, 0 => 0x10010000a0b000ac5245049080093
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_155 roots_155 5 s ws hint
  | 1 => checkCutEntry dom_465 roots_465 5 s ws hint
  | 2 => checkCutEntry dom_500 roots_500 5 s ws hint
  | 3 => checkCutEntry dom_542 roots_542 5 s ws hint
  | 4 => checkCutEntry dom_580 roots_580 6 s ws hint
  | 5 => checkCutEntry dom_583 roots_583 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_586 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_465 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_500 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_542 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_580 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_583 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_586 goalM u ys) : RunD dom_586 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_586 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 92 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 92 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 3 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 0 = true)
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
def RootG (s : Nat) := ((roots_586.map (· &&& dom_586)).sublists.all
  (rootCheck dom_586 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_586 roots_586 goal_586 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_586

theorem low_586 : Lower dom_586 roots_586 goal_586 8 := S_586.noCircuit

def dom_594 : Nat := 0xffffffff
def goal_594 : Nat := 0x32fa22ea
def roots_594 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_594 : Lower dom_594 roots_594 goal_594 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_168

def dom_596 : Nat := 0xffffffff00000000
def goal_596 : Nat := 0xfafffa00000000
def roots_596 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_596 : Lower dom_596 roots_596 goal_596 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_171

def dom_597 : Nat := 0xffffffffffffffff
def goal_597 : Nat := 0xfafffa32fa22ea
def roots_597 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_597
def pairsG : List (Nat × Nat) := [(4, 20), (32, 40), (50, 54), (8, 40), (18, 19), (4, 6), (0, 1), (16, 17), (48, 49), (34, 42), (48, 52), (12, 28), (50, 51), (4, 5), (2, 6), (34, 38), (10, 42), (4, 36), (24, 25), (16, 20), (14, 46), (12, 13), (2, 3), (15, 47), (12, 44), (32, 33), (11, 43), (18, 22), (24, 28), (34, 35), (32, 36), (8, 9), (57, 49), (61, 29), (56, 40), (15, 13), (30, 22), (11, 9), (58, 42), (15, 7), (61, 45), (57, 25), (60, 28), (27, 19), (59, 51), (62, 54), (60, 44), (30, 28), (63, 55), (61, 53), (31, 29), (59, 43), (62, 46), (57, 41), (60, 52), (27, 25), (63, 47), (31, 23), (14, 6), (11, 3), (0, 9), (12, 29), (0, 36), (2, 19), (10, 46), (32, 49), (4, 38), (16, 22), (34, 54), (16, 49), (0, 5), (8, 13), (48, 53), (34, 46), (11, 47), (18, 54), (32, 35), (32, 44), (18, 23), (50, 55), (8, 44), (4, 28), (4, 37), (34, 51), (2, 38), (12, 46), (0, 6), (0, 33), (16, 21), (16, 25), (2, 42), (16, 52), (8, 25), (12, 45), (0, 20), (32, 52), (18, 51), (48, 51), (34, 43), (32, 38), (4, 13), (4, 22), (24, 29), (8, 42), (10, 43), (0, 3), (4, 44), (2, 7), (34, 39), (32, 42), (32, 41), (8, 28), (14, 47), (0, 17), (16, 19), (16, 28), (4, 21), (48, 54), (2, 22), (8, 41), (32, 37), (0, 40), (4, 52), (4, 7), (2, 35), (12, 20), (24, 40), (58, 54)]
def r1sG : List Nat := [0x4, 0x20, 0x32, 0x8, 0x12, 0x4, 0x0, 0x10, 0x30, 0x22, 0x30, 0xc, 0x32, 0x4, 0x2, 0x22, 0xa, 0x4, 0x18, 0x10, 0xe, 0xc, 0x2, 0xf, 0xc, 0x20, 0xb, 0x12, 0x18, 0x22, 0x20, 0x8, 0x39, 0x3d, 0x38, 0xf, 0x1e, 0xb, 0x3a, 0xf, 0x3d, 0x39, 0x3c, 0x1b, 0x3b, 0x3e, 0x3c, 0x1e, 0x3f, 0x3d, 0x1f, 0x3b, 0x3e, 0x39, 0x3c, 0x1b, 0x3f, 0x1f, 0xe, 0xb, 0x0, 0xc, 0x0, 0x2, 0xa, 0x20, 0x4, 0x10, 0x22, 0x10, 0x0, 0x8, 0x30, 0x22, 0xb, 0x12, 0x20, 0x20, 0x12, 0x32, 0x8, 0x4, 0x4, 0x22, 0x2, 0xc, 0x0, 0x0, 0x10, 0x10, 0x2, 0x10, 0x8, 0xc, 0x0, 0x20, 0x12, 0x30, 0x22, 0x20, 0x4, 0x4, 0x18, 0x8, 0xa, 0x0, 0x4, 0x2, 0x22, 0x20, 0x20, 0x8, 0xe, 0x0, 0x10, 0x10, 0x4, 0x30, 0x2, 0x8, 0x20, 0x0, 0x4, 0x4, 0x2, 0xc, 0x18, 0x3a]
def r2sG : List Nat := [0x14, 0x28, 0x36, 0x28, 0x13, 0x6, 0x1, 0x11, 0x31, 0x2a, 0x34, 0x1c, 0x33, 0x5, 0x6, 0x26, 0x2a, 0x24, 0x19, 0x14, 0x2e, 0xd, 0x3, 0x2f, 0x2c, 0x21, 0x2b, 0x16, 0x1c, 0x23, 0x24, 0x9, 0x31, 0x1d, 0x28, 0xd, 0x16, 0x9, 0x2a, 0x7, 0x2d, 0x19, 0x1c, 0x13, 0x33, 0x36, 0x2c, 0x1c, 0x37, 0x35, 0x1d, 0x2b, 0x2e, 0x29, 0x34, 0x19, 0x2f, 0x17, 0x6, 0x3, 0x9, 0x1d, 0x24, 0x13, 0x2e, 0x31, 0x26, 0x16, 0x36, 0x31, 0x5, 0xd, 0x35, 0x2e, 0x2f, 0x36, 0x23, 0x2c, 0x17, 0x37, 0x2c, 0x1c, 0x25, 0x33, 0x26, 0x2e, 0x6, 0x21, 0x15, 0x19, 0x2a, 0x34, 0x19, 0x2d, 0x14, 0x34, 0x33, 0x33, 0x2b, 0x26, 0xd, 0x16, 0x1d, 0x2a, 0x2b, 0x3, 0x2c, 0x7, 0x27, 0x2a, 0x29, 0x1c, 0x2f, 0x11, 0x13, 0x1c, 0x15, 0x36, 0x16, 0x29, 0x25, 0x28, 0x34, 0x7, 0x23, 0x14, 0x28, 0x36]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xb0b0b010101, 0xf0f0f010101, 0x1b1b1b010101]
def goalM : Nat := goal_597 &&& dom_597
def NN : Nat → Nat
  | 4 => 2
  | 5 => 5
  | 6 => 216
  | 7 => 301
  | 8 => 109
  | 9 => 14
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa70be9eb17317077
  | 5, 0 => 0xf1a92d59e3496b10c46c4b87838660f9824ff1cc
  | 6, 0 => 0x3b8289a339fd491b38c07ccc37e53ade37b96942367dc89834a9a7f8347e924e3403a7e132fc7e7c32bd4a7f2f8accdc2f81bd242e6505902de6ae7e2d555dd62cae2f452c2eaad22bedc5d12a6c91222992d0d8297dd82d29430581268e14bc259f769a24e339e4222b587d22059d741f4294f11e1dd8531bd325af1b1033f01a2b693319a6c66119a3f2a018ea079e15a97e761569134a148538a7140d23f812d5f09711e0c4aa0ff0ac860fd343ee0f8781140f5b2f3f0efd143c0e771e750da5f9e20d2ecff10cb092310bde54310bc737ec0955f39607f2277f07d46df10767423f06fd5c62068da48203a79b78030a6e3f028eaa7c0167e20a00e3cfa4
  | 6, 1 => 0x857f97438534694583e5e4fa833bb76a82e9b6a1812f3bdc7ff7a0797fe129bc7fd8769d7e8eab887e70de987de814117db4ca6e7d9496c47c2cfebf7b3832d67731562d76776b2b7591123074297a2b725f21757094f36d702a07656f0ff2d06cf59f7f6c829b186c3cae7e6c105c0d69d60dd768035f2867a9ae8966303dee61b6583b5f3c4d2a5e6a3c375e1208b759dca8c759b8477e59b5602e59952c84580312215738c89656a5c2895265c7ce52646fd051d924335191a7f0508c35cb4f2898e84c95892d4bba01134b1cd3da499ee0da48fbb00748f6353f4819e03d47a7ee5544e07734446414d94200cdaf40eec0923fa469c13ebb78923d6089e8
  | 6, 2 => 0xe5d8b02ce3432608e2c92bb5e1806b3de16aec03e0bf5cc1e0b2e73adf98d49ddcf460a0dbba730ad8329056d6764454d5c1e895d2190398d1c12625d1a14078d129373cd0d7a203d0340b4fcfce50f4cd46cee0cc7b7e00cb821696ca3e41fbca282068ca1a7e91c941a177c7751b79c5762bafbfe50203bf43bbc8ba2cc750ba04a7adb8f4f660b508ff1bb44f1419b439280db4332616b3ff3551a7e54f3aa6246e52a5856b6da4f182c7a4c579e3a3fc56daa3566c17a2991a959f4a62219d13f6189c4acb5e9b47a7459b30c06d9a76d56b989e9b66976cd57296053d6d948651b093e924778e63deb98dd578178c0e82e88bdce5058901262d86cdde2d
  | 6, 3 => 0xfd26d4acfd1b64b6fc119aecfa835ef5fa06fc9af856ffa7f7da9d4cf5c09065f524d58ef51c335cf1aa1436f0ae1731ef7db4e8eed68657ee19e8d1ede15a6aed2150faec98c508ebf14246eb68d1b2ead4ceefe9a68fa2e92f65b1e77a3054
  | 7, 0 => 0x30868897303247ff2fd4ace72fcc9d952ecf95bd2e1f778a2e19b6e22caf149f2b7940bf2b112ef82a5af2ea2865253a282ec36b258b998624a4de90232b404122e36ade22b12ef02294f133226708832185dc37214525f52118d8ca20fee0f32059c65c202b40b21f2b4afe1e93cd9d1ddefa381da8f3b71d84f2641b71b8241a8a316f1a0a201f191c880718889a7a183f7ecb181b6ec81741d10b16131f7d14aa6f0a130a9298121c0e93105cb2960e888f2a0e5684bd0d6a41550d3630fe0ceccc320c0be1630acc9fe20a36433509e16835090b2c3008e16e8408b05431088ec9d505eabb9705a43f9e0560aa7203fe5f78024b67a9016f12a7003a91c2
  | 7, 1 => 0x72bc21e472af2e7d724a28ca717845626ed9b1a16e09f0ed6d8858806cd730016ac996826ac3948b6a698cb76a3cd8ef689eda76686c2bf767cbe910676ecbc2664606fd6524191e6319f45762f7b9d0629c970a6088d7de5f0fe0325e46b5315d5189445b6d297d5a5b5978589f948b5737fc8655c608d75431b23f529557c151f3cdd051bb968e4ffb3acc4ea882354de363084c36b62c4c2e2dab4c1475e84b491e144a8e4a26498b03c64906e25f484cf75d481bd55647b5773046b09930455dd48144e72980437f917b42588bbb3e2a98cc3e098a5f3d3b17643d1bf24739f7320a390b92be388f306337eee2bf371be0213622fc1e3574f68832b71d5c
  | 7, 2 => 0xa0cf62be9f67cab99d4e037f9d26726b9cc2af719cbd0a699ba8ca2e9ac01e6d9a67f3379a0819a49944d26b965c958996147b53950fa57494c0d291949a118392646ea3923619c091ecb7d99132eb82911947fa91004ca190b574e38f42d8118ec2fecb8e9c409a8e68f6f78e5910f58e3d634f8dacc7d18d3065768cbd4dfd8b6e36028a7a9db88923835e888486d185f604e384d37d12836fb0fb8277192481573a6980de33ee7f6c93bd7cf70da37ccff87e7bf1d2657b2e78567a5716df79c573177898ee3278740b52785ddb12775c2141768b95547608af64757b653c75116e9d74c17a3a74aff6397480d2477413256c7357c9947350c393734c9f76
  | 7, 3 => 0xcecf4188cd56adafcd2585ccccaf2f41cc5e9a47cc5dabe0c85246a6c81312a9c64eeaa4c61f4f8cc523cb63c51c6a56c46975e9c45b15b3c2ab2600c171ea6ac1438dfbc08a7c9fc0324461bf6e86dcbe695d85bd8dcad7bbe3dce6bbbf3c0ebac19418ba8b23bbba39020eb9238bb6b8997bc3b82ebfcdb638eaa4b6358400b4b08363b3520c41b34d471eb29c2d66b23ccd8fb2232babb1b0eca0b18896bbb1200722b10a5595af81315daefc8e8baedd696eae7c8ff5ae7a07f8acfef7e7ab49c28aaaff46a0a8d2e752a89b3d79a85e41a0a82bb8c1a76b4f4da7368cd4a6768364a5b52466a54674b0a3146bbea2fc9b28a2fbc20ca284981ba11d0016
  | 7, 4 => 0xff3d1588fe9586f3fe0d06d4fdcab952fd87d69ffcff76b3fb2abd33f995f4e2f82e5cddf6fb34a4f2ceabc8f2091ed0ed58da4bec1a7a9bec127ce9eb9e1840eb254eaeeb0f00c3ea0fb550e899e251e7ba37fae67359f5e645392be5f6f79ae5efa957e542f83be34dadace1c39079e0e837d8dfbd2adddef4a904dbaaaeb5db3dab48d8a6ff33d8006828d6d4a6bfd5cc949dd5968aa2d41890d1d3f50a7ad3c3f027d3809b9dd1851a34d130e37ad0b92cb0
  | 8, 0 => 0x8a3f96dd882473f285b3ccb1816845137db0481d7a98c0657278be206e05b5cd6a75398c68d663c761b3740a60c081b75a72328059bf3e1358bcfd2356c7b29456a658764def43ed4cae6cf64bba97004b8b4c2a48a30f48479295b944aae8624433319843cfd022436b49e5409f8ab43fd89f2f3e28af7c3cc117773bcc4b8e3a4a87f9387f886f36252ae834bd92e333ac494931b30d7c2f5de1ce2e0528a32c9d909e2b384c9526c74c0625029ba32418c6f523bebf2121f40ce020c3fe2c1e794b881da0f8bb1c4cec3a1c3bd1d81ae5543519959b0d180f157b14c25be7108d2ef00f1b3b410de1f81f0db3a33c09d69a71083ad779042f79cb0402104d
  | 8, 1 => 0xfffdfc59fdf4a2a0fcd4c3e5fbd97b37f84d81faf0715766f071128beeca28f2e9877a69e183f5d5dee0cbf0dc06615ad963f390d6d37c15d676da41d35f5289d304bc80d271ba71cb78c448c7abb727c3753fb4c33bcbb0c0cf08e9bfb0bb14bb553d6fba7a062eb7eab95db654a91db399a266b1838f47af8e44b8ad7136f2ab68e7a7a99d0106a3ac4ce7a022680c9e60f45a9de491ff9d717a869c6b500d99661cd894ffe11f9492ddb28eebbd0c8d842507
  | 9, 0 => 0xf92dd199f61649e1ee12c54de5f2c308d43a869fc708d5a6c02871debc1d1430b749d50ab1a2b464b03b1c5f5d017f5146d957713ef2c930
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x88bd21e4a0f9caf4
  | 5, 0 => 0x415e90f165a3119a43cb41db95e7968495e8cf2d082f9eaf5
  | 6, 0 => 0x82ccf1b1009a8d082d599b6ad460a43a49a0af4880f016a0d59a0362da8a43c48588682cd2202021a8c16690f096a30599e3605a8c15c90f156a305fb566b9ab417abd01e6a1057a4403d921e242c4036a3059ae3c35a8244078a8b6
  | 6, 1 => 0xa34179e362da8c382ccf1b6a105eb66681a8d082f5b2f6a104f1b2409a8d06690f0a6a305e2f5c79a0b566b92026a105ab3386da8c16acd71b682bd01e3621a8d082f179e6a3420af3c31a8416acd20264878e121621a8c16690f136
  | 6, 2 => 0x82d59a43821a84982bd21e64078d921621a84178cd0106ad460b65e91a8416ed57a46a30521e2405a09e364840366acd2201621a8414078d956ad05e376679a83c70d59a06a305eb33c21a1c15e9101e687059a43c09a8334878e0a6
  | 6, 3 => 0xa30e0a43c49a8b34c785886a341eb95e79a0bd74bd01e6a34199d362da8416acd20e6a3360bc6679a8c16cbd7246a2bd21e1621a09e386c9086a0dd99e362da8417aed79e68290f121009a8365e9100b6a3059a43c59a8c13c6c9086
  | 6, 4 => 0xa105e3566719bb348785886ad460bd5e79a8d082bd20f682d59a03621a83c70dd99e6a34121e2a2da83c6acd00b6a098f1c242da8cd82bd21e6a3058af4879a8d04c7890b6a10501e2a4599a63c705886829101e2a21a8333a70d8b6
  | 6, 5 => 0xa3420bd6ccda8243a7090b6a305aaf5c91a84180d97a06a09101e2429a8d082d57a46a2cd21e2e2da8d0487490b6a30579e362199a43a705886a305eaf5c79ab5182f199e6a105b2f406d99a440785086a2cd21d1621a83d5e80f0b6
  | 6, 6 => 0xa0d99a4402da8d06cbd20b6a30599d362199a03a6c5886ad460b66691a0b76678d886a3059ab4879a83c6eccf0b6a34209e3655a0b76690f01682d97a44021ab416ed59a4666b921e1609a9c15c9101e6a2cd71e362da8c382bd21e6
  | 6, 7 => 0x8298f1c2421ab415e80f1b6a2cd21e1615a8413a70d926ad0599e3609a8416c910156a305eba5e79a0b34878b826a30531e2421a8cd82d59a464c80f121621a8bc70cd71e6a30599e365da8d08274d926a080e9b242da0b33a70d886
  | 6, 8 => 0x8290e9c2421ab5182d59a46a105bb34841a8416ccd01b6a3420b65e6da8d07abcf0b6a30521d242192203a485886ad460bd6679a8d082cd20f682f57a03c21a0b35c78d826a30a0b34879a84178b101e6a34209e2a45a8c14878a886
  | 6, 9 => 0x8280e9b2421a8376acd20b682d99a44021a8c16cbd2086a9057244079a8af5c90f0b6ad052203c55a8c16678d856a3420c06cbda8416acd00d6a0f199e382dab4148789026a2f19ae3c2da8417a80f156ad4609e3649a8d078ccf0b6
  | 6, 10 => 0xa1059a43841a8417ad97a06a3059ae4841a8333c6c5826ad460af3c6da8416eccf0d6a3420b34841a8c15e90f17682f19ae3c09a833488080b6a3420b64855a8415e80f0c6a105e333c09a8c16cd17a46a341b33482da8b35c98f0b6
  | 6, 11 => 0xad05bb33c6da8d082d999b682f199e3821ab416cbd2206a341eb33c2da8417edd99e66678d8b100da84178dd79e6a105bb5666d9e3340785886a3057ae3c6da8c17abcf086a105aac4881a82f4078d8b6a2cd7243a2da8417eddab36
  | 6, 12 => 0xa078e1b242dab518298f126a090f121609a83d72bd01e6a340f1b242da8356690e0b6a1059a03641a8b566b920b66678e1b1621a84178ccf0e65e9101e1621a8d082f4f156ad460b33a6d99a43c2c4026a341ab3482da8b33c6c5886
  | 6, 13 => 0xa105e376675a8c16ccd2086ad460a43c55a6c16690f02682cd8a43c09a8cd82ccf1b6a3059b13c6da8c166b8e9b6
  | 7, 0 => 0xa32a0b35c90f3d097059a44079e84166b101e36f055244078908701420bd5e80f3509b059a03c6deb5182cd7243cf460bc66b901e7a1059b14078db8082dd9a43c21a8416acd72438f059ab4880f087a3420bc6680f380a3420a43c55805082f1ab340d427415e9101e7
  | 7, 1 => 0x15a0af4880f3504880f121621d9a440785880af420b34880f097015a0b34878135082cd01e3605e8417ed59ae40e02b5182ccf1b6a10521e24201b80a3059a43c5da84166b901e1af56841669101e7ad059ae4878e3d1a0cd01e362de84382cd21e38f468417acd79e7
  | 7, 2 => 0x9b059a4407843d066bd2203c2de8416acd72036f059b14880f087a105424407893c282cd2203c21e8414878e1210e028c166b8f1b6a1260b34880f3c16690f1c1015e841669101e26f4e841669101e7ad460b35e90f3d082ddab34881eb41669101e2ef4684148789087
  | 7, 3 => 0x1420b666910351a09101e242de84782d59a440e028d082d97a46a11e1b34880f3c782cd01e3621e841669101e0cf420af4880f157ad059ae4078dbd082cd2203c51e84382cd01e36e0284178dd99e6a2cd2203c2c43d06ecd7243c2de0b3589101e10e020b35c90f026
  | 7, 4 => 0xa1360bc6680f3d1a1059b04879e833609101e16f420ae589101e782cd2a43c7043d08280f1b2421c05182cd21e0ad059a03c6c4057a1052203c480bd19b059a44079e8c166c52203ce02b518290f12666952203c2c43d08f0501e3649e8334e9101e16f4a8c166b921e7
  | 7, 5 => 0x1468417abcf35082cd6a43c71e3c14880f1210f059a44280f057a3420b5669103d087052203c49e8c16680f1b10f4684166b521e787059a440782bd082cd8243c71e8416ecd71e36f42741669101e7a3427415e90f3d182cd2203c05eb41669101e0af420b35e80f1b7
  | 7, 6 => 0x82cd2203c202380a0cd21e1609ab5082f19a03ce028d06678d8b6015a8c15e90f34166bd2203c21e841669101e00e0284178ccf1c601460bc66b8f35066b921e382de8c382cd2203ce028d082f199e60141e3340785b51a0cd7243c2de8d08280f1b24f460b566b92207
  | 7, 7 => 0xa1220b34878e3d082f57a44079c05082ddab348d420b34878e177ad468416678dbd1829101e2421c05182bd7243cd420b34880f187a9420b34880f3d1a0cd7a43c2de8334880f1716f420bc6acd2207014199e386c5b51a1260b34879eb4178cd7203ce0282f4880f0b6
  | 7, 8 => 0xa3420b35c78db80a3420b66691a841669101e34f419ae4078d8b7a12a0af4880f3c1669101e101dc033487858806d420b34880f157a12a0b3487813d1a1057a43c55e951a0cd21e16f5a8416678e1b7a1320b34880f3d08d059a44079eb5082bd2203cf059a74880f087
  | 7, 9 => 0x1420af4078db00a090f1c242d805082ccf1b04d059ad4880f08795059a43c201b80a34121e242d805082cd22020c019a43c70588682cd824407843d082cd5a44079e84166b8f1c36f052a44078908701459a43c2c435082cd7243c09c05682dd9a43cd4a8334878e0b7
  | 7, 10 => 0x95059a43c7043b35c9101e1621e1c16690f1c10f420bc6ecd21e7a3427416690f3d082b93a44079eb51a10521e24f426c16acd2207a3420b35e78dbd078e19ae4079e8416680f1b2ef5a0b34878e08766910a03c2c4380a3360b34879805182cd8a43cd465416690f087
  | 7, 11 => 0x1460b33c6c43006680f1b1621a843669101e02f4a8415e9101e7a10a0b34880f380a3059a43c05a8416690f1c0ae028d082f599e6a12a0a43c70938082ccf1b100da0b35c90f1c10f5a8414878e127a105baf5c90f38082f19a03c21a8d0950521e24f419a440785857
  | 7, 12 => 0xad059a03c6c4380a10521e24098051a104f1b24d460b35e90f087a2cd72440785b80a105ab3487180504078d9216c028c16acd7246010599e386c435082cd2203c65c0415e9101e10d420b35c90f0e7a105b335e91038082cd21e10098051a105ab348c02835669100b6
  | 7, 13 => 0xa0f19ae40785bc786cd2203c21eb508280f1b24f059a44078406782cd0a03c6c43c166b92203c05eb416acd72440f424414880f127a4cd2203c2c43d09505ab34881c051a0bd21e16c028c382cd21e687059a03c6c43c166911203c21c0508278e1b24d5a8416acd2207
  | 7, 14 => 0x9101e242c4341669101f3c21e9508290f1c24f4684a82bd21e7a3059a44078bbd1a1059a43c55c041487890806d420bc66b8f1c7a3420bd5e90f3d2a3420a43c49c050829101e2ad4a824407890b7a1059a03c6c2bd282cd21e3821e84d82dd9a43cf059ae4078d887
  | 7, 15 => 0xa0cd21e16201b80a0cd2203c29ab414880f1210f5a841649101e7a0a92203c485bd182cd7203c6dc0414878e1210c028376690f0b6a3420af5c90f3d182f19ae4879e8417acd7a03ce028416acd01b6a1160b34078dbb3549101e1621c0518290f1210d5a8c16680f1b7
  | 7, 16 => 0xad460b36290f38082d59a44021a833509101e16f419a43c705887ad05bb35c90f3d09505bb34879e95082d59a440f5a0b35e9101e7a3419a43c2c43c1488501e2421eb5082dd9a43cf420bc6ecd01e701468415e78db509f059a44079e5414880f1210f0e0a440789087
  | 7, 17 => 0xa1360b34878e380a105bb33c6da84166c521e38f466c166b921e7a3420b666bd23d082d59aa4881e8c1669101e0ae028416cbd2206a3426c16690f3d08b052203c49e8d082cd8a43cf423c178cd01e7010501e36484356a3052203c49e841669101e08f420b35c910107
  | 7, 18 => 0x1420b33c70d887a0d59ae48805bd082bd2203c21e95082dd9a43cf420b3529101e701459ae48785b5082cd21e3805e8d082ccf1b10f419a03c6c5887a5052203c4843d082ccf1b100de841669101e0ee028c15e90f086
  | 8, 0 => 0x28416690f026a12a0b35c9101e800028d082ccf1b6a11e0b34880f08800028334078d8b6ad420b35c9101e8b15a841669101e801420b35c90f1c7000284178cd01e6014684166b921e701425416690f1c701419ae4880f0b7015a8416690f1c7014684a82cd21e7015a8d082cd21e701420b35a9101e7
  | 8, 1 => 0xa3420b34880f088ad4a841669101e800028c16690f08600019a440785886014a8416690f1c701420b35c80f1b700020b348784036014a8d082cd21e7014a8334880f0b7a1059a440784058015a8416680f1b70142441669101e7014684166bd21e701420b34880f17700028416678e1b600028415e9101e6
  | 8, 2 => 0xa1059ae549101e801420b34880f05701425414880f127ad420b3549101e801059ae4880f087015a8414880f12701059a44280f087012a0b34880f087010e0b34880f08700028414878e126a5420b35c9101e8015a0b34880f08701419aa4880f0b700028d08290f1260002824407890b600020b34878e086
  | 8, 3 => 0xa105bb35c9101e801420b34878403701420aa4880f12700028416ecd21e601059aa4880f08700020a440789086014a8414880f12701420bc66b901e7014a0b34880f08700028d082bd21e601460b35c9101e700028414078d92600028416acd220601422c1669101e700020b34078d886015a8c1669101e7
  | 8, 4 => 0x1420b34078d887ad46841669101e801420b34880f0170002b5182cd21e601423c16680f1b701468334880f0b701420b3589101e701426c1669101e701420b3629101e7a12a0b34880f088a11e0b35c9101e8ad420b34880f08801420b3509101e701420b34878e08701468416690f08701419a440785887
  | 8, 5 => 0xa105e335c9101e8a1059aa4880f08801420a440789087af5a841669101e801059a44078405701423c14880f12701468416680f1b7011e0b34880f087a5420b34880f088015a0b35c9101e701421c1669101e7a5423c1669101e8a3420b35c9101e801420b566b9220700028c166b921e6a342541669101e8
  | 8, 6 => 0xad420b34880f01800028334878e0b601420b3609101e7a1360b35c9101e800028d06690f0b6ad420b3629101e801059a54880f08701420b34e9101e701468414880f12701460b34880f08701420b766b921e701420b35e9101e7a546841669101e8
  | 9, 0 => 0x284166a92203ce028414880f12601059a440784352a1059a44079c05082cd01e36d420b35c9101e7a12a0b34880f3d6a1059a44079c05082cd21e38c028d082cd21e601419a440785b51a1059a44079e841669101e10f423c1669101e7
  | 10, 0 => 0x2841669101e6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x550055115511550033003333333333000f000f0f0f0f0f000f000f030f030f0000ffff0000ffff0000ffff0000f0f0000000ff0000ffff00000000ffffffff00000000fffff0f000000000ffffcccc00000000ff00ff0000000000fcfcfcfc00000000cccccccc0000000033333333000000000000ffff000000000000ff00
  | 1 => 0xcc00cc00ff00ff00aaaaaaaaaaaaaaaa555555555555555533333333333333330f0f0f0f0f0f0f0f03ff03ff03ff03ff00ff33ff00ff33ff00ff0fff00ff0fff00ff00ffffffffff00ff00ffcccccccc00ff00ff33ff33ff00ff00ff0fff0fff00ff00ff00ffffff00ff00ff00ff00ff00f000f030f030f00055005555555555
  | 2 => 0xff00ff00cc00cc00ff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff000000ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfc0000fcfcfcfc00000000fc00fc00fc00fc00fafafafafafafafaf0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f00000f0f00000f000f000ff00ff00ccccccccffffffffcccccccccccccccc
  | 3 => 0xfffafffafafafafafffafffaeeeaeeeafff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0fff0ccc0ccc0fff0fff000000000fff00000fcf00000fff00000f0f00000ffccffccccccccccffaaffaaeeaaeeaaffaaffaaaaaaaaaaffaaffaa00000000ff00ff00ff00ff00ff00ff00ff00cc00ff00ff00ff000000ff00ff00f000f000
  | 4 => 0xffffff00fffff000ffffff00ffffcc00ffffff00ffff0000fffffcfcffff0000fffffc00fffffc00fffff0f0fffff0f0fffff0f0ccccc0c0fffff0f000000000ffffccccffffccccffffccccf0f0c0c0ffffcccc00000000ffff00ffffffccccffff0000ffffffffffff0000ffffff00ffff0000ffff0000fffafffafefafefa
  | 5 => 0xfffffffffffff0f0ffffffffffffccccffffffffffff0000ffffffffff00f000ffffffffff00cc00fffffffffc00fc00fffffffff0f0f0f0ffffffffccccccccffffffff00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7ffefefffffffbfef0000000fb6effff6fbee6fafbe731ee70000000d32e2deb53eefbcfdfd9fffbd8800820fe4dd7de53eefacfdfd9fbfad0000000fa4cd7de3fd3ffbcf4ff36d7fc0000a8e7f3ea6b2d11743ca02e32162400008863b2aa233fd3ffbcf4ff36d7fc0000a8e7f3ea6b7edf8ff17ff74cedfe8488b89dff68f96c1d04712b26482c2684889819be28b1504d09410f104c298e8488b81cdd4090608181c0302104812e8488b895b508083c510d3124364c05ae8488b80df368311041090104104c018e8488b80cd140106e9e86f07be700ec70000000912e28e93ed38fb074f704c5fc0000a885f3686920818180302104812c0000a885b10808
  | 1 => 0xe08181c0302104812f9db8f895b5080800000000000004000baf1bab04800000fffffffffffffbfff450e454fb7fffff6fbee6fafbe731ee70624707d32e2debd3eefbcfdfd9fffbd8a81a65fe4dd7de5ffefeffdfdffbfed0200205fa4ef7ff3ffefebffffffbfef0000000eb6affff1ffeffbfdfdfffffd8000020ee4bf7ff7ffffffffffffffffe8488b8ffffffff1161790f8418ff138e8488b86ed1d7167ffefefffffffbfef0000000fb6effff5ffeffffdfdfffffd8800820fe4ff7ff3fffffbffffffffffc0000a8effbffff1f7e7e3fcfdefb7ed00000006a4af7f72c1004302026000420000000012228217ffffffffffffbfff4008010fb7fffff
  | 2 => 0x80010100000004010fffffff049100008000000000000000017b774700000000e00100402020000027ffffdf11b40800c0010140000004010fffffff14950000e08181c0302104812fffffff95b50808bc511d35243ece15afdffdfa2df3fa35800010050008ca1003dffd52280092148000100400088210015b754220009204a0010100202004012fdffdfa05b108002c110430202604042fffffbb05b228217edf8ff17ff74cedffd7edba9dff68f92c110430202600042757e59a01b2282100000000000000000357e51200000000608181c0302104812fd7edba95b50808fedf9ff57fffcefdff9db8f8bdfffafd904119050418ce118f9db8f82cd1d214
  | 3 => 0xac110430202604042fffffff05b2282180010100000004010fffffff04910000ac110530202604052fffffff05b32821ac11043020260004277ff7df01b2282180010100000004010fffffff049100008000000000000000017b774700000000800000000000000003ffff57000000008000000000000000037ff75700000000904119050418ce118fffffff2cd1d21480010100000004010fffffff0491000080000000000004000bff7fef048000008000000000000000017b774700000000e08181c0302104812fffffff95b50808c0010140000004010fffffff14950000c00000400000000003ffff5710040000a001000020200000277ff7df01b00800
  | 4 => 0xe02d00432b20c92827ffffdf19bc1d94c02d01430b00cd290fffffff1c9d1594c02c00430b00c92803ffff57180c1594c02c10470b08cb3803ffff57380c9794e02d01432b20cd292fffffff1dbd1d94ec3d04732b26c92c27ffffdf19be3db5802100030000c90007ffffdf089015148020000200008100017b774700001504d06d19470f18cf398fffffff3cddd7948021100600088310077ff7df209097048020100600088310017b774720009704d16d794f8f18ff3b8fffffff7eddd796feff8ff37ff7cdedffffffff9dff7dfde0ad81c33b21cda92fffffff9dbd1d9cc02c00430b00c92803ffff57180c1594ac110530202604052fffffff05b32821
  | 5 => 0xed3d747fab2efb3e27ffffdf7bbebfb7d16d794f8f18ff3b8fffffff7eddd796c12c704f8b08fb3a03ffff577a0c9796e121704ea028b31227ffffdf73b49f06c121714e8008b7130fffffff76959706a121710ea028b7132fffffff67b19f06ad31743ea02eb316277ff7df63b2bf279161790f8418ff138fffffff6ed1d7168120700e8008b312017b774762009706
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa4688028c852081c4440a410580acc25251a8050db8601e270c6862bd22e2dc1100602031288102298801a21a24411d0100602031288102298801a21a24411d05b817f9c24f536c55d3841ece7f3e26a5b817d9c24f536c5453841cc67b3e22a19001a1800d410c45c0000a8e262e060285e8a70534240c8be848eba986c68f1285e8870534240c8a6848e9a182c68b1285e8a6053424008ae848e92184c48b100088050120200803084862a90240800285c8a70414240c8ae048c9a1868683108440a20004040088e00089008404030201a8050530200c03084862a902c28c108000a10004000c01c0000a88060606000000010000000801000002880200000
  | 1 => 0x9a1d416220681319c866a94b50a0019975b57338cd5e2bbaf1baba6e431d0e668a4a8cc732a1d4450e454591bce2f679ac450fb8721e270e6c72fd32e2dcb528663871688102298a81a65a64513dafff65a2bdbdcd97edee33ab5ea4ef5fffff65e3be9ddf9fede6379bdeb6af5fffff67bafcddcd97ede6b38f5ee4bf7ffbd7e9a7bdbded9fefec7bebbfa6efdf59d641a2b88dcd93ece4338916a42d534bd7e9a7bdbded9fefec7bebbfa6efdf5bd761a2bdbdcd97edec33ab1ea4ef5f5bd761a3bc9dcd9fede4338b9ea6af5f5bd761a2bc9dcd97ece4338916a4af5f5ad789878c956c9dc6647a49a582aec25a4688028c852081c4440a410580acc25
  | 2 => 0x4281658424212601013841440591020a4281658424212601013841440591020a00098450322326812194c70a11b408000009a1c416220601219c864214950a0000088050120200803084862a90240800bd7dbfffed7fffddef5ffdda7dfbfe35b57db5efed3fff1de35ffd527d9b9e159521358fac3dbf15415b7140659396040009a5d424232681211cc54a15b10a00bdffdf7ffbffffffffffffbbfffefdf5ad7f9e78fb77efddffd7efbad9feecf5ad799c78e977efdd6757e59a59baec25a4788060c902c9182247a41218080c0500098450322326813194c72a91b40800b87fbbff577adeddbf9dbefabcfdfaf598653baf0478de1d8f1938d02cd1d234
  | 3 => 0xffffffffffffffffffffffffffffffffdff77fffbffdffffffff7bffeff7f7feeff9fdfced77efdd677fe5de5dbbee2feff9fdfced77efdd677fe5de5dbbee2fcfe17dacac75ef1d477b61d44d93c62ec7a1758cac35af15417b61444593860ea4788060c902c9182247a41218080c05a4788060c902c9182247a41218080c05dae57faf2479fe1d8f3979d42dd1d23e5b977fd737adf7e3bbbf5befa7f533da5b977fd737adf7e3bbbf5befa7f533da5381758724adb723013b51452791130a4289e5d43623268131bcc76e95b50a0a4289e5c43623260121bcc74615950a0a4289e5c43623260121bcc74615950a0a4289e5d424232681213cc54e15b10a0a
  | 4 => 0xe6ffe5f7ff2befbba3ffff5f1dbd1f9fe6ffe5e7ff2bef3ba3ffff571d9d1f9fe6ffe5e7ff2bef3ba3ffff571d9d1f9fb57fb5efff3fff3fe3dfff537d9f9f95a47fa5f7ff2befbba3dfff5b1dbd1f95ad7f9c7bfb7fefffe7d7ff9b59befdb58d651c2ba87def3fc75379914992d5348521140ba83daf374153710141929504bc7fbbefdf7adf3fafdfbed33cdddfb5bc79b9efcd7adf3f275fb4d33c99df259421318f8c389f37015b304124919704bd7e9a6bdbded93eeec7be937a4eddb5ac7e8a73db4ac9fabec7bebb986c7df5a47e8073db0ac9bab2c7be3b982c1d95a47e8063db0ac93aa2c7be13180c1d95ffffffffffffffffffffffffffffffff
  | 5 => 0xfffffdffffffffffe7ffffdf7fbfffbfffffffefffffff3fefffffd77fdfdfbff7fff5efffbfff3fe3ffff577f9f9f9fd7a9f5dfbebfbfb761fff74f77b79f0ed7a9f5cfbebfbf3761fff74777979f0ed7a9f5dfacbfbfb7617ff54f77b39f0efff9fdffedffffff677ff5df7fbbff2fdfe57fafacfdff3fcf7b79d56fd3d73ed7a1758facbdbf37417b71456793970e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308080000018400000000a200000000210200000010800000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x688000000028420000001420e000000a1060000005082800000284100000014206000000a101000000508000000024410000000c2100000006107000000308300000018414000000c2080000006103
  | 2 => 0x908180000048408000002420200000121000000008883800000444080000022200000000e108000000708380000038418000001c20a000000e104000000708180000038408000001c202000000e100
  | 3 => 0x26881800001344000000098210000004c10100000248840000012441c0000092208000004910100000240828000012040c000002c2020000012108000000908380000048418000002420a0000012104
  | 4 => 0x460818000023040400000aa202000005410100000288840000014441c00000a220c000005110500000288818000014440400000a2200000005010800000280828000014040c000009a20e000004d105
  | 5 => 0x680828000034040c00001a02020000095101000004a08080000244420000012220e00000911010000048084000002404140000120208000009010300000480800000023441c0000118210000008c105
  | 6 => 0xc0710180006038804000301440a000180a2030000c0110000000454404000022820200000d5101000006a0808000034441c00001a220a00000d110400000688818000034440400001a220000000d0108
  | 7 => 0x14069000000a018820000500c40e000280620100014031000000a014800000500440000018902050000c4810180006058804000302441000018122050000c0910180006048804000301c410000180e205
  | 8 => 0x1c031000000e0148000007004400000340620000014689000000a14481400050a2400000284d200000140b1008000a048820000502440a000281220100014089000000a038820000501c406000280e201
  | 9 => 0x22071038001102881c000880c40e00044062000001c481028000e24080c000712040000038512050001c289000000e12481c000702440a00038112000001c051038000e02881400070144000003806207
  | 10 => 0x240710180012038804000901c400000480d20000024051038001202880c00090144000004806207000240310000012014800000900440000044d1200000224810000011144800000889a4000004412207
  | 11 => 0x2a481028001524080c000a92040000054512070002a2490200015048800000a02440000048d120000024481018001224080000090a2400000484d200000242490380012044800000901c410000480e207
  | 12 => 0x326a10080016354804000b1a240000058912070002c481028001624080c000b12040000058512080002c2890380016144814000b09240e00058122010002c0890380016044800000b01c40200054d0208
  | 13 => 0xaa0510080054048820002a02440e0015012205000a26810400051048820002882440e0014412205000a20890380051038820002881c40e001440a208000a2051038005100880000268044000006855201
  | 14 => 0xb26a10080059340804002c928402001648c201000b20b10080058058804002aa2a40200154d4201000aa6810400055240814002a9204060015490200000aa0b10080055048804002a824400001540e201
  | 15 => 0x1282690000094048814004a024400002501120000128069000009401480000488a240e002441220700122089038009103881c004880c40e0024051205001200310000090008800002ca2a4020016514201
  | 16 => 0x1328a10080099350804004c9a04020026455201001322a10080099130804004c82c40200260162010012a681040009514481c004a82240e00250d1203001286890000094144814004a0a24060025051200
  | 17 => 0x1b02a900800d8058804006a9204000035412205001aa09102000d5048800006a12240e0035051208001a828902800d124080c00689204000034451207001a228902800d101880000688044000026515201
  | 18 => 0x2322a90080119150804008c8984020046416201002304a90080118058804008a9a840200454d02010022a031038011501481c008a09a400004500e205002280690000114014800006c82c4020036115201
  | 19 => 0x2b2681008015924080400ac9184020056450201002b2261008015912480400ac8904020056412201002b2071008015901880400ac1a24020056012201002b00710080119350804008c928402004648c201
  | 20 => 0xd1282898286894044c0034480226001a044d13000d0224818006811038c0034088146001a044063000c9282898286490344c003248024600192400e3000c9200318006012038c0030090146001804806300
  | 21 => 0x2c9280898016490048c00b248022600592400e3002c92001180078d8154c043c4c9a86021e164d43010f0aa8a98087855350c043c2a8246021e1540e3010f0aa05180874d8154c043a6a0aa6021a34411300
  | 22 => 0x4c0224818026011048c01300881c60098044063002eab04898097514038c04ba8a0146025d351153012e9a80b180974d4048c04ba6a0146025d250123012e9280718097016048c04b80b01c6025c0580a301
  | 23 => 0x6c82428982b6412044c013a6c0aa6029d350553014e9a80b180a74d4048c053a6a00c6029d130163014e89809180a7419350c05306882260098144d13054c0a209182a6051038c15300902260098044d1300
  | 24 => 0xac01c28980474d4154c063a2c02c6031d068953018e82c2a980b7159124c05b88c8aa602dc454553016e0b28a980b7055454c05b82a9a8602dc154163016e0aa09180b7055028c05b80b0aa602d924011300
  | 25 => 0x6740a350c073a031a86039d008d4301ce0aa07180d74d0154c06ba2801c6035d1400a301ae81c2a980d7406048c06ba0301c6035d0180a301ae1a22a980d7012154c06b24809060b5804802300
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 89 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 89 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 89 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 89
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
  | 5 => 4
  | 6 => 660
  | 7 => 1966
  | 8 => 616
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe1dde80facc0216e236315f8079fecda
  | 6, 0 => 0x1c57c8811c4cec3a1c2754341b76a7e51b10566f1ae554351a8dd43d1a32c2e919b6608e19068c9d183f7ecb181f689517bacd3a17563cab174dd28f16c63d0316a0ecb815abc0cb1585a320157a80c5153c883b150f29a3141054d311fcc6d611bde77411a5e1e310f9cc1210d1afae10cf5213108d2ef00ff5ac130fd2e9210f92340d0e20b8450dd3723d0d6ce70f0cc753440c80f9af0b4087c10af00f600993a18d0934577308b152a0087a6c7108620bbc07f2884f07b4736e0796b5910790ad280782d06f070ab70105eabb9705d44883051ee94a0514724e04208ab203ec764f035314e4025d0df7024d12a7024b67a901dbafc90180201b007417c4
  | 6, 1 => 0x33e517af33bc87ec337c96d133557e6f33360001331ee93b330864a332cd5da1329cfc89326227b9321338b631a45f3230c6bd842fcc9d952f72e5502f5de1ce2f581e4f2f1282c32f0a93332daaeabe2da2fb2e2d6143fd2bf9abf82bafd64d2b540da42b3796cc2ae4bfa52ab5a91d29775cb42906f4f1288899a12866bf56280fc4af27fa85212746198527070e9f26b57d42267a9ba325c1df712547778f249c1c5f235be35d233d8ff7232b404122856090225169bb22232f2421f40ce021b95e7f2195a08c219034a320fee0f320c3fe2c203fc5851fc9e7a71fb0353e1fa04fcb1f7b56401e794b881e1b69341da77be51d658a591cde3fea1c64fc6d
  | 6, 2 => 0x4c0f2eef4bd6bedc4b5fbc0e4b1963444ada186e4aca5ed64a9efc324a8ac6af4a5db6134a428298498178424946e1cf488a1366485e7ee1482bd3f2482269b6466d62d345ffdd2745bf172e459be4e1454f6dd0448de0e943cfd022430d1c4f424a07f24236a39b41f1429f41826078405732c14017f6883fdc736a3f6218243e4bc0b23e28af7c3daf4c6c3d3b17643d33f2403cc117773c7a66a73c307b343c27248e3c1244713bff0ac13bcc4b8e39e5c89039e1fd7539b72f1539a0ce8f393d67f93925fe3a385bc8f3385872e83800e58537f139a437616662375e467c372a3b3336dd935d36252ae83573be3b35038bc634bd92e334b9a36934b1b3d9
  | 6, 3 => 0x6273c54d626e7743625ac888620f1aad61f214e86134ff0561335c80610824bd60c081b7602fe574602912a9601015e45fa0971d5f9639075f9189905eea4c615e46b5315de532d05de3b6965da038cf5d8ce6605d77f8b95d5189445d3cd2395cbded135c3070b65bf99e595beffc1d5a7232805a2f716f59ea5b0659dd0ab8594e50d35902f60658bcfd23589f948b5853d1b1583275a1579aee765737fc865668f7e3561dde88558acbc4557caeaa55585a135542fa1754990dc153f0b9cc53d67bbd535077825343155d51f3cdd051a2656e5146bd0e4ff027c84fa312c34ef975de4ec7d0d54e5bb3a94e336cfb4dc98a5c4dc1c48f4dafd5de4d69dcfb
  | 6, 4 => 0x7ccff87e7c8807717b2e78567b0b9b2e7b08bd4d7a9ec78b7a98c0657a29f2177a2269da7a0824227942645779361f5879112d837898ee327898780178571d797811addb77bd717e77b17c837778777d776652ab7728565c7608af6475ef8871756a459874b53c4b7289d0a071c12ecf718b03cf717eb9db7111395a7098e5e8707924f170222a4a6f81cddf6f220afa6f21fecd6ec9c9166d8858806cae81fa6c29df286b8293ac6b7aa41c6a85af1c69d154e669904ec968d663c7688e72ba6843b7b0682c973d66dbbd936643c016662577e465e76d9d6524191e64a55eff6444825964123754640d4af9635ef8e3635e23ba631f207d629f6495629c970a
  | 6, 5 => 0x9270b6af9254e83391db2e5091d70e2d91bb76c390fed04890a58c588ffe288c8efab1808ec7325c8dfd97388df50dbf8dacc7d18d3065768d0597c18c99d6f68c95ff338c4cdb8f8c4a87da8c46b2778c340daa8c30d7448b9a44b08b8de4ab8a83fe4c89a7c9a9898571cb8923835e88760529886dd7ec87fd90fe875d8dfa86a3673486130ed28606525e85f3240a85f1892b85406346853bcf2f85078efd848b8c058442e0cf83be3dfd8396c01c821ffd13818ccd698171fc4981684513810f3ec380d37544804c20187ff908997fc0f6127f740faf7f50bc447f46c20c7edd3ffe7ec21f3a7e99b0557e400ed87e0c33f87def9f767d4ae2eb7cf4bc05
  | 6, 6 => 0xaee12213aecbdfe5ae13d720adf9d338adf73ae4ad84dc0bace79bbeac420587abd8c14bab68e7a7aaff46a0aadb6b4aaa862ae8aa6d2e23aa4bc879aa471a3caa11ae88a94764a0a8d49670a87c3ebda8424b0fa7e64a35a779bcb0a7368cd4a6de5954a629f7c2a592e3c7a48dabe0a3b7432aa3462c4ca2fa9099a284981ba2403303a2185d21a20b9e38a1fecfe0a1ef7053a12f63fea0d7918aa0cf62be9f908db09f7213269dbb7f4d9cd4c21b9ca334b99c666ad89b9ebc2a9b898b259b1e27999a20ab539a0819a499f2e120998f7a8a9958866898d6062e976f6102971bcee996da3670959d340c950fa5749421948a93a4b7de939cf2119391693f
  | 6, 7 => 0xc4d6fbcac4b191e0c43bb4b5c3180c34c2ff0f6fc2ab2600c26334f3c234cf75c21a89bdc1d945ecc0d42c5bc06806d6bfe2b8f1bfc3e21ebfb9dd08bf78b846beff635cbee8c2e8beca64f4be816852bd7f5e78bd730e22bd2632ffbd1e6afabd0c83afbd029c7ebcd5706ebbfb02b8bbe3dce6ba0772bfb9c94a2eb86bfc65b838004fb728ff95b6c5bc6ab654a91db5da9890b5a63041b571e57cb5285203b507f58bb4eb2052b4a387b6b4774670b46ae2bcb4458a1bb3b54960b36ec320b30a1237b25fd738b2203018b1428448b0a0d855b061798eb0461cb7b03377eab0304184aff3d0caafb13b59af81315daf6c17bcaf39efb7aefc8e8baefa204d
  | 6, 8 => 0xda47bfa7d9827091d9502fd0d927bc43d875b303d862dd3cd7b7820cd79382f9d7302f56d72fe15bd70d171bd7097c77d6eb33ead65ac1f5d595164ad5910ca2d57d5eead56ccf68d54709f0d51f008ad4cbda4fd4579567d3db330cd3809b9dd2443b13d210f858d20c04c6d1feabb5d1cf940cd169122dd13d2ccfd10f63f0d1085540d0d5e38fd0bf8075d037e335cf732e2ecf4a242aced2a2fbceb3d768ce1dc8c9cdaeeba2cd888ca4cd579a6fccd400b0cc6924c4caf6822cca8253abca1e5b65c9c1127cc99fc5e1c932b9a1c8c3f116c81312a9c7c0de53c7ba1402c7b079c9c6696f22c5c10ca2c5adbe06c593066cc55415dbc50a456dc50721a0
  | 6, 9 => 0xf6cc9f4ef643a553f5a75c21f534e0c2f4e4ba80f4a3ee4ef46ec6c7f34e684ff3397ec0f3335c35f3181916f2fffaf1f2f600f9f22d40e1f1bfa95ef1b3eecdf18638e0f117236df0e1bb25f04f57edf0460d4def8c224bef4be0e1eef0beefed58da4bed012e3decd3aa16eca3d099ec1888b8ec127ce9eb1e8836eaccb049ea52989eea39974ee9f8f90ae9d7845ce9bc24cae95e0499e7cc420ae7411d81e6ac3f5ee6919131e56f8556e5258fa3e48da182e43cb188e4150424e3f9fccde3d7e4b0e3bdf79ee3747e1ae367d7ffe2d25a0ae0db269ee05890dedfa68eb3df2e3484defa86dbdea317a7dd4dbb0add220b0fdaac6b09da84a5ebda5eefa4
  | 6, 10 => 0xff922e44fed023e2fe9ecb5efe4729e7fe1f1dabfdf4a2a0fcff76b3fcf0218cfcb9b911fcb7fb28fcb5ed51fc7d4857fb4e554cfa686801fa5d20faf92818bff84d81faf7f8dab0f7ecefb3f6f71365
  | 7, 0 => 0x73325e0071ebcc60716f6f9070bfb8c070b6e2706d1977a06d133fa0694c235068d4b13068904b30674bcee0672c3e8065b88aa06145943060a10d405e90d4b05d05fe505ceed1b05b2eac505ab6a770564b3810533fba604fa6d9d04d064d104c05c3504bfe65604715e16046cf47e0458ae07043da64a041f91400405c08203edab4903e788be03ad58cf038de4b50331cac6031a00dd02d5dfec02c6d815028c367e0281da5002463e470224608e02010abc01dfe0b301d838ff01d374cb01779c2001738e5f0171e66501608235015f401001387c5e00fd20bf00fbd79500eda18f00cba34200bcc8890025265100242408001c45a10010041b000bca1f
  | 7, 1 => 0xdaeef0b0da44e150d94b5af0d6d9bc60d4180e80d37803a0cfdf2310cf8593e0cd3e9650c8fcf4b0c3025590c06f69a0bf1fbec0bd00f4f0bb0af530b9db11b0b87a54f0b70e1e80b45d6cd0b2284d00b1c948a0af1588d0ae6da5a0ae3c6190a5db90d0a5222730a49c2db0a38ebc80a27e5220a200d4a0a05c5b709dc454809dbbd9309c7651609baeccb09a5801e099d2906097f4255095537f9094ba77a093db680092ddc6a08e7c17a08d2a61808cdc9ff08c04d1d08b89cc7089fa002089abde50895d519088669570883b66b086df8bb086368ae08392f7f0835910108028ac807cb813407c6446507c320af07983db60779d67f07609fd4075ae8f2
  | 7, 2 => 0x13fe972313fda56313f5033113bcd6f2138b29e31357233a134f2a241346fd9c1345c7c5133bd65513321f3112ed65f812ea5eee12a7643d1288b0461231c29f122fef11122391de11ea7c1011bfe70711a0ad9a1194d57e11848b151182c6e91158bc8d112ec5f511203461110b185b1105c7e311001ab9109959ad108eae30108dfb00108d2ef0108cbea210873aff1082e40b10494ce7103915951037e837101cf3100fe704c20fe2f5fd0fd8b3870fcf05c80fcc143d0fb89c5c0f9f8c4e0f52f7e70f4449ac0f27162b0f250b2c0f1b3b410ed4fd100ed34a340ebd9f7e0e982c810e61175a0e5a0b6a0e41de8b0e3c2cda0dfb61f70dee402b0de05025
  | 7, 3 => 0x1b5aa7ce1b2105b51b1ebd361adb9ef91ac5e03d1a8dde0a1a84200c1a5d572719dc4f5a19d6e254199c3a3c19880fa9198257a319729319196c97d4195e48381957081119324a891923b8f518f4e10a18e7236d18af3bbd189d1d0f18917f94186b8f5c184e84e3182077a418086f5217fc1a5217ebe64817bee38a17bc20f017a485a017919cb6176707ad175958f61747ce401714a0de16ed55ce16ec8eb016ea9a9e16ddbd6216c4ecbb16b0e238169c70c9168319a41682538b166f10fc1656f99b1635ced6161b607615c5698315c4d11b1585a320156f272215653d6815613a26154ed0c314fbddd214a0a2d814a05e61149a4ea114352eb41407416d
  | 7, 4 => 0x26931444268d434326716826265fed5426367a2f2603b46425fc1e2725db4023259918d0257d279f254920962543845224c4815c24bc32c9246a0b8a2418c6f523efb985237089de2363757d231e048e22f448cd22cf125622c964d122b0f35f22971076220099e721701c6821677a512161cccc2130611f21294b6a20b6d828208715aa206d00e32051b98a204cfb9c1ff8840e1fd606f91fc1b3651f8c1fd71f72fc451ef2cb461ee0c4a71ecabe321ec8cee61ec8b1a91ec8714f1eb1f0a11e85d81f1e794b881e4898df1dd9276e1d828b091d6c2c081d64beba1d3526381d1a31a91cb356241c9476741c6686f61c54452b1c0377111c02e4e51bf4b44a
  | 7, 5 => 0x2f68874c2f5de1ce2f3d7c162f33f4072eff80e52e80ed852e718fa02e56b2672e11824d2dea309e2dd5e4112dba570b2d7eac952d4ca52a2d1f7e8e2d1f3c4a2d1928f62d0b08af2cc710002cbfb75d2cb4ce412ca863242ca409f32c8cd9122c8637172c60eef42c0e8b722bdf030a2bb9bea22b8962062b6d142c2b3290202b235cdf2b18b8892b08aee72ae6ef722ae357092ae3339f2ad101ba2a8f35402a71ab6e2a71985b2a6a8d172a5f79ad29ff93fd29bfe79b29b4905c29775cb4297400f8293c0fd52930a75b292d555f28e07b2128cabbae289b69732870857727cb5be627bf8f0327a28a2927a1a7cf27872db9273ddf8926d06c1026b60929
  | 7, 6 => 0x389bf4763889bf7238837826387cf532382d8f7737ebb09537c6110237bb3b2837789a8837616662374100aa36dc8e8d3675237c36252ae83620a03035dd39db35db239335d968a535d192ad35ccf2f835bf514735ac22d835823129357bd993353f36783532e67c3522c0de350939373502d30834d5996d34c730bd34b3dda734824e4b346473883457b94233b8069c3379d36b337098c03334948a3326806b32e6db9d32d5d48c32c69f343247800a3244612c31f3ad7631eb022d31bc2f0c316e3c8731411d09312efe5b3123b9bd31223ba5311656bb30c2219f307c574130776917306461c7302a0ae32ff39f242faa7f832fa60ebd2f9ebac62f7c7bea
  | 7, 7 => 0x4312d49642f9159c42e11d4e42daa43542c7653f42c47c1f42b870d04266f78e4222f01b41c3487d4197cdb140fbfef940d19f5740b7d67f406fb390403aa2ec4015e0404004f4e33fb809763f9fabee3f6e06483f4ed1d33f36e8fe3ef2c9303e9595b03e9101993e24e9a83e2424c43e066e433de0be6f3d9964873d9813393d71fd593d5db2783d4d45463cb7623b3ca233863c83af333c7bdb083c7bcf753c6d2fe13c4e61e53c026b2a3bfbc27a3bbb8b303b96b56b3b6671ed3b62a3043b2de04f3b2a7eb13b22fa393b1437703b066a773aea685e3add98ba3a78ee1a3a6372fa3a36633939e3740a39bb217a39b3d94b3977cb6c3914fdaa390d0b54
  | 7, 8 => 0x4b3060ba4b2026574aee95694ada47614ac7ada64ab175a44aacdde34aac3dc34a97a0934a07ce474a058ddf4a04c69849f3dd0149f1948249c58c3f49b921ee499b5245498aeb904920125b490b118a4904d46948d046db489e7dbe488b4d574879a973486b9cc547de67bc478f3ebd478cd288473a6d92472d1a59471f505446da15bd46d9577146bf15114697f60b46367f27461f6c6f4619a1c545f22bed45eb319d45bd00e645a4de7d459ded53459be4e145894014458609ae4566e4914561370c4551c48f454998f4451526ee44e3171544e267b544841ad04474626d4470b4754460ada1444fe877443331984421a80f43ff470e43c11da543512912
  | 7, 9 => 0x52afc25752adb8d25271f78f525c7da452368d01522d31bc522b389852196f7252084b2c51db382a51d54e5151c02e4f51a7318a513f899f510f80e6510295ac50f4e59f50c4936c50909ff350816807506e87d65047ce89500d7a31500b214050039fe04fce10db4fcde3704fb750c94f978ff54f961a4d4f68bd364f6674a34f5a6fd74f47ef4c4f1775264ee5a50f4ee29ddf4e5a8cf94e2ff7f04e10be834def43ed4dc1c48f4db293554da74c4f4da171e74d77191c4d677ab94d61514e4d5cdc8e4d5504014d5415874d0cd3384ce69ba94cdb51174c190da94c1021324c0010e44bf51ad84ba16b6d4b6ac4ff4b5b75064b5a26174b592c874b448057
  | 7, 10 => 0x59b6abdd59adaf2659a3bc60597d1e7e597460c8590c42ef58e0007b58d6963f5896b7bc589549a6585bb282585754fb58558d36581536f85814ae2d58039e4a5789f01b578258d0574a3c075717228e56ff64a756fb2fd856f51c3656f3747f56dfe3a156d0051956cabf7a565e118d563a36375629f48555f8209255c913fe55c6fdfb55c4a3115593c9de5558f8b3555728c25548030155440dc2553eb09b551057cc550243ad54e0433154b57d03548cc5b55478803b54617bf954552b86542425a85414ab95540efd8e53dc75bd53c148d853b016b6539e2506538a83ae53857156537c49aa5375ddbd535d66b75359b3fb5356191252f219fd52bc8da3
  | 7, 11 => 0x6229c8da61c7627361b3740a6184f8b46144815f60d99d8460d6c19560cbf1bb60b06487609ba710607df4f7603fd0125ffef8e65fe54eea5fd075295fb61dce5f928da05f6459b65f3975ba5f13a1b05ef7b5895ee799845eb14dbb5e957f3f5e9121b85daf1a0e5d995c535d948fe85d4fb8a95d017f515ce623645ca598645c90af7e5c8e47155c8704475c85ed635c7c04cf5c4617e25c2041cd5bcd8fcd5bb9c0fe5b8e44f75b60eb4b5b56f5935b41bf9d5b3f96d95b2fa0ef5b1b4a615b11e29c5b04c5c45b0429155aef23a75adffc4a5aca5d735ab8a9c85aafba365a96d7c95a757c235a3e2e445a2cc3f45a0603555a04a8a159d8d2e559cb464e
  | 7, 12 => 0x69904ec9698f8f7769548d2468ff83c268f045ad68e6a22a68e057d568ddca6368d663c768cf764f68badc8d68adb53968963844688c5c726821124f67f8c41b67a621996793ee46677efbbb6767de4a675ebea56742a7d36725520566d20b1166c3e65f6673126166704cbc6658320f6641a9ce6640f86d662d81136625159d661b62656608fa686603f64966030dbe65d19414655c4e5a653c54e46539ae46652df3b5652273bc651ec6c064b7656c649434126491cba9648f7dd66468dff464499c766438425e6423c66164154a8063ad6c7e636342746343167162bc2e5c62b0a60762adb27b628c736e6262777d624a5f756245d479623567bb622d0e09
  | 7, 13 => 0x717b509b71707d10713fbafa711403f8710610ef70eecf3470e3dc6970cd5ae470be612170b8224f70831975704a6590700eb7ac6fec830e6fd9346f6fad33bb6f43ea976f2f67706eec8df16ec86ec46eac48236e9fdaee6e97e31f6e7d846d6e7696f56e73d1506e550da16e22d0096e1562e76e05b5cd6df1abd96df0fec26d7663b46d72199c6d15013e6d043ea96cca26066c6b07056c5f44a16c2c7f826c0ecbaf6bee9c076bd124bc6bcc8d236bad69396b9ca6a46b66c7086b3af8516b38a08c6af2ed266ad97ffd6ac5e7666ac4e77d6ac0491a6aab1d2a6a9e878f6a7bb2e16a4562686a38ec4f69f0d93569da458569cae70769c1909169bc6b26
  | 7, 14 => 0x7cde0bb17c9fbb307c9f7e7c7c94b3e67c85f1297c7575f87c34289a7bde17317b73cc8f7b6f6fc87b50240a7ab75b6b7a451b0379ef6f1079d94eb879d4dbf3798b6a5479717365795af5387924bd2478ebe05e78ae1181789e7b0c788c2ff5786dfc597860e639784354eb77dcf0d5779a8f9a77681d4d77496a09772640147711e68076f85dd676c4236e76bbf7e376883f0f765f42f57579e84874f8aee274e4177e74d9cfda74d9759b74a7de2074730a65743129e87412504373b111937381f9ba7371dd967365dee37322a3cc731b148272e50f4f72ba3b1172a64171727f3775722f623071fe46de71ebea7c71e9119171d3a02871c12ecf7191dec9
  | 7, 15 => 0x858462f4857e4e198574e5528529ebd2851ab28284b77d6d84b1beab8453f5e7844bb496841e33b984184761840e281583e19bc583b31a7d8394a9d483796b388352a4868342e1458315c73282b0af5c82af42b5828ac9e38253dec3824db5588248c8d4823b7f598236f38f8232e66481eaa73581684513815ee8dc8128f3f380ec46be80db4ead80ceed0080cb620e80a29051809c250d8077f719803de5b1803070bd802a97198013c5f67fd637837fbe0c177f9e142e7f8349fe7f5931ff7f4922517f348d087f2ae24b7f1dbf9e7ee0e5c57edf668a7e9642097e5eb0787e3c85097dfc59867ded892e7dc7732a7dbe7f337d9bc09f7d7cec3e7d50fe47
  | 7, 16 => 0x8de4533c8d9225708d8425078d7869e68d544de38d3e1d918d145d498cefa32f8ce3149b8cd668ab8ccad26d8cb5433f8c5862d58c4cdb8f8c4597338c11aca98c095adc8bd6858c8bb723848b99d0bb8b996d7d8b8bc8538b55b5f88b16588f8addff2e8ac1d3288aba6f998a7535398a2f7db28a22a43e8a09536a89dea0d689dcda8889cca73b89bf6807895abefd8952d794891c294588ddb23a88b1f04f88a614e5887021cd8869664f8868adb48856635b8833f551882473f287faff6987eb04ca87e29fff87db306f87c93d7087bac33d878389bf874a584a86dc7d5786cbdfd286c847d486bd3dbe8663f12086453eb9864345b3862d03eb85ddac17
  | 7, 17 => 0x95667b22954c1bfa951124b4950529e794acc9529492ddb294726a869437e563942286cd93d56e6b93a98caf939db1c5939cf211938b73e2937d2a9a93593a8c934ff48a931fabef92fb6e8992dc81ee92c0282792aa062e923924e7922628d291d39d7891c36b4c91b813ea91b41eab91b4094a91b1205b914fb296914d9559911fadd990ef5e1990d09c8490ccfe88909d860b908ca32690880b659063d3a49061903f900e35ef90099cfc8ff7c7b28ff3586c8fdac9c18facd3798fa4fb548fa3c7cc8f9f0b0e8f4ddcde8f3f7ff48f3a606e8eebbd0c8ee001eb8ed17aac8ecc8e8d8ec7b0ec8ec451bd8ea3cbff8e902fad8e4b49138e49db9a8e032ec1
  | 7, 18 => 0x9da9a9399d72802a9d70dda59d132a089cee05e09ce83a339ce503cd9ce2885c9c6d66999c14133a9c0e1c8d9c0988769c0945a09c029e899ba136599b0132a19af55e729adbbfc79adaaa209ab8455a9a7793709a7054c29a5e5fd59a399e5499df0d2799b7a33f99b1d5d89972845b9965035f995097ba9937be1a9933b1f799220475990ffb6b98f5fe4c98d4211898c6cc9598b7a53898af607998ab536098a206619897bb259889b7f1986e80b79836ef269811ba8397fd6b5a97941ecf9781008d977147d69767597b975793bd9747c8749709d55196f762a396d5e84596d0132196ae3f2d9677bd2a966cf294964ecda79601a988959d340c9590b85b
  | 7, 19 => 0xa53f8738a4f18a74a4ebb0fea4e92ca5a4d4300ea4cbf3dfa4c25faea48138d5a473baa0a451de7ea43fb11da4234630a406231da3f6f2dea3d1a40ca3b74bbea3695b2ea333f748a304b735a2a93d64a29b1d33a26fa34ca262f909a24ca910a2428056a241a4fda23a90c6a1e7ef97a1d1a3aea18ed7a9a16e1e6fa14856ffa116a24ca101dc92a0e18795a0a58af5a0964feba093d74aa0855b69a072054ba06a0ba9a0522798a04acc1ea03a73baa03392daa02ab1c0a02713c8a01eb4169fa3366c9f9c55b69f5ca1a29f0c24059eb1c3c19eb146729e9849ad9e7b41be9e7077289e60f45a9e56811f9e4fd2389e4c9bd29e102b189df165509de491ff
  | 7, 20 => 0xadb0dd5dada685f3ad9e6328ad4eba7fad39b888acebc603acd6670dacd3d7e0acb391a9aca5b365aca39ab9ac3db7aeac11e4e2ac0f0be6ac0c2072abf9e0bdabf7798fabc0560dabb08778ab7528f5ab12d53eab10afb7aaf1cabcaadb6b4aaa9ed909aa82d705aa45ef92aa452991aa43a713aa00dfa4a99b215ea9925c3da98a32b7a9851227a9744f92a9536d8da946f7e0a927f774a89c906ba8866956a843d86da84135a5a82659f0a82101fba7ff654da7db6d6fa7d16140a78c14eea778c454a7635bf8a7352dc1a73369e3a721042fa7153f15a70d7892a6fe92bfa6b4cb06a6b0199ca697cd48a6964205a6365dcfa5ef34eaa596fabaa54714f0
  | 7, 21 => 0xb6de244bb6c4937ab6bf60f4b654a91db645a547b63e8ff7b6181b68b6041174b5e1844eb5caca15b5b461f1b5902909b57ad297b54a1540b4abb72fb4a9406db4a387b6b46b6fb3b40748eeb40101a2b3fa7eaeb3c24a54b3aebd22b3a27b62b3801771b3686ebfb34d5decb313de72b30da49db2f35618b299699db28f99edb2879f27b26a3914b1e9f931b1cb87d8b1a2b464b18b2529b1838f47b177d426b1514e89b1498684b12db808b11d72d4b118dd33b0f2bd70b0c810ccb09ec20db088f6d4b086c2b3b06180fcb044ba39b03b1c5fafdef203afd5efccafb5dacfaf6cfa4baf552038aeb8f7e5ae535e08ae49084eae1b29aeae154287adcd7a96
  | 7, 22 => 0xc127e76fc124aa0ac0e7a473c0e46e0dc0cf08e9c0ad9bb0c0a94172c0a7fd53c088584ac069f95cc06606e6c053e838c02871dec005c2cebff60ab6bfcde3fdbfc70d9dbfb0bb14bf954e9cbf1f539ebefb649ebeab9042bea165c7be4929dbbe390894bdbc8780bd7b9c44bd569d44bd341396bd16353ebcd65278bc885194bc43a405bc1d1430bbfb3c7abbb190d4bb901904bb7b7f1abb76e259bb6bf353bb63292ebb21f33dba506113ba0bd188ba021482b9fb3ed2b9c94a2eb9a82248b9a46a60b985498cb8f64204b8b4c543b89bc33ab80431b8b7eab95db7bc432ab7a8f6efb78cf2f0b7794bf6b76cb387b758a4ccb749d50ab7491c53b6f40975
  | 7, 23 => 0xca546425c9f3d846c9c45eccc98e47ffc93b598ec93615f1c930a359c91e2b73c8f8b2c0c8e76677c8d25efbc8c3eabdc88a5cb4c87a937dc86053e8c825829cc8122111c7cf9c77c7c213eec7b58e37c79e44c6c76b979ac72a8082c71fc81ac7147b79c708d5a6c703eb0ec6af14d6c6a8a7a4c68acfd0c65854a2c61c85aec5ea2390c5d62d5ec5d0e4cec5c2adb8c5bc2214c5825014c57fd30dc5682816c532c1fdc4db4cb4c4902bd6c46e2e25c464adb7c462afcdc45b31e5c44cb7a0c43040dac4278cbcc3e5b604c39e49b8c38ef54bc38bd864c381d563c3101f35c2d1607ec2508ff7c20e6d91c1fec366c18ac36bc16d5ad3c15cca68c12f60ea
  | 7, 24 => 0xd24ac501d21d77dcd20dda81d20b4d0fd1efac84d1df5312d1d203d4d1cce4d6d1c7e360d1bac628d1967357d16ca0bed163fe8cd0d31777d0b2fbe9d09cd622d09133f1d08ab774d06121bed008a737d00843b7cfc70e2acfc2afa7cee27a34ced83503ce8a0b2ece6b0b63ce52237ece43ae61ce4004d0ce07748ecdeda824cdc6324ccdb26b80cd899cf7cd52d7cdcd43454dcd3c516dcd2e3d4ecd0f316cccf7e195cce52710cc8d825fcc67d89bcc488bdecc25c430cc13a582cbdf3f38cbc58018cb7d8f0bcb7d4e04cb69ce5ecb67b8dccb5012d4cb349801cb2bf6d1cb275507cb0f48bccae7dc61cae0f3d9cabe2c2bcabb9f48ca618691ca612311
  | 7, 25 => 0xdc4fc002dc4c4f22dc13b6afdbff3966dbb5b57bdba69c25db9623ebdb5e2443dabcacbbda803c01da753f05da1242a2d9e0ee8ed98f9349d984ba31d95bb36bd91a05bad913719fd8f58235d8f1293dd8ed43cdd8d69c0bd8c3bfbfd8b20ce6d8a69c2cd825c4b2d8114742d779ba3cd74112a8d73f0427d6e7a459d6e71251d6d828a2d64732f5d60fae7ad5d51448d5acfaebd5a576d8d57fac65d5443201d51f7162d4f171c4d4d627a1d4cbda4fd48bc77fd43a869fd428f487d40a27d4d3ff0dd7d3c51035d3ace227d384b116d3833099d372e514d36d52f2d35f5289d3488b73d32f7b65d31e59f0d2d954e0d2b65212d28c47b6d271ba71d257e8b9
  | 7, 26 => 0xe4a63fcce4966ad9e48f5f95e46f7636e46bd641e45fffa1e43961bfe3fabf63e3dceab3e3a3f64fe3764d97e36ea3a8e313983ce30df211e2d0f16ee2c0314fe2ba2073e2b96760e2a3a791e2a13387e29557f5e283c095e27552aee26cf4ece22fec40e173acfee164f719e1560784e1461792e13e594fe0fb6ff0e0ec0fbee080e652dfb96348df36b9c4df249b16deeb28eddee0cbf0de9ca9f9de9849e3de8ede08de62c61ade53bb01de4dbcd2de49630fde41b497de392261de2e2f83ddf14ec9dde9b88cddde2f58dda6c4c1dd7218a5dd66d16bdd22f5f6dd1246badcfc86ebdcee374fdce3a4a2dcbdc54adc8e32f7dc8c6496dc863b2bdc759617
  | 7, 27 => 0xeba52384eb9304d6eb8c4128eb883869eb7e1f2aeb676dd0eb584f55eb327940eb222eefeb171cd0ead47602eac36ef1eaad82ceeaa78c21ea8b3a97ea78812eea50b532ea372b28e9f807e5e9e08265e9cae13be9a4ea40e9a376e3e9840b59e90fd60ae8d90fade8bab8e2e8846ae6e881f5cbe85a7ff3e84c21e0e847af82e834cda7e7e40de4e79f6073e77177a8e76355f5e761dba5e75621b1e72b167be7001d28e6f82d98e6e4ee01e6e489dbe6cd35a2e6c57e21e689499ee673c6dde6318b73e626c786e5fe02dee5fbdf0ee5f2c308e5ebe430e5e1b3ece54ede62e5465ba0e5423ef7e538d806e5281812e50cd6afe50bc1f0e50508b7e5006b7b
  | 7, 28 => 0xf2c6f385f2929a63f2882c51f25261f5f21bf636f213b53df205c88bf1fe0360f1f149a6f1eae380f1d95b6df1d27860f1af66a1f18638e0f16d981ff165d328f1195156f10e9bacf0eedc19f0e80b01f0e7a084f0e4d49bf0d999e6f0bf50fff0be3d76f0a863e1f08d501ff0857a5ff05e0487f04f03a7f047ce9cf041e202f032c5c7f025679cefaeb364efa703a7ef9c7a69ef7db586ef78fe69ef49cfd0ef47935cef335fc1ef2e9b0feefd0343ee803053ee60f0d1ee58be30ee396f22ee12c54dee018772edf34286edef68c4eddbee4dedd63798eda5e1e9ed8d83bded105b43ecf958ccecf6989eecc333d2ec99ef6dec8b326bec20b13cec0e5227
  | 7, 29 => 0xf96d28f2f96b12aaf963b424f9611aa0f95ce20ff951e4d4f92dd199f8fbfd03f8f99c2bf8da7667f8c2d593f8806e93f874971ff848f742f8456696f843ccbef821a1bdf80590edf8037aa5f7f54a0af7f28f48f7a500cdf7813a1af7568747f747f5b3f6f4507cf6b5bc52f68c7876f68924aaf66671a5f6267893f61649e1f5e05daef5dfe1ccf585ad9ef5839c8df541ce0bf52de445f50ca84ff4fa1d32f4ec0131f4c930adf4a423e9f469dc77f43bfc4af42af322f428aaa3f42435d0f41c0488f4081177f3fd03d9f3de57a4f3b9f9faf3a8a818f396896af367d1f7f3527b85f33afafaf3397ec0f33145edf3201a90f31b8797f2f600f9f2d802c3
  | 7, 30 => 0xffff0634fffd1ef8ffb3f673ffaa18f5ff8bb191ff86098aff640b3dff144998ff123350ff0402b5fe971ab2fe7e7e7afe69f639fe5fe604fe547aa8fe24198cfe1d0763fdf36211fdeaed64fddd6bbcfddd2fb0fdccdb51fd8a0385fd6830b1fd3a4cc4fd198803fd05efccfc8bca0cfc235e59fc203a16fc00886dfbc25430fbbf07a5fb88fb78fb5d1774fb560019fb3e6e67fb2e4632fb26440dfad792e2fa8bb0e5fa6aefcffa0187f4f9ee6814f9c44b15f9b08f47
  | 8, 0 => 0x1444561114352eb4141f8fdd140ddc3213ec0a3313b478a2133606d9131d3b5412d88d1712b5374512a036a6126ac74e122bc8a911f546a611ea7c1011b6e00f117fcfcb1106cdc710dfc44d109989db0ed133ec0ecd7e060e9d356b0e9187990db6ae630d359d660d31a8270cda57470cd4669f0cc838990c5bdf350c4e26000c11c00d0bedd9ed0b8bbf6b0b15b6280af1fed60a9f6c030a4a180909efeca509c8d28f08bba70d07f0d02407852a5a07695452075d3abb07540f080716f6f906d33f7406940e5505a02dba0499b2c10406a80e03edab4903e5727603490f6b0346c6ec02c7e1c6025a06d301c0cf2f019bcd0d01737d8800f26ece002f4827
  | 8, 1 => 0x2f1583e82ee5f83b2dbb214e2d6782ad2cc710002c7046ec2b7a0cc62b5379482ad2a9b42a5066c5292e66d92900b4f728a5bcb4280d857f27819342268e2ccc2563fe1924f1d90e249d63ef241a19e7240356ad23d4986c23937e852358f6eb2238b79e2232fccd21d460ea21b4474220bd10b42085ba6f1f96edc61f28e87e1eb180c41e21c84f1dbf2e791d43fbd41d291e511d22f2e51d0c61251cc1ea541c7f660e1c1a73291c1160c61c02e4e51b9b06e31ada2b1e1ad3e37a1a52295d1a51558f1a2ecfee19edd2a9194eea6e1917953718ed5c0818b98c20186b8f5c17c02815179ba568178028051741648716c885cc167ebc1d147be17a147387c8
  | 8, 2 => 0x4fc5f4ae4d2e4be94cfebf194c50a0f34be20cd84b0d465449e5240849c137dd4937a4af48be36e9482cc71147e562174716cec646e757da46d9577146cd9c5046a9804d45d1eda14541e848452bb7f643a4cbbe438a011542ed440f42de074342a809fe41e4c45341a234a64167ad0c414c63494140373440f62fdf409e34a43ff1a89f3eca17bc3d41059b3d0bb5b13d084ce73c8ae61d3c05e1c63b8c25f93a9cdd1a3a4179283a2919be3889bf723860df7e382614fb380b1a5e37fc88ca36aa1577368f6cac35db239335895b043578c84e33dbc03533c0c90033833edf32c6a5cf3263f9b831c32ec3315f0dca307f0a6530797d6f3069bd2d2f21b87a
  | 8, 3 => 0x6bee9c076be3cd786bbf6b7e6b3d020a6afb3f026a314b076999900369904ec9690b8184690b0d396874221a679e3ab86722ad006716b47367108e526640f86d6608c413655e0be1655be55d64ede0156438425e63ff7f4763d8096f62df652162a89ff7617b8c5a61696dac60bf4dc9608a602b604bbc7e6013f4555fecffb25fb6eb3b5f938c875eec2d245e9121b85e4e7aea5c5597f65c0fa18f5bfe6fce5a9a3362595bb8d458652e3d56cdce4e563d6c9d563a3637562852a05619d07f55fdc57d55da7180555e780a552f3dc75514da2a53fb90b353d94335538ed0be52652dd551bfab7251529dc45123e01950c1bb7d509cfade5046c4424fed6a86
  | 8, 4 => 0x836a9b7e83490ab08319913682fc9636824f20f6824ebd7681a2fbbd816c4ed8813745fe8128f3f380b185228077f719804dee4d7e67abc27e2a903d7dd7bdf57dc3c7c37da1ea0a7d55c27b7c3a52057b9abeb87b7c8fb07af98ef17ac297f57a51c30479fc07f67985c097795af538794a64cd7937382476e1ad9c76cf8eee76b73a4776abcfae7673e45e764401fc75b7bbb07596bf2d759045d87584e273751d0c7d747725a773f742fa73e927a173be14ec73a4843a739f2b3971e3fb2171801e44700149d46fef2b266f7a8d556f36b6b86ee55b736ed005016e3ca8b56d7b8cdc6d686cfc6d42739e6d16df326cd46e566c96dad26c3cda7b6bf5ec26
  | 8, 5 => 0x977c745d97181da9964369b9960bbbd995cb9afe95b97c50958aec4595546bd094ea215094dbd1b49452b81d9406f9df93a06ffc93080b4c9301e1e192e1305c92427637923c767591ffdd07917f8e979150519690dec3a290c13cd390943691902d5b0c8faa1b9f8f95124e8ed4acb68ea1b5b78e349d828e3118c78d29a2818d0214918cac4f718c9dbddd8c27a7848c0b847c8b9a7c8c8b607f798b3625d88b1d15ca8ac1d32889941c668969c355895dd9a188f2ca418875e2ba881c49d687a8462487052ecb86c3604986bb277686ac8c48866463d685db4289859d96c6851ab28284fccbd184d2c1758436264384135e9584013fe783b6b8fb83b31a7d
  | 8, 6 => 0xaf359018adb8d1c0ad70b361aba98afbaba7945fab7128a0ab4015eaaaea7c7eaadb6b4aaabb0592a9536d8da906a98fa8fc3611a8f48ae1a8aceb64a89cc5c6a888922ba7de7870a7787976a7420870a6ea9da8a660e085a64e8b36a61c3eeda5ef21d7a5dd0329a5c5513da558841ea4c9dd97a4c92733a451de4ea3d3d878a3bd12ada32013a5a304b735a26835d3a203df1fa184c90da0c6aa12a0bdc985a08ce91fa05927dda039bc459e9b8e0a9df24a1a9deb9d439dd97e959cf9c3bc9cee05e09c4dfd449c26fc249bed4a379bea8a5f9bce994c9bca85189b87d20b9b237b579b0132a19a80d3c4999e3acc991cda3d97e41072979476b89790a9e0
  | 8, 7 => 0xcad7f953ca94fea2ca93785dca5896e9c9d81675c9ad816cc98e47ffc972257ac90dcec6c88a5cb4c87c4895c7fd48dcc66c1ee5c638f60bc629c73fc58557c3c5825014c52d073fc5164b1ec3101f35c2d474bfc2157f87c1ad5ec7c18ac36bc1522335c11b76cfc0edcc81c088584ac060a091c026c9e4c02126d4c016ba9bbfde371dbe769f18bd880469bd4946fdbd15572dbc64b401bab4727aba11faf3b9fc0058b96ac126b9653685b940c30cb8db3bf4b8b93da7b806c79fb7f96484b7acf0edb7794bf6b750509fb65b2236b5e0fc76b535655eb41a71fab3c7f7b0b3439a7eb1f1f8aeb19e29acb15ac357b158ad0fb14a7c74b0b06ff8b0316723
  | 8, 8 => 0xec4ae460ec35abcbebe13684eacf38b1eac36ef1eaacf0ece95ac8b5e8f3ed30e78c552be72b167be6c3db03e6918e0be62388c3e5f93c5de50d18f3e45de151e4386609e286305de2182b15e1f09bdde1edd638e07b3ab3df0b1436de2570bcddce86eeddb2f137dd44ebefdc497b37dbe0235adae1e332dabcacbbdab6ff36d99ad6ebd916e5cfd80e38fad80bd091d7cf11d9d7c3a15ed79dcb49d749a837d69e5019d6363344d5be2d13d58f793dd544585fd48d31c6d428db12d3f99519d2c7c583d2b37aa2d175aa0ed111535ad0bc3a17cff609b7cf7791e2cedaf033ceb7c1d8ce904c00ce63f497cdef810bcd52d7cdcca5cfb7cb41d630cb151971
  | 8, 9 => 0xff8bb191ff652815ff123350fe5a0e72fd76da79fc4e4806fc2019cdfc19ae89fbadfa39fabb6945fab21684f98cef47f96b12aaf8037aa5f779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f5b49804f4ed8e48f46969daf42e45c1f3c7c4c5f36e4cfcf3181916f24622c7f2084b3af1dccc71f1af9c79ef2e9b0feecba126eeb98278edacebaced71f1d3ed6973f8ed070007ed03ec8becc677f9ec9f0221
  | 9, 0 => 0xfe971ab2f9554771eab44034c68acfd0c43bc065c0a94172ba47a138b40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff74e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f26bd9f66242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8daee375f
  | 6, 0 => 0x1237db6250321073148a152aeaa5f30c1d02add76c1186639f2f710b2faba1a184398609ae2f890c7b6c51a6e70500178fc5fb2a28398c031b767a72f20eb104df8264aad0a8e622
  | 6, 1 => 0x1cb5ce6fca112eb6db51992ba55b6549eeea733e5aef64fd76b8af72b69f96fcdc110b9813d7e0c09afb2834d5b6aaa295609528347c1cbe1e8f48f826e1144b329a11b8c0c09114
  | 6, 2 => 0xe8080993c050add16bae6412d3662f2289881320e15801c60dcbeb79518e6f08a61b664173817f816aab85f6d04a740476a5394bc23118ca8c48920bec37072dc9c6be4fb11ea9d
  | 6, 3 => 0xb76023054bac61a623405b320c88db529cc8bcd21a8108c2cef8106a1bdaa64678c2a14e18a790f7c2480dcb7a7cd371b5f552bdaa0a839902d7d4f0a68d186012814093865a0b5e
  | 6, 4 => 0x6d256d0d96049d8204c3db8e649a0d49a70663e422e2fa7502c4e71cdceef9455542df0208356bf7f0d5030b6dbf3e14106af0063f6c8b5258f48b80ceaae67a396306440b658b86
  | 6, 5 => 0x6c86520e70195682c7a715114f7c7620a80a49461ea246a88cdaafc7d3dab535fb6ca86c7cc60a88a04d11ec10495b6fc742a925acef5f150aad3a4a6a4e2409825acbe40b617902
  | 6, 6 => 0x6524dcad95f34c1273b23a6a8eab746230bf05460484ab62a205510112d78d40804629518c63cd8e7a704960d86cc1981440b378600355096c0e572899349aaf92ad77b699b72a81
  | 6, 7 => 0x55b9dcb458a3650b89b739e86fcb845f194eb4c0872e45e40a303093150ef18b0826ec6f2a51d7ee83e8c8229a01be6b2568c1b02203b6b1d90beb65e022d3083518f837357f1610
  | 6, 8 => 0x40b1e04770b452e0031936e9d6c6d826301a8a5316e26cf36db7825786832546b2a9cc30c6867354d320c00702556715e7108b18483018364a94383599cb066b3580abf0c9d63302
  | 6, 9 => 0x49cdb4f4c8b7414208a44e56b7cebd4db63b1462dd1402c0ae02ac2530c8e645595ecf58c32ae8f93a62a9ad5182dc2cf96d069b0c05f3d97cda7e5aa9706af80ebedc04d140c55
  | 6, 10 => 0xb35f246c7a1c9aa092a0109318135c416e5712fa9611
  | 7, 0 => 0x5804a6ca311ab50c6b2a355e6141a29008564580c28867e0b0603117ae869308e15572329444858493cb09b8a22518c62b22588d68dd240fd731a4b818f2094e1295a81021484a4a
  | 7, 1 => 0x4102492542c85c34340d91d20543298cc8fc180c468047e92164fc5518036c0418d00ce5442e448e56c2b54e5487a700c04012456c666ca9c56866944d649548a951e0943181800a
  | 7, 2 => 0x5c9bd480a0d29de89c1984df8634192c2008048a1a094450785e913d8bd64d40228cf6b252c39da821218d24485780df0313c81d5a859a1d15a07741ade718178c000a80199094a5
  | 7, 3 => 0x3db98a88f5915014032a0ce26190489d68ad34865071a2a3f2307995055020402474c0912e8bd1adb368fc91238c1585e342acf068e62ca9420348c04066105c12850098a23a3f1a
  | 7, 4 => 0x3990a6e489bf014a31884862099ba9c351f46bf03ab34a0bd06fd0101d10af48b24523304a9410b604920404a2082546362b96432471434128545eb1d16665486424305d0d1001d
  | 7, 5 => 0x23a85e002548c5ee701afd5e115387094b2330cdde7b639044114298bdb90a6429068ab298c44a666d2354f2519aa4ccb172150124a589697207029291a79050416afc5891c173b
  | 7, 6 => 0x233812740db09520925064320451b8c62a760a057c334e020f6980f2a50630033f066ad088651ea7148a022a76b36028662b0d0ac094aaf5ce067a2327c095c998622f21224464a
  | 7, 7 => 0x612c0f44a723541c6c3c8dc5e040a81e263b6a92008331481d6a465e964061b101edbafc0ea9c7491018d8668304c097a303d824d62f3192ce091323f14c0339bf097040411cac03
  | 7, 8 => 0xa165584b022b4a22f042a008324d88d80260c80184044a2e4be0532a41ca0404226042b118d5f8a912028a8550da4010a70212806733dae4960b17b1888c215b64072c138681c53
  | 7, 9 => 0xc8194ca237c88a8bd0e0a4e6a50a86c12784b950c0152a0400054332fcac1d5906804235480c684b358bd5a858f08c96543dbf17abd5c99810300c82565392592948fc7a0d00623
  | 7, 10 => 0x6f01cc64b1bb1ccc2516090964b2c95010d20402c6656631403a2f69c60081a752f554196e29152b90826006a50d2a5ccbd0a8c102f014bf4a4235f3f020be222f40a310a81cfe20
  | 7, 11 => 0x2295d0d5722502ab251840973865849f859242b5527b198241203710fc59187d935731616360fad50d0c5653566c74364a522fc963181c00b270122395a60101e89033042e4d80b
  | 7, 12 => 0x8cd4a256380c62258fa0d4a2b521283b1a728c4ac9117aa80cc969a94621063c2146156daf49ea425a4d4612768cd42270ba28a84a0d9c906d359025b6917ea4c9004022b4e890
  | 7, 13 => 0x7e010953d0528c36333cb64121e190484715080bc0c03281003c543c86c080925438941017878129c179f5f84a57c2412052ba3c944a7215820d11381646cd16120dadd859e6447d
  | 7, 14 => 0x8d06cd61158451322c633f074542d248b2dd253561cc254b9068124a1b05e541a2910add25271cc0e19aa032567d8209409070bd02aa51890211d4c12083030ba9cde95208502107
  | 7, 15 => 0x698255a556f8245e310201494300ba115047293c83c272500d46a37e12446cd053bdf8844cafc0c4b56365e20317a91c91c020a00d02732c00093898441c8c2a455b21e8128d48dd
  | 7, 16 => 0x2408d88914c0bc74592a02468196e010121a2cabcaa6317af868a31a1f090037f0d1720402bd02859128bc5e0a3f8d03ca30a065d4f21204c002f004b468b28018d18a453aa00809
  | 7, 17 => 0x258bd642b851da343a018d15a090c849f82855b60e02c1792d542801af92a2f2a16546060c811640021aa4a42f091cd484a1886cbe30253f451020538d06fc5a9003aa7138b17210
  | 7, 18 => 0x1792da6599509c46ec4e0bd7a59498c494c4518297aa5240245e2725064132e2500010fc3009560833a0c091015305e342c561b04f33040460e5912801922f448c54a300b8280915
  | 7, 19 => 0x548a1e62b1a27012632c80010620d850b215252ad5c947e00d48342c8d05654022d0961402a14987a252a5561722394967f7981896121412db2140dac896790d4c8244a0192c0720
  | 7, 20 => 0x17849c2a30489490a4488480003082f45e097d029e9026d998a8ea24094ac287281056884d0254e721989c6608028cd28a9240bdccdc2f2f528fd03055f448418744a050801c4a1d
  | 7, 21 => 0x41b408e85908c124a5840832234a18c6c4a03040d049091e4ccbd6329c9405520cc4c1d0508d544a26af90e7b258c0068a1b361f84a2a010a83316864e6922a0c4364811a0c5e8d
  | 7, 22 => 0x7e8bc3a1094928781e90825c9072c099fe0403cb19433178c8b2830ecf20e8d09ae8c8e1029a8942330019807b0523428b6800d004138a0c915112181d9e005392674bf0d83db2fb
  | 7, 23 => 0x18a352a806a23494040f3905e299782090050c810aa1519c0862190999e221c4e13a44fc17922043001c4062a170a9094066e02410942514058644a3e9f8eb7e12c96284392548ff
  | 7, 24 => 0x7701494f6792e6266b491fa0070521d0f6fc25460688d3f28c127e8c15416c217b2024190d460ee7c0c9556c9491a71903351a71a84a4c23c242f642a538d872344ca994782528d4
  | 7, 25 => 0x51b797a2720b0856fc750d0664b5584152057ab0874a4119b5fee45904466070eab4629c11865483302448caa91881c9405048605e050d80046e5613e432c14a2282041469ae3c1b
  | 7, 26 => 0xf2b4c031018bdb45451c0a34316d050681931909a2e4468a132e792cfc0e6b7e39146c95905572de0dbbc95111239a62a537825bcfd7e15068086f128360450a50a6f435b91c856
  | 7, 27 => 0x529d40ce4128000aa208b5851087e1d552c2032f972754b8ce1af22b124ea83398c5380302180c026192dc08762c8ac608f1e8fc96fb3323d65142e36850e44b12c145f591805eda
  | 7, 28 => 0xd80c12251192c0e30632b5fd030888c3c2319a717a4a2500da4b23892d846c0d8c43c2f81024068f17ae17e0a4a09cdc4b09a70564a1aa0cd6d627824a88541a3c5efc48ae45e03
  | 7, 29 => 0x4e380961225190703352bf106c90e094329457a3d5c270281116104e0d0d60225294a82147c51f80a1a390ac19258c42a5e812fd7c191a1ac644a241e4e22f5930897140f10406fc
  | 7, 30 => 0x15a097810e188f139acdc142d8d0f263738909410468ca04b82a18cb22f471bca8a40e029f9125ca0d4ea524040b2340d2464a48
  | 8, 0 => 0x90101a2c0007cc608160201a400282c08590387c7c450387490520c89406293092c0a2900114204b0f9488a4b0000ca42c028a4460304198100316020cc56018205214038b04003
  | 8, 1 => 0x14838b2190212058100299406291998008061783808072b0343e031781458530b9640a0d0e9501047030147c3f0d8182e1d161287c03188a43e33328b05808298a40a3f308b46227
  | 8, 2 => 0x29045812318c41a03048b00e070200c6a17240144a2f1d0c40a04028185203290107445178b0cc470c0140e030394c0c33018e806292294c665304018742f2500c522701920b204
  | 8, 3 => 0x3020064a308203e010406c0603059642a050b854801f0a8400a54078a49654148b04005258100a4b04184ac29030203e540380c0a03040103a05198a41a070292c0e650b814063f
  | 8, 4 => 0x2402c622910078a633048780004028105e2f028a47c20030800a3e01820820630818a6603082c5203238340a040382cc004228f8460b160f810061980c52080208062081601c5261
  | 8, 5 => 0x3198452032296810071f080065a0294ca65a018f81008199840c2c0187cca0e19814c2660180c523e0588cb2200d8488e410580c1061148101041228a43208240801c53070785225
  | 8, 6 => 0x70a43e530280c58040180c460d070ec58290380c943b0412c1c3b0b8a05804250f81231069145054298b00c61228241c3a178b068091a18c68400587ca63f1f0d0ac1f29810942c
  | 8, 7 => 0xb8208a6602080362f1601058330f92806140303476041605c8231238388a33018b0a8032509cc204019588a2c240140a3f0701c8a0714810800d0818c060d0b9140a0e1081c2e20
  | 8, 8 => 0x3928103e1880c5803118bcc2051f0000e0505994c20b0294c8e03068481629188805e171f000004824014523e17880b4610380c1a40038b032170581008050180c0a0d080141a29
  | 8, 9 => 0x21142854038cc3e4a019484e1f2509c7e001619868341a05c0a343182006480a14c321f04038ac250414c0603
  | 9, 0 => 0x1406070280006000381c0e03000140000038040600018000005000000000000201008
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_172 roots_172 9 s ws hint
  | 1 => checkCutEntry dom_173 roots_173 10 s ws hint
  | 2 => checkCutEntry dom_322 roots_322 6 s ws hint
  | 3 => checkCutEntry dom_337 roots_337 8 s ws hint
  | 4 => checkCutEntry dom_411 roots_411 7 s ws hint
  | 5 => checkCutEntry dom_515 roots_515 8 s ws hint
  | 6 => checkCutEntry dom_517 roots_517 7 s ws hint
  | 7 => checkCutEntry dom_578 roots_578 8 s ws hint
  | 8 => checkCutEntry dom_586 roots_586 8 s ws hint
  | 9 => checkCutEntry dom_594 roots_594 6 s ws hint
  | 10 => checkCutEntry dom_596 roots_596 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_597 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_322 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_337 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_411 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_515 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_517 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_578 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_586 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_594 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_596 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_597 goalM u ys) : RunD dom_597 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_597 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 216 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_264 : ∀ i, 264 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 301 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 301 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120))) (range_split (range_split z7_144 (range_split z7_168 z7_192)) (range_split (range_split z7_216 z7_240) (range_split z7_264 z7_288))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 72 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_72 : ∀ i, 72 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 109 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 109 → Z 8 i = true := (range_split (range_split z8_0 z8_24) (range_split z8_48 (range_split z8_72 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 14 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_597.map (· &&& dom_597)).sublists.all
  (rootCheck dom_597 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_597 roots_597 goal_597 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_597

theorem low_597 : Lower dom_597 roots_597 goal_597 11 := S_597.noCircuit

def target (x : Fin 6 → Bool) : Bool := (70650194239824618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_597.testBit r.val = true →
    roots_597.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_597.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_597, Avail mask256 roots_597 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_597 hfan 0 roots_597 roots_597 rfl hsup0
  set out := (execN C.gates roots_597).getD C.output 0
  have hout : out &&& dom_597 = goal_597 &&& dom_597 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_597.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_597 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_597 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_597).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_597)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_597).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_597 &&& mask256 = dom_597 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_597 = goal_597 &&& dom_597 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_597, hd63, hout]
  have hncT : ¬ IsConst dom_597 goal_597 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_597 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_597 roots_597 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_597, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_597 roots_597 0 roots_597 from rfl) hwsD
  have hL := low_597 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127226__k11_aux

theorem PEqualNP.Outside.V_meta_127226__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70650194239824618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70650194239824618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127226__k11_aux.upper, PEqualNP.Outside.V_meta_127226__k11_aux.lower⟩
