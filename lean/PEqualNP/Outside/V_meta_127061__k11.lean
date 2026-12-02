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
namespace PEqualNP.Outside.V_meta_127061__k11_aux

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

def dom_71 : Nat := 0x20202020
def goal_71 : Nat := 0x202000
def roots_71 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_71
def pairsG : List (Nat × Nat) := [(5, 21), (5, 13), (29, 21), (29, 13)]
def r1sG : List Nat := [0x5, 0x5, 0x1d, 0x1d]
def r2sG : List Nat := [0x15, 0xd, 0x15, 0xd]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x1d1d1d151515]
def goalM : Nat := goal_71 &&& dom_71
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc9090a68a62e6db82f3f7c6d
  | 3, 0 => 0xa62e6db85bdacccf2f3f7c6d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000020002000008000800002020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_71 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_71 == dom_71) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_71 goalM u ys) : RunD dom_71 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_71 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_71.map (· &&& dom_71)).sublists.all
  (rootCheck dom_71 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_71 roots_71 goal_71 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_71

theorem low_71 : Lower dom_71 roots_71 goal_71 4 := S_71.noCircuit

def dom_95 : Nat := 0x2222
def goal_95 : Nat := 0x2002
def roots_95 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_95
def pairsG : List (Nat × Nat) := [(5, 13), (9, 13), (9, 1), (5, 1)]
def r1sG : List Nat := [0x5, 0x9, 0x9, 0x5]
def r2sG : List Nat := [0xd, 0xd, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x50505010101, 0x90909010101]
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdec87ef9b7f0b3629faa3938
  | 3, 0 => 0xdec87ef9b7f0b3626d9d1279
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88020200808022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 14 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_95.map (· &&& dom_95)).sublists.all
  (rootCheck dom_95 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_95 roots_95 goal_95 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 4 := S_95.noCircuit

def dom_104 : Nat := 0x22222222
def goal_104 : Nat := 0x222002
def roots_104 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_104 : Lower dom_104 roots_104 goal_104 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20202020, 1, 5)] (by decide +kernel) (by decide +kernel) low_71

def dom_105 : Nat := 0x22222222
def goal_105 : Nat := 0x222002
def roots_105 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_105
def pairsG : List (Nat × Nat) := [(5, 21), (5, 13), (9, 13), (9, 1), (29, 21), (29, 13), (5, 1), (25, 17), (5, 17), (25, 21), (9, 17), (25, 13), (25, 1), (29, 17), (9, 21), (29, 1)]
def r1sG : List Nat := [0x5, 0x5, 0x9, 0x9, 0x1d, 0x1d, 0x5, 0x19, 0x5, 0x19, 0x9, 0x19, 0x19, 0x1d, 0x9, 0x1d]
def r2sG : List Nat := [0x15, 0xd, 0xd, 0x1, 0x15, 0xd, 0x1, 0x11, 0x11, 0x15, 0x11, 0xd, 0x1, 0x11, 0x15, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505010101, 0x90909010101, 0x191919010101]
def goalM : Nat := goal_105 &&& dom_105
def NN : Nat → Nat
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xae6a3120565cd070
  | 4, 0 => 0xd2a872522ab5d302
  | 5, 0 => 0x109c70e2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x405103
  | 4, 0 => 0x68840c83
  | 5, 0 => 0xd13
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22220202888800022002200808080800220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfebcbab0febca1730143
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7d9679108264a37f7d9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d0088080006101000084000000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 5 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 0 = true)
def wireS (i : Nat) := if i < 5 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 5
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
  | 2 => 2
  | 3 => 5
  | 4 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x9450cf0077b86087
  | 3, 0 => 0xfea452e8e9f9cef87cba7f8f76e30aa3109c70e2
  | 4, 0 => 0xe48af0c8dfdd6deecfe06cd8bb4dedeba0dda5fd8a2f8e387f203adb6cc6a99962a11d6f5cc9a8833d37c1443baf93a23022d439109c70e209f5f219
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x2c
  | 3, 0 => 0x371a
  | 4, 0 => 0x200040051
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_71 roots_71 4 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 4 s ws hint
  | 2 => checkCutEntry dom_104 roots_104 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_105 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_71 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_105 goalM u ys) : RunD dom_105 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_105 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) := ((roots_105.map (· &&& dom_105)).sublists.all
  (rootCheck dom_105 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_105 roots_105 goal_105 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_105

theorem low_105 : Lower dom_105 roots_105 goal_105 6 := S_105.noCircuit

def dom_154 : Nat := 0x88888888
def goal_154 : Nat := 0x888088
def roots_154 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_154
def pairsG : List (Nat × Nat) := [(11, 15), (27, 19), (31, 15), (31, 23), (11, 3), (27, 15), (27, 23), (11, 19), (11, 7), (31, 7), (27, 3), (31, 19), (11, 23), (27, 7), (31, 3)]
def r1sG : List Nat := [0xb, 0x1b, 0x1f, 0x1f, 0xb, 0x1b, 0x1b, 0xb, 0xb, 0x1f, 0x1b, 0x1f, 0xb, 0x1b, 0x1f]
def r2sG : List Nat := [0xf, 0x13, 0xf, 0x17, 0x3, 0xf, 0x17, 0x13, 0x7, 0x7, 0x3, 0x13, 0x17, 0x7, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xb0b0b030303, 0x1b1b1b030303, 0x1f1f1f030303]
def goalM : Nat := goal_154 &&& dom_154
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x43822701
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800008800880080808080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1b9bbfffca0c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6328012b36d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_154 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_154 goalM u ys) : RunD dom_154 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_154 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_154.map (· &&& dom_154)).sublists.all
  (rootCheck dom_154 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_154 roots_154 goal_154 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_154

theorem low_154 : Lower dom_154 roots_154 goal_154 4 := S_154.noCircuit

def dom_185 : Nat := 0xa0a0a0a0
def goal_185 : Nat := 0xa0a080
def roots_185 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_185 : Lower dom_185 roots_185 goal_185 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080, 5, 7)] (by decide +kernel) (by decide +kernel) low_71

def dom_205 : Nat := 0xaaaa
def goal_205 : Nat := 0xa08a
def roots_205 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_205 : Lower dom_205 roots_205 goal_205 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888, 5, 7)] (by decide +kernel) (by decide +kernel) low_95

def dom_212 : Nat := 0xaaaaaaaa
def goal_212 : Nat := 0xaaa08a
def roots_212 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_212 : Lower dom_212 roots_212 goal_212 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 5, 7)] (by decide +kernel) (by decide +kernel) low_105

def dom_286 : Nat := 0x30303030
def goal_286 : Nat := 0x202000
def roots_286 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_286 : Lower dom_286 roots_286 goal_286 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20202020, 12, 13)] (by decide +kernel) (by decide +kernel) low_71

def dom_320 : Nat := 0x3333
def goal_320 : Nat := 0x2002
def roots_320 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_320 : Lower dom_320 roots_320 goal_320 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222, 0, 1)] (by decide +kernel) (by decide +kernel) low_95

def dom_334 : Nat := 0x33333333
def goal_334 : Nat := 0x222002
def roots_334 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_334 : Lower dom_334 roots_334 goal_334 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_105

def dom_444 : Nat := 0xcccc0000
def goal_444 : Nat := 0x40c80000
def roots_444 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_444
def pairsG : List (Nat × Nat) := [(18, 19), (26, 30), (18, 22), (31, 30), (27, 19), (31, 23), (18, 23), (18, 30), (26, 19), (27, 23), (26, 22), (27, 30), (31, 22), (31, 19), (26, 23), (27, 22)]
def r1sG : List Nat := [0x12, 0x1a, 0x12, 0x1f, 0x1b, 0x1f, 0x12, 0x12, 0x1a, 0x1b, 0x1a, 0x1b, 0x1f, 0x1f, 0x1a, 0x1b]
def r2sG : List Nat := [0x13, 0x1e, 0x16, 0x1e, 0x13, 0x17, 0x17, 0x1e, 0x13, 0x17, 0x16, 0x1e, 0x16, 0x13, 0x17, 0x16]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b131313, 0x1f1f1f131313, 0x1f1f1f161616]
def goalM : Nat := goal_444 &&& dom_444
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf3ec747235368a65
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000c0c000008888000044440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3a3028ba3845c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x88adeee63719c8e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_444 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_444 goalM u ys) : RunD dom_444 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_444 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_444.map (· &&& dom_444)).sublists.all
  (rootCheck dom_444 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_444 roots_444 goal_444 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_444

theorem low_444 : Lower dom_444 roots_444 goal_444 4 := S_444.noCircuit

def dom_448 : Nat := 0xcccccccc
def goal_448 : Nat := 0x40c8c0c8
def roots_448 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_448 : Lower dom_448 roots_448 goal_448 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_154

def dom_449 : Nat := 0xcccccccc
def goal_449 : Nat := 0x40c8c0c8
def roots_449 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_449
def pairsG : List (Nat × Nat) := [(11, 15), (18, 19), (10, 14), (2, 6), (26, 30), (2, 3), (18, 22), (31, 30), (27, 19), (31, 15), (31, 23), (11, 3), (2, 19), (2, 14), (18, 23), (10, 15), (18, 30), (10, 30), (2, 7), (2, 22), (27, 15), (26, 19), (26, 14), (11, 14), (27, 23), (10, 6), (11, 19), (18, 6), (18, 3), (10, 3), (26, 22), (11, 7), (27, 30), (31, 22), (31, 7), (31, 14), (27, 3), (31, 19), (2, 23), (2, 15), (2, 30), (10, 19), (18, 14), (26, 23), (11, 23), (26, 15), (18, 7), (10, 7), (10, 22), (11, 30), (11, 6), (27, 14), (26, 6), (26, 3), (27, 22), (27, 7), (31, 3), (31, 6), (10, 23), (18, 15), (26, 7), (11, 22), (27, 6)]
def r1sG : List Nat := [0xb, 0x12, 0xa, 0x2, 0x1a, 0x2, 0x12, 0x1f, 0x1b, 0x1f, 0x1f, 0xb, 0x2, 0x2, 0x12, 0xa, 0x12, 0xa, 0x2, 0x2, 0x1b, 0x1a, 0x1a, 0xb, 0x1b, 0xa, 0xb, 0x12, 0x12, 0xa, 0x1a, 0xb, 0x1b, 0x1f, 0x1f, 0x1f, 0x1b, 0x1f, 0x2, 0x2, 0x2, 0xa, 0x12, 0x1a, 0xb, 0x1a, 0x12, 0xa, 0xa, 0xb, 0xb, 0x1b, 0x1a, 0x1a, 0x1b, 0x1b, 0x1f, 0x1f, 0xa, 0x12, 0x1a, 0xb, 0x1b]
def r2sG : List Nat := [0xf, 0x13, 0xe, 0x6, 0x1e, 0x3, 0x16, 0x1e, 0x13, 0xf, 0x17, 0x3, 0x13, 0xe, 0x17, 0xf, 0x1e, 0x1e, 0x7, 0x16, 0xf, 0x13, 0xe, 0xe, 0x17, 0x6, 0x13, 0x6, 0x3, 0x3, 0x16, 0x7, 0x1e, 0x16, 0x7, 0xe, 0x3, 0x13, 0x17, 0xf, 0x1e, 0x13, 0xe, 0x17, 0x17, 0xf, 0x7, 0x7, 0x16, 0x1e, 0x6, 0xe, 0x6, 0x3, 0x16, 0x7, 0x3, 0x6, 0x17, 0xf, 0x7, 0x16, 0x6]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xb0b0b030303, 0x1b1b1b030303, 0x1f1f1f030303]
def goalM : Nat := goal_449 &&& dom_449
def NN : Nat → Nat
  | 3 => 1
  | 4 => 17
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4e38d47a
  | 4, 0 => 0xcbb09f24c33e6334b699f349a7daa7a8a5247df798800e0c91eae7418978ab518407706b7b95347b6b5ec6146952595145123a9b42c638243c9ffeab1e86196e146d2dc9
  | 5, 0 => 0xc8f32a73954d27cb4a3bc9ba41c98dca23afa88d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb9404
  | 4, 0 => 0xdcb34eb314db954dcb94eb914ba984dba34b9804db304dba94b9874e9824db974ed324ed924eb944
  | 4, 1 => 0xcb984
  | 5, 0 => 0xedb985edb9650eb9840edb340edb94
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc0000cc00cc00cc000000c0c0c0c0c0c00000888888888800880088000000808080808080000044cc44cc444444440c0c0c0c00cc00cc0000cccc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x16fe1b0fd65c51f4bbffdd1ff3f947cad3f8283f417007900600005c00000d000c0000b800001a031e7081fc2c807c0e3ce103f85900f818790007e02200f000c0000b800001a001800017000003401c31efc07a6ff07e3863df80f4dfe0fdf3ffff47ffffe5fc40022e00c06b835240793c0a68eb82d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x910c6d8d14ad574840512c48069d14a8002010100030090fdbffb9f97bfcdba910c650d042d1340ed07d7a5a9a6f91880020800010820100000000000000007203e312045318042000c200080220077ffdf7fffef7dfec4be0a16959641b8048008c0d080648bbfaed3b7f962eb55bbce49cbad4aa2d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcb51552fbc8c705877c941c56855aef75d7b4f3e513d20984a3bc9ba41c98dca33cc974a23afa88d
  | 5, 0 => 0xff3701b3a5debb4b42e3151317b2cca5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x402
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_154 roots_154 4 s ws hint
  | 1 => checkCutEntry dom_444 roots_444 4 s ws hint
  | 2 => checkCutEntry dom_448 roots_448 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_449 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_154 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_444 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_448 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_449 goalM u ys) : RunD dom_449 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_449 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_449.map (· &&& dom_449)).sublists.all
  (rootCheck dom_449 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_449 roots_449 goal_449 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_449

theorem low_449 : Lower dom_449 roots_449 goal_449 6 := S_449.noCircuit

def dom_517 : Nat := 0xf000f000
def goal_517 : Nat := 0x4000e000
def roots_517 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_517
def pairsG : List (Nat × Nat) := [(12, 14), (12, 13), (28, 30), (29, 13), (31, 30), (31, 15), (12, 15), (12, 30), (29, 30), (28, 14), (28, 13), (29, 15), (31, 13), (31, 14), (28, 15), (29, 14)]
def r1sG : List Nat := [0xc, 0xc, 0x1c, 0x1d, 0x1f, 0x1f, 0xc, 0xc, 0x1d, 0x1c, 0x1c, 0x1d, 0x1f, 0x1f, 0x1c, 0x1d]
def r2sG : List Nat := [0xe, 0xd, 0x1e, 0xd, 0x1e, 0xf, 0xf, 0x1e, 0x1e, 0xe, 0xd, 0xf, 0xd, 0xe, 0xf, 0xe]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x1f1f1f0d0d0d, 0x1f1f1f0e0e0e]
def goalM : Nat := goal_517 &&& dom_517
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x96b3dd9c63325e5a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000c000c000a000a00050005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3c3030b93846c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x194ebf55c6aa395
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_517 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_517 goalM u ys) : RunD dom_517 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_517 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_517.map (· &&& dom_517)).sublists.all
  (rootCheck dom_517 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_517 roots_517 goal_517 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_517

theorem low_517 : Lower dom_517 roots_517 goal_517 4 := S_517.noCircuit

def dom_531 : Nat := 0xf0f00000
def goal_531 : Nat := 0x40e00000
def roots_531 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_531
def pairsG : List (Nat × Nat) := [(20, 22), (20, 21), (28, 30), (29, 21), (31, 30), (31, 23), (20, 23), (20, 30), (29, 30), (28, 22), (29, 23), (28, 21), (31, 22), (31, 21), (28, 23), (29, 22)]
def r1sG : List Nat := [0x14, 0x14, 0x1c, 0x1d, 0x1f, 0x1f, 0x14, 0x14, 0x1d, 0x1c, 0x1d, 0x1c, 0x1f, 0x1f, 0x1c, 0x1d]
def r2sG : List Nat := [0x16, 0x15, 0x1e, 0x15, 0x1e, 0x17, 0x17, 0x1e, 0x1e, 0x16, 0x17, 0x15, 0x16, 0x15, 0x17, 0x16]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d151515, 0x1f1f1f151515, 0x1f1f1f161616]
def goalM : Nat := goal_531 &&& dom_531
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8889920e2b3d9b74
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000c0c00000a0a0000050500000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3c3030b5384ac7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x194d7f56c6a9395
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_531 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_531 goalM u ys) : RunD dom_531 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_531 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_531.map (· &&& dom_531)).sublists.all
  (rootCheck dom_531 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_531 roots_531 goal_531 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_531

theorem low_531 : Lower dom_531 roots_531 goal_531 4 := S_531.noCircuit

def dom_535 : Nat := 0xf0f0f0f0
def goal_535 : Nat := 0x40e0e0c0
def roots_535 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_535 : Lower dom_535 roots_535 goal_535 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 12, 13)] (by decide +kernel) (by decide +kernel) low_185

def dom_536 : Nat := 0xf0f0f0f0
def goal_536 : Nat := 0x40e0e0c0
def roots_536 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_536
def pairsG : List (Nat × Nat) := [(5, 7), (4, 6), (5, 21), (12, 14), (5, 13), (20, 22), (12, 13), (20, 21), (28, 30), (29, 21), (29, 13), (31, 30), (31, 15), (31, 23), (12, 15), (4, 14), (20, 23), (5, 23), (4, 13), (4, 22), (20, 30), (5, 15), (4, 21), (12, 30), (4, 7), (12, 6), (29, 30), (20, 6), (28, 14), (28, 13), (28, 22), (29, 23), (28, 21), (5, 6), (29, 15), (31, 13), (31, 22), (31, 7), (31, 21), (31, 14), (4, 15), (4, 23), (4, 30), (28, 15), (20, 14), (28, 23), (5, 22), (5, 14), (20, 13), (12, 22), (12, 21), (20, 7), (12, 7), (29, 7), (28, 6), (29, 22), (29, 14), (31, 6), (5, 30), (20, 15), (12, 23), (28, 7), (29, 6)]
def r1sG : List Nat := [0x5, 0x4, 0x5, 0xc, 0x5, 0x14, 0xc, 0x14, 0x1c, 0x1d, 0x1d, 0x1f, 0x1f, 0x1f, 0xc, 0x4, 0x14, 0x5, 0x4, 0x4, 0x14, 0x5, 0x4, 0xc, 0x4, 0xc, 0x1d, 0x14, 0x1c, 0x1c, 0x1c, 0x1d, 0x1c, 0x5, 0x1d, 0x1f, 0x1f, 0x1f, 0x1f, 0x1f, 0x4, 0x4, 0x4, 0x1c, 0x14, 0x1c, 0x5, 0x5, 0x14, 0xc, 0xc, 0x14, 0xc, 0x1d, 0x1c, 0x1d, 0x1d, 0x1f, 0x5, 0x14, 0xc, 0x1c, 0x1d]
def r2sG : List Nat := [0x7, 0x6, 0x15, 0xe, 0xd, 0x16, 0xd, 0x15, 0x1e, 0x15, 0xd, 0x1e, 0xf, 0x17, 0xf, 0xe, 0x17, 0x17, 0xd, 0x16, 0x1e, 0xf, 0x15, 0x1e, 0x7, 0x6, 0x1e, 0x6, 0xe, 0xd, 0x16, 0x17, 0x15, 0x6, 0xf, 0xd, 0x16, 0x7, 0x15, 0xe, 0xf, 0x17, 0x1e, 0xf, 0xe, 0x17, 0x16, 0xe, 0xd, 0x16, 0x15, 0x7, 0x7, 0x7, 0x6, 0x16, 0xe, 0x6, 0x1e, 0xf, 0x17, 0x7, 0x6]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x1f1f1f060606, 0x1f1f1f070707, 0x1d1d1d0d0d0d]
def goalM : Nat := goal_536 &&& dom_536
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 12
  | 5 => 10
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb03b170e
  | 3, 0 => 0xc23896579ea48b99757312b53cf11c1a14ec91400276cdee
  | 4, 0 => 0xf7f74f36c15774629c6e7bd2899311bb759ec54a7455b04b6c88e1f15a4b077b48af943f2a8aa461234ab2080c135696
  | 5, 0 => 0x79a1652f7858503075e3c803749ab304603d73d034a84dde22ac4a731f23036a1980d9fb08b3756c
  | 6, 0 => 0xa2365c77a0ed4778
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1a72
  | 3, 0 => 0x18839c9e8372906a40cdc939a4e43
  | 4, 0 => 0xa4186492d0548ace3493101462c40461840493148462d004031273939684629284918624
  | 5, 0 => 0x1262c480930c249460c5aca306196516180a0944c349ca2c32d25161962c5a8ea08b1674
  | 6, 0 => 0x9458b4945864
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xe0e0c0c0e0c0e0c0e040e0c0c0c0c0c0a0a0a0a0a0a00000a000a00050f050f05050f0f05050505040c040c04040c0c03030303000f000f000a000a00000f0f0
  | 1 => 0xf0f0f000f0f0c0c0f0f00000f000f000f0000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x874001f908007c010e8003f21000f8021d0007e42001f00020000f8000038008f4181fd08447c2b0e8003f21000f8021d0007e42001f003c5fff037bffc1ff78bffe06f7ff83fee17cfc05ef7707a80000000000000000000000000000000fbfffe0fffff8ffe30275c0825fe02dc20060010011000a9416c70203eec05f
  | 1 => 0x7bff38fdfe917fe8d7d271fbf8227f41afa4e3f7f044fe839fb147efb403fa463e028fdf4003f00
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffdffefbff7f75fffeffefbfefff5ef7fdeedf3fde6ebdfffaffb6dfbbf92b707a56db42ceedaa40108906010c8a10400848610122a2877fef6f3dfdbabafdff7bb7cff79baf71f0b52497a6224abbfd7b596fcdd495effaddb65fb8d92b000a009240880da9cbf989cf2d2c8a9d81e1130c0a19142eb7999ae3b24d45b
  | 1 => 0x1d87ffddf4fffffcfffdffefbff7f75e52199947136cae90680cec61a5a6eac0400040004900900
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x801080400a10400284000081040018410006101001840000410100084100021010008400000004000000c0000020000004000000
  | 1 => 0x3008204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 21 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 21 0 = true)
def wireS (i : Nat) := if i < 21 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 21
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
  | 3 => 2
  | 4 => 18
  | 5 => 21
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x92b6e09e2fad139c
  | 4, 0 => 0xfa4efa93f9406435e4c4a548c71bfd81a2365c77a0ed477896da687379a1652f785850304d8ce8564b41be3d47ce724a35f162dd2a28fe62100a0fa30d5c6b9509dce604076a606d
  | 5, 0 => 0xf581f7e1e4c4a548dabc7596d9736097c63e0f6bb7a6b2f1b65d9df2a37f7176a2365c77a0ed477879484d276631d974618688cf42d251543974abdb35f162dd23f55f72206c18691c4af8cb13d3dbb50f06a2a1
  | 6, 0 => 0xc63e0f6ba37f717679484d2713d3dbb5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1f0
  | 4, 0 => 0x2624876b9296a16d128ad
  | 5, 0 => 0x4c009804000030002110000
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_185 roots_185 5 s ws hint
  | 1 => checkCutEntry dom_286 roots_286 5 s ws hint
  | 2 => checkCutEntry dom_517 roots_517 4 s ws hint
  | 3 => checkCutEntry dom_531 roots_531 4 s ws hint
  | 4 => checkCutEntry dom_535 roots_535 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_536 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_286 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_517 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_531 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_535 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_536 == dom_536) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_536 goalM u ys) : RunD dom_536 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_536 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
def RootG (s : Nat) := ((roots_536.map (· &&& dom_536)).sublists.all
  (rootCheck dom_536 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_536 roots_536 goal_536 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_536

theorem low_536 : Lower dom_536 roots_536 goal_536 7 := S_536.noCircuit

def dom_548 : Nat := 0xff
def goal_548 : Nat := 0xca
def roots_548 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_548
def pairsG : List (Nat × Nat) := [(5, 7), (4, 6), (0, 1), (2, 6), (2, 3), (5, 1), (0, 6), (0, 3), (2, 7), (4, 7), (2, 1), (5, 3), (4, 1), (5, 6), (0, 7), (4, 3)]
def r1sG : List Nat := [0x5, 0x4, 0x0, 0x2, 0x2, 0x5, 0x0, 0x0, 0x2, 0x4, 0x2, 0x5, 0x4, 0x5, 0x0, 0x4]
def r2sG : List Nat := [0x7, 0x6, 0x1, 0x6, 0x3, 0x1, 0x6, 0x3, 0x7, 0x7, 0x1, 0x3, 0x1, 0x6, 0x7, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505010101]
def goalM : Nat := goal_548 &&& dom_548
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944b9c4280c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0ccaa55
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba2305182821d7de
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x634bebdbdfb5204a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 8 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_548 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_548 goalM u ys) : RunD dom_548 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_548 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_548.map (· &&& dom_548)).sublists.all
  (rootCheck dom_548 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_548 roots_548 goal_548 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_548

theorem low_548 : Lower dom_548 roots_548 goal_548 4 := S_548.noCircuit

def dom_558 : Nat := 0xff00ff
def goal_558 : Nat := 0xea00ca
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_558 : Lower dom_558 roots_558 goal_558 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_548

def dom_580 : Nat := 0xff00ff00
def goal_580 : Nat := 0x4000e000
def roots_580 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_580 : Lower dom_580 roots_580 goal_580 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 9, 13)] (by decide +kernel) (by decide +kernel) low_517

def dom_591 : Nat := 0xffff
def goal_591 : Nat := 0xe0ca
def roots_591 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_591 : Lower dom_591 roots_591 goal_591 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_205

def dom_592 : Nat := 0xffff
def goal_592 : Nat := 0xe0ca
def roots_592 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_592
def pairsG : List (Nat × Nat) := [(11, 15), (5, 7), (10, 14), (4, 6), (0, 1), (2, 6), (12, 14), (5, 13), (12, 13), (2, 3), (9, 13), (9, 1), (5, 1), (11, 3), (8, 13), (2, 14), (12, 15), (9, 15), (0, 6), (10, 15), (4, 14), (4, 13), (0, 3), (2, 7), (5, 15), (8, 14), (4, 7), (2, 1), (12, 6), (5, 3), (4, 1), (11, 14), (10, 6), (10, 3), (11, 13), (9, 3), (8, 1), (5, 6), (11, 7), (11, 1), (0, 14), (4, 15), (2, 15), (0, 7), (8, 15), (0, 13), (9, 14), (8, 3), (5, 14), (9, 7), (8, 6), (10, 7), (10, 13), (4, 3), (12, 7), (11, 6), (10, 1), (12, 1), (0, 15), (8, 7), (2, 13), (9, 6), (12, 3)]
def r1sG : List Nat := [0xb, 0x5, 0xa, 0x4, 0x0, 0x2, 0xc, 0x5, 0xc, 0x2, 0x9, 0x9, 0x5, 0xb, 0x8, 0x2, 0xc, 0x9, 0x0, 0xa, 0x4, 0x4, 0x0, 0x2, 0x5, 0x8, 0x4, 0x2, 0xc, 0x5, 0x4, 0xb, 0xa, 0xa, 0xb, 0x9, 0x8, 0x5, 0xb, 0xb, 0x0, 0x4, 0x2, 0x0, 0x8, 0x0, 0x9, 0x8, 0x5, 0x9, 0x8, 0xa, 0xa, 0x4, 0xc, 0xb, 0xa, 0xc, 0x0, 0x8, 0x2, 0x9, 0xc]
def r2sG : List Nat := [0xf, 0x7, 0xe, 0x6, 0x1, 0x6, 0xe, 0xd, 0xd, 0x3, 0xd, 0x1, 0x1, 0x3, 0xd, 0xe, 0xf, 0xf, 0x6, 0xf, 0xe, 0xd, 0x3, 0x7, 0xf, 0xe, 0x7, 0x1, 0x6, 0x3, 0x1, 0xe, 0x6, 0x3, 0xd, 0x3, 0x1, 0x6, 0x7, 0x1, 0xe, 0xf, 0xf, 0x7, 0xf, 0xd, 0xe, 0x3, 0xe, 0x7, 0x6, 0x7, 0xd, 0x3, 0x7, 0x6, 0x1, 0x1, 0xf, 0x7, 0xd, 0x6, 0x3]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x90909010101, 0xb0b0b010101]
def goalM : Nat := goal_592 &&& dom_592
def NN : Nat → Nat
  | 3 => 1
  | 4 => 19
  | 5 => 23
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x18b8f5bc
  | 4, 0 => 0xfedf3ff0f5fcde9ff1701f9fe41535ded5cf9ca5d47dd4279a070b517c0bf21576d1613460c6296757c7af2f5285c19d4e3f0ca142d79e4b3b41dfa33a6ec18123c752a1180ef8c70674fe98
  | 5, 0 => 0xf1e6ef5edf9d1b5cdb2daeb8ceb40882b7f8049bb5844fabb4665a5aaa91a3359a7ddb1094c51dbf932486f18a44af288508595b7b9564e860cb5ad659359c2e5432cccc365e6ce43296c3062b82f5841b76bd5c1885c88616bd3049
  | 6, 0 => 0xd5ebc12657e3d3b00fdaabe9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x31423
  | 4, 0 => 0x356822026e3910138b96806ac8349c5ab02822c38d2716ac2a09b964404e2e3a026c5a501162d0809b0e44044e61a027139500d3906808ad064
  | 4, 1 => 0x2673110116a848062d434
  | 5, 0 => 0x9c60d3ace2d59141169c6936ad4459c5a71ace5169d41389cc808b568404da72252716ad6d38b56a09b16a49c5ab4ace2f6ad67169c8a08b5634
  | 5, 1 => 0x4e2c5a96b38b4ea09b56448b56a1a827161d2715a8cb69c5a75
  | 6, 0 => 0x27169d0138b56938b56a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xececcfcfccccc0c0aaaaa0a05f5f55ff5555333330300f0f00ff00aa005f000f
  | 1 => 0xfff0ffccffa0ff00fcfcf0f0f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x233209cf5311654ef67bf77e2b3bb8d48cc0263c44451128000000000000000410681d942047906000400808400420bfff7fefef7ff7bedf7dbf337ffdd3febef97e26bdfb86f9b99fece1dddd776a13081103a9888e53d9efddf8aceee3528425e40dbe925740004008084004208a101780267a411c14002d0008c48230
  | 1 => 0x1afff4bffdcedf73fdef6a6fcd45f7b2ebdfd0ffb30b7dc7d7bda1bf2416da8b4fe41b9ff6e6cfbe13081103a9888e54240000010010140
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf9fffedf6fffcfdfbfbf7fefff7ee9ff677efb5dbefd137accf5f61979f806fbef57dbcdbd6ff267168f91016ad160f1d2e0ddfd2a5d3e6befc9fbfed4ba7e410a8243242900d84c408251208176408081002001022c04320809a68403a10d7dd11f6f98874752daa2369b300e84b1d2405dbc221d1c4320809a68403a10
  | 1 => 0xf37dfd965eff17bfe7fffb7dbfff3f79c5b7f4487bbc5c72822ee0906778b8bf3fffdbedfff9fbde6fbfb2cbdfe2f794117704833bc5c5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x182062840c50808a1000c20618404308004101082000840c1080821000000600008000080000
  | 1 => 0x240818e103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 23 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 23 0 = true)
def wireS (i : Nat) := if i < 23 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 23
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 37
  | 5 => 38
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772f8c973bef4cd9e32f0b2ccd2ebcf1a94e66c6b73ded3484cdb2daeb8d5ebc126d57451dcd4b4163dcebe4779cddb5e09c3c81e4dbd39f22dbc66d40bb1c53f21b09eb07ca97136cfa83ac7d2a204fc8094c51dbf8310bfa380d7527a735118d26bcdad0859359c2e57e3d3b0520822814f75353f4f52d4a84b46e4b23c6d1ef539f01725200ce9f616bd30491312958c
  | 5, 0 => 0xfd8d7772f0d7591eef2c2d88d5ebc126cebe4779cd256008cb5d2961c97e7790c5e18434c43dd8e2c1c09c97b474b96b8f0928048de2995f86b51fb272d76f6072cf6ba86d68f1ca6d341afe6b76178962e8833361952de66054a88657e3d3b04020829239f01725366ccbf52c89b5bf2515589322bb94081dbc0474162f0a7b129291b90fdaabe90fd34cdd0c3cc1b207006be501200217
  | 6, 0 => 0xcb5d2961402082922515589322bb9408129291b9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb69d20431c6295e7629a739d8161d422a4693a04289604
  | 5, 0 => 0x25080020000001400000202a00100c01088000080000821
  | 6, 0 => 0x100000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_205 roots_205 5 s ws hint
  | 1 => checkCutEntry dom_320 roots_320 5 s ws hint
  | 2 => checkCutEntry dom_548 roots_548 4 s ws hint
  | 3 => checkCutEntry dom_591 roots_591 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_592 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_320 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_591 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_592 goalM u ys) : RunD dom_592 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_592 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_592.map (· &&& dom_592)).sublists.all
  (rootCheck dom_592 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_592 roots_592 goal_592 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_592

theorem low_592 : Lower dom_592 roots_592 goal_592 7 := S_592.noCircuit

def dom_602 : Nat := 0xffff0000
def goal_602 : Nat := 0x40ea0000
def roots_602 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_602 : Lower dom_602 roots_602 goal_602 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000, 20, 22)] (by decide +kernel) (by decide +kernel) low_444

def dom_607 : Nat := 0xffffffff
def goal_607 : Nat := 0x40eae0ca
def roots_607 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_607 : Lower dom_607 roots_607 goal_607 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_212

def dom_608 : Nat := 0xffffffff
def goal_608 : Nat := 0x40eae0ca
def roots_608 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_608
def pairsG : List (Nat × Nat) := [(11, 15), (5, 7), (18, 19), (10, 14), (4, 6), (5, 21), (0, 1), (16, 17), (2, 6), (12, 14), (5, 13), (26, 30), (20, 22), (12, 13), (2, 3), (20, 21), (18, 22), (28, 30), (9, 13), (9, 1), (29, 21), (29, 13), (31, 30), (27, 19), (31, 15), (5, 1), (25, 17), (31, 23), (11, 3), (2, 19), (16, 22), (8, 13), (2, 14), (12, 15), (18, 23), (9, 15), (24, 30), (0, 6), (16, 21), (10, 15), (4, 14), (20, 23), (18, 30), (5, 23), (10, 30), (4, 13), (4, 22), (0, 3), (2, 7), (20, 30), (0, 17), (16, 19), (5, 15), (4, 21), (2, 22), (12, 30), (8, 14), (4, 7), (2, 1), (27, 15), (26, 19), (24, 17), (12, 6), (29, 30), (5, 3), (26, 14), (20, 6), (25, 19), (4, 1), (11, 14), (5, 17), (27, 23), (10, 6), (11, 19), (18, 6), (28, 14), (28, 13), (28, 22), (18, 3), (29, 23), (10, 3), (20, 17), (25, 21), (11, 13), (9, 3), (26, 22), (8, 1), (16, 1), (28, 21), (5, 6), (29, 15), (11, 7), (9, 17), (25, 13), (18, 17), (27, 30), (31, 13), (31, 22), (25, 1), (29, 17), (31, 7), (11, 1), (31, 21), (27, 17), (31, 14), (27, 3), (31, 19), (0, 14), (2, 23), (4, 15), (0, 19), (8, 30), (16, 30), (4, 23), (2, 15), (0, 7), (2, 30), (0, 21), (8, 15), (4, 30), (0, 13), (0, 22), (16, 23), (9, 14), (10, 19), (24, 13), (24, 22), (25, 23)]
def r1sG : List Nat := [0xb, 0x5, 0x12, 0xa, 0x4, 0x5, 0x0, 0x10, 0x2, 0xc, 0x5, 0x1a, 0x14, 0xc, 0x2, 0x14, 0x12, 0x1c, 0x9, 0x9, 0x1d, 0x1d, 0x1f, 0x1b, 0x1f, 0x5, 0x19, 0x1f, 0xb, 0x2, 0x10, 0x8, 0x2, 0xc, 0x12, 0x9, 0x18, 0x0, 0x10, 0xa, 0x4, 0x14, 0x12, 0x5, 0xa, 0x4, 0x4, 0x0, 0x2, 0x14, 0x0, 0x10, 0x5, 0x4, 0x2, 0xc, 0x8, 0x4, 0x2, 0x1b, 0x1a, 0x18, 0xc, 0x1d, 0x5, 0x1a, 0x14, 0x19, 0x4, 0xb, 0x5, 0x1b, 0xa, 0xb, 0x12, 0x1c, 0x1c, 0x1c, 0x12, 0x1d, 0xa, 0x14, 0x19, 0xb, 0x9, 0x1a, 0x8, 0x10, 0x1c, 0x5, 0x1d, 0xb, 0x9, 0x19, 0x12, 0x1b, 0x1f, 0x1f, 0x19, 0x1d, 0x1f, 0xb, 0x1f, 0x1b, 0x1f, 0x1b, 0x1f, 0x0, 0x2, 0x4, 0x0, 0x8, 0x10, 0x4, 0x2, 0x0, 0x2, 0x0, 0x8, 0x4, 0x0, 0x0, 0x10, 0x9, 0xa, 0x18, 0x18, 0x19]
def r2sG : List Nat := [0xf, 0x7, 0x13, 0xe, 0x6, 0x15, 0x1, 0x11, 0x6, 0xe, 0xd, 0x1e, 0x16, 0xd, 0x3, 0x15, 0x16, 0x1e, 0xd, 0x1, 0x15, 0xd, 0x1e, 0x13, 0xf, 0x1, 0x11, 0x17, 0x3, 0x13, 0x16, 0xd, 0xe, 0xf, 0x17, 0xf, 0x1e, 0x6, 0x15, 0xf, 0xe, 0x17, 0x1e, 0x17, 0x1e, 0xd, 0x16, 0x3, 0x7, 0x1e, 0x11, 0x13, 0xf, 0x15, 0x16, 0x1e, 0xe, 0x7, 0x1, 0xf, 0x13, 0x11, 0x6, 0x1e, 0x3, 0xe, 0x6, 0x13, 0x1, 0xe, 0x11, 0x17, 0x6, 0x13, 0x6, 0xe, 0xd, 0x16, 0x3, 0x17, 0x3, 0x11, 0x15, 0xd, 0x3, 0x16, 0x1, 0x1, 0x15, 0x6, 0xf, 0x7, 0x11, 0xd, 0x11, 0x1e, 0xd, 0x16, 0x1, 0x11, 0x7, 0x1, 0x15, 0x11, 0xe, 0x3, 0x13, 0xe, 0x17, 0xf, 0x13, 0x1e, 0x1e, 0x17, 0xf, 0x7, 0x1e, 0x15, 0xf, 0x1e, 0xd, 0x16, 0x17, 0xe, 0x13, 0xd, 0x16, 0x17]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x90909010101, 0xb0b0b010101]
def goalM : Nat := goal_608 &&& dom_608
def NN : Nat → Nat
  | 4 => 17
  | 5 => 120
  | 6 => 325
  | 7 => 125
  | 8 => 17
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe87440d8dfd7ca00b738a27ab21231c4af1c473fac40e2bc931bd0a28cb38d28883a92fb77bd452d7715f649729634236bd22caa4e0da0e445da57eb44a9c1930efbeaff
  | 5, 0 => 0x9b82fd979b5e0ac19ae4fc2e9ad4908298f44b6e985084e096c1bc71937b0fe492f5b333929088a08e7f073389393fec88934ac983fdf8268293aaff7fbcffe57aad878d7559f51974edfbad74d53719718debdb6f3d926d6eee563e6ea2f9f56a475f3969b5a64d6870e13861192f755fce8e455e0ada165defd22b5a9791bc580ab8e44f4bcf1e4ec7111e4d8488bd486d56274381f51a3d98812d387a07ef3875bd4231ad68aa3133afb230e0b9262db9676b2d8248312c37a7012bc302b126f23a51264bea97249dd21b246748591c95e4681c3743d719878f091852905e145d3617131294e7126797470d18ccaa0a84fd930a2a1af40418f971009638fb
  | 5, 1 => 0xfd900baffb3ba379fb391a5bfb1da387f8575bbef850318af5c358b2f3abc598f270b0bff0d06115e8fefd24e7432b93e6347b58e3a2515ae37db5cfe2eb3e3fe2b79d97e0c6ecd7e06f6070deaed865de7dee17dd6da318dc6c9021d8ee7c96d7ab4efbd65a24ddd505d0eed464a26ed1430cc0cfd9eb0acf552d0accca1154cb720739ca1ddc2ac82596c1c71bbd60c71692bbc215ee77bf52c714bcc09d16bc4cc386b6759b5eb61136e8b6078d35b1d3aab5b1af9fe1b184fc75b061ab03afe6ce8baded65b2ab34e6c5ab30f1c3a40fb62fa0bbad889c07c87c9bcfaff1
  | 6, 0 => 0x2d20a0642cd63ba52bf1e0f12b8bef982ac3f9b12a4be9df2877e84c2869e83e2831cfb327471bf026715de125566b3023d2dba621fd217121f5cb9a20e57bd42011e017200ae3ce1fdd2fa61f3338981e60d15c1d8beb3d1d85073f1cddd1841cce031f1c15f5f71ae126f51acb54c71a686c9517e1c8d317353eb4168cdff31614ba9014f56a8b14a24d1e1485d7311434b78c13f0992912b3d67911f60c6911f3ad3310e9d43d0f0ce7dc0e5f278c0e5a4d610df4d7b40cc8dd620cc8b49f0cb5151a0c14f5d50ba61114088c8229078ffb00067d560106525fae057dc99d04aac46d0470d53b043c24ca03e2456d0304abf701bc14db01501b6f0123ab7c
  | 6, 1 => 0x58b8029957acfc3f572d800657048efe55dd4111546db7da53f9558e4fe384424fa50e8c4f60f0294f147bec4eb8eefa4e8867bc4e780e394e0d99244da733604c6e93104b36cd4d4ad5aabb4978468148f4204848a877ca47b0a94c470d064d455c41164525b7544489945a43ef74d74222aac04172ab26409afff03fc898b43f95ebbf3f0b07ae3efa01d13e047bc03e0452fd3d5453633cffb4163c22e08b3ad443743ab073193a4f857438b94b3a38584ab237b700d3378dfe0c378ab612366c5fa3360133d332d7035d3289e929321615ca30e4b5d73084056f30822e5a307af9542fcf1b162fc1ad942f30798a2e9aa8242e66b1202e307bf72dd73ba5
  | 6, 2 => 0x8c1e3db58bbfcb4f8b90515a8b86d9e98a48a3ef891a9e158790a3f787903cd286a7244d860be5898270e16c8227ff8681d79e7080ddd3b3808cfd407f578e817d12b4f97ceff8cb7cdb95bf7c4211f37c1149197b66920d763ce70375611ce67507507c73c8a1b272a599da721e8b486d3f55556d1f6a6b6c4f30ed6c10cd336bef31f66b3f72166a6faf3568ce3b9568c5e9e468c59cc36635fbe3663372c5661d0b926554e91f650a0f8a64952b246412a1bb63b683a56351b428623f71866208524c60fd4bf260c6c23060c0382e60bdb11c5ff03dda5f6c1a555f4332a65f4013645e2e75555ce091215c3c0acc5a52c6e959c0120a58f55e3f58ef21d3
  | 6, 3 => 0xc305114ec1affff0c159e625c0b5dda2c00ce404c005b32cbf8eec64be9297acbcc63777bc55e187bb655c14ba1b872db90ef3dbb84becbfb71c290bb4b10ff1b2ea0fdab2b16c8fb194ffe4b0cb377ab0727d03b05d3702af4e0784af3391a8adf88df8ad3c2c6daa0f5366a98d5a97a8f8042aa892d997a6b6bb62a5e9aecba4e4dd69a3746059a3290410a1a574869ff071979fa7b4779e7a7c519d78a94c9d2ad0549cf6eb539c2e081c998c5a7598b3bfd5987ca09b96bd5b1b96a2d67c96a0826696648c2995b461b39530690a9428599993173b5d9290e431914d98118f982a858f1d9bd78e8731c38e1c2f7f8d56f94e8cfcd4808cf1cebb8cce682b
  | 6, 4 => 0xfdf00b9dfc2634a2fb760a2cfb1cf85dfb0519b7f881c38ef76bd6d6f7687644f7386645f6a7c1a1f517a149f4d300faf333b5c6f3273d6fefeb662fef4cd18bee248ebfebcd8e02eafba579eadc4b25eaad2e7de9e36613e99f47b0e73776aae6f9b17ee6d18551e61b09ffe46cd8a6e3fa535ce2d45d72e1ae1b61e16d7a84e0e5c8e7e06f3006df640edbde43642adbadeee0db1c88f3d931f61ed908a030d87bc4add8674253d792aaead72006f9d57dd89ad541b7a3d4affeb7d2944cb7d210d966d0cc169ed095f729cfe414dcce87925dcd3a3115cd191774cc1387dfcb58a6a2cae5ccdeca210bcac93a6d6dc909662dc4ce252ac38100cdc30d3bde
  | 6, 5 => 0xfff81154ff401c19febcb6b9fe75cf73fe75684e
  | 7, 0 => 0x9d4bf3ff9d0080ee9bbcfe5f9abc05fe992ad461991b353f9546424993788b2f92b47f70922a2e5090d2f4fd8cf1d9728ad78810887f5fa987d829ee87104e61839a86077f95d588770f4e3f764585d56f89a1c16f367d346c3d0aee6af269be656abff264c9621563f4caac62ecbb3b6011f9b35e2e0e305d129b915915558a56c7e66c56832b8c556b85ef5497ea324f6731104c67d2ee49285739428d03543b26db903a03d3b82f8b23d22e079448298cf01629590b1529014be2281e720c27b9bfe12515df97221681751e69702e1e2551cb1b7fbb991b578f6c1b25f3a918805d7714db3e8413f25c940a03e2b50974d4bb087301b6019d2ee6002ac174
  | 7, 1 => 0xff07b99cf9818a2df93a33a8f85151b8f414f67ff16c2f4cf12017d5f1063df3eea19148ed2257f0ecd1f6daeba23326ea902df2e77019f5e631ca24e5577e01e5514195e366aec0e251e373e05b7550dd18e3b2dc072e4eda6fb8e6d96ae784d36f260fd1814d14d122345cceef2316cd39c9f0cd02aab6cbf7a45ccaea9644ca6672bfca3a6bcec9b67325c7366336c4ba6a74c3f01dcec3efb6a9c0662372bce62531ba91efa4b982c026b8a18bcab6ae09a1b0569980af19960baeff2d8ead5db9eead551b1cac73ffd9ac6d0390ab95585aaac2f11ea9e72701a84f12f2a84eabcda72ba3f5a2b1593da0d53b08a096d74e
  | 8, 0 => 0xea902df2e39fa026e0fa09f4d7376358ceef2316b41bdfa3aacb8ff092b4184b599be9b2569c8b905051d66b34b0cb8f338dc3b7258c480e21a8620b1f16380d14e17f6b
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x60b0d84496e1604496b960f460b04024605c404460b0304496cd72b4aac16084608c305472b1204496fd72c4a2c0e06480b9608496e56044608d00645cb0a084
  | 4, 1 => 0x70b12044
  | 5, 0 => 0xa321cac36b2e42c260d643d586c2ac866b0d84590b0d940aa0182c4811242c28201ad190ccb06590c16060ab4642c26196443666c32d190b0d90560b11a010b4642c484566cb60b022cb60b12045
  | 5, 1 => 0x965ca0a0ab221ac28196443669032cb90ed6205ab2d82c38a025ae5851182c46202acb90e16055a2ccd8a0cb4582c3821642c484c2acb66b96ac558505080ab21817101568c82e4c42c8586ca855
  | 5, 2 => 0x910deac10b4561414196acb90b0a2d166905065a320d940cb2e0335cb168c870b042c85850404596f560a0ab21c2c481564432e5042c860b0d855a32161b26b2182c100d6443589082ac4c505085
  | 5, 3 => 0x7ab120a0aa019ae582128c8465032cb60b040459720b9408b46438586d59ac14182aac4850505590ccd860ab4582310196897282842c8668d006596b0a0a06b456242029404b80b9624b66b96085
  | 5, 4 => 0x90cd1860aa0182c101128c8606c32d19721612590ed6240ab465c85eb167cb66b962d190cce065665c5080ab4642428196443586caacb90f56045910deac36b45eac14216443586ca2cb90b0a025
  | 5, 5 => 0x90cd60608b425b35cb165b362b01ac85890a045a2b0d9514b216140c15643348182ad590cd608590b09880ab45eac362965b05880e2cb90e56055a32d8230cb4561b28296acb60b11a80ab2d82c4
  | 5, 6 => 0xa3218240cb219971011641728202ad190b1212596c162304a025b0580919ac36282ad190bd624501458230c8025b02e1119ac14201acb84cd604590b12100ab5e8b05821643d589022d197216115
  | 5, 7 => 0xa321cac10b21eac101565b058702ad19721d2c590e56240ab21626262165c82e4c2ac866b04025
  | 6, 0 => 0x97219ac4071a43358203056a32e4334619a5c886cd6256a3219ac365980517ab120a5b1465c85851a84886cd6086a3219ac4801a5c85898a08696cd6241415aacb90cd6236a3222335821805166b0506501565c866b165c868cd6036
  | 6, 1 => 0x910dbb35821804b66b05035910d9ac4821abd196c16236b7465c82e51acd196ccb8a6a32e4335859a5c882cd6036015e8cb60b168cb911d6146a32e43e58a9a74b90cd6206b1465c87ab1a8cb66b0500697221b3586da8cb90b0f146
  | 6, 2 => 0x121626282168ce9721614600cd624141568cb90b0a066a32e42c3851a8cb90c162a6012e4172815644166b12056014643b589165c860b040560145997142168cb90b09886a342433586da8c882ccb8869721ab35811add166b120a6
  | 6, 3 => 0xa32e42c2839804b90b13135a9465b35829a8d066b0508697219ac4609a5c8588ca056a32e4335831804886cd61b5012e4335809405190cd1865b7465c87ab1804b90ccb845a32e4332e1dabd190cd6086a12d9ac4c29ad5190cd6086
  | 6, 4 => 0x14642c2621684b90cd6046a32d9ac3629a8cb90cd60d601465c872b168c866b15086a94642c2821a5c878cd6206a3219b25821a84b910d9976012e43d581568c860b04066a32d9ac4a29add190c1608697219ac3c15a8cb90b12106
  | 6, 5 => 0xb14643d5891804b60b11a05a32e4335861a44366b121b6a3216243c51a5c85890a056a321eb85891a8b766b05086014642c281968b3589050860146433481968c866b13886a32e4172821804860b04055b14642c4851a8cb91119ac6
  | 6, 6 => 0x992e433580dad5197219976b1465c860b1805190b12105972182c4c21a6cb90cd6046a32e4395891a8cb90b0a0069721eac4815a5c866b12046a32d9ac5029a8c866b12166a33a4335879a74b90cd605697219ac0c15a5c866b0e056
  | 6, 7 => 0xb7465c8605dadd190f56246a32d82c4679a5c886b0a086a3425b32e29add19721f2c60146417282168cb90cd61f6b74642c4851acd166b120a690cd6234021a8c866b1201697219ac1c15805166b0d8a5012e42c280d643d66b12056
  | 6, 8 => 0x12e4302e1540487ab1205501219ac481168c8588ca08601465c82e4d65c884cd605690cd6243c15a8c866b1207697220ac2815ac5190cd6086a32e44566b1804866b03055a32e4335889a5c8665c4056012162428156dd196b0a0a6
  | 6, 9 => 0xa32e42c3651a84886cd6246a33a5b0588dadd196c16236a3223b35821a8cb60b119c6014643d5821405196c161c5a32e4335825a8cb95219976a9465c85851804860b13085a2cd6243629a8cb90c1606601464395891404b58505055
  | 6, 10 => 0xa32d6141421ab5190cd6246a32e4302e21a8c87acd61b6b1464305891a5c866b130e6a3219ac38218048665c4055a9464305821a8c85890a08601221ac2821404b60b11855a32e433589da8c858504076a3223335821add190ccb886
  | 6, 11 => 0x97220ac4c51acd190cd6066a32e4305801a44366b0406697219ac100da5c866b12856b146433586d805190b0d945b5464335891a84866b04056a32e4335865a433588c4056972182c4815a8cb90cd60b6a32e42c484d805190c16065
  | 6, 12 => 0xa32e446665da8c884cd6086a3220ac2821a43358904056b7464305891a8cb911d9976012e430580d68d066b120a6014643d586d404b5898a0a590cd6080e15a8c88acd624697219ac3615aacb90cd61c6a32d82c4621a5c884cd6266
  | 6, 13 => 0xb3464332e2180519721c2c5012e42c281168cb90b0a076a32d9ac5429add190cd61b696cd60a1015804860b12055a3216243651804b910cb945014642c484d6a5190cd606601456141421405190c0b885014642c3655643766b04056
  | 6, 14 => 0xa1219ac4c21aa5190ccb886a2cd60a1019add166b05086a32e430586da84b90ccb856a32e4332e39804b910deac5a3219ac3a21a95190cd6066a32e5335829aa51972182c601219ac3615405160b11885a32e333588d804866b04035
  | 6, 15 => 0x146597282968cb90cd6296a321c335891a8cb9109997697221b35819a8cb9104b946a3219ac4a21a4335890d85697221ac4851a8cb90cd61a690cd626101d803358284055a32e4385891a8c860b1208691059ac1015a9d190cd6086
  | 6, 16 => 0xa3223335891a8cb84cd6236a5464335821800096cd72c4a3223b35891ac5196cd60a6910deb35891805190c161b596cd6261421a8c86ccd6066af465c85851a8cb90ccb806b5465c85851a5c886f5624690dd9ac4c21a5c866b03856
  | 6, 17 => 0xa12e433580d804886f5624597219ac1011a8c86ecd606601221b358196dd196ccb8a697221b32e21a8cb90b15146b346433586d804886b1214597216141015a8c8668c4066a3219ac5021805196f560a5014643858916cd490cd6086
  | 6, 18 => 0xa32e43b588da84866b1205600025b0581128cb7ab120a6a3216141019add190b0a086b3459ac1421aa519721997600cd626142168d090ccb886a32d9ac1419804b665c505591059ac4c21a8cb5890a0a6a32182c486da5c882ccb856
  | 6, 19 => 0x146433361968c884cd6246a3220ac4851a5c866b101e601219ac101168cb90cd6216a9459ac1421a8c86eccb88697216234051add197216136a12d9ac1415804886ccb8850121614101568bd66b120a697219ac4c1da8c8665c4076
  | 6, 20 => 0x4b90b09855a32d9971421a8c882cd6066b1459ac482980515890a0a5
  | 7, 0 => 0x25c858502a8001459ac1421405191059ac10c02dd19721614601668cb66b05300012d9ac4c294051a12e4332ed668cb91059ac7012e44166b13300b34643358918000a3219ac36a028cb90cd628601465b35828430001464305891405190dd9ac10c028c866b12086
  | 7, 1 => 0x14684866b12300af465c866b1805aa32e43358c0004b90b1314500028cb665c5280a32e441665d804b910d9ac48c028cb90b0a086a3425c866b12380a12e44366b1800097219ac08a028cb90cd607601464335890db00012e443665d6dd197223b358f4684b90cd6237
  | 7, 2 => 0x12e433588d030001219ac1015405190cd6080cc02dd190cd608601465ca90cd6300a32d9ac48298000972182c0aa000519721613501465c866b1530001221b35891404b90cd6080ac02dd1972182c6014684b66b05300014642c282168d097220b358f5e8cb90cd6237
  | 7, 3 => 0x1465c88ecd63519721eb35891e8cb90cd6233ce000519721eac501465c866b0f300012e43058994051972162328d668cb90cd608701628cb90cd6351972644166b1c04b90cd62610d6a8cb91059ac700028b35890528001465c82e51405191059ac48c028cb90c16086
  | 7, 4 => 0x1465c87ab12300b3464335821a8ce97219ac46f6e8cb90cd6237a32e433588ce38001219ac4c2140519d2e43358c028cb90cd606601465c866b0e300012e4332e156c5197219ac48e028cb90b1214600025c886b0a280014643058214051972233358c02dd197219976
  | 7, 5 => 0x28cb90c0ba80014643d58914051972213358c028c866b121e601465c882b0a30097219ac48158000a3219ac0ca028cb90ccb88601628c866b12300014642c48516dd197219ac48e02a5190cd608601425c866b02b00a32e4335839805190f59ac48c025c866b11856
  | 7, 6 => 0x1425c866b13359a32e433588dc00090cd6240aa02dd196cd60a6012e44366b0435ba32e44166b1c000a32199710a0005196c16235016e8c866b12300012e433580d4059a32e4332ec028cb90cd6006a32e433588c43d19721e33588dc05197219ac10c0005196b0a0a5
  | 7, 7 => 0x4886cd6085014643358203b59a32e4335891c05197219ac36c028cb90cd625601528cb90cd635ba32e43358a9c051a1219ac10c0004b66b050550146433588c4300a32e4305891804b91059ac0ac0005190cd6085
  | 8, 0 => 0xb3465c866b1804b90cd626501465c860b168cb90cd6086012e43358156dd197219ac601465c85851405196cd60a5a32e44166b1805190cd6245a32e4335891804b910d9ac5a3425c866b1a8cb90cd623601465c866b1405197219975
  | 8, 1 => 0x5190cd6085
  | 9, 0 => 0x5197219ac5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x101030300fff0fff0f3f0f3f0f0f3f3f0f0f0fff0f0f0f0f0aaa0aaa00ff00ff00f000f000aa00aa0000ffff0000f0f00000aaaa0000a0a0000055ff000000ff
  | 1 => 0xa080a080a000a00088aa88aa5f5f5f5f55ff55ff5577557755557777555555ff5555555550f050f044cc44cc33333333303030301f3f1f3f153f153f11331133
  | 2 => 0xba30ba30afaf0f0faf000f00aaaaaaaaaaaaaa0aaaaaaa00aaaaa000aaaa8888aaaa00aaaaaa0000aa88aa88aa00aa00a0a0a0a0a0a0a000a0a08080a0a00000
  | 3 => 0xefcccfcceeeeeecceecceeccecececececcceccceaeaeac0eac0eac0e0c0e0c0ccffccffcceecceeccccfcfccccceeeeccccccccc0f0c0f0c0c0e0e0c0c0c0c0
  | 4 => 0xffafff0fffa0ffa0ff00fff0ff00ffaaff00ff00ff00cc00fcccfcccf0f0f0f0f0f0f000f0f0c0c0f0f0a000f0f000f0f0f00000f0c0f0c0f000f000efefcfcf
  | 5 => 0xffffff00fffff000ffffccccffffaa00ffffa0a0ffffa000ffff5f5fffff00ffffff00f0ffff00aaffff0000ffccffcc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8220000302385542b26b020202b632fffffaa4faff47ff3f7ffffdf68dddfffffffaa4faff47ff3f7ffffdf68dddfffffffaa4fafd47fb7ffdfdfff68d6ffffffffaa4fafd47fb3f7dfdfdf68d4dffff7ddaa4f8fd47aa3d4d94fdf48d49cd880002a4ba1c02e908100808168c042307bf780042824455067fef656201d5f6008220000202005502326b0002009432000000000200004100100800020004221bfef8201a59037147f5f9abb20c677b008220000200005142b0690202002632080000201a18026100100808120c04230000000002000041001008000200042213fef8000241015147f5f9a3a200677a03be7800020000510675e92122004572
  | 1 => 0x55b0400800080000000097000000000055b040080008000000009700000000007f38a0802e1081008001bc00423fffffaa4f9ff7fbe7feff7fff48ffbdd77fff80043e37d5777fffff7e203fffe77fff80043e37d5777fffff7e203fffe7ffff80053f37d5777ffffffe20ffffe77fff80043e37d5777fffff7e203fffe77fff80041e37d1677eff7f7e003fbdc008220000302385542b26b020202b6321014100040214502144114852001490cefebe80c37d6b85de3beeb7ac63eb6f2008220080702b855c2b26b020232b632fffffaa4fbff7fff7ffffffff68fffff77fff80043e37d5777fffff7e203fffe67ebe80003c2385563beeb72c202b6f2
  | 2 => 0x888227ffbf1ebafdcab26b0a1ffeb633ff7ddffffcfdc7aabd4d94fdfdfd49cdf84087ffbc7d83aab90010989dfc0809880007ffbe1c82e9881008081ffc0423880007ffbc1c82a8880000081dfc0001880007ffbc1c82a8880000081dfc0001800007dfa4048088880000000df00000800007ffac0c82a8880000001df00001800007dfa60480c9881008000ff00422800007dfa4048088880000000df00000880007ffbc1c82a8880000081dfc0001880007ffbc1c82a8880000081dfc00010000055b06008041801008000b7004220000055b0400800080000000097000000000055b0400800080000000097000000000055b040080008000000009700000
  | 3 => 0xf85497fffc7dc7aabd41149dbdfd490d981417fffc3dc7aa9c41148d3dfd490d981417fffc3dc7aa9c41148d3dfd490d101417fbce29c7e39c511c853bf14d2f101417fbcc29c7a29c41148539f1490d880007ffbc1c82a8880000081dfc0001880007ffbc1c82a8880000081dfc00010000055b04008000800000000970000017bf7ff3caab47f71e7fffe57bc1ddff101417f3ca2947e31c511c853bc14d2f109637f3ca2947f35ef17d873bc16f3f181417f3da3947e31c511c8d3bcd4d2f101417f3c82947a21c41148539c1490d008225530202005502326b000b4094320000055302000041001008000b40042200000553000000000000000009400000
  | 4 => 0xff7ddffffdfdffaafdcd94fffdff6bcdf84087ffbf7dbbebf990189a9ffe2e2bf8c2a7ffbf7dbbfbfbb0799a9ffe2e3bf84087ffbf7dbbebf990189a9ffe2e2bf84087ffbd7dbbaaf980109a9dfe2a09f00007ffad2dbbaab80010901df20809101417fbcd29ffa2dcc1148739f36b0d0082255b0702b855c2b26b020b72b6320000055b0502b804c08202020972b2000000055b0502b80480020200097290000000055b0502b80480020200097290000082255b0702b85582326b000b7294320000055b0502b80480020200097290000000055b0500b800c0800002097222000000055b0500b800c080000209722200ff7ddffffcfdc7aabd4d94fdfdfd49cd
  | 5 => 0xfc4187fffdffffaef98a16deddffba8de40107dfe5a6fc8ef88a06564df3ba84f41517ffedafffaebc4b16d57df3d98dec0107fffdbefeaeb80a065c5dff9885e40107dfe7a6fccfb81a0e544ff39ca6e40107dfe5a6fc8eb80a06544df39884fffffffffdffffbeffeff7fffdfffbdde7bf7fdfe7a6fcdfbe7fef756ff3ddf6e48327dfe7a6fcdfba3a6f544ff39cb6e40107dfe7a6fccfb81a0e544ff39ca6e40107dfe5a6fc8eb80a06544df39884f85497fffd7dffaafdc1149fbdff6b0d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x21000001200810000000200080242400d62a56fe5bf7e7dd766dca647e99d1f6102046ec51d74259342c80403698c0e4310046ad70db5259340ca000b6ac64c4100846bc5ad3475d760d8020368841d6100046ac50d34259340c8000368840c4942a56fc59d7c2d9362d8a443e98c0e6d62a56fe5bf7e7dd766dca647e99d1f6c62a10520b24a58442614a6448119132942a56fc59d7c2d9362d8a443e98c0e6294c2b352ed95d374f11a1ab932c675b294c29112e081d264b1121ab8124271b214c22352cd950110e11a08a932c6443214c20112c0810000a11208a8124240308080b340ad14d37470181211208435a000802340ad145154601802012084152
  | 1 => 0xa54e30112c0890800a112a8e8924240321442001240810000810208a81242401946e76fc5dd7c2d93e3d8ace3f98c0e75a91cfaed2f36f7ff5ced53176cb5bdcdebbdffedbf7effff7efdf757edbdbfe4ab189eed3e62d76e5e65571465b9bf86b918927a2e83d36c5c27531c26f3f584a998b368af16d37c7c3d531524b5b5a4a91890282202d26c1c2553140431b18cebb99528b24ada6c3e35f7548539b3ade9bdf128a31efafd3cbdf3578c35b1e212000ed71ce105024242040863ca4e021200041210c1000002020408034a420102046ec51d74259342c80403698c0e4102046ec51d74259342c80403698c0e4002000ec51c6005024240040061880e0
  | 2 => 0x21642041250c1000083020ca8134a421942256ec51d7c2d9342c8a443e98c0e400000000000000000000000000000000b56e76fd7ddfd2d93e3daacebfbce4e7b56676ed75dfd2d93c3caacebfbce4e5b56674c9750e92c8383c2aceadb4a4a5b56674c9750e92c8383c2aceadb4a4a5946e76d85d17c2c93a3d8ace3d90c0a7942a56fc59d7c2d9362d8a443e98c0e6942254c8510682c8302c0a442c9080a4b54e76112c19d2891a19aa8eb9a4640721442001240810000810208a81242401a56e30512d0c90800a312ace8934a423a5663041250c908008302ace8934a421846e30500d0480800a310ace09108023842210400104808000200a4408108020
  | 3 => 0xdedfff128e31efafdbdbdfbf79c35b1fffffffdbff3fffeffbfffffffdf7ffbfffdfff13ae39ffafdbdbffbff9e77f1fffffff53af3dffafdbfbfffff9f7ff3fffdfff13ae39ffafdbdbffbff9e77f1ffffffddbff2ebfeefbff7fffedf7bfbfefdfb913ae28bda6cbd37fbfc9673f1befdfb913ae28bda6cbd37fbfc9673f1bdefffffedff7efffffffdfff7fdbdbffdefffffedff7efffffffdfff7fdbdbffffdfff13ae39ffafdbdbffbff9e77f1fffdfff37aef9ffbfdfdbffbffbef7f5fdedfff128e31efafdbdbdfbf79c35b1fceffb9528f24ada6cbf35fff49539b3befdfb913ae28bda6cbd37fbfc9673f1bcedfb9128e20ada6cbd35fbf49431b1b
  | 4 => 0xbdf7ffedf5dfdafbbdbebfdfbffeeeedadffb951ad0c98a28bb33fdf8976ae2b29dda911ae081d26cb9335bb81662f1b29ddab35acd958338f93b59b936e6e4b29d5a901a40818228992359b81662e0908d5a900840008228992159b01420a09ffdfff13ae39ffafdbdbffbff9e77f1fefffb953af2cbda6cbf37fffc977bf3beff7b943a52cb8a289f27fdfc977be29ceffb9528f24ada6cbf35fff49539b3be7f7b043a52cb08088f27edec977bc21c6bb90528b24a584c2e35e7448539932c6b390428124a08080e25e5448539820efdfb913ae28bda6cbd37fbfc9673f1b29d5a901a40818228992359b81662e09defffffedff7efffffffdfff7fdbdbff
  | 5 => 0xfff7fdcbf52ebaeab9fe7fdfedf7beadfff7fdcbf52ebaeab9fe7fdfedf7beaddeffffdadf37efeffbffdfff7dd3dbbff7f7f4cbf52eb2c8b8fe7edeedf7bca5f7fff4dbfd2eb2c8baff7edeedf7bca7f7f7f4cbf52eb2c8b8fe7edeedf7bca5deb3dfeed3f7effff5eedf757edbdbfcd6bbd6fedbf7e7ddf6efde747edbd9f6d6bbd4dadb26a7ccf2ef5e746cd399b6d6bbd6fed9f7e2d9b6efde547edbd8e6d6b3d4cad126a2c8b0ee5e546cd398a4ffdfff13ae39ffafdbdbffbff9e77f1f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208000000008420000000420c000000210300000010810000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488180000024400000001021000000081060000004081800000204080000010202000000610800000030830000001840c000000c2040000006101000000308000000010420000000820c0000004101
  | 2 => 0x708080000038400000001a210000000d103000000688000000030420000001820c000000c1030000006081000000304040000014210000000a1060000005081800000284080000014202000000a100
  | 3 => 0x26080800001304000000092206000004910000000240840000012041c000009020c000004810100000240800000004842000000222100000010108000000708400000038418000001c206000000e102
  | 4 => 0x4808400000234420000011a206000008d101000004688000000230420000011820c000008c101000002888400000134420000009a20c000004d103000002688000000130420000009820c000004c102
  | 5 => 0xc01100800060088000001120410000084c201000042610000002120820000109040c00008122080000407104000020388180001018406000080620800004031030000034442000001a02100000091108
  | 6 => 0xc0910400006040820000301c410000180e2060000c07100800060348000003018410000180c2060000c0610180006030804000301440200018092000000c041018000602080400030084000001802203
  | 7 => 0x14061008000a024800000500c410000280620600014031018000a0188000005008402000280420000014011040000a008818000500440600028022010001401100000091308000003120410000184c200
  | 8 => 0x1c011018000e0088040007004400000304820800018241030000a1308040005098400000281220800014081040000a038820000501c40c000280e20100014069000000a030820000501840c000280c203
  | 9 => 0x200510180010028804000801440000038902080001c241040000e1208180007020410000380a2030001c051000000e024800000701040600038082010001c031018000e01880000070084020003804200
  | 10 => 0x242610000012120820000901c410000480c2080002406103000120248000009010406000480820100024021008001113080000088904000004406200000202410400010038818000801c406000400e201
  | 11 => 0xa206103000510288180028810406001400e201000a00710000050034800002801240000140022000009a021000004c02080400260084000012008208000900410300016030820000a024410000500e208
  | 12 => 0xa014021808011402082000688124000034406201001a203100000d1010804006880440600340042010012a0810400094048820004a00c4100024404200001220110000090030820004800c40c001540c208
  | 13 => 0x8a8182418345406030c062807008602d5048043016a80c05180b5406028c01aa03008600d5018023004c024241841500e028c04a80701460054038083012a01c021801500e008c04a8070046001534406300
  | 14 => 0x15902810308
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 92 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 92 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 92 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 92 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 92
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
  | 4 => 38
  | 5 => 511
  | 6 => 1755
  | 7 => 462
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xedfc3b74eafba579e3a2515ad96d98b8cfe414dcbcc09d16b7561719b3cf495db28be474a037cf4e9129521f91134daa8f42972b89b79d1179facfc1785ef25d7804400574bd93786c1f6a2168d428ed67a2dcd166b8290e6579a8f564c7784e5d8591825d58d9e953d2402b5009c92b40c1288d3a7626d5394d3c7829a6e4572980eeb2183a970814ddefb812d22c2412028b3510f81346
  | 5, 0 => 0x1dfd17111d5725251cce031f1c7d2c121c33feee1bfbae291bdfcaa61b7fbb991af4e1ab19d8289019b58ffe18e7ed7b1866c630183ca82316aaa30316916fa8163457641633a08515dd277515d708f515a877041499f6d613f25c9413c743a912ecf3f812994a7d11be9b4f10ac5e22105be0200f72bcf60f35b05c0eedfef60ea3dc370da286970d42eab70c1d1d3b0b7399970b5c18680b1fb4e40b0928e50ac0b1e90a5b442508e12b4508ce847308c25bdd087301b607bef49106993984067d560105e886ca05e73d7104a37d3904788b6703af95a1035819f803533d7f033e119c03397cbb0259209001bc14db01501b6f011fb33a006bfbf3001bf4e5
  | 5, 1 => 0x3bd5cd143bbea79a3b1828033ad443743a86af863a7dc2f93a4f85743a41305a3a37000f38bf01f038a04f9337f79624373ed04d36e6de2a358acb5c34d64f0c347c66ac33c7e444338dc3b7328bb9cd321615ca31ee1c1231458ec930da844e309f8ad2302bdc882fc1ad942f8b23d22f58b29f2f3c86bc2f1d54e12ebd51182de9c8582cde51da2cb433cd2c93650e2c7fcab92b79911b2ac3480a29eed68b29590b15292887322831cfb32819cdca281744ac28066cdc27e15d2827b9bfe12783398325e1daa525d1f6cf258cf4f22563f61e255aa3fd2535860f2515df9724a7d500249825012444c6fe22a18303217934c31fa33ca61f16380d1e352f9c
  | 5, 2 => 0x61379659612b7d5160fd4bf2608090a46078251a60182c005fdc1cd55e2e0e305e19f0385e11da035e06f8cd5d90cacb5cca15615c9924b75c3c0acc5c0143415bfeba235bfb17a45b7ac67b5a607282596d6e11591cfb8658c1f6bc58a12d0257dbae4257a1725b5761aa7d5753b4c456c893505692098e561586d75497ea3253f6080352ec77d552c259c85207522a517bfc6c5051d66b501413564f6731104ec0a59d4e9b75954e8221ab4dd712c64ae3eb4d4a0161bd49a2648e4978468149740eb94881a46e468da17446855067463108e94443559743d8e082432f4b9142dc3127421a33a4417dfc98413b60683fc3b5f93f438ddf3da34dbc3c51ab54
  | 5, 3 => 0x856371e3853d7429853c53f485390edb84e8e3358428163383485e1b828fe40f81f5a76781f415e581085c0980d4f66180bb0a2480980c577fb3f5607f95d5887f578e817f4937827d5b84307b6755837ab850637a962b317995d98e77c93fd276f70c6476bb7c5575e4809075353cc67522d5df723cb27871668bee7135421070f2114870e14b477046a60c6efc30f06e3662b06e106d0b6dd00f7a6ca2a4576c9bc76f6c89f0966c3d0aee6bcf4e116b9bdda96b7cceb86b0979d76af269be6af0b4fb6a76ab7e693334826830cd7e68227c8867f49f3567e9d2a6675bed4a6635fbe3655832406546ff3d64c962156351b42862ef99e362b7815861cccd95
  | 5, 4 => 0xa35a29a6a31f82cca2f27db2a2b1593da2150fdba1e85842a10ccdcea0abd174a039fcb59f1adcc99ec98e469ec34b889e61660e9e5e20f59df86bff9dd765cd9d9195069d5a33089d26d62e9c9ae2c79c8e03f19bb4f6299b4c73d59b4362c19abc05fe9a43abea993fa7b7991b353f9872648b9861be8497be6b4a9791ed7c976f11239725898a96ef714296bd5b1b9693d09e9635e7bd95f438aa9492f514943255dc942dc0fb93cf1a2b9394143e9343f0aa9216d4e691f94f7a90baed5c8ef32df88ecac9838df759c68c88a2798bb453238b88e7d28ad788108a9c31de89fd951a89987633887f5fa9885c2b8f875a86bf87561a1a87512535864a897e
  | 5, 5 => 0xc5af5c3ac55a3a4cc47eb9fec47017cdc3f85171c3efb6a9c3cc828fc39fe6c2c30b9325c206b192c1f68bbac1decf3dc0a45d7ec0593a35c03a5d3ec020322cbfa18788bf19763ebe27d8d9bdde3c2dbbb78c4abb98a9d8bb39a09cbad41491bab0988cba9d01ceba699db4b9dd4026b97146bab7ebec03b658c23eb61b990fb5f55365b47d516eb4410794b39783f0b3497423b339da72b3264502b0a593c6b04c6862af3391a8ae7e8531ae25db88ad6c6dc6ad424fb9ad2b4b7facf42c45ac73ffd9ac2d0e5bac056d37ab35c72bab07c697a9e72701a9e4d712a96a8484a955e0b3a85f6559a72ba3f5a6f954c9a4fed906a4e77caaa3746059a364f635
  | 5, 6 => 0xdea80c24ddfa11feddaeb5b5dd7c55c7dd77967bdd653d07dd18e3b2dcc4f8dcdc7d24cedc66e839dc4364f5dbadeee0da917f11da6fb8e6d9164021d7fe5af1d77c9cf8d6b3b9c1d65a8e5dd63a7764d5c82929d5a2cc03d541b7a3d4affeb7d452bafdd3d77f1ad3d21584d34f66c9d31cd4f2d3025240d2a5c05bd294660ad28e851fd273f743d1f84d52d1f50839d179363ed0fd9c25d04c38c8cf618505cf4bdd6dce98ed59ce471b6ace3289b1ce063bcbcdf71ee9cddf8012cdcf6519cd70d445cd39c9f0cd1695d6cd02aab6cce48dbacbf7a45ccb0cff01ca7b4615ca6fbf57ca08628dc86127e8c85d0566c7e2e67fc7cbbcfac7366336c6f93ed2
  | 5, 7 => 0xff07b99cfe5734cefdf00b9dfd96e897fd81b2bafcc39251fcb8155bfcae29fafc489d5ffbf9826ffbe59572fa568387f9f3fe55f9b3fa0ef9b3b064f8e8e375f87affe1f86b7864f8578d44f7875c39f71b62cdf6f3fac3f61f16bff5ad5fb5f4d738acf440afacf3f9e7b1f3e441ecf33bcc98f171b57af16f6733f0ddec03ef19da8beea19148ed60cf96eb9264c1ea33fe3ce9b9434de9a1e6f1e96ac7b7e9278a61e895b69be794609ce608ddc3e5c73815e57ea85ee5577e01e53222b4e4851281e3e0bc15e3b69e08e0fa09f4e0e2ec49e08b1389e07247aee06f3006e06e8948e05b7550e052fafedfc3d15bdf68473bdec6f6f7deb1d506
  | 6, 0 => 0x98ee8c9097ba03d0977ea8d0974d4bb0938c3f1090f6918090d6eb4088bed70087b0db00871cb1f086945a3081cc6e107d09ed207885c5b078043a9071a7025071a56d206f84af306e8a759064c3f490642b826063034fb06289bd10608a86305e481e205e3baf605df0b8505c6ea7a0578eca7057047e9056ab237055409fa053e0454051c014405035f8604ef4e1e04ec246404c01d730496729d048f49570489c3900488fe39043905ff043105e103daa0a3037df7df033f2260032dffa5031ef774031d9c17028c45e60236209101fab9ea01c65a8d019d2ee6019b5fa40199e39a01498284012096a600e9e49100712d2f002ac174002140e50000846c
  | 6, 1 => 0x134a56221337f34113060a6612ffbc4a12fd38ce12d874c4129dfe451286439112564ce21201859111ea0ce311b68ebb11b0f68811a6142f11929912114b02f7111ab21910f82fb010e392df0fe263470fd88c850fd51e2b0f90c6cc0f4bd7500ee911b70ee251b70ea456d70e57c7290e5482100e4ba4d50df915d70d8cb13a0d8096580d5226b80d0b4d390cbdb3ec0cbbc7850c5fb18f0c26e3200bfa52620bf46c9c0bc415b80bab57440b9dbf440b89db420b7b18780b4b2d6b0b174b5f0b10d9d80b052bb40b04c0d00aea6c850ad9dba80ab8b47d0aa685e20a735bf50a4b64010a2eeead0a0ce3fb09e2bbbd09c37f9609bda3f209a1cf43099474ce
  | 6, 2 => 0x1d1bc0b61cea8d601cc168b21cacec851c9ff0f71c9942e21c9469691c8dd94a1c87acb41c6d0f211c6b95021c59e22c1c57d3141bb5ea671b8933b41b716d8c1b6957791b184b811aadb2ae1a57a78219825a7919142d2018abb853189da5cf1867c24b1866fd731866c630184b0c35183ca823183acace1830653d17e28e2a17c8e0ef17a952f91791d099174f57d616f24c1216e004801684869216751b1315b1772f15922b3a1560a95e15575dff151f2527150be3dd15006b8014ef78f114e17f6b14d0a2521495c97614731b461463a74f14541976144ed87b1424f735140e0a9d1406f3c513c5760f13a93993138a9f1f13706bb71359a394135041bc
  | 6, 3 => 0x25d2f9d425bdf92025b95ee1258c480e257b7e522563f61e255094dd254fd0892515df9724ece7ba24e9217024d08d2224a741892473c5202460e841243c5d7924298d6924283fbc23ff41f723dbaf0b2334d605232440b222fa79c022c5a1b522b7764922b5a06122a7cdaa221a68b12216817521ed36e921c6893b21b3d47f21a8620b21975b1f2180da6d215f04ed214bc1e12111861820f9cbdb20f514d62075e4d5205f4d0c202fbf56200ba5691ff445431fdb47c61fbf2e5a1f8726571f5837741f33bf081f16380d1eae7a981e939a471e7b6e5f1e36d2841e2ba0b81e189efa1dec60651de358301dcee7cf1d96cf541d7d509c1d557bf91d39514a
  | 6, 4 => 0x2f541d1e2efbc28d2edc8da22edaceb02ed06dfa2eb96d9d2e797fa02e71161b2e4535fb2e2fcfe22e2044852e0794482e0159b22df55f5d2dc80ee22dbe63ba2d6eed902d0109fc2cbd205c2c9d616b2c59bebe2c3f6c082c3210cd2c0c064a2bee805f2be4164f2bb4ef1c2ba3d6cf2b8d37462b2b60922b2a29442b00d0ed2aa220142a790baa2a51d5e529d57b0529a354c3298cf0162952ca2e29141a62289e87ba287071052853fd0527bebc3027ba270627aacd0c27a809952780e5cb277e2ae22757a87f274e91d9274504e8271589ef26cf288c26b1e4b426a5cbac267c5f24264f9a5c264c214a2640cd66262f66e02627e4cb261dd0b2260b7bf9
  | 6, 5 => 0x3899dbd33876cda138386ec0382957bc3824e1f737f575b037cd358f379c315d375e32e03758a0b8368fa858368e0d1f363e14e53623390136222def35dae29e359c7ee4356d6a5c356aaa2c354f30d835344e77351d094634d8e96534b5192234b0cb8f34aec92334a1ff00346500263457340c34073bd233eec38a33be143a339fd5cb338dc3b7334a5dd5330e5f4c330dcd653308bea032e88c8232e0fbd832dd3ee932b3381132519b95321d4dd0321cf2b2321b70b331ca0de9316d73a83167ede1315e8b563159032c3152a8a431499c6c313e9fe6313b98a8311a4f1b30f8abec30e1471230a4ab1b3097d848308f182f301b09f63005b71f2f963491
  | 6, 6 => 0x4198f2d141790f1f41736cc14169a659414e29f74141d1a04123205740c8b4c140a33cfc40a32756409c64243fff87e43ff9a3b23ff955393ff7a8783fd749383fa95cff3f785c973f7076a03f69a4e63f646de23f40ca6a3f1826db3ef39e973ee601e03ed16e1c3ec00a863eb4bd733e959a683e8f20d93e8876823e5633f33e19b6333df8dc6a3def5a113dbece0c3d29a1b63d03f83a3cba1d243cb6b6d63caa4d563ca4834a3c6008eb3c27e7bf3c157a063bc056873bbbb1523b9db0473b6583fa3b49ff043b3f81133b125f053b0397a63afe11df3ab780923aa6b79b3aa316733a4a857e39ae5ff1398d6b4139298754391c7cb838f3202638d448ec
  | 6, 7 => 0x4c8251ee4c6898454c6886b04c53e9df4c4e72ea4c25c57e4c17dab44be41fa34bd22be64bb45a6d4badc7c14b78b0174b28b7dd4b08739d4ad7f59e4aaf05154a9ac4ab4a94f1074a76bbca4a6331904a346a5749e3e5ff49c14f6149bbfbd549a52f4249a2648e4986aa9348ff6b5b48fa91e048f0ed5848ccff45489414b8488c779b484a7a2e482544d74820e17647fac99a47e10dae477f83b946e89ee946c9be18466d2e50466697ff460c40b045f2577145edc3ef45ca84f5459f45ad4591c422454c0a1544c0b87b44ab733e442ae60c441f3da143d99ca343abebcf4388078c43734e37435ad26e42f8b35b428fa180428d0354427f1ff241f4650f
  | 6, 8 => 0x5628861855c6356e55beed6e557b7abd556d1f4a556b85ef5506057154ea5b3954e9a06554cec80d54985157547074635383a22e53478b6e530d261253060f1c52ebbb1952dfe35152dd5a3352ac8b0d52a2fa96522a38b65200147151ebccc751b1833351aefe8d517d70bf514bffac513f12925103362d50ce08e550ba0909506f222b5051d66b5029ad594faf333d4fa4d6cc4f98a73e4f95e5c54f8c3f6d4f887b6f4f774ac54f35cd0f4f1921214ee958f44ecb613a4ec098bc4eb662f04eb239ba4e7adee24e52b71a4de90e974de114844dd7f62c4d89c0dc4d5e02cc4d3e39b44d23afea4d08c7c24d067d404cedcc664cbb59f74c9f68ef4c932dca
  | 6, 9 => 0x5f30fdbb5f2fc5e65f12d6095ef01b2a5ec872b65ea6a27c5e67ff225e2e0e305e19f3cf5e0ed23b5d91efa65d8abfb15d6197275d51b01d5cf80f8f5c9fd7e55c9c331a5c9364765c69bf9d5c3c6f4b5c3589065c2dad305b4f406c5b3607505b0ea6485b0dfa335af77d575aa3dacd5a94a9735a3c4ff45a2e418e59f6b9fb59f696eb599be9b25972c3fe596861d9595f61895927199f58f6665358f5c56458d652b458cad11958c2679458c15e0c588eb700586544815861c2fb58618538585b2800580fb53357d344bd57c0103057a41dad578083db57715f43572a1430570e983257098e9e56f98ab456c7e66c56b2bca7569c8b905634419556298c2f
  | 6, 10 => 0x68d180ae688d45ed6874cda567b2d6bd67b2126967640716675ed75f675b8c13673ac1566711775566f5d4c366f1ab6c66c17f1b66a1c460666fecd5666183d76604257a65e2e95e65c22ce565a7011565868292656abff265654ec1654f3c7a6516f50d6513abc36501c49264ecbd9864a9ab3c64a4ca4664a41e31648e2edb645e92d364445cfe6436cb096432baff640edeba63f4caac63debcba63da2739639c9e636395b1f462e41c6962c36fa262b90cef61ecb62461e6a37e61bc9c5761b713b661af845961aeabaf61abd64261432a7761196f2960df5e9860a495d3609c3e8b608f665e603fd9005f9423af5f831bd85f4f81485f456e175f3ff98c
  | 6, 11 => 0x710cd5e470fd67f270d2825170c2b71570a8eaa67042acf3701bd66e700d93e16fd0091f6fbac4706f841bfa6ecf34ec6ec079dc6e9a9d966e9452ad6e708f1a6e5dbf0a6e57fd7d6e5197126e50d5776e4d95e96e4677f16e3f96986dd999856dccef076d8493bc6d792a416d58f2016d50ea206d450c0b6cf224466cda959d6caf61d76ca6c3056c51f2806c26ca016c12b7dc6c0175ef6be255f96b8623dc6b6e814a6b5273996b4d37b46b36c96b6b101a886afab7366ad94e756ad2e5696ab058996a6259386a5c9ab26a4e82cf6a327db46a3262896a10d57769f3747769e31199698d0c2f69478eab6937535968f6c7c068df449068dd3e2768d44557
  | 6, 12 => 0x79e24b9c79d9cce8797d93407977ada1796a729a7965cd65795c347279321430791b4c0d790be50579034ce478f99bba78d3a66878ae8ddc789a1d3d7854e4bc78147fc57811934277e7bb1077e6f97577e0dc8977d9829f77ccec0c77b75d6d77912c2b776446e5773afb4c770f4e3f76a03dbf764585d57617c20e760406b375efb07475d8087075a40bc07596c6a475659c54753b0f24752a849575294717751566f17489855d747db29374498c66743a2440742c4fc973f71fa9735aedcc733cc63a731d9bc07308fdf97304a89172f94ceb72bc718872b31aef72ae45c872769650723a6b67722957d77204531f71e88b9971a3eb7171724203713b2642
  | 6, 13 => 0x84b16f0e842ae0e784012d6b83fb34b183e7b8ef83c4157783ae08de83856237836a49d9836742898320c26b83126be6830bc18f83087a8d82f6e3b682dce69482b90f1d82b2d6b182879e0a8243af0181c8858a81c3ead281c2b0bc81ad616881654bb780af5cd180a2cf6e808c5d82803686ed8033d1dc7fa7a65c7f95d5887f69f5687f50da1f7f3acb9f7f162ddf7ec9f7187eab3e337e87f7b47df7cdf77dbf1a557da436a37da3714c7da1c2f37d674b5a7d1fbe017d1a010c7be04e037bd08f657bc783457bb6d0e67b1f845d7b1c503f7aef6ad47aeca21a7ae0cda07ad90f817ab1216a7a855db17a56e92b7a3db0e87a1080f479f92a8d79f82a8c
  | 6, 14 => 0x8e3f7ac88e06f8e88de6f6a68ddb76438d7ddced8d1e03518cf513d48cb4ff0c8cafea5b8ca88fe48c92b6038c738d2d8c4a44a68c259e448bf10f598bdf792b8bce457b8b84cccd8b1189a78abd117f8a9affe78a9281028a892f738a76a4e48a4bbfbc8a2290ba89f9085989eb35e289c874a889a0d2c189639ad5893bb0b28924a1b6891a351d891053d388ffc9fb88c1c1b288bd0565887fc6ce88791ec287c655a587bec9ea878831b4877e6c0a8765ed6c874282e68728a2e68720ad6687104e6186ee49ea86ed849386b042d1869e3c5b8671d6e285d3efb585d3889085a2190f858889ae855da743852688098508766b84fcb60b84f5678184b33ca5
  | 6, 15 => 0x966b368095e579eb95d4f21195bfd2c395bda07495ab930f956469799552f7f6953cc105953c154d952a9fee951af0cb9508a91e94935c399487764e94580ad7943b28199432be94940905e793de5da893da4e7393d58b6393c603a793800c339348193992c90fad92b47f7092b4184b92a9bd4d92967d779266911f9223d5e391f827a591ee814d91c3320991a0bc9e918c12cf917369a5914b60a39122da9c9108dd3190ebd1bd90da40b190d2f4fd90874d5c90810c75906ac0ad905576f38ff137948fd54a878fd3afd88fd2eb7e8f5b40ab8f4a70998f0001038ef61bbf8ef56faa8ee67c9d8ecd8e048e8b1e028e878f0f8e6d62148e6481688e4314e2
  | 6, 16 => 0xa13215ffa0f662cea0d7fc9ba0c5401fa0bfba58a0acd41ca0990c23a08e387ca08a95fda083fa08a07c35afa0717ce19ffbc6119f9145409f76bf169f66b86a9f5f58909f56bb739f4f13ba9f1172df9f098a4b9efcb5999ee91bf49ec315e49ebbb04d9e9adddf9e19f32b9deb00359dcd98c69d7cd1db9d726ce09d4e2ffc9d4bf3ff9d1fdb599c6b2c9b9c4fb5989c2768ba9bffbd5e9bdd79169bd872909bd4dcb89bad5f3d9b87da0b9b27ce7b9abc05fe9ab7c3d69aaf928f9a9aa99e9a371c529a0a004399cd095899c03c81995bcc9498861134981634179772663e9754723e9752602697408389971ce01196e29f7396b4274f96a65e5096a2ef8b
  | 6, 17 => 0xa927693ea8fc8faca8bb6536a8961eb0a87d017ca8528ed9a8106bcea802226fa7ea0a2da7e69052a7e004aca7db2f82a7be6582a7b89cd3a7a3a5dba78f0814a742fea4a735137ca72c0b1aa713a6cea6c94d29a6c2bc93a6bb0535a66f8b09a63a5ec3a6319f7ca621e0dea617afc0a5ec9609a5d19baca5b4c229a5781b63a543833ba532be07a5321e2da4c8b70ea4a7aa59a44a7c06a3d2cc55a3cd4050a3c35e71a3ae418da3817cdaa3736637a2eb4a2fa2b1593da2b11961a2967726a278bd41a26f1797a2662bc3a2561995a23f4737a23928b7a2384aeea228c507a20ef659a1e13694a1a590e4a1a24bcba18c4cc5a1609fb8a15f1afda15198b3
  | 6, 18 => 0xb3500133b34153fdb33f016cb32af961b3066fa5b243fa67b202e6e6b1e76df7b1c7fbe0b1c37fa9b1a2b578b172254bb157e592b12d99ddb0b3729ab0999e17b084cadfb0569980b02b5c02afd082c1afaef8bcaf803354af5b5c79af1c354caf19960baf0629d7aed351e7aebc3a59aeb5c8c1ae8b8bb9ae6cd328ae6aa50dae42848bae08a91fade6ed50ade2fa2fadb5d25eada2600bada1b3f6ad8d8722ad88ada9ad6508b7ad44baaeacd5b759acbaf690acba9654ac7950ffac73ffd9ac57ee9dac3f1536ac3621caabcfd18eab95585aab8c2d6eab418670ab303c00aacb8ff0aa10ccc8aa0f44c6a9ea2c3aa9e899cea9e0e61aa9bdcdf3a985995f
  | 6, 19 => 0xbd3307bcbd01aa94bce62531bc503719bc2bcc33bb875e1abb3170febb213f33badd0adebabe296ebaa304f5ba3b6859ba35239fb9ff81bdb9e3b15eb9be5a31b9bb652cb9bafe07b9968efbb993295db98e8086b935de7ab8bd6f4db88eaf8cb8754f88b8752a0bb835eec8b8312347b821afb7b8064da0b7f90884b7ebe12fb7d3bc39b7b3b732b7818fa0b780f8d1b75c53d9b728e4e7b6ffc039b6f9e15db6cc30d1b6ca84ccb6c4280cb60a4000b600566cb5f8c866b5eedb03b5affb01b57a2733b5624765b54cc6b2b54a23e8b50e62f8b4dac99ab4d62465b460b502b44acd79b41bdfa3b4072738b3d6e43ab3cc743bb3b209c1b3834afcb36f17c4
  | 6, 20 => 0xc8155ba2c7e56762c7d7dc74c79aa72cc7366336c71c8981c6b3c570c681e0a7c6706854c64a1108c5d16abec5c818f4c5c314acc53c3c96c51129c1c4f52275c4ba6a74c4b76331c466ef8dc44373b9c3f01dcec3e14ac6c3cea4e9c3cb479dc39121b5c2c539c5c2c3a43cc2bf144fc2779b01c25ddb93c2250e00c20e935bc1eb9f11c1e6d36fc1c2ebbac1960006c1835c6fc1570373c135f476c10578c8c0e48f3ac0baba4dc08a78d1c031ba1dc0067883bfc6bc60bfb5baf2bf9be436bf8e2810bf8267b0bf81ba83bf431b9abf3a7cc8bf346c77bf1b01a9bec1868fbe94372fbe3d997ebe232db1be2037acbdcd39d9bd629839bd430f80bd416468
  | 6, 21 => 0xd0331386d02401b1d0087832cff40b02cfd2ad51cfcbf3eecfa901b3cf9dbae9cf827b40cf549688cf4eb4a8ceef2316ceed20aaceb87039ce89ce5ace5cfd57ce4bbfb5ce46469cce241dcece1e91c9ce0cd204cdfa4bd0cdac7337cd405072cd112ba5ccfc69cfcc8472d3cc6047d2cc59c83acc25d5bbcc114d03cc086570cbf7a45ccbeb30edcbe7b49ccbe59873cbda7c59cbd647fccbc5cdf3cbc372bdcb975ab3cb7cf76dcb370373cb28e097cb0b522ecab3c755ca6672bfca65c6aaca56d39dca52abf7c9f1bfa7c9ea7394c9c88d34c9c21f68c98c361dc9267799c91a9387c9192637c8fb9271c8c74f6ec8b85ff7c8b3cb16c8b37ce3c84fea7f
  | 6, 22 => 0xd99920e1d96e14f8d937bd97d916cde0d91525b6d8e8c029d8d3f1efd8d1459dd867a978d83c4c2fd829a178d7d9ff22d7d1a5a4d7a58ce7d74528d1d7376358d71220f7d6e12883d6bf106bd6950074d671cc5ad627bf71d5e24e13d5d7a2ced5d62e7bd5d34023d55cb1a2d55714e4d4876499d481d02cd45c3f4dd456368bd4558cbad3e33b88d3c7c128d3b08606d3afd9f1d3a0e6e4d39b41fed38e9780d378bab7d377850fd3314cf5d31cd4f2d2e77029d2e42b10d2b52528d26db45dd26a41b3d2425981d2179f21d1f26147d1d275acd15db0dbd159016ad13029c3d11a8567d10ee02dd0aa9e98d0a188c2d09af6eed05e7cabd0519088d03b0044
  | 6, 23 => 0xe1a1f67ce17a3660e175e6cde16e413de15111b2e11d824ae0fa09f4e0f83345e07af05de05b7550e04d4215e01f7e4ee00fbf5be00923b2dfdd9d34dfbad306dfb1bd14df821d39df6f2322df6221eedf232f78deddfe69deb1f778de9cee27de96d6e3de772eb3de61ff3ede55286ede17f42adddf17a1ddda8a2cdda96389dda8a1eedd9154b5dd571c69dd3b6153dd370ae2dd0b6fecdd01e2e4dcfca3c5dce55545dcd8aac7dcd0f6b8dcc3a4f2dc16885adc072e4edbfe8f7cdbd74a58dbcfaedbdbb17c38db89402fdb6177dedb5aecaddb55503ddb22c55fdb13ea21dad70f6ada7a3d0ada5d48c3da37acc0da2ede1cda0b34dfd9e7b486d9bf7c3a
  | 6, 24 => 0xea0d902ce9e03ddde9d43d4ce9ca96f4e9b5a24ce9a3dbc4e99cf978e9742496e9721450e9371a0ce909f684e9035b89e8fef043e8a49d1ee897f237e88eeaf7e85c32f1e7e9a7ffe7e6b1b9e7b6cbbbe7ac4f1de78ee26ae781fc0be77c913be76c1e4be72fe04ce709ec39e6f2b535e6ed46b2e6c3192de6a8545de6a6de37e6924166e671054ae670d4d0e66fe3d7e628bf93e5c30c4de5c07ab4e548a2c3e4ff80bce4eda81fe46ce6ace449875ae42122b1e3ed587ce3aa5b22e39fa026e39238cce38ef3b3e380c2cee366aec0e32f44dfe328f3d3e32781ffe2ed9f4ee2c67b84e29d3e38e2730130e269044ae24f00c1e1e57c4fe1b1559ae1a48a4f
  | 6, 25 => 0xf286b6eff276a785f26a385df224ff03f21f72fef1e8a254f1c55a6bf17a0203f16c2f4cf13a74a9f137ef05f137e23bf133bb46f10da847f1063df3f0fb9201f0e42617f0cbe5cbf0c1b9cdf099be39f07eb9f8f03d9665f01eb3f3f00a4c68efbb1891efa98263ef693329ef6314f9ef08b4aaeeb4e19eee7932cbee3f979aee383e47ee259996ee1c9916ede64841ede2732eedb6f9f3ed87a8b6ed4b7d99ed376bc3ed2257f0eceae294ece4a2d4eccf5d97ec73071aec16e3e1ebd4ade8eba9b53beb9fb0e0eb9264c1eb88d322eb70c1fdeb574017eb523aeceb3170c3eb1f4fbceaeab69eeadbca4aeaca1ee4eabe5e84ea902df2ea712d85ea28707d
  | 6, 26 => 0xfb969a8afb5d9281fb3c6ec7fb2611f2fadc9944fa706788fa6a6548fa4e230ffa14d104f9d2e8e6f9d19cfaf9c503c1f99168d0f9818a2df950fa00f904c419f8a656a9f8a1abecf87dc919f8584b56f8070ae8f7f262d1f7c91738f7af5776f74a156bf73d0b7af6e9dcbbf6ab19b3f68b08ddf67ac6d2f66a606ef65e852ef65e095df659b6e9f62828bdf6056820f60565f7f5f608d2f5e8ac2cf5ce48e6f5aed30ef58854ecf53d8cc4f535d4def50df78ff4a63c47f449afd7f421ee51f40871cbf400d823f3fab2adf39f8059f36b39c5f36a77b0f33f8566f338b215f30e038af2b6bc4df2b559e1f2b37734f2a5db47f2a01a82f28f7fd4f2893a2c
  | 6, 27 => 0xffe3fa89ffdef60bffcf2a13ffbf9deeff95499cff9461efff8ee1d6ff52034aff2e3ab3ff07b99cfef91c0dfef5c972fedf6b98febee044fe9d94a1fe8e6ca8fe87c34afe6cbe7ffe4d3641fe3e4914fde9933bfd90d7d0fd161ab7fd0676a1fc75cfc8fc2b0dabfbe1bdd3
  | 7, 0 => 0x22c1e954220db2d121d187b421c6893b21a8620b20bc0fdd202fbf561f7d4f3f1f16380d1ea802361e5a47671e50a10f1e3bac671e29e5df1dfa2eb11d84fa5e1b8aa26a1b2ce8521b184b811ad5fb6f1a49166819ef57cd1843313c1830653d17b54efa1773a969162a946a151f252714e17f6b1463a74f13f52d3d13d00c0b13a4a2a812d00b3f129dfe451235a85211bd14fd105d54731058cbbe0fec26080fe781f90f837eb50ebdb6db0e6dbea10debe53a0d9b2fd10d5df6510d59fc0a0c74e5bb0b9f98b20b13579c09e2bbbd090d6eb40755e256073b2f430713412c0675769906257e5f042f0bce03732ac500dfd255008e6f8b001d64ce00030188
  | 7, 1 => 0x47bdfd5c472264c6461d1dc94543d86944e04f8d44686d62445b284643e767d243e318934318489241cff51341690f404141d1a040aced3b4093c2373fd137863fae35903e959a683d11f78b3b7e550e3b1e5a1b3a490d1237a3a6323742f58d372727c736892dda36233901361fedb535ca52d834b0cb8f34a74b0034868e873414ebf1341309da33d80d6533c47961338dc3b733445ff732d3405c32ab71923275c69a3216e1eb30b117c62fe39c9c2f36eac22ec78b8f2e71161b2d2c60c42cde55712c4f21532c3561912b00d0ed2a7c12ed2a49f71c29bbdef92982f0a92780884f2726249d26a5cf5725bdec56258c480e249ff5e022fed1a022f48f8c
  | 7, 2 => 0x69676b8f69478eab67d067f0673bdbb865894a34655ea321648bc13a63bbb51462ff89bb62f7203662c36fa2625700df62446dd5618cfab16029e0ea5fb16aad5fb0335f5f247df25d70ffef5cc2a3575c5b1f095c34cd135c2e13b05bd2e1d65b6e43635b4f406c5b37eecf5ab570fb5aa47af95aa3dacd599be9b2592eb58e592d4ba458e6f25c58debd5458c2679458af978457b612d95767f31d573d8064569c8b90564c93565606e48855e50f0855b03962547a4f5e545eb2a053b9c92352e40069522a38b6516b5db45051d66b4f96a2a94f65843d4f3843994da683cf4c6898454c17dab44ad7f59e49a52f424975830c48d4e29647f675d247dfadaf
  | 7, 3 => 0x8f5b40ab8df8ce198dd2e6d98d14c11b8ce78f538c461a4b8bf7695e8b6ec794886ab2df878831b48765ed6c86b042d1863508a885d40fba85c51cad85b08dd78508766b840e858a839f2b3c82dce69481f029b781085c0980c5dacf80abcf997f5dffb97e17e89f7d809bfb7d2e058d7cfbddfb7cab4ef27c80d3b57bec58c87a508f107946c29679317d5978a547bc7891b3b877a09d6675ff193a75d4341275c4746c7529471774efc03773ba35cf736c0bfb7308fdf971afabd1712a8d656f841bfa6f54f8096e1e5c2d6e13755c6d5a53076caf61d76c371f126c18702d6c0ce20a6be726d86be43cfb6b14173a6ad94e756ac41f0069f37477696d3037
  | 7, 4 => 0xb1734439b1419ff1b0999e17b066581eaec567e3ae7f34a8ae051815ade2fa2face40d3fac6dc52bac3d6788abe51739abc10567aacb8ff0aa213212a9df3dc2a99b710ca8cf9681a78f0814a70fd270a6f26c63a583720da56fde09a443a8c7a25fa3a0a252f922a15198b3a1451a55a05fc2c49ff48b659fd341cf9f5f58909ee863539eb86ca49e13164a9dcd98c69dbf89be9d7cd1db9d5a4f729bc0cb719a8a2f959a7d73b99a610ae799dba3bb992a284c990f53ed974979bd964b5a88959813a094f8933b94c2c6979432be9493d58b639398e0249345e14992b4184b926774859241ef5391a0241691657f4891223d3590b3b74b8fe463b18fd54a87
  | 7, 5 => 0xd55cb1a2d553ec49d4876499d1e36423d160a645d0b127e4d008aa5fcf3dcdf1cf291408cf093724cecfcd40ce900a5ece8d4acece6c23d6ce02d0e8cd96d6cdccfd8431cbda7c59cbc68da4cba2ea2ccb3a316acaf1409bca5afc2cca575ac7c9ea7394c9c2cb20c9a0fae6c885181bc75b9e0ac67374c4c459b9f3c3e14ac6c276e94ec228986bc203e708c13b0927c12e99ffc110e8e5c0049087bfe4b3a3bf431b9abe7f1274bdd900b0bd32e713bd299b96bc666fa9bc20aa84b9f51aadb9e3b15eb9bba6c6b9ac9224b98e8086b8e659bdb7eab974b799c159b762f0afb6e4533cb53566ecb41bdfa3b3682c48b331484eb2b1ba1eb2452470b1ed5575
  | 7, 6 => 0xf53a7fdff51ce924f51082ecf414322bf2c3a399f1e8a254f1c76e83f114d409f10913a9f0bec9aaeee94432eeac7819ee193378ecfb3426eca7b9d2ebaeef02eba9b53beb85ca54eb723650eb523aeceaca1ee4ea15b027e9a3dbc4e8df144be89e8f0de884c7c5e5fc240ae5397cb5e4fb2e48e4b9276fe489b698e4568cdce4063d6fe3f418aee39fa026e38c33f2e2b34df8e269044ae213913de20eb7c4e201eb39e0fa09f4df155b97de17f42adde07f51ddad7359dd1c28cbdc6c9a6ddc4db2cfdc0e4c9ad9f44d75d9c98d56d97bde48d8d3f1efd8caa672d869ccccd858d670d8534a6bd8344ba8d7376358d6c55152d6950074d5d7a2ced5653317
  | 7, 7 => 0xffbd0d8efed8b612fd9f3052fb679e49faf6726ffa8b0680f97e1a4bf93d6d4cf8172bd0f80397ccf7af5776f6949d76f609668af5955851
  | 8, 0 => 0xe269044ad5d7a2cec3e14ac6b98e8086b762f0afa78f08149dcd98c6974979bd8fd54a877f5dffb962f72036564c93562c356191202fbf561e29e5df0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd9d7d3d3e0d90fd0d9d4dad3d928ded0dad8d3d5ddcfcbd2d3d3d9bedcd6d8d9db3ad355d3d1
  | 5, 0 => 0xbb31a5747b781e87bda85b95c3aadea0cc9f73099202b2bc63a5cb1a7a09bd003e62a885d5aa9fb392b8d40c3e8cb7a964cbbc80df199e951513d37acbcbbc80
  | 5, 1 => 0xcb9fa773b79320019f89bbc42e2f98b590a44fcbc4a9bd2e73de96c675bda8bd723f4079abbc6bbb5d89bb7e6121c46fb35b19960fb7c48659b975b894610889
  | 5, 2 => 0x659296b5bd8b8f6db6b8cc2307bc977e61b31378bbc4bd9da96655bd96bb966e0f1415977e2aa8778ddea63a7b9dc3aa7302bd60927a8db77e7885785eaa9809
  | 5, 3 => 0x7ebd9f785e62d39763b3ce0f043003ad788d7393676c04bd006c8960789883bb7b72b5bccb23855ebd07ae923a1905c57878c4cb948f90677eb97fc2c4a9a19f
  | 5, 4 => 0x90d63a9bbbbb53bc008004977578afbd98bb071e8f979560c08db9a390cb70316164649db9a8ca0922209f909003b8bdb5df789d205f82cdbd315490c1b5967a
  | 5, 5 => 0xcb017aa40169907ac890bd78175e006c3a9acbbd846cc195cbc7909fc9bd3f6104787cd1bfc498633e72613a2f307b75999fbc01bd5819dcb93e71b3728db995
  | 5, 6 => 0x94bd93b88fd3b47a6814bd89b9b10f9560631372d3bb64b966b7cb209d75bc802001a97889cbddcf979a285b2300cba1d27da15a67c064b9807864678fbdb062
  | 5, 7 => 0x9c752073bd9773726404009acd24055678a1a47acbcb91c4045ec4bc1abc9678bd8890a5a7bd7c90bd7fb68e93cbac9fbf2122345ba96a720457a1a29f90a5
  | 6, 0 => 0x62051a2332004e2321060a19680c0628073205132f31760410320228053db8000907682f1b162341900c0c070604b8bd393203202b392144231b0f314c208a21
  | 6, 1 => 0x2921a8001623018d162e111b93a103137c60597abf32290419022c1b0f37234d0a29bf067f0289a22b022e2b1b1e32a2210f2e56310f2b1a788eb62d132009b6
  | 6, 2 => 0x261b290f13132495271b30263f2e0c2b222f63bb312f1e650543013902011397003275491341202b920f13403220016c0e04063f2f022109200a0a04049a7a0c
  | 6, 3 => 0x6062f460f0f1e1323290539801b845665282910bd13230221bd048f232f23c11d0f6c202e20b3002900120932176a0c2020080401119406282319bb10074b17
  | 6, 4 => 0x3206391a20022332162f0f23190328230d0f8044321929010b4bc832317f23093e620a010a20294d8ec120032948236b9e1b4b193f17212e0b17190065312224
  | 6, 5 => 0x3229003215202932238d002323211a390d2000391e0f8d012a09283104233231234f3228011e2e170c3f4931091a29410f0329282e1931131b32bc3e14622014
  | 6, 6 => 0x81202e3223093e1e74242019bb1b211e1b5b0d9f0953483e320f04130067380f457cb83278060f1ebb231e209531287215202b160478a01924060c2328032020
  | 6, 7 => 0x322e638b437a130453072004a90621194004bc094b020f3706198b0073199f003e197b6632459fbb07382104269e8a9406212080bd3219a13d06221b13212345
  | 6, 8 => 0x292bb80c4d4dab2f16244bbd10073e280522a71ba1200c322920bf1b7f0a03160b2a299f851c3e2e211919986b261b0f8e5f01a01e0f010c29140a0605132f1e
  | 6, 9 => 0x1b497493919009212ebf02954b49381e23241e093f21204b37261b383e26010300259a012fa03f29240c2e14754b1e210f0cab200903230929901b1e3d4a312b
  | 6, 10 => 0x4d2332195e921a3e21310c4331891e17233e19045e4b1723291913053f04211f391e091394320c0620300c21391a3139090c206428100c75130c2f01208a0223
  | 6, 11 => 0x2932191915215c06001e0f310013170d1420003c1b4529977316206b293e1b204b1320231c9e192921397315022c2339a9973e00092331004d98210d85290475
  | 6, 12 => 0x290a26008f3e900f132e3e0901011b294db82005022809320f4d23200f3221240606133e0f212e09323d2132a8170416018423490d2e2f37601e311e3e232e19
  | 6, 13 => 0x2024417c0f591b5b38a83d28382b4520bf0a1b1426020c2f29841302010002321623a04332321ca28a2e37262104232304660f1a0402012917681e24490f2106
  | 6, 14 => 0x1304171e782623977a23101937a9131a670f0932944da23e03942062095c04010620321e496c4b19044313451e682f0021920c0020324b09031e6574202300bd
  | 6, 15 => 0x8030850a14177b3279050c782f4b043f1b2e3e8fb33f031b76104b18a82b072e5b1714480a3e21162c1b2b201e1a130c4d3421bc21bf24370a0f1a010919006b
  | 6, 16 => 0x1e1e00040f0337131c038d207f260f0d03491b13110f321b070d094b42314d1e4d1ba91b0f1b4021000f233e1e20242966222604163f1e3e891e205604214b3e
  | 6, 17 => 0x210d39230d065c4b2620131e310a2f504d242929233106020f0c1e3e2b32091623044901290a8a65315617310f21100316ba1b2420003c166c0144100c203f32
  | 6, 18 => 0x322f3f241c3e20131a4d2319049f8309131e07785f2013172120c1090f261e20bc2b63234b1b3f20320a26492f4c2e200420190420b6172e5232191928291638
  | 6, 19 => 0x1b20320f961b1366329e011e202014214b09202035a8a8281c84003d215e170000241316bd23320c985b1e31061ebd0a20023f190d953e105b362803131b0417
  | 6, 20 => 0x10fbb01202e9e09329e2173042eb61e2065a1034b3b3220320327bf001b262015261e232102130a1f1321378d1960207a232e4d0c8b233114321928457a1732
  | 6, 21 => 0x2e4b13161620060f3295336c811e020f045c5f1423059a1e19b95321133f321e812b3e3e291b043221233019ab37190f75231420052f372e22034d02002e20
  | 6, 22 => 0x2692021e7f31203f2902090d4dbcab3b03192b2f39051651200320a923263fbc2074171b14282e090a44ab190c0f321e390431bd4b322219010903281b01282e
  | 6, 23 => 0x1b0c373f0d8f340903201726322484193f16743d041b16bf327b160621032f003c092f1e23042e1b925e202f064b1385bfc12e8944322e132914052339292337
  | 6, 24 => 0x211e89322121092116071e0f2307bd0d022e3206312e07322397171f4c24027b9a2e010023323c13901b2905242980473d10b623211948208e0f0a4f041b1620
  | 6, 25 => 0x32e1b3f1413a2bd32313223313f21063e170d09292f172e6b3029065f4d03223e3220b30d2432892420230967144d0a2028021c20323103622e0a0004334904
  | 6, 26 => 0x133228630f291409260905452e231913731e3e97273998203193050b01732600010d001437200d0a1e0c1e2305175e00231bbf39160b0f23131b070fc87e8a10
  | 6, 27 => 0x9982b03161f202100232e281420ca0f219f840fa9203e0d192206
  | 7, 0 => 0x63e2300100000081b3e06010101030616394406032b2801000032002f0a1e2932010003241e003e3d03030426490000034c00030206290423001702060601
  | 7, 1 => 0x123004b37130601034b0037263e030632000306001b06000220020300003f0100020119034d2f1e1c000206210032092e3100090049034c061e010301014d00
  | 7, 2 => 0x202106201c02003703062301030606260305003d1e0303010532011405020303282f030d143823010303170038060600002000004c1923212e0c210617013913
  | 7, 3 => 0x2139030c0100031b011b0200000126322001312010064c13012b09060016062b3f002806293d0003290a442106230f030f06060300060444381b030323030045
  | 7, 4 => 0x4d05190304013d321b00064c0306034c0606031b060600012e093204100109032e03310101240c0103490603014b01454b194d293f0a10010032002903014b00
  | 7, 5 => 0x2038232b0204210000190302022b2144003e000d0128240116100f1b4910010121020f2e03001e0106001e201b05000014200a00234b0100382f061906063f01
  | 7, 6 => 0x219011306130637042b3706002f010321062931000121450045042b0301040f00370100010300064d000321050103004520190319201b1c3f140d0100170605
  | 7, 7 => 0x30c023806023214062920000119
  | 8, 0 => 0x60601000003010306010603000101000003
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_212 roots_212 7 s ws hint
  | 1 => checkCutEntry dom_334 roots_334 7 s ws hint
  | 2 => checkCutEntry dom_449 roots_449 6 s ws hint
  | 3 => checkCutEntry dom_536 roots_536 7 s ws hint
  | 4 => checkCutEntry dom_558 roots_558 5 s ws hint
  | 5 => checkCutEntry dom_580 roots_580 5 s ws hint
  | 6 => checkCutEntry dom_592 roots_592 7 s ws hint
  | 7 => checkCutEntry dom_602 roots_602 5 s ws hint
  | 8 => checkCutEntry dom_607 roots_607 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_608 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_449 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_536 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_558 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_580 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_592 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_602 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_607 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_608 goalM u ys) : RunD dom_608 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_608 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 120 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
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
private theorem z6_312 : ∀ i, 312 ≤ i → i < 325 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 325 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split z6_168 (range_split z6_192 z6_216)) (range_split (range_split z6_240 z6_264) (range_split z6_288 z6_312))))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 125 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 125 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 17 0 = true)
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
def RootG (s : Nat) := ((roots_608.map (· &&& dom_608)).sublists.all
  (rootCheck dom_608 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_608 roots_608 goal_608 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_608

theorem low_608 : Lower dom_608 roots_608 goal_608 10 := S_608.noCircuit

def dom_609 : Nat := 0xffffffffffffffff
def goal_609 : Nat := 0x55fff5ff40eae0ca
def roots_609 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_609 : Lower dom_609 roots_609 goal_609 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_608

def target (x : Fin 6 → Bool) : Bool := (6196942088939692234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_609.testBit r.val = true →
    roots_609.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_609.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_609, Avail mask256 roots_609 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_609 hfan 0 roots_609 roots_609 rfl hsup0
  set out := (execN C.gates roots_609).getD C.output 0
  have hout : out &&& dom_609 = goal_609 &&& dom_609 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_609.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_609 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_609 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_609).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_609)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_609).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_609 &&& mask256 = dom_609 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_609 = goal_609 &&& dom_609 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_609, hd63, hout]
  have hncT : ¬ IsConst dom_609 goal_609 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_609 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_609 roots_609 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_609, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_609 roots_609 0 roots_609 from rfl) hwsD
  have hL := low_609 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127061__k11_aux

theorem PEqualNP.Outside.V_meta_127061__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196942088939692234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196942088939692234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127061__k11_aux.upper, PEqualNP.Outside.V_meta_127061__k11_aux.lower⟩
