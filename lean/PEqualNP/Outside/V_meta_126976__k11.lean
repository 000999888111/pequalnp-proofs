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
namespace PEqualNP.Outside.V_meta_126976__k11_aux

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

def dom_68 : Nat := 0x4400440044004400
def goal_68 : Nat := 0x4000400044000000
def roots_68 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_68
def pairsG : List (Nat × Nat) := [(14, 30), (42, 46), (14, 46), (58, 62), (10, 26), (58, 26), (10, 46), (14, 62), (10, 30), (42, 62), (58, 46), (14, 26), (58, 30), (42, 26), (10, 62), (42, 30)]
def r1sG : List Nat := [0xe, 0x2a, 0xe, 0x3a, 0xa, 0x3a, 0xa, 0xe, 0xa, 0x2a, 0x3a, 0xe, 0x3a, 0x2a, 0xa, 0x2a]
def r2sG : List Nat := [0x1e, 0x2e, 0x2e, 0x3e, 0x1a, 0x1a, 0x2e, 0x3e, 0x1e, 0x3e, 0x2e, 0x1a, 0x1e, 0x1a, 0x3e, 0x1e]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a1a1a1a]
def goalM : Nat := goal_68 &&& dom_68
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0d76fed7b8342b4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880088000000000110000001100000020002000200020000400040004000400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb62a14280885f77a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46cefbb9d7cf2830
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_68 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_68 goalM u ys) : RunD dom_68 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_68 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_68.map (· &&& dom_68)).sublists.all
  (rootCheck dom_68 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_68 roots_68 goal_68 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_68

theorem low_68 : Lower dom_68 roots_68 goal_68 4 := S_68.noCircuit

def dom_69 : Nat := 0x4444444444444444
def goal_69 : Nat := 0x4040404044000000
def roots_69 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_69 : Lower dom_69 roots_69 goal_69 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 18, 26)] (by decide +kernel) (by decide +kernel) low_68

def dom_73 : Nat := 0x4444000044440000
def goal_73 : Nat := 0x4040000044000000
def roots_73 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_73
def pairsG : List (Nat × Nat) := [(22, 30), (50, 54), (22, 54), (58, 62), (18, 26), (58, 26), (18, 54), (22, 62), (18, 30), (50, 62), (58, 54), (22, 26), (58, 30), (50, 26), (18, 62), (50, 30)]
def r1sG : List Nat := [0x16, 0x32, 0x16, 0x3a, 0x12, 0x3a, 0x12, 0x16, 0x12, 0x32, 0x3a, 0x16, 0x3a, 0x32, 0x12, 0x32]
def r2sG : List Nat := [0x1e, 0x36, 0x36, 0x3e, 0x1a, 0x1a, 0x36, 0x3e, 0x1e, 0x3e, 0x36, 0x1a, 0x1e, 0x1a, 0x3e, 0x1e]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a1a1a1a]
def goalM : Nat := goal_73 &&& dom_73
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x722bcb7b06d9bae4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000000110000001100000020200000202000000404000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb62a14280885f77a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46cefbb9d7cf2830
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_73 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_73 goalM u ys) : RunD dom_73 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_73 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_73.map (· &&& dom_73)).sublists.all
  (rootCheck dom_73 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_73 roots_73 goal_73 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_73

theorem low_73 : Lower dom_73 roots_73 goal_73 4 := S_73.noCircuit

def dom_97 : Nat := 0x500050005000500
def goal_97 : Nat := 0x10005000100
def roots_97 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_97
def pairsG : List (Nat × Nat) := [(10, 26), (56, 40), (56, 24), (58, 26), (10, 8), (42, 40), (56, 26), (10, 24), (42, 26), (10, 40), (56, 8), (58, 24), (42, 8), (58, 40), (42, 24), (58, 8)]
def r1sG : List Nat := [0xa, 0x38, 0x38, 0x3a, 0xa, 0x2a, 0x38, 0xa, 0x2a, 0xa, 0x38, 0x3a, 0x2a, 0x3a, 0x2a, 0x3a]
def r2sG : List Nat := [0x1a, 0x28, 0x18, 0x1a, 0x8, 0x28, 0x1a, 0x18, 0x1a, 0x28, 0x8, 0x18, 0x8, 0x28, 0x18, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a080808, 0x2a2a2a080808, 0x383838080808]
def goalM : Nat := goal_97 &&& dom_97
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdecadb0398ad181d8c4f644474e3af663c80538f19c1228c
  | 4, 0 => 0x74e3af66
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d47f53ec9faceb07633
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000014001000140010028000000280000050000000000000080008000800080040004000400040000028000000280000000005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfd6effffac4eac4efbb9044653b10291
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x222249cd49cd00000149feb6b632dddd
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
def RootG (s : Nat) := ((roots_97.map (· &&& dom_97)).sublists.all
  (rootCheck dom_97 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_97 roots_97 goal_97 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_97

theorem low_97 : Lower dom_97 roots_97 goal_97 5 := S_97.noCircuit

def dom_98 : Nat := 0x505050505050505
def goal_98 : Nat := 0x1010105010101
def roots_98 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_98 : Lower dom_98 roots_98 goal_98 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 18, 26)] (by decide +kernel) (by decide +kernel) low_97

def dom_108 : Nat := 0x505000005050000
def goal_108 : Nat := 0x1000005010000
def roots_108 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_108
def pairsG : List (Nat × Nat) := [(18, 26), (56, 48), (56, 24), (18, 16), (50, 48), (58, 26), (56, 26), (18, 24), (18, 48), (50, 26), (56, 16), (58, 24), (50, 16), (58, 48), (50, 24), (58, 16)]
def r1sG : List Nat := [0x12, 0x38, 0x38, 0x12, 0x32, 0x3a, 0x38, 0x12, 0x12, 0x32, 0x38, 0x3a, 0x32, 0x3a, 0x32, 0x3a]
def r2sG : List Nat := [0x1a, 0x30, 0x18, 0x10, 0x30, 0x1a, 0x1a, 0x18, 0x30, 0x1a, 0x10, 0x18, 0x10, 0x30, 0x18, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x121212101010, 0x323232101010, 0x383838101010]
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4b3f169776ef3c64b71b3c5285002f91776fa47045c54e8
  | 4, 0 => 0x4b71b3c5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d47f53f59d8cfb27583
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000000000014100000141000028000000280000050000000000000080800000808000040400000404000002800000028000000000005050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfe76ffffac66ac66fbb9044653990189
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x21124ae54ae500000261fd9eb51adeed
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_108.map (· &&& dom_108)).sublists.all
  (rootCheck dom_108 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_108 roots_108 goal_108 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

def dom_131 : Nat := 0x500000005000
def goal_131 : Nat := 0x400000001000
def roots_131 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_131
def pairsG : List (Nat × Nat) := [(44, 46), (14, 46), (14, 12), (44, 12)]
def r1sG : List Nat := [0x2c, 0xe, 0xe, 0x2c]
def r2sG : List Nat := [0x2e, 0x2e, 0xc, 0xc]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_131 &&& dom_131
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbc6d4bed488e93763f250fb7
  | 3, 0 => 0xd0f35ee6bc6d4bed488e9376
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x82e242
  | 3, 0 => 0x393208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000100000001000080000000800000000005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_131 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_131 == dom_131) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_131 goalM u ys) : RunD dom_131 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_131 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_131.map (· &&& dom_131)).sublists.all
  (rootCheck dom_131 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_131 roots_131 goal_131 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_131

theorem low_131 : Lower dom_131 roots_131 goal_131 4 := S_131.noCircuit

def dom_132 : Nat := 0x5000500050005000
def goal_132 : Nat := 0x4000400050001000
def roots_132 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_132 : Lower dom_132 roots_132 goal_132 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000000050000000, 14, 30)] (by decide +kernel) (by decide +kernel) low_131

def dom_137 : Nat := 0x5050505050505050
def goal_137 : Nat := 0x4050405050101010
def roots_137 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_137 : Lower dom_137 roots_137 goal_137 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 22, 30)] (by decide +kernel) (by decide +kernel) low_132

def dom_140 : Nat := 0x505000005050
def goal_140 : Nat := 0x405000001010
def roots_140 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_140 : Lower dom_140 roots_140 goal_140 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500000005000, 36, 44)] (by decide +kernel) (by decide +kernel) low_131

def dom_176 : Nat := 0x5500550055005500
def goal_176 : Nat := 0x4000410055001100
def roots_176 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_176 : Lower dom_176 roots_176 goal_176 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 40, 44)] (by decide +kernel) (by decide +kernel) low_97

def dom_179 : Nat := 0x550000005500
def goal_179 : Nat := 0x410000001100
def roots_179 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_179 : Lower dom_179 roots_179 goal_179 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500000005000, 40, 44)] (by decide +kernel) (by decide +kernel) low_131

def dom_183 : Nat := 0x550000000000
def goal_183 : Nat := 0x410000000000
def roots_183 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_183
def pairsG : List (Nat × Nat) := [(42, 46), (44, 46), (44, 40), (42, 40)]
def r1sG : List Nat := [0x2a, 0x2c, 0x2c, 0x2a]
def r2sG : List Nat := [0x2e, 0x2e, 0x28, 0x28]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2a2a2a282828, 0x2c2c2c282828]
def goalM : Nat := goal_183 &&& dom_183
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd488638ea3aab56c9424adeb
  | 3, 0 => 0xa3aab56c9424adeb26eff6df
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000110000000000088000000000050000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_183 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_183 == dom_183) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_183 goalM u ys) : RunD dom_183 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_183 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_183.map (· &&& dom_183)).sublists.all
  (rootCheck dom_183 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_183 roots_183 goal_183 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_183

theorem low_183 : Lower dom_183 roots_183 goal_183 4 := S_183.noCircuit

def dom_192 : Nat := 0x5500550000000000
def goal_192 : Nat := 0x4000410000000000
def roots_192 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_192 : Lower dom_192 roots_192 goal_192 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000000000000, 40, 56)] (by decide +kernel) (by decide +kernel) low_183

def dom_193 : Nat := 0x5500550055005500
def goal_193 : Nat := 0x4000410055001100
def roots_193 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_193
def pairsG : List (Nat × Nat) := [(14, 30), (42, 46), (44, 46), (60, 62), (14, 46), (58, 62), (10, 26), (14, 12), (56, 40), (60, 28), (56, 24), (44, 40), (58, 26), (44, 12), (10, 8), (42, 40), (56, 62), (10, 46), (14, 62), (10, 30), (44, 62), (42, 62), (56, 26), (58, 46), (44, 28), (10, 24), (14, 26), (60, 46), (14, 28), (10, 12), (58, 30), (42, 26), (10, 40), (60, 30), (56, 28), (56, 8), (60, 24), (58, 24), (14, 8), (44, 8), (60, 40), (42, 8), (60, 12), (58, 40), (10, 62), (10, 28), (56, 30), (42, 30), (56, 46), (44, 30), (44, 24), (58, 28), (42, 24), (14, 40), (56, 12), (60, 26), (42, 12), (14, 24), (60, 8), (58, 8), (42, 28), (44, 26), (58, 12)]
def r1sG : List Nat := [0xe, 0x2a, 0x2c, 0x3c, 0xe, 0x3a, 0xa, 0xe, 0x38, 0x3c, 0x38, 0x2c, 0x3a, 0x2c, 0xa, 0x2a, 0x38, 0xa, 0xe, 0xa, 0x2c, 0x2a, 0x38, 0x3a, 0x2c, 0xa, 0xe, 0x3c, 0xe, 0xa, 0x3a, 0x2a, 0xa, 0x3c, 0x38, 0x38, 0x3c, 0x3a, 0xe, 0x2c, 0x3c, 0x2a, 0x3c, 0x3a, 0xa, 0xa, 0x38, 0x2a, 0x38, 0x2c, 0x2c, 0x3a, 0x2a, 0xe, 0x38, 0x3c, 0x2a, 0xe, 0x3c, 0x3a, 0x2a, 0x2c, 0x3a]
def r2sG : List Nat := [0x1e, 0x2e, 0x2e, 0x3e, 0x2e, 0x3e, 0x1a, 0xc, 0x28, 0x1c, 0x18, 0x28, 0x1a, 0xc, 0x8, 0x28, 0x3e, 0x2e, 0x3e, 0x1e, 0x3e, 0x3e, 0x1a, 0x2e, 0x1c, 0x18, 0x1a, 0x2e, 0x1c, 0xc, 0x1e, 0x1a, 0x28, 0x1e, 0x1c, 0x8, 0x18, 0x18, 0x8, 0x8, 0x28, 0x8, 0xc, 0x28, 0x3e, 0x1c, 0x1e, 0x1e, 0x2e, 0x1e, 0x18, 0x1c, 0x18, 0x28, 0xc, 0x1a, 0xc, 0x18, 0x8, 0x8, 0x1c, 0x1a, 0xc]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xa0a0a080808, 0xe0e0e080808, 0x2a2a2a080808]
def goalM : Nat := goal_193 &&& dom_193
def NN : Nat → Nat
  | 3 => 3
  | 4 => 105
  | 5 => 437
  | 6 => 166
  | 7 => 14
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc42be8f75ed6422b1ee91f20
  | 4, 0 => 0x9df473b59d7b2b87928b1d6f8386df317f4ecec37c69fe357665555e75d120de756825a771cb39c66b5a43b25eefe7665da4855f5d5819d45cb95993598f4d495922a6e3579e8a1256ffc9d154a9c1c85498fbd3542c556d539337bd50aa70604ad6b06a489a4bd4479487be477cc8604512dc6344eb3ab0449d189140d66547401c8aed3c525f003906de9e2fcef0142f866e5b2bebd1d92ae60dc3270646582667861725efbc4d2403540922fbcad11ec60e44173d4718153258da131df5531257bb971246f5a2123e75bd0efbac520ede3b280ed5166a0e4cfba90e3f7ae708cf1b1d0855949e08305adc077c9a8706efbcb9039ec9af01a7432a01769f3a
  | 4, 1 => 0xfc72d165fbff31cff83ae8a4f62dbebef61bcbbbf5584f61ed5e0e7ceca8c95fe9dfe268e80f3774e0ff811fdf04845bda8cdf6cda45c57dd9a7053cd9a14e71d4fd27d1d349c2ccd289621acedac8e2cd43c77fcc831039c878504bc2cdc8a5bec308b7bd493540bb2f385eb9adb0c4b863a9bfb852e3cab74d1fb4b0f37945ad959604acd146d1ac328690a9e595dfa946d59ea4b3cccfa2729823a10533979ead7aee
  | 5, 0 => 0x2656c02225c723922550fc0c24a02b05236493c822da523322baaef3229d6235226ef24c224e088d221beeb222024be621af484c21707bfd2103d597206515561fe319661cb446281c9474b91c4f490d1c480d401bfc50991ba94cff1b10a0551afdda4a1ae8e0651a5f1a091a01a13c18f3709818db3619187deea017b3c0f7176e89d811a83561119fb57c0fc083090e4466570df659e60d9fc8780d4f9f3e0d3322120cc26cd40cb0defd0c554ad60c416cbe0b3db24509314bc7092764c9084a8ae808305adc07b6d45d07753e0b072d26c50704a19f0646dad505b85aba059e96dc05152d74043c969404340e7d0408f796039dd653028a74ad001c88ea
  | 5, 1 => 0x4e20c8524d43eb7c4d18ea374ce3582f4c28418b4ba3b5be4b9f98504b4e2afe4ac1c11448a155ba484edc4b483c329b480a60eb47fb8b9347b01c0a4725e9f6455640e343c37b2543a172ba439f292a4302b2794204659e3f7dcaac3f6bffc93f2929f13edf299e3e3585893d9ec1593af31aae3a8674483a75ae5339e7725f396fea3d38faa4e636f3c94636f10d8f3656113d35ecf19a35c5319f352a89fe34dd3779348078fb3461a54531736b9e30962b503056ca7a3003c6e02fcef0142fb80a392f65069f2f51163c2f302fd32ec583ba2eb993ea2ea52f2f2e1ad3a92ca3b62a2c7b91922b6d70512b4d119829bb4e6a27ef0e5827a946da26678617
  | 5, 2 => 0x7947312e794313c07897565f7731f1d07693318f7572c5fd756241b075252a0e748ca720748c96717449c3f4741431ec7386e30a736f324e72d0720d726d169e71ce565d7094af436b5a6ea46abb83716a50d758694028d6681929c367ac835d66f2f417667697c364c6a2da64b1f5f96368ad0f632227506319d0996203de1060bbe2ec602b7ea35f704bd55f09e49e5ed18b945e9c63195e2826175d5449dc5d13d54c5d05c51e5ce18c2f5c5d0f5a5c3115525bf068f45b927f025b6830995a95822456ffc9d155ea6da755c01f3e552c554d54f58ee653fa3b92539cb8dd538d952c5266cd43524db95151d052e65154264b506b1d7f4ea751074e67a35b
  | 5, 3 => 0xa010920e9fa3eba89f018bce9ead02a59d944bc59c3bcaf49a5cdf329a3cb09c999df05b991e4fe198b1a97b9887d1c298188bcb97fa8b0b97f202f49721aa129715be219648692494e8e4cc948e70b1930afe3390f7bc9b8fdbc43f8f10b7378eb56d0a8e9a58a68d9be2028d3e1e8c8d13c7458cecfcad8ca720df8c385a768be015848ba7be6b890d5baf88f651b188cf3f1a88c5490f88a43dd588896b53886b176f87bf84f987960d31872aebee86a125928690491b8668d3808415676782d6a5bf82b13d9482990a5681f232c68066ce2f7f535a537d3bde027cf0f8fb7c77727c7bc443c27b2593e07a4cf54479e7186379e1d40179e04ede79752d9b
  | 5, 4 => 0xbe7d2ce9be5ec0a4be244876bcbc29b2bae95c90ba90781dba88b2b0b9ccfbc3b97a0735b9599942b8841944b86a4d14b7b42389b78993f3b6a76d70b699cd21b62d26bbb5c1a441b540b87fb53988a1b4e36143b4ce675eb4cce23bb2bd456eb26138feb21e852db118e170afd51792af793a7dae85f3e4ae5bc5abae14abbcadf86a3cad59a9fbacc9b4dfac5b3db1abc448e2ab2c7e4fab213527ab129e04aab9ae2daaac7964a783ca4ea73f3ef3a718a90ba66767cea630e4b7a5c3f2e9a5be4d95a5742d81a561a3b8a507871ba48f8e33a41c313fa3f0cdf2a263d493a2566d9da2302290a1c37c2aa1b44e5da16c9587a112adbea0af524fa042abe9
  | 5, 5 => 0xdcf19ea0dbac02f9da8cdf6cd9ee1f2bd9a7053cd95dce47d7e2c56fd771b204d75c5b2bd7285e51d6dd9325d6a15fe7d6029fa6d595f940d4af66f8d44e973ad43abe4bd40ae33ed3c73ce3d39e3cd8d3895f04d357d2fad349c2ccd2ab028bd2854042d24336a7d23309a3d1e68001d1c6633dcfe07b60cf8ffdf3ce3095b4cd7316bdcd43c77fcd2a4cc7ccb8995dcca5073ecc9e5458cc147ef7cbe44ff8cbd311bacbc067f0c9e8f544c9df4664c9c732e8c9832616c89f1ae3c832747dc7d9900ac7331209c65524ebc5cdd1d7c54ddd41c4096bdac3e2e50ec36aab99c2837831c22c7930c13cde94c073de31c016f751c005b7efbfeafd49becb670a
  | 5, 6 => 0xff2335bdfe0ecbcffbd41124fb6c8878fa25a661f8b23fa9f6fe7ebff527940ef51e6f50f4f7dfdbf4cb76dcf4b98f20f488d3cdf45b2684f4591f9af42cb69bf1df0125f14040e4ef7f1a45ef7d2324eeabcd9dee90ce1beb0f176aeb029d96eafc8156ea98fa68ea6edbbfe8f3c8eee7f91d01e79bd4f3e7707733e6b0dc3fe6a6e634e69df1a2e60dc884e4f68609e49c75b7e34bb793e1eaedbee0ff811fe0aae0f2e0a0eae7e092dab9e060c0dedf7e2bb9df7c2190df61aa35df5d8cc7de7fb58bde764d9ede06dd3bdde453b7dd011925
  | 6, 0 => 0x73ede6df72d0720d726d169e71ce565d70fcfd8970fa15b66f5210146cc4aaa16adc143069d6501a66a6a91b658e4d5b647e933a5ed18b945a6ada205a0cb0625456cea55206319551bd99d650addfb54e4642df4d8208114c0ab9934b9f98504b04f57d4b00d80f4779b0d84239c1da4165a55d3eaafa6f3b2974ca39d6ee123526715e33c2e50433aa5357333f321432343c4d2f302fd32e1ad3a92d25f4e8270a8699267920d125b7ffe12501f40323ef5931237e910020d1bbbc2073258420651556203157071fd99fd21f4313051a5f1a091a34cba014c58eac109ceded0d402dbf0cb0defd090ac2aa0813d58c06d345d2039dd65301d46564015ffc6a
  | 6, 1 => 0xb92e3b82b8db46f4b7cb8cd3b5c0198cb4b05f6bb2bd456eb21e852db139941cb0324e2aafa21806ae7bcd63ab3398cfab2588a1ab1b9296aa8274e6a8838323a7c063f5a5c8a78da5742d81a51f8d54a5159749a507871ba4d56d40a4c685cfa46c757da468c6daa3f0cdf29f018bce9e62cb8d9b9d0ab39b163b219a5cdf32987f8fa09812e93a944a248b92bb2c5a90f5d24a90892b599058fc5a8d13c7458cb5310d8ca720df8c9f5e4b8c4e3c6c88ad2d798857917086f74cf086a12592868c2bad848ba3b383dc1f8882fcfafc7eea78d57deeb3977cdef97679ae3503794313c079418e9d78e47d8878d66d5a785e74727828c51d7731f1d07693318f
  | 6, 2 => 0xf83c87b1f4787342f42cb69bf42118d7f3d9b301f32e404cf28f800bee0d0d5cee03b1dfec1df33cea6bd143e9d01b7ee457c5c8e2043756e0022aa6df5d8cc7dd681cfadd459376dce6fd3ed9ee1f2bd6d2f1c3d3bd8d00d2b912b9cd91d573ccfa3525cca5073ecbea7b04cabb8737c89a5d1bc76847cec6fd268bc6dc339fc2353370bfecd97bbd26ec0bbcccdbb9ba3bc79db9e795be
  | 7, 0 => 0xf28f800beb7f32fbaf0357c5a476d7089e62cb8d7d4ff3567c4039357731f1d07693318f6a3d53ef6607e8da5ed18b944b6bf9524b00d80f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x61a888f5a40678510a3
  | 4, 0 => 0xc969aae4c985c9b4d734d954726cc814a339a9b46a6c8814b5397164a339aae436548814d6e4d8f45c548814d6d57064c2e570a49ce571d4e1adf9b4d6b8a864
  | 4, 1 => 0xc985a9b4cd75cae4d6eda9b4d775c9b4d6b8a8f49ce4d8449cb91044b539a9b4b539aae4c33911b4d6d4d8345c508814d6e57024c8e5704472b83014d739f1b4
  | 4, 2 => 0x9cd57044d774d954d7757154b4d57114c2e4d914c339a9b4c2b911149cd57074d6e0d914d7a1c9b4d7a172249ce97274c8d57044d7757164d79510a4c585cae4
  | 4, 3 => 0xb539c2e4cd91aae4bab8a814d0e57014a0e4d81472b82004d79211b4d7a1aae4d6e8d914d7757144bae4d8146ab81814d775a9b4a931a9b4a931aae472b88844
  | 4, 4 => 0x72b93044d66cb114c37e7224b4d57264c2e531b4c2b93224746c8814d6d8d914c351c9b4c351cae4d79209b4d7920ae4c2e57034d8d57034c2e57294c8e4d814
  | 4, 5 => 0xd66ca114726c8814bb69aae49c6ca814d6e4d864d6e57064d739e9b4d6e4d8b4d6d4d914c2d57034c2d57294d66ca914c8d4d8149c6cb014c931a9b49d30d964
  | 4, 6 => 0xd6dcd9149cfcd814d6ed7034d6e4d8345c5888149c6ca014d7a1c2e4cf867224d796a224
  | 5, 0 => 0xd77e72e2ca017152205006b72b87a6ba939c9a5d77e72b2abaeeb95c19674572b80aebc939a9b5d6e571112bbb5ae2a4575dd72acdaeb9ce171b5d796eb95cbaeeb95cad75ce72b4daeb9cd57125
  | 5, 1 => 0xd775cae36a0326172b9006b9ab8aa6b9d19aae572b8a9102b867395c6d75df72ac8aebb539c9b5d77e73556bae7395c4d75da9ce572ebc97daae5d7aaeb95cbaf2b55c9975dd72b92aebbee572d5
  | 5, 2 => 0x9d3171502baefce72a9406b9ce0da6b5c548815d738d9a2abae72e3c5575ce5c68aaeba939c975d77e71b2ab7e739560575df9cb8aacf72b93015cae572602badca22229774e72b8f2eb9ae57155
  | 5, 3 => 0x186739369af26172b940619cb9126b9cbd715501adaae069aeecb72b975b936688aeb5c5488a5d6e571e22bae735366975b95c688aeb9cd571e5d739aae34baefb9364575df9cd4daebbf39aae5
  | 5, 4 => 0x9ce571e02b39cae340575ce5c588a80d775cae4d739d2e36b7e739360575ce72b8e2df9ce57015d795cae14b6a7396ab975dd5cacaa809ce57044d73972d2abbaeb95cad6739626c0a80b539aae4
  | 5, 5 => 0xd78672e44b39caf360575ce72b83aebc8e572b5d6e4d9722baeeb95c9975ce72b0daebbf397145d775cae44baed4e5c55786bbee4daebbad572b5d6e582e56b39c9e3605673936680a80d775c9b4
  | 5, 6 => 0xd7a23b95ca035d0726d35d498e4dace726cb815d7526395cbae71b2a454064c2d5726b9ce57045bae572b02baefb9444570ce72b942eb9d11cae5d769cae22baed4e6ab975e19ce4daeb9ce592e5
  | 5, 7 => 0xd76673936bae73a5c9975cf9ce4daeb9ce4d8e5bf39ca202baf2ce446d75ce72acdaeb9c6cc155d791cae36baefae2a4575d29ce4dada9ce57015d739a9b22a035e872b935d29ce57280d739d1b4
  | 5, 8 => 0xd73a43956a035dd5c552fce5c540ace726c8815d775cae42bc35ce3655406172b88a6bc985aae501867355c9af4e46ab975ce92b90af0d77dca25d739a9b30badcae3c6575df6ab88aeb9ce57065
  | 5, 9 => 0xd73972b2cb397ae2a0575ce78e4dace726cc015d739e395cbaea4e72ad77619ce572ce72b8f1a5d775cae2aa035dd6ab935ce80e4dadf72b88815d73971422b7e7355c05786bbeb8aaf0d6e4d915
  | 5, 10 => 0xd7527395cbae7375c45704e72b80a80bae570149ce971b02baf2395c9975e172b88aebc339aae5d739b2e36baf4ce6ab975e46ab95af0d6e4d985d6e572c22a035e4726d35dd72d572ebcae572d5
  | 5, 11 => 0xd79572222badcae564575e46ab8da80d739c9b4d739cae40b39cb25c0570ce72b80aebbb31cae5d73a3b936bae72e365975cf9cb8aaeb9cb8a8e5d73a3ae44bae72b365575ce5cacaaeba939c9b5
  | 5, 12 => 0xd739cae20a0273a3605386b5c548aebb939cae5d791aae52a035ce6c6d35ce94e572ce5c548815d739cae1ebaecb95c4575b9364472ebcae4d915d78e7395cbadcab364575e59cd4daeb9cd559b5
  | 5, 13 => 0xd75a7395cbae7395c9d6cce72b80aeb9ce551b59ce972602b39d39360567ce726c0aebbf39c9e5d73a43556b39d2e440572ce726c0ace72acd815d73971b2ab9672e440572619ce572ebc8d57035
  | 5, 14 => 0xd791aae4cbaefce72b577eb726c8aeb9ce55855d7397262ca035e46a6d35d49ce512eb9ce57285e1aecb95cbaebce72b975ce5caca2f0d795c9b5d6e571b22a035ce365935ce6ab8daf0d7957225
  | 5, 15 => 0xd751cae22baea4e6ab9406b9c6caa6bb4e57265dce572b22bae7486a6d67395c6c0aeba938d955d75272e2abae5b9364575ce96d4daebb739cab5d72d72222baefdd72ad75df9ce172ee9cb95955
  | 5, 16 => 0xd73931b2aa035b93645274b5c880a80d739a9b4d77673936baeeb962b975dd9ce572dfb539aae5d6b8a911cbae3b95c4575ce8ed572e1bf39cae5d73971b28bad72b2a4575d4726c8aeba939a9b5
  | 5, 17 => 0xa939c9b02b527395c0575dd72b8f2ebbeb93155d739aa636baefdd72b975b9446c8aeb9ce57235d6e57111eb3a6355cad75e56ab88aeb72b95995d6d572b22b3a5b9360575de9ce572ce991dcae5
  | 5, 18 => 0xd739aae54bc2fda72b975dd72cd72e572b88815d6b8d9522ae572b220572ce6ab80a809ce4d814d77daae4cb39cae400575b95c4482cf9cb8a8159d1dcae02bc2d4e72b9672e56540aeb72b95865
  | 5, 19 => 0x9d31aae36bae7426a6d404e98b8b26bd139cae5d6d571b22a035ae2c4535dd72b96a80d738d9449ce531b02bae739562975d09ce4dace7288d8150185cae4c9ae74572ad75ce72b8faeb72b95115
  | 5, 20 => 0x13971602939cae4e0575cb6ab88aeb9ce51055d776d395cbae741726d67395ca80aeb9d05cae5d77e73a5cb3971b2a0575ce72b86a80d739f9b4bee572602bae74372b975ce5c98a2eb84e4d915
  | 5, 21 => 0x9d324355ca0359b2a4535ce726c52df9ce5781501ad715229aec395cad6742726c0a80c8d57014d785cae4cbaeece5c55674c96d572eb90d57115d76e73944baefce72b15cae36440ace6ab8d815
  | 5, 22 => 0xd7567395cb2dcae220575df72b852ce96d57015d76e72e2abadc9b2a45406b6a6c8a00d6d57114d796a3936bae74c5c5975dd72b88aebcb51cae5d7767355cbadc9b223175ce5c542a80d739b9b4
  | 5, 23 => 0x9d31cb536bc30ce72b9404e36540a009cb8a81401adcae0c9adcb5364575e49ce4daeed738d955d739cae12b3a4355c05404e98d4da6b726c8855d6e57110abae7355c1573e19ce572eb9cdd7265
  | 5, 24 => 0x9ce570502bae74672b9403936440a4e5c98a8159ce4d9502a02735360500395c440a6bb2e57265bb39cae02baf2df9c8975df9ce55aebc97dcae5d73dcae4cbaf2b94c6d776b726c8aebcab93225
  | 5, 25 => 0xc339cae08bb75b9364575dd92e572eb9d31a9b5d739ca214a035cd726d386b72b82aeb9ce57085d6e559114a035ae284527355c980ace72d4d8159ce572302ae5722220575ce986caaedd738d955
  | 5, 26 => 0x9d31c9b02b39d315c0575d19ce4daeb726c8815d74e73936bae7393c6d404e5c500a6ba339cae5d73971514bae9ce72b975ce72b8f2eb9d05a9b5d73a0b55cbadcae223575cd72b912eb9c6ca815
  | 5, 27 => 0x6b9d317145bf39d2e02a035b75c4535b9364452e19ce572b5
  | 6, 0 => 0x1aefce6ab9786b9d2dcae6d7967395cadb5ce72b9111601aefce5c55406b9ce4d915e1ae7395c6d806bbf39ca25d73a5b95c45806bb539cae5dfae7395c45806b9ce4d975d73a4b95cad806bbae572b5d739cae3645b86bcb39cae6
  | 6, 1 => 0x1ae7395cb14070d77dcae5d7967395c6db5ce72b959b6e1ae7395c898000d775cae4017e7395c054070d739c9b50139cb15c0575df9ce5aae600030ce72b935ce72b95a56ddae73962b9806b9ce4d98501aefb95c4575df9ce57156
  | 6, 2 => 0x1c35ce5c55776b9ce57116d739cae5699b5ce72b95a26dfae7395c6d806bb339cae501af2ce726d406b9ce559b501af2ce5c89406b9ce572b5d739cae2a45b5df9ce5701601ae72e2a4575ce96e572b6d739cb15c05806bc339cae5
  | 6, 3 => 0x1ae74772b9406b9cb9595501aea4e726d406ba939cae5d739cae5685b5ce96e5726601ba7395cad77eb9ce5726601ae74b726d406b9d2d722501bf5ce726d75ce72b931b6d739cae446d806b9ce571b5e1ae7395c55b5d49ce571b6
  | 6, 4 => 0x139cae5605406bbee57265ddaf2ce72b9b5ce72b93226d739cb55cad806b9ce531b501ae739446d406bcae5711501adcae5645406bcb39aae5d739cae5655806b9cd572b5d7767395cadb5ce84e571b600035ce726d0000d739cae4
  | 6, 5 => 0x1ae5b95c45406b9d2daae501bf5b95c4575ce72d571b6d73a6395cad806b9d09c9b500035e46ab9006b72b8d915d739cae3655806b9cd571b501c35e572b94000d7397164d77ed4e72b9806b9ce572a501967395c05406b9cb8d955
  | 6, 6 => 0x1ae7395c15404e96e5701500035b93645006b9cb9315501ae73936554000d739a9b400035b95c4535ce98e571b6dbae7395c6d8000d739aae401aeece72b94000d738d95400035ce5c55006b9d21aae5d7967395c05804e72b8d815
  | 6, 7 => 0x35ce5c51004e72b930150139cae4405776b9ce57266ddae7395c8980009ce4d81400027395c0535ce72d57266d73a64b72b9806ed739c9b5d739cae3605b5ce72b9315601ae7355c99406b9ce5a9b501adcae4445786bbf39cae6
  | 6, 8 => 0x1adcae2a454000d739bae4d739cae4c058000d6b8a914d739cae4405806b9d15cae5d739cae5679b5e5bf39cae6d77e7395cad806b9ce4d815d73a6395c89b5ce72c572b601ae74c726d406dd739c9b5d77e73968b9b5ce96e57016
  | 6, 9 => 0x1aefce72b9406b9cb8a815d739cae5645806b9ce589b5d73a6395c558000d735cae401ae74c5c5577ebbf39cae60139cae2a05406bbf39cab501af2b95c99406ed6e57115ddae7395c5580009cb8a81401bb5ce5c5575ce72c571b6
  | 6, 10 => 0xd77e7395c89806b9ce4d9a501ae7395c7975ce72b8a81601ae7395c69406bbf39c9b5
  | 7, 0 => 0x35df9ce572eb9ce58ae5ddae7395cbae7395c55406b9cb8aa6b9ce57265d739cae44a035ce726d006b9ce5726b9d2dcae5dfae7395cbae7395c6d75e59ce572eb9ce572b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000880000015400000000000002a0000002a00000050000000500000008a0000008a000001100000011000000220000000000000015000000150000002200aa00aa000000440000015400000088000000880000005005500550000000a000000aa00000004000001540000000002a802a800000000055000000
  | 1 => 0x22002a0022002a00440044015401540088008802200220011001100150015002200220022002200440044000000000088000002a800000110000001100000020002000200020001400140154015400280028002800280050005000000000002000200aa00aa0004000400440044000002a8000002a800000550000005000
  | 2 => 0x88008800aa00aa011001100110011002200220022000000440044004000400088008800000000011001000110010002200200022000000440040000000000088000000aa00aa011000000110000002200000000000000400044000000440080008000aa00aa0100010001000100020002000000000004000000040000000
  | 3 => 0xa200a000a200a00144014000440000028802800000000005100110051001100a000aa000000aa0140014001540154028002800280028005000500050000000a000a0008000800140014000400040028002800000000005000400050004000a0008000a000000140000001540154028000000280000004400550000005500
  | 4 => 0xaa000000aa00aa015400000154000002a800000220000005500000000000000a800a800a800a8015001500150000002a002a00280028005400540044004400a800a800000000015001400110000002a0022002a0022005400440050000000a80088000000000144014401440144028802880088008805100510000000000
  | 5 => 0xaa008800aa0088015401100154010002a8022002a8000005500440050004000aa008800880088015401100000000002a8020002a8020005500400055000000aa008000800080015401000000000002a8008802a802a805500110055001100aa002200aa0000015400440044004402a800880000000005500100055001000
  | 6 => 0xaa00aa00a000a0015401540110011002a802a80088008805500550000005500aa00aa00000000015401500154014002a802a002a8022005500540055000000aa00a800880088015401500000000002a8028002a8028005500500055000000aa00a000880080015401400110000002a802800000000005500440055005500
  | 7 => 0x5500550055000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x666d65836e7dd1aec45a0a0204c2a01999b5960db9f746ba22600c015142895266164836c5d81a64cc2c906d8bb034c8884100401040013116b281a33ae846444c61826e3cd1aa8898c304dc79a3550030040008814021330b241b62ec0d3266164836c5d81a60880c104d839034411018209b0720688000000000000000
  | 1 => 0x6bafef3f56f7de9c9b9dd77cfd7dbf75373baef9fafb7eea4c7759f2b5b6f4c498e8b3c12a25e18931d16782544bc30260a28f0420838404c1451e08410708490c0b24122054196de7e9b7dbbf57cecacfd16f175eab15959ca2cc0e1952204c2e09a6c9e8ba2010500300104140199b5960db9f746bb33682c09534a897
  | 2 => 0xb67174c3ed5da1e76ce2e987dabb43cec8c4510605048115b388a60d4a490b3b23114418141204528a02181521042c64040410204008104808082040801020945070c2ed1ca1e320202081020040824040410204008101330b241b62ec0d3044060826c1c81a208800100501002440000000000000000000000000000000
  | 3 => 0x4dce8bbc3aaa5f3a931d16782544bc31263a2cf04a8978624c7459e09512f0c6f6d6fa77e7dd5be9a98d74cfc79ab7535302e90e8a154ea486059209102a0c4d4c0ba43a28553a921816482440a83124302c90488150606a005521c04029909000a24100004101a80d54cf8390b642400289040001047b3ebae1f7bef8f7
  | 4 => 0x9dd2fafefd9eaff3332534f923045ca2664a69f24608b944cc94d3e48c11728ff7d7fe7ff7df5fff67a3ecb26c2e8bbfdf47f96eda5d5fffbebff3ffbefafffb3d1f659361745db23836c92640e8b2fdc5fb9ff57697ddd988f32c8a0922abb311e65914124549b9d17787554be75263a2cf04a8978624c7459e09512f0c
  | 5 => 0xbff3fefffddfaff77fe73dfb73965eeeeece79f6470cb955ff9cf7edce597bbbff3fefffddfaff777673cfb23865caa774a6bf2e628bdcccc94d3e48c117289dd29afcb98a2f73332534f923045ca3777beffbfefbffeeccf4dbe49d13f2cd99e9b7c93a27e59b33d36f92744fcb3667a6df24e89f966ccf4dbe49d13f2c
  | 6 => 0xffff9ffdbbeb7f7fffffffffffffffffeefe7df64f8df977ffffffffffffffffbbf9f7d93e37e5dffff3ffb77d6feffffffffffffffffffddfcfbec9f1bf2efffffffffffffffff77f3efb27c6fcbb777a6ff2eea9fdeeccf4dbe49d13f2cddde9bfcbbaa7f7bb33d36f92744fcb3667a6df24e89f965ff9ff7ffeefd7fb
  | 7 => 0x7ddfcfbec9f1bf2e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4212021105122c00842404220a245a0a082001441104b4141040028822096184217921105922c000400002208005800080000441000b4d600fc92000e980fffddfffee91ff8335803f248003a6026b007e4900074c07ffeeffff748ffc19ac01f924001d30135803f248003a603fef737f7ba43b60b29ee036d7481641
  | 1 => 0xbef85ffa6601df01fffbbfffdd23ff050516481e2244ca0fffc2ffdb740ffc0bef85ffa6601df00008024040002240194f701b6ba40b20921c203413000600a290480862004501fffbbfffdd23ff0575a05fcc3206ea00020090100008900fffddfffee91ff837df0bff4cc03be026b087e4944174cb41610d012882a996
  | 2 => 0xffbfedfdfffeedfe820f400b33fc41fd041e801667f883f8003d00248bf003f00022000116e007c820f400b33fc41fd041e801667f883f8001100008b7003effbdedfdeefaedd2820b400b11f441a40000800001a80140001100008b7003effbfedfdfffeedfe000f400922fc00fc0008800045b801f0002d002403d0029
  | 3 => 0xa6bfe86cf77e4d7e4874c0d06edc18f80008800045b801f5f7effff733defa99ac23f92516fd37dff7fdbfbfffddbfe8a5fa033cdf915f900bf00659bf023f0007a004917e007f4524d010e6dc8af80008800045b801f100bf00659bf023f2017e00cb37e047fff7bdbfbddf5dba48057803289e8114cd611fc928b7e9be
  | 4 => 0xffbdedfdeefaedd2ca7bc0db5df459a50416801623e88348000100000350028e397e80dfbfe65fec22fc01b77fc49fe8a5fa033cdf915fa083d002ccff107f00022000116e007c820f400b33fc41fd845f8036eff893f900bf00659bf023f00022000116e007d7dfffffdeeffbefefbe9ffe9ddbf7df0021190108b7893e
  | 5 => 0x653fe06dbffe2cfeca7fc0db7ffc59fd94ff81b6fff8b3f900bf00659bf023f4107a00599fe20fe0004400022dc00f994ff81b6fff8b3fb29ff036dfff167f0007a004917e007e0004400022dc00fbfff7ffffbbefff4fffefffff77dffe9657df26faefb3ed37df0fff4ccd7bea00100c80801ac49473def436f77d36e9
  | 6 => 0xa2d7fa0ef37f577e828f640f33fe65fefbe9ffe9ddbf7df4d611fc928b7e9be00423202116f127dcf7fd0dbfffcdbfd94ff81b6fff8b3fb29ff036dfff167f4107a00599fe20fe0004400022dc00fb9effa1b7fff9b7fb29ff036dfff167f4107a00599fe20fe820f400b33fc41fc0008800045b801f7fdff6feffff76ff
  | 7 => 0x32bff937dfff9f7f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308180018408000c202000510100020810000841400042080002103000108100008404000000a000000400000018000000800000020000000
  | 1 => 0x90011020e120810009820600491050024881001204100090202000e1030005082800284100014206000a102000508080024414000c20a0006104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 113 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 113 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 113 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 113 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 113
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
  | 3 => 1
  | 4 => 228
  | 5 => 806
  | 6 => 177
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb3a34be9
  | 4, 0 => 0x45a019e04424544e43c37b254345cd46434227fb4324bae4421798e53f7dcaac3e0cd8f73d83fb0d3b730abe3aaf7b97399e7c783999ee303977cf5f38fb2def38681e5d375f64c2358c69a8341c648b3388f3cd31904f602fc2f0d42f302fd32ececf0c2c6b25712c5a60692bedba032ab27b922763403e2656c0222606432325fa2f5d25b7ffe1241ba32624158b76223f352021551e631fa3f4661f4dd0011c9474b91c2a16e21bf5b478198f8b181844710a16c835c61577187c132e2e73119fb57c1167d0911141318c0f6700b50e5cec110e3656290b5c40c70b4a095a0b3149530a8f73da09bbe9520884aa390546b81c051fced600a72dbe00986949
  | 4, 1 => 0x82127d5381cfd0dd7f535a537f0f5f0c7eb49a127ccae8fa7cb6a3c57bc9d59078dd322d77e276457731f1d076d4ec7e76bdee537693318f75c6951d74c965667199107070e982b36fcb25916e02b2d36d932e0b6b9315236acf8a9f6abb837168d9b6cd67c8e903679aeb10672e4d2b66f09c8b65bbd6cf652f51366322275062bb237b6283670f621c633a61f81d5660855dd45d6313c25d05c51e5cd9b8335cc745115c724a7c5c2884d0581fc8575706a93356c623a6551dbac0539e1979531cab965257c727524211ca51b906e650206c1e4e6a80c34e265a204dd813434d2b091a4a3efad54863204c47fb8b9347a717af4725e9f646ee64e0468729b5
  | 4, 2 => 0xcd91d573ccd5f0f4cca5073ecb1a82cac7d9900ac4c9451ec27247a3c17d23eac0de63a9bffc8cc5bfd51df0be244876bdf6d4acbcf3bd6fbadeadf1ba90781db9ccfbc3b92e3b82b84728eeb7b42389b70ab84ab3ec5885b3c9c58ab2bd456eb21e852db1a0180eb18af607b054b904a76e227aa7557c2aa60ff5a3a596bc9ea5742d81a507871ba4d56d40a468c6da9f018bce9f005ba99e62cb8d9e0ebaad9a25078998f4e9d0989118bc97b3d86e952eb6139200645c91b196f590f7bc9b9058fc5a8ed128af8cecfcad8cd46b708c4e3c6c8afb5dd08af1c14e89fe1a1b88c4a6a085c0d7cf83f81ece83b560bc830a414f82b13d94826b810e825ffab1
  | 4, 3 => 0xfeb6e4f9faa13271f8ae85e2f830add8f67917f2f5abf807f484e119f0853988ef209f5aeeb619e2ec668427ea9738dfe9d01b7ee7707733e7503bf8e589b8d4e4ebf2c2e19b4941e092dab9e060c0dedff41a78df83bd87dea2bd9fd9ee1f2bd957455ad7e601add6dd9325d63ed2e4d5e041fdd4523154d38286d9d37058b4d2d19873d2ab028bd14711c4cfd20b1c
  | 5, 0 => 0x18d0e71418776a2717a5b0c9178acc3d17555dc316acd85d15541cac152cb72c148fe26014575f2a14061c0413ed8d3a1386cfae137f9de7129a0179125e4561123712e911aca80e10fbd478109ceded1092e6ea105ef085103e5b50102ac6f71004cdd50fc030440f9fd6d80de372030dd7bff10d0435690bfab1cf0be9e4c80b1b28c10aefe6470a5ee45c0a5829ce09ba34f709b9698d091d291108d87d5108888e060813d58c07acd1b70775154b070e117606a0bbea0601fba90537b6f805199a790512dec904c95bd20422785d0346c7da030db15b02f54363026ec0ef01ebb46c01e81c9f01d000ae017b76390117a912008ea80400776a2300409434
  | 5, 1 => 0x2fc515b92f44af492eac79322e3aeaa42e300ecb2d25f4e82c8734a72c74c1a82b6507872add4b592a3e8b1829c7879f29aab448295ae139290bf40728d3035528665cef286095e5281d30ba27c1d5a4277e707927600886270a869926c1484525f46efa258b2ac1258a98a6255b6f1c2555aeb92504c67e24c80d662446faab23a8fe2e23a52669237e91002354e5ec22dfd0bf22df01f522a88034229d3499224041b421a2bc1e20d1bbbc20a3c53c2090f1c01ef6aef51ee203341ea4e71e1db9bc441d75ee971d3c17421ca4d4d51b5ff1781b57039a1ab843591aaacd081a7966391a602eed1a34cba019f3888719daa5f819960b5f1973a22319622241
  | 5, 2 => 0x44fd430d44e01bd044aa3f7343ac6ca843a25613430068e9427dd6df42423f8441aa3ff6419108aa4165a55d4130f9fa4026fa933f823d593f5a663b3ede39623ebba5fa3e7283383e3f79213dfa44b83d0f7c8c3ca466393bc42c9d3baad6073b85fd373b1e783d3ab574b33a314c1539bc879d397c420c397a5d4d392cb51038a1200d38a10278386c87eb385be4a538025fcc37f2f22b375c2ed2375431ea37109f8c370a3f93367b5bc935e96ad735b750fc354aaa963526715e34c847d23444375a34441a4633c2e50433045f9332659f523201e13431fe9b7d318fbe193189038b3102170230eee17030ec0bc130b12ccb3050212f2fe36f8a2fcf1b06
  | 5, 3 => 0x5565f996554cc24a55215efd550383f654e01be454dc723254773f60546e62c55456cea553a46e7a539ba55a5348859e52e0b16152775f9a523b2160522e526c51d5032651c0ccb15148a1d951330dc451220c7050b5660a50944d834f916fa24f43aff94f2fa2844f230fb34eda20974e90e2434de443f64dc266874dad6b5e4d8799df4d8208114d39f5714d3953024d37fbac4c361ce04c34315b4c0ab9934bf8e7234b74c0674b6bf9524b4b45bb4b00d80f4ad600264aaf6abd4aa0e01c4a0fdbb249d959f149a03a94498e23ef49471a2d481ce1a947d8471047b03b4347923692476ba0aa470917d4468729b5464cff724557edd7452e47ad452c2848
  | 5, 4 => 0x6a75105b6a3d53ef6a30ca5e69d84dbf69b96c3b68b148866872e5f5683af68c67a056096790bd4a66bfeb4a66a6a91b66a03501660f131f6607e8da65c9deb665966d9b6531c41d6529c7356447031a64405649641fba23641335b862fc06a962850eb16283670f624c9be361a6881061987a4f6127042f60f3cd2e60a7db0360536104603b349d5fd1f9ca5fb4a0c35fa43b545f4de7a15f2f79de5efc00f25ed18b945ec1a10c5ebc1cea5eaf27605e925ce05e91b9c65e6b245d5e25b67a5d42f9255cf60b5c5c2884d05c13b4445b0e0af15afb8a335a5cc9f25a3539505a125bc959a1a0a758c144e35880c6c9581fbb2d57080b7956eb4516568023d3
  | 5, 5 => 0x7cac0c307c59e4bd7c46d95e7c4039357ba8191d7b6e802f7b579d5c7b0a530b7acfbfee7a9d00b07a8c81617a86d39f7a46f99879edc12079caccbf79a8c6fb7986bd4b79183bd7790a06ba78e31bcd78d66d5a789ad02a7863e78178445b8c783e71ec77fc0fe97731f1d07693318f7653e97075bc9fb37551a20f746acf2e73ede6df73da9b7b73da5391736e63f9733bdb3a72df8588728397407249004671d1b9d970b1c4fc6ff0d0556fec7ba76f5210146f4e38a26f223e9a6e6635a96e4f02076df0f2f06dc775686cfde1ab6cc27c0a6cc07d616c81b4d26c23bbc96c150e6c6be21bb06bdb74cd6bbcb7f46bacfa1c6b71f0116b5413516adc1430
  | 5, 6 => 0x9058fc5a8fea6b188fe222438f9e40098f63d2bd8f363f238e7643198e2aa2388daf8f678d2633b18cd40cef8cd2f54e8c8ceb4c8c4e3c6c8c1fa1218bef54218be66d738a256dee8a0fa31088579170883667b9882688ce8824a6eb88057d94878d403387843ac1877dab678722b03d86f74cf086deeb26868c2bad86715bb0866153c48660539b86371cd3862cdaaf85f6fdd085985c92856765ce852a63f4848ba3b384031eba8385d88b83828045826b810e82306d4e8221e997821abad082127d5381e1f5c7817c25dc8171f7da80d3379980bf766d806c33c47ff85ecc7f37c0467eda71a27ed689347e69e2ce7e1f423e7deeb3977d4ff3567cdef976
  | 5, 7 => 0xa4d56d40a4ae9374a4970b0ca476d708a468c6daa3f84acba36fefe9a291cd38a26a9d36a231fcb9a1ff7bf3a1f30cf7a1bd5b1ea1b030c6a19e3fafa18ce0fda17dcf01a1117085a0987b99a013f58a9fcba9e79e62cb8d9e161e459d2e174a9d27a55f9c8f57099c88e5ef9be0608b9bd1ca039bd164819bbd80dd9b9d0ab39b2f8ef29ae2c1109ac10c1c9aa4014d9a2457619a224bdb99f9511499bb480698ce4cc3987f8fa0983f1ee497fb2f02973390b4970bc81696d02bc5954cd96194de14ff94ae1920948ff5d2947c3e66946b14c294621a0c944a248b93f355c79301082892abae2e926247e791dcaee0913dee9f912d45bf90eb7e6090892b59
  | 5, 8 => 0xb7336cbbb6dcbe8db68cfd82b65b138cb65521d4b5d02f78b57ab4a8b57914beb52126d7b4dbf467b4c72b91b4795884b46ef849b461c0f8b4286b50b414d720b3da9843b3b60771b36df1ddb21e852db1197d87b0af5741b0272b6eaff622ccafa21806af15734aaf0357c5aec6e6eeaeae8524aea8cce4adf7d8faad822df5ad67f690ac588547ac30ef48ac2812b2abd6c9a0abb9c506ab2588a1ab1b9296ab179aa7aab48ec1aa8274e6aa7cd255a9f917afa9ea54cea95a576ea94191d8a911fb9fa8fc2834a8aee403a8a2d197a85f2436a82ffcd1a7c3566ba7c063f5a7af0f67a6bac416a6b2e9f3a60ff5a3a5c8a78da544bfd9a51f8d54a5159749
  | 5, 9 => 0xc8bad9b1c82ab1e9c7d653aac6dd8bf8c6dc339fc687e9acc650b3f8c63d735ec4ee443cc4ec1685c4c6194cc4be62a2c45ef107c3d6156fc3a0fe7fc2f054d1c283ae6bc26a3ec4c26908a9c21fb9d6c1f9f121c1f1e5d9c123b030c0de63a9c0d69d73c06d3691c04f299ec037dd32c02f0b0ebfe1073ebf032ab2bea8e341be3dc1febe2ca6c9bdc00063bd26ec0bbd1f4956bcccdbb9bc882bcabc7db31ebc5e8b37bc54fd2ebc3aaec0bc2e1b78bc19be89bb732b21bb212619bb1dfcfdbafbc8fcbae2af84baa6dc8cba74f396ba31e1e5b947710ab92e3b82b8db46f4b8cebb29b8a8b0c9b8908cc3b858c557b7cb8cd3b7ba0516b7b66da3b73c8577
  | 5, 10 => 0xd9f99669d9ce9aa7d967c452d944d2c9d92567edd9048ec2d8bf0e06d8580a31d84a5744d81aaaa7d814398dd77bce1dd77610acd754117fd744052ed6d2f1c3d6ab5b33d66e14aed644575ed63ed2e4d63d7f37d551c7f3d4fd51dad4b307b2d4a55ee1d444a12fd391f6dcd361c905d33edd19d2f0ec7bd2eb2c94d2d19873d2b912b9d28877d1d26afee9d2520ee4d23a867cd20e7583d1ce63d2d0e922efd06f5e31d0396cbed03548a8cfdd73f3cfd57829cfcaa85ccf41bb1fcedab74acded9b85cd98418bcc8b8c86cc467106cbc7e4c9cb75beb6cb5a4778cb03ac95cad192baca64ec54ca13a032c9c2a6f5c9a6f9ccc962d676c8cf196cc8c92290
  | 5, 11 => 0xf41308a9f3d9b301f39518f3f32e404cf28f800bf28b2135f19e61b8f0ce7c3bf0927caaf08cdd45ee0d0d5ced8482aeecd54247ec368206ec1df33ceb7f32fbeb6927bceb2d6ba4eaa27104ea705729ea5dc115ea39d8c2ea38a2a7ea03b0c3e9d8af3ae93497a5e8c8f519e895d764e86ec152e83533d7e7fea50ce7b0a13ce71d82a5e711e0fbe5b08636e5a1221ee52432ebe4f1023be457c5c8e3fdb576e28efa03e2895b3ae1e88b46e11e13bee0225eaae00b9bafe0033e29e0022aa6dff41a78df9b26d1df839e69dd7e6095dd7a3ddedd77ad51dd459376dcfb94abdcd8ed10dc35f0b9dc15ee1ddbf87e3bdbebda8adb772ddcdb25a965da5b9530
  | 5, 12 => 0xff2b5ea0fef7fcfffe5a5104fe3304d2fe1824b8fd6f5148fcd09107fca3ba3bfc7760adfc240c2ffb757aecfb2f87e5facdc837facd9a9bfa90c7a4fa29c3cff99a6024f985a734f8fdc2e8f8e6e6f3f8911c82f8582f57f804e2a6f7b96f16f7b12977f7ad0df1f72c1f2df71bb4cbf711551df6d7f21cf667cfbff5cf42e1f5bd3583f586048df4b1c8eaf47faf0ff4787342f433d934
  | 6, 0 => 0x56d69c6553d87f1f532f0fb7527badf45228bb19511900f850ea0ba150944d834ec688e34e844f724b975c9f4b6bf9524ad6002644cfb17544415b8f3fa788a33f161bb23ebba5fa3e3f79213ae0b09d3a758f5a38847a46375431ea33f5722433b612da3343f66e32659f5231742d36305296933050212f2c8734a72c6e4feb2affa6412afe544a2a3e8b1826c14845249b28a923bcb2712306662822dfd0bf224041b42052cd261fc4d87a1f68d3c11bfbebf219daa5f819c16eac19960b5f1962d8741954c84616ec0bfc16df0e63134eccf911aca80e10aa679c0eafb5d50c1607240b1e2ac4092b562a0775154b0601fba90528e8f2026ef11a00f4db27
  | 6, 1 => 0xaa15ce80a476d708a40fd333a3f84acba2ad7a25a23c5eafa1f30cf7a1933c78a17336139e780f109e26f4b59c8f57099bd164819aab19de99f189a09820f9689741b1ca9700dfd3959259db94ae1920943f54be93eb8e5393dd7e25920ceded9160f38d8fea6b188e820ccb8dd782d88c551e59884ac1d186deeb2685d29b6f85985c928370fe4581bc249880d33799807cc7947f559a187d4ff3567c4039357ba8191d7acfbfee79edc120794f9ecb7693318f7653a271747d59f9733b935072e07d906fea5b956d97e3806c23bbc96bb4f0806a3d53ef6798093f677b81776711ceb46607e8da64f75add60550ced5e90b99d5d30593359b20b3a57510f4a
  | 6, 2 => 0xfead9994fb854beefa90c7a4f94c41d2f5ea0f9cf4f85200f23bf4c2f12c3aa1efb36f50ef2f6e4eeeb36dbbee6ed322ed25ec76eb7f32fbeafa0339ea8eab63e711e0fbe639a26be2ecf88be1ea9af9df29555bdcd8ed10dc687101dc180d06daf3ea46dacdda10dac7132dd86077ced4b307b2d3a5e0eed24c6c53cd1e3f56ca64ec54c63d735ec344ed91c057fabec037dd32bf4246fdbc882bcabc2e1b78ba43ef43b5b22aa9b029d9fbaf0357c5ace36db4abfce315ab922f07aa7cd255aa23deae
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1a
  | 4, 0 => 0xce8c6b8759f0332f1f226def3264523c6e5d64e15643fd3b3231426531ae87f3ab5fcd4994627f47
  | 4, 1 => 0xa68d908b2e3351a20f6e3337c91932f92443e74630436d6a4c4b88a07f73a7e7af7ce6898bb29c02
  | 4, 2 => 0xe9b99cce60e85999d4d3842bcca6ac68573643949abd369f3f6a56fc3860c4c60e4da9860232834
  | 4, 3 => 0x543c160ae46a7ce23b3a14d569acb3267f94b42923439
  | 5, 0 => 0xbf0a7281c228626286112908ce1a6e604209868bbb129090b1218c10a8ab0885981da92b4810b4a1
  | 5, 1 => 0x204a01289ac9c2e0080e1294529a6104405024c109922228d428485912122cca5100013a52611042
  | 5, 2 => 0x52544dcc3113602be8e60b0344936501442040a64818522422a052668442b8a4717050800ec708c0
  | 5, 3 => 0xa5acd9e4d288b242d344525a926891119330c8a1104e1b18470982a286078842013882269c2e05c4
  | 5, 4 => 0x4840a8ba94847884342074580885106629054e50a1309d290308274ec220882da8a20e44e10a85
  | 5, 5 => 0xce8c10a83c080e4a0a60134092aa0e0d8c385022118e40d8911140e2ca20d502e3a5a208a82d6c27
  | 5, 6 => 0x8a21988e508484586c2086c2052250ccf3a08a69c130290c0204a10a82d284a7108419489a3a486
  | 5, 7 => 0x21941097460a8a1118c57042e884862848561441988f970842b380c1194a5174a589c231c2710127
  | 5, 8 => 0x985a50813471009d940d2074550454538b4108c68012159346d19a103407b974203840a0821a4e06
  | 5, 9 => 0xd700951ca5514310ce372d05708ac1371c109c442b84902891a096570b6c0a41c09c56288a798a44
  | 5, 10 => 0x8b45915ad8cf92110310d03a21821318900d0c46a82db8024115a1b95ad9d0818d006686e12d03c
  | 5, 11 => 0x28040206212122e514c14a957d5045200209b027b0493912112984a507932ccb302afa2a931c91a2
  | 5, 12 => 0x81500a02842709c94108202002a69521091a90da6155c07
  | 6, 0 => 0x8420204241102208481108222908511044088a10084110024290412888408441090022802128845
  | 6, 1 => 0x842500425214212942101485284a22088220441214220848109441088422044208844208a520844
  | 6, 2 => 0x5108802902010881088a2014212940100421084a129021110a4284a129021
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_68 roots_68 4 s ws hint
  | 1 => checkCutEntry dom_97 roots_97 5 s ws hint
  | 2 => checkCutEntry dom_132 roots_132 5 s ws hint
  | 3 => checkCutEntry dom_176 roots_176 6 s ws hint
  | 4 => checkCutEntry dom_179 roots_179 5 s ws hint
  | 5 => checkCutEntry dom_192 roots_192 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_193 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_97 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_132 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_179 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_193 goalM u ys) : RunD dom_193 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_193 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 105 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 105 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_408 : ∀ i, 408 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 437 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 437 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 (range_split z5_288 z5_312))) (range_split (range_split z5_336 z5_360) (range_split z5_384 (range_split z5_408 z5_432)))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 166 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 22 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 166 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
def RootG (s : Nat) := ((roots_193.map (· &&& dom_193)).sublists.all
  (rootCheck dom_193 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_193 roots_193 goal_193 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_193

theorem low_193 : Lower dom_193 roots_193 goal_193 8 := S_193.noCircuit

def dom_194 : Nat := 0x5555555555555555
def goal_194 : Nat := 0x4051415155111111
def roots_194 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_194 : Lower dom_194 roots_194 goal_194 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 18, 26)] (by decide +kernel) (by decide +kernel) low_193

def dom_197 : Nat := 0x555500005555
def goal_197 : Nat := 0x415100001111
def roots_197 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_197 : Lower dom_197 roots_197 goal_197 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050, 34, 38)] (by decide +kernel) (by decide +kernel) low_140

def dom_205 : Nat := 0x5555000055550000
def goal_205 : Nat := 0x4051000055110000
def roots_205 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_205 : Lower dom_205 roots_205 goal_205 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000, 50, 54)] (by decide +kernel) (by decide +kernel) low_108

def dom_211 : Nat := 0x5555000000000000
def goal_211 : Nat := 0x4051000000000000
def roots_211 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_211
def pairsG : List (Nat × Nat) := [(50, 54), (60, 62), (58, 62), (56, 48), (50, 48), (60, 52), (56, 62), (50, 62), (58, 54), (60, 54), (56, 52), (50, 52), (58, 48), (60, 48), (56, 54), (58, 52)]
def r1sG : List Nat := [0x32, 0x3c, 0x3a, 0x38, 0x32, 0x3c, 0x38, 0x32, 0x3a, 0x3c, 0x38, 0x32, 0x3a, 0x3c, 0x38, 0x3a]
def r2sG : List Nat := [0x36, 0x3e, 0x3e, 0x30, 0x30, 0x34, 0x3e, 0x3e, 0x36, 0x36, 0x34, 0x34, 0x30, 0x30, 0x36, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x323232303030, 0x383838303030, 0x3a3a3a303030]
def goalM : Nat := goal_211 &&& dom_211
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7228e99816255eee
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000141400000000000022220000000000001111000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf76e22229995666a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc6cfe743c7bc38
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_211 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_211 goalM u ys) : RunD dom_211 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_211 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_211.map (· &&& dom_211)).sublists.all
  (rootCheck dom_211 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_211 roots_211 goal_211 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_211

theorem low_211 : Lower dom_211 roots_211 goal_211 4 := S_211.noCircuit

def dom_212 : Nat := 0x5555000055550000
def goal_212 : Nat := 0x4051000055110000
def roots_212 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_212
def pairsG : List (Nat × Nat) := [(22, 30), (50, 54), (60, 62), (22, 54), (58, 62), (18, 26), (56, 48), (60, 28), (56, 24), (18, 16), (50, 48), (58, 26), (60, 52), (22, 20), (56, 62), (18, 54), (22, 62), (18, 30), (50, 62), (58, 54), (56, 26), (22, 52), (60, 54), (18, 20), (56, 52), (22, 26), (18, 24), (22, 28), (50, 52), (18, 48), (58, 30), (50, 26), (60, 30), (56, 28), (60, 24), (60, 20), (22, 16), (56, 16), (58, 24), (50, 16), (58, 48), (60, 48), (18, 62), (18, 28), (56, 30), (50, 30), (18, 52), (56, 54), (22, 48), (58, 28), (50, 24), (50, 20), (60, 26), (58, 52), (56, 20), (22, 24), (58, 16), (60, 16), (50, 28), (58, 20)]
def r1sG : List Nat := [0x16, 0x32, 0x3c, 0x16, 0x3a, 0x12, 0x38, 0x3c, 0x38, 0x12, 0x32, 0x3a, 0x3c, 0x16, 0x38, 0x12, 0x16, 0x12, 0x32, 0x3a, 0x38, 0x16, 0x3c, 0x12, 0x38, 0x16, 0x12, 0x16, 0x32, 0x12, 0x3a, 0x32, 0x3c, 0x38, 0x3c, 0x3c, 0x16, 0x38, 0x3a, 0x32, 0x3a, 0x3c, 0x12, 0x12, 0x38, 0x32, 0x12, 0x38, 0x16, 0x3a, 0x32, 0x32, 0x3c, 0x3a, 0x38, 0x16, 0x3a, 0x3c, 0x32, 0x3a]
def r2sG : List Nat := [0x1e, 0x36, 0x3e, 0x36, 0x3e, 0x1a, 0x30, 0x1c, 0x18, 0x10, 0x30, 0x1a, 0x34, 0x14, 0x3e, 0x36, 0x3e, 0x1e, 0x3e, 0x36, 0x1a, 0x34, 0x36, 0x14, 0x34, 0x1a, 0x18, 0x1c, 0x34, 0x30, 0x1e, 0x1a, 0x1e, 0x1c, 0x18, 0x14, 0x10, 0x10, 0x18, 0x10, 0x30, 0x30, 0x3e, 0x1c, 0x1e, 0x1e, 0x34, 0x36, 0x30, 0x1c, 0x18, 0x14, 0x1a, 0x34, 0x14, 0x18, 0x10, 0x10, 0x1c, 0x14]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x161616101010, 0x323232101010]
def goalM : Nat := goal_212 &&& dom_212
def NN : Nat → Nat
  | 3 => 1
  | 4 => 185
  | 5 => 316
  | 6 => 43
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69f22a3b
  | 4, 0 => 0x55b5297855613cad50547eb84deb68ed4bcdebe549cfd36149021fd748cfa55a45937274453c21c9435609263fded2933ecde43d3ea7d73b3961386b382fdf5f3547adf8351993373315edb432d541d9304b514c2d69e7c02cf58d982cf151112c3b23c12c031d19280807fb2489242b239e44e422e394a322acdfbd226570a220688e5f1f7bef291f6db6191ed4844a1afd921a1a98235d1a4bcb4a18ddf37718c50b971884d3241856ea2214fa060b149ba5b8136f553b121bd5d8120c0a8b11ef923d1076e1291035fba10c67d0d00b042fe60a94b90a0890dea0082b6fe307df17d00658581d05ea36a80406bc5d038f0c4f038ba46b0192c20f00dd2269
  | 4, 1 => 0xb9371394b8d1710eb7fa6d02ae6ccdecadb7d9c2ad3cbb89ab5941d1aaf666dda77f8731a75019e3a6ca601aa2cd28ffa27e41269e8cc3bf9e8af87a9b4b26489aa97f9e98f562f698ec8e5798a41162983cfbb897dd6f9397c722c5949e1701940400ad93f1e15390f8b6c2906075858d998ec88d72b6108d5f619e8c42a3ad87b059c385d0483e855a6f4b83b95f6482594ac081974d337ffa08497e8c03487e56867c7e26f0837c79219a7bc2711c7b2cdb4e7a40d7ff777f651a76cd0ae9732c69786fec97466f1c4f346e48cf0d6e0da86e6de4910d6d5651356a0c6e206a0c5bc4696b1faa67d4248564c5f9f562c132325fc7fc195b3c58d459f8b23e
  | 4, 2 => 0xffca5b70ff9f5711ff1f894ffe502c35fd944b48fa850f9ffa037a3ef9b862e5f3153240f19a08e3eeee6edfee7b87c3ee08ab22ed672e1ced667c95ed5da7f6ea36bd9ce7d84fa0e796c6c4e721219ae6bd46d6e6304caae54e09d4e34c0b9ce07832c6dea4d415dc81bb65dc0ed449dbdc71d6daf9c91bdaf688f4da774f8bd792037ad60c13f3d5f542e9d0956e2cced6af94ceb1f19ece9bb248ce95bf4dcd6620a6cc5359adcc38209bcb3e2488ca336acfc68c787bc62709bec453f1f8c359824fc251f3c0bf86db9bbf851056bd9af0ecbc453e24bbc7d926bae259fab9e6a633
  | 5, 0 => 0x3a86007336cd7d2d36956c5d345f8ff634486924344064e73359910131b3c42730e955ac30116c882efee04f2ea744522d161bd52cbafeb62c8ff3b129e65cdc29d8257828948b5c28194cf9280807fb26c9fae825e9ac6325d3e8b7242edf3e22206120218408262027d2061e8bc7861d98c8571cd783211beb12dd1b9a21dc1aede7e51aa9685b1a98235d18426250159b5481145d476e12560847121c70b111c22bc40fe2d28d0ee095550e4b51880e02935a0dbb1e8c0d7e03470c67d0d00c1c03f90b56e27a0a64ed9b097e5f63092d6e6208f019ff082b6fe305d5aed60559e509053f3f9804ef948704d9d0db0403913803a0514d02307972009b43cb
  | 5, 1 => 0x6c98dd9c6c324e5b6beac3016b15c1fc6b153e076b13f6b76ab0c7de6942d8696840dc8f67d4248567b1afec67754b1e65e48f7565758c9464c5f9f56460576f60a91f00605e31fb5d9d0f135c48e27e5c0d23065be1bfb95a4470755a0ea7f359fbb44d58cba1ea588d92b75874aad758441464583472645712a0df559a5ffd54b408ee539ed3c95377dbfb52e0f1285259467b4fee04a04f6214a04e0582e04df17e8149750c3f49021fd747e78adc47a1f47946b51c9e4607f75d44f0b09244a5ed6543560926427e2002424755744197c2d54132204f4113f7cc410454dc40743dae3faf07243f87f6033efca72b3d298f653cf29daf3c44d8f23b130b2a
  | 5, 2 => 0x9e95c6919e3f21bb9dfcc5429c2da7d99be52ae49b44b3179b26363d9a12131e996cc9c298f562f698ec8e5798b7d8e298a7d00e970b244796b86f13967d53d095f1217d94afc68594aa3c0a936dc0ca92b007fb921c0b7f90dcf0358f58c17c8edaf1fd8dd5c4fb8c2913178c04947a8bd26e418b0a2edc899b3fa98978776a882b0ab1876b58378700164886dd0ed08688af7c860ea3ce857e8fcb852cfe8283ab78058243130b81b1563d81286eef811762f7806cc5c3804354817faf58057e9f01d57e57767b7cec0e027baf8be37a40d7ff79e1fe9877e2400e76cd0ae975c72bd675be573775ae89b97273a8ee6ee1428c6eaaaf7d6e19039e6d198700
  | 5, 3 => 0xd2e1565ad25ead13d17892c4d0180a8ccfa57afecf5c2ca7ce0954e1cc5359adcb1fca5ac9f45593c9177e51c8666982c8639e15c782f5f0c729083dc68c787bc6384ebcc62709bec46818d9c46536f6c453f1f8c24a754ec21fd2b4c178a2e7c146ec73c1255c69c0d28afcbdd73a49bdc2bdf6bd9af0ecbd27bfb5bb769cf5bb58bd57ba77180bb9e6a633b9a3852fb90ce9a8b8f5918eb739d1e2b6fb6fc6b6dcd4d1b6aacad7b695072bb4bc54c3b4a99263b41fc501b3ba5644b1e73e7eb06978bcae34b597ab6a86cfab5941d1ab560a7cab2e3d72ab248c5caafd83bfa925228da92331a9a688de14a42853b1a35e415ba125bad8a0dda5689f940f48
  | 5, 4 => 0xff95a5fbfdc62921fb777866f9af507ff97a4f4ef85e520df59e197cf4910638f3803e70f12258d5f0564483ee0d0663ee05ff91ed28f281ecce417aeca233a7ec83eb6bec76ac7fec39ee9deafaccb7eaee6d6feacf1be1ea910e08e9c2b9d1e935c94be90ac4ece8e11485e7f60223e75f8e08e721219ae6ffb923e5f19e93e5656c40e54e09d4e4cb608de45fcd2de3e5463ee37b9f50e08852c7deb1e9dbdea4d415dd8c7dd4dc52d533db712fe7dad31cfcdad0518fda805571da618e00d9efa96ad9ac67acd9910585d8a50236d881b9f5d8245a8ed7f587a2d6d1ea70d6c915d1d4b46e20d3b39fedd33f3e76
  | 6, 0 => 0xf4910638f196ddbeee0d0663e721219ae22452bedba052e9d8a50236d4b46e20d17892c4d162cf18c6384ebcc62709bebdab5712b90ce9a8b47f0060b3ba5644b0e8cb6a9be52ae4967d53d092b007fb90dcf03587e1bb9487001648857e8fcb8410a05683846e03804354817e703cbb77e2400e7311dc516daeb91568b6a61665758c945be1bfb954b408ee49750c3f45886ef6424755743efca72b352a260a0c380561079c096704039138
  | 7, 0 => 0x92b007fb80435481
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 36
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6e6d333
  | 4, 0 => 0x664b2907466493e09479493e1247971493e470663e2147971453e4793e1d114493e1107477665b3e4453e1107479665c3e479715b29466332907479665a294666229224663e35074
  | 4, 1 => 0x79663e15473662921479493e0b479714929479291d11449291107477665b29466452905445291107462453e38479665c2947966330d479713e324666247294665729074734929114
  | 4, 2 => 0x7170493e4776649294795729114796629154794f291146d62452947946291146629220747c453e1147949361146629210747933291147966291e46649290947766493e4492926074
  | 4, 3 => 0x73664229479643e2147f66563e4792922114665c2907479713e33479292111479663e2043e331107479492411479664e29471493e0746647290747c4529114665c3e0748470493e4
  | 4, 4 => 0x6662482946662563e479665329479713e2147066433e479493b11479493e1043e211107479665b3947933110d47966563e47966291647f66562947947291147966292047a6649294
  | 4, 5 => 0x796657254663e16074794e3e114796f6d33466625629466453e13475624929479663e19479663e1c475624529429211107479492811466563e3a479665629479664d294664e29074
  | 4, 6 => 0x796629184666245294665b3e0747966492d466291607479662f294794e2911466492906466452913479665b3c479662919473665b3e466563a294665829074796d66304726633074
  | 4, 7 => 0x7929161144e3e110747971443e4795829114665629074797233114665b29074664d290747966492a47066453e4793e1611473665b29479663e34466552907466482907466563e074
  | 4, 8 => 0x795b291147966573e44e29110747966291a47966291d46649290746645290747b4929114665b3307479552911479482911473664929479563e114736645294663029074795b3e114
  | 4, 9 => 0x79665729479493e2647966593e479302911462453e11466492a074674929074796649364796d66334663e340747966572747978663347956291146a664529479662e29479663e354
  | 4, 10 => 0x79715b3e47949292647966592947966542947949403e46245291145b3e110747c6645294847972334663e1d07479492911466625729466493e0c4794529114795b33114664e45294
  | 4, 11 => 0x5b291107473493e11479664c29479664a29470493e11479662d21466291d07479663e1f4796629174
  | 5, 0 => 0x6662492907500796647294797266453e57966493e2b57950493e1157961493e11500493e110746866493e07579492923115796629211d566493e3a07566492921075796649290757966623e3357966452907579664929035
  | 5, 1 => 0x7f7966292157962493e115004929110746866492907500663e2107479665b3e1657966634929500793e3311479665b513e57949413e11579663e3a335796a66492957969664929579664e493e57f794929115007971493e4
  | 5, 2 => 0x79665b563e5867966492957966623e2150066292107479665b2916579493e3a1157949292111579665b51295797266493858266492907579664e49295796649291b57976664229579493e110d57966492b29579504929115
  | 5, 3 => 0x796662292157966584929500793e2111466493f3e0757966493e2c56649290704579663e3a2157f7966472950079664e3e48279493e11579663e3307579665b3e1157962492911579662921145796651493e57c796649295
  | 5, 4 => 0x796656493e50079664e2948279492911579665b493e579664929165664e493e07579665b2911579665d493e579665b453e57266493e0757e7966492957966514929579664529255796c664929579665b5629566494229075
  | 5, 5 => 0x79665b49295664e492907579663e2107579665b452950079663e1648279662921566492b2907566492907025796665493e57966493e11500792921114796655492957966453e1157966492c29579493e11075796d6649255
  | 5, 6 => 0x7972493e115796665492957971493e3a57966492901579494229115796649291157966493e37579664529115007966582940079726633479664929055794929110757976665b3e57962493e3857966564929579663e29165
  | 5, 7 => 0x797266493a579665b3e3857c79493e115007966552947966563e295007966482947976665b2958479665b3e5796664493e5007966563e4847962492957978665b3e5796629210750079665b3e40079662916400664e3e074
  | 5, 8 => 0x79665b382957c79492911566493e110758479665b295007966562947978665b2950079665b29400664e2907466624945295665b493e0757966493e3956649292507584796648295796d665b3e57972663e215796d6249295
  | 5, 9 => 0x665b4929075007966302947966493e38579663e33115006662453e479664529275797666492957966453e38579766645295797866493e57966453e295797166493e5796d665b295796629211b57966493e31579665b3e335
  | 5, 10 => 0x796652492957978664929584796645295794929251150079664929479665b3329500796645294664929110750079665b334796d6649275846662493e5664929070557f79665b3e5796660493e58079493e115796d66493e5
  | 5, 11 => 0x846662492957f79665b295767366493e5665b3e29075796d6649295847972493e579492c29115796d6645295796649382950066624529400665b3e0747966493e0f5794929110e58079663e215795b493e11584796649295
  | 5, 12 => 0x767366492957966493e3d57966625b3e500665b2907479663e21115007366493e4796649290f57f796649275795b4929115007066493e47666493e07579665b3e215796649291d566494529075796629252157966493e3c5
  | 5, 13 => 0x6649292707566493e3807500795b3e114796657452957f796649295766649290757f79664529566493e29075796d664923579665b3e3a579665b29215796650493e579664e290750079663e1d40066493e0740066453e074
  | 5, 14 => 0x796662493e50066492907479663e38335796662453e50066452907479665f493e5794945291158479663e3357966493e1357f6662492958279665b3e57966625b2957966292111500736649294795b3e2911579665749295
  | 5, 15 => 0x79453e114796866493e57966493e3a5007966332947966453e3a56d6649290758479492925500795b29114797466493e58466492907579665b3a2957966493e0d58379665b3e57976493e11579665049295007966291d4
  | 5, 16 => 0x796649290d58379665b295796b664929579665b423e57976492911579663e3a3256662493e3a5796662492958479493e1157966493e08579493e291157966624529579665b3e0750079493e114796649291358279665b295
  | 5, 17 => 0x7976662921500794929114797066493e58479663e21579663e292150079452911479686649295664929230757966493a29579665e493e5817966492958579664929500796657294797466492957949292711579493e38115
  | 5, 18 => 0x7966492900579493e110f579665b42295797566492957f6649290757d79664929582796645295794929110a58479492911579756645295796649290857966292721579665b29075797366493e579663e382156661493e075
  | 5, 19 => 0x794929110f5796d6629215797366492956662493e07500796629224847966292158379664929500796629214007964493e400663e33074796d492911582796649295
  | 6, 0 => 0x7966453e4000079665b29400797666493e500796649452950079665b3e295000079665b3e400796649291150079665b49295007966493e11579665b493e2960079665b493e5007966492925500807966493e500797266493e500796649422950079664929075
  | 6, 1 => 0x664929074000079663e334007f79664929500796661493e5000066493e074007966492923500796d66492950084796649295000079664929400007966452940079664929275007966493e385007976664929500847966493e5007966493e29500007966493e4
  | 6, 2 => 0x796629214007966493e07500827966492950000794929114000079663e21400827966493e50079666249295000079493e114007966493e3a5007966492921500796662493e5
  | 7, 0 => 0x7966492947966493e4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000014000000140000002200000022000000110000555500000022000000aa0000004400000044000000280002aaa8000000500000005000000000000aaaa0000000000015540000000000002a8000000000000050500000000000008888000000000000444400000000000028280000000000000550000
  | 1 => 0xa0a000008080000141400000404000028280000000000005040000050400000a0000000a000000101400001014000020200002aaa80000404000044440000080800000a0a00001010000010100000202000000000000010100000101000000aa0000aaaa0000015400004554000002a8000002a80000055000000440000
  | 2 => 0x2a2a0000222200005454000000000000a8880000a888000115500001155000022220000aaaa000044440001544400008888000088880001111000000110000222200000000000044000001540000008800000088000001011000010110000202000002020000014140001555400002828000028280000505000005000000
  | 3 => 0x88880000aaaa0001111000011110000222200002200000044440000404000008888000000880001111000000000000222000002220000044000000440000008800000000000001011000010110000202000002aaa80004040000044440000808000008080000101000000000000020000000200000001515000015150000
  | 4 => 0xa0a20000a0a20001414000015554000282800002aa800005050000054540000a0a00000a2a2000141400001415400028280000282800005050000050000000a0a000002020000141400000014000028280000000000005040000050000000a080000000000001400000014000000222a8000222a80004455000000550000
  | 5 => 0xa8a80000000000015140000151400002a0000002a0000005151000055550000a2a20000a2a2000145440001444400028a88000288000005151000050500000a2a200002222000145440000000000028a8000028a800005150000011000000a2a000000000000144440001444400028800000288000005055000050550000
  | 6 => 0xaa800000aa8000015500000000000002a8880002a8880005511000055000000aa220000222200015444000000000002a8800002a8800005500000055550000aa000000aa2200015400000154000002a800000280000005500000044000000aa000000220000015400000000000002a2a00002a2a00005454000050500000
  | 7 => 0xaaaa0000222200015554000044000002aaa8000080800005555000000550000aaaa0000002200015554000000140002aaa8000000000005551000055510000aaa20000000000015540000155400002aa800002a8000005550000050500000aaa00000000000015510000155100002aa200002a8000005544000000000000
  | 8 => 0x15554000155400002aaa80002a8880005555000055000000aaaa0000a2a200015554000141400002aaa8000280000005555000044440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x40c20809004040208100100a21200948d6c90bea7a62b0814c102ea3a2290814c102ea3a22900000000000000048d6c90bea7a62b40c6c80b48686220814c102ea3a22908100100a21200900000000000000008100100a2120090814c102ea3a2290000000000000000004c00248282200814c102ea3a229
  | 1 => 0xd6efde2f59ecf72d6eb1e2d11c4d52d6eb1e2d11c4d52d6efde2f59ecf72962916241184950d2e6dc0f48e8e32daf6dd0feafae3bdaf6dd0feafae3bd2e6dc0f48e8e32d2e6dc0f48e8e32d2e21c0d00c0c1204090220110414048d6c90bea7a62b48d6c90bea7a62b48d6c90bea7a62b48d6c90bea7a62b
  | 2 => 0xf7eb3efd15c5dd6f7eb3efd15c5dd6b72936f415859d46ddfebfbff7f7ef2d1de3f2ff3f3ed250922f015051c4250922f015051c4250922f015051c4250922f015051c4250922f015051c4250922f015051c4210020d00401084210020d00401084deffdf2ffbfef7bd6efde2f59ecf72d6eb1e2d11c4d52
  | 3 => 0xdaf6dd0feafae3bdaf6dd0feafae3bd2e21c0d00c0c12daf21d0da2d2c1bdaf6dd0feafae3bd2e21c0d00c0c129a301504a29281992201404008081092201404008081048d6c90bea7a62b0814c102ea3a2290814c102ea3a22908100100a212009000000000000000000000000000000f7effeff5dedff6
  | 4 => 0x291021d0a61308d2914e1d2ee3b2ad291021d0a61308d2914e1d2ee3b2ad291021d0a61308d2914e1d2ee3b2ad291021d0a61308d210020d00401084210020d00401084291021d0a61308d210020d00401084210020d00401084210020d00401084210020d00401084daf6dd0feafae3bdaf6dd0feafae3b
  | 5 => 0xf3e23cdd04c1c96bb3035d4a69389db32034d404818942d1de3f2ff3f3ed2d1923f0b7171cd250922f015051c4250922f015051c42d1923f0b7171cd250922f015051c4250922f015051c42d1923f0b7171cd250922f015051c4250922f015051c4250922f015051c4250922f015051c469d6e9dbee7b6af
  | 6 => 0xbf3937f4b7979ddb72936f415859d4b72936f415859d4b72936f415859d4b72936f415859d4b72936f415859d4b72936f415859d4bf3df7f6ffbfbfdb72936f415859d4b72936f415859d4b72936f415859d4b72936f415859d4b72936f415859d4b72936f415859d4fbf6fddfeefbebffbf23ddda6d3c9f
  | 7 => 0xf7eb3efd15c5dd6f7eb3efd15c5dd6f7eb3efd15c5dd6ffffffffffffffff7eb3efd15c5dd6f7effeff5dedff6f7eb3efd15c5dd6bf3937f4b7979ddb72936f415859d4bf3937f4b7979ddb72936f415859d4bf3937f4b7979ddb72936f415859d4ffffffffffffffff7eb3efd15c5dd6f7eb3efd15c5dd6
  | 8 => 0xfffb3ffdb7d7ddff7eb3efd15c5dd6f7eb3efd15c5dd6fffb3ffdb7d7ddffffb3ffdb7d7ddff7eb3efd15c5dd6fffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x21c3003168944a868c00811e8b00a00080000048800afff7bffffb23fe1b6943b831a03640b6943b831a03640fdf3bffee922fe130103b020000640fde38ffce922ba1cde384fce9229a14963847ce1209a1c4a380b488220810103001c2120821fce08fe0c80238039400f486100b20b4800b800802200
  | 1 => 0x110300a2100c6038503f42400074000103002000044009400448610092009400448610092031103b0a2100e60fde38ffce922ba10103001c212082139400f486100b2001000008210082000000000000000038503f424000740ffffbfffffabfebfefcbfe3de8b7cab69c3b831e8b64a021c3003168944a
  | 2 => 0xfef4bfe3da037c0021430031201440fff4bfebfb03fe0fefcbfe3de8b7cafff7bffffb23fe1fff7bffffb23fe1fef4bfe3da037c0b6943b831a036400214300312014404963847ce1209a148608460c000180f6b4bba39a036c0c6a480a19a03080fdf3bffee922fe139503f4a6100f600950344a6100d60
  | 3 => 0xfdebcffcedfebbf010b401c25fc83f010b401c25fc83f000b401404fc01f0008400004dc01e0008400004dc01e010b401c25fc83f0103401c2174835000040000054014000b401404fc01ffdebcffcedfebbf010b401c25fc83f000b401404fc01f0008400004dc01e000340140074015fff4bfebfb03fe0
  | 4 => 0xf6bffbb79eff6dfffefcffdffffbbfcfefc4fdffff9bfc7afc0bdbfff8bffeefcff5deff39ff6afcbb59eff29fc6afc0b59eff09f422fc03596fd09fc6acc0a19edf09e868c40811edf01e020c400116dd01e402bc03484fc09f0008400004dc01e4023c0348074095b79f7b9f3fffe7fb69c7b831edf65e
  | 5 => 0x20c400116dd01ec7afc0bdbfff8bf4123c03ca1748b5ffffffffffffffffefffff7deff7dffefffff7deff7df4a7ff477d6fd5dfc6bff0b79eff4dffefcffe3dedf7de021c700316dd45eceefc4f5deff19f4a6cc461d6dd19e020c400116dd01efef7fff7da777d54863c474c074195f6bffbb79eff6df
  | 6 => 0x496bc47ce5fc9bf0008400004dc01efff7fffffb77ff54b77f47ff375df5fef4ffe3da577d4021470031255454cfe7c4fdfb779b5fde3cffce976bb5fde3cffce976bb54963c47ce1749b54023c03480740950103401c21748354860c460c054194000040000054014c7afc0bdbfff8bfc6afc0b59eff09f
  | 7 => 0xfefcffe3dedf7de4a7cf463d6dd5dec6bcf0a39edf4deb69c7b831edf65eb69c7b831edf65e321c7b0316dd65e021c700316dd45efffffffffffffff021c700316dd45ecfefc4fdffff9bf4b6fc47df7fd9bfc6afc0b59eff09f020c400116dd01e496bc47ce5fc9bf496bc47ce5fc9bf0008400004dc01e
  | 8 => 0xcffff4ffffffdfffffffffffffffff4b7ff47ff7fddfffefffff7deff7dfc6bff0b79eff4df423ff03796fd4df031f701f37fdc7f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x13040a40808e10214204284043081061010a202104081081021010000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 135 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 135 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 135 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 135 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 135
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
  | 4 => 102
  | 5 => 175
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa92331a9a875a680a050ffb09ae3dce39320883292b007fb90dcf035908f9c2a8edaf1fd88772969876b58378688af7c8231638781ab7f12804354817e703cbb7bbeabe47b08401977e2400e74fea4bd6bba3d096b15c1fc6b13f6b76a6668776816f17c65758c946460576f63aea21b60bfb5fe59fbb44d58a90e8258a7433d589aaa235259467b52533458478f00d3478bfec4462e3fa8452dcb46434875fe3b7eb5733b1f55513aa11ab438f64e1d36956c5d3311f98f30e955ac30e841012bd5f0b32751577d26f7403323977441229aa9201a88da1e1a849d9717fc3641159b5481121c70b1101eef950d0f3baf0b56e27a06d8f53906713ffd05ecf1ea
  | 4, 1 => 0xf97a4f4ef8ea2f00f6b373a1f4910638f3803e70f1ad26aaf12258d5f0cb082aef260e95e8964003e70d9bd4e68b343ae22452bedd20aabddce84308d88473f9d7ca0a22d4b46e20d2e1565ad0b09c27d0180a8cce0b7f4ccc4c0134c96fbe5cbf90121fbdab5712bbee2b2cbb8fe523b5624a86b41fc501b3ba5644b1e73e7eb1373bd9ad185cdcab93281aab2e3d72a96953b4a95b25ac
  | 5, 0 => 0x64a39f50643d21176375da83635a785c606a776f5c748f125b42059b5aa7402d58a7433d5544fc724f2d67e649dc2f0449a06f8c49a007f24882dcd347e5bf974796d9844620df3d4436b66f417233ff4005c0c93efca72b3d815126359d6aca35790c1d352a260a3517e28933570e4431ca02f52f2b0f5b2e3415c82cc911972c8ff3b128a657b0242edf3e21d3b16d21a592141ea4b8db1decd71a1a8e811d1a5c5e1d1908557a1779a9621772e3941762612c165ffe9d1627d7e21367353d135541ad12c9c9a711c22bc40f1754ac0c3805610bf16f6d0b2c14dd0a1e57a7088d78b00821cda3079c096705c8f1a10429908403d6f0ee00e88e3300c96324
  | 5, 1 => 0xb910620db86d4cffb787a219b56d2c0db47f0060b2abe89ab0e8cb6ab079dee2afb31f3aaf15b3a4ace9d36cac1debeda8670ff9a8025b15a6a0362ea4c75d6ba2b0f4daa23cdee99e7c17f09e3429099a7d1ff299b138739689b318961b037d958afe45910c0d988f38702e8eb9075e8b2f30038877296987e1bb948699152f863b1c9485a9f318841cff9e8410a05683ae500383846e03823d8890804354817e703cbb7cd309227997e1007953e1d178c27c897575081a74fea4bd733d3f9e7311dc517292289b713ec48b7079e55e706215c76fabb2db6e0012496daeb9156d13f3a76bacbadd6b1a5809697d07a468b6a61668a127cd66e72e576548f249
  | 5, 2 => 0xfeb38721fe077165fc34599ff52f55edf2d28c1ef26d1d61f1e702f1f196ddbef16a3d74efc3c5f8eeee3991ee5cafaaee2e9051eb9abdebe9c7a625e87a136ce828ab5ae70d9bd4e485347ee3316602e22452bee0fb5964e01940a2dde465c9dba052e9db994c17d9cd3b23d8626867d64c182ed60d5ff2d4f2da8ed4790068d3712bf5d162cf18cf8fb752cdf421b5cdde6c68cada0079c6ebb3dac61e1f54c20c4ceec156fd5ec0ec7094bef61b9ebdab5712bb71b8eeba8ea2cc
  | 6, 0 => 0xf52f55edbef61b9ea1bd31729e7c17f09a7d1ff25b42059b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa44a54d414d302e1401d0414034d0018100341d80488130103748aaa87d4030
  | 4, 1 => 0x414403a0dd1093843b804a4816a001ca084d8d
  | 5, 0 => 0x41d13101303800403404017100311300a0a3000013401380403041400441004
  | 5, 1 => 0x3011418440013013101000311a410484030032103410111010041404440311
  | 5, 2 => 0x4411a13038131144113111113114114044a00041101101
  | 6, 0 => 0x110111
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_73 roots_73 4 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_205 roots_205 6 s ws hint
  | 3 => checkCutEntry dom_211 roots_211 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_73 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_212 goalM u ys) : RunD dom_212 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_168 : ∀ i, 168 ≤ i → i < 185 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 185 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 316 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 316 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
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
def RootG (s : Nat) := ((roots_212.map (· &&& dom_212)).sublists.all
  (rootCheck dom_212 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_212 roots_212 goal_212 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_212

theorem low_212 : Lower dom_212 roots_212 goal_212 8 := S_212.noCircuit

def dom_218 : Nat := 0x5555555500000000
def goal_218 : Nat := 0x4051415100000000
def roots_218 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_218 : Lower dom_218 roots_218 goal_218 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 36, 44)] (by decide +kernel) (by decide +kernel) low_192

def dom_219 : Nat := 0x5555555555555555
def goal_219 : Nat := 0x4051415155111111
def roots_219 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_219
def pairsG : List (Nat × Nat) := [(22, 30), (50, 54), (14, 30), (42, 46), (34, 38), (44, 46), (60, 62), (14, 46), (22, 54), (58, 62), (6, 38), (18, 26), (10, 26), (14, 12), (56, 40), (2, 0), (34, 32), (44, 36), (6, 4), (56, 48), (60, 28), (56, 24), (44, 40), (18, 16), (50, 48), (58, 26), (60, 52), (22, 20), (44, 12), (10, 8), (42, 40), (56, 62), (10, 46), (6, 30), (34, 54), (34, 46), (18, 54), (2, 38), (22, 62), (14, 62), (18, 30), (6, 46), (10, 30), (44, 62), (6, 54), (50, 62), (42, 62), (2, 26), (58, 54), (56, 26), (6, 12), (34, 36), (2, 32), (44, 38), (58, 46), (22, 52), (60, 54), (18, 20), (56, 52), (22, 26), (42, 38), (44, 28), (10, 24), (18, 24), (14, 26), (50, 38), (60, 46), (14, 28), (22, 28), (10, 12), (50, 52), (18, 48), (58, 30), (2, 16), (34, 48), (6, 36), (44, 52), (14, 38), (50, 26), (6, 20), (2, 4), (22, 38), (42, 26), (10, 40), (60, 30), (56, 28), (2, 8), (34, 40), (56, 8), (60, 24), (34, 0), (18, 0), (50, 32), (60, 20), (10, 0), (42, 32), (22, 16), (60, 36), (22, 4), (14, 4), (56, 16), (58, 24), (44, 32), (14, 8), (44, 8), (50, 16), (60, 40), (44, 4), (58, 48), (6, 0), (42, 8), (56, 32), (60, 12), (58, 40), (60, 48), (2, 46), (2, 54), (6, 62), (2, 30), (34, 62), (18, 62), (10, 62), (10, 28), (42, 54), (18, 28), (6, 52), (50, 46), (2, 36)]
def r1sG : List Nat := [0x16, 0x32, 0xe, 0x2a, 0x22, 0x2c, 0x3c, 0xe, 0x16, 0x3a, 0x6, 0x12, 0xa, 0xe, 0x38, 0x2, 0x22, 0x2c, 0x6, 0x38, 0x3c, 0x38, 0x2c, 0x12, 0x32, 0x3a, 0x3c, 0x16, 0x2c, 0xa, 0x2a, 0x38, 0xa, 0x6, 0x22, 0x22, 0x12, 0x2, 0x16, 0xe, 0x12, 0x6, 0xa, 0x2c, 0x6, 0x32, 0x2a, 0x2, 0x3a, 0x38, 0x6, 0x22, 0x2, 0x2c, 0x3a, 0x16, 0x3c, 0x12, 0x38, 0x16, 0x2a, 0x2c, 0xa, 0x12, 0xe, 0x32, 0x3c, 0xe, 0x16, 0xa, 0x32, 0x12, 0x3a, 0x2, 0x22, 0x6, 0x2c, 0xe, 0x32, 0x6, 0x2, 0x16, 0x2a, 0xa, 0x3c, 0x38, 0x2, 0x22, 0x38, 0x3c, 0x22, 0x12, 0x32, 0x3c, 0xa, 0x2a, 0x16, 0x3c, 0x16, 0xe, 0x38, 0x3a, 0x2c, 0xe, 0x2c, 0x32, 0x3c, 0x2c, 0x3a, 0x6, 0x2a, 0x38, 0x3c, 0x3a, 0x3c, 0x2, 0x2, 0x6, 0x2, 0x22, 0x12, 0xa, 0xa, 0x2a, 0x12, 0x6, 0x32, 0x2]
def r2sG : List Nat := [0x1e, 0x36, 0x1e, 0x2e, 0x26, 0x2e, 0x3e, 0x2e, 0x36, 0x3e, 0x26, 0x1a, 0x1a, 0xc, 0x28, 0x0, 0x20, 0x24, 0x4, 0x30, 0x1c, 0x18, 0x28, 0x10, 0x30, 0x1a, 0x34, 0x14, 0xc, 0x8, 0x28, 0x3e, 0x2e, 0x1e, 0x36, 0x2e, 0x36, 0x26, 0x3e, 0x3e, 0x1e, 0x2e, 0x1e, 0x3e, 0x36, 0x3e, 0x3e, 0x1a, 0x36, 0x1a, 0xc, 0x24, 0x20, 0x26, 0x2e, 0x34, 0x36, 0x14, 0x34, 0x1a, 0x26, 0x1c, 0x18, 0x18, 0x1a, 0x26, 0x2e, 0x1c, 0x1c, 0xc, 0x34, 0x30, 0x1e, 0x10, 0x30, 0x24, 0x34, 0x26, 0x1a, 0x14, 0x4, 0x26, 0x1a, 0x28, 0x1e, 0x1c, 0x8, 0x28, 0x8, 0x18, 0x0, 0x0, 0x20, 0x14, 0x0, 0x20, 0x10, 0x24, 0x4, 0x4, 0x10, 0x18, 0x20, 0x8, 0x8, 0x10, 0x28, 0x4, 0x30, 0x0, 0x8, 0x20, 0xc, 0x28, 0x30, 0x2e, 0x36, 0x3e, 0x1e, 0x3e, 0x3e, 0x3e, 0x1c, 0x36, 0x1c, 0x34, 0x2e, 0x24]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x60606000000, 0xa0a0a000000]
def goalM : Nat := goal_219 &&& dom_219
def NN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | 6 => 97
  | 7 => 68
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x23737b02
  | 5, 0 => 0xf81d5dccf7c55b63f723e18af4a7c461eefac96fee3d08c1df97c0f4d4e7c4fbd3b59c54c03e6dd5be0625d9b76cde28b00161429f69c9dc98ad7d589112505b80dd2b907f9549587eb07ebe796d64a2662cddb2603e1a9d5b7ce1b9559b75f24e87f1f94579af1c3f84cf7f33d373a02c50c43f1f5bd47f1ec3703314abd886
  | 6, 0 => 0xa180fa229d40d5609c56b97c9be701279b9207349a6e621e9815f8f995314192930e45b792cee96f8fbe66258c83f8ac86e09c9383b43a8f82c97665800e7cbe7d3f077b7cb7da46785cfd2176d1c53b756a50e1672fc07d663afbab63299d6d61f9b5fe614413c85dbdb5f55d34c6ce5c9055bc5aeeb3635667bbc4529db19d4c27f73745a1aa1d430562da41d33a333db7c35739cd45ca381c1c0337233e3a36f96483306fb5762d6c200a2c23c3b82b8ea5a9269f1500263b5669262eed192600a32422c72bd01e09178f1e03f1c71b338b2f1a9ae4c119098102187edffb18172fd7173c0c851686284a1210bf440d4f1ba50d397a5d0c8c108c0a049f06
  | 6, 1 => 0xfaa1968bf90bca98f832ff14f7cdb544f6c9e178f672afa5f47ff241f24435a3e7a5acd3e7033ddae6211bb7dfc87dc5db477a98d831312fd47ef07fd35a8fe7d239f4f6d01753ddcbafa7ebc99a7f98c728f1c4c693857ec1ffbcd6be1bc721bb399c9bb944823ab8817721b1b2ae18b115fa3bac80810aabd56136ab38d988a5a0acdb
  | 7, 0 => 0xf67be79deff19a92ead57825ea4e3e79e718df22e2d339aadf74b22cdc1cdc17da3f6721d72cca32d54d5e5cd4191629d0c273b1cf61b1a7cb5264adc1a4b069bb3a59e8ba459516af57cabfa540dc19a51702629f7764109e8d53559cf12cd89b89bde999ac438896594656944c8af89409aec993dd575c8c26b56e8c218fa68b03fdee87271ee18634cdb68176b975802e5d237b57183c7aa9ae6b7a3986846a90c1b5674561c565eb53235e0f38715da4eeb55520dbb95242a5304bd84eaf4ad47ae34a7d49104a70dfc0464ecf0e41782dc64014b6a63b0dd745370f05cb36c831cd2d81c15226448e6121db51da1eb9d5f81a9e1ee90c53381100ec874e
  | 7, 1 => 0xfddc0404f89ee378f7e3568cf68850ed
  | 8, 0 => 0xf9219bcdef945754e8572463b9f5ec8eb88e7d9fa92b7524a4e5cfac9e7b792b4a8681083ee011902957f7c702274ca801faf53b
  | 9, 0 => 0xc99170a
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
  | 4, 0 => 0xa9c3c04
  | 5, 0 => 0xc1f3cc0170adf6525b2970f01707d95c35caba19216c3c80405caba1f3d70b1f6515ca87d90d71b1c3c05b293c8017070f0805cb0acf2172c192035cb07193172c1f3c35
  | 5, 1 => 0xc2c3c901727d930b5cab7d911703c80805c1f64c0172a1f6d95cb064c2172c1f3cc5cafb0f216ba1f6575c2c3c7016c7cf3405c9f64d316c70f0405cadadf6570ad95c85
  | 6, 0 => 0xcb07d95cc6c2c6992006cb0b173c86c2c81f3c06cb0b1f6566cb0adf6546cb0b1f60f6c2c7d95406c2c7da3c06cb0b194886c2c95f6406032c2c3c75cb0b2064f6030b203c05cb0b1f48f6c2c7d93806
  | 6, 1 => 0x32c2c3c95c2c91f6406032c1f64c5032bec6485cb0b2270f6cb0b1c64e6c2c6572006032bec7cf5c2c7dc3c06d32c2c3c86c2c7d73c06030b191c05cb0b247cf6c2c7d94806cb0b2370f6030b1c3c05
  | 6, 2 => 0xcb0b257176c2c9df3c06cb0b1c6456cb0b1a6486cb0b247196c2c7d43c06030b192405cb0b195c76cb0b227cf6032c2c80f5cb0b1d64f6cb0b1c5cf6cac7d95cd6cb0adf6d96cb0b1c6526cafb1f6486
  | 6, 3 => 0xcb0b257d76cb0b195c96cb0bab7d96c2c7cf3806cb0b266536032c2b6485c2c8195006d30b195c86c2c64f2006032c2c78f5032c2b7cf5cb0b0f3886cf2c2c3c86d30b1f6526032c1f6435c2c7cf2806
  | 6, 4 => 0xcb0b227d96cb0b1c3ce6032ae87d95c2c7d95806c2c9dc6406cafb1f6546cb0b193c76cb0adf6436c2c8193c06c2c7d23c06032c2c74f5cb07d948c6cb0b2770f6cb0b227196cb0adf6486cb0b246546
  | 6, 5 => 0xcb0b1f6506cb0b193c96c2c7cf2006c2c9d95006c2c8df3c06030adf6575c2c95c6406cac7d948d6030b0f2005cb0b217cf6c2c7d948e6c2c8195406cb0b2570f6cb0b1f6466cb0b0f2006c2c7193c06
  | 6, 6 => 0xcb0b193886
  | 7, 0 => 0x32c2c9d95180cb0b237cf6000c2c7cf0140cb0b257196032c2c64801b5cb0b1f64f7000cb0b0f2172c2c7dc64f7032c2c7cf01b2c2c7d95cf7032c2c7193db2c2c9df6577d32c2c7d951c0cb0b277196cb0b1f65751c0032c2c7995
  | 7, 1 => 0x32c2c7dc3d80cb0b1f6586030b1f6990180cb0b1f5cf6000cb0b191d40030b206405032c2c7d94980032c2c70f5032c2c95f65b2c2c7d950f7030b1f6480180cb0b1f64e6cb0b1f65749c0030b192005cb0b1f64801c0cb0b1f3c86
  | 7, 2 => 0x32c2c7d43d80032c2c6495d32c2c7d921c0032bec7d95030b1f71901b2c2c7d95d37034cb0b1921b2c2c7d95c87030b1f6570180cb0b247d96cf2c2c7d93dc0030b1c6405035cb0b1f3d80d32c2c7cf6032c2c6572180c2c81f6406
  | 7, 3 => 0x30b1f64f0180cb0b1f3ce6030b277d90180cf2c2c7cf6032c2c64f21b2c2c7d93c07cb0b267d95df2c2c7dc6577032c2c7da65b2c2c9df6407030b1f6540180cb0b1f3ca6032c2c9df3d80032c2c8195032c2c7195db2c2c7d95007
  | 7, 4 => 0xcb0adf6540d30b1f6576cb0b1f64f21f2c2c8df64f7
  | 8, 0 => 0xcb0b1f7196cb0b1f6576032c2c7195cb0b1f6486030b1f6405032c2c6485cb0b1f6406032c2c7cf5cb0b1f64f6cb0b277d96cb0b1f6546d72c2c7d96d32c2c7d96
  | 9, 0 => 0x32c2c7d95
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2222222222222222444444440000000088880002aaa8000110011005500550022000000aa00000040404040404040402828282aaaaaaaa85050505050505050a0a0a0a000000000404040555555554080808088888888805555551155555500aa00aa22aa22aa01540154015401540002aaa80002aaa8000000055555555
  | 1 => 0xa0a0a0a0a0a0a0a141414141010101028282828080808085050505000000000a000a0008000800111111111555555562222222222222224444444440404040888888880000000101010101555555560202020222222224040404040404040808080800000000044444445555555548888888a22222221111111115151515
  | 2 => 0xaaaa0000888800015541554151415142aa800002a2800005500550055005500aa00aa00880088015401400154000002a8000002a8000005500000044000000a8a8a8a8a8a8a8a95151515141414142a2a2a2a222222225454545400000000a2a2a2a2a2a2a2a345454544444444468a8a8a8800000005050505055555555
  | 3 => 0x2aaaaaaaa82828285555555544444444aaaaaaaa222222235555555400000002aaaa8282aaa80005555000055550000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x58d522330100425220800947a406000058d522330100425220800947a4060110584172b3200948f8201508cb8494106058dda6338302d65220c81b47a70e40005841223300004050200008438404000050d42221010042120080014520060fffaf2bdddefeffbdedff7ffebadff9fdfdad230dded47e2d65be53de3a9da1a4882d23095a44542144b600cc329421ab778a09d496baab9ce9697f3a8acfd8500008010012000000402000080284000fff86bcddccffefbfabcffff79c7bdbff1f822051cc3ced28a9cb37e09858d13f1f822051cc3ced28a9cb37e09858d13aef869c8c4cdbe29703cdeaf7047b4bcb778208d484baab9ca9497f32884bd85
  | 1 => 0x20252dcf2212b81d29a41ac21c5625e520252dcf2212b81d29a41ac21c5625e500050d4222101004212008001452006000050d4222101004212008001452006000050dca2210300d21200880145220e4fffa72addccfeffbdaddf7ff6b85bf9ffffa72addccfeffbdaddf7ff6b85bf9f68a272ad9486ed5b18cd72ce4b05279f48825220948445421049600c4301021ab778208d484baab9ca9497f32884bd85b778208d484baab9ca9497f32884bd852020208d0002a819088412c20804258500000000000000000000000000000000b77daddf6b7bbabdefb69ff3bcfefde5b77daddf6b7bbabdefb69ff3bcfefde5975d8d526b7912a4e7328d31b4fad860
  | 2 => 0x510796373b3241d68fc321508fb84b432e27fdffe33eb93d7de75ec3fe7e77ed00079437233201140dc300408e3843410e07ddfae33c312d75634c81f67a72ec0e07ddfae33c312d75634c81f67a72ec00079d722330110425630800967a42600007943223300104054300008638424000079432233001040543000086384240ffff7feffedffffffbfdffff7fd7bfff68a77fefb696fd5f39ed7ace5f5727ffffff7feffedffffffbfdffff7fd7bfff48875f62b69455463169680c5753027a2025addf2332b81d2da61ac29c7e65e500058d522330100425220800947a406000058d522330100425220800947a4060b77d2dcf6a5bbabdebb49ff33cd6bde5
  | 3 => 0x68a7ffffb7b6fd5f3def7acedf7f67ffffffffffffffffffffffffffffffffff4887df72b7b45546356b680cd77b427a4887df72b7b45546356b680cd77b427a51079f773b3251d6afe329509ffa4b63510796373b3241d68fc321508fb84b43
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb407ffffffe99ef8e69c00007dffe000a006944290881cc004980000454b4000344412312234d7d9ee8285020fb81805144345a003fc4139e8068502727078051440002002344119e802850202301805b401080e20219878268c00001c1620001447fffdfffdc7b9ea1685027bfdf8050006f7f1dfcc4681c812800063e9d800000694409088048000100000414940001447fffdfffdc7b9ea1685027bfdf8051407fffdffe986b8e214000079fde000fc1fffffffebbefef7fd123d7dffe5babc15fbffff63befaf7bd10343dbfa512a814ba5ffc03bec217b910340d8f8512c00bedceddcb2826107c02297047e4b814416bbd6f75c339ea0685023ab4b805
  | 1 => 0xfff9080e2033b97e37ed7fff9c1627ffebf800020012394615e97fff840207ffffb9080e2023b87e37ed7afd9c1627faebb800020002384615e97afd840207fa43e800000010010400406fcb800002ed5ff96bbd6f77e33ffb67ffffbab4bfff4bf80000001661071963ffff82001fff4bf800000012210611617fff800007ff4bb800000002200611617afd800007fa5ff96bbd6f77e33ffb67ffffbab4bfff4bf80000001661071963ffff82001fff4bf800000012210611617fff800007ff4bb800000002200611617afd800007fab447fffffffddff9ee9e85027ffff805a0469442909c5dc10c9a8502474b5805b407ffffffeddef9ee9e80007ffff800
  | 2 => 0x2bf41000001455c10d83fdd687081b47fffb0c0e20bff97f3fefffffde567fff3ff000002034d1592f83fdd68e101b4757eb45a003fc413de846efcbf2707aed43ea0400009c41050842efcbc2405aed57e800200234411de842efcb82301aed17e0002002344119e802edc282301a4503e00000001441010802edc282001a45fff9080e2037f97f3fefffff9e163ffffff9080e2033b97e37ed7fff9c1627ffebf80002001679471debffff86021fffebb800020002384615e97afd840207fafffffffffffbbffef7fd7ffffdffe7ffffbfffffffebbefef7fd7afdfdffe7faebbe9442908a3cc615f97afdc54b47fafff96bbf6f77fb7fffefffffbeb6bfff
  | 3 => 0xffff9c4eb0bbbdfe37fd7fffdd5f67ffebfe9442909e7dc71dfbffffc74b5fffffbfffffffebbefef7fd7afdfdffe7faebbe9442908a3cc615f97afdc54b47fafffc12332236ffdfffebffff8fba1fff3ff412312234d7d9ef83fdd68fb81b47
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20818000000841c000000420c000000210500000010820000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708080000034418000001a206000000c10600000060818000002841c000000c20e0000006106000000308280000018410000000c206000000510600000028820000001440c000000820c0000004104
  | 2 => 0x4021020000023041c00000a2208000005010400000268830000013440c000009820c000004c10500000260818000004841000000222080000010104000000708300000038414000001c206000000e102
  | 3 => 0x1a011018000c038818000601c406000300620600018031018000c008818000600440600018022060000c011020000600880c000280840c00014042030000a011030000500880c000200440c0001002203
  | 4 => 0x20269030001013480c000800440800038062060001c031018000e014818000700a40600038042060001c021018000e0088180007004406000340c2060001a061018000d018818000680c4060003402206
  | 5 => 0x2a0910200014144810000a0a040800050122040002428102000121308180009098406000480c2060002406101800120188100009004408000445020400022261030001113080c000881c40c000440e203
  | 6 => 0x98071030004c03880c002601840c001300c20300098029030004c01480c002600440c0013002205000980110180016144810000b0a040800058112040002c0810200016014810000b0084080005450204
  | 7 => 0xaa0110200054044810002a004408001440e206000a2071018005103081800288184060014402206000a20110180050034818002801a4060014002206000a0011020005000880c002680440c0013402203
  | 8 => 0x1a201103000d100880c006800c40c0034006203001a002903000d001480c006800840c0034004203001a001103000d000880c004a820408002501120400120069030009003480c002a8244080015410204
  | 9 => 0x2a1a201183150d1008c0ca80680460c54034023030d0a00118205890034c182c2600460c16130023030022a0210200115008810008a00c4080045005204002280210200114008810006a8204080035011204
  | 10 => 0x6a00c07181b5006008c19a803004606940480c3064a02406181a500d030c19280680c60c94034063034a01a011832500d008c0cb20a02460859048023042c22a0118216011048c10aa0700460c5503802303
  | 11 => 0xac824031825640a040c12300b0a060918018023048a898011834540e018c1a2a0700c606d40180e306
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 54 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 54 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 54 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 54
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
  | 5 => 130
  | 6 => 914
  | 7 => 444
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6ee89a4f6dbacf046db7935e6b7c737e6a9250e96a39f4bf69bba1c3663afbab65bb0c026175467e614413c8611ab63d5fbaa3895e8783be5da814ad5a1944a359cc7dbe58fd93a9555322cb5520dbb9524e008c4f77c0ba4c27f7374a70dfc04663c8b34607c68c44c7c4c141c796763f41cc463ec450043d8768f13bb3ccba3b0dd74539c84a3f396fbc6937179a7d33a05b6b2ebedcfa2dab84cc2aed8adb258a7c071fd04bf71fb545cb1d9884d81ade00e418d622321627738c13a93ee112e14b931210bf44118250200d397a5d0c99170a0c09c6320bf08e990b7777930a9a467b0a343fbd08f942e808b096900892da0105fbb7fa055746e800ec874e
  | 5, 1 => 0xfddc0404fc045328f6776122ef39d966ee7fd58dedc8a0c8eb507b14e9e9c963e43062ade318a4cfe1ea04bee0e30d2fdf75d86edf06b704de979e76dd8c7646db2cbd6fda7ef08bd97a4a3cd6331136d53b7ab9cf61b1a7c6d008bbc562d3fac00b1552bfde8b1ebf57349fbebc8d50bc403f9dba459516b9c5a56db1b2ae18ace1ede3aaf66175a7f1f089a55ea07ba5588cf1a5494793a540dc19a4a988dca0736ff69dad2ca4985b488096f1fac595bd7503944c8af88d97ff648b4b9c07867457208662546284a5555d802e5d237b57183c7b2dbab17a3986847835a835758fe62d74e9f0b873ef935b73df82327384faf071714a1d707a0097701d8c18
  | 5, 2 => 0xff35bdb4fde2de08
  | 6, 0 => 0x11faf23511e942bd11b6feb8119de6b2112537be10faba9710d101790fcf02680fb36fc10f9ddf590f1984080f1754d90efa62fd0edf19570eb222920e910dd50d8767bb0d63118a0d448b8c0d3e39210d38eaeb0d232e080d1b819a0d18341f0c99170a0c63b8e50c541e940c521c8f0c37a2bd0bcaca830b7bc50e0b0f7ecd0ac69a7209f3cc5a09e0b10209c3bbe209a9570709a908ba094534ad090d291708cee247086ddb3507231fcf06c5d209066bdfe1064abe9e064369ff05f8e0fc05a0143505619231055c6c69046142ed043edab104206e2403f1ca3703cd5ae302274ca801faf53b01cacaa301a9d2a801a8ac2d0192db4400ec874e0061fba4
  | 6, 1 => 0x2acf85cb2a3daaa12a2c0b242a1c934029c6743529804a332957f7c7294ebfcf2944055628b3edc0289ff43f2842a57027e3434c27c917c727965c08274bef5f2742a8a026a3441226448e612606041d2457bba82433716a23d3f65223bc0d2e23b97cfb23963d75234c314a22db36ae22ad710922599ba020f8cee71f9f9ad51e7626251e62e5091e51df251df4c1611dab680b1d15026b1cd79a1a1c92d0421bc1fa9d1afe128a1a7efe611a1ef9f419aa5ef6187b15c5183d3fc117e8e6e417dfa02517c8301816c23c9a15a84660150b757f14c49aac14a93b0113bbeb8d13afef9c1397d12f12e7204b12c726bb12a146701295a8a612863f261215da9d
  | 6, 2 => 0x3ec90ec83ec309c13ea552993e4ef0c73dfba2d23d8d94bb3cee3b223cc0757d3c083c013bc96e023bb88b7e3bad2b7d3b4bd3bb3b4545c839e8e0ec398f139f398c62a639468ace3933b75138b07bfa3832c1f2373518643730f71a372806df36e630c336c831cd363ea1a2362b35643613656235fca39f35e61fde3584a35735690c98352c72b834eda69a34e8b7bd347536ab3429e9b133e914e8338071d9334ba6d9331c857632c0f8c632af39c53210798431f2a49931e8343530d5410e309c0ce33022fe8a2f5d5ce72f5214032f0633352e1bacb32dcef0012cc2cad32c9aa7ce2c9035c02c85c8482c851c6b2be9d1d12be23d4d2bdec4bd2bcc8390
  | 6, 3 => 0x4db1f9424d53f2ec4c89cfa04bd84eaf4bb9f4bf4baf18484baa14254aed78b64aaf11574a8681084a82b9ea4a7d49104a26d3ed49fd507449b849b349b5174c496a3a9e48fd685348b25dcc48ad984f489c8e6a4889282c48732c37483e553c475292b047247a0a46d0f41d4698ccbc464ecf0e460647aa45f541c145b81e04458f5064456980ce455b36c444b7e060448d4170446cb8544450af15442f97b444224fc643934ea7435709ca42cfd01e4265bb0d4236b408422d7c104224afd741a9607c41782dc64121e2c040be8a8340349f503fff155e3feba25c3fe09b793fd2bdf13fc6dd213f9a70c73f98b3b63f1c20c33ee011903ed9f14c3ecbdd17
  | 6, 4 => 0x5c4b809a5bf046185b8951055b34e7345a1c09e55a117ffd597cd536596e18f3590e81e05900723458d6503958d60e355879016a586bdc58583577ed5828e11c5821cf97581566475810a0ca57ccb80257149623570b4f64568247095669f0b8562a26dc55be4711559d74af5538379e552d450954b326ae53f3559553c16f2a539ebd56537a43e453624ab452e7471652c3806e52924db8524e008c5240eb1551ed7773515f1bdd513642ae5120751d50f935375084eb3b50790f26502669d65007a29d4ff924524fbf7e534f97a7cb4f6d0dd34f413d3c4f2cc5764f1cb44d4f05f5fa4efd79424efbbc314ea037d74e883b1f4e5e85e74e2b1d5b4e0c2a85
  | 6, 5 => 0x6e166b326dfa3c5a6d67ead66d54d1cb6d535b936c2b7e446c2354566c21c9426c007be76bf9cc2c6bb439126bb3bef86b0dec8c6a90c1b569d1430b69a44c466957ba63693fc9ea692c775568f17cbe68718a5b67df9cff67cdf6e767ae6a4967a26a9a6739323f65eb5323659991116531b35c64db9ae464904d84641054e863891b3c62f6b20062e52c3a62c5624062c09cc362bcbbfd6277e089620f562461f2db0f61d9204861a48c31612dc773611abaf760d21a07607f7a1e6053bbe5601d232e5f8dc6625f6e3b385ee431f95ed133dd5e8fcdf15e6ef39b5e5258865e1246ad5e0f38715dff36ad5cf26ea15cd97bb25cbb2ffb5c9d736c5c748b8f
  | 6, 6 => 0x8176b975816b23b780fee97280a3dd058082a451804d91ff802e5d237f604e8f7ecf18537ec620067ec462f57e3ea3c17e1dd2fd7d991ba47d7aa0067cbe872b7ca02d3b7c1adfd67bec24bc7b57183c7aa9ae6b7a2fde807a27641179c09e6279951572797a2a4578fa3c7578ea5ebf78dc7fe67835483c77c9c3ce7747cb427716e0c77705731576852b087664350b76523c35761f73f476034a8c75ad256d75903b547454483f741955d9738fd9aa738b102c731fb08e72e91fab720e8b3271dfbc7671d9c03b71767803716ae3dd711e53d87102c32b70ab74436fee220e6fc7bc226fb6c4606f9b64b56f506ea46f4b3c126f08abf56e65f4b96e2c83ed
  | 6, 7 => 0x93d9543d93d8fbac93d3a2d693ad2cc4938f68ea938d2eb99355ed4192fd633392d676829258ccf992259b8b91c960dc9169cf29914754649146a88790dc9683905c098490364a40901098f68fdf97088fd0404f8f5c14c58f49c3728f1b3ffc8ef6d66b8e9681408e5bd4038e5874b58df030768dd2e3aa8da777998d4b863a8d3e64278d3e50bc8cfc241f8ce075dd8c218fa68b7de8518b3b90858ae8c2d68a8145998a329c1689ee9fe189df987c88fb9ec388f6d946884e34f2884d673a883f8861883c1c63883ba3588830c7a087de0d0b87d9478e8767d63f87271ee18634cdb685c73d868520f1008520445684e3cd43846114ee8304813281e360f5
  | 6, 8 => 0xa483a891a459e054a42880d1a3a24136a39960d9a3583023a3560c88a2fedab5a2f27165a2e32719a2b6cfaca2714a8fa240d1b5a20122a8a1f1117fa1ec4c02a1e52edaa1ae3550a181dde3a0ccd7a49fc48e2a9f7f6b249f429f839ed060b39e7b792b9d40fb9e9d0a80149c9eefc89c879c8d9bc922ab9ae068b29acf11b79aa366279aa2ba4a9a95a8c59a8a84c29a6096739a1b218f99f9bf6b99cb3bf599c6162d99ac4388998448879953c1c499393ff0990bcffc98a88475983a311f97d4047b9790d5bc96f867419666708b9643a50e9628bca69615422195d421ec95959ff79577b0e094cba5689458f448944d4b549442e2f4943ae17f93eb34e4
  | 6, 9 => 0xb5fd747ab5d61797b5c35501b51a293db448b408b427bc99b3ee5192b3974cfbb37ff77eb366c638b2e562a0b2cb9a12b2bb88e9b2aedf22b25cf1f1b1a3da30b10b6bb5b083edf9b0588846b0424db6b0030e90afeb702aafd72382afce7564afa77347af96aa89af33a48aae495cd2ae23274aada26d5ead9f393dad9e12c2ace1ede3ac939a15ac6c8ea6ac401158ac389fffac31d9dcac10e1c0ab97c7faab54e794ab261b9eab19fb1eaa748a23aa4ebff1a9f29b7ca9d16a99a9cf9bc8a93e5599a92e4470a92b7524a86ed877a7ba7c0da7a956c1a7660ec5a750ca0fa6ce19d9a625539ca59251bda569b548a535385ca515e5d3a4e5cfaca4cb1d88
  | 6, 10 => 0xc85ee1aac8362bbec7ea1b9dc74b6eb9c67464f6c612a84dc60c4bd2c5aacc6ec5760a8bc5132b72c4d85ad8c4c38fd8c461c465c40f57a6c40084bfc3e2a03cc3b825d3c3abbc83c312535ac27d2582c173dfacc03617afbfa55631bf89abd1bf6d94c8bf317ddfbe96ad05be6ce4c8be3b8545be0ae49dbdc63b2ebdc126debdaee5b1bd934d47bd8aabb2bcc6662cbcc4cae3bcb43c9abc7c23c6bc0e6d45bc06d4f6bbea366abbcf9721bbc468fdbb468f15bb3a59e8bafad075bab30a89ba459516b9f5ec8eb972ba21b95fca4ab8b5449cb89ae6efb88e7d9fb8160dfeb80fa388b8082f25b7e8663eb7d5e792b7d2b2b4b7540012b7014b6bb690ca16
  | 6, 11 => 0xdaadcce4da3f6721da0547a8d9f84b1ad9e061f6d9df1ac4d9d1d6f1d99a115dd980993cd8f6eb34d8afeec8d857929ed8377f3bd7d93fa2d787d69fd74a1534d6eb9f61d648b27ed614ab6ed57d8bc2d5001ce6d45cf0d1d4191629d3d8a9e1d32b4010d2f62916d2c84910d2bb1829d2b7250ad26519f1d222a7fcd2170171d11134d3d0e3555ed0957e68d087c082d07df535d028d7ffcfd65975cf92e45dcf61b1a7cf38541ccf0b4647ce648347ce5bb87cce118e6fcdf0b890cdd84168ccd326d8cc5f1ea4cbbebbf1cb7175c0cb2c56d9cb28ecefcb100c80cb015a0bcaa24306ca96f26dca7d597bc9e179d8c8dee06fc8dd7291c8c3a215c872a6b1
  | 6, 12 => 0xea9d26b0ea9ac4f6ea6488c7ea4e3e79e9e1d072e91e4abbe88c2112e8572463e82492e3e7e3eda8e71ca6d6e718df22e70fa72ae6e62b4ce69588cfe6722318e5d98c12e57b9dc8e4a84713e4a3214be4905defe46fda14e4166314e3f6ccc7e3e7c798e3cb9e78e3858f93e3809fd8e32e4617e31d6393e2f1e4e3e20d313ae1bd9cb0e1a298cfe19b9b5ae16c80f4e0d7444ee05d5bc7e02c2911e025acc1e00d7f7cdfeac8fddfa8b086df8b683cdf3735cadf262fe6dec91222dec44907deb65f5bde66fa38ddf9394cddf8a6e2ddb90294dd6e0c83dd2e4048dd06382edcc9f60fdcb6dd04dc89335bdc17da39dc0c541adc0146c3dbc130ccdb449a95
  | 6, 13 => 0xf9d87793f990cc6af96939e6f95d325ff94a3a3ef9219bcdf8d74d7bf8d5b6f3f882a432f879feacf8221c90f7f2c500f7da7c6df74144bcf714157df70ee4faf6e7b623f6e2df4bf67be79df64e657ff51dec03f501c6d6f4fe3a72f4eefb42f4bd65a9f491f4fff4184c1cf40b4f8ef3e48b2ef3a3ec26f3746347f36a39a2f358ca9df33de235f31a00d1f2520fd8f22dd52df1c0ed56f0b84dd8f017b65beff19a92efb0b76eef945754eefa24a3eeb06a0cee9a3e45ee2c1a9dee25bafaedd21314ed750c11ecf253bcecce1c9decca297eecaaa179ec8c8f9cec8b406eec781e65ec5ee901ec209264eb983de5eb776096eb3178f5ead69ea0eac37739
  | 6, 14 => 0xffb6d5bfff975a82ff6faa79ff30b509fdf87f50fde1a549fdd6f5e2fd989407fd962119fd857366fd647821fc7971e2fc7323d6fb3a1c84fafb5c8ffab19638fa60b367fa129bdc
  | 7, 0 => 0x1f7c0f2b1ee62d651ea18bd81e20ac6f1dec13431c40c5291bb1da701b5608241a2c5dcf19b565d919a66dcb1943b97d186c5dd017ed39a717b655ee175bf37816463ad9163958e91619e36c15e07c8a156fc06113afef9c133c174a12a1467012777e3312461eb011b6feb811100f4410f7918b101ec0870fda308c0fcbd32f0fc70db20f9f7bc20f9ab6450f1004450f0569e00ec7ac510de22c090d603d620d4089fe0c99170a0c8f8ce20b5e997d0b281df3083b58230838bf6e080f00b6080324a107a1e66607715fa30718dce906c6225406c15cd706605fe60629c0a705ae739b059b0b8a0516052003b34585036994cd02587f5e01ad06c90043396a
  | 7, 1 => 0x422df7a840d8b60840d4c2e940c995974082b7d04003d4223fe85f393fd77cb53f2ed2b23ea55e613e55aa113da594033d76e5f83d28e4263c2f2c4e3b5ae7103af0c4b73a7cbc833a6b1b713a5fb8e939dc59d038eb2da8389af75a37f56e2136fe234736fc7e4e36f7b8d134ab6a4a3490b0e3346e472e345551e23441efc13430462c33f562683330c95132c4db0d328a33f032261acc31c95a62306ed0592fb477982f6c03422f04ff6d2eb68aad2deafb612d8b32a72d70dece2d4f1bbe2d0b3c932be3d90d2bcc83902b6896532a7fdd4329e206dc29186e5428b7b111275849e826d2e27b267fab542633abdd262d416723e0f2e0226651e720e937f1
  | 7, 2 => 0x6db4f8616d4e52e869ab8c82696f52e968cf341767f6157267ae6a4967347f4166a042116505540265007d2a6454f5736304fc686192012660bfae8a601e48095ea56f395e1f4b135dce554d5d844b105d17c2825cb7dc245c4358d95b9ef24d5aa8de4d5a7c86e05a55580958e11518586bdc58582b078f582642125719467856f90c6b56ccb4fe54c0ecfc5494958f52feffc151a32d725157cf37509a8c834f6fd5cb4e0866dc4df35b904dc79a8a4d54d3a94ce1e6e64c8498174c7fd29a4bbb3c214b4bde274aa6d13a4a86810849656ec4490f2e314822e5874815e8f947fdffd545093d4044fabd9644f41d0b446617174391c33842a4d7b04236b408
  | 7, 3 => 0x9761a33596cb22e996c7b56e95ba35b495b3f9e795aa51e39560467f93bdb5d993b1d1539196cede9179b1e4916e546f916a777190f8d48d90cb0ee88f4fdf338f166cc68e9b850a8d99ad0a8c8569708c8082e88b32a04a8973a60388911e038863088287e10ff686b9d330861b12ef85fd3e04850e409184dfda7984a4a26481d9896c81b7988c80a3dd0580241e067f28e16c7f03d98a7e7f6fcb7e29b78a7deca0477dd10da07d1800dc7ccd7b8e7cbc990a7cb5547f7bf1981b7b62296b7b5688ca7b4d420b7b35d1fe7878e1b377c6a699776ab97b76e7eac776bb935a75cfcb6c74685c7d731bbd6f72b13d5d728c1fc37284e5f0725c78906de239ec
  | 7, 4 => 0xb76246e4b6e1c6c4b6cffbabb6cb362eb4fb7aabb4ce3527b41dda91b3a0afafb378d4a3b29a675cb28a5633b28590b6af93ea70af84222caf6a0245af3f809fae1cb33dadf05bd0ad39bea2ace0a7a0ac1fffb2ac1b3a35ab6e3632aaf9db27aaca5296a962e3a7a904a889a6ce19d9a67e7151a650ab2da62ee4aba62453c0a503cea2a4e5cfaca48f84a6a4310341a403bdbda3a24136a30812ada306559ca2c7f440a292d48aa1bc92ada1958652a16944b8a02e17639f5840cb9eb9aac29e1895e69d4afa529d20215c9bfd17b49bfca26f9aa366279aa2ba4a9a74054a9a47addd99ffdb2c99e1e87c985b4880983a311f97a135e5979de8129774de78
  | 7, 5 => 0xddb90294dc5800a5dc4a21ccdb726faad9f6033ed9d1d6f1d93b0483d92b8a6bd7c1ea25d733f118d70f1a9dd6b4cd4bd5f364add5e93bbcd459facdd4204ce7d037b560cff6be27cf600c8fce4f93c6ce14dabfcd81564cccad6bd0cc662034cbf33e0ecb871708cb100c80ca0de3f7c79a7315c795ad98c7611001c6b0cfe5c6847878c6330426c62e3ea9c5ea55e1c528ed43c4193c32c401fdd4c3c15dcbc355d57dc283c206c1c2af5fc17fe893c00b1552c009f809bf471f27bf456216bed1e104bea2891abe012b86bdd4d419bdab1f0abd4a6355bc7c23c6bb1071bdb9f5ec8eb9d7929eb90b1695b904bdddb8c779fdb89ae6efb81aee53b7989143
  | 7, 6 => 0xff35a748fdfd34e7fd676151fd38dddbfd34185efc7971e2fc761294fc0dce55fbc51578fb3ca939fb1051ccfab9f06ef9b78f6ff8a8b3abf7d27408f7892ad9f77f7000f6fd0ad0f66b0519f64e657ff5fbaaeaf5f6e56df5a862cff4d7710ff490117bf34d38eef33de235f2fbb2b0f2cf5b43f19c03f3f115197feeafdf8deeafd16beea04230ee8379feee6b2fdeede17b04ec3ce714e9f601d5e9c6e66ce99a8effe84d7c5fe7de3c41e7d99207e797c824e707fc9ee531d6a5e5228cf2e4f63585e3097015e2c25726e106bd8ae0c13591e068bd5ce02c2911e0006a45df8881bcdef91588deccbe1bdde55a01
  | 8, 0 => 0xfd6d7d12f438b0cee96adfead1229a47c872f5e8b0c2758fa21300479c08994085d3f3cd8159b5297d2307bf651aa8af616ad6cd5f32b75e4a759e8420b8053b1a3d9d911a38d81412ad22850c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa0aa5a0eada646b7a009a40d081a0e8398782856b5a89b551959a617b20e430e37af1d0c8d1a699f22a3adb1a01917a90eb405a4049d8c0c1f9ea7464c67ab7e
  | 5, 1 => 0x849aac0e38199c9f080e094bb29ab30e11a19e450981369991829eb1ac65a0a3a229aab02e8290989c9985b6a55b1faea100af95812373082ea898b10819b302
  | 5, 2 => 0x6846
  | 6, 0 => 0x1d537e03014b7c46698d0259451c07756f02717c391f07400401761e345a830e7c8a183e0169076e7c020101574543056f3c7c07694582522d25877b024b7e4f
  | 6, 1 => 0x5a0a15086f0810083220296a7b7b083d461c73188c7b6c6f0207360936200a0d02676f0101096d6b86204c8c4b19013b3842388d753e0730611f8b59641f0e8e
  | 6, 2 => 0x766701381807204b8c00834329466b216d02510823197b200a550253671e36092301153a3107675a0d075045454c274c090072025958470a721d0e0e4f38065c
  | 6, 3 => 0x46740a370e056e0a200b197f0133085a820736387c59868878021d07607c4c1569190d8c6d45211f7b1f498e6a7d08081f56366e020e7c7b0e77363c0d130050
  | 6, 4 => 0x8b081f4b050336750101116e3496207c774546086c69031f03751569020052022351403d1f19018d0d7b074321450e6e024b5a200001364b7c453e8b48080167
  | 6, 5 => 0x520818096f7c6b002309098669600d0e274b87361f078c8101025653297c204a8f7b074b4c07670a0767760182027838070623017c455907429275087c0d186e
  | 6, 6 => 0x4d7b075b0967950259676d036f3b690207156e81630d763805690d3818526907831f010200591f751919274b7b6a39091f44760a6f8d08890e460e006f02830d
  | 6, 7 => 0x506b4c87366f834c507432073607078d7602063619074539017b0967708c368382513d8281217b5a00571f867b7c57462307790e6769205e5f206f0e27434b52
  | 6, 8 => 0xe363062080134774502005702676e6f59703f45086945520b0a450006290307979020076e454b3b7b94690a0702675d530908760e071e581f834e028c23087b
  | 6, 9 => 0x74c690f38073b6f072182676e0107201f300901467a083619021901674b7b20072938024941443882465a01694b0767393d16204b060e8a6552087b0575264b
  | 6, 10 => 0x196e59464c080e4c75388f076f350e6e784652088a7c1f530945074b478d0d0d0e2100756c74933675024646272f464c65160d82317f26693129380177217b86
  | 6, 11 => 0x835f0d39461b6607206c8c82022300873f0a59198c077d7b57014867336748090a006738077b6f02810667594c0a7b01673669454e09657b1247384b308c0a01
  | 6, 12 => 0x6d4c0796076e752c21502737096e004b831d3b7b4c008e6e0753677b001e475972014102071f811f08464e52364c010d503201015400387b110069017c6a1501
  | 6, 13 => 0x710e8d074b2c234b08495a8e824c69413645557e1f6f198c367c233d580269070e846c148a768d7b923a246783451f450e01076e4a7c01706e3f0269068b2169
  | 6, 14 => 0x2036510d0d5a0e6e860e028000677c3a3c82
  | 7, 0 => 0xa010f231527140d1118212329270d1b2a231d0123010a07150f01210f270d2a2b1d1e0a0d15012127041503212a211d0729030727290a110223011b12011512
  | 7, 1 => 0x1b27141c272b001e031801120f27030d27151d2329071802290f11291d022300010d180a120a2301140f0f150d021c2127060701182323270d11122911291827
  | 7, 2 => 0x150629211c2b07110115211b0a29211c0a151c2b272121012a1d0a29070a0d012a1d2a1d1227210a1823270d150612142718290b1821061b231d01121b110a01
  | 7, 3 => 0x121e18230118231b122b12071e02150d03290321270206290d070a0a181c182a0f230700141c150f2329210014020f2b1b0d1e0729012a1d1521142b071e2927
  | 7, 4 => 0x11e151827151b12060a212301011415070706270a0d1b2118230101012a071d03260a2715020a1c2b110d1506210a020f270a010007070707181103012b011e
  | 7, 5 => 0x70d06020d020129071b15012902142911270214150f211c020a010115180d2a1d21230129071b0d291b0f1e06150a1c11212a1d2715010d1607032111021401
  | 7, 6 => 0x2715211b1c02272a1502071221181807210a230727291b0a210a072b1e2a0a0a010207270f01292a1d06181529180f070712231b271c020d032b1e07
  | 8, 0 => 0x603060303030606060306030303060303060304
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_69 roots_69 5 s ws hint
  | 1 => checkCutEntry dom_98 roots_98 6 s ws hint
  | 2 => checkCutEntry dom_137 roots_137 6 s ws hint
  | 3 => checkCutEntry dom_193 roots_193 8 s ws hint
  | 4 => checkCutEntry dom_194 roots_194 9 s ws hint
  | 5 => checkCutEntry dom_197 roots_197 6 s ws hint
  | 6 => checkCutEntry dom_212 roots_212 8 s ws hint
  | 7 => checkCutEntry dom_218 roots_218 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_219 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_193 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_219 goalM u ys) : RunD dom_219 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_219 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_24)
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
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 68 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 20 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 68 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
def RootG (s : Nat) := ((roots_219.map (· &&& dom_219)).sublists.all
  (rootCheck dom_219 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_219 roots_219 goal_219 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_219

theorem low_219 : Lower dom_219 roots_219 goal_219 10 := S_219.noCircuit

def dom_220 : Nat := 0xffffffffffffffff
def goal_220 : Nat := 0xc0f3c3f355333333
def roots_220 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_220 : Lower dom_220 roots_220 goal_220 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 24, 25)] (by decide +kernel) (by decide +kernel) low_219

def target (x : Fin 6 → Bool) : Bool := (13903671924496741171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 7]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_220.testBit r.val = true →
    roots_220.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_220.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_220, Avail mask256 roots_220 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_220 hfan 0 roots_220 roots_220 rfl hsup0
  set out := (execN C.gates roots_220).getD C.output 0
  have hout : out &&& dom_220 = goal_220 &&& dom_220 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_220.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_220 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_220 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_220).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_220)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_220).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_220 &&& mask256 = dom_220 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_220 = goal_220 &&& dom_220 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_220, hd63, hout]
  have hncT : ¬ IsConst dom_220 goal_220 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_220 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_220 roots_220 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_220, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_220 roots_220 0 roots_220 from rfl) hwsD
  have hL := low_220 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126976__k11_aux

theorem PEqualNP.Outside.V_meta_126976__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13903671924496741171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13903671924496741171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126976__k11_aux.upper, PEqualNP.Outside.V_meta_126976__k11_aux.lower⟩
