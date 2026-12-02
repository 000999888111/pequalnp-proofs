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
namespace PEqualNP.Outside.V_meta_126971__k11_aux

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

def dom_156 : Nat := 0x5555
def goal_156 : Nat := 0x1105
def roots_156 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_156
def pairsG : List (Nat × Nat) := [(4, 12), (14, 12), (10, 2), (4, 0), (6, 2), (10, 8), (4, 2), (6, 12), (10, 12), (4, 8), (10, 0), (14, 8), (6, 0), (14, 2), (6, 8), (14, 0)]
def r1sG : List Nat := [0x4, 0xe, 0xa, 0x4, 0x6, 0xa, 0x4, 0x6, 0xa, 0x4, 0xa, 0xe, 0x6, 0xe, 0x6, 0xe]
def r2sG : List Nat := [0xc, 0xc, 0x2, 0x0, 0x2, 0x8, 0x2, 0xc, 0xc, 0x8, 0x0, 0x8, 0x0, 0x2, 0x8, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x40404000000, 0x60606000000, 0xa0a0a000000]
def goalM : Nat := goal_156 &&& dom_156
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6cf062d8773d62f61f8bd762c529ee11d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567aa3d09fd0f587603
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaa154028284444880044442828055
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad26fadbfdb6ad260249052452d9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ba34ba3018320540000dfabfe7cb45c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 15 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_156 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_156 goalM u ys) : RunD dom_156 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_156 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_156.map (· &&& dom_156)).sublists.all
  (rootCheck dom_156 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_156 roots_156 goal_156 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_156

theorem low_156 : Lower dom_156 roots_156 goal_156 5 := S_156.noCircuit

def dom_157 : Nat := 0x555500005555
def goal_157 : Nat := 0x110100001105
def roots_157 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_157 : Lower dom_157 roots_157 goal_157 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x555500000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_156

def dom_160 : Nat := 0x555500000000
def goal_160 : Nat := 0x110100000000
def roots_160 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_160
def pairsG : List (Nat × Nat) := [(36, 44), (34, 32), (46, 44), (36, 32), (42, 40), (38, 44), (36, 40), (42, 44), (34, 40), (42, 32), (46, 40), (38, 32), (34, 44), (38, 40), (46, 32)]
def r1sG : List Nat := [0x24, 0x22, 0x2e, 0x24, 0x2a, 0x26, 0x24, 0x2a, 0x22, 0x2a, 0x2e, 0x26, 0x22, 0x26, 0x2e]
def r2sG : List Nat := [0x2c, 0x20, 0x2c, 0x20, 0x28, 0x2c, 0x28, 0x2c, 0x28, 0x20, 0x28, 0x20, 0x2c, 0x28, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x222222202020, 0x242424202020, 0x262626202020]
def goalM : Nat := goal_160 &&& dom_160
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x66820991
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x154000000000282800000000444400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11a53636ffb6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7d48528000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_160 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_160 goalM u ys) : RunD dom_160 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_160 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_160.map (· &&& dom_160)).sublists.all
  (rootCheck dom_160 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_160 roots_160 goal_160 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_160

theorem low_160 : Lower dom_160 roots_160 goal_160 4 := S_160.noCircuit

def dom_315 : Nat := 0x3300000000
def goal_315 : Nat := 0x2100000000
def roots_315 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_315
def pairsG : List (Nat × Nat) := [(36, 37), (33, 37), (36, 32), (33, 32)]
def r1sG : List Nat := [0x24, 0x21, 0x24, 0x21]
def r2sG : List Nat := [0x25, 0x25, 0x20, 0x20]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x212121202020, 0x242424202020]
def goalM : Nat := goal_315 &&& dom_315
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe5a45b2e50fde68a098ed64b
  | 3, 0 => 0x50fde68a285910c7098ed64b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd2e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000022000000004400000000300000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 38 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_315 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_315 == dom_315) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_315 goalM u ys) : RunD dom_315 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_315 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_315.map (· &&& dom_315)).sublists.all
  (rootCheck dom_315 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_315 roots_315 goal_315 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_315

theorem low_315 : Lower dom_315 roots_315 goal_315 4 := S_315.noCircuit

def dom_316 : Nat := 0x3300000033
def goal_316 : Nat := 0x2100000001
def roots_316 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_316 : Lower dom_316 roots_316 goal_316 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_315

def dom_350 : Nat := 0x333300003333
def goal_350 : Nat := 0x312100003101
def roots_350 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_350 : Lower dom_350 roots_350 goal_350 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300, 4, 12)] (by decide +kernel) (by decide +kernel) low_316

def dom_353 : Nat := 0x3333
def goal_353 : Nat := 0x3101
def roots_353 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_353
def pairsG : List (Nat × Nat) := [(5, 13), (4, 12), (9, 13), (1, 0), (4, 0), (9, 8), (4, 13), (1, 13), (5, 12), (4, 8), (9, 12), (1, 8), (9, 0), (5, 0), (1, 12), (5, 8)]
def r1sG : List Nat := [0x5, 0x4, 0x9, 0x1, 0x4, 0x9, 0x4, 0x1, 0x5, 0x4, 0x9, 0x1, 0x9, 0x5, 0x1, 0x5]
def r2sG : List Nat := [0xd, 0xc, 0xd, 0x0, 0x0, 0x8, 0xd, 0xd, 0xc, 0x8, 0xc, 0x8, 0x0, 0x0, 0xc, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_353 &&& dom_353
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f69373d64
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc030308889111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1424a353fdad0252
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe745c700c5ff3a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 14 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_353 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_353 goalM u ys) : RunD dom_353 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_353 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_353.map (· &&& dom_353)).sublists.all
  (rootCheck dom_353 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_353 roots_353 goal_353 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_353

theorem low_353 : Lower dom_353 roots_353 goal_353 4 := S_353.noCircuit

def dom_356 : Nat := 0x333300000000
def goal_356 : Nat := 0x312100000000
def roots_356 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_356 : Lower dom_356 roots_356 goal_356 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000000000, 36, 44)] (by decide +kernel) (by decide +kernel) low_315

def dom_430 : Nat := 0xcc000000cc
def goal_430 : Nat := 0x8000000004
def roots_430 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_430
def pairsG : List (Nat × Nat) := [(38, 39), (7, 39), (35, 39), (3, 2), (34, 2), (6, 2), (6, 39), (34, 39), (3, 39), (35, 2), (7, 2), (38, 2)]
def r1sG : List Nat := [0x26, 0x7, 0x23, 0x3, 0x22, 0x6, 0x6, 0x22, 0x3, 0x23, 0x7, 0x26]
def r2sG : List Nat := [0x27, 0x27, 0x27, 0x2, 0x2, 0x2, 0x27, 0x27, 0x27, 0x2, 0x2, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x30303020202, 0x60606020202, 0x70707020202]
def goalM : Nat := goal_430 &&& dom_430
def NN : Nat → Nat
  | 3 => 13
  | 4 => 21
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1abef80a09de9337bdb93277371f53d1feffd3b1f402141195a9b6118bb708c188c820514fb00a214412af50c9162b80067b137
  | 4, 0 => 0xb1abef807da288f5700f25b06f410c54651bed75644dd419564e222a55e5cf1354ef55bc4d58e1323bfc6b922cbc59182bee3fbc2813e5081db55dc11c668b35195a9b61188c8205113286600373a10b01c8026b
  | 5, 0 => 0xb1abef8054ef55bc188c8205
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x45ea3aa8a6c510e2921c5a43a3d071310e0709c54437b14727a8e2f4998813
  | 4, 0 => 0x8bd47483d4148bd4248bd4647a88147a8c149c5e649c5ea48a9044ac54448bd6a4044c430454438bd4047ad4148b9444
  | 4, 1 => 0x45ea38a88348c1e648c1ea48bce64
  | 5, 0 => 0x45ea38bd464045443
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c0c0000000008c000000888c0000000088000000cc880000008888000000088800000000800000008044000000440c000000cc0c0000000c0c00000000080000000800000000cc0000000088
  | 1 => 0xcc000000c0cc00000088cc00000044cc00000008cc00000000c8000000c8
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc6380179e29476e70e30c2044028f17fe39c29430c56a50a
  | 1 => 0xef7f9faf5b9da95f6f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1c71c71c71c7fff1c71c71c71c7e38e38e38000000e38000
  | 1 => 0x1c71c7fff1c71c71c7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 22 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 0 = true)
def wireS (i : Nat) := if i < 22 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 22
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_430 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xaaaaaaaa, 31)], [(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_430 == dom_430) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_430 goalM u ys) : RunD dom_430 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_430 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_430.map (· &&& dom_430)).sublists.all
  (rootCheck dom_430 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_430 roots_430 goal_430 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_430

theorem low_430 : Lower dom_430 roots_430 goal_430 6 := S_430.noCircuit

def dom_453 : Nat := 0xcccc0000cccc
def goal_453 : Nat := 0x808000008004
def roots_453 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_453 : Lower dom_453 roots_453 goal_453 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc00, 2, 10)] (by decide +kernel) (by decide +kernel) low_430

def dom_456 : Nat := 0xcccc
def goal_456 : Nat := 0x8004
def roots_456 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_456
def pairsG : List (Nat × Nat) := [(11, 15), (7, 15), (14, 15), (3, 2), (10, 2), (6, 2), (3, 15), (10, 15), (6, 15), (11, 2), (7, 2), (14, 2)]
def r1sG : List Nat := [0xb, 0x7, 0xe, 0x3, 0xa, 0x6, 0x3, 0xa, 0x6, 0xb, 0x7, 0xe]
def r2sG : List Nat := [0xf, 0xf, 0xf, 0x2, 0x2, 0x2, 0xf, 0xf, 0xf, 0x2, 0x2, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x30303020202, 0x60606020202, 0x70707020202]
def goalM : Nat := goal_456 &&& dom_456
def NN : Nat → Nat
  | 3 => 11
  | 4 => 17
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbc55948ea7bef5495bbff3dd415e1f1c3fd92731386e54b32e9d11ea2a86d30525ad47811194142408a449bb
  | 4, 0 => 0xa8adc4d48af3685a702674144af54d0c44c403b33fd927312e9d11ea25ad4781252a32311fb310441e92d4f81d3b31b515a30a8f0f0fbf150e76fafd06fd7438061ff4ac
  | 5, 0 => 0x2e9d11ea25ad478115a30a8f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x4100e0c29c5643724467100dcc49b8e2373106e61cdc611b9863
  | 4, 0 => 0x731644730e34735844728e2401c403038e230398738b984462ce0471c8247b9874730e4471c41473167461ca04730e14
  | 4, 1 => 0x8b9874
  | 5, 0 => 0x38e23039873730e44
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc44cc00c8c8c0c0c0008c8c8c8888c8888888088800444440400c0c080800cc
  | 1 => 0xccc0cc88
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbb5a95f6fd268046db6db76b64b2492019b49242d924956a
  | 1 => 0xfb7edf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfff1c71c71c71c7fff1c71c71c71c71c7e38000e38000e38
  | 1 => 0x1c71c7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_456 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa, 7)], [(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_456 == dom_456) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_456 goalM u ys) : RunD dom_456 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_456 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_456.map (· &&& dom_456)).sublists.all
  (rootCheck dom_456 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_456 roots_456 goal_456 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_456

theorem low_456 : Lower dom_456 roots_456 goal_456 6 := S_456.noCircuit

def dom_571 : Nat := 0xf0f00000f0f0
def goal_571 : Nat := 0xb0a00000b000
def roots_571 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_571
def pairsG : List (Nat × Nat) := [(38, 39), (36, 37), (7, 39), (5, 13), (7, 15), (36, 44), (5, 37), (4, 12), (14, 15), (46, 47), (14, 12), (46, 44), (6, 39), (5, 39), (4, 37), (36, 45), (4, 13), (5, 45), (7, 47), (4, 44), (14, 47), (5, 15), (6, 15), (38, 47), (36, 39), (6, 12), (5, 12), (7, 13), (46, 39), (38, 44), (14, 13), (14, 44), (46, 45), (38, 37), (46, 15), (7, 37), (36, 12), (46, 12), (4, 15), (36, 47), (4, 45), (6, 47), (4, 39), (5, 47), (14, 39), (5, 44), (6, 13), (6, 44), (6, 37), (38, 45), (14, 45), (36, 13), (38, 15), (7, 45), (38, 12), (7, 12), (46, 13), (46, 37), (4, 47), (36, 15), (6, 45), (7, 44), (38, 13), (14, 37)]
def r1sG : List Nat := [0x26, 0x24, 0x7, 0x5, 0x7, 0x24, 0x5, 0x4, 0xe, 0x2e, 0xe, 0x2e, 0x6, 0x5, 0x4, 0x24, 0x4, 0x5, 0x7, 0x4, 0xe, 0x5, 0x6, 0x26, 0x24, 0x6, 0x5, 0x7, 0x2e, 0x26, 0xe, 0xe, 0x2e, 0x26, 0x2e, 0x7, 0x24, 0x2e, 0x4, 0x24, 0x4, 0x6, 0x4, 0x5, 0xe, 0x5, 0x6, 0x6, 0x6, 0x26, 0xe, 0x24, 0x26, 0x7, 0x26, 0x7, 0x2e, 0x2e, 0x4, 0x24, 0x6, 0x7, 0x26, 0xe]
def r2sG : List Nat := [0x27, 0x25, 0x27, 0xd, 0xf, 0x2c, 0x25, 0xc, 0xf, 0x2f, 0xc, 0x2c, 0x27, 0x27, 0x25, 0x2d, 0xd, 0x2d, 0x2f, 0x2c, 0x2f, 0xf, 0xf, 0x2f, 0x27, 0xc, 0xc, 0xd, 0x27, 0x2c, 0xd, 0x2c, 0x2d, 0x25, 0xf, 0x25, 0xc, 0xc, 0xf, 0x2f, 0x2d, 0x2f, 0x27, 0x2f, 0x27, 0x2c, 0xd, 0x2c, 0x25, 0x2d, 0x2d, 0xd, 0xf, 0x2d, 0xc, 0xc, 0xd, 0x25, 0x2f, 0xf, 0x2d, 0x2c, 0xd, 0x25]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x2e2e2e0c0c0c, 0x2e2e2e2c2c2c]
def goalM : Nat := goal_571 &&& dom_571
def NN : Nat → Nat
  | 3 => 2
  | 4 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb12fd4531d287e0
  | 4, 0 => 0xad5e7f8f2f188a330bdb5564
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xf994f984
  | 4, 0 => 0xfab4fa24fa34
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f000000000f0000000f000e0e00000e0e0c0c00000c0c0a0a00000a0a0505000005050303000003030101000001010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4b5a00b731808a2383041025d0100f00f3f7fa2ffef63f5df3f7d22ffad41f1520a028080c26205cdf5fd7f7f3d9dfa30c082dd0052be0ea0c0805d00109c0a2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb627bf8bb19efa677dfeebf5eeff8fb8df3f5fcf59f7f35f0c101ec411f43315df3f5fcf59f7f35f20c0a030a6080ca0f3efe13bee0bccea20c0a030a6080ca0
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_571 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_571 goalM u ys) : RunD dom_571 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_571 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_571.map (· &&& dom_571)).sublists.all
  (rootCheck dom_571 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_571 roots_571 goal_571 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_571

theorem low_571 : Lower dom_571 roots_571 goal_571 5 := S_571.noCircuit

def dom_593 : Nat := 0xff000000ff
def goal_593 : Nat := 0xa100000005
def roots_593 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_593 : Lower dom_593 roots_593 goal_593 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc, 32, 34)] (by decide +kernel) (by decide +kernel) low_430

def dom_598 : Nat := 0xff00000000
def goal_598 : Nat := 0xa100000000
def roots_598 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_598 : Lower dom_598 roots_598 goal_598 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_315

def dom_622 : Nat := 0xff00
def goal_622 : Nat := 0xb100
def roots_622 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_622
def pairsG : List (Nat × Nat) := [(11, 15), (14, 15), (9, 13), (14, 12), (9, 8), (10, 8), (9, 15), (10, 15), (14, 13), (10, 12), (11, 13), (9, 12), (14, 8), (11, 8), (10, 13), (11, 12)]
def r1sG : List Nat := [0xb, 0xe, 0x9, 0xe, 0x9, 0xa, 0x9, 0xa, 0xe, 0xa, 0xb, 0x9, 0xe, 0xb, 0xa, 0xb]
def r2sG : List Nat := [0xf, 0xf, 0xd, 0xc, 0x8, 0x8, 0xf, 0xf, 0xd, 0xc, 0xd, 0xc, 0x8, 0x8, 0xd, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0xa0a0a080808, 0xb0b0b080808]
def goalM : Nat := goal_622 &&& dom_622
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd8484119a5d5c79e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000cc00aa005500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x110af7abac5553aa
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf00c345c7ba38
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_622 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_622 goalM u ys) : RunD dom_622 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_622 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_622.map (· &&& dom_622)).sublists.all
  (rootCheck dom_622 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_622 roots_622 goal_622 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_622

theorem low_622 : Lower dom_622 roots_622 goal_622 4 := S_622.noCircuit

def dom_626 : Nat := 0xff0000000000
def goal_626 : Nat := 0xb10000000000
def roots_626 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_626
def pairsG : List (Nat × Nat) := [(43, 47), (46, 47), (41, 45), (41, 40), (46, 44), (42, 40), (42, 47), (41, 47), (43, 45), (41, 44), (46, 45), (42, 44), (46, 40), (43, 40), (42, 45), (43, 44)]
def r1sG : List Nat := [0x2b, 0x2e, 0x29, 0x29, 0x2e, 0x2a, 0x2a, 0x29, 0x2b, 0x29, 0x2e, 0x2a, 0x2e, 0x2b, 0x2a, 0x2b]
def r2sG : List Nat := [0x2f, 0x2f, 0x2d, 0x28, 0x2c, 0x28, 0x2f, 0x2f, 0x2d, 0x2c, 0x2d, 0x2c, 0x28, 0x28, 0x2d, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929282828, 0x2a2a2a282828, 0x2b2b2b282828]
def goalM : Nat := goal_626 &&& dom_626
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe64837d7047cc91f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000cc0000000000aa0000000000550000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1412fd73a38d5c72
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd700c345c7ba38
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_626 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_626 goalM u ys) : RunD dom_626 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_626 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_626.map (· &&& dom_626)).sublists.all
  (rootCheck dom_626 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_626 roots_626 goal_626 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_626

theorem low_626 : Lower dom_626 roots_626 goal_626 4 := S_626.noCircuit

def dom_627 : Nat := 0xff000000ff00
def goal_627 : Nat := 0xb1000000b100
def roots_627 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_627
def pairsG : List (Nat × Nat) := [(11, 15), (43, 47), (14, 15), (46, 47), (9, 13), (41, 45), (14, 12), (41, 40), (46, 44), (9, 8), (10, 8), (42, 40), (9, 45), (11, 47), (9, 15), (10, 15), (42, 47), (41, 47), (14, 47), (41, 13), (43, 45), (41, 44), (14, 13), (43, 15), (14, 44), (46, 45), (10, 12), (11, 13), (9, 12), (46, 15), (42, 44), (10, 40), (9, 40), (46, 12), (41, 8), (14, 8), (46, 40), (11, 8), (43, 40), (42, 8), (10, 47), (9, 47), (42, 45), (42, 15), (11, 45), (41, 15), (14, 45), (10, 13), (9, 44), (10, 44), (14, 40), (41, 12), (46, 13), (42, 12), (11, 40), (43, 13), (11, 12), (43, 44), (46, 8), (43, 8), (10, 45), (11, 44), (42, 13), (43, 12)]
def r1sG : List Nat := [0xb, 0x2b, 0xe, 0x2e, 0x9, 0x29, 0xe, 0x29, 0x2e, 0x9, 0xa, 0x2a, 0x9, 0xb, 0x9, 0xa, 0x2a, 0x29, 0xe, 0x29, 0x2b, 0x29, 0xe, 0x2b, 0xe, 0x2e, 0xa, 0xb, 0x9, 0x2e, 0x2a, 0xa, 0x9, 0x2e, 0x29, 0xe, 0x2e, 0xb, 0x2b, 0x2a, 0xa, 0x9, 0x2a, 0x2a, 0xb, 0x29, 0xe, 0xa, 0x9, 0xa, 0xe, 0x29, 0x2e, 0x2a, 0xb, 0x2b, 0xb, 0x2b, 0x2e, 0x2b, 0xa, 0xb, 0x2a, 0x2b]
def r2sG : List Nat := [0xf, 0x2f, 0xf, 0x2f, 0xd, 0x2d, 0xc, 0x28, 0x2c, 0x8, 0x8, 0x28, 0x2d, 0x2f, 0xf, 0xf, 0x2f, 0x2f, 0x2f, 0xd, 0x2d, 0x2c, 0xd, 0xf, 0x2c, 0x2d, 0xc, 0xd, 0xc, 0xf, 0x2c, 0x28, 0x28, 0xc, 0x8, 0x8, 0x28, 0x8, 0x28, 0x8, 0x2f, 0x2f, 0x2d, 0xf, 0x2d, 0xf, 0x2d, 0xd, 0x2c, 0x2c, 0x28, 0xc, 0xd, 0xc, 0x28, 0xd, 0xc, 0x2c, 0x8, 0x8, 0x2d, 0x2c, 0xd, 0xc]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xa0a0a080808, 0xb0b0b080808]
def goalM : Nat := goal_627 &&& dom_627
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x89672ecf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000f000cc000000cc00550000005500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x414401a2344014cfff6ddfaefd5ad4f5436cd9ae7458d4c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3bbff027ffff17f00002b002087e00faf6f00ffd5200fc0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 3, 0 => 0x8d423197
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_622 roots_622 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_627 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_622 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_627 goalM u ys) : RunD dom_627 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_627 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_627.map (· &&& dom_627)).sublists.all
  (rootCheck dom_627 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_627 roots_627 goal_627 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_627

theorem low_627 : Lower dom_627 roots_627 goal_627 4 := S_627.noCircuit

def dom_647 : Nat := 0xffff
def goal_647 : Nat := 0xb105
def roots_647 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_647 : Lower dom_647 roots_647 goal_647 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_456

def dom_648 : Nat := 0xffff
def goal_648 : Nat := 0xb105
def roots_648 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_648
def pairsG : List (Nat × Nat) := [(11, 15), (5, 13), (7, 15), (4, 12), (14, 15), (9, 13), (14, 12), (1, 0), (3, 2), (10, 2), (4, 0), (6, 2), (9, 8), (10, 8), (3, 15), (9, 15), (10, 15), (4, 13), (5, 15), (6, 15), (1, 13), (4, 2), (6, 12), (5, 12), (7, 13), (14, 13), (1, 2), (10, 12), (11, 13), (4, 8), (9, 12), (1, 8), (9, 0), (11, 2), (10, 0), (3, 0), (14, 8), (5, 0), (11, 8), (7, 2), (6, 0), (14, 2), (4, 15), (1, 15), (6, 13), (1, 12), (3, 13), (10, 13), (5, 8), (9, 2), (6, 8), (7, 12), (3, 8), (5, 2), (11, 12), (11, 0), (14, 0), (7, 0), (3, 12), (7, 8)]
def r1sG : List Nat := [0xb, 0x5, 0x7, 0x4, 0xe, 0x9, 0xe, 0x1, 0x3, 0xa, 0x4, 0x6, 0x9, 0xa, 0x3, 0x9, 0xa, 0x4, 0x5, 0x6, 0x1, 0x4, 0x6, 0x5, 0x7, 0xe, 0x1, 0xa, 0xb, 0x4, 0x9, 0x1, 0x9, 0xb, 0xa, 0x3, 0xe, 0x5, 0xb, 0x7, 0x6, 0xe, 0x4, 0x1, 0x6, 0x1, 0x3, 0xa, 0x5, 0x9, 0x6, 0x7, 0x3, 0x5, 0xb, 0xb, 0xe, 0x7, 0x3, 0x7]
def r2sG : List Nat := [0xf, 0xd, 0xf, 0xc, 0xf, 0xd, 0xc, 0x0, 0x2, 0x2, 0x0, 0x2, 0x8, 0x8, 0xf, 0xf, 0xf, 0xd, 0xf, 0xf, 0xd, 0x2, 0xc, 0xc, 0xd, 0xd, 0x2, 0xc, 0xd, 0x8, 0xc, 0x8, 0x0, 0x2, 0x0, 0x0, 0x8, 0x0, 0x8, 0x2, 0x0, 0x2, 0xf, 0xf, 0xd, 0xc, 0xd, 0xd, 0x8, 0x2, 0x8, 0xc, 0x8, 0x2, 0xc, 0x0, 0x0, 0x0, 0xc, 0x8]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x40404000000]
def goalM : Nat := goal_648 &&& dom_648
def NN : Nat → Nat
  | 3 => 5
  | 4 => 175
  | 5 => 325
  | 6 => 67
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd6e0e85d667e42625c6ed26a5b2c2afe53fcd516
  | 4, 0 => 0x50c76633503f838d4d6ebcb54c9ae7ba4c46879e4a4a6cd1481a804a47bda13346a81e1444450ccf443ee5f84094041e408b00d04072bfdc3bf4bb253bcce8a43b5606b039a543fb38f2032a3587815533d1ab9f33c8b3f83334513e32c034de32a7f3ea3224d9f430d0624b304e67992ebbdd6f2e86c6662e5586132dcea06f254ed7882537e9ac2374167c215c6fac20e99126200ce9f61ce7b0e61a78673218d545a718bd04b318a50f1d18a11137180ef8c71665f14c153a8d48149e472c13b0b370139358151384b792137b172111df3b2410cc112d109d1eae0f18e0260c9d4d920bc2363b094ac5110933d83a08899fec04b0da66032aefa502a428f8
  | 4, 1 => 0xb7b6e277b79ea183b77f93dfb6ce6a1bb5c9be29b2f56bd5b2467a23b1d0a16eb13c3eb4b0afe160b02cc76aad5930e6ac99167baa51d247aa07649ca7483d2aa579c5fca36cc32aa356c4fea35482369c7079bc97329fd296c4f229969dae46931c164492cb0be4929531389110f2b090ef72d48cfcf3618bad8542874cbb698565895f8523022f849c3b8282b8c7dc812b4d267cf38c0b7c2385af7c1de2b37c10f9677965786177843cb67677fe1c74f44e2772ddfda771750b006dbbb0c2695e02e764ed5021646f9f7163b3c897602aca885f0da0165d6cb7575c7912b75ba31e4159ed488b58b6f494581edff354ab5af9543144285278079b511d79dc
  | 4, 2 => 0xff5ad46fff333a9cfede21a1fca393b9fa2b7325fa25d029f888519af87010a6f76d65d7f627d8aff540e0baf40f0246f36d1d8af3466408f32e2314f1169903eccbe872ebc717a5ebc28ce3eb561571e6fda39fe6e562abe1a37519e0fa140cdee6468fdd158d8cdce0ef80dcc7b412d9ab0bb7d8ad24a6d7f53601d4701a25d2ee71dcd2d4c46cd239319ed2379617cf256752c9b5b3bdc8cb6e3fc63d1f59c6226dc0c061339cbe9bf194be7aad52bdb89c89bc92b942baea15b4
  | 5, 0 => 0x33124aeb32a1e34d31ede97c31b0cbf930f141e52fee52ea2ddb7e3d2db43a5a2c0d77972bff772627e77ce527d4d89626bd89942667211125d249c3244a8989227dbd7021f7ae3621d362ef217f088f2064edb9200ce9f61f26a9f51dda244b1dd4e1771d61e7081d1e79f71c3d1afd1885c88618811322180ef8c71584bd8a15153a6f14b943d8147a708d13e45a37137b172113491d6912cf5faf1240cef01113ee6d104c0ab90ff45a940f2b937e0ea417f70e072fd70e045dea0da597cc0da360560d936ac00d8e8a300d8061020a4fe6b309e9a5ec08faa88a08ec7f5c07d4778a07cd2bc106b2f35704b7c474033037d802575dbe01864b5e00c8c579
  | 5, 1 => 0x6914015c63a460d763645a2761f6a2a261a811c060cc3fd15d62e4805bb6ebd35a5923cc5a0ffe1c59cbb28459715819595737a959359c2e58ec3e79589eeb70566130af5591396654ab5af954aac3e2549282ee51c3c2155194499b50a4bc00503b46f74f73dbc84f405e734e08d75d4cc852984c5a6ba44bdb8c4a4ba0b3c1492b5f3c48c6e9cb47c66d74465ec62f4656f3bd45de67db4580d9ba43afa28f41cbfc9c415b1db33d498cde3d44d2403c9052103c8a0f0a3b52168c3a6ec1813a6b0e4a3a579f7039c2c82239aef5013996b40d37b0356237750329366e3bcf364422f135a8e623359805c234920369346d076f3454c67b3385ce1e33172854
  | 5, 2 => 0x8d8aaf7c8d3380f48cc2f22d8cac056d8caa7f8c8be1b8768bab4dcc8b6f7f4b8b1706c98b0afc088af2bb148a7badf98a44af288a41ab62899858ee8857d429882d25178730355285a3a1ae84bae0cd83f946e683b14e3483969edc837e5de882dda3b98243ba338138254e7f40fafc7eb759547e7030457dfbeebf7dafd88d7d5b7e2d7d10fe8f7bfbdc607b9446997b27d25978ba012d77f8e71f7794df3676eecddb75e72101753e76927526359e74316b0f7421342673de4026733fb6f37331514172bf589f71f705b27113d80270f1b00d6fc0cfd56f6823c06f281b526e3c52326d2290066d0ff9506b7cc8e56abe07fb69ecbcfc6981b7c5696affce
  | 5, 3 => 0xbee01c65bed09e1bbeb574a2be2f6c48bd4a2916bcf18fc4bc4e75c0b9a847ecb8aae01db872fbc0b79ea183b5abb4d8b57cf09fb50a5d75b499f5d7b4665a5ab3e5fc06b1a3c7e0afd390c7afcd4d4cafb0b5b7ae734d91ad1009beaad65a35aa91a335aa847761aa7e345ba9df8f6fa8f549f1a8a0a32ba85f339ba7edc7a9a7ca5c4da77d295fa5063298a4a382eda475cffaa204fc80a123ff53a11ebc7f9d9fb61e9bdcceed9a070b519943d6a695dc6cc1958b6a9f957329ab94dfb32d94c51dbf938cab00931d27e5930c00f792ab070792441d439224862791510adf906e79079048bc668fff42618f869cba8f4085328f1850b88eedac9e8e95601c
  | 5, 4 => 0xfbe528d1fa13df8bf9c72387f8ff2159f8e6e065f6214a68f4c822def32e2314f1b8e25ff1202ddcf0c74615f07df606f03464bcef038484eef99d83eda98a87ed74db6fed334971ec8d96f3ebf3b4d1eb631258eb4fa37eeb2e0803e95db3ece8adb47de89f8b4fe7f4aa72e613f8f2e59c7361e3eeb52ce3a0244ae2455c04e1d26577e014b20cded42d47ddc1592eddac8e70dbc3c50ed8611142d8594339d7894bf0d77b5c44d75f251fd6a36d83d438ddf8d3bbd49fd29a7064d14074b5d0a4c611d03ef41fcf9c3711cec06522ceaca976cdd39ed4cce4401bcc637a1fcb2371c6ca21b6c3c9be7ffec9bc1011c9510cb2c353303dbfa22212bf88c877
  | 5, 5 => 0xff9a3aeafedf3ff0fe87832afdf3eeeafc03dc35
  | 6, 0 => 0xe5ca2654dfc4169cdb2daeb8d768dc6ad5ebc126cde0f0c1cabefc55c97e7790c856d8b9c5e18434c36a5d9abe822194b70dc468b66519f9b64cd905b4665a5ab1482861aa91a335a9d7c295a8b59c1ea48afd8ea31d4609a0030b709e8987e79e352d879a7ddb1094c51dbf91cb5f67909a7f2f8d022fb18a44af288a3685fa82ba89f27fb617637b9564e872d76f606d341afe6d261a8d67e42cfb5e888a6f5b0c1a8a59359c2e4ea704694b768a1a47d996be4000f08b365e6ce43454c67b2e59ecd82c89b5bf2c7646e529c62eb6273a9c59251558931e9b1bc61885c88616bd304914c664a1129291b90fd34cdd0efa423b0df730c10c3cc1b200af6bde
  | 6, 1 => 0xfef9df2bf4797094f0d7591e
  | 7, 0 => 0xe9dc3f85d5ebc126cb5d296157e3d3b040208292
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x15a69739110d9c25298eb482a72e12a3
  | 4, 0 => 0xb35a5b04972211f4967c90449721c1f4b31548a4972a1294a0f8f844967cc844b32e29f4b339c1f4b72df1f4ad21c214b32d9054b2f94874b32e31f4967cc044
  | 4, 1 => 0xb2f148a496e0f834b35992e4ad21c1f4b35990a4b32de1f497095a94972221f4910948a490e148a496ecf844b32cf9047c7c5044b31d60a4967ca844ad21f1c4
  | 4, 2 => 0xb35a5954a92e22949721d9f49720f9549720f924b2e548a49b2d4974a92e1294a92dc294b341c294ad2cb8447c98f844b32d81f4b32dc9f4b35a5b14b338f954
  | 4, 3 => 0xb1221294b32cf994971548447e7c5044b32d99f4b32db1f4b341b29490e0f9b4b32e21b4b32cf8d48ea53044b31148a4970948b496e148b4b2c8f8a4971d5044
  | 4, 4 => 0xb2f901f4b4e0f8a4b338f974b52e1294b25c5054b2ed48a4b32df274ad2d9044b2a4a8a4b2a490a4b35a7974a92dda94b32cf924b3414954af21c1f4525c5044
  | 4, 5 => 0xb31d4a64b32e329496a4c044b2f8f8749721e294b32e3aa4971148449b2df294b32df1d4b34148f496c8f844707c5044b32d48c4b32e1a94b2f931f497222a94
  | 4, 6 => 0xad21c284ad221294b2f0f8a4ad21c2949722229496a4a84490e0f8a496e14a34b32e3ac4b32cf964a0f9484496a4c844b2a470a4b32e21c4b32cf8e4b35a4174
  | 4, 7 => 0xb308f8a4b2e0f8a497214954b356597497214924b35a43247ca53044b2e4f8a49b2cf974a92dc1f4b341c1f4b339f1f4ad21c224ad2222948e7c504497094834
  | 4, 8 => 0xaf21c294ab2e1294bf2d48e4b340f954b32d49943e5c504490e149b4ad21da94b32d48d4b341b1f4b72cf974b310f8a496e0f8b43e3c5044b32cf9149721da94
  | 4, 9 => 0xad21c254972148e4a32dc29497094814b2f94a04b50948a4b4e148a4b52dc1f4b32de9f496f0f844b2ecf8a4b32cb854a721c294b27ca8a4b35a5af4b27c90a4
  | 4, 10 => 0xb2f8e8a49721e1f4bf0948a4b32dd1f49710f8449b2df1f484a4504470a45044b340f8f4b30d48a4b358b8a4af21f1f4b2f94a649708f84496e0f844
  | 5, 0 => 0xb341f2938b665be3e4d6cbe3e2822be5288504596f949b08b665be5a7d6ccb90e0facb90e14a25b35a5b252b665be529165be525c22cb8ead4845b9665a92eb665c17c7d6cd696e0fad996f8f815
  | 5, 1 => 0xb2f949c14b665c752056fd996ecfadfb2f8f8a5012e4383e965f29141570d996e0fad996a4e155b3425be3ea02c9f2e292d598ea452d97cb548a5b32df2934b665be3e156ccb8ea40280b32d48e4
  | 5, 2 => 0x992df1f08b665c752156cb8527c52d98ea45045b32df1f28a02ccb787d2cbe3e284ad9971d6a95b32df2912b4e5be52116ccb70d0fad9971cf845b32df1f14b66b4b4a3d403e3e2822619721f295
  | 5, 3 => 0xb33e59f2eb66bcb707d6ccb7cacfad696f92845b3625c252b6659f1e116cc87c7c52d996f94a3596f9c1f08a023a914112ccb707cdadfb31d48a5012e39f08966b3e3e296ccb94f8fad996e0f975
  | 5, 4 => 0xb35a43e52b66b4752296ccb951d4a80b30948a40165c2914986cbe3e296ccb52707acc971d4845bf6659f1eb665a91e156ccb7ca432deb2f948a501665c23e802ccb707d25bf527c22d98ea45095
  | 5, 5 => 0xb2f8f9714b66b4b3e3d6cd496f8fae1b32e39f5b32cf972ab665c756a5715996f8fad9ad21f225b3223a914b6659f2e1165be3e1012d99725f295b35a43e50b665c88e7d40599710fa00967c7844
  | 5, 6 => 0x16659f2a9665be3e2d4059967c925997121295b32e23852a02cd07c7d2ccb525c52cb7ca4e045b32e41f1eb7e5be3e116ccb70d4fad9aca478a5b2f8f9b14b2e43e707d404b3e5c2261b31d48a5
  | 5, 7 => 0xb2a4f8f14b6664b7c7d6fcb8ea422d696f8f845b32e41f2eb6643e526d65b8527c22d9a92e3a95b32df293cb86ccb3e3d405996ecfa62b32e3a9596f948a08a02cbe3e292ccb7cf0faddb32df1f5
  | 5, 8 => 0xb3565be44b2df2b52114059ad2cba5fb32e12959721f2938b7e5c87c7d6cd496a47ad9967cd8f5b32dc1f38b8accb523d70d997154ae1b32cf975b32e12908b66acb7ca56ccb8ea45acb90f8f845
  | 5, 9 => 0x97223a908b65f1f14216ccf96f8fa80bf2e129496f8f8406b6accb7c7d6fd997114ad9992e3a95b32dc1f14b5a5c75211404b84a4220096e14844b32e23e3eb65f353e296cd390f94ae196f8f845
  | 5, 10 => 0xb35a43e4ab865c752116cd696e142cb7c7cb845b2f9ba914b7e5c88ea56cd697094ad9ad2dc295b3465be52af949f14116e59967cbae0b32df1f5b32df373eb665be3e096d597ca452cb90e149f5
  | 5, 11 => 0xb32df1f24b65f2d3e296cd696e112d996f8f9a5b5665c752b665be5aa56cd07c7ce2d9a52df295b2f94a414b665c884a56ccb90e14ad9ad2e2295b32df1f08b665bc527d6b4b523c22cb7c7cd845
  | 5, 12 => 0x12df1f089865c87c7d6cbe3e7052d9a12df295b32df3b3ea02ca92e292ccb7ca02ad97c7c5055bd2e43e52b6659f38556ccb7ca42ad97ca45045b32df1f2ab2e3a9080d6fd496f94a80b32e2a94
  | 5, 13 => 0xb32e53e52b865c88ea56ccb84a472cb527c7845992df2908a02ccb78a52cc75aa452d97ca450950166b4b649665be3e25403e5228225996f91055bf65f2914a025c884a5004b90e14a61b32e1295
  | 5, 14 => 0xb32df2b52b66b3e44296cc87ca452d9971d489596f9a9f08b66b4b7c6d6cb8528852d9ad2df175b32e43e3eb66b3e50296ccb8e7c52d996e149b5b35a5bb52b665b23e5d6cd67ca452d996d4f975
  | 5, 15 => 0xb32d49f24b665bf3e116ccb7cd0fad9967c78a501665c4529669cb70a56ccb7c7c1ae1b2f948a501665b23e966b487c7d4059707c5259ad29f295b32cf9c1eb667cb525d6cd796e14ae1b32df1f5
  | 5, 16 => 0xb32e14052b665c7520d6ccb3e5c52d97ca4d8a596f8f9c08a025a92e112cd696a07ad9ad223a95b2f949714b72ccb7c7d6cd496f94ae1b321f1f5012df9f089665a92e1165be3e100acb7cdd4845
  | 5, 17 => 0xb34df2914b66b48523d6cc87c7cdad996f92855c36644752a02ccb76a52ccb7c7cf280b32d4954b32df2916b6659f2e5165be3e282280b32d4924b35e5be3ea02cd07ca52ccb88e0fad9ad2dc255
  | 5, 18 => 0xc3665a92eb5a5be441165be528c22d996e0f9259721f2908b2e3a9141140598e7c5259ad2dc215b32dc1f08b2dc2944116cd596f8fad696f94045b3325be52b5a5be52116ccb90a4badfb32df1c5
  | 5, 19 => 0xb3565c752b665be3e016ccb7c7c42d9970948a5b32dc2914b66b3e4a296cd696f8e28096e0f844bf2e43e52b665a9363d65be567c22d97ce0f8a5b32dc2938b7eccb707d65c87c7ce2d996e0f955
  | 5, 20 => 0x5fad21f2950164f8f14986ccb787d6ccf96f94adab2f8f8a5
  | 6, 0 => 0x166b4b7c8940599721f29501665c75229405996e14a250166b4b7ca14059ad2df295c3665be527d805996f8f8a500025be52112ccb90f949f6017eccb7ca5405996f8f9c50002ccb525d2ccb7ca510a601665be5211405996f9ba95
  | 6, 1 => 0xb32df293e29accb7ca510460002ccb3e3d0059ad2df25501665be707d4000b31d48a40002ccb8e7d0059a72df295b32df35527d8000b2f8f8a40165f294429405996f949b501665be525d6cd696f9aa960186ccb7ca54000b32dc1f4
  | 6, 2 => 0x17accb7ca540599721f1f5c3665be52898000971d4844017eccb8ea54059ad2df1f5b32e43e5289805996e149f501665c75211405996f948a500025be3e11005996f949c5017eccb7c7d4000b32cf97401665be3e11404b7ca51045
  | 6, 3 => 0x1665a93e3d6fd9ad2df2960002cbe52292ccb7ce149f60002ccb7c7d2cd696f9ba960166b4b523d405996f8f9b50186ccb8ea5405996f8f9750165f293e29405997223a950166b4b8ea54000b32e12940002ccb70a50061b32df1f5
  | 6, 4 => 0x4b7ca4f845b32df293e11805996f9a9f5
  | 7, 0 => 0xb32e3a9401665be3e9665be5289405996f94a5996f949f5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x333311ff1155111f0fff0f0f0f000c0c0a0f0707050500ff00f000cc0055000f
  | 1 => 0x55555550550555005050500044ff445544444440440040403f3f33ff3377333f
  | 2 => 0xb3b3b0b0afafafaaaaffaafaaaaaaa00a5a5a0f0a0a08f8f88ff888888005f0f
  | 3 => 0xccffccccccc8ccc0cc88cc40cc0ccc00c8c8c4c0c0c0c000bbffbbbbbb33bb00
  | 4 => 0xf4f4f4f0f400f0fff0f0f0a0f080f000eeeeeeeaeee0eeaaee0eee00eaeae000
  | 5 => 0xffaaff88ff50ff44ff40ff0fff00fef0fcf0fafafaaafa00f8f8f888f800f5f0
  | 6 => 0xfffafff0ffc0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x232c21e4b694aae3d7da8a5fe4d8e0041500206a0c084106c08a4324588efffdeffdffffaf4d2e84fdc11f3a10c280475801b2214d0c04e180163014d2684bd410d1a1002a805cc11b2a0000800408012200e3d7da8a5fe4d8ea2d15a021ee0c0ee1c5188014849040041500206a0c08410680884104180
  | 1 => 0x10497142a6b2e5810497142a6b2e5810082140a01225010082140a0122501041710226a0c58100021002000050f3dffbcafff6fde10497142a6b2e5810493140a492a5010493140a492a5010082140a0122501041310024808504f3ec6ffcb7f7abe3f7da9e5feddae0273d21e4fe9caa4336c29e4b6d5aa
  | 2 => 0xa2b2ca1e5b694aea2904a021a6040eefbe8efdd95f3a7efbe8efdd95f3a7eff7debf5feddafeff7debf5feddafefb68ebd594d1a70c2004350009021a2980a409852206a2d15a021ee0c0ea2900a001840006edae8cfdd11f3a5efd7deab5fe4d8fed840ca110041050c00042100000015d2ea5fde11f3f1
  | 3 => 0xffdfffebfff6fdffdcd3de1b496b55fdcd3de1b496b55bcc93d61b492a55fd8c2de1b0163551c493561a492a515d0c25e1a0163511c082561a012251fdc53da13484955b0c93940b492a54b0c139003480854100021002000050eff7debf5feddafefb6cebf5b6d5af0e32c63f4b694ab0c2004350009021
  | 4 => 0xb2d97b42bef2e5eb2d97b42bef2e5e10082140a012250f3d7fb8a7fe4ddeb2d17b023ee0c5eb2902b003840056b08029003000054100021002000050ffffbffdfddfbf7ffffbffdfddfbf7bef93f75bcdba77ffbeaffdf95f3f75d2ea5fde11f3f11c282575a01b271fff7bfbd7dcd9f7100021002000050
  | 5 => 0xffbeaffdf95f3f7fdac2df5b01f3751c697577a6bbe791c693575a49ba711c693575a49ba715d2ea5fde11f3f11c282575a01b271bef97f77befbe7fbed97f63bef2e5ffff7ffbf7feddffffb6afbd794d1f71c2025352009071ffd57fa33ee4d5ffd842da130041551c0025212000051b2d97b42bef2e5e
  | 6 => 0xfffffffffffffffbef97f77befbe7fbce93d75b49ba75
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfddf17dfbd234eafff23ffece03fc8fff23ffece03fc8fff23ffece03fc8bb703ffa4203f80bb703ffa4203f808150050a0003000022028204200b003a203af04200f80bb703ffa4203f80bb703ffa4203f803a203af04200f80000000000000000022028204200b003a203af04200f803a203af04200f80
  | 1 => 0xfff23ffece03fc8c5d2050e8c03048fff23ffece03fc8c5d2050e8c03048448200048c00048448200048c000483a203af04200f803a203af04200f80022028204200b00000000000000000000000000000000000000000000000ffff3fffff23feaffff3fffff23feaffff3fffff23feaffff3fffff23fea
  | 2 => 0xfddfd7dfbdff4ff448fc005bdfc07fbb7dfffb73fffb7815dc50b31ff0373a2dfaf173fcfb7000dc00131fc037000dc00131fc037000dc00131fc037bb7dfffb73fffb7000dc00131fc037000dc00131fc037bb70fffa42dff953a20faf042dcf950000c00000dc0150000c00000dc015fff23ffece03fc8
  | 3 => 0x3a20faf042dcf950220e82042dcb150000c00000dc0150000c00000dc0150000c00000dc0150000c00000dc0150220e82042dcb150000c00000dc0150000c00000dc0150000c00000dc0150000c00000dc0150000c00000dc015ffffffffffffffffddfd7dfbdff4fffddfd7dfbdff4ffc5dfc50fbdff07f
  | 4 => 0x46afe825fffcb7f448fc005bdfc07f448fc005bdfc07f7eaffaf5fffcfff448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f022de82173fcb37000dc00131fc037000dc00131fc037000dc00131fc037022de82173fcb37000dc00131fc037000dc00131fc037000dc00131fc037
  | 5 => 0xc5dfc50fbdff07fc5dfc50fbdff07fc5dfc50fbdff07fc7ffed2fffffb7fc5dfc50fbdff07ffffffffffffffffc5dfc50fbdff07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07f448fc005bdfc07fc5dfc50fbdff07f
  | 6 => 0xc5dfc50fbdff07fc5dfc50fbdff07fc5dfc50fbdff07f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2440800081000001841000061020001840000051040001440800041040000841000021020000840000000040000000c0000002000000040000000
  | 1 => 0x2014810008d10400230410004d10400130410004910400124408004910000120410004810200038410000d10400028410000a102000284000009104
  | 2 => 0x11018810384c2040e014810284c2040a03881028062040a01880828052040a008810280220206038810180220205010808084c204020388100806204
  | 3 => 0x34006204d0014812304c20451038811408d20450034811400220412130810444c204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 99 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 99 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 99 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 99 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 99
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
  | 4 => 159
  | 5 => 449
  | 6 => 81
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x65b4407464829ab7639b87a360de59195de2e7ad59cbb28459359c2e592c487257e3d3b0567f64c0566130af51de3fac51c3c2154c60e4af4bdb8c4a4bd40d6f4b491f3c49ae2625430b2ab83fb0af133e8acbcc3c883abc3ba319bb3b52168c3aa2f2a73a6ec1813996b40d37d76fd4354d15d7347a8af3346d076f3454c67b34170e153382543b336b5f0c2e769dc02e388b122bff77262ba981242a67c54927a150a82741e8ab258f2ffb228d946f216499cb215ef6351cbc44461c6d82d418ed986e16bd3049166ac08914c31e6e1267d4cd12088951104c0ab90fb99dab0efa423b0dffb9c70c6a2bb60b0c3fe30a77b01908da30a004590b760321e184
  | 4, 1 => 0xcc7ef465cc427f5bc9825a0bc9510cb2c757f86abfe5d3d7bf6f6cdcbdeccdafbd9b2c45bd4a2916bc66d40bbb214adcb9b1ebfbb7452861b66519f9b64cd905b5df5d4ab1734c82b06998abafc6b2f9aec2bab6ac407888aaeb2bb0aa7e7cf2a8d90b03a8b59c1ea7874285a72ffc36a5a93e1ea204fc80a09581e59e65955e9d9fb61e9a9d21a79a9923c19a070b51957cca1c957329ab94c51dbf949a56d792441d438f1df9c58dc18b218d022fb18c6fc2a3898b981984bf5ddc849e997c84526b0a80d7527a7daede237d0d54897d05645f7b9564e87b9446997a4fdbb978d501bd753db17c7526359e71f705b26d261a8d69c4884969a69f7267e42cfb
  | 4, 2 => 0xfedf3ff0febf14ddfc47ee43f99c340ff97c4f40f70600b1f2e71c2ff25bb0d4ea82ddbde7e3428ee7ae8ce8e67aad41e4688c94e1e022f6e12cc2b5dd3a1466dbc3c50edb2daeb8db245afcd8594339d6a36d83d5ebc126d5441d22d445e232d3bbd49fd33589b8d1311d67ce9464a4ce92fa44ce3e9a28cdd39ed4
  | 5, 0 => 0x22bf1f2b22bb940822a6de372292eb0421c1dfcc210193d9206e8a7f2029a1ec1fbf643c1dbc04741c2ef1cf1bc246b11ba4fc751b65715719fef1be197d016018ab9c71184c486e16bd30491647dc1d162f0a7b157e5231152448d8150fa15014b7d57f14a3199112e24be612ddbec0129291b91253030c11b62635113897bc112c74670fd34cdd0fb12db60efa423b0eaef1280d5d28aa0c3cc1b20beded900a77b019099db7a108a5d330089226f508523463083e7370077a3da107006be506acafb504cfdb35048b11910486b5590468ddeb045bca0f04322e31041beb9d0418284002af302c02920bba02504ae602306135011f22f100af6bde006842cf
  | 5, 1 => 0x466c06f1462f981e461f968f457faedd450a779f441d35fb43e1b5f44357049c43499b1243409436419a349c40c8b0a540be6a5940b5523040ad872c40277ed240208292401636ea3fb73a8e3e46884a3e0620b13c1ec7e63aa2f2a738dcb515385680db37d76fd437be94733770bdeb365e6ce4352819bf3515b1de34b2cbc633afe29b33acd144338c3d2131a8c84130c37ec7302ba76a2fe029bc2fb2c5102f5015d72f0518c52e59ecd82d57013d2cd4be022c89b5bf2c7646e52b82f5842a98b5b52a85312729e5da3328229c2a2817afd327a150a8273a9c592646e1f12635a6cc25f17305258f2ffb251cf2c625155893240d5c8623c3cb3c22dfa189
  | 5, 2 => 0x6e5bf2326e43b13e6debc75b6d341afe6d3211726d261a8d6cd03edc6b8b27f66aa5c7076a56f2e569c67396682a70c5680fa05567149cd066c95787641cc58e62e8833362e6f66462a3db3d61952de6613ac21d60ac745760632af75f9cde175f89076c5f1871335e888a6f5de2e7ad5dd717335d9ccfd35c93b5d45c421f9d5b76e3655a33b49459736ece596d207457e3d3b057d9f00957870b805778ac6f572f365056f1cc23564aec3f5562c96f5310f0d052bd900a4f3d1abf4ea704694de2849d4da3f54a4cbbf5f84cb304c84c19c94d4bb4229b4b768a1a4b491f3c4af90b4c4ad248b84a713ec24a1cc33447d996be47b0edba4787b3ea47711736
  | 5, 3 => 0x8f0928048e7fb8fb8daaf1fe8d022fb18c6fc2a38b6516208af4ae978a8a397f8a4a46ed8a3685fa89f5db068972502b896d0582884286598821e96e87a5a5178661ca498660f0758653dc998508595b8469dd1f844f7048842873bf83fca33a8389feb68317357b82cfc4f382c0d803827397ec81e50dc08165e3cb80d7527a8099f9308094e61b807f95b47f27ef8d7cc8a4327c28ae637c2509c97c0bf2157bbf36117b9564e87b54476d7a80cc25792bcdf278fe133b78d70b2277611f0376ecaf907643c72974fb180e74b8c76874ac71857382472a734e1604730c1ee672d76f6072cf6ba87276089070fb970e702184fa6fa19d116f9d41276f6a3fe3
  | 5, 4 => 0xb1e66574b1b7d011b1526d99b130afebafb47049af4a0355aeccd08cae3394e0ae058a21ad9d684aad0d063bab41c628a98ae2faa8b59c1ea87c95aaa8277650a7ce1c2ca75d0196a7507d81a6b04154a6590fa0a6429c13a6056f10a5ffd896a586d7f8a48afd8ea3b9f256a31d4609a25d0043a221b476a1cbb8b2a1b776c6a0aecbad9f168c819ea1c8db9e8987e79e7677f59e352d879dba593b9d42aabf9cea808f9b9623769a7ddb109a5f2f8c99ace9eb9733d86296c23c3096b389e79680fce096728317966850eb94c77239944b15969436f7f1942bc06f932c364e932486f192a7d7b391cb5f6790f24b0090a703b2909a7f2f8fc3f1678f9870de
  | 5, 5 => 0xd58ef8f6d4b5a294d452d9b5d403909ad2335981d218ee67d16bee52cfda9727ceb40882ce527e2eccaef1dfcb5d2961cabefc55c9a90044c99e300ac97e7790c979b0c3c96929c0c856d8b9c84f0647c778ec44c71fae9bc7028a29c6f11a74c6e9bb68c5e18434c5d9c87ec5d8c699c58fa160c54f1726c4f69bafc36a5d9ac365a836c34bb216c1ddc109c1c09c97c1518888c0fd849ac095f21bc0618dc9bff95eb0bf419f68bec274edbe822194be16da70bdbf2804bc66d40bbba05be3bb981a9bbb1fa037ba23f60fb9b6a6fdb947afb6b933082eb83c357bb76a6a90b70dc468b6f9bda3b6aade50b64cd905b6104db6b578ab61b4936008b474b96b
  | 5, 6 => 0xff44c7c7ff2c86d3ff091119fef9df2bfec0b6bcfd8d7772fd8b0489fd1fe4e3fc47ee43fbf10f5afab213b7f736f11df70600b1f61946b0f546288ef537c97df4e0ef08f450a82bf2893f34f2791100f24d145bf18a34a0f13d2628f0d7591ef080f644ef2c2d88ee8c21a9ee628d30ed833a80ed722d59ec4b9eb4eb39fee8ead984e6ead82c52ea07b2dfe9dc3f85e85ee05be7ef6a1ae6d147b9e67c988ee67aad41e6325e3be5ca2654e4df08eee37f7c7fe3715eb0e194f0a1e0b404d9e0a3c4fbe09f703edf9d1b5cdd6ef5efdc9077e5dc2bc71edc0810a6dbfa3eaadba4bd49db2daeb8dae45103da9ba34ada96fdfad9d20293d9801fbfd5ebc126
  | 5, 7 => 0xffe91854
  | 6, 0 => 0xcd1d449fcb5d2961c96929c0c7886db0c43dd8e2c1c09c97b474b96bb399d843ac7a87c4a9e621a6a1d317bea0c3817e9b7140d1988eae449634e9b9916f5dc58f0928048de2995f860be76a8508595b8354019a813cda517a79c1967a080e4978fe133b749957c872cf6ba87106cd2362e8833362a5833961952de65d55953657e3d3b0563644b749d1dcc8496516d743d5d39343b8af214245c658402082923d17b2c13b01c36137b72e933770bdeb366ccbf533b338fc33afe29b301645a02ec6b2c92c00284d2bf55e0327f7eb2024c17e1222bb94081ea97ad71dbc047411013a8e0fdaabe90d5207750af842ea07006be504a242ce039e50d801200217
  | 6, 1 => 0xfd8d7772facf409bf93de970f8175acbf736f11defed18ebef3d1ac7ef2c2d88e9dc3f85e648c159e4e095bddf9d1b5cdd0c30ccd50e8397d431f0c8d218ee67d201e020
  | 7, 0 => 0x22bb9408
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6260c300e9c610b38b602440d4206905118ebe6b1200b1a29860260a900208e18019145839508130e2ccc8604e198440
  | 4, 1 => 0x4810a618b38c0b0969000ddb9802c118630092de031b401824306b4b68402c2932d4508e1aa0180a03e4386b80a2949f
  | 4, 2 => 0x2418c3921a49916264a608b1b34c23b11d2498001029051
  | 5, 0 => 0x38a38044048618048000000218054900145100f2c650b0012c00c090254018b00591101a0800cc380256192486991252
  | 5, 1 => 0x3c900090098638f0d248258c1d208318608301290278300508f1523984800182522dd30004004000200600e18b424005
  | 5, 2 => 0x38e04618c0060ce30b1863000248dc1915a638124004045900005910609900f00b3c638c45644c0c301224b0811802c6
  | 5, 3 => 0x3800860053120000123cb44e0062c948619118301218c9800c018938330600b0021822510c91829810173030c118e
  | 5, 4 => 0x48648000c2d848060b01218038900024130038f44004200238138e99200200b4c00060061830432c00112c9011300180
  | 5, 5 => 0x1820095860d14562c82400c01826410cc3000064802c204b14018639838c45249618648b30624c0003c024c15b446006
  | 5, 6 => 0x18631108d0033120c018c48300c48200624625b44218e38648008a38544c48b18c08648018c1800006520136510c62c7
  | 5, 7 => 0x2
  | 6, 0 => 0x2080006180002006000080000006002080080082002082100180082000080002080080242180002180000006089240
  | 6, 1 => 0x2000000246082080180089000
  | 7, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 1 => checkCutEntry dom_353 roots_353 4 s ws hint
  | 2 => checkCutEntry dom_456 roots_456 6 s ws hint
  | 3 => checkCutEntry dom_622 roots_622 4 s ws hint
  | 4 => checkCutEntry dom_647 roots_647 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_648 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_456 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_622 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_647 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_648 goalM u ys) : RunD dom_648 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_648 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_168 : ∀ i, 168 ≤ i → i < 175 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 175 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 325 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 325 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 67 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 67 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 5 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 0 = true)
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
def RootG (s : Nat) := ((roots_648.map (· &&& dom_648)).sublists.all
  (rootCheck dom_648 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_648 roots_648 goal_648 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_648

theorem low_648 : Lower dom_648 roots_648 goal_648 8 := S_648.noCircuit

def dom_649 : Nat := 0xffff0000ffff
def goal_649 : Nat := 0xb1a10000b105
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_649 : Lower dom_649 roots_649 goal_649 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_648

def dom_652 : Nat := 0xffff00000000
def goal_652 : Nat := 0xb1a100000000
def roots_652 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_652 : Lower dom_652 roots_652 goal_652 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_356

def dom_653 : Nat := 0xffff00000000
def goal_653 : Nat := 0xb1a100000000
def roots_653 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_653
def pairsG : List (Nat × Nat) := [(38, 39), (43, 47), (36, 37), (36, 44), (35, 39), (33, 37), (46, 47), (41, 45), (41, 40), (34, 32), (46, 44), (36, 32), (33, 32), (42, 40), (35, 47), (33, 39), (36, 45), (42, 47), (41, 47), (34, 39), (38, 47), (36, 39), (33, 45), (35, 37), (33, 40), (43, 45), (41, 44), (46, 39), (38, 44), (46, 45), (43, 39), (38, 37), (36, 40), (41, 37), (42, 44), (34, 40), (35, 32), (42, 32), (46, 40), (38, 32), (41, 32), (43, 40), (36, 47), (34, 47), (33, 47), (42, 45), (34, 37), (33, 44), (35, 45), (41, 39), (38, 45), (42, 39), (34, 44), (43, 37), (38, 40), (46, 37), (35, 40), (43, 44), (43, 32), (46, 32), (34, 45), (42, 37), (35, 44)]
def r1sG : List Nat := [0x26, 0x2b, 0x24, 0x24, 0x23, 0x21, 0x2e, 0x29, 0x29, 0x22, 0x2e, 0x24, 0x21, 0x2a, 0x23, 0x21, 0x24, 0x2a, 0x29, 0x22, 0x26, 0x24, 0x21, 0x23, 0x21, 0x2b, 0x29, 0x2e, 0x26, 0x2e, 0x2b, 0x26, 0x24, 0x29, 0x2a, 0x22, 0x23, 0x2a, 0x2e, 0x26, 0x29, 0x2b, 0x24, 0x22, 0x21, 0x2a, 0x22, 0x21, 0x23, 0x29, 0x26, 0x2a, 0x22, 0x2b, 0x26, 0x2e, 0x23, 0x2b, 0x2b, 0x2e, 0x22, 0x2a, 0x23]
def r2sG : List Nat := [0x27, 0x2f, 0x25, 0x2c, 0x27, 0x25, 0x2f, 0x2d, 0x28, 0x20, 0x2c, 0x20, 0x20, 0x28, 0x2f, 0x27, 0x2d, 0x2f, 0x2f, 0x27, 0x2f, 0x27, 0x2d, 0x25, 0x28, 0x2d, 0x2c, 0x27, 0x2c, 0x2d, 0x27, 0x25, 0x28, 0x25, 0x2c, 0x28, 0x20, 0x20, 0x28, 0x20, 0x20, 0x28, 0x2f, 0x2f, 0x2f, 0x2d, 0x25, 0x2c, 0x2d, 0x27, 0x2d, 0x27, 0x2c, 0x25, 0x28, 0x25, 0x28, 0x2c, 0x20, 0x20, 0x2d, 0x25, 0x2c]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x222222202020, 0x232323202020]
def goalM : Nat := goal_653 &&& dom_653
def NN : Nat → Nat
  | 3 => 3
  | 4 => 40
  | 5 => 30
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8e4e526f60272e6322e68dae
  | 4, 0 => 0xfe106097fdb49771faa5ba0cf72b9ed7f128d1a6ebf8fb6fdf332da1d4276432c911f1d2b3eaf3ceb010a535afc2c722ae698078aa327191a7851ecea101fe529f15e9f0881f8bc7876c23d582b15e567c01a02c78f2c2c7766a59a17578a79271ea16dc713a836a6a251f5b62968054625755eb5303bf634ac4e91731c39c7a2da83b422cbf9e502878650b1f4f070d19f1ec9315138435118206e205b92c90
  | 5, 0 => 0xfb2bd616f3941836eca16ad2e8408fffe4629486d12fce34c168fa17c0cabd24ba39700baad1f9d7a8843de5a7928bd6a35467ae983ef54e94b064988c828975894e6516851da3a77cf693517cdecd5b7881d12f6e52903b69bc3bb9668d98ba5ebfcf4a4c0bd0d72945831b19f1ec930e3580ba0b015c5b
  | 6, 0 => 0xca58d9924c0bd0d725adfc7a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe62ceaf59d62a3
  | 4, 0 => 0xaca2b4d2cc44d56284939644ed62b4eb9644e39644d55654aace34dd5cb4aacc34ab9aa4d39644ab9624aad264f562d4
  | 4, 1 => 0xe39a44ad1cb4d55a54ab9614ac5634f55cb4ac1cb4ab96a472c83472d244f562b4b55cb4acdcd4db9a44d2ce44d45a44
  | 4, 2 => 0xab9604acdcb4db9644d45644ac9674ac9664c55cb4e55664
  | 5, 0 => 0x564e5a6af57357557348a0ed5cb4d55ab32839572d359ab96b5939ab5d5eb16aeaae6a17b57356a0d55cb406ab15a034e591357ab96baab9645
  | 5, 1 => 0x1cab9a9a735645eeaae5aeaae5a179aab96a0ab9634d562e5aff5572d41572d29573563506aab3a03558b501aaacc80d39a44
  | 6, 0 => 0x35573501aab969aab9ab5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xccfc00000000cccc00000000aaaa000000005f0f000000005555000000005544000000005500000000005050000000004444000000003333000000001111000000000f0f0000000000ff0000000000f000000000005500000000003300000000
  | 1 => 0xfff000000000ffee00000000ffcc00000000ffaa00000000ff0f00000000ff0000000000fcfc00000000fccc00000000fafa00000000faaa00000000f0f000000000f0c000000000f0a000000000f00000000000eeee00000000ddcc00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffaddfbf576dcbffff5abf3ea69994e391c98923e268d97fbbfb7e6fcef7f271b8d9db70765c9ae371a3b2e068990544410321401122008c404c1b8310c4d71b8d1d970344c82000a540c159666b0000020080108406773bfb3e47cef3b2a2abb93323f3b47a0110120640c4203482a2644c81c8506800094010161982c
  | 1 => 0x5ddc4fcffc6e5b9fffffeffbff7bdfcffffb5ff7f4f33e9efabb3766fc6f5f2ff77f6fcdf9defe4baa88d99b818970bffeb77efd5db72ffffd6afcfa9a66539fcf2fa7ffebbbff3e8e4d49bf1357c84620260dc18862688c400c0b8100441110000805000088022000100a0001103ffffdff7fef7bf9fffd6afcfa9a6653
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4154b805917d80ee0028700120fb014d857be01757fe07bcf5083fd15003f089ea107fa2a007e110d420934540094221a841268a80128442108004140004080000000000000001ffd78ffedf04feb27a841fe8a801f840d4003f901003b00595483659151346a82a9000b22a200d460000d800000d002ca041b280801a24
  | 1 => 0xe7fffc9fffffcbffcffff93fffff97fe9afdf26bfbff2edf3fffe4fffffe5ffbeab7ffa6eaeff954d56f934dd5d972b95ffe037f7fe27fd21fbc047e7fc4dbe57ff80dfdff89ffcafff01bfbff13ff95ffe037f7fe27fd21fbc047e7fc4dbe57ff80dfdff89ff4856f010d95d1329857be01757fe07bc35a9e4d5d3ee55b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840800a10100244040061040018408006101001441000510200084100021020008404000004000000c0000020000004000000
  | 1 => 0x3448201023041004d104012040400e104003441000a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 4 => 61
  | 5 => 43
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x83d4a87c
  | 4, 0 => 0xfb2bd616f73b10d2f4b7625cf0371f97ef878c25ee62ee33e26abbeee20b7a16e19610b5e0e3890fdc663a7ed9573a69d865885ad150c81ed12fce34cd1ccf91ca58d992c28c443dba39700babf543fdab0ca70ba9d6a65fa9108ec0a8843de5a7928bd6a5b69e37a35467ae99acb3b1983ef54e9773224f94b064988fcf0f9d8684bf17851da3a77cdecd5b712278616f75da61666a00475fe3197052746ced4f7cd6ef4c0bd0d73e039182388678c62e0fcfdd2cb689332945831b287f7a4c2769957c26d146a021a170691d62f2ab1d48ae1818f6719616b1dd1912fd6d5312ccce0b066c94820584f45e04d1c7d2036aac62
  | 5, 0 => 0xfc342bc3f6ced9eae92f4d54e82b4fe3e7c32188ca58d992bef4bd9cbe3ed139b9c4e765b7009e1aac7a4763a292daf3a00a3ff19cab1d889b641ebc93db9bae822669887a81347e6aee738d6ae2449969de4728697618cd62af9d415680f8fe4f7cd6ef40a7b4e13ff1c87e3fb602d23f17c5df3b77deaa38b3955f388678c62ac7501e26d146a025adfc7a21bd373621a1706920dfe3ae1af8264319b1277712fd6d53036aac6202e7aebe
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x16
  | 4, 0 => 0x111290a0150579400518c4099c3298a9114b001966280d3005b238043401a60b1e0302a579854
  | 5, 0 => 0x18200808110445008a00004101402008a6088a6104203040100820
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_160 roots_160 4 s ws hint
  | 1 => checkCutEntry dom_356 roots_356 5 s ws hint
  | 2 => checkCutEntry dom_598 roots_598 5 s ws hint
  | 3 => checkCutEntry dom_626 roots_626 4 s ws hint
  | 4 => checkCutEntry dom_652 roots_652 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_653 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_356 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_598 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_626 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_652 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_653 goalM u ys) : RunD dom_653 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_653 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_653.map (· &&& dom_653)).sublists.all
  (rootCheck dom_653 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_653 roots_653 goal_653 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_653

theorem low_653 : Lower dom_653 roots_653 goal_653 7 := S_653.noCircuit

def dom_654 : Nat := 0xffff0000ffff
def goal_654 : Nat := 0xb1a10000b105
def roots_654 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_654
def pairsG : List (Nat × Nat) := [(11, 15), (38, 39), (43, 47), (36, 37), (7, 39), (5, 13), (7, 15), (36, 44), (35, 39), (5, 37), (33, 37), (4, 12), (14, 15), (46, 47), (9, 13), (41, 45), (14, 12), (1, 0), (41, 40), (3, 2), (34, 32), (10, 2), (46, 44), (34, 2), (4, 0), (36, 32), (6, 2), (9, 8), (33, 32), (10, 8), (42, 40), (3, 15), (9, 45), (6, 39), (1, 37), (11, 47), (5, 39), (9, 15), (4, 37), (35, 47), (33, 39), (36, 45), (10, 15), (42, 47), (41, 47), (4, 13), (5, 45), (7, 47), (4, 44), (34, 39), (14, 47), (5, 15), (6, 15), (38, 47), (3, 39), (36, 39), (1, 13), (33, 45), (35, 37), (4, 2), (41, 13), (6, 12), (33, 40), (43, 45), (5, 12), (41, 44), (7, 13), (46, 39), (1, 32), (38, 44), (14, 13), (4, 32), (43, 15), (1, 2), (14, 44), (46, 45), (10, 12), (43, 39), (38, 37), (11, 13), (4, 8), (36, 40), (9, 12), (46, 15), (41, 37), (1, 8), (42, 44), (10, 40), (7, 37), (36, 12), (34, 40), (9, 40), (9, 0), (35, 32), (34, 0), (11, 2), (10, 0), (42, 32), (46, 12), (41, 8), (35, 2), (36, 0), (3, 0), (42, 2), (14, 8), (46, 40), (5, 0), (11, 8), (7, 2), (6, 0), (38, 32), (14, 2), (41, 32), (43, 40), (42, 8), (38, 2), (33, 0), (1, 45), (3, 47), (4, 15), (36, 47), (10, 47), (1, 15), (9, 47), (34, 47), (4, 45), (33, 47), (1, 39)]
def r1sG : List Nat := [0xb, 0x26, 0x2b, 0x24, 0x7, 0x5, 0x7, 0x24, 0x23, 0x5, 0x21, 0x4, 0xe, 0x2e, 0x9, 0x29, 0xe, 0x1, 0x29, 0x3, 0x22, 0xa, 0x2e, 0x22, 0x4, 0x24, 0x6, 0x9, 0x21, 0xa, 0x2a, 0x3, 0x9, 0x6, 0x1, 0xb, 0x5, 0x9, 0x4, 0x23, 0x21, 0x24, 0xa, 0x2a, 0x29, 0x4, 0x5, 0x7, 0x4, 0x22, 0xe, 0x5, 0x6, 0x26, 0x3, 0x24, 0x1, 0x21, 0x23, 0x4, 0x29, 0x6, 0x21, 0x2b, 0x5, 0x29, 0x7, 0x2e, 0x1, 0x26, 0xe, 0x4, 0x2b, 0x1, 0xe, 0x2e, 0xa, 0x2b, 0x26, 0xb, 0x4, 0x24, 0x9, 0x2e, 0x29, 0x1, 0x2a, 0xa, 0x7, 0x24, 0x22, 0x9, 0x9, 0x23, 0x22, 0xb, 0xa, 0x2a, 0x2e, 0x29, 0x23, 0x24, 0x3, 0x2a, 0xe, 0x2e, 0x5, 0xb, 0x7, 0x6, 0x26, 0xe, 0x29, 0x2b, 0x2a, 0x26, 0x21, 0x1, 0x3, 0x4, 0x24, 0xa, 0x1, 0x9, 0x22, 0x4, 0x21, 0x1]
def r2sG : List Nat := [0xf, 0x27, 0x2f, 0x25, 0x27, 0xd, 0xf, 0x2c, 0x27, 0x25, 0x25, 0xc, 0xf, 0x2f, 0xd, 0x2d, 0xc, 0x0, 0x28, 0x2, 0x20, 0x2, 0x2c, 0x2, 0x0, 0x20, 0x2, 0x8, 0x20, 0x8, 0x28, 0xf, 0x2d, 0x27, 0x25, 0x2f, 0x27, 0xf, 0x25, 0x2f, 0x27, 0x2d, 0xf, 0x2f, 0x2f, 0xd, 0x2d, 0x2f, 0x2c, 0x27, 0x2f, 0xf, 0xf, 0x2f, 0x27, 0x27, 0xd, 0x2d, 0x25, 0x2, 0xd, 0xc, 0x28, 0x2d, 0xc, 0x2c, 0xd, 0x27, 0x20, 0x2c, 0xd, 0x20, 0xf, 0x2, 0x2c, 0x2d, 0xc, 0x27, 0x25, 0xd, 0x8, 0x28, 0xc, 0xf, 0x25, 0x8, 0x2c, 0x28, 0x25, 0xc, 0x28, 0x28, 0x0, 0x20, 0x0, 0x2, 0x0, 0x20, 0xc, 0x8, 0x2, 0x0, 0x0, 0x2, 0x8, 0x28, 0x0, 0x8, 0x2, 0x0, 0x20, 0x2, 0x20, 0x28, 0x8, 0x2, 0x0, 0x2d, 0x2f, 0xf, 0x2f, 0x2f, 0xf, 0x2f, 0x2f, 0x2d, 0x2f, 0x27]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x30303000000, 0x40404000000]
def goalM : Nat := goal_654 &&& dom_654
def NN : Nat → Nat
  | 4 => 9
  | 5 => 73
  | 6 => 202
  | 7 => 95
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfba3ce4af3ef298be06a8f2db54171068bbff5ff7e736e76747a3b0168395aee4d123d7a
  | 5, 0 => 0xe8772150e1f10b59e1aecdb0dfaa45c6d9be8b32d818148ace2a3352c8ea8f41c7925d29c3dbc076c3801c3cbe36c392bd04d371bb8ee256b9af0e37b8a289d9b51d2349b231431db04d9cb4af2484dcad6ecb42a44927589dd620079808474597d238ed921c8cb18abb5e3486db470f7c69b9097c277b60797f9a24781c4667779fc6057314b92270e8298a681c57a566e50b386239df2661d88d4f6084b62f5fd5711c583a6c3057743ea956e571f755f8ff1353ed5ba4506f46cd500d447f4c0cfd3541635c1c3ca2da712f8bf5b12b72baa129b6b39f29408e3229076e8c2522450b23be15e2210d77751f1a562617b8956d10397b840ef5492c0330e0d7
  | 5, 1 => 0xfa4e1eccf85582a3f7a63d90f32b440bed0b653debeb25d9eb129dc2eb08fb1ae963726f
  | 6, 0 => 0x4aeed4c649bc95e4468e4a14446ab8633f800fc03ef4a0a73ba04c273b4e8abb3b133f0539afeb48390eb71b38f86aeb382c1e12372996fc36c63be934a85e0333ce2c53327bce6b312ca53f3015a8e02c2393a52acc503629affc8628246efa267ecd1923e4b28e23cd8407236c323022fa3062222a145e21b2afed2168edd520da27d61ec6cfc11d8a50a51b90cf2c1a4d739c1a0457e61985cda5178ca3f4177657c416f21c3c16ed0f7016afde93158100851571cfda123608d9120d318311eaa6d71140a4610f8b4eb70f73c17c0ec2d0550c537b120a325a5e097977ab092d1693083207db06e1bf78069ab8240514dc9302f700fd026cfb57018b3ef6
  | 6, 1 => 0x9b5023a297b7a72296b3f78f964c40439645892a959cfb3091d7e4ca909c2ce99053a286904fc08c900b01e58fbdd8338e01f6448da304198a1fdd498926020a87b166ae866493f0856f6557844e22117ecb957d7d2287377b6395e07a32427778cea3c077d9f843772912e676c7f6b176b0c82a7626c28474fb13cc73a8733e71e141956fc66d7b6f0270236e20cb9a6df3a8266ced00876c6911c86c2814d66b4bdbc06a9c2ee368bd3f066793ec5b65dccc395fdc301a5e087f6f5c105ab6599bec2659859ff65965ddce58f816ee58bf26c557a82a66573913f756fea4e5565035b254a4af5d53f579934e8697fd4e445a544d7cdde44cb9a6504c4f0315
  | 6, 2 => 0xead43313ea4eb842e8ff45ade8bd0804e8837d25e61526c8e60a9acfe46f84e7e2a11c56e0eae830e0adfb07de55f610d9f8bd70d9c6ef54d9c3c4a3d98186fad5c7386bd2ab751bd1cd2065d0d32e10d0b7e329d088ee0dce6e19f3ce46da03ce449156cc792a77cb304dddca4cc978ca4432e0c7ac6d22c76a2f79c4c485b8c082e848be7f693ebe5d603ebd72de12bcc06647b9e94075b9daee76b939e271b855fa5fb7b061ddb3fe7b55b2bbf311b1ef0574b0762716af21df34ae375d08adf71576ad7ecabaad54fc4fac85df33ac635487ac159c64aaf71750aa0ac631a8dc4336a4c2fa4ba2f61766a13deaa7a1279e77a11365d49d27d37d9cf79f53
  | 6, 3 => 0xfe367f52fd73f736f5d95b89f5bb8eaef51a4ecaf47d9263f3fe4da6ef1d5d0ded065f82ebebe640
  | 7, 0 => 0xa58df78fa3e855aea16a22aba063b8f798fa57c1963188df9001bed48ebfa1028e86b0d98d6fb47a8bf27ac289bd03a788265bd086e3004084546d54840be46882168d29819395d97f841ff87dd631057c20db5b7b00d6f1748120a373774c1c7167d63b6e9aaffb6d6cc8776ccdcd166a6fe817643bcb12626ee82d6093da4a5c83587a573077e95224739151585940502e92735014fdb04f36a8fa4c7768a748f8b064465951474617139e428384d83f4101bf3adc66a737ba67653752c90a33214405315a125c2ba0e59d1f5500e11e8492181d0bb3ba1bb76bd81acce9ac17e3da93141d8024115886ef0f49110e0f1082c50dbd2b1b09dfeacd09bd6021
  | 7, 1 => 0xfe6d716efd31b98dfa8c0fccf446f352e9b813dbe57737f9e3be9f8ae35d8355e34654cedb97fcc7d8fe9e6cd8bda17ad70574bbd6ef288bd628af5ac9c5acbcc8a5e75ac61b2c9ac6174aa0c400a038bcb27791b784616ab6522288b587319eb4931f91ae962dd4abc90794a848e060a835d8cba7a8cba9a79e3fb0
  | 8, 0 => 0xec19ac9cddfd62dfdb303c9fd0d157b6cec1e1d5bdede5e4bcaa8a54983672417bde9db267219c704384b52f14de6d040bf0396e058fe465
  | 9, 0 => 0x3b576e79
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
  | 4, 0 => 0x6ca4c8c464a4a0c45aa4c84464b4a0e476a4c8c4646470c45ab149946cb5499476b4c8e4
  | 5, 0 => 0x6490e1918b1182c48656236486452c24864607588d951918a01929323122375a508ac46478c8c58ad121918b1192a28316224323022c46890c8c588c8c9118b116aa3211623a5a6482c47690a0c5
  | 5, 1 => 0x645080c00b11b2428316235486462c46c84c8c564b549918b116ac3241623a4864628064b5494488c969e28b0992128316134324062b25aa5299588d969920b11ea4323161324e64629920304005
  | 5, 2 => 0x88b121918b08c911821623b5a5082b25aa4c8e588e521918b116ac546559315aa4cac46cb5519588b52191aaa8c8c1001623d5a90a2ad28404005845088c10b08a101821623b324062c46c90c975
  | 5, 3 => 0x88dd6a428b1191422316232284062c46cb52145485060800b11f242831622d324022ad5450400588f121918b116ab4865611e323042c25450608584c96a732b11daa3231592a283002b25a90e195
  | 5, 4 => 0x425a78a08500ed6a932911dad3c6559305aa4cac264a0c8c588b562428b0991e283140325a6472446c6480c5
  | 6, 0 => 0x88c96a42845a124325c60860109919223161305a90b886850192d3c65a14164b5519684fd92d4865a14064b5514684c96942441a23b5a9111968490c941821a2325a90c92684c16a42821a13260b1219688ed82d4865a1324874a0c6
  | 6, 1 => 0x10991e323140425a64888584c92192c31804264a8a0c585019242831804472b5219588c96992841a13664b4c9060111919203161325a5088c60109a24323161325a5080c684f5924323180446cb5219584c92141825a2325eb52196
  | 6, 2 => 0x88c98243231a1356490c8c684b5519182180425a78c88584c972d485180425aa8a08584d99213231804476b5519584c96aa3a65a2325a64b90684c96ac3241a13a6490c8c688c982d5465a1243e64608601116ac486561325a90a016
  | 6, 3 => 0x8490c951821a132487ca0c684b521d3221a1b25a90a12688c921d3231a1325a649106010921418216232486460a684ed9192031a1366490c97684edb2d486580447690c8c584e192d4851a1325aa8c89684c96a4320da1366490a0c6
  | 6, 4 => 0x84d992d5465804464a8c8c584c96a43235a12d487ca08684c96aa2831804264b4f14584b52191221a1325a90d19688ed6a43e65a2325a6480c6850592d4851804464b4a115011192d2841623b5ab1219684c96992231a13d64b52146
  | 6, 5 => 0x84ed92d2841804476b5214584e59243231a1325a90e94684e192d4865a1325cb4a11688c92192831a132606480c684b52142421a23260b521468490c8c1621a132486cc8c684c96ac5465a1406464b90684c969e3231a132485090c6
  | 6, 6 => 0x88c921f3231a12d4c90c88684c96ab4865804464b4c91584c96a42825a13b64a8c8c684c16992021a1b25a90c92684b52141821a1323a6480c684c93243231a2324864b8c684c96243231a23b5a90c8c688c982d485da132324060a6
  | 6, 7 => 0x84c96a43209a1325a64801688c96aa3231800064b5499484d992d4265804464b4f19584c92192431a140646480c6011192d54516132485060b684c982d4849a1325a6480460109921323140445a90c84584c96a43259a13c6490c8c6
  | 6, 8 => 0x84c96a64851a1325ab1214684c982d2e41a12f5a90c88684b52142221a2325a90e99684d99192031a13764b521460111b2432316132325080c684c982d2841a13664b5214601119242831612d4864908684c92142231a1325a90c866
  | 6, 9 => 0x111ead486562325a90f94684b4c972021a1305aa8c88688c96a43225a1325474c8c684c92192e05a13b64b4f19684c96a6485da1325a90c8f684b4c942021a1325a90a1360108c90182162324864a8c684c8c972031a13260a8c8c6
  | 6, 10 => 0x8490c8c1421a14064a8c8c684c96aa3211a2325a90a12684cd92d4865a13a64b4c9060111d2d486561304864608688c9219182da13b6c90c8c684c96a13231a1325a90c856850592d3241a14064b4a116850192d2841a13b6490a0c6
  | 6, 11 => 0x84dd92d2845a13260b4f1960109694222140425a50808584c96a4324d804476b4c90588d96a43231a1325a74c90684c92191811a23260b4c90684d19243231a2325a90a0c68490e991821a1325aa8c816010991422314042645080c5
  | 6, 12 => 0x84d99243229a14064b4c91684c98242831a13c64b5219684c96992025a14164b1219601095191821612d3240608684d992a3231a2325a992196
  | 7, 0 => 0x1099243230530084ed92d4851804264c121918c021406490c976000212d3240428088c96a43255804264b4c9720c0213260b5519684ed92d487ccb8088c96a43231804264b4c9420c00042646480c584ed92d5890cb80011192d4851404264bd6a432c021325a90a116
  | 7, 1 => 0x850192d4864bb8084c96a43205a14064b521928e0004264a8c8c584c982d4880cb8085019243231804264b521908c021325a6480c684c982d487ccb80010992d2845400084c969420b0a0325a911997010a0325aa8cb0084c16a43221a13b64b521918e021324874c8c6
  | 7, 2 => 0x109eb25a90cb4264b521f3251c0426490f9918c0212d4864b88600021325a648ac276c96a43211e1325a90e9918e0212d4864a08600021243230428084c92192e31a14064b521f32e0213260b521760109b324864630084c92192831804264c16a428c000425aa8c885
  | 7, 3 => 0x223b5a90ca8084c96a43a65a1325a90c9418e0223260b521960002132485062c280c96a43255c04274c96a432c0212d487cc886010992d54646300010992d3c6561325a90f992ee0214164b5219600021325aa8a280850192d4851a14064b521930e0004464b4c905
  | 7, 4 => 0x84ed92d4888cb8084c96a42849800088c96aa32a02132486460b684ed9305a90cbc264b521f3231c0425a90c9510c021325a90f9468505db25a90cb8084c96a4322580425a90c8c10d0992d4864b8c701099243254630001096a42821404276c969920d09b325a90c8c7
  | 7, 5 => 0x84c96a43249804280c969920c0213b6490c8c6011192d487ccb0084ed92d5465a1325a90c9518e021325a992196011192d4864bb0084c96ac4865804272c96a432c022325a90c94601099305a64830084d992d4865800088c921918a021325a90a0c6
  | 8, 0 => 0x84c96a43e6580425a90c88584c96a4325da1325a90c94601099243231404264b55195850192d4865a13260b52196010992d3241613b64b52196011192d486561325a90c95684c96a43231804264b52145
  | 9, 0 => 0x4264b52195
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x1515000015151111000011ff0f5f00000f5f0f0f00000f0f0c0c00000c0c0a0a00000a0a05050000050500ff000000ff00f5000000f5007700000077005f0000005f005500000055005000000050003f0000003f000f0000000f00000000ffff
  | 1 => 0xc0c00000c0c0bbbb0000bbbbafaf0000afafafaf0000af00aeae0000aeaeaaaf0000aaafaaaa0000aaaaaaa00000aaa0a0a00000a0a08f8f00008f8f888800008888555500005555555000005550505000005050444400004444333300003333
  | 2 => 0xf8f80000f8f8f4f40000f4f4f0f00000f0f0f0a00000f0a0f0800000f080eeee0000eeeeeeee0000ee00eeae0000eeaeee0e0000ee0eeaea0000eaeae0e00000e000cccc0000ccccccc00000ccc0cc880000cc88cc0c0000cc0cc8c80000c8c8
  | 3 => 0xffea0000ffeaffcc0000ffccffc00000ffc0ffaf0000ffafffaa0000ffaaffa00000ffa0ff880000ff88ff500000ff50ff440000ff44ff0f0000ff0fff0c0000ff0cff0a0000ff0aff050000ff05ff000000ff00fefe0000fef0fafa0000fafa
  | 4 => 0xffff0000ff0affff0000ff00ffff00005050ffff00000000fffa0000fffafff00000fff0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x338400a346c3108008832e4063b00888a5e034600323029529d9e256870a0af8ffff68fbfef7f3b2fff33fefffbecd8fde7708dbfcf4b312d7421dadf8bec505124608d3e4c0b10084420c88e0b80105cc730858b834a312d74011ad980ec5051204008344c0100000020c0060b00000f5f87470672342b56ffbe3d6979a0ffa31887420470340a528bbe25207900afaf5b86420462342b16bbb635617920eaaf5f86070662342b06ff323c6979a0d8a31886020460340a028b322420790088a21886020020340a028b122420700088af5f00470662302914fcb63d4939a0fa8d47000506420021047420184909a0500aee0bd4199a596d5295de47fad2b5a71
  | 1 => 0x8f30401084c6c2034800204413052edf31c78bb37a397dfc9f3fd9b0ecffdde771cdbfdf4b317d74addbdf8bec7755a17089bfcd4b102d6021da978b4c505de771cdbfdf4b317d74addbdf8bec775dc731c58fd34a317d74ad1bd989ec775cc731c58b934a317d748d1bd980ec77508031c089914a1079008d0390804c27500001400010000050008c01000000270de7718dbfdf4b316d7429dadf8bec55500421850a100a1048440808880080155338ce3a746cb5ce828b72e4267f1388a238ce3a702cb5ce828b52e426761388a2188e324020b4ce828b522420741388a120ce38744c85c6820360c0264f13002edb104281a3702935b8973751b06cea8
  | 2 => 0x21caff74a30bededacfde2da87493bff338cf7a747cb5ced28bfee5267f13afa2188f724030b4ced28bde25207413afa0000970401080c4d000cc010004132700000930401080c4c0004800000413050de7fffdffdfcff7ff77eddbffcfff7775a1fcb9ffcdcfd6ad6261da978f5f507de779fdffdfcbf5fd74eddbdf8fff775de778bdffcfcbf5ad7461dadf8fff505cc7bff5cb93cef7ff77cd1bf9c4ff7770008c30400084c680024000000413002124efbd7e5c8fd6ca4768c8ae4f93157020efb8781c8fd6ca0348c0a6461305702469bd7a1c8bd4c84448c88e069315512468bd7e4c8bd4884460c88e0f93105004afb54a108ed6ca474808a84493157
  | 3 => 0xce7fffdfb9fcff7ff77cddbffc6ff7771a4ffbdffddcfd6eb4769cabecfdf1570a0ffb8f99dcfd6eb0349c2b6c65f057de779fdffdfcbf5fd74eddbdf8fff775ce779fdfb9fcbf5fd74cddbdf86ff7750a079f8f99dcbd4f900cdc396865f2750a479bdfb9dcbd4e94449ca9e86df1552b8febaf9adffdeab8b53e6b6f65f88f1a0feb8fdcdcfd6ab0361c2b6cf5f007de778bdffcfcbf5ad7461dadf8fff5051a478bdffcdcbd4a94461ca9e8fdf105ce778bdfb8fcbf5ad7441dadf86ff5051a078b8fdcdcbd4a90061c2968f5f0050a078b8f98dcbd4a90041c296865f0057b9fffbfffdffdeffebffffb7ff5ffffedfbff7cbb3feffffffdf3ff9f4fffff
  | 4 => 0xdf7fcbfffefeff7ad7e61fadfafff58f5b1fcbbffedefd6ad6a61fa97af5f58f719fe3be665b6deafeb73bc257d5bd8e511f42be665a692ad6a21b8052d4a58eefffffffbbfffffffffdffffff6fffff2b8fffaf9bdffdefb8bdfe7b6f65faff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1ffffffee716b3680100007fff0880001ffffffee716b3680100007fff0880001ffffbfca30290480000007fbe0000001ffffbfca30290480000007fbe000000089090800002000800000004a8000000000000000000000000000000000000001ffffbfca30290480000007fbe00008019f4f3f11062980cc2015617ba071a8019f4f3f11062980cc2015617ba071a0019f4f3f11042900c00004417ba06080019f4f3f00002900800000017ba00000019f4f3f00002900800000017ba0000000000000000000000000000000000000019f4f3f11042900c00004417ba06080019f4f3f00002900800000017ba0000049cbdfdd22d934539182420adab5861
  | 1 => 0xdfc000000008210800fe9dba80003157fff76f6f7ffffdfff7fffffffb57fffffffffffbfdbbebdcdffeffffffbef77fffe74b0a2dbbe9dcd7fefffffa14f77fffe890908118eb4c9ffeffff84a8f77ffff9f4f3f118ebdc9ffeffff97baf77fffe000000118e94c97feffff8000f77fffe000000118e94c97feffff8000f77fffe000000118e94c97feffff8000f77fdfdffffbfcab239848fe9dbaffbe3157dfc000000008210800fe9dba80003157001ffffffee716b3680100007fff088000060b0c0ee7142360010000684508800000000402441423200100000041088000089090800002000800000004a8000020376f6f7ff7dcf7f70162457b57cea8
  | 2 => 0xffe00004035cfd6fb7ffffff8041ffffffe89094835cff6fbfffffff84e9ffffffe00004035cfd6fb7ffffff8041ffffffe00004035cfd6fb7ffffff8041ffffffe00004024cbd6fb3ffffbb8041f9f7ffe890908118eb4c9ffeffff84a8f77fffe000000118e94c97feffff8000f77fffe890908118eb4c9ffeffff84a8f77f7fe8909080088b449b3cfea984a8f065ffe000000118e94c97feffff8000f77fffe000000118e94c97feffff8000f77fdfc890908008230808fe9dba84a83157dfc000000008210800fe9dba80003157dfc000000008210800fe9dba800031575fc8909080080300083c9ca884a83045dfc000000008210800fe9dba80003157
  | 3 => 0xffe60b0c0ffffd6ff7ffffffe845ffffffee9b9c8eefbf6ffbffffbbecedf9f7ffe60b0c0eefbd6ff3ffffbbe845f9f7ffffffffffffffffffffffffffffffffffe60b0c0ffffd6ff7ffffffe845ffffffe60b0c0ffffd6ff7ffffffe845ffffffe60b0c0eefbd6ff3ffffbbe845f9f77fe60b0c0eef9d67f33dfea9e845f8e57fee9b9c8eef9f67fb3dfea9ecedf8e57ffffffffeef9ff7fb3dfea9fffff8e57fee9b9c8eef9f67fb3dfea9ecedf8e57fe60b0c0eef9d67f33dfea9e845f8e57ffffffffeef9ff7fb3dfea9fffff8e57fe60b0c0eef9d67f33dfea9e845f8e5ffe00004035cfd6fb7ffffff8041ffffffe00004035cfd6fb7ffffff8041ffff
  | 4 => 0xffe74b0e2ffffdfff7fffffffa55ffffffe74b0e2ffffdfff7fffffffa55fffffb6342062fd67cbbe6e7dbdf5255af9efb6342022dd26cbac6e7dbdf5254a79effe60b0c0ffffd6ff7ffffffe845ffffffe60b0c0ffffd6ff7ffffffe845ffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10840000000841c000000420c000000210400000010810000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308380000018418000000c2080000006102000000308080000018400000000a2100000005107000000288300000014410000000a204000000410800000020838000001041800000082080000004102
  | 2 => 0x5083800000284180000014208000000a102000000508080000028400000001221000000091070000004883000000244100000012204000000810800000040838000002041800000102080000006108
  | 3 => 0x460830000013441c000009220e0000049102000002488000000120420000009020e0000048106000002408200000038420000001c20e000000e10600000068840000003441c000001a20c000000a108
  | 4 => 0x40710300002034818000101240c0000806207000040310300002018810000100a40e000080520600004029020000034441c000011a20e000008d106000004688100000234404000011a200000008c107
  | 5 => 0x120410200006234808000301c40e000180e2060000c0490300006020818000300441000018022020000a0490300005010808000280441000008d1207000044690300002234808000109040c000080e207
  | 6 => 0x14031040000a01881c000500c40c000280620400014031010000a014820000500a40e000280520600014029020000a0108180005004410000280220700014011030000a00881000050044040002408206
  | 7 => 0x1a031040000d018818000680a41000034052060001a011040000a34481c000511a40c000288c20700014461030000a120818000501c40e000280e20600014069030000a024818000501040e0002808206
  | 8 => 0x220510300011018820000880c40c0004406204000204690000010028818000709040c000380a2080001c049030000e020818000700a40e00038052060001c021030000e008820000691840e000340a208
  | 9 => 0x2c041038001601481c000a91840e000540e2070002a051038001501881c000a11a40e000504d20700028249038001402881c000911a40c000488d202000240690400012034818000901240c0004448206
  | 10 => 0x11a029010008d010808002a81440e001508d207000a8069038005402881c002a01240e0015008207000a8011038005002881800280144080014002208000a0011030005000881000269a240e0005809207
  | 11 => 0x12a011038009413481c004a01c40e002500d20700128029038009400881c004880840c002400d208001200690300090008818004689240400234092020011a041038008d020818004680c40c0023405206
  | 12 => 0x1a224104000d1120818006881a40e003440a208001a205103000d102481800688104100034408206001a203103800d101481c00688084100034404206001a002903000d0014810004a81c40e0025405207
  | 13 => 0xc80c6898386406038c1c320301460e16340053060b1a00298205406038c182a0301460c1501802306001aa05103800d502481c006a81040e0035405207001aa01103800d402881c006a00440e003448c207
  | 14 => 0x4c01a68983960d5028c1cb06a80460e58254023072c0046898396002038c1cb00101460e543440a3062a0040718315002028c1834029a260e1a0140e3070d00a051838648c344c1c320b00a60e19038d1307
  | 15 => 0x560d1014c1eb00100c60ed90500a3076c81468983b6405344c1db0011a260ed50400a3066a00a0698335005028c19a802814608d4014023066a00a01182264d4008c1d30269a260e98038d1307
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
  | 4 => 23
  | 5 => 279
  | 6 => 1109
  | 7 => 403
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdb88712f533a7f5eeedc17deb78e8d6cc5ca805c625d39dc28df88fba09b2b3b2b79eb1964c40438daeef808a9447477154b93d64697c9260f4a3eb599046f9527541e939c6a4682d9b7a022a26a15b269f3f5720a113c0032aaa95
  | 5, 0 => 0x38f234a938b48f883842ef96383ca9ef3671769d36250e6935b790553427e9cd32f996ec3270c37030a7eaaa3015a8e02fe461172fa2236e2e8d6d282cfd555d2cb253822c20354f2bc629802b62891c28989ec6281bae1b27c886362786488d27113a4f26f4167726439fef25b8ea3324f097d923faa9d4233542662232f5f721b2afed20da27d6206d56141ec6cfc11e8492181ddf55f21c72f78c1c0da7df1bdace0817e64580179f5c1e16ed0f7015dcbd2f1571cfda14d8e00014bf28ca14af9102138b4c4c0f97de1a0f8b4eb70f49110e0f243e480edbfd910e74a6030e60b7e50dbd2b1b0b9efb9b08b9249704565f5902b3204001f68b8e010a1781
  | 5, 1 => 0x6c3900b16ad34fc66a646763699590bf670d0cd1666fbdca65abeb2b63f1f23d638ad82c62fe0bd162308bac6143fc086093da4a607d19965fee9e245f0818465d4dd2a15bbe9a695b28e6595aa69e1b5a8b871f5a0344f659f58db259c233e85946991b57db7a05558d2cde5512da2654ef962b54dbe14e54ad58825340fa1c53182065515859405104915e507000174f17e9ed4ef685b94eb448104e8697fd4d59560e4d0b91c84aa06a144a86b2de4a53e64c489eb57d465951474617139e45aa0021455f682e44fe870e43f4a2eb43cd92dd43a02965434f549e43195fb3420520db40ddb9533f6169193e5008e83d6c35143d2a1cdb3b576e793ae36910
  | 5, 2 => 0xa2745194a25a206ea1978c339cbf53bd9c9acf519c05f95e9bb5e7959a3106a6998386db997fe2b598fa57c198a68fdf9811fe9897f815c096bca0b496bc2dff962f3cfa960ce8ec959cfb309561733e940c024792dd40f6924f7af2924e76d79239a5d29186247d90c390428f689e408e01f6448d6fb47a8d6775728c3936738ab7203f8a4461ab89b8f8cf88265bd0871d84b885770e1084be0fcd844e2211840be46883d9945883829c1482ce8dbd8285679181dfd08e81451da67fe099807f0b6d107d4f5e0e7c20db5b7b9d57947a752b427a698cb077e203ae76fac44a762f6ba975329708746b96bf71b16ba07167d63b6fb139e46f0c9d8f6e688d63
  | 5, 3 => 0xe8f7a03ae832e438e6ff1954e6f1a7a7e6576471e43ccdd2e125855cddbe59a8dd7acc95dcf71770db63fa72da05b094d9c3c4a3d9bc7ec1d92822fed7a6a373d75f1647d70a9cc1d6ef288bd4d71821d4b1e449d48b32aed02064d0cffcfbd8cfebb9b3ce929a38ce33e7ebcd885cc9c9d6e4b9c98fb369c6ebe676c61b2c9ac5db36ccc4cff8d4c398cdc8c2166e3ac1dbe4a7bef866e1bd5c0f4cbce50eccba63339eba1c4c2ab9eee2b2b76f8d36b642a1cbb50b4e7bb16c871fb08fda5db03116c4af781b3baf454164aef84b53ae9449c4ada98dc2aa01c1b8a8dc4336a875e229a835d8cba7909ca5a67f3c74a6457277a58df78fa4301777a3bc7e4e
  | 5, 4 => 0xff073505fcbbc9cffca9395cfc2b945cfbfe2ae4fa9782e8fa66d058fa015820f8d420def7a36ebbf67ee9a3f5c66971f3239960f25ce4e6f12c8c63f0ea4ebaef404b1fed6db852ec7e24f6eb2b4f4ee9e1eaf6e9a56a70e8ff45ad
  | 6, 0 => 0xf2a314a0ef71fbd0eefad120edb81e10e9f36a90e6e8cc50e2d18d70df09feb0dee37fb0ddf9e9e0dbb5ba00d8a78630d15dc7d0cd226d50cbeea360cb8ef060bf0396e0bde11390bc014940b7f49000b2c56a00aec0c210adf02e8098b4d37097b22780975abfc096f543c095d20a80923517c088e272207baffa207b89eda069e79d90692cc3b06922bef066da5f0058fe465058847cc0583c26a057104a1056137be055f004305361b0c0528a13304ad0494038afbb30377484c034ccd5a030e2f840301517902e92d5f02b95682028140a0025be0c9025a0a1d023e8058023a85d7021a976301675cc8008d2738007e1eec006ca870005880d600384072
  | 6, 1 => 0x1d43eef41d2777031ce9aed01cc6a3681c713cb21c3a42fc1c1f2c001bf9a9811bf470101bf181331beb6c4a1b8932931b6257e41b15d9161b0c39401ad032d31a867e521a6a4a2b1a4df9681a3f1a661a2ad37719c80b4e197456c7196f1ee61952ed11188c5b31186094e8184a1d88173d961e1720d1bf16f9767916a8010415b7bf191589169914e8eea814de6d0414abc546148d6de01435616114262949141d802413e581fa130e81c8130939c91298363f1203a4f811a8692e119ac49811958b27115fceec115886ef1156186d111deae510cd3776108a2a9a10634feb104de4c41047ecf11042f0a0102112420fef147f0fa4accf0f9401e00f861546
  | 6, 2 => 0x2a7baee52a54c5e12a515a202a1704bd2a10cb2f29f0a6c729e52d422988f4a6297804d0291d929428f9de4e28bba05c288e6e1b28184a5d27db42b2279f064627824797276b191027444f1027175e8c26efd9e426b1d8ce26449adb25bcea9925aaceb92565c5342544b847251e7d0d25013f4b24c565e924bc818f2445cec32405ca6c23e4002023c0937f2374b1e8234f2385233542662301f35422feb7f322e99db722d7a0e922cc3c77224d4814224a02d22202185b20f2d962209bbd27209b4ff62034cc3420125633200b068d1fe6cd011fb93f411f612e861f5500e11f2a5c971ee6b7721ee177821e1a2fba1da25f031d92e6271d7ba1761d523f4a
  | 6, 3 => 0x3864d26a3848cab438355f583768c10f3752c90a37268366371896cc3689a14336164ba4358d7e1c3585e6253583217134f3aad534ce228b34b01af6344d91123400e6f33365ad373321440532e8b19832acd74432acd23132a7b33a32820c9732731c7c3270c370323d745e31ca00183165f2213130f11e311dcebd30e710b830a95f2830730705305d61bf302e5a6c2ffc32442fe3fa612efa66f42ee329432e9caf902e1ffddf2e0a8cdc2d930bea2d55b0c42d4882a02d08502e2ce3197e2cdde00d2ca4efe42c66f4a72c62f80d2c5399fb2bbcac362b8df3852b3769652b2935a02b03c8442afa84e32ae9c1002adf57cb2ad312412ab88c742a9dd8ee
  | 6, 4 => 0x465417d64651b4ae462ad9ff45c70ab4456d39394566c5b544ada12e444dc88a443c30174391b9cc438880b24384b52f4380ce224365d56b43560888434aad82432aebd64309ad5d4267c908425cc50f420694b9418cae3440594fc73fd834593fbbd1853fb0ef7b3f910f373f84ea353f444ae63ee302ef3e8750fd3e084d953d8289b63d06448d3c88efb73c5d3d903c2081d43c08d0233bfd31913be8f3863ba6b5dd3b71d4df3b6818073b5fa44e3b576e793b502d9f3b28c1d23b07e0cc3afda5203af535513ada1dfa3ad429363ab9db093a3605ed3a1de96d3a1ad8d539e8311739cc30af39875912395285c73920ae4c3914576e38e899f338d325e7
  | 6, 5 => 0x55a2a0755521c47b54aad06a549adc595483fc3e547061935460e8b75458127453fc29cd53e31fd353b7b1605367cf215329f9375319c95e52b15e9c52acb12a5257352352305a7451e3dba651e2937551a34a125166051e50fc70ea5020efa14ffd802d4fa696b64f151f114ef7528f4e9eec544e3cbdbb4e11a79c4dccdb544d706df64d3b9ed24d3139814cf47dc54cb46cdf4c7768a74c1f97ab4bc470c14ba6bac14b7266994b3c5ec54b0df6374b0a01de4abc2d084a671a064a4ec00f4a448f5a4a007e6e48d60bdc48adc20b482dd17c480ea6f147fd92ed47b230eb476ff342476f8371476e487547182246470ab2f146ea479546671f6b46595147
  | 6, 6 => 0x657ecc5b6569ad82643bcb12643589ab6407f67563edc54f6356f9b7632b31146304566562bc853c628cccf36277460362657a4162630fda61538fec6143f44f6117e7fb60d17c1e60b35074606399ff604338f95f5dbe9f5f5337265f337e2a5e2e74325e2130fb5e0f9ac35e0726fd5dee83095d92e2f35d498c765cdee8a05cabef005c8aed295c0581cd5bd5a6225ba3bbba5b9515d75b9368795b883f5c5b5b18b55b4710145b29b3015ae23bcb5a5965ba5a3a34c05a0344f659e6e59159a5a37958c543065842446658118ce657efe34557c0dbf257a8c74d57a08dcd57a065a55779b31e5763efb056f5181f5644a993562f311655d9e04755c306fe
  | 6, 7 => 0x748264ae74661b6e744e2b7e7446ee657430c31173b21e7a73a5484873774c1c73505271733a260d729d2ecd729c83647281564c727e0865723fd76f72237f3e71f6c46271c4bba5716e3ff17145266b70e557e670bcbf65702733176fc353656fa2541c6f93bac36f8171e36f1798606e9aaffb6e46e8196d8e904a6d304b236d1eafd56cf909326cf46a376c8a615a6c2538466b7f1a696b2d61ab6af061096a6fe81769ef4695692fc8ab68c1210068707faf684041326833f4b16797412367918a2c67750d6667542b2d6741099567219c706718a5846711e01d66eeaf1866c42665665516f5664ca8b26645916665f3fac065f3485265c3bc5865b12bd3
  | 6, 8 => 0x81cb19b781c1821181bcd756818a2f98816e44d5816493d98154b56e8151f4be810732008103e8d98082e7ee8076500d8072afbf801795c77faaf1c17f62b4217f5cc8487f2269627f14f61a7e7f24427e3df12d7dcd05237db5fe0f7d7760397d73d1577ce371687c20db5b7bde9db27bbfbdee7baff10b7ba492d27b84d4597b718a357b4c71a07ae1eb097a9d1ebb7a741a9c7a4ed0b27a240b1879b63bd279ab692179951cf17967b379795943e07935cb9879123796786b49b5785ab0c47849095777f5079b77ed753377cfa83177748f8c76dd6abd76dbe08576ccd8397689d415767fc3f975630e0a7553144e75374a2f75347fec7523b3c6750bd4fa
  | 6, 9 => 0x904c05ed9001bed48fcacf0a8f1046f68e97a4ff8e89fa008e86b0d98e15c06b8d9cd6c78d6fb47a8d40dfab8cbd35948c7662388c5e08418c53d78c8befc70b8be4cc038bd7cfe68bd521648b68dee98b48168d8a74e2968a43d3df8a3a39708a36b65c8a343b478a2cf1638a0c5f1c8a09c78989f7fbc789bd03a7892a7a668908843088d6e5308810dac187d8387787d652e687a2f95b8752edfc86ba0207862573568622a246860377bb8602c54d85ec493485e879b58597c8e48556609f84c5bcaa847bd2248472cb398467802983ff3c1183c28055838f031d83620a03835e00fe834534f082ed9a3b82ed4aff82867ae58204658181dcde9581d8046e
  | 6, 10 => 0xa0d3a6b3a02712c29ffdcb3b9fd7adf39fb6d0a99fa22b259fa14ee39ebac1659ea8009c9dfb7ec59de6a8149dc57b0a9dbcb1a89d86dd349d4a5e299d3b71db9d3204329cf2ee639ce595d49c8bb0799c51ac3e9b77b64a9b5418ef9b4ff8989abbc7df9a1089eb99abb96b99a54ddc999ddcd2998839439947e0269945489398f2bb2898aa4ed798a08e6898367241982f058a97f815c097c4c6ae979f7eae979a744396ece7b896bc75a6966bc4d59653a0bb9635864e95f583119539416994dd9d5393d9dbb493b60d1d92b4c0e891ea4a5d91cd0be191b409b1919d30369186247d916b45ce91069ac190eb91b890a9c5df90798cc49071ac909065cdd9
  | 6, 11 => 0xb2408ca5b235ece8b203236cb19ba598b11c7d80b0c004ebb0631f81b05a173dafd6125faf76c5faaf55dfa6af42f712af170be7ae962dd4addd1872ad9adac9ad95f941ad9546d3ad675019ac939bd2ac2116deac054cbfabf6f5bdab4fa82caa8b451baa771343a9cabb5ba979a88ea97935a2a94c0af5a8ad7202a892be35a8854c88a818b965a7fe29d8a7eb0952a7e4175fa7dc3d9ca7db9f2ca778f5b4a76429e3a74d65bfa6f535a7a6ccb725a6b296d1a5f7f6b0a5d072b3a50537f4a4e1025da4b1836da474c273a437aad2a3e855aea39dc18ea338550fa2b48a9ba24d1cf9a1eb784ca1da96b2a1c4a38da1ae742fa16c3686a12001dea0f4ebbf
  | 6, 12 => 0xc05efdb5c02b3da5c00b4f31c001c384bfc70104bfb1a820bf9efc0abf88a46dbf677cd8be7e781cbe6e3ba0be4f6eb0bdfb91c2bdede5e4bde62241bde274f1bdbf393dbd880497bd733fecbd3900e2bce2782cbcc168acbcaa8a54bca2d123bc24632fbc15134cbbf5bbecbb94fd01bb3478f8ba822b21ba5c6786ba37939ab9d5aae3b9a11e6cb9902437b96d3210b95293fdb8eb28b7b8dc206bb8b4edc8b84cf1a5b8128e84b7b79975b7965c42b7625c80b744529db71c3f82b6c3748ab6b996e1b64f818eb626eda6b5b7bb70b548be64b52dd36db4d2b227b49b07b3b4931f91b440b8feb3f089c7b37579e9b2d94298b2c03144b294cff3b27df39b
  | 6, 13 => 0xd2193652d21458ffd18640c2d1509ca3d13f8310d0d157b6d0a61bdcd070b7e9cff45cc6cf785167cf46d03bcec1e1d5cea30211ce68187cce3e9c92cde71818cdd988accd8a7836cd39c765cc9b3597cc9456b5cc842ac8cc438379cc0743f9cbfdd192cbbbc860cba9b110cb56f506cb36eb97cb196045cab2ec54caafa204c9bf24a8c982c378c96d1838c917ea96c8f05981c8bc95dac8a5e75ac7be72fdc7b99448c775590bc756fa31c73ab6b5c6d504dcc6b58280c68b1a56c62d303cc55acfaac5547d22c4bb4c6fc49b647ac4856fe9c4518414c396190ec29dbc62c2334150c21b61a0c216191dc1faf547c13068fdc0e26b05c06d7b4ec0698e1b
  | 6, 14 => 0xdef4de06debb1409de9ee2e2de9ad4b5de7cc843ddfd62dfddf29c05ddde831bdda3c7b0dda39986dd5f40cadd5826b9dd38391bdcdb3feadc46c688dc16fe87dc07ea83dbad2504db7f85fddb303c9fdada669eda9f7e28da6bc41ed9ee6d5ed979ea61d96e8c28d9530fb2d8ffdf23d8fe9e6cd8faa5b2d8a89942d844ce80d7ee046ed7a900cdd7a0dbc0d7a08a35d78c2da1d78115e9d77a0436d75f1647d7542f0ad733c09ad70574bbd6927b3bd658d7d4d628af5ad6287913d5f1038ad5a4bc6cd5710815d552cbaad544ba16d4d5cdd6d4891d3ed41860b9d40006c2d3e9b7d1d3d71f83d38d051ed2ef5d91d2e23556d2d9a676d2ad1fe8d288d4f6
  | 6, 15 => 0xed54e805ecf4f036eca9d2d2ec945826ec8120f5ec762624ec677a34ec220bedec19ac9cec16c0f4eb887dd4eb739b84ea9aeb45ea95a7b2ea6769ceea280197e9fa1d89e9ee8048e9c68183e98d76cde95c2b17e94453a3e919ed6ee918ca71e8eb3cb1e8d00f99e88e90bce887bb58e8457dafe81543c6e7ea8010e7827e65e74be78ce74429a6e7130469e6ff1954e6d2427de689c3dae6878effe6843cbae610f9a2e5efe1c4e5055f98e4779052e43552a9e432f9a3e412e5d9e3f4c537e3db94ebe3cd7111e3c5437de3a4a286e37b7eb8e34654cee22ade9be1f89aaee1e8a0f2e1e6f625e190cff6e053340ae03dffe2dff03505df679c9adf32bb71
  | 6, 16 => 0xfa9782e8fa4df55efa483469fa2bc86ffa1139a2f9d69477f9d66c4ff9d04ed0f905b447f87fd4adf86aae08f83635d8f826bdbbf82262e4f80b90a3f7e613a2f7d8e8e5f7cee0c7f71b8f6af6f995def6d9ee4ff6d951c1f631182ff60dc387f5f2c7b9f57b493ef5744e06f54eb6f4f4f37ba5f4b6e10ef4ae67abf48d3bcdf45bb99df44f7aa9f449411bf43885fff4070372f3f38cbdf3adac55f38b5671f34f8eabf322a437f2d83771f2baf216f29851f1f27c1c4ef21bc6fef2042ac4f1e63184f1e55a91f1dc9d60f1766fedf1312766f105962af0b03193f09d89fff072c465eff74a55efaa22fbef76984bef644481ef1af435ee333cbbee305f10
  | 6, 17 => 0xffe5ed26ffbb9eb3ff484914fecf3276feb51ee1feb21955fe6d716efe697cd4fe24fcc1fda1a749fd838510fd81f847fd59b9f1fce54d30fc2a3ab4fbdaf30bfbcfd930fb7cd561fb6b3818fafbfd88faaff180
  | 7, 0 => 0x2a888a842a54c5e129ce8d8629af788e29116a512835f8ce2823b51a26cd203e2571ad0f24e27e49242e517f23f7e92422bc7a4a21de4b0821c36011212ac2e4208b28801f1124c81db20a241d13697a1c8c6d131c1307991bd883b619fcdcbd19898e1c18c9ab1716cbddfb15f49f2e158fceae15118c4414bc681a14b23fdf12a2c9fe119ac498117223591147101110334e320fdb77810e7023560dff79080db58e820d8a78630d066b980ca19b180bf0396e0ba2fd160b101f8209c790d6097b2278084d284806fa6a9606a6168f069c1e6a0641460f05eddccc053fdb7b049d523e0352024a0345a2390301517902a5109901cece0d0144182d008b727d
  | 7, 1 => 0x5367cf215319c95e51eabfb351dc9fc34ff25d8b4fd121974caa10e14b8a6aaa4b50a0ad4ae581bd49edb35d49ad0c0e4970cc8e47971c9c476ff34246266215460f770545e89c5645512d7b443e8d71443616d943f4a2eb42be05b742b403ca40c3c81340a89afb3f84ea353f42ac8c3f144ed93eeadb903d3837b33cb8f94d3c62f9e53b576e793b388eb53b28c1d23afda520399bc38338551ee1380f4067374878f83654b14c3645a9003602a4dc35ad773a33ec86d5334b0f2432d8cb4c32b0e35532acd744321432e1316976a1315275c3312b9b143111e8b030e710b830dc03ee3059e93d2ffa94c52fda8cfa2f60ded22db05b7e2ca0dbd52c267a9e
  | 7, 2 => 0x7a752b42794e7baa7857196b7855a13877af344e7620d9db759fbe6d73d43186737400997353b39b71f6c46271d89de471bd70cc70aa25dc704f9b9e6f4ee3266eef96c16eb024076dfce96c6d13ab906cee0d7a6ce020e06c512b576bddd5b86b4aab856b2fc32c6b0cda836a9a7a2868f4ceb268cf3d366837ce9a67d2fe1a67918a2c66e558d16631b1d664cbc27c638866ec62674b94624070e560e5074d60d0de43604338f9603106125fb830db5f507eba5ee478fb5ec168625dc6b40a5c0c24ef5ad8f3495ac8c95f5a60222459dec8c05929e4ca5916ad9958bf552d58808c9958310c3855d9e04755ae57155580c95555659c3d54ce0150539d73c7
  | 7, 3 => 0xa4ddf391a413b06aa3ae2370a30461a09fb6d0a99dfb7ec59db35b619d0893a99c21b0549befbffb9b78b5e79b0231099adb565a9a099c70994ca46b98f2bb2898e7d3eb98cbe07997945ce7979011879774e46f96ac9161967ab9e6964cb5f7958f6af29480ddad93e75aab92f789349252773d915af28d8fcacf0a8f977ff88f6d2d8d8db76d598d8866068d4355498bf6bb2a8aafbc5e8a37eba78a2872cb897f3b748945e20989202c73881ebf3787f7e48887ab65ba86db63a786b488f885e879b5843d2398837dbab68355181c82a57ae6820e193781454d017fa40e6c7ec1478a7df55b907cb1d1a97c62342f7c3a39737c1ba1ea7c1933297b34c34d
  | 7, 4 => 0xcf99e309cf73437fcf0cd2a7cea5639bcd6708c2cc3fac67cae5c4f2caa52767c8a932b8c660f9f5c5bbd83fc5a0ab27c4d7d10ac2ce5cd8c1e0c77ec1b7511fc13068fdc095c867bfd1519dbfbf85dbbdc0bc7ebd5bebfebd1a7810bbbc499cba05fa9ab9e02942b9c6c625b98a0a69b8b5244fb83c4765b79f8e82b751b9acb7009315b64a85efb623ab40b56b9880b51efb52b4d26842b4b73b2ab469ededb37fd439b2fcac0fb2ce1606b0165ac6afeb952caefd55acae223ad8adb9fa1cad1c22b5ad01e400ac6dc0fdac515e29ab028499aa738359aa585641aa0e7879a91e7c5ba892be35a8640d78a8076183a7be4e76a568b28ba56115f2a53a3b43
  | 7, 5 => 0xf3adac55f34f8eabf1ebed43f004eaafee8098a7ee60a65bee03d179ed2fdec6ed1d4acbed0bdcb1ed04d362eccb0e46ec8120f5ec4c3155ebfaccd8eaf55d81ea6291c7e874b84be8457dafe69c076fe62aa995e5926511e5543860e4de95fbe366e958e36264dde35cd0e7e1e8a0f2e1ccd6d3df321008df1b7ab2df16e2f0df139509df0f4657dee86ba8de5a4849de30f886dd291c64dcbcbfbbdc466ec9dc175a6adbe19e49dad67346d8de0600d88393c4d814a70dd7c2ee4fd721471ed6825908d62112c1d5fa3812d5c5554fd4fed372d4bc95c9d3ae3228d3887c6dd3843bbcd2ad1fe8d1e789e0d182b960d0d157b6d08351f3cfd813ffcfc0bdb8
  | 7, 6 => 0xffba396cff78601fff4a4d8cff45136cff34a24cfd811e5cfcffa936fcfb5a7dfc9b85adfc4d7feafb1f86a4fae0e8cefa4cf9fdf7dda331f763b84bf72122fdf6a1ebc0f69f542df5b2ae6d
  | 8, 0 => 0xe9475e4de2354b11d975ad84d37ae575cb56f506a7be4e76a2db35a48151f4be7f3856a26bca2ef0578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x43f7dcdbf5068b5ec3fedb8b43f4f32e94f3f6f543c2f3
  | 5, 0 => 0xc2438c5f0f8b650547e4a5dee74a7d7f6be88b5eccb8a24acca20c1b5e82e393efddc5ea5d6f2e34cc6cc2fc3ffba4652e880fe96e055e551d5417057bc208b5
  | 5, 1 => 0x8042b47a202e7c35ec9522d85c26a421d521b43b4fd6736010cf0cfa42a590de0694116eda24aeb6d5ea4300605a74c520806d0620d1bb50d0680b4ccc20767
  | 5, 2 => 0x2d5e622db48e0cc31a6164410ce555c2a58cdf439306f1015efa4768ee9a2ee2a4586b49e752a2ebc752fca3620106801b04a71ca162e6da7b057b47755e7d0c
  | 5, 3 => 0x2d02f98c41411a2eb43005e1e905526a77637ac905934319421ada80061ecfc66b0a6bc259d9f2e7416c1e06b8f86f412d74ccecc5e6ccfb195065527dcd043b
  | 5, 4 => 0x5241616717ee61b46c2043d8f241a24a5e587f588ec3ea
  | 6, 0 => 0x1c8943b01c520c5c1d5e2cd32d2e16702fb92d435c601b744c21008d0bcb0b1a1c1a06000e40020a621d00413c4f014141992c2d0a026320481c6b4d632a6d03
  | 6, 1 => 0x5b035e0421022500862d046768680b00301caea36341430c1c0043091abd2e8a0c4e19139c2d1e0f7a0c633c001652a74f1c4c2c3c00a2a3684a044b522d5c74
  | 6, 2 => 0xb85842ea30c1a0c2d0358002c00ca1c212130b60b1d48302cb10b1c531c3715436d31140c1c1ca2092d03004f0368012cce00010f4b2eb306a51d2e762d110b
  | 6, 3 => 0x200161a39b4b635148b4034b29431c8c2c9296a3aa1721165c2c2c0c1b0463bf022d74840c15433034c8252034096c01896804260c378d43472d681d1c0c2684
  | 6, 4 => 0x4fa2a37e0b415219190c09462e422d0a4126682a8f2d4f626d1643a73b042e1e0b0366167c3e62000974098d070275419fa3421eb484332c16000c342a410b1a
  | 6, 5 => 0x8330021b06510c3c43be52496dd4910647484803841b2d0b160c335ccb1d099d1c842d73746e1c83581a005e742d151d0b2e631c0b2a0342c7a316430b6366a7
  | 6, 6 => 0x1c5c64a62d1c08626395a2745c06b404002d2c1cad2d5737256874410b430cb62c0f000a0f410b0c2c43c46100000b330c1a2d4f63482a8c2d8d0c02170da8a3
  | 6, 7 => 0x842e0063c8a32c5025062d631a744f00502d094230a372251900306771410fa321161a003a301a02d7001c16431c0a0981b0cb0c322e8d5eb6158fce4168040f
  | 6, 8 => 0x68872a0c1cb70f18000004301117ce87433b418d112d00001517a71f1c6c0c09431ab706190d0cc42d2d060448012c0c793c245a01435b6d4b158f6b1c04cb3b
  | 6, 9 => 0x16d59e0c031a6943bb9a2d0315160b0f047e1c0a302037a3431d261c634bd603063a01087c030c1b0343217421c000741d1d2c040c4e06438d1d0b023700904f
  | 6, 10 => 0x26340b1d96432aa641ab0d2a522a03042d3458b6a20304b10b6358011d432c4f78731a282143430c04371c1a6b202b684f30025e260002014308842e2c6d211a
  | 6, 11 => 0xc0029146b0c0c151d4b2d1c5375a34b41636da3610b33252d1c04a3b44f30d18c1db900410fa38402014d29002c001a041c841a9b1c00010f3b740da34b2d1a
  | 6, 12 => 0x44b1ca3c4115624002c2d000118588d670ab26d2d1d455c4f0c9125cb3c4f1c5a4301057c5768117402332d6b0f082d62046c1a7462310ca02a001b2ca22e4a
  | 6, 13 => 0xa202068d8a0e00031d4e2c2f1c1a6d7c040b00000b1916481401103d1e1a701d7252631c0302ba010db76d1c1668162d0016862d0d1a063c430b0f21ac43a352
  | 6, 14 => 0x58730401a335432b0f2ab0303c63430811160b235e3b0b866c0c6d0054874f190c2d065e0603292daf1ed75c0b642d84898f2b1a1c3c000ccb022a1b8f206e68
  | 6, 15 => 0x924a152ed2333b08394fb4212d6d571643c8243ba21a4a306d1c5ca25d1c61c129411c0c1a01041c0b0900a34b2d97ca3b2111a348bc2b8f5d162c06090c0f2d
  | 6, 16 => 0x11d020d7e8c2d5f0b2a02675c3c2c151d900a260b0b432a4b7492958d372d473363a3034b05ad41a92d432d7400081525160c041a0b021e1d014868004f7961
  | 6, 17 => 0xb7668436d84ba834b1d48331a0a025e3442982d3a
  | 7, 0 => 0x22161e2d04152d021734442c1d340c102e222c383821021e03020b1202311c0d2e000302021c340404002e1c2f2203040b02000d010b1231260203003c170d44
  | 7, 1 => 0x21c112e2e3c0b310d08040d2143271d1e1204430404223100011f26020c382e07012d00270d0022272e0d021e170112010244043102001c2738000000020d
  | 7, 2 => 0x43222d040c342d0c2e220c27000003040d022c0d1e2e38171e1025440d033125042e44160426270d0b02150404371c001702442710060412373100081e024438
  | 7, 3 => 0x22e0d0000010d04151c080c0d38272d152e3117020600440b01003708020202042e170306063804432722161717044402380b041221110d0d022e1204340202
  | 7, 4 => 0xd1c343104222e342700380204120d08013c2e1e443c0411022e0431020b34043c37380d002200260d122d060417044425120c1e310d002e120c2e3435002122
  | 7, 5 => 0x1c0134021217023844080c022d26012d04041d03042e3144001e2e2c020d100034111204153827222710000403080022002d2e02000b0604431c0d0b0e022e0c
  | 7, 6 => 0x273143312e062e000025000006082125020d00
  | 8, 0 => 0x6040606020406020606040206020706060406
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_157 roots_157 6 s ws hint
  | 1 => checkCutEntry dom_350 roots_350 6 s ws hint
  | 2 => checkCutEntry dom_453 roots_453 7 s ws hint
  | 3 => checkCutEntry dom_571 roots_571 5 s ws hint
  | 4 => checkCutEntry dom_593 roots_593 7 s ws hint
  | 5 => checkCutEntry dom_627 roots_627 4 s ws hint
  | 6 => checkCutEntry dom_648 roots_648 8 s ws hint
  | 7 => checkCutEntry dom_649 roots_649 9 s ws hint
  | 8 => checkCutEntry dom_653 roots_653 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_654 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_350 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_571 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_593 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_627 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_648 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_653 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_654 goalM u ys) : RunD dom_654 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_654 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 73 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 202 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 202 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 95 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 23 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 95 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 14 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 0 = true)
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
def RootG (s : Nat) := ((roots_654.map (· &&& dom_654)).sublists.all
  (rootCheck dom_654 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_654 roots_654 goal_654 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_654

theorem low_654 : Lower dom_654 roots_654 goal_654 10 := S_654.noCircuit

def dom_655 : Nat := 0xffffffffffffffff
def goal_655 : Nat := 0xbbabb1a1bb05b105
def roots_655 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_655 : Lower dom_655 roots_655 goal_655 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 9, 25)] (by decide +kernel) (by decide +kernel) low_654

def target (x : Fin 6 → Bool) : Bool := (13523097614295609605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [11, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_655.testBit r.val = true →
    roots_655.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_655.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_655, Avail mask256 roots_655 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_655 hfan 0 roots_655 roots_655 rfl hsup0
  set out := (execN C.gates roots_655).getD C.output 0
  have hout : out &&& dom_655 = goal_655 &&& dom_655 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_655.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_655 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_655 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_655).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_655)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_655).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_655 &&& mask256 = dom_655 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_655 = goal_655 &&& dom_655 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_655, hd63, hout]
  have hncT : ¬ IsConst dom_655 goal_655 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_655 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_655 roots_655 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_655, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_655 roots_655 0 roots_655 from rfl) hwsD
  have hL := low_655 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126971__k11_aux

theorem PEqualNP.Outside.V_meta_126971__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13523097614295609605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13523097614295609605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126971__k11_aux.upper, PEqualNP.Outside.V_meta_126971__k11_aux.lower⟩
