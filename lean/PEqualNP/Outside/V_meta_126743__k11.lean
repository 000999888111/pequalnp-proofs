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
namespace PEqualNP.Outside.V_meta_126743__k11_aux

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

def dom_84 : Nat := 0x500050005000500
def goal_84 : Nat := 0x500000004000400
def roots_84 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_84
def pairsG : List (Nat × Nat) := [(24, 26), (24, 56), (40, 56), (8, 10), (42, 58), (42, 10), (24, 58), (8, 26), (40, 58), (8, 56), (42, 56), (24, 10), (42, 26), (40, 10), (8, 58), (40, 26)]
def r1sG : List Nat := [0x18, 0x18, 0x28, 0x8, 0x2a, 0x2a, 0x18, 0x8, 0x28, 0x8, 0x2a, 0x18, 0x2a, 0x28, 0x8, 0x28]
def r2sG : List Nat := [0x1a, 0x38, 0x38, 0xa, 0x3a, 0xa, 0x3a, 0x1a, 0x3a, 0x38, 0x38, 0xa, 0x1a, 0xa, 0x3a, 0x1a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a0a0a0a]
def goalM : Nat := goal_84 &&& dom_84
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdecadb0374e3af66
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000000000140000001400000200020002000200100010001000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb53408431430ebcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4756d7d7f9f90606
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_84 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_84 goalM u ys) : RunD dom_84 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_84 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_84.map (· &&& dom_84)).sublists.all
  (rootCheck dom_84 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_84 roots_84 goal_84 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_84

theorem low_84 : Lower dom_84 roots_84 goal_84 4 := S_84.noCircuit

def dom_85 : Nat := 0x505050505050505
def goal_85 : Nat := 0x500000004040404
def roots_85 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_85 : Lower dom_85 roots_85 goal_85 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 48, 56)] (by decide +kernel) (by decide +kernel) low_84

def dom_91 : Nat := 0x505000005050000
def goal_91 : Nat := 0x500000004040000
def roots_91 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_91
def pairsG : List (Nat × Nat) := [(24, 26), (24, 56), (48, 56), (50, 58), (16, 18), (50, 18), (24, 58), (16, 26), (48, 58), (16, 56), (50, 56), (50, 26), (48, 18), (24, 18), (16, 58), (48, 26)]
def r1sG : List Nat := [0x18, 0x18, 0x30, 0x32, 0x10, 0x32, 0x18, 0x10, 0x30, 0x10, 0x32, 0x32, 0x30, 0x18, 0x10, 0x30]
def r2sG : List Nat := [0x1a, 0x38, 0x38, 0x3a, 0x12, 0x12, 0x3a, 0x1a, 0x3a, 0x38, 0x38, 0x1a, 0x12, 0x12, 0x3a, 0x1a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x323232121212]
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4b3f1694b71b3c5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000000140000001400000202000002020000101000001010000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d2c20430c28f3d7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x474ecfcff9f90606
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_91.map (· &&& dom_91)).sublists.all
  (rootCheck dom_91 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_91 roots_91 goal_91 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 4 := S_91.noCircuit

def dom_208 : Nat := 0xa000a000a000a
def goal_208 : Nat := 0x2000000000008
def roots_208 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_208
def pairsG : List (Nat × Nat) := [(33, 49), (1, 3), (17, 49), (35, 3), (51, 49), (19, 3), (1, 49), (33, 3), (17, 3), (19, 49), (35, 49), (51, 3)]
def r1sG : List Nat := [0x21, 0x1, 0x11, 0x23, 0x33, 0x13, 0x1, 0x21, 0x11, 0x13, 0x23, 0x33]
def r2sG : List Nat := [0x31, 0x3, 0x31, 0x3, 0x31, 0x3, 0x31, 0x3, 0x3, 0x31, 0x31, 0x3]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x131313030303, 0x232323030303, 0x333333030303]
def goalM : Nat := goal_208 &&& dom_208
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1b575587
  | 3, 0 => 0xecaa0a63dd751ee1d39eae77c2dd44cbb9cdff24ac5ef7e78f7fd5fb7cae667c7c2f32816ec84a62598200e14f34c37f4987f4ac478a4f594392264e386c494337fad050269b018e22cea3b921080ee21dd30e8a1dc0315d1d21d4e61bc28c0a1a39a3f40e5a27690de1768d093ce230073f3cdd065bbecc02ef0e65
  | 4, 0 => 0xf59984d3e91a7011e36da13ed58e708ccc7babe8c32297debba26daab9769cf8b4570462a0b3e89999e9aa1a975ad48f95e1ba878f7fd5fb8382ea5782d785627d2ab68f7d21f2e97b2d113c75ef308f740bf1e66e5f2313695620596869b8205f0f76f2599e979e555f82fb53e668f34f34c37f4987f4ac47949576478a4f5943d0be054337d7db3e1b2b8c38a5e0e6372a119a36a83b9333b9b58e2bc7b2cb2965828d1dc0315d1bccd227141a92f81253683d11b50bc60e5a27690cde1d97093ce23007f1f23f0077a268
  | 5, 0 => 0xc32297de8f7fd5fb7d21f2e94f34c37f4987f4ac3e1b2b8c38a5e0e6
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8132
  | 3, 0 => 0x6d330e378938db40e368b38d31ce359334c80cda4c3395320db4c437db4ce769336cb0ce56cb38db5ce17d33
  | 3, 1 => 0x2765332c80ce3488369344e165339d92ce36d338dc4cdb54236d40cdb4c138db2cdb4c3395b4ce68533
  | 4, 0 => 0x8db4c346d32c349636d348db4c549236d349e36d3401320338d320646d94d149a34c849a3693401f6d338d3203401b2c338d320548db4cd4
  | 4, 1 => 0x75b4c348db64b46d94c348db4c048e24c849a36d148de6cb48e24cf48e26cb40236cb301b4c338db4c640256d339a36cf48db2ca49a36d34
  | 4, 2 => 0x8db69348db61348db4cf49e38934a236d348db65348d84c848de6d348d33c848db2c840236d338db4ca48db3cb46d33c348db4cb495b4cf4
  | 4, 3 => 0x8db4ce49e36cb49db4c34
  | 5, 0 => 0x8db4cf40236d338db4cb40236cb301b4c339a36d348db4c34
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x800000008000080000000000002000a0002000a2000a000000002000200020002200020000000020000000200000000a0000000a0000a000000080000a00000000000080000000800002000a000a00000000a000a0000000080008000000002000a0000000020002
  | 1 => 0xa000800000000a0002000a0002a0000000a000aa0000000a0002a0000000a0000a000000080000a0000000000008000a0008000a8000a000800088000a0000000a80008000a000a80008000a00088000800080008800080000000880008000000008000000080008
  | 2 => 0xa000a000a0008a000a000a0000a000a00080008a000a00080000a000a0000000aa000a00000000a0008000a0008a0008000a0000a000800080000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa308105cf4891c70811044cb4894894083e7366220146146
  | 1 => 0xc18bf7b76b76b34a30810efbeb9cdbf7ef3ce38c18c18a30
  | 2 => 0xfbdfbdeb9eb9cdbc99f3cf3ce38
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfff6556556556559aa9aa0009aa9aa9aa9aa9aa000
  | 1 => 0x655655fff6556556556559aa9aa9aa9aa9aa9aa9aa0009aa
  | 2 => 0xfff655fff655fff655fff655655
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 41 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 41 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 41 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 41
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_208 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_208 == dom_208) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_208 goalM u ys) : RunD dom_208 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_208 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 31 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 31 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 51 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 51 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_208.map (· &&& dom_208)).sublists.all
  (rootCheck dom_208 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_208 roots_208 goal_208 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_208

theorem low_208 : Lower dom_208 roots_208 goal_208 6 := S_208.noCircuit

def dom_221 : Nat := 0xa000a000a000a00
def goal_221 : Nat := 0x200000000000800
def roots_221 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_221
def pairsG : List (Nat × Nat) := [(41, 57), (9, 11), (25, 57), (27, 11), (43, 11), (59, 57), (9, 57), (25, 11), (41, 11), (43, 57), (27, 57), (59, 11)]
def r1sG : List Nat := [0x29, 0x9, 0x19, 0x1b, 0x2b, 0x3b, 0x9, 0x19, 0x29, 0x2b, 0x1b, 0x3b]
def r2sG : List Nat := [0x39, 0xb, 0x39, 0xb, 0xb, 0x39, 0x39, 0xb, 0xb, 0x39, 0x39, 0xb]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x1b1b1b0b0b0b, 0x2b2b2b0b0b0b, 0x3b3b3b0b0b0b]
def goalM : Nat := goal_221 &&& dom_221
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5038c99d
  | 3, 0 => 0xfde85f77cad8fb85c0f6ff4ab555ab3794b5cc4d8d5586068b111eb38386d3267ec9e14f75d9f5d670a31e4357737f7c56634eb455c1b1234d7fb6124c5a39b149f779ad39fb5ff33777b8f035e465cf2e87cd772494040d2294cd67228aa53f1dd7db90108326520f1126550c8688150a90bb10090fb6ad084927a9
  | 4, 0 => 0xe8c669c5e43a9e8de2d3eb74c25fc372bdd2bda1bc3fb241a1eb438ea0a109039b81c31598e604f094291319940d00f5933f95708e82a3998386d3267fd26a897ec9e14f71c3a36b70a31e4368d3b7f25fba9f9d5e49f3285a14301d59b42808572a9374512444a44db42b504d7fb6124cd6eaba4bf7c5044747a55447307b3a3ad0766d391410213777b8f02e87cd772494040d1c99e6d71b1098011b0d6ad019d2adfb1158b6ae10d19dac0e6edda80da50dd209b1ebd10995d9ad084ecc7705e7f9920391daa00298f2eb
  | 5, 0 => 0x71c3a36b70a31e434cd6eaba47307b3a391410213777b8f02494040d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7932
  | 3, 0 => 0x9584ce55cb38d74ce14c8385324e17d338594ce160b38d92cd84c2385a4ce1654365344e14c7385310d94023
  | 3, 1 => 0x255d332c808e1650385c28dd4cf391f4cd94cd384b20d320237d308e164b37dd4cd9502365500dd6533
  | 4, 0 => 0x217d3302165338594cc485c64b496465348594c14853206485961348595cb48594ca46574c248574cf496164b486064f49594c248594c34
  | 4, 1 => 0x85f65348604c8492164f485348848592ca4921613485f4d248564c8401d653386065348532c8465308048594d2485959348594cb40214c83
  | 4, 2 => 0x8595d348592c8496165348a16534853202485b653486064b48194c248604cf485948b465348240212c838594ce401320238594c8402164b3
  | 4, 3 => 0x8594c549a165346d94c24
  | 5, 0 => 0x8594c8402164b386065348594d248594cb40214c830216533
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000000080000008000000000000002000a000000000020002000a000a002000200020002002000000020000000000a0002000a000000a0000000a000000a00000008000000a0000000000000080000000800000020000000a0000002000000020000000000a000a0000000000a000000000000008000800
  | 1 => 0xa0008000a000000a00080008000000a00080000000000a0002000a000200a0000000a000a00a0000000a000200a0000000a000000a00000008000000a000000000000008000a0008000a0080008000a000a0080008000a00080080008000800080080008000000000080000000a000a00800000008000800
  | 2 => 0xa000a000a000800a000a000a000000a000a0008000800a000a0008000000a000a0002000200a000a0000000000a0008000a000800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc288203115cf1c70843d73533113112101431434ce48c408
  | 1 => 0xebce38a30defceeceecacc28820f7befeebce38a30ceec28
  | 2 => 0xfbdfbdf39f39bf7b31ebc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x665fff66566599a99a99a00099a99a00099a00099a
  | 1 => 0x665665665665fff66566566566599a99a99a99a00099a99a
  | 2 => 0xfff665fff665665665fff
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 39 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 39 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 39 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 39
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_221 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_221 == dom_221) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_221 goalM u ys) : RunD dom_221 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_221 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 31 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 31 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 51 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 51 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_221.map (· &&& dom_221)).sublists.all
  (rootCheck dom_221 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_221 roots_221 goal_221 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_221

theorem low_221 : Lower dom_221 roots_221 goal_221 6 := S_221.noCircuit

def dom_231 : Nat := 0xa0a0a0a0a0a0a0a
def goal_231 : Nat := 0x202000000000808
def roots_231 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_231
def pairsG : List (Nat × Nat) := [(33, 49), (41, 57), (9, 11), (1, 3), (25, 57), (17, 49), (27, 11), (43, 11), (59, 57), (35, 3), (51, 49), (19, 3), (33, 57), (1, 11), (9, 57), (17, 57), (1, 49), (41, 49), (19, 11), (35, 11), (33, 3), (25, 11), (41, 11), (43, 57), (51, 57), (17, 3), (19, 49), (9, 3), (35, 49), (25, 49), (27, 57), (59, 11), (51, 3), (43, 3), (59, 49), (27, 3), (1, 57), (17, 11), (33, 11), (35, 57), (19, 57), (9, 49), (41, 3), (51, 11), (25, 3), (27, 49), (43, 49), (59, 3)]
def r1sG : List Nat := [0x21, 0x29, 0x9, 0x1, 0x19, 0x11, 0x1b, 0x2b, 0x3b, 0x23, 0x33, 0x13, 0x21, 0x1, 0x9, 0x11, 0x1, 0x29, 0x13, 0x23, 0x21, 0x19, 0x29, 0x2b, 0x33, 0x11, 0x13, 0x9, 0x23, 0x19, 0x1b, 0x3b, 0x33, 0x2b, 0x3b, 0x1b, 0x1, 0x11, 0x21, 0x23, 0x13, 0x9, 0x29, 0x33, 0x19, 0x1b, 0x2b, 0x3b]
def r2sG : List Nat := [0x31, 0x39, 0xb, 0x3, 0x39, 0x31, 0xb, 0xb, 0x39, 0x3, 0x31, 0x3, 0x39, 0xb, 0x39, 0x39, 0x31, 0x31, 0xb, 0xb, 0x3, 0xb, 0xb, 0x39, 0x39, 0x3, 0x31, 0x3, 0x31, 0x31, 0x39, 0xb, 0x3, 0x3, 0x31, 0x3, 0x39, 0xb, 0xb, 0x39, 0x39, 0x31, 0x3, 0xb, 0x3, 0x31, 0x31, 0x3]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x131313030303, 0x1b1b1b030303, 0x232323030303]
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 2 => 1
  | 3 => 23
  | 4 => 42
  | 5 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x468c1365
  | 3, 0 => 0xcf3ed4dfbf0db95db7eb19a19f64eaf38ec6c9aa8bff80fe80f18f2d590e7b603f26686f3262a3fd312c5baa30a99e2627e3f6e2258c4e7924d1717324c31b0117d8913311935caf0d22a4a408c25a4907be6c6a040eefed017d73e3
  | 4, 0 => 0xe8607613e34cfe1edd616da0d6496bcad551b1d3ce2a4998c63ab5f9b3b72a2cb2da1749b22b7906afdf98a9adc4fc09a86cd3eaa06b1eaa8ff719fa8f5d28c08435a78881a96b7a7ffa4658774b8fb265fed2b85ee2149859dde8ba56dd91354fd2f26041c0979e3065fd49294002c927657615250dcdac22941e18166bea7a1495504a10e9d2000eb2b05c0ca5ed170a04a3c6079902ae06938e2a04c9ccf300e47aa500b4cf91
  | 5, 0 => 0x8c6889496e9aa73a5cf06e293b55e6821bfc534d0bd463de
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8152
  | 3, 0 => 0x6d500db543385954e354b38dc54df55037d524e17d538d824e554938db44e36d636d518df6cd38e134e58953
  | 3, 1 => 0xd24438de28db5c139da54db55238d424e764d3
  | 4, 0 => 0x6d54c448db54a46d540446d524448db54e48d524748dd6d548db34c489b54446d955348df6d548de6d548e26d34023349399b55348db5454
  | 4, 1 => 0x9e389548d954949e36cd46d510248db64d401f6d539a36cd40256d538de6cd48db5d548db54848db54148e16d54015244392354946d75444
  | 4, 2 => 0x95b5504a236d5489f6d5499b54448db40d49a36d349e354948db34448db54f48d53494
  | 5, 0 => 0x2354930236cd38db55048db54448db54d49a36d54
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000000000002020a0a02020a0a20202020202020220202020000000020200000a0a00002020000020200000000a0a00000a0a0000a0a0000000000008080000080800002020a0a0a0a00002020000020200000000a0a0a0a00000000a0a080800000000a0a0000000000008080808000000002020a0a
  | 1 => 0xa0a080800000000a0a02020a0a0202a0a00000a0a0a0aa0a00000a0a0202a0a00000a0a0000a0a000008080000a0a0000000000008080a0a0808080880808080a0a0a0a80808080a0a080880808080808080880808080000080880808080000000080800000a0a0a0a808000008080808808000008080000
  | 2 => 0xa0a0a0a0a0a0808a0a0a0a0a0a0000a0a0a0a08080808a0a0a0a08080000a0a0a0a00000a0aa0a0a0a00000000a0a08080a0a0808a0a08080a0a0000a0a080808080000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x88058100050056f23afbf2bf16702a73f03f04400052100331286624887010202220803046d218db728f44c210da128340821088028037786e77f87f06500853700f33386e25e87c31286624887031286624887021084404084012302a21e03c
  | 1 => 0xc88791880780bf7def77fd7fbb3def25ed7cbb3def25ed7cb92de7248d70a90dc5040d40880581000500edcfd5de1fc3fbbfffadeffcf9aff7ac8ff0e98fd58c0fc0c88791880780c88791880780bb3def25ed7ca90dc5040d40a90dc5040d40
  | 2 => 0xfdeff7fe9ff3fdeff7fe9ff3edcfd5de1fc3edcfd5de1fc3ced799db778fccc791da1783f9aff7ac8ff0f9aff7ac8ff0e98fd58c0fc0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffffffffff63947583d53363947583d53363947583d53363947583d5339c6b8a7c2acc0000000000009c6b8a7c2acc9c6b8a7c2acc0000000000009c6b8a7c2acc9c6b8a7c2acc0000000000009c6b8a7c2acc9c6b8a7c2acc
  | 1 => 0x63947583d53363947583d533ffffffffffff63947583d53363947583d53363947583d53363947583d5339c6b8a7c2acc9c6b8a7c2acc9c6b8a7c2acc9c6b8a7c2acc9c6b8a7c2acc0000000000009c6b8a7c2acc9c6b8a7c2acc000000000000
  | 2 => 0xffffffffffff63947583d533ffffffffffff63947583d533ffffffffffff63947583d533ffffffffffff63947583d53363947583d533
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d0108023005200000284000006100000084000000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 41 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 41 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 41 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 41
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf63963908f5d28c08c68894981a96b7a6e9aa73a
  | 4, 0 => 0xf63963903b55e6822b02ffc91bfc534d
  | 5, 0 => 0xf63963902b02ffc9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8a9
  | 4, 0 => 0xc1
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_208 roots_208 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_208 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_231 == dom_231) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_231.map (· &&& dom_231)).sublists.all
  (rootCheck dom_231 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_231 roots_231 goal_231 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_231

theorem low_231 : Lower dom_231 roots_231 goal_231 6 := S_231.noCircuit

def dom_387 : Nat := 0xc000c000c000c00
def goal_387 : Nat := 0x400000004000c00
def roots_387 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_387
def pairsG : List (Nat × Nat) := [(42, 58), (42, 10), (27, 11), (43, 11), (27, 26), (59, 58), (42, 11), (27, 58), (42, 26), (43, 58), (43, 10), (59, 11), (27, 10), (59, 26), (43, 26), (59, 10)]
def r1sG : List Nat := [0x2a, 0x2a, 0x1b, 0x2b, 0x1b, 0x3b, 0x2a, 0x1b, 0x2a, 0x2b, 0x2b, 0x3b, 0x1b, 0x3b, 0x2b, 0x3b]
def r2sG : List Nat := [0x3a, 0xa, 0xb, 0xb, 0x1a, 0x3a, 0xb, 0x3a, 0x1a, 0x3a, 0xa, 0xb, 0xa, 0x1a, 0x1a, 0xa]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b0a0a0a, 0x2a2a2a0a0a0a, 0x2b2b2b0a0a0a]
def goalM : Nat := goal_387 &&& dom_387
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6d40e93e224ea8ac34e10d335c4f9f20ed93e0a0a3d01fb
  | 4, 0 => 0xa3d01fb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3427aa3d59fb0ec07ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c000000c000c0000000000c0000000c0000008000800080008008000000080000004000400040004000000c0000000c0000000000c000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffef6bb8b4febcb8b40143474b1094
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63b102a163b1084c0000f7b39c4efd5e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_387 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_387 goalM u ys) : RunD dom_387 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_387 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_387.map (· &&& dom_387)).sublists.all
  (rootCheck dom_387 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_387 roots_387 goal_387 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_387

theorem low_387 : Lower dom_387 roots_387 goal_387 5 := S_387.noCircuit

def dom_388 : Nat := 0xc0c0c0c0c0c0c0c
def goal_388 : Nat := 0x400000004040c0c
def roots_388 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_388 : Lower dom_388 roots_388 goal_388 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c00, 50, 58)] (by decide +kernel) (by decide +kernel) low_387

def dom_395 : Nat := 0xc0c00000c0c0000
def goal_395 : Nat := 0x400000004040000
def roots_395 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_395
def pairsG : List (Nat × Nat) := [(50, 58), (50, 18), (19, 18), (27, 26), (59, 58), (19, 26), (27, 58), (50, 26), (51, 58), (51, 18), (27, 18), (59, 26), (19, 58), (51, 26), (59, 18)]
def r1sG : List Nat := [0x32, 0x32, 0x13, 0x1b, 0x3b, 0x13, 0x1b, 0x32, 0x33, 0x33, 0x1b, 0x3b, 0x13, 0x33, 0x3b]
def r2sG : List Nat := [0x3a, 0x12, 0x12, 0x1a, 0x3a, 0x1a, 0x3a, 0x1a, 0x3a, 0x12, 0x12, 0x1a, 0x3a, 0x1a, 0x12]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x131313121212, 0x1b1b1b121212, 0x323232121212]
def goalM : Nat := goal_395 &&& dom_395
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7d436ea5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c0000000c000000808000008080000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ae4e62c7f7c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4545cfc8000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_395 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_395 goalM u ys) : RunD dom_395 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_395 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_395.map (· &&& dom_395)).sublists.all
  (rootCheck dom_395 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_395 roots_395 goal_395 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_395

theorem low_395 : Lower dom_395 roots_395 goal_395 4 := S_395.noCircuit

def dom_475 : Nat := 0xf000f000f000f
def goal_475 : Nat := 0x200000004000c
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_475 : Lower dom_475 roots_475 goal_475 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 18, 19)] (by decide +kernel) (by decide +kernel) low_208

def dom_484 : Nat := 0xf0000000f0000
def goal_484 : Nat := 0x2000000040000
def roots_484 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_484
def pairsG : List (Nat × Nat) := [(48, 49), (17, 49), (16, 18), (50, 18), (19, 18), (51, 49), (16, 49), (17, 18), (19, 49), (48, 18), (50, 49), (51, 18)]
def r1sG : List Nat := [0x30, 0x11, 0x10, 0x32, 0x13, 0x33, 0x10, 0x11, 0x13, 0x30, 0x32, 0x33]
def r2sG : List Nat := [0x31, 0x31, 0x12, 0x12, 0x12, 0x31, 0x31, 0x12, 0x31, 0x12, 0x31, 0x12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x131313121212, 0x323232121212, 0x333333121212]
def goalM : Nat := goal_484 &&& dom_484
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 45
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x38fbada1
  | 3, 0 => 0xf8353b26e22bca48e13c790ad544c1bacd80d877bf3b50dcbab10d70a4a79c92a0bbd4a39fbb31829f58f9cb8ab263c587f671027a1254dd701eaf7b61569c4951d9716b4dbdb3774be06b51484c8872480e9c6b45b6005f37bff3ad324317942b5f6cfd14f25d7e10cbb8b30f529e2808f18fbd042cf276
  | 4, 0 => 0xf8353b26f6d31b6de59584d0e4127f43e22bca48d544c1bad36aac9bd13a2753cfdfd780c2a50b64c094328abf3b50dcb8376d68aec1c70eae49ade7a4b7d1eba4a79c92915ce6c58ab263c58730696769471aa54fc81a8d4845792046cb7a294656a139324317942bd7fd092af6d24a284615ed283a64d926b1e52f236d77f81e55200d1c4c817a19c394d918b35c5217f411a217efd96c171c56e915ce8c2b141a80f3123ca50f0d64071a080658de0702f8af
  | 5, 0 => 0xe22bca48bf3b50dc15ce8c2b123ca50f0d64071a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7172
  | 3, 0 => 0x6d728d74c338174ce15d236d73cdf74735d340d74c6385e5cdf75737d64cdf68837d628dd5c4375744df6133
  | 3, 1 => 0x7d31cdf5d3361310d31c4389744d74c4328710d728436d31cdf5c5389b5cdb5d338972cd74cc3
  | 4, 0 => 0x7d74d247d754a47d31c445d54c4491f5d347d74c748df55345d54d147d74c145d328447d74cf48e25d347de5d347d74c445d310247d74d14
  | 4, 1 => 0x8df5d245d44c447dd5d3401728437dd5d5401b5d337d7289489f5d347de55347d74ce47d74cd48974c4401f75737d33c747d74c247de4c74
  | 4, 2 => 0x1f4c735d31c447d95d345d3444401f5d330131c437de5cf47d751347d74c046574c448df5ca40174c438d74c44
  | 5, 0 => 0x1f5d330174c437d74cf47de5d347d74c44
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x800000008000080000000000007000000070000700000000000050000000f0000500000005000050000000000004000000040000300000003000010000000f0000100000005000000000000f000000000000e000000000000c000000000000a00000000000030000
  | 1 => 0xf000000000000e0000000e0000e0000000a0000e000000080000e000000000000d0000000d0000c0000000f0000c0000000e0000c0000000c0000c000000040000c000000000000a0000000f0000a0000000a0000a000000080000a00000000000080000000f0000
  | 2 => 0xf0000000e0000f0000000c0000f0000000a0000f000000080000f000000010000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9308206cf6097df64d6094082c73d72451d61921101920c6
  | 1 => 0xe29dbadbad38c28f7ddfedbad38c28c289f69b29308209f6
  | 2 => 0xfbbf39fbbf39e6d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfff563a9ca9c000a9c563a9ca9ca9ca9ca9c000000
  | 1 => 0x563fff563563563a9ca9ca9ca9ca9c000fff563563563a9c
  | 2 => 0xffffff563563563
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 37 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 37 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 37 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 37 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 37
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_484 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_484 == dom_484) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_484 goalM u ys) : RunD dom_484 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_484 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 30 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 30 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 z4_24)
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
def RootG (s : Nat) := ((roots_484.map (· &&& dom_484)).sublists.all
  (rootCheck dom_484 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_484 roots_484 goal_484 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_484

theorem low_484 : Lower dom_484 roots_484 goal_484 6 := S_484.noCircuit

def dom_492 : Nat := 0xf000f000f000f00
def goal_492 : Nat := 0x700000004000c00
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_492 : Lower dom_492 roots_492 goal_492 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 26, 27)] (by decide +kernel) (by decide +kernel) low_221

def dom_502 : Nat := 0xf0000000f000000
def goal_502 : Nat := 0x700000004000000
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_502
def pairsG : List (Nat × Nat) := [(24, 26), (24, 56), (25, 57), (27, 26), (59, 57), (59, 58), (24, 58), (24, 57), (25, 56), (27, 58), (25, 26), (27, 57), (59, 56), (59, 26), (25, 58), (27, 56)]
def r1sG : List Nat := [0x18, 0x18, 0x19, 0x1b, 0x3b, 0x3b, 0x18, 0x18, 0x19, 0x1b, 0x19, 0x1b, 0x3b, 0x3b, 0x19, 0x1b]
def r2sG : List Nat := [0x1a, 0x38, 0x39, 0x1a, 0x39, 0x3a, 0x3a, 0x39, 0x38, 0x3a, 0x1a, 0x39, 0x38, 0x1a, 0x3a, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b1a1a1a, 0x3b3b3b1a1a1a, 0x3b3b3b383838]
def goalM : Nat := goal_502 &&& dom_502
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd7ee84f1297e5a01
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c0000000c000000a0000000a000000500000005000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030ba38ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbf666690894f76b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_502 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_502 goalM u ys) : RunD dom_502 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_502 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_502.map (· &&& dom_502)).sublists.all
  (rootCheck dom_502 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_502 roots_502 goal_502 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_502

theorem low_502 : Lower dom_502 roots_502 goal_502 4 := S_502.noCircuit

def dom_507 : Nat := 0xf000f000f000f00
def goal_507 : Nat := 0x700000004000c00
def roots_507 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_507
def pairsG : List (Nat × Nat) := [(24, 26), (41, 57), (9, 11), (24, 56), (40, 56), (25, 57), (8, 10), (42, 58), (42, 10), (27, 11), (43, 11), (27, 26), (59, 57), (59, 58), (24, 58), (8, 26), (40, 58), (24, 57), (40, 57), (8, 56), (8, 11), (9, 57), (9, 10), (42, 11), (42, 56), (25, 11), (25, 56), (41, 11), (43, 57), (41, 56), (27, 58), (25, 26), (24, 10), (42, 26), (43, 58), (40, 10), (27, 57), (43, 10), (59, 11), (59, 56), (27, 10), (59, 26), (8, 58), (8, 57), (40, 26), (41, 58), (9, 56), (24, 11), (42, 57), (40, 11), (9, 26), (25, 58), (25, 10), (27, 56), (43, 56), (41, 10), (43, 26), (59, 10), (9, 58), (41, 26)]
def r1sG : List Nat := [0x18, 0x29, 0x9, 0x18, 0x28, 0x19, 0x8, 0x2a, 0x2a, 0x1b, 0x2b, 0x1b, 0x3b, 0x3b, 0x18, 0x8, 0x28, 0x18, 0x28, 0x8, 0x8, 0x9, 0x9, 0x2a, 0x2a, 0x19, 0x19, 0x29, 0x2b, 0x29, 0x1b, 0x19, 0x18, 0x2a, 0x2b, 0x28, 0x1b, 0x2b, 0x3b, 0x3b, 0x1b, 0x3b, 0x8, 0x8, 0x28, 0x29, 0x9, 0x18, 0x2a, 0x28, 0x9, 0x19, 0x19, 0x1b, 0x2b, 0x29, 0x2b, 0x3b, 0x9, 0x29]
def r2sG : List Nat := [0x1a, 0x39, 0xb, 0x38, 0x38, 0x39, 0xa, 0x3a, 0xa, 0xb, 0xb, 0x1a, 0x39, 0x3a, 0x3a, 0x1a, 0x3a, 0x39, 0x39, 0x38, 0xb, 0x39, 0xa, 0xb, 0x38, 0xb, 0x38, 0xb, 0x39, 0x38, 0x3a, 0x1a, 0xa, 0x1a, 0x3a, 0xa, 0x39, 0xa, 0xb, 0x38, 0xa, 0x1a, 0x3a, 0x39, 0x1a, 0x3a, 0x38, 0xb, 0x39, 0xb, 0x1a, 0x3a, 0xa, 0x38, 0x38, 0xa, 0x1a, 0xa, 0x3a, 0x1a]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x1b1b1b0a0a0a, 0x2a2a2a0a0a0a, 0x2b2b2b0a0a0a]
def goalM : Nat := goal_507 &&& dom_507
def NN : Nat → Nat
  | 3 => 1
  | 4 => 67
  | 5 => 124
  | 6 => 23
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9f36d594
  | 4, 0 => 0xf2fe9db5f18d4228eaa74b68e9ef59ade9b1d9d8e5ad6a31e262181be02846b1de529884d5742bcec7faafc9bfb404a7be69c540bd54b489bc13fc38b9b5c896b783ce80b5ecf1abb52e0578aec50a4dad5203f1a7df138da760aad8a55a74faa1438c7ea12b38ac9a4541ec95d6e066942061aa7d2555d2733417a96b9b8b606a68748c687bf0a568126a4e66fba854668d849864dde51a63993331606ff7fc5d57dd0f5c6766a65c411b155b0e7e7759943efe531dc700525243274fc11c884f50e1a04ef7b7854560b1593ef6dc863c2b09d03b1447d6270f2761237124fc1130729f10bd182c0f9343a80be7b0c50a4a7bdf091d6fbd079db3e904072ee1
  | 4, 1 => 0xffaf80d4fe98bedaf38eb441
  | 5, 0 => 0x732cd25772d304c86ffc91a26ed94d416db3b1ea6c9ceff066c76a2f6415de116253b4a0623dd7fd5fe1736f5ed981835e67eabc5d5128c25d2fe7515b57e13d57f38ac357a3f02d56c6ec26568d2e335292649a4fe0f5664fc290654cce18024c7db0d64a00e71f480753164597ba163d5bf1b3380282f73675faf3311c8c3730f620a92da2591a2d396c6a2ba144c32b5a50a928819e7d26bc625a265375aa252ade2924b6832323591dca22425bd020dc54131fc592191f1459101e44e7691c73270a1c305b731b5c6510175647fe171200e1167035cb124c16140f8a3f0b0f58bd6e0b9b150a0b1c2cec0a2d7d6a06656283015519f00151d9ba00d13cdb
  | 5, 1 => 0xff7f6bc3fac80f6dfa2d3292f9167098f6084033f3e218adf3473bd2f23079d8e9c12fbde2fd352ee1000471daee5687d9d7948dd9c2b5e4d6e9f2acd4933758d33c249ad2dcbf24cff1dd8ccc782a0bcb080d86c90be6ccc88d7e17c7829371c66bd177c42216c6c09c9cb1bf85dab7bc229627b8396ce2b703b3a5b53c9f67b263d099b1df38c9b1860eaeb1537622b118d07ab0fd884eafe6c654af015b76adea997caaf94209aaa017eeaa32d9baaa17918ea900cf94a7a9435a9dbe3bb69d847dc39c08e5009b3d612797e5f2ba96d844f696ae9e269522ee4094576a67867c701b7d760da773c30f427382e6b0
  | 6, 0 => 0xfb4eee99f952c1c1f468f7d9beeb0ef5b8051835a8b95107a1f55678836aab3c7c84b47c77f3bf65710dc8a56daa84156b2dba5e66c48d55447e98dd3d98a21d253fbcd21b5a05d11a4343d714740f11135d4d1711d3f9bc0aee02fc
  | 7, 0 => 0x65ab6c1c5ec5755c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3a9d73
  | 4, 0 => 0x359dc3100be77054035b973500d6e682403560d2900b9834540359d42900b674c5402e9e48100d6748a403ab674d00eae9dc402e9e44d00df5b984035a532900d6e9db4
  | 4, 1 => 0x3cb674d00d6b9df40359d92900ba76454035ba75d00ba74c4402768a1535ba74ce50359d82900ba7745402e9d81500d6e9d2402b9e57100eae9d94035ae76500d674c94
  | 4, 2 => 0x2e9d30500ba7585403a9d3290080d28540359d621004cd2854035b9f3500eae9de4035ae75900ba3805402e8d31500d5634a40359e25d00ba77c54039ae771009d62854
  | 4, 3 => 0x2e9d31900ba7810402e9d34100d6b70d40359d52900d6e8d340359d32d00d6e58d403ab9335009dc28540329d32900ae7705402e9e00500d6c9da403a9e02900d676ca4
  | 4, 4 => 0xd5c34a402e70d1500b9a1424
  | 5, 0 => 0xd6b9d32978d6e9da5bab9d31575ba795c5d6e9da2975ba78025032ba74d35ba74c25ba89d31575ba76855035ae77137d6e4cd503aba78100d6e9d64d6eae76975ba789c5
  | 5, 1 => 0xe75ba771759e02855d6e9e18175c2e4cd5df5ba74d759d32885d674ca1575ba78535d6e9e00d75ba74c05d6b9e0296eae780550359dc2900ba77054d6e9d62975ba74c35
  | 5, 2 => 0xf35ae74d7bd674ca5d6e80d157bba74c55f35ba76975b933455d74ba24d75c2e9d35d6eae03540d6e70d4d6e9e26575bab4cd5d6e9e6816e9e02855d6e9e64d6e9d32855
  | 5, 3 => 0xd6eae77175ba74c85d72ba74d40d6d9d34f359d3297cba74c55db59e0297ad6e9e05f2eae74d75ba034a5db59d3297cd6b9e05d674cd296e9d33455eb5ba74d75b9334a5
  | 5, 4 => 0xd67893296e9e24c55035ba7613cd6e80d5f3bba74d7aba78a05d6b9e28175c6e9da5f35b9335759d32875eae9e24d75ae78935035b983535ba77055d6a9d3297cba78055
  | 5, 5 => 0xbab9e58175ba781150359d6292eae79535035ba76535ba780c5bee9e01575ba74d15db5ba781759e280a5ba78a01540d6768a402e9da1535ba74cc5bee9d31576d6e9d35
  | 5, 6 => 0xd2e9d3156e9e01435d6eb674d75cee9d35d6e893356e9d3143502780a153bd6e8935ba780509409d32854035ba77d359e580a5ba7960156e9d31425d67953296e9e54c55
  | 5, 7 => 0x3aba74d35ba780f503580d2900ba03454d6fba74d75ba74cf50354cd2900b933454d6e953357bd6e9535d6e9d31d75d274ca5
  | 6, 0 => 0xd6e9e02975ba74ca5d6e9e01575ba74c55d6eae78140d6e9dc4d6eae74d40d6e80d4035b933535d2e9d350359e02900ba780540359d32900ba74c54d6e9e58175ba79535
  | 6, 1 => 0x35ba78a05035ba76935ba78935f35ba7817cd6e9d35d6e9d3357bd6e9d35
  | 7, 0 => 0xd6e9e04d6e9d34
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x30003000f000f00300030003000f003000300030003000000f000f000f000000f0003000f000000f0000000f000000f0000000c000000f00000000000000c0000000c0000003000f000f0000000000f000f0000000000f000c0000000000f00000000000000c000c00000000003000f00000000000000f00
  | 1 => 0xa000a000a000000a000a0008000000a0000000a000a00a0000000a0000008000f0008000f008000800080008008000000080000007000700070007007000000070000005000f0005000f005000f00050005005000d0005000d005000500050005004000c0004000c003000f0003000f003000f0000000000
  | 2 => 0xf0000000f000f00f0000000f000000f0000000c000000f00000008000000f00000000000000c000f000c000f00c000f000c000c00c000c000f000f00c000c000c000c00c000c000c000000c000c0000000000c0000000f000f00c0000000c000c00c0000000c000000c00000000000000a000a000a000a00
  | 3 => 0xf000f000f000000f000f000c000c00f000f000c000000f000f000a000000f000f0008000800f000f0003000300f000f0000000f00f000f0000000000f000c000f000c00f000c000f000000f000c0000000000f0008000f000800f0003000f000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcbefd19ee7fca7fc9efc09ae7fc07fc9efc09ae7fc07fdfffd3fffffcfffddffc2fbfffc5ffdc77c2e39fd85d69c3302e398505929c3302e39850592141002611800580cbefd19ee7fca7f43ccd11c67aca6d0388111c6024a290388111c6024a29020011040000a0041ccc01867ac06d4044c0000788044
  | 1 => 0xbf823f4fe003e22be023f478003e0263c43d0c6603a2423803d0c6003a20fe77ffe79fdbfd636003f450003e0022003d040003a00c9ffc0bafffc1ff018800186024029dc7fc2f39ffc5df9c3bc2f399fc5db1439c2f119fc5d90039c0b019fc1d9141002611800580ddffc2fbfffc5ff9c3302e39850592
  | 2 => 0x63ccfd1c67afa6d23883d1c6027a2922003d040003a0022003d040003a0020002c000003000fe77ffe79fdbfd6be333fe79853f9277dcff7d7faffed36103f651803f8036103f651803f8034102e61180358063ccfd1c67afa6d22003d040003a0022003d040003a0020002c000003000ffc63f4fe603e26
  | 3 => 0xbfbb3ffff877fbbbe333fe79853f92be333fe79853f92bfb33feff853fb2be333fe79853f92fdffeefbffff5fffc77eee39fdb5d6bc332ee3985359237983f7d7827fa937983f7d7827fa934102e61180358037883f5d6027e29ebeffd9ee7ffa7f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbf7dbfbbffe9f7f2f3c9f93ffe177e0614890352e103ab96936b8ad08f4529281690ad0074429281690ad0074429281690ad0074400000000000000029281690ad00744b96936b8ad08f45b96936b8ad08f45b96936b8ad08f45904120280008801b96936b8ad08f4529281690ad0074429281690ad00744
  | 1 => 0x108101026102200108101026102200388501ab6162600108101026102229281690ad0074400280400a900604000000000000000ffd7fbff56ff9fbd6d7e96f52ff8bbffef7efefd9efddffc77afe549e9d9ffef7efefd9efddffc77afe549e9d9f9eb76fcad1efc52f3c9f93ffe177e0614890352e103a
  | 2 => 0xfffffffffffffffd6d7e96f52ff8bbd6d7e96f52ff8bb4696c94752f70ba4696c94752f70baf9eb76fcad1efc5f9eb76fcad1efc5f9eb76fcad1efc5f9eb76fcad1efc5d0c3606c001e881408240440016080f9eb76fcad1efc5f9eb76fcad1efc5d0c3606c001e88140824044001608000388501ab61626
  | 3 => 0xd6d7e96f52ff8bbfffffffffffffffd6d7e96f52ff8bb4696c94752f70ba46becd47fbf76be4696c94752f70ba6fbedfd7fff77fe4696c94752f70bafffffffffffffffd6d7e96f52ff8bb4696c94752f70bad6ffed6ffbffebfd6d7e96f52ff8bb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040400061030001840800061010001440400041030001040800041010000840c00021020000840400000040000000c0000002000000040000000
  | 1 => 0x401880c008d1030023040c004d1030013040c00491030012440800491010012040c00481010003840c000a10300028408000a101000244040008103
  | 2 => 0x4d01080d30092014912080448082031201080c440a2030e02880c38062030e00880c28062030a01880428022030a008804200a2030600880c1802201
  | 3 => 0x34448203d012480e404d2039001080e40022038d01080630052015000880d3408201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 4 => 110
  | 5 => 217
  | 6 => 20
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x867c701b85f9cbae84c14b087fb8758c7e3c17cc7c0f296b760aec8c75bf4401726c292371f4a0b771608dac704430266f7741ba6ed94d416b2dba5e65bc70c665ab6c1c64a5aecc63af35cf5d7785d55b8ad3be583b294752ea965f51ef1a3451d3d465519b4013513f55e4502893ea4dac7a024601db5f447e98dd42e216e63fdef3263e77ce7e3d98a21d3b811bc0379e91aa36e4503f34034023326640b231bdc320314f7eb8270400de2520341020dc54132076af51203aefae1b5a05d11a4343d719320cd4172aa45f16793a681671be6b14740f111365c028135d4d17124c16140eaf1d7907826e1a06656283063317ce04a07e9304692c36015519f0
  | 4, 1 => 0xff7f6bc3fe9b4594fa2d3292f952c1c1f9167098f3473bd2f23079d8f11f42d5ed4d2b5fec366965e5388f44e14e8235df4396a4dce16eddd8588811d825ee82d3999016d161f3f3d13aaa50cff1dd8cccf11b3eccd16753ca7aabffc90be6ccc1236493bd515f53bcbd8f6eb703b3a5b26cbcd7b263d099aab2acbca99beac2a7a9435aa441524fa32a9055a0bc2e389a5fdfca9a0cb828997bf4df9136fd5a9068c59e8f5203a48dd488378cbdc63d8a7302cb87108da8
  | 5, 0 => 0x52d299e4526111eb51c9e06150d834184c51fdf049f23d58493dab4a489c2b224826e95048021dc747d8a827469f4d06447e98dd43469d6c3fe5c9253d98a21d3d312d853c82a2dd3c1a6b8b3ba1046b379e91aa32873b8331c299b631a801d42f67953d2f38bf692e554ea32c25b3922b9c79e32a7a4d29276f57e32476c4fc243c19c623a906ae22e7b88022e2835321cd20f01ded11f01c765e131bef38ee1b5a05d11b2e85fb1a4343d718121c1f17291761163eb42e15fd324715ad07c814740f11146a8b6c135d4d1711d3f9bc1113742a0f83c8220c4aed2a0aee02fc08f979c308e8ecbf07d22ac506b16b190412e993038c408003772b81020ce9c5
  | 5, 1 => 0x97b4f1c693e013068fffae718ef6443e88ecf97e8847e34987b4329886e944058647b78b85d2820b836c93ea836aab3c8337d6e480c883397f65d4817eca83587d6337f07cb7a6fd7c84b47c7c0535677ad4c2777aa9060279b8fb887840d1067835877d77f3bf657499a8aa726c292372623e5671556729714f90bd710dc8a5701a35386f112ef36daa84156abb7ffa69a4be006939ab6069057b6668e61d0e6889a52f679baa0f66de2ccd66c48d556655c09165ab6c1c65823723654de17c64371f8263be4af861a6dc735ec5755c5e89e6ed5d7324f35d23247f5c0c62855ac0e5b359b890a458fea4f156a8872555a5f04c548f2e5252ea965f52e0a25b
  | 5, 2 => 0xe3265a1ee2b435b5e20f9824e1d44d47e0bd8b4dddf17c8adce16edddb792e18daba2be9da7cce8eda67ad74da221b5ad950eb7ad939c249d8c65d8ad825ee82d5f749d6d58ce8d3d35e20cbd20598e3d161f3f3d13aaa50cf05e2b7ced4bc2fcd6632f7cd421427c97461a8c4fa6c4dc4bca767c46d5d37bfcd0937beeb0ef5be14758dbba534c2bb7e5a7dbb477ed0bafb3bcab8051835b7bb837ab5219609b4cce97eb4601594b3b62784b2db0b7ab2092e5db00dd711af9f47c7af26733dae5d9b7aadc53603aa9b4c76a8db4d38a8b95107a5867362a57b4f61a46a7483a3091d13a15e5843a04fce9c9f390ca29d9494e69d3bfcaa9b90bc2f9a786183
  | 5, 3 => 0xffed708afd571a50fcee36f3fb4eee99f952c1c1f7535f4af5041307f4c87ee4f468f7d9f3b1bceaf19d1f05f0a7267df06d688aeef9e970ee92b89aee714558ecafbb14e9e32beee8b5eab3e7e5fb31e72d6cd2e68d48f5e4e7591ee3caf7afe382fd99
  | 6, 0 => 0xff1e4fc9eaa134e7d13aaa50bcbd8f6eb50ce645af9f47c7a8db4d38a7748aca9ff756979d3208a6938f1195878293d065ab6c1c5ec5755c533a530a3f19e52f2e1c5dfa2d77c0692c25b39224b913bf
  | 7, 0 => 0x938f1195533a530a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x153c8610533633303206e4200e307316da8648182318138019286504100c81294c889014577119164067cae978480cec
  | 4, 1 => 0xcc198aa208c631266e005cdf06fc6966ec25046d0c175312acc48211900982335324d
  | 5, 0 => 0x18848204630648514138258530248004244910c09a11819819205610504050554845360b31149b08514f00c485185581
  | 5, 1 => 0x2c504210f30c1524942c60453c130500d10109510c15219200174c48404f30921614304d4d208735331218214231230c
  | 5, 2 => 0x31248d4c514414c30249618260508108149258814258409e1862c131830930548c18538124005c151099482312101146
  | 5, 3 => 0x116045ca08130848608630148008f10818c312
  | 6, 0 => 0x410410420810410410c1041041081
  | 7, 0 => 0x41
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_84 roots_84 4 s ws hint
  | 1 => checkCutEntry dom_221 roots_221 6 s ws hint
  | 2 => checkCutEntry dom_387 roots_387 5 s ws hint
  | 3 => checkCutEntry dom_492 roots_492 7 s ws hint
  | 4 => checkCutEntry dom_502 roots_502 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_507 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_84 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_387 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_507 goalM u ys) : RunD dom_507 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_507 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 67 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 67 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 124 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 124 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 23 0 = true)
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
def RootG (s : Nat) := ((roots_507.map (· &&& dom_507)).sublists.all
  (rootCheck dom_507 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_507 roots_507 goal_507 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_507

theorem low_507 : Lower dom_507 roots_507 goal_507 8 := S_507.noCircuit

def dom_508 : Nat := 0xf0f0f0f0f0f0f0f
def goal_508 : Nat := 0x702000004040c0c
def roots_508 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_508 : Lower dom_508 roots_508 goal_508 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 48, 56)] (by decide +kernel) (by decide +kernel) low_507

def dom_513 : Nat := 0xf0f00000f0f0000
def goal_513 : Nat := 0x702000004040000
def roots_513 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_513 : Lower dom_513 roots_513 goal_513 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000000, 48, 56)] (by decide +kernel) (by decide +kernel) low_484

def dom_519 : Nat := 0xf0f000000000000
def goal_519 : Nat := 0x702000000000000
def roots_519 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_519
def pairsG : List (Nat × Nat) := [(48, 49), (48, 56), (50, 58), (59, 57), (51, 49), (59, 58), (48, 58), (48, 57), (50, 56), (51, 57), (51, 58), (50, 49), (59, 56), (59, 49), (50, 57), (51, 56)]
def r1sG : List Nat := [0x30, 0x30, 0x32, 0x3b, 0x33, 0x3b, 0x30, 0x30, 0x32, 0x33, 0x33, 0x32, 0x3b, 0x3b, 0x32, 0x33]
def r2sG : List Nat := [0x31, 0x38, 0x3a, 0x39, 0x31, 0x3a, 0x3a, 0x39, 0x38, 0x39, 0x3a, 0x31, 0x38, 0x31, 0x39, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333313131, 0x3b3b3b313131, 0x3b3b3b383838]
def goalM : Nat := goal_519 &&& dom_519
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa446c48999632e8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c0c000000000000a0a000000000000505000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028ff3cb63849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7ee04646a999566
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_519 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_519 goalM u ys) : RunD dom_519 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_519 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_519.map (· &&& dom_519)).sublists.all
  (rootCheck dom_519 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_519 roots_519 goal_519 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_519

theorem low_519 : Lower dom_519 roots_519 goal_519 4 := S_519.noCircuit

def dom_520 : Nat := 0xf0f00000f0f0000
def goal_520 : Nat := 0x702000004040000
def roots_520 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_520
def pairsG : List (Nat × Nat) := [(24, 26), (48, 49), (24, 56), (48, 56), (25, 57), (50, 58), (17, 49), (16, 18), (50, 18), (19, 18), (27, 26), (59, 57), (51, 49), (59, 58), (24, 58), (16, 49), (16, 26), (48, 58), (24, 57), (48, 57), (16, 56), (17, 57), (17, 18), (50, 56), (25, 56), (19, 26), (51, 57), (19, 49), (27, 58), (50, 26), (51, 58), (25, 26), (48, 18), (50, 49), (24, 18), (25, 49), (27, 57), (51, 18), (27, 18), (59, 56), (59, 49), (59, 26), (16, 58), (16, 57), (24, 49), (48, 26), (17, 56), (19, 58), (50, 57), (17, 26), (25, 58), (19, 57), (25, 18), (27, 56), (51, 56), (27, 49), (51, 26), (59, 18), (17, 58), (19, 56)]
def r1sG : List Nat := [0x18, 0x30, 0x18, 0x30, 0x19, 0x32, 0x11, 0x10, 0x32, 0x13, 0x1b, 0x3b, 0x33, 0x3b, 0x18, 0x10, 0x10, 0x30, 0x18, 0x30, 0x10, 0x11, 0x11, 0x32, 0x19, 0x13, 0x33, 0x13, 0x1b, 0x32, 0x33, 0x19, 0x30, 0x32, 0x18, 0x19, 0x1b, 0x33, 0x1b, 0x3b, 0x3b, 0x3b, 0x10, 0x10, 0x18, 0x30, 0x11, 0x13, 0x32, 0x11, 0x19, 0x13, 0x19, 0x1b, 0x33, 0x1b, 0x33, 0x3b, 0x11, 0x13]
def r2sG : List Nat := [0x1a, 0x31, 0x38, 0x38, 0x39, 0x3a, 0x31, 0x12, 0x12, 0x12, 0x1a, 0x39, 0x31, 0x3a, 0x3a, 0x31, 0x1a, 0x3a, 0x39, 0x39, 0x38, 0x39, 0x12, 0x38, 0x38, 0x1a, 0x39, 0x31, 0x3a, 0x1a, 0x3a, 0x1a, 0x12, 0x31, 0x12, 0x31, 0x39, 0x12, 0x12, 0x38, 0x31, 0x1a, 0x3a, 0x39, 0x31, 0x1a, 0x38, 0x3a, 0x39, 0x1a, 0x3a, 0x39, 0x12, 0x38, 0x38, 0x31, 0x1a, 0x12, 0x3a, 0x38]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x131313121212, 0x1b1b1b121212, 0x323232121212]
def goalM : Nat := goal_520 &&& dom_520
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 182
  | 5 => 350
  | 6 => 77
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd8ffaed3
  | 3, 0 => 0xd4f07e3aaedc5abc864168ac38a10b3a14fc786e
  | 4, 0 => 0x5da3bca65cce700c5c43e01559875a8e587b759d5741ff0d566f2031544dc38452c02e89520d08ca51d168dd4dcf6a614d8e3c294d5dfb584cee073146359a1d4605594c45c75ef4446916a4446279c34186947c40f3a6983e8b7bda3d28e0dd3c8e2f7c3c7f94e03a5bebd43a20d3ad38762736342014c733b8307e32b21a843093df06302d461c2df4690b29538c7c287533a226dd5e0726811733230f24fb223c461f208f03d91dc31b781d506c5c1d1988701ce9479f1a0c8fcb14b9beeb14956343146ba13e1202c00b11d5db7e112ba0dc10aa5de30d5a58410a672edf0a4c253b07a1ffbb052d4b1704632ca6041b4a2f03f6e42f029b2d4a01ab30c9
  | 4, 1 => 0xbd71de65bd7091d7b972fdb6b8994431b88abd46b7f2a8fcb6b824c3b5fe8c8db55fc29bb231d6a6b1b9bb79b00c7933ae11e7aaad188f06a9e2afcfa92f279ea8f71eb2a3768e55a1912ba8a1803565a105340a9e1bb3b59def18b79bb938a799e4a43999d61722994d3ab7975fe8ad93e0a200937459898efd50a88e2850068d9c13168cb4946b8b92a96889dbaba9892061ad86da2e5c85a800228517ede983e3c3478258662481de6c537ddce2e77ca0f7db79ec7f7e799f3224786423b875786dc6749dd4d5746675f573da1eb770e6348a705eeb446ff2643d6eb2b0ff6e77b7796e51103a6cb503e065a2d7a1646df394642fdf5d6324eb425eaa8205
  | 4, 2 => 0xfe302659fdc92710fd371f11fb7ae1eefb3f4408f9a2ec53f93862e5f8431d87f80c97d1f71d3876f67fc008f2136010ed816273ea21bccae8e6ae5ee6dcca7fe5e41161e5e2c513e48bdb4ce45ca95de16fffa9df2e5e8fdd378e86dd29079bdbee9e32da4e0e31da378dc2d9fe0cf0d8e8b4add4e2aad4d4b8975ed4780367d0711bf2cf07b702ce08f134cdd8b063cc941243cbfd0a3aca09e534c9d9612ec96de239c7c489b3c6f1aad7c5f65de3c4f9d081c4d04e2ac3fc1aa8c342b92fc23e3247c22f8fdec19459d2c18a67b7bf0ce98cbe10c6cf
  | 5, 0 => 0x3082a964307077d42f0cd3342e5a23432e1029ab2cbf6a4d2bd3f91d297f6fab2951d77b28e639502893582c2864ae212848af012746637524ba8ada2479d3a6230f24fb21df8eae20ca4e912005c1ee1fb301761f143d941eb494031e7c8b171ce167dc1c4cc3d11bf46ad81a72c07c19fa00d918c9702d172f5a3215f2e2e715ad3fa215758754145829f1132aca8412bb487a115be1ad112ba0dc0fc7b5c60f8321d40f40249c0dee7b930d6076e00bea61790bba20a809dd233c09c4871c09bbd8ee097ca4a509449bb90921e0f608ea6e8d07764fc107460ef007448fed067de1670482bd0d03c5bb55039846da0336bd2002f389aa023ba0ac00e0b6ed
  | 5, 1 => 0x654ddae9641d3f0a6305171c62d8c2d962c0eb0962420cf961bcbe3b6197eeef60c2038e5fcd58555da3bca65d0fa1fa5c2b52355baccb195b53a1835b2f233a5942854f5828a6d857b7407d54c3adc954c1a962546aeb79530e0fc951e7b457500ea8ca4fde67f94eed6fea4ea59a8e4e7559bd4e1a910e4d36f1624cb36d4e4a75d8d049fd6fcc49b8687d47654c674717d0fb45f59ed34539ad064504fe3e43ecd65041b74bb04130e2c441225bd94082d2513f10ae593e89c6d93df7612e3de10afa3dccd4cf3dc7205d3dba25023d7616e63c31c93c3c2a8b6239f5cce039daf5fe3946134a3944914a38ecb1eb38d4634137e1b0f9377b7df036623e53
  | 5, 2 => 0x9400326793bb2b18936e390b926e54a192163b5590f403de907b825f8fc7090b8f96c83a8dfe281b8da2299d8cfdee5b8c0770a78b1fca668a7c8b7f884fdbfd86d0313c867ccdc3862fca4885d6bb3f852ccfb88313722381fd763881de6c5380dabc1a7ec608fa7e2ed88e7ae4905979ff2f4b79c7265f79bac6d6793c464777975f197740e7a476c22ce8765a3fd9758760fd74b03ead74140b7573cb6a4b735613d5712c408a70f7b0f46fdae5cd6f3570816dc889ec6da8edc26d809f2e6d00b3cb6ca67cf56bfbeeeb6bcbae1a6b3f2db06a21315169b77a6a697b824a690c8d76689e1af7688ca2136734fcc166be7a73665cdacd662295fe65b7f800
  | 5, 3 => 0xc20ceea3c196cc94c0bdbb94bfeded2ebf282534bf155eafbe8a488ebd8d9f05bd4897b6bc3cdfa7b8fce505b87fc5dbb863aeaab7217d8bb50d06f6b4b87fc8b40bb423b3734220b28c9a55b1b36d6ab1a4e67fb15d0408afe46833afc00e3aae79ebd4ae5e40caae32095dadc9bfa0ad4090d2acb453e2acad1608ac5bb4dfabca392bab71e032ab594412ab33461faa035c6aa9f035d6a9c71bf0a9307d8ea846e587a82e4967a7fe0896a2fc0413a2a83fdea115b704a105340aa0f6ad1fa04f99869dcbb2749d6bf0ed9d249edb9b37960299d462219941fc769904c04a98f6f77a98e738c798cb39a797c8ee1b96c3844a96c2054795a093129490ae92
  | 5, 4 => 0xeca60196eb11a453e9ef11bee9ebe25ae81c3012e7f8eaf7e7c3724ae70728e7e6dcca7fe635b6e6e609eba3e577d0a2e28b8523e17a3b9ae0e9ad63df5bdd53de2b7868ddbb475ddd833e71dd29079bdc30e2a8db53772bdaa3bbf7da7e44fada3a0510d9fe0cf0d94735a5d90f2cb9d8d300ead7d02387d7410519d6df6573d6954655d63a82a6d60a3342d5f5aaf2d5d0658fd49fc9b0d4780367d36a4baad35c11cfd30f87fbd174cf05d0d251add00047abce073c33cdd6fb62cd922ca0cc9aea3dcbad545bc96fef92c9586b58c926735cc8faf09bc86a2745c7468a33c6deecfec6a6e412c5b46211c5443408c3897067c2af283fc24e5845c22b2817
  | 5, 5 => 0xfe80b2c1fe7f77f2fdc37264fcfe1488fca40d2cfc6ca535fb492374fabca30af9bbfcc3f9164dbcf911a23bf8d7b32cf88a02d0f65945e5f596701cf588d1daf5204cfbf50debbef4b01bf0f47bbdd1f3faeba0f227c8c7f1bf8253f15d46c0f13f6172f13a3395f08d0fd1f03c0a38ef4acdafed213200
  | 6, 0 => 0xd7378f01cd922ca0cd4a4a29cd12413dcc2de475cae279f7ca4b86ebc75f2653c7468a33c058053ebebd4c48bce3f340bc3cdfa7b6b86cd5b3187333aedf49d7aaea0435a166f7eba0f6ad1f9dcbb2749bc26917987bc3628d7218d68b142fb78893c316848b611881a53e21800a852b7740e7a46f26e9966dbddb5a6bfbeeeb6bcbae1a641d3f0a6305171c60f2445f5da207a55d0fa1fa5cd265ce585e541654c1a96249fd6fcc3dccd4cf3d94cbe33b65049d3a8fd26c39fbea9137e1b0f931355393307422792d4927ce2b02a245268e908d262ba907239afdd91ff8f7b91b84e6011891534d182dac430e437e540bfd11460907528a0611ed7000f366ba
  | 6, 1 => 0xfb492374fb0842e4f9164dbcf2828c76f227c8c7f08d0fd1ed1f7cffe888305ee6c18fc4e0af0d60de406600d97ae526d935ddd7
  | 7, 0 => 0xbce3f3408b142fb7800a852b4c61689a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x19101e3
  | 3, 0 => 0xdf55598401961b03dfa101e40191fa03c90d59e4
  | 4, 0 => 0x1bf449728037c35625006786ac3200b5161b9401bf44340802ac35019006fcd0dca00e75559c401beac35a8037e886a5006886cc3200c90d5a7401921bf72802d2b3819005588ac3200df4602b4
  | 4, 1 => 0x1be4c6568032c35619006fc30d5a00c90dc86401d744356802ab96071006f92ad0a00b50d5864018e1ab0c802ab456190051970d5a00df56439401bdc9c148037c34029006fd10d7a00ed559a74
  | 4, 2 => 0x1bf3c3408028cb86cd0065970dca00eb561ab401621ab0c8037d192ad006fc8ace200dfa21a6401b7443568037c9564d006faaacea00df0d422401beaab2e8037c3562d006fab013a00d30d5864
  | 4, 3 => 0x1bf243568037e87c8137d586acca80df0dc8c401b6ac3568037da7271006fc6e4e200df25ca3401561b96a803b6fd0cd006f86ac8200df0d592401a1c9c0c8034434019006f86e52200df9dc9c4
  | 4, 4 => 0xace130c8032437ead006fa30d4200df55cb4401becc3569beab94079406f86a09a00e9921ab401561ab06803b43563d005592e4326fab3d59e501beab9308037e58681006f86ac7200ab0dc874
  | 4, 5 => 0x1bd59c148037c0724d00649efdca00df561aa4010dca40c8037e86471006fc90d9a00dfa24ab401bd59c1e802d4586ad006fd0ace200df9a1ab401bf43c388028ab3819006faae58a0086e45064
  | 4, 6 => 0x1beaca508037e59ecd006fc50d5a00cf0dc86401beac9568037c35695005580ac3200dfa21bc401ceab9388032435619005a9f15ca00aac159c401921b94e802d393819006faacd4200a32dc9c4
  | 4, 7 => 0x1bf0c3728037c35691006f86ac6a00df564a8401bf44350803ae886e5006fceace200df25ca1401beaa838803b5a86ad006386e43200aae5a06401925c372802cc35619006fd0cce200df55fa84
  | 4, 8 => 0x1be1ab188037d572750073a30d5a00df6959c401bf1ab388037e5869d007386ac9a00df255a3401bedab38802ac36aad37e886acf280d30dc86401beb43568037cf86ed006faf0d5a00d0ace064
  | 4, 9 => 0x1564ab0c8034435619006f86ac8a0086ad286401567b96a802aab3819006faaacda00df9559c401be1b3148037d586a1006fa325ca00ed55cb0401bf239388037e48681006f86ed5a00df25c934
  | 4, 10 => 0x10dcb05c8037c3508d005186e4aa00df55cb6401bf4c3568037e840710073a50d5a00df558ab4010d58a0c8037da86ad005186e58200dfa1fa0401bea43508037d568ad004372c09a0086ac7864
  | 4, 11 => 0x74c90dca00568ce06401be02b268039d5869d005786ac320086ad2064
  | 5, 0 => 0x1db7d586a1405586fdc865015654372194076ab0dfab501beac35605406f72ace13501be1ab404d406fab321ab501e2ac35619406faacd59c501e77e886ad4074df4e1ab501dba5586ad406fa30d586501db7d486ad406fa33dc9c5
  | 5, 1 => 0x1561b9381940559f15c86501be7c3568d406fab0d5a8501be5c3724d4000dfa1c9c400037e88681006fab2e1b3501eb7d586ad4071df561ab501beac380ad4072df561a7501be8b95671406fa30d5a0501d37d5869d405586ad3865
  | 5, 2 => 0x2d435619006fd10dfab501bf24f86e5406f86e4a13501e77d586ad406f86e51a0501beabf5671406fab2959c500021ab46190072df5559c501d37e886ad405586dd586501bef5586e54074df5559c501be8cb86e54076df0d5a35
  | 5, 3 => 0x37d592e5006fab0e0ab501beac374ad4076ab0d586501bf443567140559f0d586501bf24372ad4000e7561ab40182ac37219405586b1586501bf5d586ad4076ab0dca7501bf4437ce5406fab0dca6501b2ac35619406fa30dc945
  | 5, 4 => 0x1bf3d586ad406fab0dfab501beac34e814000df4559c401beac384ad4000df0dc8a401db7d572cd405586ac305501beac3567d4000deace13401bf46486e5406fab1e1ab501bf44f7ee54074df561ab501561b940194000df561b84
  | 5, 5 => 0x1baac37219406fab0d59c501df7d586ad406fab3e0b9501bf44356194000ab0dcb0401a2ac35619406fd13dc9c501beaab3819406fc73e1b3501beac9729d406fd10dca7501beabf5681406faae5994501bf0555671406faae539c5
  | 5, 6 => 0x1beabf7251406fab2dc9c5013e1b9261940559f0d986501beacf7ee5406fab3e139501be1ab4e85406fdb561b9501bf4395671406fd10d5a0501bed5586ad406faae5b9c501beac36e81406fc7561ab501beac986ad406faaad01c5
  | 5, 7 => 0x37e786e5006fd13e1b9501beac35619406fdda21ab5010dcab2619406fab0d5a9500037d580ad006f86fd5a3501beacf8681405586cd586500037e486ad006fab0dca7501467c372194074df0d5a3501bf44b86e5406fbf561ab5
  | 5, 8 => 0x1be8ca86e54000d10dc86401beab95671406fab0d5a0501561ba56194070df55c9c501beac37ae54000aae4e06401be1ab4e4d406fd10dc94501be543724d405186e5586501beabc72714072df0dc93501be7c3723d4076dfa21b95
  | 5, 9 => 0x1caac35619406fab2e1b9501567b966194000df6a1b9400037e386e50077df0dc93501d2ac35619406fab3a1b9501bee555671406f86e558f501beab96471406f9f0dc8a501beac972ad406f86ad19c501beac37279406fa30d5a75
  | 5, 10 => 0x1be1ab4619406fab0d582501561ab3819406fab0de39501ceacf86cd406fab361ab501beaab38694000dfa159c401be1b94e8d406fdd561ab501be8c36ead406f86e558a501561bf56194055950d586501be1b7564d406fd1561a05
  | 5, 11 => 0x1beab966714077df55cb3501cf7d586ad406fb9561ab501db7d186ad40559efdc86501be8cf86ad406f72ad19c501be1ab468140558b0dc86501db7c3564d406fb50d586501be7c3564d405aab0d586501bef5586ad4074ab2e1b95
  | 5, 12 => 0x1a27c372194000df5559c401beac380e540559ee4e06501be8c372814060ab0d586501561b94e194000a30d586401bf3cf86e54076ab0d5a7501bf4437cad406fab0d5a6501be1b9404d406fab321b9501e3b5586ad400086ac9864
  | 5, 13 => 0x1cb7d572714074dfa21b9501a21b956194078df5559c501bed4f86e5405586e5b86501bf46486ad406fc73e1b9501d37d57271405572ace06501561ab40194000df0d58f401beac372a1406fab0d59a500037d592ad0000dfa21ab4
  | 5, 14 => 0x1be7c3664d4055970dc8650002d437219006fab255a7501bf443569d406fd10dfb9501beac372c1406fd13df39501beaab4e714078dfa21ab501beabf7271406fab2a1a0500028cb86e50000df0d58a401db7d566ad77d586e559e6
  | 5, 15 => 0x1beac372554000dead19c401561b92819406fab0e0b9501beab75671406f86cd593501beac374e5406fd10dc9c501df7e886e540559f0dc86500039d586e5006fa33e1b3501561b95819406fcb3e1b9501bed4372ad406fab0df2b5
  | 5, 16 => 0x1bf66886ad406fab3df39501bf6555671406fab0dc9f5015684372194000dfa21b3401beac786e5405586e5586501db7d57ead4076df5652b501bf25586ad406fab3dfab501be8c366ad405586ac302501beac586ad406fcb0dcab5
  | 5, 17 => 0x1bf44372194076dfa21ab501be7b9664d406faaace14500037e786ad006fd13e1ab500037d586a1006faae4e06501d37c3564d4076df5559c501beacf5671406faaace16501beabf7281406fc155c9c501bf0558681406fab0d5a75
  | 5, 18 => 0x1beac35679406fa30dfab501be8ca86ad4000d10d586401beab940714072df461ab501c37d55671406fa33dcb3501beac37aad4000aaace06401be1bf564d406f950d593501561ab0c114074df461ab501beabc56714072df0d5935
  | 5, 19 => 0x1ceacf86e5404372ad186501bf4555671406fa30d59c501beac356014000db561b9401beacb86ad406fd5561ab500037da86ad005a9f0dc86500037e386ad006f86ace13501be1b94e85406faac959c501467cb86e5406fd10dca05
  | 5, 20 => 0x1beac3669d406fab3e1b2501beacf7279406fab0d594501be8cf7ee5406fab0d588500037e586ad0076df561ab501beac372a5406f86ad3a35016a1b956194000df56039401beacf86ad406f9efdc93501561b966194000df921b94
  | 5, 21 => 0x1562c35619406f86ac986501beac35615406fa30dca7501bf44f86cd406f9ee4e13501beac37281405586e9c86501c37d586ad4000ab0d586401beed586ad406fd10d58a501be1b94e4d406fab0de2b5
  | 6, 0 => 0xdf561b956198000dfa21b9400037d57271006fa30dcab501be1b9564d77d59f0dc86601beac366ad406fa33e1b9501be7c3724d406fab3e1b35df561b95671806fdd561b95df561bf72ad806fd1561ab5e9beac372adb7d59f0dfb96
  | 6, 1 => 0x1beac35681406fd13e1b9501beac35619406fab3dc9c501bf05586ad406fab0dca7500037d186ad0000df0d593401beacf7ee5406fab0d59c501beac37ead406fab2a1ab501cb7d586ad406fab3dcb35df561b956818074df561ab5
  | 6, 2 => 0xdf567cb86e5b7d59f0dcb7600037e886ad0000df5559c4df561b9569dbc6fab0dcab6f1beacf86e5806fab0dcab50002ac37219006fab0dc94501db7d586e5406fab3e1b9501beacb86e5406fd10dcab501beac372dd406faae559c5
  | 6, 3 => 0xdfa2ac372ad806fab0d5a7501beac37ee5406fab2a1b95dfa2acf86e58072df561b9501e37d586ad4074df561b9501561b956197b6fab0dcab6df567c372ad8000df561ab401567c3721977ecab0dcab601beac372cd406f86e55a35
  | 6, 4 => 0x6fab0dca05e9beacf86e58000ab0d586401beac372194076df561ab501beacf86ad406fc1561b9501bf65586ad77d59f0dcb3600037c3568d006fab0dbab501beac372714077df561b95
  | 7, 0 => 0x1beac3569beac372ad77d59f0dca80df561b94
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000d0000000d000000700000007000000500000f0f00000050000000f000000500000005000000500000000000000300000003000000100000f0f000000000000f0f000000000000c0c000000000000a0a00000000000070700000000000050500000000000030300000000000000f0000
  | 1 => 0x40400000000000030300000f0f000030300000b0b000030300000303000030300000101000030300000000000020200000f0f000020200000e0e000020200000303000020200000202000010100000f0f000010100000101000000f0000000f000000f0000000c000000f0000000a000000f000000050000
  | 2 => 0x70200000702000070000000000000060600000606000050500000f0f000050500000505000050500000504000050500000500000050500000404000050500000000000050400000504000050000000f0f0000500000005050000500000005000000500000004000000500000000000000404000004040000
  | 3 => 0xc0c000000000000c0800000c080000c0400000c040000b0b00000b0b0000a0f00000a0a0000a0a00000f0f0000a0a00000a0a0000a0a000008080000a0a00000000000090900000909000080800000f0f000080800000c0c0000808000008080000707000007070000707000003030000707000000000000
  | 4 => 0xe0e00000e0e0000e0e00000e000000e0e00000c0c0000e0e00000a0a0000e0e000000000000d0d00000d0d0000d0d00000c0c0000d0d000001010000d0d000000000000d0000000c000000c0c00000f0f0000c0c00000e0e0000c0c00000c0c0000c0c00000c000000c0c000008080000c0c000004040000
  | 5 => 0xf0500000f000000f05000000000000f0400000f040000f0300000f030000f0200000f020000f0000000f0f0000f0000000f0c0000f0000000f0a0000f0000000f050000f0000000f030000f0000000f000000f0000000c000000f0000000a000000f00000008000000f00000000000000e0e00000f0f0000
  | 6 => 0xf0f000000000000f0e00000f0e0000f0e000000000000f0c00000f0c0000f0c00000f000000f0c000000000000f0a00000f0f0000f0a00000f0a0000f0a00000f000000f0a00000c080000f0a00000a0a0000f0a000000000000f0800000f080000f08000008080000f08000000000000f0500000f050000
  | 7 => 0xf0f00000f0c0000f0f00000f0a0000f0f00000f000000f0f00000e0e0000f0f00000c0c0000f0f00000c080000f0f00000a0a0000f0f000008080000f0f000005050000f0f000004040000f0f000003030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1412023648a112a949ac236e9b93aa4036c0320fb81eacbffc5fbbffc7ffc0bec032afb83ea0012c03209b81aa0012003208a012a4026c01007b80cacbefc5d9b7fc6dfcbedc5c9b75c6d58a880501a000600cbec0589b6006504165c0c8175c0d50001c040015c0854165c0c8175c0d5c0acc000a7182c0
  | 1 => 0x1000220800120cbefc5d9b7fc6dfcbefc5d9b7fc6df4167c0d817fc0df0003c05001fc08f0002001000a000acbedc5c9b75c6d5cbec0589b6006504165c0c8175c0d5416400881600050cbefc5d9b7fc6df0003c05001fc08fd4bec236efb93ea949a0236e8a132ad4be0236eea136a1412c23649b91aa
  | 2 => 0x416500c81644055000000000000000417400aa1e00170cbffc5fbbffc7ff0013c07209fc1af0013007208e412f0013007208e412f0012003208a012a0012003208a012a001100620844125cbedc5c9b75c6d50001c040015c085000100400044005000000000000000000000000000000001000220800120
  | 3 => 0x34103a264803920be883f05e003e002a103d230802d20ffefffddf7ffedffffe3fbffea3f7affedffcdf75fed5ffec3f8df603e50be883f05e003e0034003a044003800be8bff55e1ffe8fffedffcdf75fed5be883f05e003e00be883f05e003e004177c0fa1ffc1ff4177c0fa1ffc1ff0012003208a012a
  | 4 => 0xfffc3faffe03f703f503faf5803d30be983f27e803f20fffc3faffe03f7034103a264803920be9bff77e9fffafbe9a3f37e8a3f2a3413fa7649ff9af34123a3648a392a2a003d010002c00fffdffefff5fff5fffc3faffe03f70be983f27e803f203e103f274803d20be983f27e803f2034103a264803920
  | 5 => 0x2b533dfb18e6d3f2012383208a292a2b513deb1846d356b67fdd917fecdf6b653dc91646c55ebedfdc9b75eed5abc93dc9b046e15ebed3dc9b646e552b41fdc9115ec956b65fdc9175ecd52b413dc91046c152a003d010002c002b403d891002c102a003d010002c00200038000002800fffdffefff5fff5
  | 6 => 0x34123a3648a392afffd3feffe47f7534103a264803920bfd93feff847f353f513fef5847d3534103a264803920ffedffcdf75fed5ffed3fcdf647e553f413fcd5047c15be883f05e003e00ffec3f8df603e5034003a044003800bfc93fcdf047e15be883f05e003e0034003a0440038002b53fdfb19fedbf
  | 7 => 0xbfdb3ffff8e7f3fffff3ffffee7f7f3f533fff58e7d3ffffe3fbffea3f7abe9a3f37e8a3f2abe9a3f37e8a3f2afffe3fbffea3f7abe9a3f37e8a3f2a3413fa7649ff9af34123a3648a392a7577fafe5fff9ff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x80110a08009042210006500400380290116f084093c23122265a2410781210006500400380210006500400380000000000000000080110a080090423122265a24107813122265a24107813122265a24107810000000000000003122265a24107813122265a2410781000000000000000210006500400380
  | 1 => 0x404840050026020bfb7bffaffd9fdf8e9599a0dbc985e8e9599a0dbc985e8e9599a0dbc985e8e9599a0dbc985e39b3b7fae6d9fd339b3b7fae6d9fd3089191a0c2c9852089191a0c2c9852b7262e5a3d1078d86040800190000c290116f084093c2290116f084093c2080110a08009042290116f084093c2
  | 2 => 0xdefff9affbffc7fc6dcc9055be683c79fbf7ffe6ffff3f76e6e5f3d367adf76e6e5f3d367adf76e6e5f3d367add66e680f393642df76e6e5f3d367adc64c4805192602cf76e6e5f3d367adf76e6e5f3d367adf76e6e5f3d367add66e680f393642dd66e680f393642dc64c4805192602c716a665f24367a1
  | 3 => 0x404840050026020506a600f2036421716a665f24367a18e9599a0dbc985e089191a0c2c985239b3b7fae6d9fd3089191a0c2c9852089191a0c2c9852089191a0c2c985286040800190000c3122265a24107813122265a2410781000000000000000fffffffffffffffceddd9a5dbef87eceddd9a5dbef87e
  | 4 => 0x79fbf7ffe6ffff358fbf1afe2ffc7379fbf7ffe6ffff348d9d1a5c2ef87248d9d1a5c2ef872f76e6e5f3d367adf76e6e5f3d367adc64c4805192602cc64c4805192602cd66e680f393642d716a665f24367a1716a665f24367a1716a665f24367a1506a600f2036421404840050026020716a665f24367a1
  | 5 => 0xd6fee90f7bf6c3dc6dcc9055be683cf7feef5f7ff6fbddefff9affbffc7fdefff9affbffc7ff7feef5f7ff6fbdf7feef5f7ff6fbdd6fee90f7bf6c3df7feef5f7ff6fbdd6fee90f7bf6c3dd6fee90f7bf6c3dd6fee90f7bf6c3dc6dcc9055be683cc6dcc9055be683cc6dcc9055be683c79fbf7ffe6ffff3
  | 6 => 0xceddd9a5dbef87efffffffffffffffceddd9a5dbef87ef7feef5f7ff6fbdd6fee90f7bf6c3dc6dcc9055be683cfffffffffffffffdefff9affbffc7fdefff9affbffc7fdefff9affbffc7fceddd9a5dbef87eceddd9a5dbef87ed6fee90f7bf6c3dc6dcc9055be683cc6dcc9055be683cf7feef5f7ff6fbd
  | 7 => 0xfffffffffffffffdefff9affbffc7fdefff9affbffc7fffffffffffffffffffffffffffffffdefff9affbffc7fceddd9a5dbef87eceddd9a5dbef87effffffffffffffffffffffffffffffceddd9a5dbef87e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2041000081020001841000061020001441000051020001041000041020000841000021020000001400000040000000c0000002000000040000000
  | 1 => 0x6008810180220200234410008c10400134410004c10400124410004910200120408000e10400034410000c10400028410000a102000244100009102
  | 2 => 0x12024810448c20411028810380a2040e02481038062040e00881034482020c12480828062040a01880828022040a0088082406204090108102402204
  | 3 => 0xd1010813400a204d0024812440e2049103081244042049000881234042028c03881230062048c01480a3002204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 123 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 123 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 123 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 123 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 123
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
  | 4 => 165
  | 5 => 380
  | 6 => 39
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6eabd3e96ca67cf56b66c1be69824855697b824a6900a7c968662a07654ddae964f14d896298f15b6287a2eb61bcbe3b5cd265ce58b97f67585e5416547745db53e54a72511441ee4d4a89cb4c729e3c4c61689a48f0731045c1059f446669de4380b08f425fd66941af4c003ead5b143dba25023c31c93c3946134a35d27f6935966d063279796d3082a964307422792e15884c2d6c8e112d4927ce2c36157e2b4e2cfa2a5200092a0858b229c61d53297f6fab288235a428411cb825631c68240e23ec2347959d228cc3861e717a611ce167dc1a74f83218fa97441749fd87158bc809146a8e721197b9a7115be1ad0e0fa63f0969f4d8092a25a104f5e320
  | 4, 1 => 0xc8faf09bc8e0aa2bc8c388a4c7f39c90c4cce39dc39d8a21c196cc94c0115460bce3f340b9052a49b8fce505b721c689b6782979b6439045b376e6e9b3071c5fb2c50af7b28c9a55b20a38e0b16bd857b0e385ebaf2fe5baaddf8a59ad4090d2acb453e2ac5edd36a8a86caaa5f26f28a3e91698a2fdbabea2fc0413a2d4ad17a0f6ad1fa064ee639f86a5619ecb4bd79e9812f29dcbb2749d0f9ee49a48a7f99904c04a98c3a75e9490ae929218a2a49128a6238d469c6a889a89218893c31687e75d8585fd35628587d85b84ed1918837860fa83734bcd80e5e608807fb9197e9230e57e3bda597cfed7cd7b30672d765a3fd9758760fd729498cf702c82ba
  | 4, 2 => 0xffa42cacfdf52cd3fdd4a90bfd91d63efae43718f9dd4c50f9164dbcf8ffbdaff40e42a6f3faeba0f2a2609cf13a3395ee1fa58ded213200ec5ce2f0ec4fdb28e609eba3e14ede37e0af0d60ddb85037dd21ae53d908b425d67b0275d650b0e1d5d0658fd55bd111d54ced74d1dd4bc3d1dc9f29cf0764c1cd6cfe0ccd379a5cccf7cb25cc0ba4d6cbb0ee1dc93c0a0dc9097786
  | 5, 0 => 0x2650fb5b2624678425bf8346251e086c2460661c240e23ec239afdd923278ef122ebae6521ebc9fb21a785c22193b0af1ff8f7b91fec8d951fb3ef9e1f77be7c1ea28c4b1e3745931e0eb0401d1f9ef71d122f3a1c7b63b51c71e35a1bb7ed211b84e6011a9d3fc01a8b5c9c19fc77e419e3c0d51891534d1817fe7b17eca437178750f9171fdd94164da696161b0d7015fa431d156838531551363d14c4f94d147d4b5a146f82a113ef68e81290e77d117aeb92109012e00e437e540dac4de80c534a7e0be0daa709383c300907528a09021c5307adb7b80714d47306df670c0644a97c04927aca039180cf02d3892f027b0098020b8020011565b500927c66
  | 5, 1 => 0x56cac598565c625856304af85624596c55b43a975489a076531e2a615306e5c1528775bd522c9d9951d0953951cbcd9f514d9977511441ee4e92d4094cc0f63c4c73f8f64c61689a4bc11b0c4a5eee624a52ba1348bfb2cb48133523476617f947595d8445bae9d14295f3cb425fd66941b4c184405ba00a404ac9653fbccf7d3e65f3f63d94cbe33bd65b663b65049d3ab0bb793a8fd26c39edf12e369a2f9c365cf98736381e6035483fc735087090336f34f1336238373180de48310b960630d42e0f30c92dd230932c5e30742279300b0b002f58ad972ef1a45b2dca8c902d4927ce2cd26caa2c1e1bc82b02a24529a771ff288235a4283b5caa268e908d
  | 5, 2 => 0x81a53e21816d21c58028a3e6800a852b7f6807d37ecccfb37d9416657c63654d7c31542e79ecadc97984a6f9796c8718796957b4792450657805a5b87515057074f545fc72fd8b3e71a1e9f771a180b8702c82ba6fbb44f26f26e9966dbddb5a6d9071ce6d38bcb76c56ba056ba613da6ad0ec856a9809546a8ba6036a39f97968c4aaff6878e470685bd5846850764467951249674d98e165c5e7c165990f5f6584f1a26573204c6513734a63b5cacf62d987296298f15b628cfd556186e8e0615fe60360f2445f604fc7075f90965e5f301ebd5dab010a5da207a55d6f39e45cd265ce5c75407f5aafb2a559c8fc45593b2b03590a7c6358ed64ec585e5416
  | 5, 3 => 0xa6870a54a5caca6da5705841a481b360a3d59f4ba156b8b59f00972e9ebd99f69e4d17369dd3ae3a9ca0a66e9bd0bfd89bcb8be39b28079c9a48a7f99a26938198a09138989f56509884c7e49867e3e7972b2d1295fb56c194698579934330af9315bc3492c5ef4292b4327a9270ff0491b916069092db0f90797b8c90367a44900ff1c08eb9d0398dfced4c8d40e7be8d0f4b988d0def8d8cf46e008cf418e08c3a77c78c1ec9578b142fb789a427f98939721d889a89218899ddd58893c316888f17958876a2ec8855288687a2683a86ad531586aa4da985a64b2184ffd60084f20d47848b61188471f38e84029134837c5219832bd93b820d1d4f81ece281
  | 5, 4 => 0xd2097386d1f9f583d1dd4bc3d13236ded0ae4f8ccfe4b2a1cfc83ebfce3b95f4cde36950cd5e8054cd4a4a29cd379a5ccd12413dccf7cb25cc375a8dcae279f7cad30e6dca4b86ebc973423ac8c388a4c75f2653c5da6ee1c50c2b1cc4e30b39c485e5eac3a0b507c2ecaa4bc2dfad91c2531fdfc06ef981bed622f1bdd7989dbce3f340bc4fe204ba1d9d0bb924e759b895bfc9b810cd86b80a8b97b7dbe82ab7b8d204b5ce70b5b4380034b3187333b17ddc8fb124fb1cb03f5a23af6a02efaf3076d0aef533d6aedf49d7ae31f0e2adfa0071aded020eac5edd36ab125d12aacb0013aa707bd4a9db00b1a9bddf2aa8f5c518a72b4ed7a6ca4c76a6baa906
  | 5, 5 => 0xfd907a33fd45ff46fca153fdfbfa0399fa9e2533f9791281f91c687bf72fddbbf72cd84ff5b89ddef54e83ccf51ff103f4e65482f3eb2c80f3ae63e1f2828c76f2563833f1d80bcef1156449f0dd5b5df0ab2e8cefea9279efd07746ef4f5a59ef2b3d88eead9417ee1fa58dee16a10bed1f7cffecb3ded4ec4fdb28eb2a4073eaac9894ea2d27ffe888305ee7dbc970e76bcf27e5a95c5fe224749de11c74d0e0af0d60e03dcf98de6ae544de406600dd980668dcb466bcdc3e6b96dbf16e50db42979adb0e30a9d9dc63bcd97ae526d9432cd8d935ddd7d83d2825d8179cefd8174ddbd6077c48d595fdf0d4b72260
  | 6, 0 => 0xf72fddbbf1cb3a50ec4fdb28eb61ee95e7dbc970e204eb17d83d2825c5601a32c4e30b39c06ef981ba566fa6b8347da9b7b8d204b54e5ab2ac70a277abaec2499884c7e4931347b08e9f35f888099d2486ad531583958b6c7805a5b8702c82ba59c8fc4554608093528775bd4fec6edb4c61689a48bfb2cb41ec9ae52bd2441c20b7b23416efef4215ae07a80d2401b70cdefa680bc5085a09954114
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4ab79ea82077146180c0293478c0061033007861527af78603a05148534015202d033300b1e1838c0181c520224a58e5
  | 4, 1 => 0x8419818c37811c0ec001e1b13380820637b11920000c01828060238df0068de8c5165196c43023bb11818c6d1ee36175
  | 4, 2 => 0x214018c1a9323183002e687000f5140c639c01800a7300c860c0181
  | 5, 0 => 0x629819200114c01828600001201804518229214204108a00c486145c4601208104628e18238600014000014c0808c0
  | 5, 1 => 0x18508108008818500104c2000042860864800820460000061802803000860023067a3148306051286140346006792186
  | 5, 2 => 0x6c608b00008600600c3056403060020800141971811460865c618531018000100040604000104200018a18219d181306
  | 5, 3 => 0x19e60629e6050060020861813014410121834001526120000234850861811921c01461960c60de3c00008c1186040081
  | 5, 4 => 0x608018600608e68c00604018614c5400060863120060851c204c8d70460804890c018240018a04548018604a180046
  | 5, 5 => 0x18c8c61811860001420120160c05c01800400400861807100c219318200318048020100018608d04109e000012
  | 6, 0 => 0x600228208218618a04204004218628228208208608418100618a041000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 4 s ws hint
  | 1 => checkCutEntry dom_395 roots_395 4 s ws hint
  | 2 => checkCutEntry dom_484 roots_484 6 s ws hint
  | 3 => checkCutEntry dom_502 roots_502 4 s ws hint
  | 4 => checkCutEntry dom_513 roots_513 7 s ws hint
  | 5 => checkCutEntry dom_519 roots_519 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_520 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_395 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_484 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_519 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_520 goalM u ys) : RunD dom_520 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_520 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_168 : ∀ i, 168 ≤ i → i < 182 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 182 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_336 : ∀ i, 336 ≤ i → i < 350 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 350 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split (range_split z5_168 z5_192) (range_split z5_216 z5_240)) (range_split (range_split z5_264 z5_288) (range_split z5_312 z5_336))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 77 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 77 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
def RootG (s : Nat) := ((roots_520.map (· &&& dom_520)).sublists.all
  (rootCheck dom_520 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_520 roots_520 goal_520 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_520

theorem low_520 : Lower dom_520 roots_520 goal_520 8 := S_520.noCircuit

def dom_527 : Nat := 0xf0f0f0f00000000
def goal_527 : Nat := 0x702000000000000
def roots_527 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_527 : Lower dom_527 roots_527 goal_527 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_519

def dom_528 : Nat := 0xf0f0f0f0f0f0f0f
def goal_528 : Nat := 0x702000004040c0c
def roots_528 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_528
def pairsG : List (Nat × Nat) := [(33, 49), (24, 26), (48, 49), (41, 57), (9, 11), (0, 2), (24, 56), (40, 56), (48, 56), (1, 3), (25, 57), (8, 10), (50, 58), (17, 49), (16, 18), (42, 58), (50, 18), (42, 10), (27, 11), (43, 11), (19, 18), (34, 2), (27, 26), (59, 57), (35, 3), (51, 49), (59, 58), (19, 3), (0, 18), (24, 58), (32, 49), (16, 49), (8, 26), (40, 58), (0, 10), (16, 26), (48, 58), (33, 57), (24, 57), (48, 57), (40, 57), (1, 11), (8, 56), (16, 56), (8, 11), (32, 56), (9, 57), (0, 3), (17, 57), (34, 58), (1, 49), (17, 18), (34, 18), (41, 49), (34, 10), (9, 10), (19, 11), (35, 11), (33, 3), (42, 11), (1, 2), (42, 56), (25, 11), (50, 56), (25, 56), (16, 2), (41, 11), (43, 57), (19, 26), (8, 2), (41, 56), (32, 2), (51, 57), (17, 3), (19, 49), (27, 58), (34, 3), (9, 3), (50, 26), (51, 58), (25, 26), (24, 10), (48, 18), (35, 49), (42, 26), (43, 58), (40, 10), (50, 49), (24, 18), (25, 49), (27, 57), (43, 10), (51, 18), (19, 2), (27, 18), (35, 2), (59, 11), (59, 56), (42, 2), (50, 2), (27, 10), (51, 3), (43, 3), (59, 49), (27, 3), (59, 26), (32, 58), (8, 58), (16, 58), (16, 57), (8, 57), (32, 57), (0, 11), (0, 56), (1, 57), (0, 26), (0, 49), (24, 49), (40, 26), (48, 26), (1, 18), (41, 58), (1, 10), (40, 49), (32, 3), (8, 3), (16, 3), (34, 56)]
def r1sG : List Nat := [0x21, 0x18, 0x30, 0x29, 0x9, 0x0, 0x18, 0x28, 0x30, 0x1, 0x19, 0x8, 0x32, 0x11, 0x10, 0x2a, 0x32, 0x2a, 0x1b, 0x2b, 0x13, 0x22, 0x1b, 0x3b, 0x23, 0x33, 0x3b, 0x13, 0x0, 0x18, 0x20, 0x10, 0x8, 0x28, 0x0, 0x10, 0x30, 0x21, 0x18, 0x30, 0x28, 0x1, 0x8, 0x10, 0x8, 0x20, 0x9, 0x0, 0x11, 0x22, 0x1, 0x11, 0x22, 0x29, 0x22, 0x9, 0x13, 0x23, 0x21, 0x2a, 0x1, 0x2a, 0x19, 0x32, 0x19, 0x10, 0x29, 0x2b, 0x13, 0x8, 0x29, 0x20, 0x33, 0x11, 0x13, 0x1b, 0x22, 0x9, 0x32, 0x33, 0x19, 0x18, 0x30, 0x23, 0x2a, 0x2b, 0x28, 0x32, 0x18, 0x19, 0x1b, 0x2b, 0x33, 0x13, 0x1b, 0x23, 0x3b, 0x3b, 0x2a, 0x32, 0x1b, 0x33, 0x2b, 0x3b, 0x1b, 0x3b, 0x20, 0x8, 0x10, 0x10, 0x8, 0x20, 0x0, 0x0, 0x1, 0x0, 0x0, 0x18, 0x28, 0x30, 0x1, 0x29, 0x1, 0x28, 0x20, 0x8, 0x10, 0x22]
def r2sG : List Nat := [0x31, 0x1a, 0x31, 0x39, 0xb, 0x2, 0x38, 0x38, 0x38, 0x3, 0x39, 0xa, 0x3a, 0x31, 0x12, 0x3a, 0x12, 0xa, 0xb, 0xb, 0x12, 0x2, 0x1a, 0x39, 0x3, 0x31, 0x3a, 0x3, 0x12, 0x3a, 0x31, 0x31, 0x1a, 0x3a, 0xa, 0x1a, 0x3a, 0x39, 0x39, 0x39, 0x39, 0xb, 0x38, 0x38, 0xb, 0x38, 0x39, 0x3, 0x39, 0x3a, 0x31, 0x12, 0x12, 0x31, 0xa, 0xa, 0xb, 0xb, 0x3, 0xb, 0x2, 0x38, 0xb, 0x38, 0x38, 0x2, 0xb, 0x39, 0x1a, 0x2, 0x38, 0x2, 0x39, 0x3, 0x31, 0x3a, 0x3, 0x3, 0x1a, 0x3a, 0x1a, 0xa, 0x12, 0x31, 0x1a, 0x3a, 0xa, 0x31, 0x12, 0x31, 0x39, 0xa, 0x12, 0x2, 0x12, 0x2, 0xb, 0x38, 0x2, 0x2, 0xa, 0x3, 0x3, 0x31, 0x3, 0x1a, 0x3a, 0x3a, 0x3a, 0x39, 0x39, 0x39, 0xb, 0x38, 0x39, 0x1a, 0x31, 0x31, 0x1a, 0x1a, 0x12, 0x3a, 0xa, 0x31, 0x3, 0x3, 0x3, 0x38]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x131313020202, 0x1b1b1b020202, 0x222222020202]
def goalM : Nat := goal_528 &&& dom_528
def NN : Nat → Nat
  | 4 => 7
  | 5 => 65
  | 6 => 155
  | 7 => 84
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc9781e4ebf0d5375b860c96c5f0f284f588e8966493260a03bb97162
  | 5, 0 => 0xfd9dc449f964aa30f84af2baf482ed27e9691317e52ef103e3eda502e27ff7a2e22c76a8e166eb70e0a245cbdc95eab1d64a0347d2ab2ba2d273e70cd1c1ae05cb4ff8e0b9f088c9b63c5ef1b482ba55b3261427b30bb3c1afe07d5fab682245aae80d4ca89151c5a5ba0c4ba4b10931a166b89e9cc47ba89b44e1a5900748878c0b3e8b841b64fc80b453a57598017574bf3c36710f163a6ccdf1616b37d79869eaff8a69d38b87680850555ed18d805d9bef6f5ae0e0f158fd8a8558741b7051ed40ca4d46282c3bd64e3a379988c3342ab3d72a76de23264830071eace89e1c6a5e411afcc2a2175adc6c13d8abf20d4ad1020ad3eb080438e6dc0088c0e0
  | 5, 1 => 0xfe0663f2
  | 6, 0 => 0x61d22e4b5d9b55405c7b02ff5b1a7daf58527bf4552add5f54b96ccc5361ed29535cc69e52daeb6a4ed3ea1d4d132b0c47bdad0446899e3845e3514445ab4e5344e7bba84478b1b0440f497e43a788253feb420d3cb40ec83c9374e7396d8fd23968b943391adaf538e8c4dc37df71ca37b4e1ea3620751b35340a592d2766122b65697f298b691926ff690725fed93e24235ad223e4738e23af95f1206433611e8a8bc61d263fb51a54cc9d1524e27914f5eead1409ea1e140082a713e05937134a5f611145c8b110021b390ecddbe90b7052850b6e8a0f0b6b7bf60a21b2010839925805f8c1fb049473d2049320af02ec397301d6dedd011f968000957d07
  | 6, 1 => 0xd0b2de2acf64ecb3cee91731ce5ccb7ccc2db96ecb673e59cb08d1e1caad909acaa603f4c98d3df3c8d8d14ec894859bc59a1fc1c45a0d49c44d47b3c3e64868bf5a3f77bdb37688bd998066b358a598b297c796afdcf8fbac3e3dc0aabbf244a9f3e52ca9ef0e9da96f1a36a316b356a0cc2f7e9f7bc5df9881a531984de9049785be6196d7e37596d30ce695726ca190bc9550909941268de421dc8c62681b87d883a08486d8018466ae9183d0b4bb82290004820f0c127ea2ad0e7bf4df697a5f1a9077bf2040751976097464168970e2e53470b4b3046f1fc9a86dfceab66de87f5a6c22ea506ab14c1568daa62868d5cf99689a5c57667bf4c561fd7452
  | 6, 2 => 0xff7da0e5fb513026fa8a94edf996c049f85450cef84f7a3ff702a231f6d60e9bf608e753f5f79986f2dcc044f295616cefddda65ef290268ee4ec75eed14ffe6ebc2586ceb929051eaec3cf1e3e8d603dea40bd6de834010dca93faadc0d00b1da286819d8b62178d7024a1f
  | 7, 0 => 0xc1c86a5bc0e03709c00146e5bec13e3dbb78fa15b7fd9d69b3e83135b038cdb0aea3e454aba704fcaba22e6da62f7472a15648f79f150c9a9d1f6fec9ac1dd2792e607d592cc13e38f5fb4df8d956ca98c9745b882b7a0e17eb9f2877cdff22178ecd3ef7738fc9674be4a5f748c7dac6d380ad0690f83c55f90f1ee5e0ea6725dd032dd54a8fd25541ee3ac52ce7a0d4af2a4bb4ab1230d4a2a97a34a25c11449a5ccad44a5189037bc70d8357bb4322f4793972c991a922b11d46e24bd8a78249d610824076732213b33881c2d5a561c2b91e01c2883c717fbc88f1550288010ed2df110e857621036f8d60e6d31dd0911589f090c821006b4a157027ee22e
  | 7, 1 => 0xfdd207b7fd1d9b12fcb1b576f39a6816f3959187f33df63bef6113a7eab2f7e7e9732949e7fdc9d6e021f484de32fce4dceac13fd9518d6cd6572792d34313abcbc21dbac75c9e4cc6ce2167c354cf67
  | 8, 0 => 0xfe4558e9cf7e460ebc640ccdbc5f363e9d544d899374a8b289a9dbc06ecbae43638b81de5bafac8c4638bc033d5622630d6ebd47
  | 9, 0 => 0xf0260ba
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
  | 4, 0 => 0x92fd6a249f00d02498e169e48068502492e1695470b4f0246a7c5024
  | 5, 0 => 0x784450304b2632d461d623c462812c986f118a59319d2d24af16a30a0964c67cb502c98ae169e58ce919c04b25c2d461164bc46282ac98ae169158cf080a04b262bc5a9564c574b4f2c974b51845
  | 5, 1 => 0x8ce8f8a04b262bc5a555d23140c12c6724450258af169e04af16a3080964c478b4a2c6744450258af169104b2623c402961bc5aa91ac98cf118c59f1a11a04b2633c5a4d64c67cb48ac978b50055
  | 5, 2 => 0x9311d2314b25d2d461564c378b4f2c46eb518258ae16a304b262bc5a3d633a5a4012c986f169158cf119d02b261b65a8d633a5a8c4ac678b490259311ba314b2633a202964bc5a8c32c96eb51855
  | 5, 3 => 0x8d08d0a04b262ba5a45633e5a8c12ba5a4418250125c2d3c92633e4629664578b4f2c988dd6a058cf488a04b25d11140d64c682b512c978b4f04592e16a33cb19e232e0964bc5a9422c978b48845
  | 5, 4 => 0x4622284025
  | 6, 0 => 0x9319d2d5445804978b518458cf15231409a33c5a8ce0268ce96a3340980498ce888a58ce96a3220980498af169159319e2d5645a33c5a8cc0269319e233809a4c674b562369311e2d528da4c578b519e69519e231409a33c46281006
  | 6, 1 => 0x9f2633c4665a7c98cf0d116012633a5a8964c6788ca0a68cf16a33a09a7c98cf118d68cf118d1409a5498cf119a60119d2d2209404988f16a058ce96a44609a5498cf1691601262bc5a7966c98cf118a69319d315a8da4c674b51a26
  | 6, 2 => 0x12633c5a4966c678b552369319e2d4e8da4c6789918a69d19e231409a33c508c50260119d315a8d64c674b501a69319d2d4045a33c5a8ca02601262ba5a8d64c678b518b69319e2d2235a33c468050269319e231a058046788ce025
  | 6, 3 => 0x952633c2229a33c5a4450268ce9a2d4609a33c462810169f2633a4669a4c678b5196601262375a8d64c67844502601262b85a8d67c98cf11986972633a5a45a7c98ce969169319e2d568da4c578b518469319f2d4669a4c478b51856
  | 6, 4 => 0x9319e233405a33c488c50268cf16ac4609a33c5a4410069d2633c5a51a4c678a888a69319e2d2205a4c674b519969d2633c4029a4c674b4d1169319e284029a33c466850268cf11911409a4c678bd69169319d2d4635a4c678b118a6
  | 6, 5 => 0x119e2d440964c67880d0a69319e202229a4c674b519869319e274629a5498ce918a69319e2d4625a33a5a8c50269b2633c5a45a33c62b518268cf16a34409a33c5aa888269319d231409a4c674c16916012623a5a8d404678445025
  | 6, 6 => 0x9719e2d2209a4c478b518a69f19e2d2209a4c6786088a68ce96aa4609a33c5cb48826972633c22298046748c50258cf16a03409a33c5a8088260115e2d460964c678b562069319e231401a4c674a918a6012633e5a8d64c378b519a6
  | 6, 7 => 0x9f2633c5445a7498ce918a68cf16910405a4c678b518e69319d284629a4c6788cc8a69319e234229804978b51855932223c5a8da4c6786888a69f19e233409a4c674b519469319d234029a4c678b519d69315e2d4681a4c6788c68a6
  | 6, 8 => 0x8cf182d2209a33c5a8cd8260111e2d460964c678c969969319d2d2229a5c98cf118a68cf16a43409804986f16a359311e2d548da33a5cb518268cf16a33209a33c5a688826012623c4629633c466810168ce96a34009a33c5a8c6826
  | 6, 9 => 0x25498ced18a69319e231405a4c78af16a368cf16942209a4c6748cd0a69319d232229a4c578b519169f2633c4069a33a5aa91a069319d2d2209a4c6788cc0a6
  | 7, 0 => 0x12633c5a8d13009319e2d5445804e9319e2d40c0233c5a8cd02600024c6784452808cf16a32209a7c98cf16a340e024c678b562369319e2d548cd3c98cf16aa4645c04f9319e2a46c0233c5a8c1016012633c466853009319e23222980498cf169104d2633c5a911827
  | 7, 1 => 0x13e4c678b48b00952633c5a8d80498cf16a300c024c674b5523600024c6748c52cf9319e2d4645c0498cf16a034c024c678b5011600024c578b51ac98cf1a2d4609c0009319e2d44a024c674b51826000233c5a4412809319d2d4629804678b522304c024c678c56a36
  | 7, 2 => 0x12633c462813009319e305a4580009311e2d46b2633c66b51a07013e4c674b51b009d2633a5a8d80498cf16a332c024c678b4d116012633a5a8d03009319e2d4635a6c98cf16a334f2633c5a8c50270119e345a8c13009f2633c4669804b9319e2d22c0004674b51825
  | 7, 3 => 0x9d2633c5a8c53c98cf16a34009e4c678c96aa46e000498ce96915000233c462812c98cf16a34029c04678b518200c024c678a918a6012633c5a8c0b009319d2d466980498ce96a322c024c678b51986012a4c6788c5300972633c5a8d804678b518a04d2633c5aa91827
  | 7, 4 => 0x9319e2d464413809d19e2d4609804678b96a304d2633c5a8c88a70119e2d4680134e9319e2d548dc04e9319e2314d2633c5aa91a07012633c508c53009319e2d465180498cf11a014d2633c5aa919979319e2d548c6b809b2633c5a8da4c678b96a304e0233c5aa91826
  | 7, 5 => 0x12633c5a4453009f19e2d460980498ce9a2d46d2633c5a8cd027
  | 8, 0 => 0x498ce96a35012633c5a4564c678b519a69319e2d4645a7c98cf16a369d2633c5a8da4c678b51a060119e2d460964c678b55236012633c462964c678b518269319e2d4629a4c678d16a36
  | 9, 0 => 0x498cf16a35
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x50500000404000040404040c0c0c0c30303030f0f0f0f30303030c0c0c0c30303030707070730303030303030310101010f0f0f0f00f000f000f000f0070007070707070000f0f07070f0f0000f0f05050f0f0000f0f03030f0f0000f0f00000f0f00000000f0f0f0f00000000c0c0c0c00000000a0a0a0a
  | 1 => 0xa0a00000a0a0000a0a00000808000080808080f0f0f0f80808080c0c0c0c80808080a0a0a0a8080808080808088080808000000007070707070707077070707030303037070707000000005050f0f07070f0f50505050f0f0f0f50505050a0a0a0a505050507070707505050505050505505000005050000
  | 2 => 0xd0d0d0d00000000c0c0c0c0f0f0f0fc0c0c0c0c0c0c0cc0c0c0c08080808c0c0c0c04040404c0c0c0c00000000c0c000008080000b0b0b0b0b0b0b0bb0b0b0b03030303b0b0b0b00000000a0a0f0f0b0b0f0fa0a0a0a0f0f0f0fa0a0a0a0a0a0a0aa0a0a0a08080808a0a0a0a02020202a0a0a0a00000000
  | 3 => 0xf0a000008080000f080f0808080808f000f000f0f0f0ff000f000f000f00f000f0003000300f000f0000000000f0000000f000000f0000000c000000f0000000a000000f00000008000000f00000000000000e0e0e0e0e0e0e0ee0e0e0e0c0c0c0ce0e0e0e0a0a0a0ae0e0e0e00000000d0d0d0d0d0d0d0d
  | 4 => 0xf0f0f0f0c0c0c0cf0f0f0f0a0a0a0af0f0f0f08080808f0f0f0f08080000f0f0f0f05050505f0f0f0f03030303f0f0f0f00000000f0f0c0c0e0e0c0cf0f0a0a0e0e0a0af0f00000f0f0000f0f00000c0c0000f0f00000a0a0000f0f000008080000f0a0f0a0f0a0f0af0a0f0a08080808f0a00000f0a0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8000080084400080000090000111048000011c64905c10a9520000087790007ffffd1067472ef755adfffff8546fff1ac0851064440cd4052021b24854018d7ffffc00034722e754adfffff0006fff7ffffc00034722e754adfffff0006fff7dfffd1067472eb3518dffdff8546ff6d59fb428b08cd792975faabcdb317325f5bffc08038772a3d4dffefdf0217f77ff7ffc448b7b32ef7effff6ff12aeefbff7ffc44897a30ee3ef6ff6ff12acafbff7ffc448b7b32ef7effff6ff12aeefbbf5fcc44887830ec3ef6f727512a8ab9653f791067032e33518dde4db8546e720000011064000c1001000000085400000504011066012e11518d420008542610
  | 1 => 0x3b376018f11410900000ed42400000003b374008d10010000000ed40000653f7bf3ff2baf3b538dde4dbfdc6e72000003f3fc288d18030000000fdc0000050403f3fe29af19538d42000fdc2610000003f3fc288d18030000000fdc0000000002e3982881080200000007880000fffffc0c03d772e7fcfffffff023fffffffffc0c03d772e7fcfffffff023ffff9ac0840c00d450c4ac7221b24023918dfffffc4c8bff72effefffffff12bfffffdfffd1c67d77eb3f9dfffdff877fff69dc4851c66d57e91f9df63924877b794fdfffc0c03d772a3f8dfffdff023fff6f8fbfc0c01d650a2a852bddff023d9e640a0300801864002800008d8a0015146
  | 2 => 0x98c086ef98fcd188aa52219247ab9184e53f7bffffbbff3bfbdfde4dbffffe72800003fffcb8dd18ab5200000fff9000800003fffcb8dd18ab5200000fff9000800002ef98b8d108aa52000007ab9000800002ef98b8d108aa52000007ab9000000003bb7480cd10810000000ed510007ffffff3ff6fafff57adffffffdc6fff7ffffee39b6fa3ef56adfffff7886fff1ac086e3986c81cc062021b24788018dff7ffff7ff7bbfff7fffff6ffffeeefb673f7bf3ff2baf7f57adde6dbfdc6e7b070403f3fe29af5d57ad42200fdc2619020003f3fc288d5c072000200fdc0009070402e39a29a34d56ad422007882619020002e39828814c0620002007880009
  | 3 => 0x3b374008d10010000000ed400000a4003f7fc788d5c2b2001020fde80886f7f7bd76f732e7f79addf4fbcdeeefa2a604bd74f73286d68a0554324ce8cda2a604ac70b73206d68a05543248a8cda0a4002c70870004c28200102048a808800200393470308014000004024c4044200000393440008000000000004c4000000000393460108014000000004c4040000000393440008000000000004c4000000000283000000000000000004800000870403fffeb9ff5dffff42200fffb619820003fffcb8dd5caf7200200fff9009870403fffeb9ff5dffff42200fffb619820002ef98b8d14cae72002007ab9009f8fbfffffdfeddbaab52bddfffffd9e6
  | 4 => 0x9ac087fffcfcdddcaf7221b24fff918d9fc487fffefdffddffff63b24fffb79d9ac087fffcfcdddcaf7221b24fff918d9ac087fffcfcdddcaf7221b24fff918dfafbfeef99fed1eeae72bdfff7abd9effffffeef9bfff3effefffffff7abffff9ac086ef98fcd1ccae7221b247ab918d808003fffebddf19eb5b00900fffb504078403fbfeadef5dd7ad42b00fdd371d40a033bb7787cf13c10908d8aed57546008003bb7484cd10810000900ed51104008003bb7685cf11c10900900ed53504008003bb7484cd10810000900ed511042f644bf7ff7baf7d7fad57632fdeaedb0a4003f7fc788d5c2f2001220fde8089002003b377038f11410900402ed42442
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x83ca1e025135c851a01a2c1b3451d1c277c91f7df977fab65fda921f3d7fda32fdffe3ffffdf77fffffdffeddbff6ffffdffe3ffffdf77fffffdffeddbff6fff8dfee29effdf45fbb0fd6dedd2f36def8836e08206880549a0256de0c28025cdf5cb037ff95772f7ffd8be0d197f4bf2793001ecf38c36a2143c8000db3162250df8029cfbdf44b210fc000dd273682775c9037df95772b65fd8920d197f4a3275c9037df95772b65fd8920d197f4a327401017da84232a65fc09204092e0a307401017da84232a65fc09204092e0a3075c9037df95772b65fd8920d197f4a3275c9037df95772b65fd8920d197f4a3270010161000032044f009200090c0210
  | 1 => 0x834e08006880508002541e0c280240d0834e08006880508002541e0c280240d75c9037df95772b65fd8920d197f4a3275c9037df95772b65fd8920d197f4a3270010161000032044f009200090c021070010161000032044f009200090c0210000000000000000000000000000000008ffefe9effffcdfbb0ff6dfff6f3fdef8a36fc8206a88d49a0276df2e680b5cd8a36fc8206a88d49a0276df2e680b5cdf7cb1f7ff977faf7ffdabe1f3d7fdbf2f7cb1f7ff977faf7ffdabe1f3d7fdbf2f2031d630020ba45ef02be122d0c93d087ca1e1ef977c8f3b0da2c1f3473d9e287ca1e1ef977c8f3b0da2c1f3473d9e283ca1e025135c851a01a2c1b3451d1c2
  | 2 => 0x82021c0200208841a0022c12240091c077c91f7df977fab65fda921f3d7fda3277c91f7df977fab65fda921f3d7fda3272011d610020ba044f0292122d0c921007c81e1cf977c8b210da001f3473d82202001c0000208800000200122400900002001c00002088000002001224009000f837e1e30688374def25ffe0cb8c27dd8836e08206880549a0256de0c28025cd8836e08206880549a0256de0c28025cd7c35e1fdaeca37ae5fe5d3e4cbae2e3d7dfde3fdffdf77be5ffdd3eddbff6e3f7835e1e10688370c4f25d3e0cb8c261d7835e1e10688370c4f25d3e0cb8c261d0834e08006880508002541e0c280240d0834e08006880508002541e0c280240d
  | 3 => 0x8a36fc8206a88d49a0276df2e680b5cdf207fd630420bb4def03fff22d8c97d8f7cfff7ffd77fbffffdbffff3dffdffa86cffe130c73c95debc37fff24ce9dda8206fc0204208949a0036df2248095c88206fc0204208949a0036df2248095c882cefe020431c959a0036dfb24c095ca82cefe020431c959a0036dfb24c095ca8206fc0204208949a0036df2248095c88206fc0204208949a0036df2248095c88206fc0204208949a0036df2248095c87ffdfffdffffffbe5fffd3fffffffe3f7ffdfffdffffffbe5fffd3fffffffe3f7a35fde106a8bf0c4f27d3f2ef8cb61d0a34fc8006a88d08002741f2e680b40df7cb1f7ff977faf7ffdabe1f3d7fdbf2
  | 4 => 0xfffffffffffffffffffffffffffffffffa37fde306a8bf4def27fff2ef8cb7ddfa37fde306a8bf4def27fff2ef8cb7dd8a36fc8206a88d49a0276df2e680b5cd8ffefe9effffcdfbb0ff6dfff6f3fdef8a36fc8206a88d49a0276df2e680b5cd8a36fc8206a88d49a0276df2e680b5cdfffffffffffffffffffffffffffffffffbffffe357bdff5def3ffffbffddf7df8bfefe8257bdcd59a03f6dfbf6d1f5cf8bfefe8257bdcd59a03f6dfbf6d1f5cf8a36fc8206a88d49a0276df2e680b5cd8a36fc8206a88d49a0276df2e680b5cdfefffff30efbff5defe7ffffefcebfdffa37fde306a8bf4def27fff2ef8cb7dd8afefe8206b9cd59a0276dfbe6c0b5cf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20820000001040c000000420c000000210500000010820000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x60820000003040c0000018202000000a102000000508080000020408000000c20c000000610500000030820000001840c000000a20c000000510500000028820000001440c000000820c0000004105
  | 2 => 0x260808000012040800000902020000012105000000888280000040414000001c20c000000e104000000708180000038408000001c202000000d10600000068820000003440c000001a202000000c106
  | 3 => 0x80310300004018810000200440c0001002204000040910280000240414000011820c0000051105000002808280000134418000009a208000004d1030000026083000001304100000098206000004c102
  | 4 => 0x1a031020000c038818000601c408000300620600018031020000c01081800060084080003002206000180110200006240814000302440a000180e2030000c011030000600881400030044080001802203
  | 5 => 0x20071020000e018818000700c40800038052060001c029020000e010818000700840800038022060001c011020000e00880c0007004402000340e2060001a071020000d03081800068184080003406206
  | 6 => 0x242610300012130810000901a40c000480c2060002406102000120108180009008408000440e206000220710200011018818000880c408000404d20600020269020001013480c000802440a000400e206
  | 7 => 0x980110200048020808000b0a240a00058502050002c0890280016040814000b00a40a00058042050002a4810280015140814000a82440a0005406205000284810280014144814000a02440a0005006205
  | 8 => 0xa00690300050034810002689840c001344c2040009a071030004d038810002680840c00134042040009a011030004d008810002601c40c001300e20400098031030004c01881000260084080013002206
  | 9 => 0xaa0910280055040814002a80440a0015090205000a80910280054044814002a00440a001440e206000a20710200051030810002880840a0014402206000a20110200050048814002801c40c001400e204
  | 10 => 0x1202690180090048814004801a40c002400d204001200690180090034804004800440a002304d20600118261030008c038818004601a40c002300c20600118031030008c014818004600840c0023002206
  | 11 => 0x22801102800d4144814006a02240a0034406206001a203102000d101081800688084080034402206001a201102000d0014818006800a4080034005203001a002103000d0010810004a82440a002404d204
  | 12 => 0xb0202698205804134c102c0201c608150180e3040a1202698205051038c10282691860c141340e3060a09a0718200115018814008a80840a0045402205002280490280114018814008a00a40a0045004205
  | 13 => 0x4a01a071822500d030c11280680c60c94034063042ca280118296015048c14a80881c60c540440e3042a01c0218206490010c14302892060a18144123050c0a20318285890134c102c4801a608160404d306
  | 14 => 0x8c01203182c6009010c16300480460b18014903058a9180218345406008c122826810606d5018043046a00a4618326412018c15320900460a950384d3064a1a2021822504d038c112826804608940340e306
  | 15 => 0x15902412305ac12001182c6095010c1630048a060b1802412305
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 80 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 80 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 80 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 80 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 80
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
  | 4 => 12
  | 5 => 254
  | 6 => 1152
  | 7 => 449
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcefe08d9c34c907cae92a4e5a105185f9d572dfa9a4e2ad97943adc06685267b36165ee91ad448e30dd6a45c07b8472c
  | 5, 0 => 0x3f1e92623e8addb43e0386bf3c9374e73b6b01833a1bd04339283b0637bc70d83608b91335f13e9b35b5dd4d3395afc83103a1513041bf1a2f4793972da59dfc2d4044032d2766122d1107252baebc772b809ebf2b1328872ae785082960fafa28f1497926ff690726ca881e2522ef0d248581f821b091541de2c12e1c379c921c2b91e01ae01d091a0d26bf19b0c6ca19a05203199742ea1929ccb2189d830217bdfc57153552201460f8e2128bd64811da4287101fc2df0fa6b1750f6d28e60f6852570f2d35db0f2238b10f0260ba0e76b2590d46d0790c6937e40c191e590b0f8070098925a6091beec70409f154031fc773027a10c00194b66000ec75eb
  | 5, 1 => 0x7cef0aec7cedf9297cea345d7aef1c2f7a52e9ce79d0f17878b2c7c777ca57e377259e5b74bb0f6d73acb4d97159f7f5713a86f170cd10b96fc103376eeb863a6e7a06926d7e1fc26cfdc17a6c904b42682dab56659d6bb66568be5064099ca463ca434262800bf261a33a7f619f0db661979dca5ff1f9555e576b345e1e853a5e0ea6725df314835db10f025d50db9657d696765700956e56fbbedf56cefdd355c913ef556099a7550a8eaf54fea285519d149a50c8738c5085e034502ebb3e4fbb43c44d3ac56c4d2f3fb94cbf15234c519eeb4af2a4bb4ab58a7a4a34d9df49a5ccad49a0e286490d4052482ab19944da6afd43e493b743dfbd284215a9c3
  | 5, 2 => 0xb5926178b5275182b0eb0216afa4e7bcaf38ea9baf112fffaecb7463aeb5ba8cae0f1f35abfcdce1aa646f2aa7ebeb8aa6e88dcda4d71162a41b7c6ba3e2bedda33be5fba12e800ba00a12709f37c43e9eef86bb9c88e6059b99b8d59abbe01c98f1888f98b21265987b13559785be61970773369699fcfe957f2ad693854bc0935efd5193574d3a92e9d70292c3f88e9212021191f34ece9195077a9128e06d900b0ca39009fae0900636148f5fb4df8f1948838e61dc158c33368a8bc5c0528b7c96f98b2975ee89fd18968940c0b9879fde65873dc56586c8b690859610ae84a0f8868469bcaa83ee5c6182b0ac6a8263291f80694a097d2fecae7cef8d3e
  | 5, 3 => 0xff46a382fe525c11fdbd55a0fd98edbafd1430cafd0f5a3bfcf7ca68f66d23eff61c6608f297a4d4f083098ff02b2eb3f01e575ceda34b66ed7177e3ed52bb2eec2aa1cbe943f2c9e79e098be6e21152e456557fe4330a33e3376147e32d255dde6bfa97dced3612da2f3520da0a0d6cd9431e26d64ea574d623c110d4d330b5d1772ce9d14e0572d078da02d0784eafd02659e5cd7d3165cd5e1889cce4d860cc088067c997d41bc9957ae9c8d92831c7711e95c6f94031c66a15a9c559a184c3db376fc332a3bdc1e743cbbec13e3dbe8e3863bd5c4cf8bbf94b1bbb78fa15bb0afb5ab9e3f346b7e835adb6a06b6db604d840b5bd267a
  | 6, 0 => 0xcb3d9820caa99c80c83a1b10c6120b50c41fa1f0c3d23900bf6aff00b8ddc340b7415930a9293bb0a4063ca0a3734120a072fe509e3a67e09da1ae209bab83609b3591c099be32e09816880091bc81d090c821008e3ad5f085d42dd08553bcd081053e907d83a2c077053ab06b4a157063ff759060cd6bf05ecad4f05d4d86f05aede1d056e4457056cd5c0053ff4f804ed5cea04c21b9504b3005704ac605604618c3e042fca4e03ecae35037ff6290357072b03386ff00314f50602d0804902b6be6902b47aab02afa41c02917bf30230e9d201d788a301d2b21401d0d06801a2f2a101241de4010a35cf0101f05e00cb7710005e00d80057c363001c03da
  | 6, 1 => 0x1de8f2771db1a1ae1daa893e1d70b7a61d4f92231d4654f71d3888941d22af4a1d1dd8bb1c2883c71b8b6fb01b25cea61af43be31ade55941abd542f1a97ee6d1a1fc8741a1eca97197221b9192975a31922e132188a460e187c3ef01853e7a0184dd94c17f5d2b717f32ae317c6a949175c50d216cb007915d2c02015d07c6215ceb3ec15ccc0cc15cba5d31550288014f78c5e14f1c1e414dd986c149ac900148a1626146b8d3113d1fcd712edf1a312ae272a11efa5a711713968114ebebd112754911103c330107e2bb7101695a20fd568ce0fc3ac9e0f93ca010f0260ba0ef34a8c0eaa1d8b0e6d31dd0e35e3ba0dead9580de866d90db4d2390d6ebd47
  | 6, 2 => 0x29e43b73298c66a628eab5a328e86c7328c6db6e28b0079d28aa4f66285b7a5e284487d92840f8fb283b78c0283685fa27d382c327ce028827366c592725ebd526b4dbd12699a8ff2654e90625f20e2725d7ab302567c37524bd8a7824b4f67a249d61082422057c24209e6a240848a623e703fe23b7490b23899f80238419a72367cd8023596e87233b705a2301a3f822fa5748229ba40c2296cd7d2264e24b21b0915421868fa12126912320eb061c20e1d01620b91aeb207e63752022f904201e2275201c809d1fc69b7f1fa1cba91f9077f21f892b981f5dfbd61f5925471f3444a61f30f4751f0714081efd7a611ec37e3d1e60ac841e4083141e040043
  | 6, 3 => 0x35f8496c35b5dd4d358c3f863589534f357bb432356e2ff334c55077341dc654340707d333f5ff4833d8049733c8943e33bbfe3733892e7032c35a5a32b3c11032a52d4f3292909a324a5239323f97fa32197c1832160f3631ee757a31dffa6c31dcdc0131c8abd8319ed7e7318d202e31801e24315f92e430c218c830b568dd308cb95d3054c72a3049e5e23047f2a53041bf1a3040ad57303ce88b2f9001d92ece53d22ea771672e41d05d2e1ddba52dd955e62db8c6b32db3f0242d3acc4e2d2c7f9b2d063d4c2cf0728d2cdb97702c991a922c41f1022c3ee2e92bf8e1a42bf40b152beaba152ba3a3d22b98f3342b17c7752b11d46e2aa15e862a17450d
  | 6, 4 => 0x44f8ddb843ebf55443e9109343de1a7f43cdb9af43c8e320438e0c004361dbdb4333863543306c314320fbc042ba895041f3582c41ee819d41aebc0b418fe6e041653282414c79f741259ff4405c713c3f778adb3f5df2b93f35d7db3f07e5263ed24c4e3dd1e1823db6d7b23d8a7e9e3d8976753d5622633d1d08663cfcad943cf820063cc160f23cbc8a633c96b9413c56143b3c0e5f793c046e2a3ba801c13b85fc253b6f1e7d3affd1743af292933aa21ceb3a24d49539e3e82b39e1dfc439b75e5d3901969e38f7fc1738f3410c38f108f437e5595537c22bfd37c1070537bc70d8373ca02136e5e2233693d9ed364e1287363550a73628cd6535f9b5be
  | 6, 5 => 0x55f5a16755f0cad855de4e645598aae65523292254b253e854a8fd25541ee3ac53e3203a53e2da2052f1bcb452e2391d52d8538252c3d8de52b0e9e0524235fd50f52e1950d2d96950b95ac150a5782c5067279d502f1eb150172fd65013ab724fe1dfde4fdb9a334faac0884f71fcbc4eec6d034ee535504e8861714e8757174e4c1f314e384b0f4dff576b4df1cb034dc205b84d92d3e14d6ef4044d315df74cb005524c37ca814c1a46d24bda6a3d4ada64c94a5ed00c4a0f375949cae6e4497e799e496e22d5495f01484917f17f4900ac9d48ef5ed0489276a14812293a47b56ecb46fa15b646f46e5746e3269a46ba3dbe4638bc0345c41205456653f0
  | 6, 6 => 0x6687703a661f6d8b66103281660dbe6b65a4cb44659ff4b56588c363650a4dab64fc638264112fd06406ed28638b81de6383181463553251633b63b7630bb27962b2a5d1628fa71962751624626757bd6233790d61c602d5619a1df1607f48a960093ece5fecf3c65fa722595f9b3d755f90f1ee5f53cc385f0d46445efc45c85e8ecf905e6c397d5d8ff1565d6d0d235d2b39105cca6fa35c97c29a5c82b4a05c5a95315bf8aba95bafac8c5b6311f55b38099b5b25184f5af59bbd5ade58fd5abb1df05a82bbf65a69d53d5a3c20365a16176d59758d7a593413fa5926928c58b00242588848dd5868ac1b57fb35e357ef2af057cc3bf8577354e957228d39
  | 6, 7 => 0x74e2048c74a4c91c743613487435541c73a65486739b4a607317d14d72b73f2c72a23d72722947fb71dec2eb71db57cc71d9ec5c71addf6071729830716ad64a714aacda712441c8710521f870dc1ea270d4232070b5947870af01267000465f6f9eb6576f141c856ef2cc216ecbae436ec268fc6e82f42b6e63b0296e2d5fc46e2441e56dfa5ab46df7ffd56dece74b6de691ff6d29b8a86cec38966cc9cc6f6c860d116c6fb2b56c4025456c0ed1386b84add26b7825c16b17379a6af2fb956ae9cbdd6ac71e9a6a970b926a963e496a4d0f006a01ab77690fdaa8690f83c568e515a668de693668c475446872a02167aab76d67a7d10c66db2cdc66ab59c6
  | 6, 8 => 0x82a5166c828ee54e8264f19582601b06819f665d819a8fce814fdd2a8130fb408104811180dc27f680c3c22a806458e17fe5ce267fe38c407fdebcc77f806d9c7f7616087f71468f7f3072e57f2f1f9b7f2e3a787efba5877edabe4d7ed016b67ec1a9637eb9f2877e6f68e67e6ebc337e5b860f7d86d4407d57fa707d42d15a7d40a7707d0d91217d0c1f4c7c27d5d37bccb49f7ba6d3ae7b8ea1d87b0e85e97a6872bf79dc0d6e799dbe5f794316a2793cddd9792f2bd578ac55b2785d149378458c79782bb0cd781726d577f98e5677ab11c277894b7c774eaa587738fc96768557eb7683142d765a738775e69293759f69ea754f7ac47539f7f9750d6dfb
  | 6, 9 => 0x907eb6669061e12a903d756d902992d890282103901e14b39011402e8ff3309b8fa740fd8f97c61e8f5a09328f27f9508e5804c98df646a78df23aa88ded64198dcc116c8d8372178cf80f258cf651438cf17ab48c8929e18c6f35ef8c4591fc8c11c50a8bc942c88bc46c398bac37d98b5ed5758b3fad268b22dd288b1e06998ab566f08ab090618a96d33e89e0929689a9dbc089a9368c8993520588c625e0885d86378858afa888451f5b877ec0b9874c40ca8656c7a486443d2f86312f11861a5b4085d09cf085c9d4318560ce40849c45b5847c2ec1846f77cf8469bcaa8440437f843c374b8363d7d4835c61ca834d673082c99e3982b8141b82a5953e
  | 6, 10 => 0x9dcfa0319dcc92189db2d4f59d9cbb789d66a6939d54ffad9d544d899d1f6fec9cc8465c9cc1da389cb705f59caf53bc9c1f488e9c0c8a9f9af96b039a6842819a6273a999d2494f99cd72c0995d5124994d30c899365cf799199f0f98c5770b98b82ea69887b60f98739ed09828166e980a92f097ef37ec97aea6de9761ad099758390296f436d196c291f896a0c84d967fd98b9653187f957f2ad6956cec66954e831595377d7c9524ff3194b99f9e948e9e009462ba9d944cfcf793dfc3e19374a8b293621e3d932cc93292e607d592d0ea7292cc13e3924a2aef92487d5f91db072791c993e3918819f791715b7691496bad912193fb90b5aa7790a2d5f7
  | 6, 11 => 0xa8fefdb4a8abea93a8680696a8470660a8307b8da7d26421a7973028a756483ba70051e1a6f75e80a6cf0f01a6aee591a69029c1a66198c9a6416f59a62f7472a627b236a618ebbba60b8ae6a5b04c12a5ab7583a4c1b390a4a41baea4667cc5a440a3cba4249161a42360aca41f040ba40f83caa3b2efb8a3aef473a38db9a2a3739004a36f2267a34cb811a3467a83a32b2964a2dd1fc2a274cad4a2298196a1ab3a38a19887ada18f3d88a15648f7a1232862a0ff0d99a0c86963a09dd9d8a09c7baaa08b4f639fd2967e9fcd16439f7d55f99f710e729f150c9a9eae30b69e3ededf9e3d16699e3a08509e2eedd19e14c4e09de6dc839dd476c09dd168a7
  | 6, 12 => 0xb85437f9b846b564b8257193b8025fd4b7bae0cfb7a673d9b7409318b73f4618b69f967bb690e62fb68922d2b6891b2ab61a55e5b55d58cbb55155d6b51c1c21b4e16e1bb4c67b97b4724aaeb43f2a19b42ba622b3e83135b3b9db8fb3ac6dc3b3a7511ab394960db334bc0cb2e322a0b2d05513b263ebdeb1fb8f5fb1591820b1518b80b0f07877b0eba1e8b0249487b0186a7cafd2b5e1afab2d67af49eecdaea3e454ae89648aae019898ad8b5341ad818379ad7e7560ad5c216aad2358f7acb5e2bfac9ce891ac76398eac705342ac4fd0d0ac4f88f3abf801fdaba22e6dab8a8bc5ab00f846aa7d7eafaa6de689a9dbefbca9bfd81da96015f2a9450e6c
  | 6, 13 => 0xc7f02b42c7b762a3c7a8e293c78ba872c7766985c75c9e4cc73ab1abc73372eac6c1e011c6c05636c6961028c62ac371c60e5da7c5597508c50878d1c44a245bc4295118c372770dc354cf67c3346c33c326f02bc319ef88c2f55b28c2a32c36c266b725c23e63adc21ed7f5c1fb9f78c1e743cbc1ca49fdc19326bec17140cbc16d33b7c0ffc058c09d8530c0066403bfc72a69bf6bd287bf6b8aaabe3a0d86bd4829d1bd365aacbd327159bd2d9acabcf7f173bcd50dd3bcbe1fdbbc6e4f09bc6e3968bc640ccdbc5f363ebc4c0229bc2eb8d0bbc3633fbac8af38baa0d9b3ba8b7f14b9e556a2b9d7047ab9cdf561b9607f29b95de619b8bf89eeb861511b
  | 6, 14 => 0xd7745f4bd7529905d6e7b6fdd6ba81aed6ad6a45d68de34bd66b03b9d64d0b76d6440d53d635f13fd6306835d615546bd5cc0dd4d5c2f1fdd5afe01cd582b8dcd568b773d5034582d4db2502d48d4282d459ef53d3ca6918d36fa20fd36ead86d369d6f7d315fc73d2f4af78d2ea7387d2aa16d7d2502e8fd221c527d1dff8cfd1c2c4b0d0b05feed0514e22d01a7711cffa499ecf8ad46ccf8a50c0cf7e460ecf1d5796ce1814a5cdc14d5ecc79e7d0cc3c1c2ccc37459dcbb75136cba31473cb7e18d0cb49dafecb4886e5cb41734acaf02a97cac27590c9c3191dc9ace7e6c999f352c993e809c95f92b3c936579cc882a42ac86cebb2c85d4f38c7fd6fd2
  | 6, 15 => 0xe465933ee456557fe3ee2e30e37d894ce33678c8e3164b55e2f6bc8be2cb21e3e2c7c95fe280ee6ae1e56e82e1c69957e1a27677e13be9d2e0f48e37e09865f1e04c840fe01b62bfe00f6a0fdfe30ab0dfe1b766dfca509ddf795fb5df74412edf1173ffdf09ba00df04e371df0170a5deeba762deaace80de6ce759de3a3936de0101bdddb46de8dd33600bdd20d624dceac13fdcad02b8dc988e1bdc4511f0dc3b20a1dba26987dba1b3fadb9ea5e1db973c07db909f0adb7bb2addb7950efdaec4641dad3645ada892087da6c60ccda5282bad9c51690d9569798d9518d6cd944918ad8f8795ed8e82488d8daa2cad875a33bd80c2147d7f7b97cd7f4fe56
  | 6, 16 => 0xf223f341f220e528f1d15b33f186451df16eff62f1556dc2f134b652f131a980f1098be0f0e6e387f0e10132f0df8f5df0dab8cef0942a55f042964ef016ae6af006c2f6efed8308efe172ffefbc7e24efb48fd2efb47e92ef6113a7ef498f59ef262476eedc1921eebf13e8eebdb5b1ee369b3fed3fcde0ed10306dece11847ecc45cd5ec609341eb8db9c2eb4889e1eb21084eeab39216ea687e3dea60a4e6ea5bce57e9dd6bf0e9c96bfce9b52c15e9732949e96d8c3de94ea3f6e943f2c9e90435b3e8841982e72ab8c5e719d911e62f5a37e58ca685e557f90ae55035ade53e465be5396fcce5284986e51e1cebe519465ce4f95693e4f2db4ae4c85992
  | 6, 17 => 0xffe05e8cff79f105ff1860fdfef176aafede5a23fed3a3f0fecf6489fe4558e9fe32bd06fe12f006fe0b52dafdfed752fdd2a1e6fdd207b7fdb02a0cfd878e0dfd7ca69dfd77d00efd74055afd1d1678fcd1e059fccc447dfc80537efbe52acffb7d65c7fab5ebd9fa95c269fa8fda09fa8063c9f9ffc893f94e7e3ff94a811ff93eb097f91d9f14f8dd0ae7f8daae39f873fac1f7b14fd4f77529c3f73747e5f73394e9f7327156f7246213f71b325bf71870d7f70778c0f6c0bd1ef69f74c7f63220bff60d35d6f5e7239af5d78a05f5cf5d5df5414126f54135cbf5155268f4ddc75ff49f2e25f4925bacf4334b2ff3c52f0df32b6bc6f2b8d6b8f225bbb7
  | 7, 0 => 0x2474b238246fdba9240f300f2329e705231b176622e7d85c21c695812169762d21649f9e214ab403201c809d1fcb8a671f67255c1f65d2121ef85bda1ea56eaa1dfc70dc1c311d641bc5544f1afd6b9b1addd6a11a901e091a7060ed1a14885b1a0fb1cc1a053ebc16d186f8163fe2eb15ba0beb15862d3b1518b70314ecd21f1468f87a13d1fcd7134e83c412edf1a3125ffa720fd568ce0fbd3f360fb40f7e0f0260ba0eb3e30d0e72666b0e5af45c0e310d2b0e1c23b80deeed580cc750e90bbf8ee70bbb60490b865eda0b4dea110a79df86093102920874fc7307e169e4074316e90711df53064470e20564f2f40447e247029e0a340259b6e901dfea10
  | 7, 1 => 0x4117d9d840d654c540d17e3640bef3c1403a9e373fdbde0f3fa6660a3f6479383e9b48293e7591563e70bac73e081b1e3e03448f3de9876c3d5622633cfef8d33cfbeaba3ce606333c55fb053bc27ef03a9ef4f83a63065a3983e33f396d0f6e385ec8e537b9a1d8378eeb79370b87d33706b14436f9446f36b7c3eb36b68c0236af15f8364a4db335db991834c5507734996d143483af6e34244cd33416765831bbbe5531a80ded31591f8f30d9886e309839683060454f305ed37a2dd9fd012dd52a4b2d67b4132d2ec19c2c4877812c1b9e9a2acf4e2b2aca779c29dfe903293946c12788084a2784bbb7277fe52827797ab82652d62d264dff9e2476f5f6
  | 7, 2 => 0x6895ca256890f396686ed04f6834224967df950a6658f81964d0a7a4640d73a7636b1eaa63526a75634d93e66319122061f7de6b61a4e52960d437a760ad6899606fa20a5fa284fe5fa23d215f4ab62b5edd3ff35d6d0d235d2ea3ea5cf4d2525a42a6b55a1c091958f63c6558810f4c57da18375777458f56c9611c56c48a8d5552ce985475dc90540a89c653f9087253f08e0653de0391539d138e5391208552825055523241d6518fca9751272aee5122545f501afa8a4ed5eb084db527d74c71e21e4c2eb4744bc13e3c4b7aca9c4ab5f99c49860ae1477de1c94638bc0344dace2544c40fa4444636414442ab3143e5a6ea4370c8e142ab7d4b42385980
  | 7, 3 => 0x907948c5903d756d8feb42498f97c61e8f8041d08f12cb988ef468288dd355718d65df398d17cabe8cfcd7c28cf801338bc0cecc8b553ef58aef01868a9449448a8f72b58a001e738902944a8816384d8749fe0e84d4feab83f3b09a83863a62836d2b3f834cfdcc82fcbece81729c498114018c7fad04137ea399d07bd9fea57bd558587bb003667b0a16d17b02583c7a28e3a87a0369e279bb6d70788f6c31775d86a7766ca3b675b96b53757f62b27539f7f974c3f4f9734caeea727426a7721fbe9c7216ab467023c50b7010d4096fc103376ded187e6cb09a476b848a006b7825c16b26dd0e6b1f38d56af9280769e39a5d69c0e2516993399b696d0a13
  | 7, 4 => 0xb602584ab5238496b4a3fd61b45d1aefb2ef4dd7b226581eb1857134b15e0708b1596aedb0278563ae49616eadb9122bace314b5acde3e26ac759e7dac70c7eeac705342ac2d6267ac0066b3abc163c1ab810374ab3e2563ab064e80aa771641aa6de689aa1a58f5a893f554a876d14da7d41196a744ebc3a60b8ae6a5a38837a576a76fa566c7cea5240f61a477e773a3e93791a3954a7ca30732c0a25b8bc3a1738f4da0379c47a01711039e99734f9e6661649e27559d9db359149dae82859c1bdd469bc0aa169b069df199c2707899132926990e529798aaad3898551e1796f76f95961dd61194b9ce7893621e3d925c6e2e9257979f91e1053f91df4387
  | 7, 5 => 0xd929f383d8ba77a3d7f7b97cd7bb76b2d7735298d6dc53aed5034582d48aa8d2d43dba4ad3d117a3d2dbdfc6d2982310d2502e8fd23793b9d21de9c2d1f6c33cd1d8a209d0c36bd4cede23deceac30c8ce7882d4ce10085dcdef792acdeaa29bcd7a4b3ecd717ec5cc7c29d1cc759560cba80f32cb9c2749cb4886e5caab03fbca6f9eefca1aedeac921681ac890eb3ec84a408cc83e44ebc7dcca54c6d05b76c60e5da7c59e75ecc3c051f7c13bfd6cc0b515ecbffd4df6bfbccff6bf94ae4dbf8fd7bebf67a6ecbefa30b4be913716be7377f9bda93293bda45c04bc5f363ebb2aee5abad0695abacb92cbb9a07a9fb960281ab8c0f885b6097297b6072ed9
  | 7, 6 => 0xfe95579cfdf0d62dfdedc52ffd804ef7fd637212fd61eb87fc9147a8fb854e1dfb11fd5bfb04c917fafda435fa4cc9e4f9616d8df87a1212f8151d1ef61500dbf60d3d7ef5b191d7f4ca8aaaf398a520f26a795bf1dd6eadf1ba812bf12da906f128d277f1252440f1098be0f0dd32ccf0dc2aa3f06fbc94efa8af33eebe098eeeaf4520ed2719abec59dfdfeab7ce76ea42dbb7ea1dd9a0ea01995be987dfbbe8c92918e7ec2142e75a574ee5da3f9de59d0667e52f902fe474636de444800be414ccf6e3c4be77e3a77b58e3671ea8e178226be09e1052e0842ea5df94a530de07883cddc13115ddbd1ad3dd53badddd36efa1dc3b20a1db9ef9bed9ec5d2d
  | 7, 7 => 0xff8a7eaf
  | 8, 0 => 0xff8168a2ff13f26af051ad01ebb17d13e4fac21bdf9b2bafdd329d31bb341e12b5f0be62a967b5099113e54390a66f0b7d6da2187a230fa478f12a1a771306257407ca1a6cb2dc4843cbfcf3104786800f0260ba08a582c6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb0e9e425e9cbc97e7ee0e9dd
  | 5, 0 => 0x2fd029ec55c80b72ad16e5d85dd63b0aafdae316e2e21957a5d5d95d40e6e75542d0080144c7c707652d01e72616e2eeedafd705d90407440356af56d9abb05d
  | 5, 1 => 0x816084440eb07af275730b0dfdf77d7ebc8e3e3f22f0716ab5d1a40d8a507dcae1cdc25cb59570917df441bd20856ac072825d1d1460708be642717de3e4101
  | 5, 2 => 0x5de82825d824d8f0016daaaddb59308828562ede2508efcd570721d4cbcbe528d8d2d2b41ae309c8252725bdaf1ce1e1d11bb030ea090730cad30a0a41176207
  | 5, 3 => 0x5617c755302fc940261d24c7ac2504eb40f3cee7f426a85d07210700305725abccc92e54d039dacbf1aac95628cfaa175241e6a925500b45adbab9263040
  | 6, 0 => 0x24101683e415702a632a62701268d6f3001b9044206a66491820a3b09b6642527165d58288709090ba6574a5d292f25173f43a3300e0a5e39256801b2b258bc
  | 6, 1 => 0x907804306210401013ba31684524f085f16415da327390290080d5203a6285a4302589a5d0a93005d63bd9e8628ac254dac07887d12ac058f399b3db7a36414
  | 6, 2 => 0x5e845808a7a00d87bb69630669630207655db02f265ec16872943e303c015d07bb39a431bb0f0b895d07b7a303b75d4a487357a490435957bc5d01025db66401
  | 6, 3 => 0xbc0b5fb8ae6070a7a600bc8704a83328580982852601a2b98200b2006764089058176f900103010000a6272653262527a0a5040046a3a601013631a30075bc60
  | 6, 4 => 0x8407a0254a4827072f5c2f83020907570a19910409a600896c02085d41185d25a001018d012625020d042f6996b019b6b0642525020716267259a801ac3d025f
  | 6, 5 => 0xa1a05e9707b3c6710601a3123d286a01412501578094a00991014d29c3a4605cbc5fb8b36007b76f30a301bc0289412658b93025b9515e0228170328392c0284
  | 6, 6 => 0x14102a60f0b2617a157a537018a012889a8025d4f4f5e08b30a0002c4a61965651e24c2573443025b01186b1e036b432f0039a42853b8a0a56f4b4b062687a8
  | 6, 7 => 0x5390985e13255e260a294901476597020217976f0e3024072600072c0101b90128585d28a8035716630088ac4d764da00a9700093901a095285e94175e045c00
  | 6, 8 => 0x2f8f5957a1a00741070719b82741ac2f41ac298aa70230018ac0b05e004b916301174c6a077f2807294117a50a9104b3a65f90020004bc7c0b3d01195853b1b8
  | 6, 9 => 0x906374284e5d9091639fa04307160e0a01b857a1a05e94025e010128a3323e413e4143602a5e41575957326a4125258343026939910e160228411708071602bc
  | 6, 10 => 0x4157580008ba38455e6301575e26bc574300003085580002b8bc095d583c078e578e5e0a280257632f6066a0265d57292bbf0145029d2f8c8c02835e670a024d
  | 6, 11 => 0x31ba0b91021603b0a225b56308b56378647f79817f0185a60a190b6e8b022817b206510707635c046401b0c616002f0867086a630a0ac46b5941570208073e59
  | 6, 12 => 0xb5670829094c29b6074380015080305ea3b00728317125292536086607008a570259570d3e93916c9b005f6043580767670424b1164c5da95db5099c830a6943
  | 6, 13 => 0x52198b0701c5306402a007257298351dac039259ac4108253f26a00717b0305002ba58a090274e660826302f85045e0806100c2607280b6c2f26166363a35d63
  | 6, 14 => 0x728a3bb506600bb17575f04015f5e5a58b1065408435b02098b6c04a29d6426019809a34c06250c1e075da64947b0b32fb07525294e32580b1f0d54082f43a6
  | 6, 15 => 0x9128641da64e8e1934070057b726680a2f65080d86a60986093f430339638b06a20b0100745883027b020825bb024858092902046450047a3091220628a3be5f
  | 6, 16 => 0x4358178d0847ba4999b80f4a48b05d0725641f9185089f5b875b60252628ac544307258f8888013f4336540d612501039804bc048dbaa3a70201640200020b04
  | 6, 17 => 0x5807303c0716633a08214b02884207015a58a0a74316255e04b66400ac80246e015d6e41a624430f520ba31601028b8f0e01293697a3094102060d230625085a
  | 7, 0 => 0xf0b20011128070f0b28031f06353519192904292824020f0b172917282323292901190206023332051524040d011913361f191f32293519361539350b173524
  | 7, 1 => 0x1501010132292429190f0b0f0b0d1819290b19020b23330d17360b000119280401282002170b33063319021f1f04202417170b1900110d1906290f0b01110d04
  | 7, 2 => 0x110d2939361f33240f0f0b0202240d012903202828023319200217282006110d190332000101320023350b0f0b29320d011717280236292c3329363504281513
  | 7, 3 => 0x17013302131301353524110d020720110d242901170f23233920020228013615010d06281f351f13150b1113042436131702232901363936010613200d011524
  | 7, 4 => 0xd2929130203011f282928360f0b0f0b280b33191f28203903023917151901170d1704012828011701230d360102110d190217010f0b393236062401110d0102
  | 7, 5 => 0x12902190f28280739280d36023535330f0d393203230201330328390232010719190d322823281702191732170b0d0f0b1717021f110d0c3201011517030411
  | 7, 6 => 0x23331313240b13230d3513040023201933201f2029021f0f0b2301280b2806151f2829020b13021919041f0732323317010304151129353915170b1729011528
  | 7, 7 => 0x39
  | 8, 0 => 0x4040604060606060406040406040604040404060506
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_85 roots_85 5 s ws hint
  | 1 => checkCutEntry dom_231 roots_231 6 s ws hint
  | 2 => checkCutEntry dom_388 roots_388 6 s ws hint
  | 3 => checkCutEntry dom_475 roots_475 7 s ws hint
  | 4 => checkCutEntry dom_507 roots_507 8 s ws hint
  | 5 => checkCutEntry dom_508 roots_508 9 s ws hint
  | 6 => checkCutEntry dom_520 roots_520 8 s ws hint
  | 7 => checkCutEntry dom_527 roots_527 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_528 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_85 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_388 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_507 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_508 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_520 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_527 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_528 goalM u ys) : RunD dom_528 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_528 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 155 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 155 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144)))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 84 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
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
def RootG (s : Nat) := ((roots_528.map (· &&& dom_528)).sublists.all
  (rootCheck dom_528 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_528 roots_528 goal_528 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_528

theorem low_528 : Lower dom_528 roots_528 goal_528 10 := S_528.noCircuit

def dom_529 : Nat := 0xffffffffffffffff
def goal_529 : Nat := 0x7722000074240c0c
def roots_529 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_529 : Lower dom_529 roots_529 goal_529 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_528

def target (x : Fin 6 → Bool) : Bool := (8584423841670106124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [15, 10]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_529.testBit r.val = true →
    roots_529.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_529.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_529, Avail mask256 roots_529 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_529 hfan 0 roots_529 roots_529 rfl hsup0
  set out := (execN C.gates roots_529).getD C.output 0
  have hout : out &&& dom_529 = goal_529 &&& dom_529 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_529.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_529 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_529 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_529).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_529)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_529).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_529 &&& mask256 = dom_529 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_529 = goal_529 &&& dom_529 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_529, hd63, hout]
  have hncT : ¬ IsConst dom_529 goal_529 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_529 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_529 roots_529 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_529, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_529 roots_529 0 roots_529 from rfl) hwsD
  have hL := low_529 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126743__k11_aux

theorem PEqualNP.Outside.V_meta_126743__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584423841670106124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584423841670106124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126743__k11_aux.upper, PEqualNP.Outside.V_meta_126743__k11_aux.lower⟩
