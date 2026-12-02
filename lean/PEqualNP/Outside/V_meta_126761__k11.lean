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
namespace PEqualNP.Outside.V_meta_126761__k11_aux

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

def dom_197 : Nat := 0xa0a
def goal_197 : Nat := 0x802
def roots_197 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_197
def pairsG : List (Nat × Nat) := [(3, 11), (9, 11), (9, 1), (3, 1)]
def r1sG : List Nat := [0x3, 0x9, 0x9, 0x3]
def r2sG : List Nat := [0xb, 0xb, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303010101, 0x90909010101]
def goalM : Nat := goal_197 &&& dom_197
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe565ffb75f0bdad30d6dc128
  | 3, 0 => 0xb59d470a5f0bdad30d6dc128
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0x383388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0080820200a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 12 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_197 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_197 == dom_197) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_197 goalM u ys) : RunD dom_197 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_197 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_197.map (· &&& dom_197)).sublists.all
  (rootCheck dom_197 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_197 roots_197 goal_197 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_197

theorem low_197 : Lower dom_197 roots_197 goal_197 4 := S_197.noCircuit

def dom_206 : Nat := 0xa0a0000
def goal_206 : Nat := 0x8020000
def roots_206 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_206
def pairsG : List (Nat × Nat) := [(25, 27), (19, 27), (19, 17), (25, 17)]
def r1sG : List Nat := [0x19, 0x13, 0x13, 0x19]
def r2sG : List Nat := [0x1b, 0x1b, 0x11, 0x11]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x131313111111, 0x191919111111]
def goalM : Nat := goal_206 &&& dom_206
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x928c747452070f3e15e1e222
  | 3, 0 => 0x928c747452070f3e3224e23c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x82e242
  | 3, 0 => 0x8238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000008080000202000000a0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_206 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_206 == dom_206) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_206 goalM u ys) : RunD dom_206 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_206 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_206.map (· &&& dom_206)).sublists.all
  (rootCheck dom_206 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_206 roots_206 goal_206 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_206

theorem low_206 : Lower dom_206 roots_206 goal_206 4 := S_206.noCircuit

def dom_212 : Nat := 0xa0a0a0a
def goal_212 : Nat := 0x8020802
def roots_212 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_212
def pairsG : List (Nat × Nat) := [(25, 27), (3, 11), (19, 27), (9, 11), (9, 1), (3, 1), (19, 17), (25, 17), (9, 27), (3, 27), (19, 11), (25, 11), (3, 17), (9, 17), (25, 1), (19, 1)]
def r1sG : List Nat := [0x19, 0x3, 0x13, 0x9, 0x9, 0x3, 0x13, 0x19, 0x9, 0x3, 0x13, 0x19, 0x3, 0x9, 0x19, 0x13]
def r2sG : List Nat := [0x1b, 0xb, 0x1b, 0xb, 0x1, 0x1, 0x11, 0x11, 0x1b, 0x1b, 0xb, 0xb, 0x11, 0x11, 0x1, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101, 0x90909010101, 0x131313010101]
def goalM : Nat := goal_212 &&& dom_212
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x786707f7
  | 3, 0 => 0x7af80c0611cebbf3
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a008080808202020200a000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6999966669999666
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf0f0f0ff0f0f0f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
  | 2, 0 => 0xd1d2011b
  | 3, 0 => 0xd1d2011bb18eb449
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
  | 0 => checkCutEntry dom_197 roots_197 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_212 == dom_212) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_212 goalM u ys) : RunD dom_212 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_212.map (· &&& dom_212)).sublists.all
  (rootCheck dom_212 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_212 roots_212 goal_212 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_212

theorem low_212 : Lower dom_212 roots_212 goal_212 4 := S_212.noCircuit

def dom_253 : Nat := 0xaaaa
def goal_253 : Nat := 0x8802
def roots_253 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_253 : Lower dom_253 roots_253 goal_253 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_197

def dom_264 : Nat := 0xaaaa0000
def goal_264 : Nat := 0x88020000
def roots_264 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_264 : Lower dom_264 roots_264 goal_264 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000, 17, 21)] (by decide +kernel) (by decide +kernel) low_206

def dom_270 : Nat := 0xaaaaaaaa
def goal_270 : Nat := 0x88028802
def roots_270 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_270 : Lower dom_270 roots_270 goal_270 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_212

def dom_423 : Nat := 0xc0c0c0c0
def goal_423 : Nat := 0xc0408000
def roots_423 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_423
def pairsG : List (Nat × Nat) := [(14, 30), (23, 31), (6, 22), (7, 15), (14, 15), (23, 22), (6, 30), (7, 31), (14, 31), (6, 15), (7, 22), (14, 22), (23, 30), (23, 15), (6, 31), (7, 30)]
def r1sG : List Nat := [0xe, 0x17, 0x6, 0x7, 0xe, 0x17, 0x6, 0x7, 0xe, 0x6, 0x7, 0xe, 0x17, 0x17, 0x6, 0x7]
def r2sG : List Nat := [0x1e, 0x1f, 0x16, 0xf, 0xf, 0x16, 0x1e, 0x1f, 0x1f, 0xf, 0x16, 0x16, 0x1e, 0xf, 0x1f, 0x1e]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717161616]
def goalM : Nat := goal_423 &&& dom_423
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcdd0a111b0c7d23c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000c000c0008080808040404040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x30220911b4aa4b55
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdde7f3db639a9c65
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_423 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_423 goalM u ys) : RunD dom_423 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_423 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_423.map (· &&& dom_423)).sublists.all
  (rootCheck dom_423 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_423 roots_423 goal_423 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_423

theorem low_423 : Lower dom_423 roots_423 goal_423 4 := S_423.noCircuit

def dom_469 : Nat := 0xcccccccc
def goal_469 : Nat := 0xcc408800
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_469 : Lower dom_469 roots_469 goal_469 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 18, 22)] (by decide +kernel) (by decide +kernel) low_423

def dom_492 : Nat := 0xf00
def goal_492 : Nat := 0x900
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_492
def pairsG : List (Nat × Nat) := [(10, 11), (9, 11), (9, 8), (10, 8)]
def r1sG : List Nat := [0xa, 0x9, 0x9, 0xa]
def r2sG : List Nat := [0xb, 0xb, 0x8, 0x8]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x90909080808, 0xa0a0a080808]
def goalM : Nat := goal_492 &&& dom_492
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe1219946bcd188c9a1d50272
  | 3, 0 => 0xe1219946a1d50272206e301a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00a00500300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 12 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_492 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_492 == dom_492) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_492 goalM u ys) : RunD dom_492 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_492 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_492.map (· &&& dom_492)).sublists.all
  (rootCheck dom_492 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_492 roots_492 goal_492 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_492

theorem low_492 : Lower dom_492 roots_492 goal_492 4 := S_492.noCircuit

def dom_505 : Nat := 0xf000f00
def goal_505 : Nat := 0xd000900
def roots_505 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_505 : Lower dom_505 roots_505 goal_505 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_492

def dom_514 : Nat := 0xf0f
def goal_514 : Nat := 0x903
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_514 : Lower dom_514 roots_514 goal_514 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_197

def dom_522 : Nat := 0xf0f0000
def goal_522 : Nat := 0xd030000
def roots_522 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_522 : Lower dom_522 roots_522 goal_522 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0000, 24, 25)] (by decide +kernel) (by decide +kernel) low_206

def dom_528 : Nat := 0xf0f0f0f
def goal_528 : Nat := 0xd030903
def roots_528 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_528 : Lower dom_528 roots_528 goal_528 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 1, 9)] (by decide +kernel) (by decide +kernel) low_505

def dom_529 : Nat := 0xf0f0f0f
def goal_529 : Nat := 0xd030903
def roots_529 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_529
def pairsG : List (Nat × Nat) := [(25, 27), (3, 11), (10, 11), (19, 27), (9, 11), (18, 26), (10, 26), (9, 1), (2, 0), (25, 24), (3, 1), (19, 17), (18, 16), (25, 17), (9, 8), (10, 8), (9, 27), (18, 27), (10, 27), (2, 11), (3, 27), (2, 26), (2, 1), (19, 11), (9, 24), (10, 24), (25, 11), (18, 24), (19, 26), (3, 17), (2, 16), (25, 26), (9, 17), (18, 17), (2, 8), (9, 0), (18, 0), (10, 0), (25, 1), (3, 0), (19, 1), (25, 16), (25, 8), (19, 16), (2, 27), (18, 11), (2, 24), (3, 26), (9, 26), (2, 17), (10, 1), (19, 24), (18, 1), (9, 16), (3, 8), (10, 16), (3, 16), (18, 8), (25, 0), (19, 0), (3, 24), (10, 17), (19, 8)]
def r1sG : List Nat := [0x19, 0x3, 0xa, 0x13, 0x9, 0x12, 0xa, 0x9, 0x2, 0x19, 0x3, 0x13, 0x12, 0x19, 0x9, 0xa, 0x9, 0x12, 0xa, 0x2, 0x3, 0x2, 0x2, 0x13, 0x9, 0xa, 0x19, 0x12, 0x13, 0x3, 0x2, 0x19, 0x9, 0x12, 0x2, 0x9, 0x12, 0xa, 0x19, 0x3, 0x13, 0x19, 0x19, 0x13, 0x2, 0x12, 0x2, 0x3, 0x9, 0x2, 0xa, 0x13, 0x12, 0x9, 0x3, 0xa, 0x3, 0x12, 0x19, 0x13, 0x3, 0xa, 0x13]
def r2sG : List Nat := [0x1b, 0xb, 0xb, 0x1b, 0xb, 0x1a, 0x1a, 0x1, 0x0, 0x18, 0x1, 0x11, 0x10, 0x11, 0x8, 0x8, 0x1b, 0x1b, 0x1b, 0xb, 0x1b, 0x1a, 0x1, 0xb, 0x18, 0x18, 0xb, 0x18, 0x1a, 0x11, 0x10, 0x1a, 0x11, 0x11, 0x8, 0x0, 0x0, 0x0, 0x1, 0x0, 0x1, 0x10, 0x8, 0x10, 0x1b, 0xb, 0x18, 0x1a, 0x1a, 0x11, 0x1, 0x18, 0x1, 0x10, 0x8, 0x10, 0x10, 0x8, 0x0, 0x0, 0x18, 0x11, 0x8]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x30303000000, 0x90909000000]
def goalM : Nat := goal_529 &&& dom_529
def NN : Nat → Nat
  | 3 => 2
  | 4 => 32
  | 5 => 41
  | 6 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63cf63db36aef6fc
  | 4, 0 => 0xf53cbdeaf12d3e55ee0e1b66d57d7282cc6adde8c98838d0c08ffd94bed57558ad661309a1cf453f9fd38d51958305a18ef4dde78e705b288d3a55ab86753f2085489e8a6ce3ee006ae05b1e6925d2e253ad7edd502a12014823e73147a348263ea6c2953d75684130f2f6c22f98fc1422ee22a421339a6804cf97da03150f9e
  | 5, 0 => 0xfe59022bf27bfa63ea17436de996a462e2cc862cdf68c47dd6088455d3086e76ce67779acb91c212c1bc9e2ac00215eea249123da08e8a019dfa85c59342b6098e6d0ab98dec6bae86753f2083be8bc97888f6996856b4566701b333628359d060c8d1945ab0493742ccee263ea208d737987d553790c7ad365f6d5929dcfbda273bfac62616c2ba2543baa624171a101f2e7cea0933a2e006d9211c05d02eb9051e98e0
  | 6, 0 => 0xc60a764c9d277db16a603d982543baa605d02eb9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2af39d0e33
  | 4, 0 => 0xc49834c3da74b3ce04b3dc74c14614b3ce64c49eb4c49ea4a3d674a49ec4a3d6a4c58e34b14604b38a34b3c804b3dc44
  | 4, 1 => 0xdd9e74a4deb4cd8a34051e73c3ce44c5883493d80493dcc4bd9ec4945ec4b50a34a3d654794204c3d8247b8a14c58a34
  | 5, 0 => 0xc5a0f62eacf629416a3ca987b0a15c59eb3ae2d27b17167ad4b8b4d835c59e51a831679501893d896a3d8a5c59ec42d9ec2817167b14b67b9855
  | 5, 1 => 0xc59851a82cf2810167b8a967b1405b3dcc52e2cf60d7137b02b8b3d655c59ea2a831628d2d47b0ab8b3d895062cf2262cc50d6d37b00b69bdcc5
  | 5, 2 => 0xc59834061e50a62d37ad7169bd4b8b41e55b526f62e2cf69570f6282a0c59e74
  | 6, 0 => 0x18b4dec5062cf6262cf615418b3ca98b3d8a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0cc0c0000c000c00a0a0a0aa000a0080808088000800707070750f050f50f000050505055000500303030310f010f00f000f0000f0f
  | 1 => 0xf0f0a00f0f0808f0f0303f0f0000f080808f000f00f000a00f000000e0e0e0ee000e00e000000d0d0d0d
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7bdf36cf5fd3add2860a448620860a10420010010240225d698fc9b5916e9b08420c930a02c52365222600c240302800000000000000026b7767fcf6ff3f5f7bdf36cf5fd3add2860a448620860a114b381b253748b2208400200204804408420c930a02c5236d6be659e3e874aadad7ccb3c7d0e9531e7d0ad637dc5d6
  | 1 => 0x9c725eb73b06f5737d62bf4af248f8ae71c97adcec1bd5cce182f529c823a29ba911f8169205c16929419a61c178b542108324c280b1488400064084002201fffffffffffffffe929419a61c178b54200032042001100fbdef9b67afe9d6e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x36001297e00fe0006400240dc01a4000d8004a5f803fa016314324df2c9f00006000093e003e0000c000127c007c0001800024f800fffffcffffb60ffe0ffff9ffff6c1ffc0c6af280fec80e982ff4e75e6d9069b05249c4049b20c260fffc9ffed681ff01fff93ffdad03fe016db05fdb0201ec04e5425fc04c8c596
  | 1 => 0x6357f407ff7e74fec6afe80ffefce9fffffeffffdbbfff4b1abda03fb373a692013e0013f7e04ff4927d0127eff09fc804f8004fdf813f9009d0009b370269402f628769fe59fe0006c00252fc01fc000c800481b8034dfe9febcdfbfd37f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841000061030001840800061010001840000051030000841000021030000840800021010000840000000040000000c0000002000000040000000
  | 1 => 0x8c02081230052030e020808008c10400130410000e10400028410000a1030002840800081040002040c0008102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 28 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 0 = true)
def wireS (i : Nat) := if i < 28 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 28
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
  | 3 => 15
  | 4 => 90
  | 5 => 63
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf5c54d89e6d36d7dddabb0dfc84a45babaaba6e7a9f93737a95256ac9086ce94382d84672ca422b81bf7568b1655df9b109d556c05cfdd6e036a28a4
  | 4, 0 => 0xbcd4e571b73e057bb685cbe2b3135b8cac335705a9ecf5c7a7c339aaa75c7cdba2fdf92ba1521abc9d277db19bd897729b9fb7579ad1e5af99175d7397b8a9c596a2f6658ffb8faa8ec27fae8dd774158cdc96ec81b502877f9f0d1b7c7a2c657b9e965e79c1ebc16d2bb4c46a5fbd6e6856b45665f1de716343a33f62407a135f3cde854eaa8c854e1780f84c1900f64b45b2e848bb714d4559ffd14513a49142f6e5393ea208d73c0e71113b55c19839a0613537e5d8f9358ef4132f21c88629a7c5402543baa623f4d467229b50412265cf4c21d0b8d21adfa8e017b7505c15f3b10a131dcd8c1288e76e0d9cccbc0bda48940798e19104c059f70124f981
  | 4, 1 => 0xfe59022bfe310a3ff3a6b2def27bfa63f1a5aeccf0dfe7a9ef9b7a34eba5c85ee7c5c5cbe4ac0179da243d1ed77e6232d633bdedcd763cc6cb9141e8c68e4f90c4004228c243b92ec1bc9e2ac196af57c1344ad2c00215eebfa55bb5bf866112bf37b120bdeab2c7
  | 5, 0 => 0xf9efe301eedc9529e4c32cb3e0c836d4dfc18511de14f5b8de06fcd5dd3a6a06da243d1ecf1dc305c8d66da2c60a764cc48eac7dc3c5b4bec2c34fedc1344ad2c09f3458bd66dc47b685cbe2ad8c3639ad733748a4febc69a34fc400a2b9f1eb9ff375079d824dfa9d277db191c234128f11a3ba8dd7f43f804560fa7ce430df7ca810b76a603d986a5fbd6e68e473c967ddc20666c05834663132ad662339ca638a0b935ca6efbe551e2d114e26b3414dec47604cfa12ab4bd3fc3748bb714d47018610461498e33ba977c93aa712f839a0613537e5d8f9358f743d259e8aef256ff9441e6d88a11a9db4f607dfd2df0650cdc405006dd404c44dac
  | 6, 0 => 0x256ff944
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x165da3200661a56750
  | 4, 0 => 0x23000155441c8e335a00ac13418a0c9e75338e831c2801c488180eb5cc31a4ba6344c59c413086d
  | 4, 1 => 0x1f11984702cd0180c760a03382473840a
  | 5, 0 => 0x8e71086230cc002800088213002030844180031040141c483802100400004401884040401004e6
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_212 roots_212 4 s ws hint
  | 1 => checkCutEntry dom_505 roots_505 5 s ws hint
  | 2 => checkCutEntry dom_514 roots_514 5 s ws hint
  | 3 => checkCutEntry dom_522 roots_522 5 s ws hint
  | 4 => checkCutEntry dom_528 roots_528 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_529 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_505 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_522 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_528 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_529 goalM u ys) : RunD dom_529 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_529 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_529.map (· &&& dom_529)).sublists.all
  (rootCheck dom_529 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_529 roots_529 goal_529 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_529

theorem low_529 : Lower dom_529 roots_529 goal_529 7 := S_529.noCircuit

def dom_550 : Nat := 0xf000f0
def goal_550 : Nat := 0x500010
def roots_550 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_550
def pairsG : List (Nat × Nat) := [(6, 22), (23, 22), (6, 4), (5, 4), (21, 20), (7, 22), (21, 22), (6, 20), (5, 20), (7, 4), (21, 4), (23, 20), (5, 22), (7, 20), (23, 4)]
def r1sG : List Nat := [0x6, 0x17, 0x6, 0x5, 0x15, 0x7, 0x15, 0x6, 0x5, 0x7, 0x15, 0x17, 0x5, 0x7, 0x17]
def r2sG : List Nat := [0x16, 0x16, 0x4, 0x4, 0x14, 0x16, 0x16, 0x14, 0x14, 0x4, 0x4, 0x14, 0x16, 0x14, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x50505040404, 0x60606040404, 0x70707040404]
def goalM : Nat := goal_550 &&& dom_550
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x59fadb52
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000c000c0a000a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1314b553ff7a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7cc8318000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_550 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_550 goalM u ys) : RunD dom_550 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_550 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_550.map (· &&& dom_550)).sublists.all
  (rootCheck dom_550 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_550 roots_550 goal_550 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_550

theorem low_550 : Lower dom_550 roots_550 goal_550 4 := S_550.noCircuit

def dom_558 : Nat := 0xf000
def goal_558 : Nat := 0x9000
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_558
def pairsG : List (Nat × Nat) := [(13, 15), (14, 15), (14, 12), (13, 12)]
def r1sG : List Nat := [0xd, 0xe, 0xe, 0xd]
def r2sG : List Nat := [0xf, 0xf, 0xc, 0xc]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d0c0c0c, 0xe0e0e0c0c0c]
def goalM : Nat := goal_558 &&& dom_558
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb9d39810a714ea479f89f7c3
  | 3, 0 => 0xa714ea479f89f7c35dd52e8e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000a00050003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_558 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_558 == dom_558) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_558 goalM u ys) : RunD dom_558 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_558 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_558.map (· &&& dom_558)).sublists.all
  (rootCheck dom_558 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_558 roots_558 goal_558 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_558

theorem low_558 : Lower dom_558 roots_558 goal_558 4 := S_558.noCircuit

def dom_571 : Nat := 0xf000f000
def goal_571 : Nat := 0xd0009000
def roots_571 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_571 : Lower dom_571 roots_571 goal_571 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000, 14, 30)] (by decide +kernel) (by decide +kernel) low_558

def dom_582 : Nat := 0xf0f0
def goal_582 : Nat := 0x9010
def roots_582 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_582 : Lower dom_582 roots_582 goal_582 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000, 7, 15)] (by decide +kernel) (by decide +kernel) low_558

def dom_600 : Nat := 0xf0f0f0f0
def goal_600 : Nat := 0xd0509010
def roots_600 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_600 : Lower dom_600 roots_600 goal_600 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 7, 15)] (by decide +kernel) (by decide +kernel) low_571

def dom_601 : Nat := 0xf0f0f0f0
def goal_601 : Nat := 0xd0509010
def roots_601 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_601
def pairsG : List (Nat × Nat) := [(14, 30), (23, 31), (6, 22), (29, 31), (7, 15), (13, 15), (14, 15), (14, 12), (23, 22), (13, 12), (6, 4), (5, 4), (29, 28), (21, 20), (6, 30), (7, 31), (14, 31), (21, 31), (13, 31), (5, 15), (6, 15), (6, 12), (29, 30), (5, 12), (7, 22), (14, 22), (23, 30), (21, 22), (14, 28), (23, 15), (13, 28), (21, 28), (6, 20), (29, 15), (5, 20), (29, 12), (7, 4), (14, 4), (21, 4), (13, 4), (23, 20), (29, 20), (6, 31), (5, 31), (21, 30), (13, 30), (7, 30), (5, 22), (6, 28), (5, 28), (21, 15), (21, 12), (29, 22), (7, 12), (7, 20), (14, 20), (13, 20), (23, 28), (23, 4), (29, 4), (5, 30), (13, 22), (7, 28), (23, 12)]
def r1sG : List Nat := [0xe, 0x17, 0x6, 0x1d, 0x7, 0xd, 0xe, 0xe, 0x17, 0xd, 0x6, 0x5, 0x1d, 0x15, 0x6, 0x7, 0xe, 0x15, 0xd, 0x5, 0x6, 0x6, 0x1d, 0x5, 0x7, 0xe, 0x17, 0x15, 0xe, 0x17, 0xd, 0x15, 0x6, 0x1d, 0x5, 0x1d, 0x7, 0xe, 0x15, 0xd, 0x17, 0x1d, 0x6, 0x5, 0x15, 0xd, 0x7, 0x5, 0x6, 0x5, 0x15, 0x15, 0x1d, 0x7, 0x7, 0xe, 0xd, 0x17, 0x17, 0x1d, 0x5, 0xd, 0x7, 0x17]
def r2sG : List Nat := [0x1e, 0x1f, 0x16, 0x1f, 0xf, 0xf, 0xf, 0xc, 0x16, 0xc, 0x4, 0x4, 0x1c, 0x14, 0x1e, 0x1f, 0x1f, 0x1f, 0x1f, 0xf, 0xf, 0xc, 0x1e, 0xc, 0x16, 0x16, 0x1e, 0x16, 0x1c, 0xf, 0x1c, 0x1c, 0x14, 0xf, 0x14, 0xc, 0x4, 0x4, 0x4, 0x4, 0x14, 0x14, 0x1f, 0x1f, 0x1e, 0x1e, 0x1e, 0x16, 0x1c, 0x1c, 0xf, 0xc, 0x16, 0xc, 0x14, 0x14, 0x14, 0x1c, 0x4, 0x4, 0x1e, 0x16, 0x1c, 0xc]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x50505040404, 0x60606040404, 0x70707040404]
def goalM : Nat := goal_601 &&& dom_601
def NN : Nat → Nat
  | 4 => 13
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf883c9bbefe3ad06e37b9049d4a50d47d27646a4b4ac6beb93df83e17ed74a6f787fabae60b0e18449b0875034a84dde2ff457a8
  | 5, 0 => 0xe4c4a548b5f580eaa37f7176a0ed477880205f6e42d2515435f162dd13d3dbb5
  | 6, 0 => 0xa2365c77
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xf8544d9824d8424c8754c8504fc824f8654d8624d5414ec854fc514dc214fb854
  | 5, 0 => 0xd85440fc854dc85250dc8240d8654dca8250dc514dc8535
  | 6, 0 => 0xdc854
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0a0a0f0f08080f0f00000f000f000f000a000d0d0d0d0d000d000c0c0c0c0c0c08080c000c000a0a0a0a0a000a00080808080505050503030303000005050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff7efbdeedcebb3ace7c535aad42b11a8e1c134aac42310a299022aa524512e92910228a40441228c6e145313731c5d700800020120100c1c6e145313731c5d7c66041102500811200800020120100c1ff7efbdeedcebb3a2910228a40441228c66041102500811200810421123144c5391ebacec8ce3a2800810421123144c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x73d7ff07ff5ff17f73d7ff07ff5ff17f73d3ff05df47f10fd22f7c0af4ffd2fb52077c02f45fd07bffffffffffffffffd22f7c0af4ffd2fb3014fc022f5fc17f3014fc022f5fc17f10047c02245fc07b00040c02201f807a00040c02201f807a00040c02201f807afffbf3fddfe07f85cfeb03fdd0a03e808c2800f800a00e80
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x90206244084081861030c2040840c1081000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 4 => 25
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff5cffa9f61ea33de0c20563a2365c77a20023f19ea0e5409ceaa7938d6089a27c1dbf89785850306834a464677aee736631d9745f3c321f5e4da7605d144fb04cfceb634bb3d66431eec2f8245d46942155aed213db65d413af2c890d5c6b9503905e8a
  | 5, 0 => 0xe8f927d0dabc7596c63e0f6bb7a6b2f1b303c106b127b8b2a2365c779e33bc928c2f8d8279a1652f79484d2775e3c803618688cf4e0abaae25a65b9323f55f72206c18691c4af8cb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x94676ab592511b36861017b
  | 5, 0 => 0x300232432232323322
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_423 roots_423 4 s ws hint
  | 1 => checkCutEntry dom_550 roots_550 4 s ws hint
  | 2 => checkCutEntry dom_571 roots_571 5 s ws hint
  | 3 => checkCutEntry dom_582 roots_582 5 s ws hint
  | 4 => checkCutEntry dom_600 roots_600 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_601 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_423 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_550 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_571 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_582 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_600 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_601 goalM u ys) : RunD dom_601 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_601 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) := ((roots_601.map (· &&& dom_601)).sublists.all
  (rootCheck dom_601 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_601 roots_601 goal_601 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_601

theorem low_601 : Lower dom_601 roots_601 goal_601 7 := S_601.noCircuit

def dom_621 : Nat := 0xff0000
def goal_621 : Nat := 0x530000
def roots_621 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_621
def pairsG : List (Nat × Nat) := [(18, 22), (23, 22), (21, 17), (19, 17), (18, 16), (21, 20), (18, 20), (21, 22), (19, 22), (18, 17), (23, 17), (21, 16), (23, 20), (19, 16), (19, 20), (23, 16)]
def r1sG : List Nat := [0x12, 0x17, 0x15, 0x13, 0x12, 0x15, 0x12, 0x15, 0x13, 0x12, 0x17, 0x15, 0x17, 0x13, 0x13, 0x17]
def r2sG : List Nat := [0x16, 0x16, 0x11, 0x11, 0x10, 0x14, 0x14, 0x16, 0x16, 0x11, 0x11, 0x10, 0x14, 0x10, 0x14, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x121212101010, 0x131313101010, 0x151515101010]
def goalM : Nat := goal_621 &&& dom_621
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcfd8f8ef6da74ad823f8c277581da77312882fb1a967a91
  | 4, 0 => 0x1a967a91
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3e87ab3d09d80f547ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfc0000f00000cc0000aa0000a000005500003300000f0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff9ca6f75bfdae9ca6025108a46359
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x51e351e30183060c0000f9f3fe7cae1c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_621 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_621 goalM u ys) : RunD dom_621 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_621 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_621.map (· &&& dom_621)).sublists.all
  (rootCheck dom_621 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_621 roots_621 goal_621 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_621

theorem low_621 : Lower dom_621 roots_621 goal_621 5 := S_621.noCircuit

def dom_629 : Nat := 0xff00ff
def goal_629 : Nat := 0x530013
def roots_629 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_629 : Lower dom_629 roots_629 goal_629 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_621

def dom_638 : Nat := 0xff00
def goal_638 : Nat := 0x9900
def roots_638 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_638
def pairsG : List (Nat × Nat) := [(10, 11), (9, 11), (13, 15), (14, 15), (14, 12), (13, 12), (9, 8), (10, 8), (9, 15), (10, 15), (10, 12), (9, 12), (14, 11), (13, 11), (13, 8), (14, 8)]
def r1sG : List Nat := [0xa, 0x9, 0xd, 0xe, 0xe, 0xd, 0x9, 0xa, 0x9, 0xa, 0xa, 0x9, 0xe, 0xd, 0xd, 0xe]
def r2sG : List Nat := [0xb, 0xb, 0xf, 0xf, 0xc, 0xc, 0x8, 0x8, 0xf, 0xf, 0xc, 0xc, 0xb, 0xb, 0x8, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0xa0a0a080808, 0xd0d0d080808]
def goalM : Nat := goal_638 &&& dom_638
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc26a4f0f
  | 3, 0 => 0xd12fe58f3d89eac1
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00aa0055003300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9699696696996966
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x3a25f0a
  | 3, 0 => 0xd848411903a25f0a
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
  | 0 => checkCutEntry dom_492 roots_492 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_638 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_638 == dom_638) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_638 goalM u ys) : RunD dom_638 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_638 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_638.map (· &&& dom_638)).sublists.all
  (rootCheck dom_638 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_638 roots_638 goal_638 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_638

theorem low_638 : Lower dom_638 roots_638 goal_638 4 := S_638.noCircuit

def dom_651 : Nat := 0xff00ff00
def goal_651 : Nat := 0xdd009900
def roots_651 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_651 : Lower dom_651 roots_651 goal_651 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_638

def dom_659 : Nat := 0xffff
def goal_659 : Nat := 0x9913
def roots_659 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_659 : Lower dom_659 roots_659 goal_659 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_253

def dom_660 : Nat := 0xffff
def goal_660 : Nat := 0x9913
def roots_660 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_660
def pairsG : List (Nat × Nat) := [(3, 11), (10, 11), (9, 11), (7, 15), (13, 15), (14, 15), (14, 12), (9, 1), (2, 0), (13, 12), (6, 4), (3, 1), (5, 4), (5, 1), (9, 8), (10, 8), (3, 15), (9, 15), (2, 11), (10, 15), (5, 15), (6, 15), (2, 1), (6, 12), (5, 12), (10, 12), (7, 11), (9, 12), (14, 11), (2, 4), (13, 11), (2, 8), (9, 0), (10, 0), (7, 4), (14, 4), (13, 8), (3, 0), (13, 4), (14, 8), (5, 0), (13, 1), (6, 0), (7, 1), (2, 15), (2, 12), (6, 11), (5, 11), (10, 1), (5, 8), (6, 8), (7, 12), (6, 1), (3, 8), (3, 4), (10, 4), (9, 4), (13, 0), (14, 0), (7, 0), (3, 12), (7, 8), (14, 1)]
def r1sG : List Nat := [0x3, 0xa, 0x9, 0x7, 0xd, 0xe, 0xe, 0x9, 0x2, 0xd, 0x6, 0x3, 0x5, 0x5, 0x9, 0xa, 0x3, 0x9, 0x2, 0xa, 0x5, 0x6, 0x2, 0x6, 0x5, 0xa, 0x7, 0x9, 0xe, 0x2, 0xd, 0x2, 0x9, 0xa, 0x7, 0xe, 0xd, 0x3, 0xd, 0xe, 0x5, 0xd, 0x6, 0x7, 0x2, 0x2, 0x6, 0x5, 0xa, 0x5, 0x6, 0x7, 0x6, 0x3, 0x3, 0xa, 0x9, 0xd, 0xe, 0x7, 0x3, 0x7, 0xe]
def r2sG : List Nat := [0xb, 0xb, 0xb, 0xf, 0xf, 0xf, 0xc, 0x1, 0x0, 0xc, 0x4, 0x1, 0x4, 0x1, 0x8, 0x8, 0xf, 0xf, 0xb, 0xf, 0xf, 0xf, 0x1, 0xc, 0xc, 0xc, 0xb, 0xc, 0xb, 0x4, 0xb, 0x8, 0x0, 0x0, 0x4, 0x4, 0x8, 0x0, 0x4, 0x8, 0x0, 0x1, 0x0, 0x1, 0xf, 0xc, 0xb, 0xb, 0x1, 0x8, 0x8, 0xc, 0x1, 0x8, 0x4, 0x4, 0x4, 0x0, 0x0, 0x0, 0xc, 0x8, 0x1]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x30303000000, 0x50505000000]
def goalM : Nat := goal_660 &&& dom_660
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 15
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x98baebe4
  | 4, 0 => 0xfedf3ff0bc66d40b9abfd1c496def6718491899c6b61d0c543001e8e3a6ec181180ef8c7
  | 5, 0 => 0xfd8d7772f5162e02ef2c2d88df9d1b5cc7886db0c5b82d03b474b96b94c51dbf8a44af287b9564e86d341afe59359c2e366ccbf516bd304912b1b3c8
  | 6, 0 => 0xd5ebc12657e3d3b0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x38833
  | 4, 0 => 0x69061451c6048348348250446248046b0834690624510604490204
  | 5, 0 => 0x1aa38d0106a488d5250757b54922b54939540d62488d5248350292402354920140d51068d525045035240a354938d40a49c08d5a4e65
  | 6, 0 => 0x6a92446a9274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffccff30ff00fcfcf8f8f0f0cccccc00aaaa888877775555333330300f0f00ff
  | 1 => 0xfff0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffafdfffddf9fff1e0e0f6d6c6bcbda3c0816dad05617b7efffffef7fdbf7bfcfd9ff8ab627cf3b87b3f7156c0d9e3e7ebe575b76c6b5c481008a1208806276d516ea9a26f53ae1a02090100420263cbfbedfdff7bfb4495748ab2ec8562060506a29224e528080a0d410440c8408f09811d527e4c3b87efd24a5f53d09
  | 1 => 0x6f9fcfdf5fbaf6fe
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x605de121bf7f84fec7bbc373feff59fd81778486fdfe13f91c8f04c7fbf167f2391e098ff7e2cfe4720c130aeec59e000068002a1f801f8000d000543f003f8023b400a8fe517e0003400150fc00fffff97ffd5e07fe03fee25ffab80d740fffe5fff5781ff8047208130ae00590371be7d9ea2274c3cfd10f6f20403d80
  | 1 => 0x31eef0dcffbfd67f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa100061040610206101061000510002104021030210202101021000000400003000020000100000
  | 1 => 0x8d1044910449100481020e1040a1040a1020a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 17 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 0 = true)
def wireS (i : Nat) := if i < 17 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 17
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
  | 4 => 46
  | 5 => 38
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772fcfe4968f6342353f0b2ccd2ed59e34fea3ab6a2ded3484cdb2daeb8d5ebc126cc14e9c8c4f83118bd7877dabbd7a601b969d4d5b3ef8a9bae257447a83ac7d29d567acc9a070b5196e0c42a94c51dbf8e9258458c935ea680d7527a7b9564e8770e408c75629f6e756264d57467eb3b5d355da757e3d3b0482a114947b03f8d3dcfb88b3ac3b333232c799d1f4e8d561cb7e44e18d708fb16bd304914e8b1a01312958c0f63dc2a0f4ecf3c06899c2604f8ca3e
  | 5, 0 => 0xf0d7591edb2daeb8d5ebc126cfb8fbaccebe4779cb5d2961c97e7790c5e18434c43dd8e2c1c09c97b4665a5ab1482861aa91a3359f385e179a7ddb108f0928048508595b770e408c72cf6ba86d68f1ca62e8833361952de65e888a6f57e3d3b0508a7f9147b03f8d40208292365e6ce42c89b5bf2515589322bb94081885c886129291b90fdaabe90fd34cdd0c3cc1b207006be501200217
  | 6, 0 => 0x4020829222bb9408
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c62adab7c92661d06409e6809efab0b72a8aa256d039c2da4ce57d621
  | 5, 0 => 0xc1000000000038cc2080e20800311002004200180000c21
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_253 roots_253 5 s ws hint
  | 1 => checkCutEntry dom_514 roots_514 5 s ws hint
  | 2 => checkCutEntry dom_582 roots_582 5 s ws hint
  | 3 => checkCutEntry dom_638 roots_638 4 s ws hint
  | 4 => checkCutEntry dom_659 roots_659 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_660 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_253 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_582 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_638 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_659 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_660 goalM u ys) : RunD dom_660 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_660 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
def RootG (s : Nat) := ((roots_660.map (· &&& dom_660)).sublists.all
  (rootCheck dom_660 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_660 roots_660 goal_660 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_660

theorem low_660 : Lower dom_660 roots_660 goal_660 7 := S_660.noCircuit

def dom_670 : Nat := 0xffff0000
def goal_670 : Nat := 0xdd530000
def roots_670 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_670 : Lower dom_670 roots_670 goal_670 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 20, 21)] (by decide +kernel) (by decide +kernel) low_264

def dom_671 : Nat := 0xffff0000
def goal_671 : Nat := 0xdd530000
def roots_671 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_671
def pairsG : List (Nat × Nat) := [(25, 27), (23, 31), (19, 27), (29, 31), (18, 22), (18, 26), (23, 22), (21, 17), (25, 24), (19, 17), (18, 16), (29, 28), (25, 17), (21, 20), (18, 27), (21, 31), (18, 30), (19, 31), (25, 31), (29, 30), (25, 28), (18, 20), (23, 30), (21, 22), (18, 24), (29, 27), (19, 26), (19, 22), (21, 28), (23, 27), (25, 26), (18, 17), (23, 17), (21, 16), (29, 17), (25, 16), (23, 20), (29, 24), (19, 16), (29, 20), (18, 31), (18, 28), (21, 30), (21, 27), (25, 30), (19, 30), (23, 26), (19, 24), (19, 20), (29, 26), (29, 22), (25, 20), (21, 24), (23, 28), (29, 16), (23, 16), (21, 26), (19, 28), (25, 22), (23, 24)]
def r1sG : List Nat := [0x19, 0x17, 0x13, 0x1d, 0x12, 0x12, 0x17, 0x15, 0x19, 0x13, 0x12, 0x1d, 0x19, 0x15, 0x12, 0x15, 0x12, 0x13, 0x19, 0x1d, 0x19, 0x12, 0x17, 0x15, 0x12, 0x1d, 0x13, 0x13, 0x15, 0x17, 0x19, 0x12, 0x17, 0x15, 0x1d, 0x19, 0x17, 0x1d, 0x13, 0x1d, 0x12, 0x12, 0x15, 0x15, 0x19, 0x13, 0x17, 0x13, 0x13, 0x1d, 0x1d, 0x19, 0x15, 0x17, 0x1d, 0x17, 0x15, 0x13, 0x19, 0x17]
def r2sG : List Nat := [0x1b, 0x1f, 0x1b, 0x1f, 0x16, 0x1a, 0x16, 0x11, 0x18, 0x11, 0x10, 0x1c, 0x11, 0x14, 0x1b, 0x1f, 0x1e, 0x1f, 0x1f, 0x1e, 0x1c, 0x14, 0x1e, 0x16, 0x18, 0x1b, 0x1a, 0x16, 0x1c, 0x1b, 0x1a, 0x11, 0x11, 0x10, 0x11, 0x10, 0x14, 0x18, 0x10, 0x14, 0x1f, 0x1c, 0x1e, 0x1b, 0x1e, 0x1e, 0x1a, 0x18, 0x14, 0x1a, 0x16, 0x14, 0x18, 0x1c, 0x10, 0x10, 0x1a, 0x1c, 0x16, 0x18]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x131313101010, 0x151515101010]
def goalM : Nat := goal_671 &&& dom_671
def NN : Nat → Nat
  | 3 => 3
  | 4 => 50
  | 5 => 121
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47c8bdd024e422c0229abd77
  | 4, 0 => 0xfea7dfc9fa228524efa22e02ea0660fde3074699db768af4d82f7b45d6118c0ed57d154bd55f2c25d4da8151d2013010c956f976c7e4c6c6c7505003c49d3ceea1bf41e1a1a8eee4a0c9693c9e96b3819350cd038665bae67c7aee8b796fd078764a813b73fd837e6c75bfc9608da3ea5ff92d275efc75c25cd0c3d855896d0254e8c7575260dea24f4417684eafa0a546e79aaa43bf0c4a4216b8a64117522035f473e72ee269bd2984813924007a451f50857d1db73cd31d3f4ce31a659f3205a24404044f1e80
  | 5, 0 => 0x773b063f7732a93573d148fb736956d472006dc96c75bfc96be149066b896d9b6af4f6d861403a215e48fa8157aa2e1c5715b75956e548d655fddfea55896d0254f4f63f549d1ad45408a4115402b63853f560f35204a8dc51cc67df50cfb07a50c08d0e4c98ae2f4bd43b8c4a53e75a49f5db534872db52475ca7ba465b6d4245c6f67f43283e894293c7c64082db5d3f6afeae38bad5623681e95a35ed729732907fff2ff1bd222f6f1a7b2f5d465f2f3f5d392edaa3b82deceeee2ceab5d226b1ae4f24b4e26f23372a8a21c4f7da21417a382130811718dc393f1847c27c17a665aa151f341c14227cb711d38f5d0aaf73f70a55277105fef71103a77216
  | 5, 1 => 0xff86e216ff21be05fe8d4742fc0da19ffb9f72f5faa99a50f95674c6f8a83355f813bc92f7bbe127f7276a64f57aaccef4e6360bf0f4f8bdf06081faeda91869ed14a1a6e91482cfe48bd1d9e0baa616e0262f53ddcd72dadcd37061dbd99bb5dbb70eb5db768af4dae21431da8a38c6da6cef0cd9f5c203d9721027d5af4652d28de0ced041054ccd49c5accc559ee1ca38213bc74cfa9ac5e71d9ac285bd60bba0b30cbb0c3c49b739c628b6263a9cb55c386daec8f86bad73edc4a979e7dca50bc5da9ec9573193927c99904245638fadcea08e1f73138a55a99b7d70d6577930b691
  | 6, 0 => 0xf8a83355f813bc92f7bbe127f7276a64ed72adadea7b6e0de9e6f74ad28de0ced1f96a0bccb54ee9ad73edc4acdf77016905e3ed65a483b35db483be46c830f7313e396616881d270a1afd34
  | 7, 0 => 0xe9e6f74a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3888d3ccf34f8b223
  | 4, 0 => 0xf349150064d2454038b973500ba05c1402e8191d0080f245402eacf3500e2e818402e9604100e2e38d403874f3500ba63cd402eaa06500c253cd402e3cd1100ba07d74
  | 4, 1 => 0x38ca38100ca03c1402e44f3500e2e810402eb2589003cd144402e8a02500cab80f40253cd1500b8f341402e64d0500ba964d402fb8f3500e2e3cd403881e3d00ba03c14
  | 4, 2 => 0x3aba06500ba55cd402e9543500b8f3494ba580f0140e313cd4038c593500e203c3402e9605100ba581840383cd1500e3180f4038c606500a606454038c8f3500ba588d4
  | 4, 3 => 0x2e81a0500e2c74f4
  | 5, 0 => 0xd2e960656e9594cd5ba53cd1571ba580f5da580f1571ba58195e2e94f3578ba564d5ba581c3d6e9606415ba9960656e96180f5e2e9603d78dae80f5ba5819556e9523cd5
  | 5, 1 => 0xb25819156e9603ca5ba581929408192454ba56cf3540e2e8174ba580f196e9606465e2e81f6571ba53cd5e2eb203d71ba564d5ba580f0d78bac8195bad9603d76ba58cf5
  | 5, 2 => 0x38b993538ba03cd5e2e819356eb2574f5ba5819596eb258cf502e8190500ba98194ba564d296e9606575ba380f2578cae80f5ef8ba0656ea203c95038ba03d2c9603c55
  | 5, 3 => 0xda581d3d6e9633cd5ba894f3578ba06535e2e819054094f345402564d152580f345596064d15729603c5502580f152e9603c25ba58190978ca580f5bac81b3d40e2e3cd4
  | 5, 4 => 0xdae959357296074f5ba53cd2d6eb203c95ba581e3d76ba580f5e2e8195d6581b3c55ba53cd2540e3280f4dae80f2576ba06495e2e81b3d658194c55ba98194d6e95d3cd5
  | 5, 5 => 0x2e3cd2500b993494ba03cd2576ba56535ba064d25689603c55ba581f656eb2580f5cae80f2540ba03c94ba590f356e9603c85d6e9603d78ba380f5e2ea203d76ba53cd5
  | 5, 6 => 0xba580f356e96064d5ba58123d6e9606525ba79603d6e9e58195eee9603d7bba58195ba881b3d77ba580f5bac94f356eb2564d5ba53cd31658e03c5502e9605d39ba580f5
  | 5, 7 => 0x2eb256535ba794f356e9e564d5e2e9605d72ba53cd5cae963816e8194c9502e94f3500ba564d4
  | 6, 0 => 0xba58193572ba580f502e9603d00ba58194bac9603d6eb25819502e8192536ba580f5dae960656e96380f5ba89603d409606454038ba0652e9606cf5ba58194d78ba58195
  | 6, 1 => 0xba53cd402e959352e9603cd5
  | 7, 0 => 0xba58194
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5555000055500000333300003300000030300000222200000f0f00000a0a0000070700000303000000ff000000f0000000aa000000330000000f000000030000
  | 1 => 0xccc00000cc440000cc000000c4c40000c0c00000aaaf0000aaaa0000aaa80000aaa00000aa880000a8a80000a2a20000888800007777000070700000555f0000
  | 2 => 0xff0f0000ff000000fdfd0000fcfc0000fcf00000faf80000f8f80000f5f50000f3f30000f3f00000f0f00000f0000000dddd0000dd550000d5d50000cccc0000
  | 3 => 0xfffc0000fff80000fff50000fff00000ffdd0000ffcc0000ffc00000ff880000ff700000ff550000ff330000ff300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3008121443000000000000000055e1cae529cb98944e10ac421c19091560ca61288a88855e1cae529cb989609b348cd375735609b0484c1613054081308c1355531408100840141101bb1ef53bde3e6f69b04c1330c0a0c2bb1ec533cc2a2c61100c021080a080201a3408d234634000000000000000
  | 1 => 0x8a04011204000420000300812144300000000000000008a04311a16144728a0401120400042fffffffffffffffffffcff7edebbcfffffcff7edebbcfdfe5cbf72dcb9cbeeff0fd6e5e1b4fbf7ecf73ecaaacedfe5cbf72dcb9cbaa1e0512c42024655e1faed3bdfdb91560ca61288a888201a3408d234634
  | 2 => 0x64fb3eccf3f5f3d44e10ac421c1909bf7eff7bfebeefebf7eff7bfebeefe9f64cb732c8a8caffffcff7edebbcfbf7ecf73ecaaace9f64fb7b3e9ecfadfe5cbf72dcb9cbdfe5cbf72dcb9cb9f64cb732c8a8ca04600a402080808aa1e351ad6346760000300812144308a04311a1614472aa1e351ad634676
  | 3 => 0xfffffffffffffffffffcff7edebbcfdfe5fbff3fdfdfbdfe5cbf72dcb9cbeeff3fdef7f5f7feeff3fdef7f5f7fcee50bd625c194beeff0fd6e5e1b4f55e1cae529cb98944e13acc33d5d3955e1cae529cb98955e1cae529cb989
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffff6fa5df92d70f3ff6b05df92970af982ff91303f80a308220111009002290290103028000000005800012809d2c86fe70057a50000805a20052859d2c06fc50017a08d0806f810017804cd00df88a036d040d009008a020500000005800012800c900df802036800c0004f800016800c0004f80001680
  | 1 => 0x5067d006ecfc07f5067d006ecfc07f1027d00664fc02f50675004ccf807a404350008cf805a0c0094fa206d68f0000905a206d28f00009002206c00f00009002206c00f00009002206c00f00009002206c00f00001058006928a00009002206c00fffff6ffddf93ff062d369018f92850ffff6ffddf93ff0
  | 2 => 0xbf2ff6ff75fdfafb32ff20775fc92fffffffa7fffed7f72f7f907effe87f72f7f907effe87f62d3f903affe85f62d3f903affe85fffff7fa5dffad7aefdb7ff99ffbfdae3db7b019ffa95a62d379018ffa85a2203700105f880affffffa7fffed7fffffffa7fffed7fffff7fa5dffad7a5067d006ecfc07f
  | 3 => 0xf3fffb07fffe97ff3fffb07fffe97fffffffa7fffed7ff3fffb07fffe97fffffffa7fffed7ff36ff207fdfc97ff36ff207fdfc97fb32ff20775fc92ff3fffb07fffe97fffffffa7fffed7fbfbfffff77fffafb3bffb0777fe92f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa100081020810106103061020610106100051000210302102021010210000003000020000100000
  | 1 => 0x8d10349102491000e1030a1030a1020a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 60 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 60 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 60 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 60 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 60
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
  | 3 => 1
  | 4 => 76
  | 5 => 144
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x399bf888
  | 4, 0 => 0xdae21431d58b6490d508921ad11a6f13cd49c5accd285b33ccb54ee9cc8e09c4c8c282b3c71f4098c599f453c30d137ec28659debea7f354bb2a342eb9d74cbeb8f27b50b78222f6ae31039fac8861d6a5a0b43096c26f3493927c99937c299c92fe05d68f0643ce8b77ae8b852407bb848f90f880d97e8678db59b56be149066b430b30620989dc5f499ad15e48fa815db483be5cf613115c3c4d155c2b25935760fb8154f4f63f5164273d50cfb07a4fa728294ea3fe904e0f87cd475ca7ba46c830f738bad5622ec1b7f027c7ae9f273337dc1ebc0eba1d364e381b93805a15d3b4fd14a945fc1123c035108f49720f28f2a3058697dc04f221190281eddd
  | 4, 1 => 0xf98e0e61f8a83355f813bc92f5278d5bf3a3a8e1ea7b6e0dea6c080ae9e6f74ae26d0304df47345bddb221d4dc1ea5fb
  | 5, 0 => 0x6c5d24d06b03f1496aae946d6a6f7a86696745cf6905e3ed68716d2a66c18e7e66936f2565cbb5d965a483b3659d968065100cf0633a3237626a559f5f66c8f05ed2522d5db483be5b3a80875894c9365866a9dd5795958655696927536e3f754f2b7c6f4f07be6f4e0f87cd4d3dd22546c830f743b20ed141fcaf2c3ed687eb3e08d8263927656f313e396630a9c2a32ee8c32e2e544c6b2e0160aa2cc146682afaa0272706fdff22a2b3c720ad03751a759c831a3cfe5519a88792180f7999171c93ea16881d2715d4f3a1150a65421475ee7f140c9105108f4972106b129f0dc8f7c60d94ce0d0a1afd3409c0b0ae08e12121081134b303d5a79a010e702f
  | 5, 1 => 0xd7dd71ebd3e215afd1f96a0bd11a6f13d0761962cfa0ad92cf0c36cfcf080cfbccb54ee9cbc1281ec93e5e7dc8b9bda7c750b433c7207f3cbf1d65f6be85be11be28d999bd9462d6bb2e3fecba95bd6bb8f3b9f4b81bba34b591c3d9b4c7c1aab0f0a0aeb058f8c9aee116c3aed3c23dacdf7701ac720217ac3f7db8a7f97554a764fe91a4774f17a27872ea9e34e06e9bc211939a31e2e6991bcbda98e8579698548639972e16d2946d3b50909c91e990081b268d9634988d8afc508c34c0f687dbd9d485354bc381c1a4fd8086ac777de889a87d546fba7a89ea18789c3fce76a68f7c74d5cd577394dfb57259e72f7157282c710f574e6e81e84d6d25a437
  | 5, 2 => 0xfc8ecda8fc34a99ffab45bd9fa60f88df9cc81caf744461ef430aba9ed72adadece954d3ecde36eaea8d4362ea7b6e0de9e6f74ae7626c29e68131ffdd38fc17
  | 6, 0 => 0xfab45bd9bd9462d6b8f3b9f4b058f8c990081b267394dfb56c5d24d06a6f7a865b3a80875894c9365866a9dd30a9c2a32afaa0271475ee7f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x6
  | 4, 0 => 0x504d4482405922e834d40044e70286a11050816b351af9814632d0871434b384612e91a54c27184e
  | 4, 1 => 0xa9186a1c0302d11
  | 5, 0 => 0x18422000420000008061080000435498311000a4aca130a0f005620943400286114408842250a05
  | 5, 1 => 0x822a184f0aa82110842840205141000a5104c50c04a4a4af4004508421100841208b1000010201
  | 5, 2 => 0x8050c420080001bc0b
  | 6, 0 => 0x21000200080000442
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_264 roots_264 5 s ws hint
  | 1 => checkCutEntry dom_522 roots_522 5 s ws hint
  | 2 => checkCutEntry dom_621 roots_621 5 s ws hint
  | 3 => checkCutEntry dom_670 roots_670 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_671 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_522 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_621 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_670 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_671 goalM u ys) : RunD dom_671 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_671 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 121 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 0 = true)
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
def RootG (s : Nat) := ((roots_671.map (· &&& dom_671)).sublists.all
  (rootCheck dom_671 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_671 roots_671 goal_671 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_671

theorem low_671 : Lower dom_671 roots_671 goal_671 8 := S_671.noCircuit

def dom_679 : Nat := 0xffffffff
def goal_679 : Nat := 0xdd539913
def roots_679 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_679 : Lower dom_679 roots_679 goal_679 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_671

def dom_680 : Nat := 0xffffffff
def goal_680 : Nat := 0xdd539913
def roots_680 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_680
def pairsG : List (Nat × Nat) := [(25, 27), (14, 30), (3, 11), (23, 31), (10, 11), (19, 27), (6, 22), (9, 11), (29, 31), (7, 15), (13, 15), (18, 22), (18, 26), (14, 15), (10, 26), (14, 12), (9, 1), (23, 22), (2, 0), (13, 12), (21, 17), (6, 4), (25, 24), (3, 1), (5, 4), (19, 17), (5, 1), (18, 16), (29, 28), (25, 17), (9, 8), (10, 8), (21, 20), (3, 15), (6, 30), (9, 27), (18, 27), (10, 27), (7, 31), (9, 15), (2, 11), (14, 31), (3, 27), (10, 15), (21, 31), (13, 31), (18, 30), (10, 30), (19, 31), (5, 15), (2, 22), (25, 31), (6, 15), (2, 26), (2, 1), (6, 12), (29, 30), (5, 12), (25, 28), (19, 11), (7, 22), (9, 24), (5, 17), (14, 22), (18, 20), (23, 30), (21, 22), (10, 24), (25, 11), (18, 24), (14, 26), (29, 27), (19, 26), (14, 28), (3, 17), (10, 12), (23, 15), (7, 11), (19, 22), (2, 16), (13, 28), (21, 28), (9, 12), (14, 11), (23, 27), (25, 26), (6, 20), (29, 15), (2, 4), (9, 17), (13, 11), (18, 17), (5, 20), (2, 8), (23, 17), (9, 0), (21, 16), (18, 0), (29, 12), (10, 0), (7, 4), (25, 1), (29, 17), (14, 4), (13, 8), (3, 0), (21, 4), (19, 1), (13, 4), (14, 8), (25, 16), (5, 0), (13, 1), (21, 1), (6, 0), (23, 20), (25, 8), (29, 24), (19, 16), (7, 1), (29, 20), (2, 27), (6, 31), (2, 15), (5, 31), (2, 30), (3, 31), (18, 31)]
def r1sG : List Nat := [0x19, 0xe, 0x3, 0x17, 0xa, 0x13, 0x6, 0x9, 0x1d, 0x7, 0xd, 0x12, 0x12, 0xe, 0xa, 0xe, 0x9, 0x17, 0x2, 0xd, 0x15, 0x6, 0x19, 0x3, 0x5, 0x13, 0x5, 0x12, 0x1d, 0x19, 0x9, 0xa, 0x15, 0x3, 0x6, 0x9, 0x12, 0xa, 0x7, 0x9, 0x2, 0xe, 0x3, 0xa, 0x15, 0xd, 0x12, 0xa, 0x13, 0x5, 0x2, 0x19, 0x6, 0x2, 0x2, 0x6, 0x1d, 0x5, 0x19, 0x13, 0x7, 0x9, 0x5, 0xe, 0x12, 0x17, 0x15, 0xa, 0x19, 0x12, 0xe, 0x1d, 0x13, 0xe, 0x3, 0xa, 0x17, 0x7, 0x13, 0x2, 0xd, 0x15, 0x9, 0xe, 0x17, 0x19, 0x6, 0x1d, 0x2, 0x9, 0xd, 0x12, 0x5, 0x2, 0x17, 0x9, 0x15, 0x12, 0x1d, 0xa, 0x7, 0x19, 0x1d, 0xe, 0xd, 0x3, 0x15, 0x13, 0xd, 0xe, 0x19, 0x5, 0xd, 0x15, 0x6, 0x17, 0x19, 0x1d, 0x13, 0x7, 0x1d, 0x2, 0x6, 0x2, 0x5, 0x2, 0x3, 0x12]
def r2sG : List Nat := [0x1b, 0x1e, 0xb, 0x1f, 0xb, 0x1b, 0x16, 0xb, 0x1f, 0xf, 0xf, 0x16, 0x1a, 0xf, 0x1a, 0xc, 0x1, 0x16, 0x0, 0xc, 0x11, 0x4, 0x18, 0x1, 0x4, 0x11, 0x1, 0x10, 0x1c, 0x11, 0x8, 0x8, 0x14, 0xf, 0x1e, 0x1b, 0x1b, 0x1b, 0x1f, 0xf, 0xb, 0x1f, 0x1b, 0xf, 0x1f, 0x1f, 0x1e, 0x1e, 0x1f, 0xf, 0x16, 0x1f, 0xf, 0x1a, 0x1, 0xc, 0x1e, 0xc, 0x1c, 0xb, 0x16, 0x18, 0x11, 0x16, 0x14, 0x1e, 0x16, 0x18, 0xb, 0x18, 0x1a, 0x1b, 0x1a, 0x1c, 0x11, 0xc, 0xf, 0xb, 0x16, 0x10, 0x1c, 0x1c, 0xc, 0xb, 0x1b, 0x1a, 0x14, 0xf, 0x4, 0x11, 0xb, 0x11, 0x14, 0x8, 0x11, 0x0, 0x10, 0x0, 0xc, 0x0, 0x4, 0x1, 0x11, 0x4, 0x8, 0x0, 0x4, 0x1, 0x4, 0x8, 0x10, 0x0, 0x1, 0x1, 0x0, 0x14, 0x8, 0x18, 0x10, 0x1, 0x14, 0x1b, 0x1f, 0xf, 0x1f, 0x1e, 0x1f, 0x1f]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x30303000000, 0x50505000000]
def goalM : Nat := goal_680 &&& dom_680
def NN : Nat → Nat
  | 3 => 1
  | 4 => 17
  | 5 => 129
  | 6 => 340
  | 7 => 131
  | 8 => 15
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcbff8f1c
  | 4, 0 => 0xe7d0d75cc93a5848bd7f85e3bc04410dbb71537eb40ad2aaacce99a19818cdf88c5dfb938a4fc92e715e42a163953dd74e8f739e470cf12823412e5c15eb66d809ac3d4b
  | 5, 0 => 0x80e50c787e2cddcf7af13d167777375672e8aa6b6c0544a66b8210906b1994346afe357a6adcae616abf9b076a8b7e2268b3f1c9663a082563d8ae4162a7a9e962716d1d6162f4925ef8c0ad5b9958d4580ab8e45607eff55562f575509feb9d4a2d19484813af5246d3af57463beb4242d49526413fe2913f965d743e5f08bd3b7b25683b36011839727388392dd6a9383e35563711a31933630de53218b95931861f992ecd46cc2db9676b26c7a649267f7f7e261d2615225d103c219440432183877b1f7e614d1dda6f9217435a9116719e38161a09af133d7e8d1114eaaf101e58410df8457d0acb94420a9557760911bc6c067e2edb05f018c9016eb0eb
  | 5, 1 => 0xf5b51833f2e9ba80f2849157f11fe41beff75d99ee3c00c6edd70621ecb8e542e8fefd24e8ec2d14e682f316e623e943e3be0bbde07a42c9ddcc66d0dd596f9fdd2e8aa8d55e62f7d17d28ddcf1f1e58ce5fc161c943637fc8695262c7874e76c5fe59ebc4575225c0a72e06bffe59cbbbd297cab93f0a39b7450c68b6619416b5147091b27f45d7b0faadecafe6ce8baf58b879af3ae61baea21934ad46b6cdac39470ba8c14456a7018b0aa55777cfa513bfd2a431c2cd9d20a2929cd34b929bad08729943ce7493df99699301445b918ac033901a4afd8ee7838f8e7f07338ab10d7a881d7fe9857d59f88450c7bb843e043b839c180b82c164c7819625bb
  | 5, 2 => 0xf8c3d5f6
  | 6, 0 => 0x2f74ce902e9aa8242e5061692e3e75972ca507ac2bdc276b2b9031962b8bef98290c5f2e288bb7aa280f283426792b22262f66e025a5ee3625951ee12588c26024818a182168225d215b78f4212704b41f3338981e59afd71d72372f1bfba5e71b49a3511ae126f51ad20b241a8c3d711a5310e3189da5cf18907b5418475df016f24c1214f2d7b31424f7351406f3c51359a3941337f3411264f47611df79ba105784cf0fe263470f2ec3eb0f1028e80ea5cec30e5bc2b20d80fba70a1c1e9d09c39a78098d674e08e4a383086945a3083235a3081afafc0736c06206fcf85106dfcdc7063becaa0510ad9e03ed241e03d95718034193b700f573c3002afb3f
  | 6, 1 => 0x5fcc59ea5fa419185f4795795daeb9985d18a8355d0363f15c6152335c4f4d8a59ad41fa59389f1258c4057b58c15e0c561128ce55dd41115461d1ea53f9558e535db0a7526079ad51b5d4685080b859500a7aab4fe6705a4f887b6f4d9f0dca4d23afea4d094dc84c71d22d4bf12aa94b749b334af7a8534af656f14ad8f64c48fa91e04575fa034454fa83444d63be43a72c2a42210f9341ac43aa41790f1f413eab3240a33cfc3ff7a8783f2c17733f01e9473ed571343eb1eab73daaf50d3d8944ba3be2227a3b6583fa3b49ff043a33b4c03a0d0ac838584ab2381e82a137a18fc1376c07f435048a5f3363aacc31eaf02730fc5eeb3093e28f2fc33e69
  | 6, 2 => 0x8ef56faa8e878f0f8e8211d28e6d62148dd0d0ad8cf61d698b56c75a8998e6f288ab9b788732b31e86b73c63863bde83855da7438525f5b8844d5930843580f28243af0181142c977eed86237ee6b1197d3134ca7d12b4f97b58f8b37b393e2c7ab4802c79d9cce879a004d778cf563878ae8ddc76c323a67635c57e75c5ecac75a40bc0754e4cd6742f38d77369b9b5734be359732601b872e512d872020924706ec0c7702373976e9a9d966e3e694b6dccef076cda959d6b8ffcab6a01128c693aca8968db6d0268112fc667b2d6bd669ec374663373f365868292656063076501c49264a41e3163534e516351c96462d66b84626fd41a61a3e64360a9128b
  | 6, 3 => 0xbe94372fbd629839bd444366bcdcf9fbbc55e187bc4e42acbb7d8dedbb2f668ebaee7d32bab98381b8064da0b716c1ecb6221986b5affb01b54a23e8b4c42e79b48a7366b32780e6b21b48f4b1e784d1b194ffe4b13643acb084cadfb04a66f2afaef8bcaebc3a59ae667b6fac8ed46cac55ac28ac1bcfbaac110e77abfd4171aaedde3aa7e69052a7ceb7eea7b2cc2fa677c3b4a2d3bdfaa1609fb8a08716f79f9f9e4f9f9a13039f1172df9e19f32b9de02b1a9c8078039bd58d479b1062dd98b3bfd598a728df981e408098181aee98025c9c9755a5659752602696f7773896dc18d2951d992b94f8f4a294a0daa192c57093906ac0ad8f9986258f95f859
  | 6, 4 => 0xf0985d58f06bd06bee3f979aeda2a1ffed4391caec79f020ebf9cdd9eb14a486eb08d422eaad2e7de9e03ddde99cf978e8384c3ce6d18551e61b09ffe55468e7e541813ee4060cd3e3d14d63e2d45d72e1dd78f5e174fc99de93520addcfd816dd4554b1dcd8aac7dc9d28d6d8f0423ed8b7cce8d829a178d68f390ad5e51c10d446f2c9d3e7e012d3e33b88d3afd9f1d31553d3d06c3f1bd033128dcff4476bce9f394dce5ad91bce535139ce1e91c9cdb9093acda20253cb8e3735cb27f900ca3d2f00ca1b1847c9eb647cc9b32770c747bb7ec6c74799c6378679c61a7ef2c561b456c4a05518c305114ec2ff3e7cc1eb9f11c166aa21bf8eec64bf6eea73
  | 6, 5 => 0xff8ee1d6ff401c19fdea67d2fde15abffbcdc599faf43cd8fa6a6548fa2f0ec9f9057406f887190cf7b13e97f7151687f6ed9de4f6ab19b3f67e2252f67ac6d2f4e1eaf1f3d1b21af29c27e7f28b6661
  | 7, 0 => 0x75c4b54d7529471770b86cf870682c956f367d346ca48cbc6bf2120f6a2a8369673bdbb86519ecaa648bc13a6011f9b35e2e0e305d9269495c95324f5c56672d5ab570fb5a1b28fc55e50f084f6731104ad7f59e47dfadaf47bdfd5c44686d62428d03543e49a4933d98636e3b1e5a1b3ac89b3139a9873238732e39385f6133361a516835ca52d834b1055a3414ebf12f36eac22eb518e42d8b7e212b00d0ed2a7c12ed26a5cf57251e67732515df9722f48f8c21c99be51f2790551e3bac671b578f6c18808a7e17aab85b15fb06b413195c25129dfe45116b79041070a54c0e7383530d764c590afc43060974d4bb079b5dee0325436802280c6e00dfd255
  | 7, 1 => 0xfcd0e089faa0890dfa8b0680f657140df53d8cc4f414f67ff1e8a254f1063df3ee060605eba9b53be6a1530fe2ec858ae0c3f1ace05b7550de17f42adc6c9a6dd8d3f1efd8534a6bd7d6baf5d759c815d55cb1a2d4201d1ed008aa5fcf966cf8cf07b5a9cd39c9f0ccfd8431c573413cc4ba6a74bfe4b3a3bdd900b0bd32e713b9e3b15eb87c77f8b366aacdabd556e2ab95585aaabbcf99a9d456f1a84eabcda6b530a5a4a97db2a252f9229ee7200f992a284c94f8933b93cd9f949398e0248efce0908c115cc3887f5fa98765ed6c84e938ce840e858a82dce69480f7dc48807787028033d1dc7ffaa54e7eee0bb17d809bfb7a04c1c1770f4e3f75ff193a
  | 7, 2 => 0xffae031bfe156072fde5dfd5
  | 8, 0 => 0xea902df2ceef2316b762f0af9dcd98c692b4184b7f5dffb96f4ea54c599be9b234b0cb8f258c480e202fbf5614e17f6b0d59fc0a0c5cc51009e2bbbd
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1557ac3
  | 4, 0 => 0xaab0a874a88c8074b3597ac472b1187486b118b4aa8d0104aab14154a8a1190472b14234ab0ca90486e5190486e561e4aa8c8074a88d0104aaa1190494b119a4
  | 4, 1 => 0xa90ca904
  | 5, 0 => 0x86f9e2c38b5dd2c508d6b2c56543ad7acb149557c54a100eaf16230e1961ab2a4042d768b0a885af5941520b5eb2c4a8d6b432a4002c37cf0f105b08c8080eb65615101d6cd6508c82d6568d0105
  | 5, 1 => 0x76d162310b4a1be58896bbe58542ad794b119c5ad0ca9420b66b23201d6c432a4042bb66b11875acb141500b0df3646415190101c02be68b15955af1162310b0df1b2a4161be78b01ad8ac8d0105
  | 5, 2 => 0x7cf161e0eb66b432a416b2c5054a2d786b11995865480800b5e1ac46296bc47c5482d774b11875aef9a1520b5eb2342416bba68b11ad64680800558aca870cb5eb15201d6cbe2a403abc588c4075
  | 5, 3 => 0x86f962318b5d62310156bc374b0aabe788c8075af597ac46b2e1be78b15a2c568c42ac56544075aecd6230ab0df3c58896bd168b11ad656a11905af597ac2ab5ca900e195f3b588c2ad658543805
  | 5, 4 => 0xacad1900eb5a1bc46415f2c568c2abe5ab11875aeb119f0eb59615281d6bb4464042d72a404075b15942320b66b2c50556195284042d946404075ad0de2c3cb5962b40556bd68c5482d7ac951905
  | 5, 5 => 0x5854a070cb0df2c365561be6cb0aaac2a203805aca119000b0dfbc58796cc32a4042c276d16235aecd6231ab5e1be465d6bd6405482c376e962357ced6231aaf9595201d5a33588c02d9ac8d0105
  | 5, 6 => 0xad195a320b0dd2c568d61bc587842d692b1595586b119a30b461bb588d6b2c405402c37cb56235ad0d59520b61f15201d55a3201c32d678b14235b1591900eb66b2c2a1d6bbe46402ad774b11a05
  | 5, 7 => 0x86d962310b5e1be585d6bd6925482d678b11875010dcac46959db4588d5f3c581c1ad658ad41557c5480700aad190101d61bc464042d8ad0ca905af0dd2c3cb591900e0161ba70b11aac2a504075
  | 5, 8 => 0x5786e91905
  | 6, 0 => 0xaef9623241dabbd68b11886af0df2c5455abc37cb0a8469d0df2c4689805768cd6235af0df282a41abd658a1190686f96233869abc686f96156af0df2c4a8dabbf588cf07600f9e2c461d6bd686b0f15600f9db4588d6bbd66b11876
  | 6, 1 => 0xaf0d92c2a21a1be58aca876af0df1c2a41abc37c5480f6aef5623101dabbe46407076af5a1ac462580435854a085af25f2c5055abcc588c4076a53e1be588dabd686f519e6af0d6231c21abc37cb14956af2e1bf588da1ac568c8086
  | 6, 2 => 0xaf0df305855abd692b11956af5a1ac2a49abc364b11886af0df23200dabc37c8ce106010d5a320216bd686b13a36015da2c4621405758544075ad0debb588dabc97cb14236015eb2846416bac46203846af0df2c528dabd6868ca906
  | 6, 3 => 0x9f3a1be5855abc3588d10867cb15a30e11abc37eb0f15686f992c5655abd67ab11a06af5a1ac4649abcf588c40767cf562b461da1ac56a11886015962b461d6bcb7cb11a06aeb119e101d805686f1623598f962b461dabc37cb11916
  | 6, 4 => 0xaf0df1520399f2c568cf076af0d6231005abbe58543826af321ac2a21abc37ef519e6af0df15201dabd6588c807686f96152841abbe7ab0f076af5a1a320398057acb10155aef9eac4615803e68b15a3500f962b2a1d6bcb86b11886
  | 6, 5 => 0xaf31f23201da5c37cb15a36aef962a4681a1be58ad1a26015df2c461561ac568ca886af19f2c4681abc97cb0a8769ef962b461dabbe58548076aef91900e05abc37c8d0906af596284655a7c37cf16236af596234079abc37ab0a886
  | 6, 6 => 0x86f9eac5655805686b15955aef91900e11abc35878a886af0df322a41a6437cb15956af19f23201dabc358a91886af0d6231011802c568c3865aef9ea3201dabc3508c8086015eb23201d40437c54a105af1a1ac4621ab437ab15a36
  | 6, 7 => 0xaf0df2f5855abc3588c4886aef919e201dab4358ad19e6aeb11900e19abcd86f91906af1e1be5855abc37a8cf08686b15a3101dabd686f561e6af0df264641abc34640788686f96282a51abcf86b0a886015df34464140577c548075
  | 6, 8 => 0xaf0d6274621abcb86f9190686f5dac4621abc37c8d1106010ddb3588d61be58acf156af0d1952021abc586f91906af0d6202a21abcf7c8c8076af0df325849a1be58ad523686f962b4611abd686b0a90686f95a84641a3437cb15a36
  | 6, 9 => 0xaf316234021802c568c40759f3a1ac4621abc37ae96236af321be2a41abbe7ab118d6010de2c462161be7aad19e6015d1900e196bd6588ca876af0d6152421abd686f51906aef93a3201dabbe585438369f0df2c5655abc37cbd6236
  | 6, 10 => 0xaf0d1901c21abd6868cf10686f962b4e8d8057ad256155af0df375855abc346404076af09eb4588da1be568ca90686f962b4055abc686f8a906af5a32c4641abc3588c9086af0df254641abc37cf4a906aef9623381d8057ad0ca905
  | 6, 11 => 0xaf3e1be2a41abc37c54809686f962b4649abbe58a11a26015962b46814057ad19190598f962b4681abc37c78a90686fd62b4679a1be5854a076af0df2a4641abc37c8c8046aeb1190101d805786e9623586f962b2a49abc37ef561e6
  | 6, 12 => 0x15d190101d61be78b11906af0df272a41a1bd58ad1886af5a1ac4671abd186f56236af421be585580437cf161e5af0daac4621abac46543866af59eac508da64358ad188686f95a3201dabd386b11886af5a1a74641abcb7cb14236
  | 6, 13 => 0x86b15a33c21abbe64b0a876af596284679abc37c549106af0deac3c21803e5854a075af0df2c2a0dabc37cb0e156010d62b2a216bbe588c7076af0d6152621abc37c80a906af5962340418057acb14155af0df3746799f2c568c8076
  | 6, 14 => 0xaf0d6231009abbe58911876aef992c461dabc37c8c9106aeb11880e0d8057ac8d0105af261ac2a21a7c358ad1886af0d6152021abcc7c8d010600f95a3201d61be6ab15a36af0df3d4671a1be64c56156af0dfa33c4180437cf11905
  | 6, 15 => 0xaf1a1a32021abac46544076af0df2c3839ab4358ad1906af0df2c4659abd67ad16236af0dea3202180437cd96235af0df355879abc986b11886af321a32021a1be78b14236af2df2c4675abcf7cb14156af19f234041a1be58aca936
  | 6, 16 => 0x86f962b4609a4c886f96156af0df2c2a39abd686c961567cb15a30e0dabc380b11a26930df2c5655abd67ab1187686f962b2a41805686b0a945015e19520216bc37eb119c6af0dbac4621abd686b118e6aef9623441da1ac568d0086
  | 6, 17 => 0x8d0df2b4641abd686c96236aef96150e11abcf868c80867cb15a32a1da4c37cb15a36015a1ab46416bc37cd51906aef9eac2a1dabd6588cf1d6af0d19e2021abc358a0a886990df2b46418057acb0a875af0df2c4685abcc7cb0a876
  | 6, 18 => 0xaf0d6233821a1be568cf10686f962b5055abc346808086aef9a2c4679abbe5878a876aef962a461da7c37cb0a946af0df233849abc34e8c8086af0dfac4675abd6588cf076010df2b2a416bc37c549906015df3458556bd6588d0156
  | 6, 19 => 0xaef9623121dabd686f56156aef972c461dabc37c8c8026aef9ea33c1dabc368cd6236015e23e588d6bbd588c3866af2e1be5855abbe46403836af0df2c4455abc986f8a90686f9e2c461dabcf7cb0a876af0d623100da1be76d16236
  | 6, 20 => 0x86f962b460da1be58ad19c6af3d6284621abbe589d18767cf5dac461da1be568d0106af0e0ac548dabc37c9d18e6015962b508d6bc37cb0a816af0df3d5871abbe46548076ad0d62b4655abc986f91906015d6150e1961be569d1906
  | 6, 21 => 0xaef9615241dabc358544076aeb119e0e19abc3588ce186
  | 7, 0 => 0x15e7c37cb0ab57930df2c4655ebc37cb119520e02bc37cb0f156015e1be58a91b00af0df2c4611805786f942320c02bc686f96236af0df3d588cf380af5a1ac4679abcc86f96233ce02bc3588c4076010df2c568cab00af0df3d58558000af5a1ac2aa02bc37cb11816
  | 7, 1 => 0xaf0df2c508cabd786f96234079c05786f59ac46c02bc37cb0a926af0df2c46403b80af0df2c4e8d80437cf5dac46c02bc37c8ca906015e1be5880ab579f0df2c4679c05786f962312c00057588c4075af0df3d588d0380af0df3d467980437cb15a30ec02bc37c8c80f6
  | 7, 2 => 0x15e1ac46784300990df2c568d8057a70df2c46c0005786b0a885015df2c46403b00af0deac4621805786f91901cc02bcc86b11886015e1be46403b00af0df2c46498000af5962340a02bcc7cb11a060001f2c568c3a809f3a1be588d805786fd6233cc000437cf16235
  | 7, 3 => 0x13e1be58ad1b00af0df2c2a41abc686f962320e021be58ad19e6015e1ac46804300af5a1ac4641805786f9eac3cd5e6437cb11907af0df2c46543b80010df2c5655405786f961526c02bcf86b118860002bbe46403a8086f9eac568d8000ad0d62b46a02bc37cd56236
  | 7, 4 => 0xaf0df2c4e8c83d786f9eac508dc000af0df1520a02bc37cdd6236010df2c568d0300af1a1be464180577cb11950ec02bc37cf51906af0df2c46788380af261be588d8000af5a1a320b5e1be64b11957015e6437c8c8300af0df2c460980577cb118706c02bc986f96156
  | 7, 5 => 0x15e1ac4640435786f96233c55ebc37cf5a2c46f5e1be588cf1c7015e1be588c1b00af0df2c4671800086b15a310a02bc37c8d01060002bd658a11a80af5a1ac4655805786f93a320d5e1be58a119e7015e7c37c8c835786f96234041c05786f919e20c02bc37cb14156
  | 7, 6 => 0x15df3d588c3b00af0d62846218000af596230ea000437cb0a945015e63e588c3b00af0df2c4639abc37cb119e0ee021be58ad1906015df3d68b11b00015e1a320216bc37cb11a02af5e1be588cf1d7015e1be58543b00af3df2c508dabcf86f96232af5e1be7ab11877
  | 7, 7 => 0x2bac461c3280af5a1bd588dabcf86f962344f5e5c37cb119e7015e5c37cb11b00af0df2c4689805786b119510c02bcf7cb11876010df2c56a11b00aef96233c1d805786f992c46c000437cad19050002bbe68b11a80015df2c2a1d40577cb118708c02bc37cc96156
  | 7, 8 => 0xaf321be5855abc37cb142320f5e6437cb15237
  | 8, 0 => 0x577cb11875af0df2c461dabc37cb11956af0df2c508d805786f91905af0df2c464180437cb15a35015e1ac46216bc37cb11a06af3e1be588dabc37cb119e6015e1be58556bc37cf56236015eb43588d6bcc86f96236
  | 9, 0 => 0x5786f96235
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x330033002222222211ff11ff113355ff111f555f111f111f111111110f0f0f0f00ff00ff00f000f000ee00ee00cc00cc00aa00aa00550055003300330000ffff
  | 1 => 0x88f888f8888888888800880077777777777733337777000077707770707070706666666655775577555555555555000055005500444444443377337733333333
  | 2 => 0xdd55dd55cceecceeccee00aacccccccccccc0000cc88cc88cc44cc44cc00cc00bbbbbbbbbbaabbaabb33bb33aaeeaaeeaaaaaaaaaa88aa88aa22aa22aa00aa00
  | 3 => 0xf8f8f8f8f0f0f0f0eeeeeeeeeeeeaaaaeeee0000eee0eee0eee0aaa0eee00000eecceecceeccaa00eeaaeeaaee00ee00e0e0e0e0dddddddddddd0000ddccddcc
  | 4 => 0xffccffccffcc0000ffbbffbbffaaffaaff88ff88ff70ff70ff55ff55ff550000ff44ff44ff33ff33ff22ff22ff11ff11ff00ff00fef0fef0fcf8fcf8faf8faf8
  | 5 => 0xffffaaaaffff3333ffff0000fff0fff0fff0aaa0fff03330ffeeffeeffeeaaaaffe0ffe0ffddffdd
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x131516486a5009025082088704905811133d56596a70094670a308975590581fece8e137952f5275af755570fb61a6c7e86a699314aae4cd2f69f6785b4e256ee442a8a2948cf6988f5cf368aa4f876ea400a022900c521086545120a84182400000000000000000000000000000000ea504a2aab24cd392c6dcdbaeac558b5fece8e137952f5275af755570fb61a6c148e8411505230065292104505320248fece8e137952f5275af755570fb61a6ceecc0a126950f52318f545560aa61a6c50ca8e11501275065a0314430792022cae0400022940802100f4411408241840100284011002000442021001051000007e85b398b74dae48f2f6afeec5ade6d6
  | 1 => 0x54ce8e11505275065a93144707b2026c40c80a1040107502180104420282022c00000000000000000000000000000000bf37f5efbfef8afde7fefbbdfd7dfdd39133d5679ea700b5670a70997d591d818132446708a200b505085011385019011537f5ed96ef0adce79abaadf579e5d31527b5c514cb02c4c39232051538a542bf37f5efbfef8afde7fefbbdfd7dfdd3be06a48b394a8a6dc2f6db358d34f852ae04208a29488a6980f4cb348824f852800000020800002100004010080018000000208800080a4880008a208000e012ae04208a29488a6980f4cb348824f852bf37d567bfe780b567fe719d7d7d1dc11133d56596a70094670a308975590581
  | 2 => 0xae04208a29488a6980f4cb348824f852feceae9b795aff6fdaf7df778fb6fa7ed0ca8e13581275275a0354530f921a2ceecc2a9a6958ff6b98f5cf768aa6fa7e8048080248105123080140100a02182840c82a9840187f4a98018e628282e23eae04208a29488a6980f4cb348824f8520000208800080a4880008a208000e01251fbdf75d6b775967f0b34cb77db07ad51fbdf75d6b775967f0b34cb77db07ad1133d56596a70094670a308975590581ffffdf77fff7f5b77fff75df7fff1fed51fbdf75d6b775967f0b34cb77db07ad41f95b74c6b575923d0924ca72cb07ad1133d56596a70094670a3089755905810131516486a500902508208870490581
  | 3 => 0x55efbfd554db77c6db93364717baa76e15afb5d554db32c6d3923245153aa74affffffffffffffffffffffffffffffffd1fbdf77deb775b77f0b74db7fdb1fad817a4c6748b251b70d0950113a52192915bff5fdd6ff3adef79abaedf57be7db11bbd575d6b73096770a30c9755b0789013a446540b210960508100130520109effd7bfeeffdfffbbdfdeffefaefffff81795966ceb551b32d0960987a4b1da951fbfffdd6bf7fdeff0bbeebf7dbe7bf013171ec86ad0ad8a508aaa8f049e59315afb5d554db32c6d3923245153aa74aeecc2a9a6958ff6b98f5cf768aa6fa7e8048080248105123080140100a021828eecc2a9a6958ff6b98f5cf768aa6fa7e
  | 4 => 0xeffd7bfeeffdfffbbdfdeffefaefffff8178486648b051b30d0940103a42192951fbfffdd6bf7fdeff0bbeebf7dbe7bf51fbfffdd6bf7fdeff0bbeebf7dbe7bf41f97bfcc6bd7fdabd09aeeaf2cbe7bf1537f5ed96ef0adce79abaadf579e5d3af3571eeafed8af9a5fcebbcf86dfdd38130406608a000b10508401038401901af3571eeafed8af9a5fcebbcf86dfdd31133f5ed96af0adce70abaa9f559e5931133f5ed96af0adce70abaa9f559e593013171ec86ad0ad8a508aaa8f049e593013171ec86ad0ad8a508aaa8f049e59315bff5fdd6ff3adef79abaedf57be7db55efbfdd54db7fcedb93be6797bae77e55fffff5d6ff77d6ff9b36cf77fba7ef
  | 5 => 0xd1fbdf77deb775b77f0b74db7fdb1fad917bdd67deb751b76f0b70997f5b1da9817a4c6748b251b70d0950113a52192915bff5fdd6ff3adef79abaedf57be7db11bbd575d6b73096770a30c9755b0789113bd565d6b71096670a3089755b0589ffffffffffffffffffffffffffffffffd1fbdf77deb775b77f0b74db7fdb1fad15bff5fdd6ff3adef79abaedf57be7dbeffd7bfeeffdfffbbdfdeffefaefffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30210420070a2826800000d0488000008308604a000400404000002691000001fffffffb47ce2df6c40001ffff884001fffffffb478e2966c00001fffd800001fffffffb478e2966c00001fffd800001fffffffb478e2966c00001fffd8000017cf79fb1478a2926800001d96c800002f7eb6bee38a5f868600538eed550b501cfdefbdb40c405d04400012fb7084001081490114040059004000101220840008308604a004404d04400002693084000000000000040049004000000020840008308604a0004004040000026910000014cd69b9140c005900400010926084001cfdefbdb408401404000012fb500000897bfbea58c38100ad20982c5ada694
  | 1 => 0xdf08149015d87095981f3ffb01222ffdde00000004983090081b3ffa000027bdde00000004983090081b3ffa000027bd21fffffffb67cf6ff7e4c005ffffd84221fffffffb67cf6ff7e4c005ffffd842216840415a63c76ff524c0053a5258422138359431674b6fb7a4c005d16ad8422108149411474a079784c005112a8842208308604a204546d164c0042693584221fffffffb67cf6ff7e4c005ffffd842217cf79fb167cb6fb7a4c005d96ed842216840011063c36fb524c005184258422030210420270b6a27a0c004d048d00220000000002041469124c0040002584201fffffffb47ce2df6c40001ffff884001fffffffb478e2966c00001fffd8000
  | 2 => 0xff7cf79fb5fffbffbfbfffffd96efffffe8308604eb875d6d97ffffe26937ffff68308604a3045c6d16df67c2693596bfe00000004b871d6993ffffe00027ffff6000000003041c6912df67c0002596bfe00000004b831d2093bfffe000077bffe00000004b871d6993ffffe00027ffffe00000004b831d2093bfffe000077bfdfffffffffdfbeb96edb3ffbfffda7bddeb329646e9f3eb86edb3ffaf6d9a7bddfffffffffdfbeb96edb3ffbfffda7bdde8308604e987494d85f3ffa26932ffdde8308604e983490485b3ffa269127bdde00000004983090081b3ffa000027bdde8308604e983490485b3ffa269127bdde00000004983090081b3ffa000027bd
  | 3 => 0xff08149415df7a979f9fffff112aaffffd08149411c75a07979ffac7112aaf4afe8308604eb875d6d97ffffe26937ffffe8308604eb875d6d97ffffe26937ffff60000404a3045c6d12df67c2212596bfe00000004b871d6993ffffe00027ffffe00000004b871d6993ffffe00027ffff6000000003041c6912df67c0002596bfe00000004b871d6993ffffe00027ffffe00000004b871d6993ffffe00027ffffe8308604eb835d2497bfffe269177bffe00000004b831d2093bfffe000077bffc00000000805006911ffac600022f4aff7cf79fb5fffbffbfbfffffd96efffff76840011073c3efb52df67d1842596bfe30210424bf7bfebfbffffed04affff
  | 4 => 0xfe30210424bf7bfebfbffffed04afffff6200000003343eeb52df67c1042596bffffffffffffbffb6ffbfffffffdf7bffeb329646ebf3ffa6ffbfffef6d9f7bffe30210424bf3bfa2fbbfffed048f7bfff38359435ff7bffbfbfffffd16affffff7cf79fb5fffbffbfbfffffd96efffff76840011073c3efb52df67d1842596bfe30210424bf7bfebfbffffed04affffffffffffffffbffb6ffbfffffffdf7bffeb329646ebf3ffa6ffbfffef6d9f7bfff7cf79fb5ffbbfb2fbbffffd96cf7bffe30210424bf3bfa2fbbfffed048f7bfff08149415ff7bd79fbfffff112affffff08149415ff7bd79fbfffff112affffff08149415df7a979f9fffff112aafff
  | 5 => 0xffeb48615efbf7fffd7fffff3ed37ffff7fffffffb77cfeff7edf67dffffd96bf76840415a73c7eff52df67d3a52596bff38359435ff7bffbfbfffffd16affffff28000014fb73ffbd3fffff10427ffff738359431774befb7adf67dd16ad96bfeb329646ebf7ffefffffffef6dbfffffea308604ebb77fefd7ffffe36d37ffffe30210424bf7bfebfbffffed04affffff7cf79fb5fffbffbfbfffffd96effff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x108380000008418000000420a000000210400000010818000000840800000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308280000018410000000c2060000006102000000308000000014420000000a20e00000051060000002881800000144080000008210000000410700000020830000001040c00000082040000002108
  | 2 => 0x6083800000304180000014210000000a1070000005083000000284100000014206000000a10200000050800000002440c00000122040000008103000000408100000018420000000c20e0000006106
  | 3 => 0x26082800001304100000098206000004c10200000248818000012440800000922000000048103000002408100000038420000001c20e000000e10600000068840000003441c000001a20c000000c108
  | 4 => 0x4071030000203082000010104060000806208000040310300002010820000011a210000008d107000004688300000140420000009a210000004d107000002688300000130420000009820e000004c106
  | 5 => 0xc021040000600881c000300440600018022020000a031038000501081c000280440e0001006207000080110380002234820000111a40c00008502080000426101800021308080001090406000080e208
  | 6 => 0x14021038000a008820000500440e000280220600014011018000a00880800030a0410000184c2080000c26101800061308080003090406000180e2080000c071030000602880800030104060001808202
  | 7 => 0x1a051038000d01881c000680440e000300a20700018031038000c00881c00050a0410000284c20300014261010000a038820000501c40c000280620800014031038000a018818000500c4060002805207
  | 8 => 0x222610180011130808000880c40e000404d20700020249010001003881c000801440600040062070001c281040000e02881c000700c40e00038052070001c021038000e00881c000681c40e000340c207
  | 9 => 0x2c0290400016010820000a8a0410000544c2080002a0710400015018820000a0a0410000504d208000280710400014018820000909a40e000480d20700024029038001201081c000889840e000444c205
  | 10 => 0x9a261038004d03881c002681440e00134062070009a011038004c12080c002601440e001300820300098041010004c01881c002600440e000588d2080002c2690400016130820000b01a410000580c208
  | 11 => 0xaa0710400055030820002a8044100015011208000a80710400054034820002a0184100015002208000a2061038005100881c002801c40e001400d207000a00510180050014820002800440e0013450208
  | 12 => 0x11a281040008d130820004689840e002344c2060011a071040008d03881c004681c40c002340c2080011a061038008d030818004680c41000234062070011a031030008d01481c004680840e0023402207
  | 13 => 0x1a001103800d000880c0068004404002500e20800122031018009101081c004880840c0024402203001200710380090038818004800a40e002400520600120029018009001480800480084060024002202
  | 14 => 0x1a828104000d4018820006a00a4100035002208001a203103800d101481c006880840e0034402207001a024901800d0124808006800c40e0034005207001a002903000d001480c006800a4040034004207
  | 15 => 0xd12a0218406894014c2034468a06101a234063080d11a011840684c234c20340611a610151300a3070a898051810544c018c1c2a2600c60400454062080022801104000d5018820006a8084100035402208
  | 16 => 0x4c00a2818425410134c1d2a0201c60e95010063074a80801183a500e018c1d280700460e590304c3082c22a0618416011234c20b00881c610580440a3082c0220318416011014c20b0088046101a35005308
  | 17 => 0x6c00a2818436005028c21b00280c610d8014023086c0084698435412014c1daa0311a60ed50088d3076a00a05183b5005018c1da80280460ed40108d3074c02c021842600e140c21300700c6109803802308
  | 18 => 0x8c80c4698446406038c22320301461119018023088c0044698446002038c22300101461118008063088a898041814544c008c1e284680a60f14038053076c9280298436416014c21b20311a610d90088d308
  | 19 => 0x2b2468086115904406308ac11a029845604d044c22b00700a6115800850308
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 90 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 90 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 90 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 90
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
  | 4 => 10
  | 5 => 535
  | 6 => 1542
  | 7 => 436
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf596177e
  | 4, 0 => 0xe9037b15e5c2a4f7ad883f1da0881ea49f34d0e49a4e651d384270052b44a81b2132fbf714202efc
  | 5, 0 => 0x1d79bf111d0262a01cfdff471c14325c1b7135941b49a3511b401f481b40054f1b2f4a951b166f471a5310e31a2b9d4e19583d2b1951f499194e664b191ab104190fde0d18abe4ef1785fdf4173c468517132d3c16c27ce915fc8f0114d071c814c3c96a142a37e013ec58af1150dd82110ef28310cac2c9103e95940fdc6d420f2384890f1e3f560eb5c2fa0e772c4d0dd93d5a0d3c1ecd0cf640a30c7bada50c0dfa2b07b27ea0077b6f2d073ce85906e6ab3706e4f109068326190631089f05e5c84b0574685d054513c505435270052d101604b55d78047d6e0703f2b4f3037a78fa023c79ee02280c6e0138e99700c01c8e00b314f4008cf7670010ac18
  | 5, 1 => 0x4200f66641a85eed418d97fe415ef9c34113ce6240fdf79240df32103ffed9d03f151ae33efac7aa3e7be2463e453eaf3db5b9183d98636e3d97c6873cf9d7eb3c39c3be3c323b183ac89b313962020039331ebb3908dda3385f61333817675936e1e2a83514719334e9b8dd348881d83477745d33eb28223363aacc31e9092330fc5eeb30edb92d30825a183080e5842f94a3e92f7e618f2f4434102cba73852b2b2e332adfb8f12a53c936294b1eff28ed072b281ad07727816389277b3226272232022582b9a22515df972409110c2375d3e3228f090322598e8521fbc4ff2178133320a656da1f16665d1f16380d1f00b2b21e42ebee1daf93ed1d988493
  | 5, 2 => 0x647c74c86405bf8363ea0fd263847034621fa481601c8d576016a2a46011d5cd5fb66a835f97ae175e2e0e305dc9e5855c95324f5c8e027c5c6a0ad25c40683b5c0bc8ad5b737baa5aee2a895853683b582e94f656e18c9455e7dec15587d223552c60f55461d1ea53e687be53702d41530c0a14526694e4521e8eae51c41388517156d65131d99550b971e74fe298ec4f6731104d5c2d2f4d4266794d094dc84cb47de74c37f9974c2469844c0c080f4b93b2654b50746e4aa013ca49cebf9948eab8444834b78c47e9d60c47c6d9d0478f5ae64788384346c075b046b42c204586afbd454761ae44fd5fe244573bb243aa24ce43a72c2a42a4ecff4272edf8
  | 5, 3 => 0x7dc17eba7d5d5b8d7cbac1a77bb8db3a7ae7f0fc7aad85197a8571e37a33ea657893254f775a9f41774bfabd76717d13766e1d4076003e0d75f94a7c758401ad7534290974d6c9d57493540174700d78744f0e3073bf1a7a72860905724b4d547246f5d6723bc33371af300a714835ae7111c72971057d9970c2fd9e706ec0c76f9d6c966f9a23386f98b3276f8764456f7da2b46ecf48676e47fae66df100a26d57f0ed6d2edd206bf2b1186bc027996bbe03636bad358c6b94e0a06b7a091b6b4f490b6a83b8ff6a3d23e96a25e8af6990aa6a692d794f68d3539268b05a36689690286880c33e68070a9166b3110165a8344c656669656548ea126519ecaa
  | 5, 4 => 0x99ec2668992099e0991d0077990781b497a9426697248d7996a5ae9c9573dc2e9565ab20955a9a0e955896d494fd0cee94773a28937da51e936e3d84934710cb9317625b92feb21e9209d46291fcd0c0913e17a790c67256909bdf858fb2129a8f24880b8f2376628e71b3988e094d298cf61d698c885bda8c70f5fa8c3dfc8a8c20f4bc8babd63a8b0eb7ad8a8f3c4689e1140789b639c2891b69bb88b08d39887f5fa987a1cf7d8727996686cc612486c2a62886a95c7386a8ae8486480245861f028985851780853f7c028525f5b884e23dbb8468a307835a2d0c82e07c14827f79c8818f57e380ff756f805a83a480154f8c7ffaa54e7ee6b1197e5f9047
  | 5, 5 => 0xbd427f0cbce7b3c3bccd608abb8f6920bb302544bb288787ba3f633fba29b177b8627fedb81bc752b7edeb74b6d9ad53b5e0a18bb5bfe7e0b5115c75b465e308b31ca92eb1f9a210b11eeeccb04f4ae7b00aaa9dafd668f9ae54f2f8adf66005adb7e8bfad673cc9ad588251ad50fa6fad08769cac050189ab65b676aa8d0c65aa606447aa483797aa42aa8baa064c98a9d456f1a9a0292fa94ec71ba911e168a8b0e1c0a875f391a7890860a7819ed2a6bfa00ba6b530a5a57cd0c6a4f4cae2a4e8e0c6a4bc7023a49a3f29a383301da20e0ad8a1c888cfa154bd33a0c2ce8ca038b2c5a02c27659f6b708d9d62c5649c9c9ecd9b80f4439ac012409a4f039f
  | 5, 6 => 0xdc63acaddc44b8aedc0bfa5ddba4eacfda3ca3b2d9ee9440d9b191efd953d6fad946148ad9405adcd8acd3c0d7d6baf5d796d5bfd759c815d68f390ad6859b08d636af41d55f150fd51aaafad50f7e4fd475cf14d3f17aa8d31e1f0fd302b026d2c3b770d1d741bbcf281064ced50dbace8c0ac7cdbe03d5cd4151d2cd39c9f0ccb41bb7cc0f41a9cb6cc04dcae7fb00c9f9e649c9f865d5c9dea0efc9af71e7c9062dffc6e6b2bcc5d78beec5c421c2c5bc6eecc4bfce81c3d5c60dc32b5eb2c30c9930c2743072c1d813d8c183445ac13807abc0db222bc0b3425ec072a5cfbfc52da7bfbaac05bf67ef60bf6030debf492933bf273f0bbeee54acbee66742
  | 5, 7 => 0xf8801df9f826b19cf8083d0cf7b168cdf773877bf70430f5f6ffc020f6fb89bef6c0bb21f5dbf376f52d3821f478b474f45be3f0f44853ddf3b802e2f29c27e7f25dc35af0cc79a3f058a1e5f03f7670f0198eb6ef00a320eee46009eed81679ed6b4c07ec76fa43ec6ba0feec534fcfebf9cdd9eb98fd2eea00a7cee99f560fe99a7aace9677980e93cfeede793d085e78e2841e71eb203e6d01758e6be6d16e5d9a371e4a35dd7e3a23f1ae351a294e31db31ae2ec858ae2eacd54e28cb20ae23f3cede2261dd5e1c51537e1b40794e1570914e0ccbd5ee0c3f1ace05b7550dff7af74df1d0b44de392fcdde26334adddb0427dd4da1f5dce81108dc9b5eb6
  | 5, 8 => 0xfe4ee2c0fe114fccfde6425afd541a00fcd0e089fcb949f9fc927bfcfc348bf9fbe98407fb94179afb316829fb2ff46dfb250910fb1304ebfaaa1aa8fa0d1ad2f9bce2c7f9a49e76f97961ddf907608ff8dd5c40f89ee433f89a91d6
  | 6, 0 => 0xb04c0d00aea6c850ae321810ac1b0090a60b3610a2eeead09f7608009e4ff6309e2bbbd09d8b44d09c96b1c098ee8c9098824e30974d4bb08cfc0b7089e1c6f087b0db0085f6487084c3d5607d22e98079b5dee072cd91106f4975206525fae063ca89006289bd105a3788d057964ac05237d17051c014404e68f9104cba4a00496729d045197890442a615043c24ca042b9c2b0407a18803ae1a7f036002250346f08a031214e202ffa8b802f920e902ed04ea02d39cd50265b22a025bfe2e025b6a3e02440df00225c2b40221cb8701e6216f01e0cc6401aa345201980e9a013bba400138e99700f7b9a500dfd25500b2a159008dbb2a005fe928005ec423
  | 6, 1 => 0x1602430915fd83de15fb06b415da963c157a0407156782c2155b540f15397972152a45d115004ce414fd117914ef78f114e17f6b14c7fc0e14b338b4149227321434b78c13f0992913e6ba5913dde17d133c9b8713195c2512fd38ce12b0f5b9129dfe451286439112564ce211e7374211ac64ea119ca6941192991211704310116b7904111ab21910f82fb010cac2c910bb6f5910b2e77d1070a54c1024fec1101d20e20f8dab670f14f6730f0a69570ef61f850ee01b980ec81afd0e97e0e60e90235e0e2b955d0ddb4a700d66a3cb0d59fc0a0d02b7ca0cc8b49f0c6e1d580c6790470c5cc5100c14f5d50baffd310b82f8fa0b82396a0b7eefbc0b67b78a
  | 6, 2 => 0x1f4022e81f33bf081f2790551f16380d1ec95a701eae7a981e939a471e5ef0821e3bac671e0420cc1d85073f1d18f6741cb457561c9ff0f71c9469691c6b95021c14325c1be833111be11d8c1bb7a31e1b8596241b729ea91b716d8c1b6957791b2303831ae9aed11a72edc71a72d90d1a5220ca1a22e0d3199d382a198bad9c197366b719583d2b1951d689192ad82719142d2018ea7b9c18aca86418906699188a5eb81867c24b18363fc818208ff3180df5fc17fe296e17fa4cf517e28e2a17e1c8d317d8bf0b17c29ff01794e3431792c8a71791d0991774431f1770d76f173153cf1703ba8716d37d1916ac27f0169dd8d3167f967116191ad31608e6cf
  | 6, 3 => 0x28d3472a28a8ac5c289e87ba283a92522806214e2805110227e4231227d05d1227c0ed46275fd7be273db3e127223202270409e426f0143526d4a99926bb620126a32530267c5f2425a6262e259d6aed258c480e251e677324bfd1d824b99c0824a4d9d524a03484249be686249a96462480604224588a5d243c5d7924298d692410361f23d2dba62386ad3b2356c57f233f74f6232be4e32316471122f7a82222c5a1b522b77649225c1258225697da224dc1b622262aa02221f285220d77ad21c6893b21be590121bab69621a6895d2180da6d215f04ed2112c6e620d959ea20a252e72069a3a0204e0d40202fbf561fa0c2631f9aaea11f8726571f41a463
  | 6, 4 => 0x33f98404338293e1337cb595335b05423343e39a3321bfcd32e9ee3132d7035d32b833233287c029327071ed319f1dbc3184228d316842ec3156eaa43140830c30e9a1793084056f301454703005b71f300575482fd390572fb772442f7e16752f541d1e2f1339232ed06dfa2eb518e42e3b514e2e322e792e2fcfe22e2aa8912e2a0b3a2dbe63ba2d9fcbae2d5ca2672d4a72622d3e56632d24ee4e2ce584b82c8e47272c2799d52bf1e0f12bee805f2be4164f2b96023a2b42ebdb2b3724822b0390432b00d0ed2aeeec7e2aa874e22a7c4cb82a7c12ed2a5cda2d2a51d5e52a41adf52a1576ce29eb104d29e6ac7929d597f229af50e329356b5428febe8f
  | 6, 5 => 0x3eb4bd733e8876823e7363503e49a4933df8dc6a3dcfb6f13d97c6873d5ac52f3d5453633cac11403ca4834a3c6008eb3c3888bb3c27e7bf3c22e08b3c15c5553bfb0d3c3bbad83b3bb685e83bb449b43b3db3a93b0cbf523b0438f63af18b313acca17a3ab712ba3ab073193aa6b79b3a76503a3a3a6fc139cac08c39c95c8b39b31a3139af2548398e074e398c4b013978e87c39638e13391c7cb838fdeaed38e9325f38d448ec38c0c70e387761e4383d096737f79a31375e32e03758a0b83754094336ef2c2736d9c04e36c2840936bc100f3674fd84362339013618cef1351471933513018234b5192234b0cb8f344cfe7a343eaaae341abc953414ebf1
  | 6, 6 => 0x48618ed7485d8157482544d747f5801447f36f1347e7c4b547bdfd5c4786c8a6477f83b94761b5ff4719465e46a4e7f5466697ff465278e14608f49745edc3ef457eb7a6457e8ab74573233e45552f3e454fe98a454ed80e454c0a154548f02b454503e54539691444f637be44c49faf44840d67444017b74421068943d99ca3433bcd15432b9c0b4324b8bf4309018e42ac1a8642a7176242a595e7428d0354424f7ae741fb1dfc41d648634198f2d1419101fb4182a548418216ee413d8cb1412d791e410bb9584100562640b1c8b240a8a60e409afff04061416d404e49aa403f6c8c3fd749383fc1772f3f70c5b93f7076a03f4d1fad3f40ca6a3f1d5b41
  | 6, 7 => 0x54ea5b3954e2877154e24da654cdb5eb544d3e62543c61c65425af3953e695b852dfe35152b9446e52964779528be3cb523093155221ae8b521e8eae51d59c2551d24e3d51aefe8d51830426511a87ca51183f9450632eb3501c3de35007e86c4fe384424fa4d6cc4f8d09c54f1123514ee958f44ec3a5494e8a0d004e7adee24df9f4b54d67988a4d08c7c24cf43a724cedcc664cdbd7e94c7b51494c7570c34c25c57e4c17dab44c09428e4bf8b28b4bd22be64bc250a04bb056664baf01994badc7c14b4887044ad7f59e4ad5fe7249cb161649b9f76c499cf430498510814975da8b4949d385492f804c4920a5354913a70b4895cd6f4889bef748848bcc
  | 6, 8 => 0x626c702a623f7186622de91b61d8d64f61c134d161c0daf561af8459619c212060c64efd60c0382e60a495d36045e1706016cbc0600aed465febbbb35f7b52655f7b38545f7530385f6bbea55f12d6095dcc69585d9269495d91efa65d41bc025d3e4bb25cc09c6d5c56672d5c2dad305c07d4df5c0706df5be3b72f5be0ef125b1fc73a5aee2a895ad3851a5abd08845aa0e00a5a6ef1c65a3f334d59c0120a59bdc1af599be9b2596861d95947d657593d05cf58f7335c58ef21d358a74a96588eb700588ca2c758618538585f3793584194a2580fb53357a41dad578f19f557771f1b57715f43565fc1da5640c0b155f5284855ac9802559b8505552c60f5
  | 6, 9 => 0x6d065b786cdc628b6cdb4d8a6ca48cbc6c94e42e6c41e7c66c26ca016c10cd336bf94e646bef31f66bd0d9c26b9f7b706b97ad346b6e814a6b4d37b46b3e98be6b36c96b6ac728fe6a6259386a4b84626a3262896a024e2c69821c5469762fd4693cc1b36925c4b4691da3e168fd7e7868f6c7c068d4455767b2126967ac16a8679d2b4c6769c10e67674e6b674b4ec46721c65c66f5d4c366dc5ccc66960ad5666301a965e0e92a65a8344c65a1c9a7655e10cb650a0f8a64d598ac64bbdad1648bc13a646aeb4d645b2caa6455db4264446f66640d5d3f63facccd63da27396377ed06637508c6634f6d186345a63d630b4250630b193962ac5625627bb88f
  | 6, 10 => 0x75c9994275c4b54d759f1eaf758401ad757e6a6475611ce67556d4b2753b0f247529471774d453c574ac7a6f747db293741c678f73e4d01373c8a1b273aae87673a7b6087380d1c5737b95ab735aedcc73554a7c7332371a731d9bc07302f55272e71ee872cb48ca72c4604372769650724fc853724f036e724eeeb4723bc3337239162e722fc5d17229184871fef67a71f8c0aa717242037155128d71128a7570a8eaa67097ba4b6fe5b4b66fd0091f6fc3bdc46fab8d706f95bc7c6f4ea54c6f1d2c5f6ef093736eeed1cc6eec6cd76ec079dc6e79ee7a6e7419a66e179b4e6dd999856db928d66d8ff3036d7a5edf6d5f734c6d58f2016d1f6a6b6d11b29d
  | 6, 11 => 0x80aa739f80a2d5e28033d1dc7fbe21717f6aa77a7f5dffb97f35e80a7f0e53207f07bc277ed7b74a7ecf11b07eac0c4b7e92a5177e4001877df7cdf77de4c9457db04e4d7d674b5a7d3c18587cbac1a77cad49567c7bae787c7b8a2f7c6ca7c67c53bd847c4455ea7c25f77f7c24dace7bac93ce7ba6faa57b975abd7b467fcb7b3c3a257b3a363b7b10d2737aeca21a7ae0cc6d7ad3bdc97ab1216a7a776b9d7a6c2fa37a40b8547a3d11b77a04c1c179f44c3879db395979cd6bc979829f04792fe1c67910aa4e78d526dc78cdc0c077d957d077ccec0c77c30889770f4e3f76fde26376f70c64767716f77672ebec7617c20e7616911f75ff193a75e6a73a
  | 6, 12 => 0x8a43345a8a0bf74c89c874a889c5de5a89a6c70d895000d68936582c8924a1b6891b69bb891a9e1588bd0565887fc6ce88625c3687f6375c87b7984387930d7b8792142f8765ed6c871225fc8709e52e86ee49ea86b042d186a2599786a16068867efea98671f8998670b54f865ba640863d0f8f8635c3ab860be58985cc135f858f04658547cc89853f7c028526880984e9729984e23dbb84c7303284befbc6848f2d808489654e8468a3078442bdd3842ae0e7840e858a83fb34b183b67d788320c26b82dce69482ccbb3b82b2d6b1827ee24d826787e281c9759b81c2b0bc818f57e3818b668a81794b9780ed5e9a80df6d2780cea1e380be03b280af5cd1
  | 6, 13 => 0x959538d0956a02a795646979952bac7c952a9fee94e3761b94b9888494b3aab19483b402940783de93fd2d4a93ebb3b393cd9f9493786f4a936bf54b9356584093491b5f9348193992ed4ba092e545db92b4184b9252388b923bd706921641fa91d6881f91c3320991c12f2491bb1287919eb25091676bc090cd5e1f90c33850909cdcb5908dbbed90468598901e47c78fd3afd88fc44b848facb8c68fa630a38f95943d8f8b3ae18f86134f8f7434a48ef61bbf8e99a8fe8e87e2768e6481688e3f7ac88df001088ddd64518d92058b8d78e2b58d3b18688d1534b68d0173dd8cafea5b8c44f81c8c2394268b55da388b1189a78ad300188a84cfe28a817a51
  | 6, 14 => 0xa0691387a02eab389ffc183a9f33e2789f18a5ac9f13157b9ee4e3179eabf2ca9ea170819e80fd9c9e7a7c519dcd98c69db788b79da0aded9d735b439d59bf379d470d0e9d3752d19d2aedb59d1fdb599ca054e79ca0402d9c60230e9c5047f39c3e8d049befcb299beb76799bd872909bb4ab1b9b5ecd849b4f36229b383dea9aaf928f9a754b229a32da11993121a798dbe55d98bc47b198993a0a987019ed983e05cb982aeafe97f66a9b97e4592c97a16e9c977a212e9757acf19749290297464e129745414397326040972db404971ce01196b4274f96a5ae9c96648c299658d77f960b250a95e579eb95d4f21195c75f9895bfd2c395b461b3959e892d
  | 6, 15 => 0xaa9dcc29aa2cb234a9f9b51ba9e8f282a9c57345a9c1193fa9acbe1da985995fa9462b81a9199bb9a84ee598a8246ec5a81f03bba7e004aca7d4be6ba7b89cd3a7a830d2a7a3a5dba751cf3aa6f4b12fa6d1576fa6850095a67e8619a671209aa6689ba4a6561361a63e9811a625a067a61d7c47a5e818cda5c8de77a580b944a5764ce2a571fdcfa54d59c5a50ec826a4f4cae2a4e4dd69a4ab7790a4a97db2a470ea72a44ef804a42376b1a416bde9a3d3f07da3cd4050a3ae418da373bda2a368e228a3555282a2e1b633a2b11961a27e1e97a27bf3efa26d2f26a26a994aa262a5f5a252f922a20ef659a1ddfb08a1a57486a18718c8a1295e5fa0acd41c
  | 6, 16 => 0xb762f0afb7574dfbb70b8c48b6cf437bb6c68947b6bbcb3fb650885cb61107a9b526a223b4db6cefb47cf039b460eafeb44642d4b3b209c1b34153fdb31a485ab2fbdce1b2eaffebb2e59a62b2b16c8fb27cdb14b26973d3b214bd4eb202e6e6b200f777b1bf0c78b1a046f6b174739db136aad1b12d99ddb0cb377ab092a2e3b05d3702b057725aafd0b456afbb5869af803354af66d688af4e51faaf065395aef128c5aea987a7ae8829a4ae5775e8ae39d6e3adf59f28ade6ed50adc5e35fadb84d63ad88ada9ad6f0c5cad6508b7ad5ce4eead476770ad08769cacf909acabdcb803ab95585aab81bb89ab40601fab10ef43ab00ae4aaaf7872eaabbcf99
  | 6, 17 => 0xc274cb66c2449abac2264bc5c2006321c17e9032c162faa4c15a48a2c150febcc135f476c10e65f5c10578c8c0fb41e9c0f9b988c0baba4dc0b782a9c0b5dda2c026438ac02213c7c0067883c005b32cbfcb36acbfbd2504bfb5baf2bfa6035cbf8e2810bf8267b0bf81ba83bf553e28bf4c0df3bef8e71bbe04fe4bbdff1addbdb6cc26bd430f80bc35b019bc2a7f4ebc1caa3abb511e6dbb35f235bb11bbb4baee2e2ebabe296ebaa4bd8fba431460ba250151ba240f09ba1b872dba0b219bb9ff81bdb9e3b15eb9c147c3b9b4ebf6b9ab3f14b99cf09cb9968efbb97ffbeab8e9772fb8d6d1d6b89417fcb848e91ab81bf9f3b7cbaa7fb7994444b7818fa0
  | 6, 18 => 0xcd1dbd75cce3bc31ccbcee34cc60f992cc6047d2cc59c83acc4d77c2cc27e670cbf87d36cbc0e5bacbb7007dcb802fd3cb5e812dcb370373caef72efcade0208caa75e71ca52abf7ca4256e5ca1ba124c9fda218c9f9e649c9ea7394c9b6acf0c9b4fc10c9a3a346c982ef46c95bf7adc927ba7dc91a9387c8d24f15c878028fc809a253c7d4133bc77c3f2ec757a961c708d75dc6f1c288c6e9368fc6dda90bc6b17487c64c1802c60ca151c5c818f4c5c421c2c59d8c12c5876883c524a216c522e6d0c4d47e82c4d2fd07c4ba6a74c4b76331c470f9d5c469f4bcc459b9f3c3f05251c3db8d77c3cb479dc3bac07ac373c2dbc35acb2ec2c539c5c2779b01
  | 6, 19 => 0xd810abe7d7f9c7bdd7d9ff22d79e5aabd792aaead746bd21d6fb1d0bd6ea68c7d6e8b010d6e1ad6fd6757cced6614fe0d65f3ba7d61998cdd5e24e13d5b9f9add554bd43d4895efdd44fd0e9d4201d1ed401f2c7d3f17aa8d3e42a89d3c7c128d34f4c29d305287ad2c803f1d2ae640ed29e0b04d23e5af5d21d02dad20efaa6d1e8cf7fd1304987d0e43cd8d0c9fa10d0ac19d5d095f729d094d42dd05e7cabd058c2fdd02401b1d00c4490cfa901b3cfa65f92cf966cf8cf6f896bcf26d7c8cf07b5a9ceef2316ceed20aaced50dbace997923ce8c0ac7ce8acc57ce0cd204ce0a7eafcd881d97cd78d5cfcd601754cd4f1762cd4151d2cd3a3115cd344b3a
  | 6, 20 => 0xe1e46545e1a89f74e1a48a4fe18e80b7e15b8382e14a65e5e12fd5ade122397de1190fefe0f83345e0ec248ae0da94aae0c3f1ace0ba53aae01b9efddfdd9d34dfd79f7edfb1fe65df93adeadf8ff24ddf821d39df6f2322df07d568df037471def68b2fdec8b4a6de92b2d7de7e6f3ede772eb3de26334ade17f42ade0676fcddfd5213dd85aa3add4d2e5add39e11cdd2a73ecdd1ffc92dd1db58bdd115851dd028953dce56ee9dce55545dce31cb0dcc3a4f2dca345d9dc6c9a6ddc121738dbea9b31dbd74a58db6987badb4c9308db1c88f3db13ea21dae6fd95dae162e6dabf0a27da7a3d0ada246ceed9a4863bd96e14f8d96b521ad8a2dd14d8734f5e
  | 6, 21 => 0xeb7f1e87eb60e8c7eb2cebe7eaeab69eeab3d615ea9618ceea902df2ea0d902ce9f9ec3ce9e36613e9df7989e9b5a24ce99f47b0e9721450e96583b3e96341a0e962958be8f0223ee8d5e663e8a49d1ee88e5ac4e86de86fe83b2f9ee80490b8e7ad8b01e79d6439e74610f3e73776aae73291f9e6cc2112e6c81730e6a6de37e6a1530fe63d90f3e61fe171e5ca819be5bd3e59e5a26fe6e58743aee57eaf88e567d70be548a2c3e5237dcee4f9f188e4f2c626e4c86da3e4c3a4fae4c15755e490b4b8e46cd8a6e45f9505e3f55fc5e3ee4215e3775584e3561baae330a9abe2ed9f4ee2dbe554e2bfe0fee2a80800e29a5e7de28419c7e26c3903e25e5a1a
  | 6, 22 => 0xf3c4f1d7f39e4788f3801733f371b78ff34cf41af34684fef333b5c6f324e72ef2b1347af21f72fef201fd3ff1e8a254f1c88927f1c55a6bf1c282c9f15c0ec3f155d8dff1536aa5f13d27e6f0b9b7c8f0a68f28f099be39f058a6c1f058a1e5f029e56cf0226133f015dc6bf00baf0eefd72888efbbfc50efbb1891ef9c8fadef97c5cfef4cd18bef3f19bdef3937c0ef20a52def08b4aaeef0d9e3eee3bbe9eec56d5aee858bd8ee7a9e2fee7932cbee6e1e36ee265f58ee1c9916ee154bdbede31b30edde9892edc51454ed8d7cd8ed7a9ed4ed791997ed712c89ed1de3ffecf4901eecf45b97ecc16aaceca0f1a5ec7cda3bec73f58fec73071aebd942f1
  | 6, 23 => 0xfef4b794fee6edc2fedf6b98fedab076febee044feb6640bfeb20607fead6d16fe3b062bfdb7324ffd599fd0fd4970c0fd19c6fefd0880eafcde888afcd0e089fc2b0dabfc0dad32fbff8c58fbe48e5bfb71e088fb03cdaafad63968fa4e230ffa4944cdf9fa532cf9e52b5cf9d2e8e6f99168d0f93e7223f913543ff8dd5c40f8c985fdf8a656a9f85151b8f83e9928f80ac0dff7d0a10cf7b168cdf76bd6d6f7687644f763577ef73ded83f7291439f6c3666cf68d349bf6880871f65ebef9f65e852ef6462c66f6123733f6056820f5f608d2f58854ecf53d8cc4f535d4def517a149f511dca1f4f8afeaf46c8221f4567f68f449afd7f414f67ff40871cb
  | 6, 24 => 0xffff9b07ffe48b48ffe160ebffa89875ff95499cff844679
  | 7, 0 => 0x2429127222c1e954221681752200a8ef21f7589221c6893b205f4d0c204dd3751f7d4f3f1f436d281f16380d1ea802361e69702e1e561c021e2551cb1b2ce8521a79258e19d648321949af151773a9691701e541162a946a1600da76151f25271463a74f1419b80513f52d3d13d00c0b13622b701304795912d2d51112d00b3f11294ff4105d54731058cbbe0fec26080fdbc44b0f837eb50e8cab400debe53a0c74e5bb0c6da9dc0bccc73c0b7072e20b13579c0ae759fb0ae593d50a26f5fd090f691808f6698f07d6cfc00755e2560713412c070d327e0675769906257e5f042f0bce03732ac5031214e201e6216f019d2ee6007e87510046efd5002ac174
  | 7, 1 => 0x466d415d4538f19844e04f8d44ab08dc449057534428d30543e767d2431deb014318489243111aac42b0cbf64298ab7f41fd8d2041cff5134188c1e541690f404119170640b192b83fdbc0b63fae35903f47ba243e4f75373b26db903a490d123845e13f377f2b0437730f053759a6f03742f58d372727c736892dda36233901361f6a7a3523d7dd34868e873467e4ca340a509433c479613333773132d3405c32ab71923161aefe3156eaa430b117c6308596732f96325f2ecf4ee82e71161b2e0794482d4ee8da2d2c60c42c90cafa2c56ab272c5545952b0e128c29d57b0529bbdef92982f0a928b679ec28220329281e720c27b9bfe1264668cd249ff5e0
  | 7, 2 => 0x71e0cf4a712a8d656f92c96d6ec079dc6e245b706da1c3b66d5a53076c371f126be726d86be43cfb6afb079f6ad94e75696d303769676b8f6955366069478eab64d145716410a77f63f4caac62c36fa262c15b69625700df62446dd5612065036029e0ea5e711a685dd68d6a5d129b915cc2a3575cc09c6d5c5b1f095c2e03685b6e43635b4f406c5aa47af95945dbf358c2679458af978457b612d9579c512c5767f31d57661a9f573d8064564c93565606e488548f038753b9c923522a38b651db3928513ae433503dad394f3843994dc3a3e64da683cf4d7085b74cd0e5334c8433894c6898454c67d2ee4c17dab44bb75dea49a52f424975830c472264c6
  | 7, 3 => 0x95d2cc11959813a09546424994c1844993788b2f92b47f70925b8bc49241ef5391cd3e9491c7c61d90eed1d090b3b74b9069c14a8f7434a48f5b40ab8ebe1df08d14c11b8ce78f538c9e72d38c7d293d8c58e9438bf7695e8b6ec7948b1425c9896aa0ac889a1c7687c4cf6d86b042d18687aeb3863508a885d40fba85b08dd785a091e5858d3dba8508766b8215fd6d81f029b780abcf997fd3d7517f95d5887f5dffb97e71ad8b7e5120317e190e847db58a677d1bd78a7cfbddfb7cab4ef27c8480f57c6dced07bec58c87ab5bcec7aa1ce3779db3959799176c179238a6e7891b3b877a09d66778f0ba9764585d575d4341275c4746c73ba35cf7308fdf9
  | 7, 4 => 0xb762f0afb6e4533cb6945b02b6769e81b61170a5b53566ecb3682c48b33def40b2250ec3b1ed5575b1419ff1af59c7e4af223068af19960baec567e3aeadce76ae08a91fae051815ade2fa2face40d3fabe51739aaecc24aaa9dcc29a9e72701a8a88f5da88cdbbea84f12f2a7d24483a6d50d89a6d4f8cfa6850095a5a6b4aca56fde09a45b0436a443a8c7a365da49a2fff895a25fa3a0a22f745fa18c6593a1626ca6a15a2756a15198b3a1451a55a096d74ea05fc2c49ff48b659fd341cf9f9ebb499f5f58909ee863539eb86ca49e973ce39dbf89be9d7cd1db9d5a4f729d0080ee9ce146989befcb29992ad461990f53ed9863010698121cf3964b5a88
  | 7, 5 => 0xe12fd5addde07f51dc66beb4dc4db2cfdc0e4c9adb77fd26db0dc7e6d9f44d75d97bde48d96ae784d8344ba8d6f12a17d6965d35d6950074d62d35d8d5653317d553ec49d503f40fd4876499d30707b7d1e36423d1b0f7d0d1814d14d160a645d0e62d29d0acc847cf291408cf093724ceef2316ce6c23d6ce02d0e8cd3587facba2ea2ccb3a316acaea9644ca5afc2cca575ac7ca3a6bcec9ea7394c9b67325c522e6d0c4fad20fc4821a33c459b9f3c41b66cbc33ee7e2c31e2fd1c276e94ec0a4267ec0662372c0049087bd299b96bce62531bc35b019baa807cfba91efa4ba8c2afcb9f51aadb9bba6c6b9ac9224b8e659bdb8ac05aeb7e418d8b799c159
  | 7, 6 => 0xffbd0d8eff2d688cfed8b612fe8b380afb43d8d8fb3be1aef9818a2df97e1a4bf973d25ff93d6d4cf93a33a8f8f703f0f85151b8f8267fbaf80397ccf7f9ccf6f7af5776f7914169f75132b1f72948c0f57fc3a3f414322bf3dbecc8f3d9f264f16c2f4cf01d1233efd72888efbbfc50eefb8f7eeee94432eea19148ee994bf8ee3af611ee22fab7ed2257f0ebdd5816eb723650ea15b027e9a3dbc4e8df144be884c7c5e781e6fce5fc240ae5514195e4b9276fe489b698e4063d6fe3d93edde3828b93e20eb7c4e1ae80efe18e80b7
  | 8, 0 => 0xe39fa026e269044ad5d7a2cec3e14ac6b98e8086b41bdfa3aacb8ff0a78f0814974979bd8fd54a8762f72036569c8b90564c93562c35619121a8620b1f16380d1e29e5df0ab33ff3090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x90
  | 4, 0 => 0x11c39010e5c48e1ca40728f
  | 5, 0 => 0x1f35891291cc7a4e7347aa8cb2590828da097b0ad0505668a47a033c1b6300d59cd0d66506b8c9e6c28c2da70e7a9a91cde8b88438c973c280435430fc4e481f09cacf9070789ec6
  | 5, 1 => 0x1e87a0239059c43d16299acca85143225a676d8050e1d3ac193ade694204806278109a2b8f814aa00079b6480a6b0301c2b2687da8058803cec390d984ab190298cd8081c8f98e78
  | 5, 2 => 0x5369ee6c3b8e01cc46a804c8c6678240086850325c01258e40a3e944747a753c179fa201f0b1048537408bd120e1e04e0f1c8b11c8f01328a60e25800ee34049d4388e33cc406c3
  | 5, 3 => 0x3614e5e0199031505e8c9483a71079343cfc7f07802d8160f180630544d881b2903a4b11388a8d82102a143e391ab5d8c2e1f9762ae22ec6058621fb30aa1b2f11c14017d0741a54
  | 5, 4 => 0x489791e00078721e86708010a532e365b4076f0a0a273148b188722407dfe0e90a14a4061c196180600466400a2642478cd010f9a3046d98a5933804d1500c6dc4a340e2f3164063
  | 5, 5 => 0x1499ce20b0d8b068de2e8e5945e1f0ac00d2932a1b7172797188c7158862873950083c1c0483504893c8d02f23258f83c3430b38011105134026c14024505d0130c9e27258f4b8c9
  | 5, 6 => 0x160d48e5c00a3c7c3f0f01648cb8d3ce385e1c9847ccc02cc0000d15954532b970a636741e3008e0496c1c425d29b30a73533c58186b060f1c6d82ab90188236a1455036b14ce61d
  | 5, 7 => 0xf03192fb470304800000e4cc4f3382401106c0025ed80e0a0cc20392a8ba6a913880a216ec58ba0b3a97440b70e12d54dd1e1a61a5d600d4000539429da507c1461330398f9ae4b
  | 5, 8 => 0x36c90008cb703ed80601ce635338141c057236c4e0b69cb0d68f
  | 6, 0 => 0x742083a341b978065219b946a2a561d9800d02180003e2a24556211b9b488280281c02d214070487c2c1780603023d024621a0a5941e6380c42c752169885760010b4a32e8040a03
  | 6, 1 => 0x596c94256ab907ce83f3100285080bc003e2f1b43204532e83a8d5d9f83828050dc740b341ccbc0749a19e4290088016940037518286e904025a0d0a4383e0192514c41c0781c07
  | 6, 2 => 0x8d50e080b8100a2c77010bc24498295ab71587404ca029981e041e0018866469998812020142c00758d0f6006d0a1660b1c0d1a482353a01800001a99ada4199408072f004f4db
  | 6, 3 => 0x2c1c14a04028f43a0407b5d9a0a0001414800c83c0e1722a7cf047720456a0b0000504866d02804001e800505e00a15808f00098bce83b0106a21428145c0a02235aa1507858143e
  | 6, 4 => 0x3e004e08810890382a0080422121d0f9b8d3002149a0c3f8780e0745008089a1a0015800428a0020c2e038160523844580c079203c0102130082800138560a39a4852b1059998e0e
  | 6, 5 => 0x160707ab8398ece6773db1c520505010543d03b340618148a4da8e3791c541e058108e071630000170034850c1052083c0018878508d058080200622157e07020380a300994c1eb8
  | 6, 6 => 0x740f4e20c489e12c11448fd6e1d141bd800402a3dba270019c080707004080b6231c420407014003500078026407000407c0395dd4016680490d711a282634220052404410d4bc0c
  | 6, 7 => 0x578005c1e4882d164302001d00c108007a3e06209c882008f81e4701219bc53398f8266d00028bc24010500800141b8b4042f2f000ad0280cc807429dc080f1e0f45200023287c00
  | 6, 8 => 0x4a9cc3a1d1216c14e82f188d640058901c040e8843c0c63ac80e850028938281181104e9338d4f802600700282468b4423c18b4ce62835838e28862028ba5a10a19d6073d2b05020
  | 6, 9 => 0x40b2838c52db9452820b879d00b62214e2cd1607d0203140047a0a72220fc0e43208e652000d02e051c82ce60529000089405884900f7601058040eb91b48a0b081c20d1f8b91402
  | 6, 10 => 0x722c0161d05a08021e2601808012f1603c020102d8073088196ab760084485d05b28ee02298f83c7715ad83e21150f11c0001bad1c460b81c1602762080217420adae051c2a4c47b
  | 6, 11 => 0x1de0312c0894ac41e81024c7140f114416021400480e0081800098501edd01ad9b03c72019aa021a208f6004a0c824a11e3cc563501000580b7288510970e808140e02001e024
  | 6, 12 => 0x74800b8d36d8108e8c02a310a0f008accc5e1eaf81c2b36a6d8800050083e3e378e15cd86939c1e6a00811583c03830423d433c8e60101141625d0b0094c6d1e1dd8e12063ac7a83
  | 6, 13 => 0xf294c404058f4087d05234387b2f88d6c3c009b43c021133400236b9cc7a0e0e0d03a040205180020238848c2108483af4053940e001623580040331008b115254021c2e24818a8
  | 6, 14 => 0x631008c403a34001c0f0a50c4201ad8421c15838f0236014994521c2640a1e0117890013e010165102004008e0316402040e83cfad71500d14c04118878284904d2a8606178c45d
  | 6, 15 => 0x773280a3c1b879681c15000021c5a1b4785e0ead41c93101e5bca621805d401008119a7375a45c82f0e2080856700843ae4078a9040409084021c0f3043a011f2690a070e0040203
  | 6, 16 => 0x80a4085a0507002380e8040a1b01809ca023c21440821e0105805060a408cd63a250c8f55a09c803358d03c35120f566c74501cc20010ab9c80c66804683e2925d5e001015c3a9e
  | 6, 17 => 0x18440004008f5aede15084b802409b40a0a36884bc5c1ea20b807430a0f458010f806400121596011e0d10a7806015c82e0624d0c1c021d1bc290ba10183e601cc3c1d44030022a
  | 6, 18 => 0x6b99c7ae42f014e6404120c7c0e02218da381a9ac0402758b0e8d55a828023d1c2c4160c5b390a6210235d9a12603687a1e018000e377683000501421008b954b10088d65028460a
  | 6, 19 => 0x63811560142a0c18ca1f0d45671100703801748a00a96008383a7b58839000b63ad8321d00004783e000d43a1e02a007a35059a408d7768d90a4747214041c02341b42900010583e
  | 6, 20 => 0x1282cd4f302801b8010297878e9768843a8572230ee010e209cc381f03c0eca3881976000e9b4a6064719c8e0b62078e003442b97a7f02a19843e3682850006f9cd520f3f875ba00
  | 6, 21 => 0x22042ea1e3346c0519214da1e43074003c008011e071635c004300010160f1480050855eb091a0707038bc660580854a70a0745288071b408042c801a41d35011141307814161e
  | 6, 22 => 0x11aa80a1d060090a00038a8006e01a280a912d8741cc40187808c40b8756a6777bd0de031e9a8f4001a0287804030104c030c0141801699f980c135824320c068003a034a920e628
  | 6, 23 => 0x1800540a022d03c345a814003420298f4dc1abac52d7070047c1e1483c0c5e6f979825e1c215403b65214168606018062e000005000020a0ae1c061b5e22856a181eeb060713002
  | 6, 24 => 0x4400a8e629
  | 7, 0 => 0xe044500b020a0042f0205010241090458210b884060a130287035108f01e01001200a35220b00a16078ec8204128642848108740212010c842011780050280388442030203c2804
  | 7, 1 => 0x10b02c030b00042020781042370c8900625128001e350301c0824208700c03119100804108480401018bc0c411d85804070182c0635010484248108980407011041e0f1d0848244
  | 7, 2 => 0x1e00c0604078041e23118084229220d43a04000506a290310404411780c2e3a1d010020a020d46a3d078b022021a844422d109040e04078649029190100c140303c140a0a0d44229
  | 7, 3 => 0xc8c838231a81c64350888428020781c500405874421d190b048042081070040583c02350785c6a260e008063511084421901920081d018f41e0f190003a03178ec0e35018bc5035
  | 7, 4 => 0x8070380f1e05008370b084880f0a0d44625039106a240a0e0080f0a1045e19240f07800178c808380786400322402c6a35078dc421d2080c6402108ec580f021040c020c8489044
  | 7, 5 => 0x20a032441481008041183c1e14000846a041b8dc52030c8f4503a240645e041b0c86a3207870042c1d070382f0204416040c8849004190bc882f1a81028441a828080a148283804
  | 7, 6 => 0x1601c1604078e05035178085e19020005e48148742e05190b04a26038840c2119028580a018645003179106a44220f4082c0a01016070a1108206
  | 8, 0 => 0x1c0e070101c0e070380c0e070100806020401c0e03
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_270 roots_270 5 s ws hint
  | 1 => checkCutEntry dom_469 roots_469 5 s ws hint
  | 2 => checkCutEntry dom_529 roots_529 7 s ws hint
  | 3 => checkCutEntry dom_601 roots_601 7 s ws hint
  | 4 => checkCutEntry dom_629 roots_629 6 s ws hint
  | 5 => checkCutEntry dom_651 roots_651 5 s ws hint
  | 6 => checkCutEntry dom_660 roots_660 7 s ws hint
  | 7 => checkCutEntry dom_671 roots_671 8 s ws hint
  | 8 => checkCutEntry dom_679 roots_679 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_680 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_270 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_469 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_529 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_601 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_629 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_651 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_660 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_671 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_679 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_680 goalM u ys) : RunD dom_680 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_680 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 129 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 129 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 340 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 340 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split (range_split z6_168 z6_192) (range_split z6_216 z6_240)) (range_split (range_split z6_264 z6_288) (range_split z6_312 z6_336))))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 131 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 131 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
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
def RootG (s : Nat) := ((roots_680.map (· &&& dom_680)).sublists.all
  (rootCheck dom_680 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_680 roots_680 goal_680 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_680

theorem low_680 : Lower dom_680 roots_680 goal_680 10 := S_680.noCircuit

def dom_681 : Nat := 0xffffffffffffffff
def goal_681 : Nat := 0xdd5fdd5fdd539913
def roots_681 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_681 : Lower dom_681 roots_681 goal_681 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_680

def target (x : Fin 6 → Bool) : Bool := (15951711808974461203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_681.testBit r.val = true →
    roots_681.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_681.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_681, Avail mask256 roots_681 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_681 hfan 0 roots_681 roots_681 rfl hsup0
  set out := (execN C.gates roots_681).getD C.output 0
  have hout : out &&& dom_681 = goal_681 &&& dom_681 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_681.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_681 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_681 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_681).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_681)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_681).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_681 &&& mask256 = dom_681 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_681 = goal_681 &&& dom_681 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_681, hd63, hout]
  have hncT : ¬ IsConst dom_681 goal_681 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_681 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_681 roots_681 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_681, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_681 roots_681 0 roots_681 from rfl) hwsD
  have hL := low_681 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126761__k11_aux

theorem PEqualNP.Outside.V_meta_126761__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15951711808974461203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15951711808974461203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126761__k11_aux.upper, PEqualNP.Outside.V_meta_126761__k11_aux.lower⟩
