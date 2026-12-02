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
namespace PEqualNP.Outside.V_meta_126772__k11_aux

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

def dom_28 : Nat := 0x400040004000400
def goal_28 : Nat := 0x40004000000
def roots_28 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_28
def pairsG : List (Nat × Nat) := [(10, 42), (10, 26), (58, 42), (58, 26)]
def r1sG : List Nat := [0xa, 0xa, 0x3a, 0x3a]
def r2sG : List Nat := [0x2a, 0x1a, 0x2a, 0x1a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd4211dc86ac23ce1275d20ec
  | 3, 0 => 0x717efea86ac23ce1275d20ec
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80008000000000100000001000000000020000000200000000004000400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_28 == dom_28) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_28.map (· &&& dom_28)).sublists.all
  (rootCheck dom_28 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_28 roots_28 goal_28 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

def dom_29 : Nat := 0x404040404040404
def goal_29 : Nat := 0x40004040000
def roots_29 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 34, 42)] (by decide +kernel) (by decide +kernel) low_28

def dom_34 : Nat := 0x4444444444444444
def goal_34 : Nat := 0x4000440044440000
def roots_34 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_34 : Lower dom_34 roots_34 goal_34 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 58, 62)] (by decide +kernel) (by decide +kernel) low_29

def dom_44 : Nat := 0x4040404040404040
def goal_44 : Nat := 0x4000400040400000
def roots_44 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_44
def pairsG : List (Nat × Nat) := [(14, 30), (54, 62), (6, 22), (14, 46), (38, 46), (54, 22), (6, 30), (38, 62), (14, 62), (6, 46), (54, 30), (14, 22), (38, 22), (54, 46), (6, 62), (38, 30)]
def r1sG : List Nat := [0xe, 0x36, 0x6, 0xe, 0x26, 0x36, 0x6, 0x26, 0xe, 0x6, 0x36, 0xe, 0x26, 0x36, 0x6, 0x26]
def r2sG : List Nat := [0x1e, 0x3e, 0x16, 0x2e, 0x2e, 0x16, 0x1e, 0x3e, 0x3e, 0x2e, 0x1e, 0x16, 0x16, 0x2e, 0x3e, 0x1e]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636161616]
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfc9dfd32b538291
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000101000001010000020002000200020000040004000400040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb4b224220909f6f6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x639adde7e7db1824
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_44.map (· &&& dom_44)).sublists.all
  (rootCheck dom_44 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_44 roots_44 goal_44 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

def dom_49 : Nat := 0x4400440044004400
def goal_49 : Nat := 0x4000440044000000
def roots_49 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_49 : Lower dom_49 roots_49 goal_49 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4000400040004000, 58, 62)] (by decide +kernel) (by decide +kernel) low_28

def dom_61 : Nat := 0x4444444444444444
def goal_61 : Nat := 0x4000440044440000
def roots_61 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_61
def pairsG : List (Nat × Nat) := [(14, 30), (2, 18), (34, 42), (54, 62), (6, 22), (10, 42), (14, 46), (38, 46), (58, 62), (10, 26), (50, 18), (58, 42), (54, 22), (58, 26), (10, 46), (6, 30), (34, 46), (38, 62), (2, 42), (14, 62), (6, 46), (10, 30), (50, 62), (2, 22), (2, 26), (34, 18), (54, 30), (10, 18), (58, 46), (14, 22), (50, 42), (14, 26), (38, 22), (58, 30), (54, 46), (6, 18), (38, 42), (50, 26), (14, 42), (50, 22), (58, 18), (54, 18), (2, 46), (6, 62), (2, 30), (34, 62), (10, 62), (50, 46), (38, 30), (6, 26), (50, 30), (10, 22), (34, 26), (6, 42), (34, 22), (54, 26), (38, 18), (14, 18), (54, 42), (58, 22), (2, 62), (34, 30), (38, 26)]
def r1sG : List Nat := [0xe, 0x2, 0x22, 0x36, 0x6, 0xa, 0xe, 0x26, 0x3a, 0xa, 0x32, 0x3a, 0x36, 0x3a, 0xa, 0x6, 0x22, 0x26, 0x2, 0xe, 0x6, 0xa, 0x32, 0x2, 0x2, 0x22, 0x36, 0xa, 0x3a, 0xe, 0x32, 0xe, 0x26, 0x3a, 0x36, 0x6, 0x26, 0x32, 0xe, 0x32, 0x3a, 0x36, 0x2, 0x6, 0x2, 0x22, 0xa, 0x32, 0x26, 0x6, 0x32, 0xa, 0x22, 0x6, 0x22, 0x36, 0x26, 0xe, 0x36, 0x3a, 0x2, 0x22, 0x26]
def r2sG : List Nat := [0x1e, 0x12, 0x2a, 0x3e, 0x16, 0x2a, 0x2e, 0x2e, 0x3e, 0x1a, 0x12, 0x2a, 0x16, 0x1a, 0x2e, 0x1e, 0x2e, 0x3e, 0x2a, 0x3e, 0x2e, 0x1e, 0x3e, 0x16, 0x1a, 0x12, 0x1e, 0x12, 0x2e, 0x16, 0x2a, 0x1a, 0x16, 0x1e, 0x2e, 0x12, 0x2a, 0x1a, 0x2a, 0x16, 0x12, 0x12, 0x2e, 0x3e, 0x1e, 0x3e, 0x3e, 0x2e, 0x1e, 0x1a, 0x1e, 0x16, 0x1a, 0x2a, 0x16, 0x1a, 0x12, 0x12, 0x2a, 0x16, 0x3e, 0x1e, 0x1a]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x323232121212, 0x363636121212, 0x3a3a3a121212]
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 3
  | 4 => 32
  | 5 => 20
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca83fd729194b3c83d2116fd
  | 4, 0 => 0xf9e27617f87e75f1ed07ad2ce2d09d00deb2416ed8554343d2cb86a5c8ddabf7c67ca434bf2ac080bcb46e88b5d32ae6aeb106bca9ec701da68f272c9d9d8dac9b97045f980046bf8f4821ee87c1e7567db010a47be709ec6f2130376373ea1d5797ceae572507ac4896273f412f545533362b8827bf62c3237adf30013459cb
  | 5, 0 => 0xf7618d59eeaba97feb873687dc5b9c8fd9ae9778d2a4dd10c4fc2d8fbca9d7c2b0cf80f0a4332d03a27a1532a1a3e6f896935a698a4477f871e411bc6a56faf05bc81a8329635f1614664d0f0d5c92a7
  | 6, 0 => 0xd82e20d39d766b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x5eca3b45a2405d813
  | 4, 0 => 0x5ec81a02d3301017b45097b4da2505e670a02f6935017998280bd8e3405a6e0202f689d017b44c80bda49405ab16a026d081016a24080b45a04
  | 4, 1 => 0x5ecd2202d58a5013484080bd964405a680202f168501648c080bda25405a290202f64910179bc280bcd014062f33a02e918501699c080bc5214
  | 5, 0 => 0x5a690262f69a5417b45a97b4d20505e690a5ed3825417b4d097b4d21505ec91a02f68a52f69c52a0bda67405ed3325ed59b54169b4098bda6d5
  | 5, 1 => 0xbda6d02ded59a54179b4297b4da15
  | 6, 0 => 0xbda6d4bda694
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808088888080888901010101111111120202020202020204000440040004400800080008000800011100110111001102020202020202020404040400000000080800000808000010001000100010002000200000000000044004444444444008800880088008800011111111111100002222000022220000000044444444
  | 1 => 0x4444444444440000888888880000000111100001111000022220000000000004400440044444444880088008800880110011001100000022002200000000004400000044000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xeff6fcbb5f7fa5ff5ead7976b6fb4bee3d1852ed20d486c82084040a82842610400008140100083f7defefd5f5ef679c2e7ad12df2b7932854a1a252412d0410090344a0805a00202104086081ac8040000810800148077fffefdefffd6ffebef7d7a8faf293dcdedf166aeff0bdf9bdbe2cd5dfe17b922a5c48a9bcc273
  | 1 => 0x6dd5a3b756433d8cdbab476eac867b1832120e995100f42064241d32a201e841a2a5d4ab9bceb73141082857050d6c2200004084000a4004000081080014800800010210002900
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x78dbf9aee9ffb3fbef7ffebeffefdf6dc26fe439a7de8ecb425fc56547fc9ed600bf80c28f783932f680ea6ae00d84a3d901bc6582171304200050400408248724065116004c0512c801c30410a8902100028200204126bdf13abafa0b6131690071255002825bffe5ffffed7fbdc210422a280aa4726bdf13abafa0b613
  | 1 => 0x7fffffffffffffff2841d8a8a0be93d9ef7deeaebfaadc6c8003400002500847fffffffffffffffe96ff8edaaffd7dbd2dff1db55ffafb4a10762a282fa4f670977822856aa309
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x982023840450818a10114200204003081861010c2000840c1080821000000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 25 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 0 = true)
def wireS (i : Nat) := if i < 25 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 25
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
  | 4 => 44
  | 5 => 40
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff3bc7e8fd5473f8f6ebc155eb873687e902213be742b2f4e4a425b4e392aba1dc0f9f3bd9ae9778d82e20d3d4755d70d14b1000ce39724cc4fc2d8fc2771843c22c01ddbd049f5cba54445cb73a9eeeb0cf80f0ae0561eba95b58d4a83d4cd2a78a790ea074ddde9d766b3c980fedc78a4477f87eab628675de2d045e3294c75820598e54e509b04e870efa4085d0b9386642d42f20d33121fa688b1b5fa27214664d0f124ee2be11e137c30d833c3c
  | 5, 0 => 0xf92078cdf568fb76f267ec44ead0e512e7186d36e16b6590deeae29adddb2879ddbca1c3d82e20d3d5a90b87d14b1000c7d90983c772b70fc72b0892c6e45cd5c4563df9c137552fc11c47bcbb6f4016ba3936e9ba354bf9b8eaa9c4ac9bc753a1d8d0ad9d766b3c88112d8f848140587e32f42d6b524cd2688423fb6408aa5252bc28aa4c5e26163dcf45a919c2e47f1874575a0ff3404601e2be2901627e43
  | 6, 0 => 0xba354bf90ff34046
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xab7c76902b178afa23427a2ab05aa70da6b62232e0bd
  | 5, 0 => 0x3003061033060000030333000600000033033
  | 6, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_34 roots_34 6 s ws hint
  | 2 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 3 => checkCutEntry dom_49 roots_49 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 0 = true)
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
def RootG (s : Nat) := ((roots_61.map (· &&& dom_61)).sublists.all
  (rootCheck dom_61 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_61 roots_61 goal_61 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x5111550055550000
def roots_62 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 48, 50)] (by decide +kernel) (by decide +kernel) low_61

def dom_65 : Nat := 0x505050505050505
def goal_65 : Nat := 0x101050005050000
def roots_65 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_65 : Lower dom_65 roots_65 goal_65 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 48, 50)] (by decide +kernel) (by decide +kernel) low_29

def dom_88 : Nat := 0x505050500000000
def goal_88 : Nat := 0x101050000000000
def roots_88 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_88
def pairsG : List (Nat × Nat) := [(32, 40), (34, 42), (32, 48), (58, 42), (58, 56), (50, 48), (32, 56), (32, 42), (50, 42), (50, 56), (34, 48), (34, 40), (58, 48), (58, 40), (34, 56), (50, 40)]
def r1sG : List Nat := [0x20, 0x22, 0x20, 0x3a, 0x3a, 0x32, 0x20, 0x20, 0x32, 0x32, 0x22, 0x22, 0x3a, 0x3a, 0x22, 0x32]
def r2sG : List Nat := [0x28, 0x2a, 0x30, 0x2a, 0x38, 0x30, 0x38, 0x2a, 0x2a, 0x38, 0x30, 0x28, 0x30, 0x28, 0x38, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a282828, 0x3a3a3a2a2a2a, 0x323232303030]
def goalM : Nat := goal_88 &&& dom_88
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x825c4635406823ea
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000000140014000000000202020200000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb3383018ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5674ebdb018afe75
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_88 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_88 goalM u ys) : RunD dom_88 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_88 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_88.map (· &&& dom_88)).sublists.all
  (rootCheck dom_88 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_88 roots_88 goal_88 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_88

theorem low_88 : Lower dom_88 roots_88 goal_88 4 := S_88.noCircuit

def dom_133 : Nat := 0x5555555500000000
def goal_133 : Nat := 0x5111550000000000
def roots_133 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_133 : Lower dom_133 roots_133 goal_133 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000, 58, 62)] (by decide +kernel) (by decide +kernel) low_88

def dom_134 : Nat := 0x5555555500000000
def goal_134 : Nat := 0x5111550000000000
def roots_134 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_134
def pairsG : List (Nat × Nat) := [(32, 40), (34, 42), (54, 62), (32, 48), (36, 44), (38, 46), (36, 52), (58, 62), (54, 52), (58, 42), (58, 56), (50, 48), (36, 60), (34, 46), (32, 44), (38, 62), (36, 46), (32, 52), (32, 56), (32, 42), (50, 62), (38, 52), (58, 46), (50, 42), (38, 44), (58, 60), (50, 56), (50, 52), (34, 48), (36, 40), (54, 46), (38, 42), (54, 60), (36, 48), (34, 40), (54, 48), (58, 48), (58, 40), (36, 62), (32, 60), (34, 62), (32, 46), (36, 42), (36, 56), (50, 46), (50, 60), (34, 56), (34, 52), (38, 60), (34, 44), (38, 48), (54, 44), (38, 40), (58, 52), (58, 44), (54, 42), (50, 40), (54, 56), (32, 62), (34, 60), (50, 44), (38, 56), (54, 40)]
def r1sG : List Nat := [0x20, 0x22, 0x36, 0x20, 0x24, 0x26, 0x24, 0x3a, 0x36, 0x3a, 0x3a, 0x32, 0x24, 0x22, 0x20, 0x26, 0x24, 0x20, 0x20, 0x20, 0x32, 0x26, 0x3a, 0x32, 0x26, 0x3a, 0x32, 0x32, 0x22, 0x24, 0x36, 0x26, 0x36, 0x24, 0x22, 0x36, 0x3a, 0x3a, 0x24, 0x20, 0x22, 0x20, 0x24, 0x24, 0x32, 0x32, 0x22, 0x22, 0x26, 0x22, 0x26, 0x36, 0x26, 0x3a, 0x3a, 0x36, 0x32, 0x36, 0x20, 0x22, 0x32, 0x26, 0x36]
def r2sG : List Nat := [0x28, 0x2a, 0x3e, 0x30, 0x2c, 0x2e, 0x34, 0x3e, 0x34, 0x2a, 0x38, 0x30, 0x3c, 0x2e, 0x2c, 0x3e, 0x2e, 0x34, 0x38, 0x2a, 0x3e, 0x34, 0x2e, 0x2a, 0x2c, 0x3c, 0x38, 0x34, 0x30, 0x28, 0x2e, 0x2a, 0x3c, 0x30, 0x28, 0x30, 0x30, 0x28, 0x3e, 0x3c, 0x3e, 0x2e, 0x2a, 0x38, 0x2e, 0x3c, 0x38, 0x34, 0x3c, 0x2c, 0x30, 0x2c, 0x28, 0x34, 0x2c, 0x2a, 0x28, 0x38, 0x3e, 0x3c, 0x2c, 0x38, 0x28]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x3a3a3a282828, 0x3a3a3a2a2a2a, 0x323232303030]
def goalM : Nat := goal_134 &&& dom_134
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4b81d61a
  | 4, 0 => 0xeb17399ee04eaea78ffa1bd58fb938b13ef7d626
  | 5, 0 => 0x217f3ab8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x98634
  | 4, 0 => 0x9872496514986249864486504
  | 5, 0 => 0x98654
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aaa8000000000005500550000000000a2a2a2a200000001414141400000000222222220000000044440000000000002222aaaa00000000444444440000000002a802a800000000000555500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x29f4181ca76807c20060003002400680cd3a1d97c25fa2fb8a74312f848645d3dfff89eeff857d353e830394ed00f84582f9f8d625fe0f610003b08803d4167fcfffe7fedffcbfac17cfc6b12ff07b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1712f4ed8f1b4ee67fdb7fe5e7ddf6b7fefff7fefeeffbfa71aecf052dcfc7d02400ba0606cd1530400014000108084f7fffd7fffdefef7edffa2fcfc997564012400d0c1104a451da1624e1c96233
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 10 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 0 = true)
def wireS (i : Nat) := if i < 10 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 10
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe4d9c2b1b956737868e056bb217f3ab80ff5670f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_88 roots_88 4 s ws hint
  | 1 => checkCutEntry dom_133 roots_133 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_134 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_134 goalM u ys) : RunD dom_134 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_134 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
def RootG (s : Nat) := ((roots_134.map (· &&& dom_134)).sublists.all
  (rootCheck dom_134 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_134 roots_134 goal_134 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_134

theorem low_134 : Lower dom_134 roots_134 goal_134 6 := S_134.noCircuit

def dom_194 : Nat := 0x8080808080808080
def goal_194 : Nat := 0x8000800080800000
def roots_194 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_194
def pairsG : List (Nat × Nat) := [(15, 31), (15, 47), (55, 63), (7, 23), (39, 47), (55, 23), (7, 31), (7, 47), (39, 63), (15, 63), (55, 31), (39, 23), (15, 23), (55, 47), (7, 63), (39, 31)]
def r1sG : List Nat := [0xf, 0xf, 0x37, 0x7, 0x27, 0x37, 0x7, 0x7, 0x27, 0xf, 0x37, 0x27, 0xf, 0x37, 0x7, 0x27]
def r2sG : List Nat := [0x1f, 0x2f, 0x3f, 0x17, 0x2f, 0x17, 0x1f, 0x2f, 0x3f, 0x3f, 0x1f, 0x17, 0x17, 0x2f, 0x3f, 0x1f]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x373737171717]
def goalM : Nat := goal_194 &&& dom_194
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7dcfdd2373975104
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000000808000008080000080008000800080000080008000800080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xad3424241203edfc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6396df6de7d71828
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_194 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_194 goalM u ys) : RunD dom_194 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_194 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_194.map (· &&& dom_194)).sublists.all
  (rootCheck dom_194 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_194 roots_194 goal_194 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_194

theorem low_194 : Lower dom_194 roots_194 goal_194 4 := S_194.noCircuit

def dom_205 : Nat := 0x88008800880088
def goal_205 : Nat := 0x880008
def roots_205 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_205
def pairsG : List (Nat × Nat) := [(7, 23), (51, 19), (7, 3), (35, 3), (55, 23), (35, 19), (51, 23), (39, 23), (7, 19), (39, 3), (51, 3), (55, 19), (35, 23), (39, 19), (55, 3)]
def r1sG : List Nat := [0x7, 0x33, 0x7, 0x23, 0x37, 0x23, 0x33, 0x27, 0x7, 0x27, 0x33, 0x37, 0x23, 0x27, 0x37]
def r2sG : List Nat := [0x17, 0x13, 0x3, 0x3, 0x17, 0x13, 0x17, 0x17, 0x13, 0x3, 0x3, 0x13, 0x17, 0x13, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x70707030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_205 &&& dom_205
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10becfb5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880088000000008800000088000080008000800080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fbea6296b95
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1cf990d1
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_205 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_205 goalM u ys) : RunD dom_205 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_205 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_205.map (· &&& dom_205)).sublists.all
  (rootCheck dom_205 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_205 roots_205 goal_205 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_205

theorem low_205 : Lower dom_205 roots_205 goal_205 4 := S_205.noCircuit

def dom_211 : Nat := 0x880000008800
def goal_211 : Nat := 0x800000000800
def roots_211 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_211
def pairsG : List (Nat × Nat) := [(43, 47), (15, 47), (43, 11), (15, 11)]
def r1sG : List Nat := [0x2b, 0xf, 0x2b, 0xf]
def r2sG : List Nat := [0x2f, 0x2f, 0xb, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x2b2b2b0b0b0b]
def goalM : Nat := goal_211 &&& dom_211
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x94467d284cf52e17181b5783
  | 3, 0 => 0xdc4dbd3b4cf52e17181b5783
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000000000800000008000080000000800000000008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_211 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_211 == dom_211) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_211 goalM u ys) : RunD dom_211 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_211 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_212 : Nat := 0x8800880088008800
def goal_212 : Nat := 0x8000800088000800
def roots_212 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_212 : Lower dom_212 roots_212 goal_212 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800000088000000, 15, 31)] (by decide +kernel) (by decide +kernel) low_211

def dom_217 : Nat := 0x8888888888888888
def goal_217 : Nat := 0x8000800088880808
def roots_217 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_217 : Lower dom_217 roots_217 goal_217 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 39, 47)] (by decide +kernel) (by decide +kernel) low_212

def dom_221 : Nat := 0x888800008888
def goal_221 : Nat := 0x800000000808
def roots_221 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_221 : Lower dom_221 roots_221 goal_221 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880000008800, 39, 47)] (by decide +kernel) (by decide +kernel) low_211

def dom_231 : Nat := 0x8888888888888888
def goal_231 : Nat := 0x8000800088880808
def roots_231 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_231
def pairsG : List (Nat × Nat) := [(59, 63), (15, 31), (43, 47), (15, 47), (55, 63), (7, 23), (39, 47), (51, 19), (59, 27), (43, 11), (7, 3), (35, 3), (15, 11), (55, 23), (51, 63), (43, 63), (7, 31), (35, 47), (7, 47), (39, 63), (15, 63), (35, 19), (51, 27), (51, 23), (43, 27), (35, 11), (55, 31), (59, 47), (39, 23), (7, 11), (59, 31), (15, 23), (15, 27), (55, 47), (7, 19), (39, 3), (59, 19), (59, 11), (15, 3), (51, 3), (55, 19), (43, 3), (35, 63), (7, 63), (35, 23), (35, 27), (51, 47), (39, 31), (51, 31), (43, 31), (7, 27), (43, 19), (59, 23), (51, 11), (39, 19), (55, 27), (39, 11), (15, 19), (55, 3), (59, 3), (35, 31), (43, 23), (39, 27), (55, 11)]
def r1sG : List Nat := [0x3b, 0xf, 0x2b, 0xf, 0x37, 0x7, 0x27, 0x33, 0x3b, 0x2b, 0x7, 0x23, 0xf, 0x37, 0x33, 0x2b, 0x7, 0x23, 0x7, 0x27, 0xf, 0x23, 0x33, 0x33, 0x2b, 0x23, 0x37, 0x3b, 0x27, 0x7, 0x3b, 0xf, 0xf, 0x37, 0x7, 0x27, 0x3b, 0x3b, 0xf, 0x33, 0x37, 0x2b, 0x23, 0x7, 0x23, 0x23, 0x33, 0x27, 0x33, 0x2b, 0x7, 0x2b, 0x3b, 0x33, 0x27, 0x37, 0x27, 0xf, 0x37, 0x3b, 0x23, 0x2b, 0x27, 0x37]
def r2sG : List Nat := [0x3f, 0x1f, 0x2f, 0x2f, 0x3f, 0x17, 0x2f, 0x13, 0x1b, 0xb, 0x3, 0x3, 0xb, 0x17, 0x3f, 0x3f, 0x1f, 0x2f, 0x2f, 0x3f, 0x3f, 0x13, 0x1b, 0x17, 0x1b, 0xb, 0x1f, 0x2f, 0x17, 0xb, 0x1f, 0x17, 0x1b, 0x2f, 0x13, 0x3, 0x13, 0xb, 0x3, 0x3, 0x13, 0x3, 0x3f, 0x3f, 0x17, 0x1b, 0x2f, 0x1f, 0x1f, 0x1f, 0x1b, 0x13, 0x17, 0xb, 0x13, 0x1b, 0xb, 0x13, 0x3, 0x3, 0x1f, 0x17, 0x1b, 0xb]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x232323030303]
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 3 => 2
  | 4 => 40
  | 5 => 19
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa1fb61c617cfd7b2
  | 4, 0 => 0xffc5799ef9d5a559ec0e3924ebf55747db3aea40bdac3329bb391484b8f2e1ebb7bc5ee4b767aa59b0aef7aaaae4a0d5a881325fa2b522efa2915e1a9c46133796563ef2942e5e4291caefcc909fba838c39ac0a8c33020a8bdb1b8780cf94f874d0f6107311036c6dfed6c7673195cb6141c1866141ae4e5a01f8c543b30a6f2f689ec417d69aa40e2786fc06d66c3e05d44441030cf0540228e814010b14e2
  | 5, 0 => 0xc9d85f84c00fa19fbdac3329bbc35a53b7bc5ee4b1ad94419312d9288d2304e370e6aae870add5156f944dcc5a694d024e2e2dda46147b1443b30a6f40c8099c32b7af9b26d006ee1919b06e
  | 6, 0 => 0x6f944dcc44faf3cb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x35749c5023
  | 4, 0 => 0xd5ce54d5a074d58e64b39a24e69cd489c414d44e04d59c74d45a04d6627489c824d5dc74e44e24b48e24d1ca44d44e34
  | 4, 1 => 0xe6a274d59e74d5a874d54e44b54e24d45ac4e6aa74b35424e69aa4d38e44b38e24e6a0d4d59274d622d4e69c74bc4e24
  | 4, 2 => 0xb1ca24e68e54d5a674d65c74e45a24b44e24e6a074eea274
  | 5, 0 => 0xd5ed13a839a89d01ab1ca80b45a24073516a6ad16ad75689c4a0d5a27406ad53a03566a93568b44a0d59c74e6ad13a835789d37ab44ea0d59cd4
  | 5, 1 => 0x6ad171d41a89c880b44e24
  | 6, 0 => 0xd5a274d5a2d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800880008000800880088000000000080808080808080808080808080800000808080800000000080008000800080000888088808880888080808088888080808080808080808080088008888888888008800880088008800008888000088880000808000008080000000008888888800000000888800000000000000008888
  | 1 => 0x88888888888808088888888888880000888888880808080888888888000000008888880088880000888880808888000088880808888808088888000088880000880888088808880888088808080808088808880800000000880088008888888888008800880088008800880088000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x281a023049008305281a023049008305c7c4894fb41d347ac5c0810a14082050c5c0810a14082050020000418010100afdffffbe7fefeff5383b76b04be2cb85383b76b04be2cb85d7e5fdcfb6ff7cfad5e5fd8e36ef6cf0734ebe4db33f9e6e4344884db01d146a02040845a015142a000000000000000002040845a015142a
  | 1 => 0xfdfbf7ba5feaebd5fdfbf7ba5feaebd5fdfbf7ba5feaebd5fdfbf7ba5feaebd5acbb43b24dc0e395cdf1c1ba5cc861d1bcbb77b24fe2eb958cb141b24cc061913a3b76f1cbf2db8f383b76b04be2cb85383b76b04be2cb852a1e0a75e915972f2a1a0271c910930f281a023049008305
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc1a46c232b5ed35d00004c02081ec05d3013dc02dc9fe07f3013dc02dc9fe07f00004c02081ec05d1003cc024c1fc05feffc33fdb3e03fa0ffffb3fdf7e13fa2cfec23fd23601f80ffffb3fdf7e13fa22e5813dc90a02ca08d2042ea2a061e4c000040020806004cffffb3fdf7e13fa272dfb115d5e121a28d2002e822001e00
  | 1 => 0xffffffffffffffff72dffd17ddffe1ffcfec6fff2b7edfdd00004c02081ec05d72dffd17ddffe1ff72dffd17ddffe1ffffffbffdf7f9ffb372dfbd15d5f9e1b3dfefefff6f7fdfdfcfec6fff2b7edfdd00004c02081ec05dffffffffffffffffd1a7ec236f5fd35f5087ec034d5fc15f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x49102481040e1030a1040a1030a10206103041040210402103021020000400003000020000100000
  | 1 => 0x8d1034c103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 30 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 0 = true)
def wireS (i : Nat) := if i < 30 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 30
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
  | 4 => 41
  | 5 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf50d9555e8906ef0e4c79b65e38e2cfbd8739653d52c1f9dcf3c4b58cc92c552c15bfd46c00fa19fb4f50af7b1ad94419ea981ad99fca57b9576479e9547e82d945e096e9312d9288d2304e38a5bb0f687ae1a0487143a407c2a572e78c787db6f944dcc6e8efbbc6995044161a052095a694d0252999c984dc6f56644faf3cb43657cc636a8544d32b7af9b2fcff3011d8caed11919b06e1329c8f10ae483c7081e559a
  | 5, 0 => 0xf25c9fdef1164e82e9762975e7657051e08ea217df4bdf99dd319f14d64b5865d45382efc67cf481c2fd8878b5f548169f3f058398642e779576479e87143a407e7adff5491b4c5744faf3cb38053faa37d2e9562fcff3012ed4b8ab1e81f256162eaf9b11feca520edd00300df321710d6be5a90d398f5507868aad043b5eaa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2158a53d81394a83ad006c44849c062b825700616004081c20
  | 5, 0 => 0x1c4428007108a21088221c60288a421c8000882
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_194 roots_194 4 s ws hint
  | 1 => checkCutEntry dom_205 roots_205 4 s ws hint
  | 2 => checkCutEntry dom_212 roots_212 5 s ws hint
  | 3 => checkCutEntry dom_217 roots_217 6 s ws hint
  | 4 => checkCutEntry dom_221 roots_221 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_221 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 0 = true)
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
def RootG (s : Nat) := ((roots_231.map (· &&& dom_231)).sublists.all
  (rootCheck dom_231 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_231 roots_231 goal_231 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_231

theorem low_231 : Lower dom_231 roots_231 goal_231 7 := S_231.noCircuit

def dom_232 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_232 : Nat := 0xa222a202aaaa0a0a
def roots_232 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_232 : Lower dom_232 roots_232 goal_232 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 33, 35)] (by decide +kernel) (by decide +kernel) low_231

def dom_281 : Nat := 0xaa00aa00aa00aa
def goal_281 : Nat := 0x22000200aa000a
def roots_281 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_281 : Lower dom_281 roots_281 goal_281 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 33, 35)] (by decide +kernel) (by decide +kernel) low_205

def dom_295 : Nat := 0xaa00aa00000000
def goal_295 : Nat := 0x22000200000000
def roots_295 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_295
def pairsG : List (Nat × Nat) := [(37, 53), (37, 33), (35, 33), (55, 53), (51, 49), (39, 53), (37, 49), (35, 49), (51, 53), (55, 49), (51, 33), (39, 33), (35, 53), (39, 49), (55, 33)]
def r1sG : List Nat := [0x25, 0x25, 0x23, 0x37, 0x33, 0x27, 0x25, 0x23, 0x33, 0x37, 0x33, 0x27, 0x23, 0x27, 0x37]
def r2sG : List Nat := [0x35, 0x21, 0x21, 0x35, 0x31, 0x35, 0x31, 0x31, 0x35, 0x31, 0x21, 0x21, 0x35, 0x31, 0x21]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_295 &&& dom_295
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaf4e9558
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a000a00000000088008800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11c63535ffbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe48948000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_295 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_295 goalM u ys) : RunD dom_295 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_295 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_295.map (· &&& dom_295)).sublists.all
  (rootCheck dom_295 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_295 roots_295 goal_295 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_295

theorem low_295 : Lower dom_295 roots_295 goal_295 4 := S_295.noCircuit

def dom_319 : Nat := 0xaaaa00000000
def goal_319 : Nat := 0xa20200000000
def roots_319 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_319
def pairsG : List (Nat × Nat) := [(43, 47), (37, 45), (39, 47), (43, 41), (37, 33), (35, 33), (37, 47), (35, 47), (35, 41), (43, 45), (37, 41), (39, 45), (43, 33), (39, 33), (35, 45), (39, 41)]
def r1sG : List Nat := [0x2b, 0x25, 0x27, 0x2b, 0x25, 0x23, 0x25, 0x23, 0x23, 0x2b, 0x25, 0x27, 0x2b, 0x27, 0x23, 0x27]
def r2sG : List Nat := [0x2f, 0x2d, 0x2f, 0x29, 0x21, 0x21, 0x2f, 0x2f, 0x29, 0x2d, 0x29, 0x2d, 0x21, 0x21, 0x2d, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_319 &&& dom_319
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf9b0ae2f6110bbdd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000a0a000000000888800000000222200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1209ac56fbad0452
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf4ac700c5ff3a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_319 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_319 goalM u ys) : RunD dom_319 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_319 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_319.map (· &&& dom_319)).sublists.all
  (rootCheck dom_319 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_319 roots_319 goal_319 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_319

theorem low_319 : Lower dom_319 roots_319 goal_319 4 := S_319.noCircuit

def dom_329 : Nat := 0xaaaaaaaa00000000
def goal_329 : Nat := 0xa222a20200000000
def roots_329 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_329 : Lower dom_329 roots_329 goal_329 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 37, 45)] (by decide +kernel) (by decide +kernel) low_295

def dom_330 : Nat := 0xaaaaaaaa00000000
def goal_330 : Nat := 0xa222a20200000000
def roots_330 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_330
def pairsG : List (Nat × Nat) := [(59, 63), (43, 47), (37, 45), (55, 63), (37, 53), (39, 47), (43, 41), (37, 33), (35, 33), (55, 53), (59, 57), (51, 49), (37, 47), (51, 63), (43, 63), (35, 47), (39, 63), (37, 61), (35, 41), (43, 45), (55, 61), (59, 47), (37, 41), (39, 53), (43, 57), (37, 49), (51, 57), (59, 61), (39, 45), (35, 49), (55, 47), (51, 53), (59, 41), (55, 49), (43, 33), (51, 33), (59, 49), (39, 33), (35, 63), (37, 63), (39, 61), (35, 45), (51, 47), (35, 57), (43, 61), (51, 61), (37, 57), (35, 53), (51, 41), (55, 57), (59, 45), (39, 49), (39, 41), (55, 45), (43, 49), (59, 53), (59, 33), (55, 33), (35, 61), (39, 57), (51, 45), (43, 53), (55, 41)]
def r1sG : List Nat := [0x3b, 0x2b, 0x25, 0x37, 0x25, 0x27, 0x2b, 0x25, 0x23, 0x37, 0x3b, 0x33, 0x25, 0x33, 0x2b, 0x23, 0x27, 0x25, 0x23, 0x2b, 0x37, 0x3b, 0x25, 0x27, 0x2b, 0x25, 0x33, 0x3b, 0x27, 0x23, 0x37, 0x33, 0x3b, 0x37, 0x2b, 0x33, 0x3b, 0x27, 0x23, 0x25, 0x27, 0x23, 0x33, 0x23, 0x2b, 0x33, 0x25, 0x23, 0x33, 0x37, 0x3b, 0x27, 0x27, 0x37, 0x2b, 0x3b, 0x3b, 0x37, 0x23, 0x27, 0x33, 0x2b, 0x37]
def r2sG : List Nat := [0x3f, 0x2f, 0x2d, 0x3f, 0x35, 0x2f, 0x29, 0x21, 0x21, 0x35, 0x39, 0x31, 0x2f, 0x3f, 0x3f, 0x2f, 0x3f, 0x3d, 0x29, 0x2d, 0x3d, 0x2f, 0x29, 0x35, 0x39, 0x31, 0x39, 0x3d, 0x2d, 0x31, 0x2f, 0x35, 0x29, 0x31, 0x21, 0x21, 0x31, 0x21, 0x3f, 0x3f, 0x3d, 0x2d, 0x2f, 0x39, 0x3d, 0x3d, 0x39, 0x35, 0x29, 0x39, 0x2d, 0x31, 0x29, 0x2d, 0x31, 0x35, 0x21, 0x21, 0x3d, 0x39, 0x2d, 0x35, 0x29]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_330 &&& dom_330
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc79beb33a9ea3977
  | 4, 0 => 0xf42a47a1c05dca069e9695686a4248402e7f0c0e
  | 5, 0 => 0xbfd5fa79
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8642407423
  | 4, 0 => 0x8530454214852048542495434
  | 5, 0 => 0x85434
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa888800000000aaaa000000000000aa22aa0000000000aa0aaa0a00000000aa00aa0000000000a0a0a0a0000000008888888800000000222222220000000022220000000000000a0a0a0a00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3fffdfbffedef7b5d3a7241bcc302e094388202a12508886d716f976b4b3b50d0e2080a84942221ca3a41a252d312bcffff7efffb7bded6000102000908425000000000000000035c5be5dad2ced43
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x16657ee977d9ff1daccaf9d2af936e19f9ffffa7fffffcff7dfdfffdfdfff7bee1bbfe0aebffa37b4a4b7c0d8bbf23f000009808043e057ffffecfeff783f516657c8957c907084b5b483f27440dc0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 10 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 0 = true)
def wireS (i : Nat) := if i < 10 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 10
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe941a418e18b7741bfd5fa79b61aaec5427d927323a54ae7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x184
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_295 roots_295 4 s ws hint
  | 1 => checkCutEntry dom_319 roots_319 4 s ws hint
  | 2 => checkCutEntry dom_329 roots_329 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_330 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_295 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_319 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_330 goalM u ys) : RunD dom_330 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_330 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
def RootG (s : Nat) := ((roots_330.map (· &&& dom_330)).sublists.all
  (rootCheck dom_330 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_330 roots_330 goal_330 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_330

theorem low_330 : Lower dom_330 roots_330 goal_330 6 := S_330.noCircuit

def dom_388 : Nat := 0xcccccccccccccccc
def goal_388 : Nat := 0xc000c400cccc0808
def roots_388 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_388 : Lower dom_388 roots_388 goal_388 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 2, 3)] (by decide +kernel) (by decide +kernel) low_61

def dom_402 : Nat := 0xc0000000c00
def goal_402 : Nat := 0x40000000800
def roots_402 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_402
def pairsG : List (Nat × Nat) := [(10, 11), (10, 42), (43, 11), (43, 42)]
def r1sG : List Nat := [0xa, 0xa, 0x2b, 0x2b]
def r2sG : List Nat := [0xb, 0x2a, 0xb, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b0b0b0b, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_402 &&& dom_402
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xacaa495a58b831dc26bad156
  | 3, 0 => 0xa2da0f9858b831dc26bad156
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0x39338882
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000800000008004000000040000000000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_402 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_402 == dom_402) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_402 goalM u ys) : RunD dom_402 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_402 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_402.map (· &&& dom_402)).sublists.all
  (rootCheck dom_402 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_402 roots_402 goal_402 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_402

theorem low_402 : Lower dom_402 roots_402 goal_402 4 := S_402.noCircuit

def dom_426 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_426 : Nat := 0xc000c000c0c00000
def roots_426 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_426
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (54, 62), (6, 22), (14, 46), (38, 46), (15, 47), (55, 63), (7, 23), (39, 47), (54, 22), (55, 23), (6, 30), (7, 31), (38, 62), (14, 31), (14, 62), (6, 46), (54, 63), (6, 23), (7, 47), (39, 63), (14, 47), (15, 63), (38, 47), (54, 30), (7, 22), (55, 31), (14, 22), (55, 62), (38, 22), (15, 30), (39, 46), (54, 23), (39, 23), (54, 46), (15, 23), (55, 47), (15, 46), (55, 22), (6, 31), (6, 62), (38, 63), (14, 63), (6, 47), (7, 63), (15, 62), (38, 30), (39, 31), (54, 31), (7, 30), (39, 62), (38, 23), (14, 23), (7, 46), (54, 47), (55, 30), (15, 22), (39, 22), (55, 46), (6, 63), (7, 62), (38, 31), (39, 30)]
def r1sG : List Nat := [0xe, 0xf, 0x36, 0x6, 0xe, 0x26, 0xf, 0x37, 0x7, 0x27, 0x36, 0x37, 0x6, 0x7, 0x26, 0xe, 0xe, 0x6, 0x36, 0x6, 0x7, 0x27, 0xe, 0xf, 0x26, 0x36, 0x7, 0x37, 0xe, 0x37, 0x26, 0xf, 0x27, 0x36, 0x27, 0x36, 0xf, 0x37, 0xf, 0x37, 0x6, 0x6, 0x26, 0xe, 0x6, 0x7, 0xf, 0x26, 0x27, 0x36, 0x7, 0x27, 0x26, 0xe, 0x7, 0x36, 0x37, 0xf, 0x27, 0x37, 0x6, 0x7, 0x26, 0x27]
def r2sG : List Nat := [0x1e, 0x1f, 0x3e, 0x16, 0x2e, 0x2e, 0x2f, 0x3f, 0x17, 0x2f, 0x16, 0x17, 0x1e, 0x1f, 0x3e, 0x1f, 0x3e, 0x2e, 0x3f, 0x17, 0x2f, 0x3f, 0x2f, 0x3f, 0x2f, 0x1e, 0x16, 0x1f, 0x16, 0x3e, 0x16, 0x1e, 0x2e, 0x17, 0x17, 0x2e, 0x17, 0x2f, 0x2e, 0x16, 0x1f, 0x3e, 0x3f, 0x3f, 0x2f, 0x3f, 0x3e, 0x1e, 0x1f, 0x1f, 0x1e, 0x3e, 0x17, 0x17, 0x2e, 0x2f, 0x1e, 0x16, 0x16, 0x2e, 0x3f, 0x3e, 0x1f, 0x1e]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x363636161616, 0x373737161616, 0x373737171717]
def goalM : Nat := goal_426 &&& dom_426
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x83556f15
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c000000000c0c00000c0c0000000c000c000c000c0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcd9b84af6b244ea4098200aa2a040c84fddfb7af6f3e7fac
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x38c87e6921f742f4f73fef96feadfd8f0630009654080d08
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
  | 3, 0 => 0x75a94737
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_426 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_426 goalM u ys) : RunD dom_426 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_426 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_426.map (· &&& dom_426)).sublists.all
  (rootCheck dom_426 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_426 roots_426 goal_426 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_426

theorem low_426 : Lower dom_426 roots_426 goal_426 4 := S_426.noCircuit

def dom_440 : Nat := 0xcc000000cc00
def goal_440 : Nat := 0xc40000000800
def roots_440 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_440 : Lower dom_440 roots_440 goal_440 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880000008800, 10, 11)] (by decide +kernel) (by decide +kernel) low_211

def dom_445 : Nat := 0xcc000000cc00
def goal_445 : Nat := 0xc40000000800
def roots_445 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_445
def pairsG : List (Nat × Nat) := [(43, 47), (10, 11), (10, 42), (14, 46), (15, 47), (43, 11), (43, 42), (15, 11), (10, 46), (14, 47), (43, 46), (14, 11), (14, 42), (15, 46), (10, 47), (15, 42)]
def r1sG : List Nat := [0x2b, 0xa, 0xa, 0xe, 0xf, 0x2b, 0x2b, 0xf, 0xa, 0xe, 0x2b, 0xe, 0xe, 0xf, 0xa, 0xf]
def r2sG : List Nat := [0x2f, 0xb, 0x2a, 0x2e, 0x2f, 0xb, 0x2a, 0xb, 0x2e, 0x2f, 0x2e, 0xb, 0x2a, 0x2e, 0x2f, 0x2a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x2b2b2b0b0b0b, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_445 &&& dom_445
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbea237a8
  | 4, 0 => 0xa77fcf82471158f6
  | 5, 0 => 0x103775aa
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1613
  | 4, 0 => 0xad040d03
  | 5, 0 => 0x15a3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000000c4000000c400c0000000c00088000000880008000000080000000000cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x461fb9eba98a4f10461fb9e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf75df75d67194ab308a208a2
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6101c20000080008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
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
  | 3 => 6
  | 4 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x639f1bbb600b812e56811bac34fd0b3424a0dc44103775aa
  | 4, 0 => 0xfe2327e8dd281437d27ff3009f9004ce98fa3e09927204bf662fd0a13b215aa72cc5386f2c96752429319de21fa73860103775aa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1b8ca
  | 4, 0 => 0x20020020a
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_211 roots_211 4 s ws hint
  | 1 => checkCutEntry dom_402 roots_402 4 s ws hint
  | 2 => checkCutEntry dom_440 roots_440 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_445 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_402 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_440 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_445 goalM u ys) : RunD dom_445 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_445 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) := ((roots_445.map (· &&& dom_445)).sublists.all
  (rootCheck dom_445 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_445 roots_445 goal_445 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_445

theorem low_445 : Lower dom_445 roots_445 goal_445 6 := S_445.noCircuit

def dom_446 : Nat := 0xcc00cc00cc00cc00
def goal_446 : Nat := 0xc000c400cc000800
def roots_446 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_446 : Lower dom_446 roots_446 goal_446 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_445

def dom_456 : Nat := 0xcccc0000cccc
def goal_456 : Nat := 0xc40000000808
def roots_456 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_456 : Lower dom_456 roots_456 goal_456 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc00, 34, 42)] (by decide +kernel) (by decide +kernel) low_445

def dom_471 : Nat := 0xf0f0f0f0f0f0f0f
def goal_471 : Nat := 0x30307020f0f0a0a
def roots_471 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_471 : Lower dom_471 roots_471 goal_471 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_65

def dom_504 : Nat := 0xf0f00000000
def goal_504 : Nat := 0x70200000000
def roots_504 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_504
def pairsG : List (Nat × Nat) := [(32, 40), (34, 42), (32, 33), (43, 41), (35, 33), (43, 42), (32, 42), (32, 41), (35, 41), (34, 33), (35, 42), (34, 40), (43, 33), (43, 40), (34, 41), (35, 40)]
def r1sG : List Nat := [0x20, 0x22, 0x20, 0x2b, 0x23, 0x2b, 0x20, 0x20, 0x23, 0x22, 0x23, 0x22, 0x2b, 0x2b, 0x22, 0x23]
def r2sG : List Nat := [0x28, 0x2a, 0x21, 0x29, 0x21, 0x2a, 0x2a, 0x29, 0x29, 0x21, 0x2a, 0x28, 0x21, 0x28, 0x29, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323212121, 0x2b2b2b212121, 0x2b2b2b282828]
def goalM : Nat := goal_504 &&& dom_504
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf19480992977382d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000c0c00000000a0a0000000050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028ff3ab5384ac7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xedeb0462539cac63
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_504 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_504 goalM u ys) : RunD dom_504 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_504 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_504.map (· &&& dom_504)).sublists.all
  (rootCheck dom_504 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_504 roots_504 goal_504 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_504

theorem low_504 : Lower dom_504 roots_504 goal_504 4 := S_504.noCircuit

def dom_510 : Nat := 0xf0f0f0f00000000
def goal_510 : Nat := 0x303070200000000
def roots_510 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_510 : Lower dom_510 roots_510 goal_510 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_88

def dom_513 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_513 : Nat := 0xf030f000f0f00000
def roots_513 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_513 : Lower dom_513 roots_513 goal_513 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 52, 54)] (by decide +kernel) (by decide +kernel) low_426

def dom_532 : Nat := 0xff00ff00ff00ff
def goal_532 : Nat := 0x33000200ff000a
def roots_532 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_532 : Lower dom_532 roots_532 goal_532 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_281

def dom_546 : Nat := 0xff00ff00000000
def goal_546 : Nat := 0x33000200000000
def roots_546 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_546 : Lower dom_546 roots_546 goal_546 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_295

def dom_549 : Nat := 0xff00ff00ff00ff00
def goal_549 : Nat := 0xf300f700ff000a00
def roots_549 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_549 : Lower dom_549 roots_549 goal_549 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 41, 43)] (by decide +kernel) (by decide +kernel) low_446

def dom_568 : Nat := 0xffff0000ffff
def goal_568 : Nat := 0xf70200000a0a
def roots_568 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_568 : Lower dom_568 roots_568 goal_568 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 33, 35)] (by decide +kernel) (by decide +kernel) low_456

def dom_572 : Nat := 0xffff00000000
def goal_572 : Nat := 0xf70200000000
def roots_572 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_572 : Lower dom_572 roots_572 goal_572 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_319

def dom_573 : Nat := 0xffff00000000
def goal_573 : Nat := 0xf70200000000
def roots_573 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_573
def pairsG : List (Nat × Nat) := [(32, 40), (43, 47), (34, 42), (37, 45), (36, 44), (38, 46), (32, 33), (39, 47), (43, 41), (37, 33), (35, 33), (43, 42), (37, 47), (34, 46), (32, 44), (35, 47), (36, 45), (36, 46), (32, 42), (32, 41), (38, 47), (36, 33), (43, 46), (35, 41), (43, 45), (34, 33), (38, 44), (37, 41), (35, 42), (39, 46), (36, 40), (37, 44), (39, 45), (38, 42), (34, 40), (43, 33), (43, 40), (39, 33), (36, 47), (34, 47), (32, 46), (32, 45), (35, 46), (36, 42), (35, 45), (34, 41), (37, 46), (36, 41), (38, 45), (34, 44), (38, 40), (39, 44), (37, 40), (39, 41), (38, 33), (35, 40), (39, 42), (43, 44), (32, 47), (34, 45), (37, 42), (38, 41), (35, 44), (39, 40)]
def r1sG : List Nat := [0x20, 0x2b, 0x22, 0x25, 0x24, 0x26, 0x20, 0x27, 0x2b, 0x25, 0x23, 0x2b, 0x25, 0x22, 0x20, 0x23, 0x24, 0x24, 0x20, 0x20, 0x26, 0x24, 0x2b, 0x23, 0x2b, 0x22, 0x26, 0x25, 0x23, 0x27, 0x24, 0x25, 0x27, 0x26, 0x22, 0x2b, 0x2b, 0x27, 0x24, 0x22, 0x20, 0x20, 0x23, 0x24, 0x23, 0x22, 0x25, 0x24, 0x26, 0x22, 0x26, 0x27, 0x25, 0x27, 0x26, 0x23, 0x27, 0x2b, 0x20, 0x22, 0x25, 0x26, 0x23, 0x27]
def r2sG : List Nat := [0x28, 0x2f, 0x2a, 0x2d, 0x2c, 0x2e, 0x21, 0x2f, 0x29, 0x21, 0x21, 0x2a, 0x2f, 0x2e, 0x2c, 0x2f, 0x2d, 0x2e, 0x2a, 0x29, 0x2f, 0x21, 0x2e, 0x29, 0x2d, 0x21, 0x2c, 0x29, 0x2a, 0x2e, 0x28, 0x2c, 0x2d, 0x2a, 0x28, 0x21, 0x28, 0x21, 0x2f, 0x2f, 0x2e, 0x2d, 0x2e, 0x2a, 0x2d, 0x29, 0x2e, 0x29, 0x2d, 0x2c, 0x28, 0x2c, 0x28, 0x29, 0x21, 0x28, 0x2a, 0x2c, 0x2f, 0x2d, 0x2a, 0x29, 0x2c, 0x28]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_573 &&& dom_573
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x75c648c0
  | 4, 0 => 0x4f7cd6ef21a17069
  | 5, 0 => 0xca58d992
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1a93
  | 4, 0 => 0x8d04d114
  | 5, 0 => 0xd1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff0000000000f5f500000000f0f000000000cccc00000000aaaa0000000033330000000000ff00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x200001801400902bd7febe7ee3f72fdb17dc863ec3312b8ebef34bf37d0ada6d3b85439b9c09f8a1410cb40c82f5259fdffffe7febff6fd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffbfffd7fddff9bfdf9f5fd7f557f8bf4e0b57c1a553f0ba15004dc23056b8a62c61b2e90bb997caeaffb23dcfa947590040002802200640
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 7 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 0 = true)
def wireS (i : Nat) := if i < 7 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 7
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
  | 4, 0 => 0xca58d992b2e05dd2983ef54e5eab62ee5007d8e74c0bd0d728a1b7af0a6f63f7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8500
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_319 roots_319 4 s ws hint
  | 1 => checkCutEntry dom_504 roots_504 4 s ws hint
  | 2 => checkCutEntry dom_572 roots_572 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_573 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_319 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_504 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_572 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_573 goalM u ys) : RunD dom_573 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_573 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) := ((roots_573.map (· &&& dom_573)).sublists.all
  (rootCheck dom_573 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_573 roots_573 goal_573 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_573

theorem low_573 : Lower dom_573 roots_573 goal_573 6 := S_573.noCircuit

def dom_582 : Nat := 0xffffffff00000000
def goal_582 : Nat := 0xf333f70200000000
def roots_582 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_582 : Lower dom_582 roots_582 goal_582 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_134

def dom_583 : Nat := 0xffffffff00000000
def goal_583 : Nat := 0xf333f70200000000
def roots_583 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_583
def pairsG : List (Nat × Nat) := [(32, 40), (59, 63), (43, 47), (34, 42), (54, 62), (32, 48), (37, 45), (36, 44), (38, 46), (55, 63), (37, 53), (32, 33), (36, 52), (58, 62), (39, 47), (43, 41), (54, 52), (37, 33), (58, 42), (35, 33), (55, 53), (43, 42), (58, 56), (59, 57), (50, 48), (51, 49), (36, 60), (58, 63), (32, 49), (37, 47), (34, 46), (51, 63), (32, 44), (43, 63), (35, 47), (38, 62), (36, 45), (36, 46), (32, 52), (54, 63), (36, 53), (32, 56), (32, 42), (39, 63), (50, 62), (32, 41), (38, 47), (37, 61), (36, 33), (43, 46), (38, 52), (35, 41), (43, 45), (58, 46), (55, 61), (34, 33), (54, 53), (59, 47), (50, 42), (38, 44), (37, 41), (58, 60), (35, 42), (55, 62), (39, 53), (50, 56), (43, 57), (39, 46), (37, 49), (50, 52), (51, 57), (34, 48), (59, 61), (36, 40), (54, 46), (37, 44), (58, 57), (39, 45), (38, 42), (35, 49), (54, 60), (55, 47), (51, 53), (50, 49), (59, 62), (36, 48), (37, 52), (34, 40), (59, 41), (54, 48), (55, 52), (55, 49), (59, 56), (43, 33), (51, 33), (59, 42), (51, 48), (58, 48), (59, 49), (43, 40), (39, 33), (58, 40), (50, 63), (36, 47), (32, 53), (35, 63), (32, 57), (34, 47), (37, 63), (36, 62), (38, 63), (32, 60), (36, 61), (34, 62), (32, 46), (32, 45), (35, 46), (36, 42), (54, 61), (36, 56), (37, 60), (39, 61), (50, 46), (35, 45), (34, 41), (37, 46), (50, 60), (38, 53)]
def r1sG : List Nat := [0x20, 0x3b, 0x2b, 0x22, 0x36, 0x20, 0x25, 0x24, 0x26, 0x37, 0x25, 0x20, 0x24, 0x3a, 0x27, 0x2b, 0x36, 0x25, 0x3a, 0x23, 0x37, 0x2b, 0x3a, 0x3b, 0x32, 0x33, 0x24, 0x3a, 0x20, 0x25, 0x22, 0x33, 0x20, 0x2b, 0x23, 0x26, 0x24, 0x24, 0x20, 0x36, 0x24, 0x20, 0x20, 0x27, 0x32, 0x20, 0x26, 0x25, 0x24, 0x2b, 0x26, 0x23, 0x2b, 0x3a, 0x37, 0x22, 0x36, 0x3b, 0x32, 0x26, 0x25, 0x3a, 0x23, 0x37, 0x27, 0x32, 0x2b, 0x27, 0x25, 0x32, 0x33, 0x22, 0x3b, 0x24, 0x36, 0x25, 0x3a, 0x27, 0x26, 0x23, 0x36, 0x37, 0x33, 0x32, 0x3b, 0x24, 0x25, 0x22, 0x3b, 0x36, 0x37, 0x37, 0x3b, 0x2b, 0x33, 0x3b, 0x33, 0x3a, 0x3b, 0x2b, 0x27, 0x3a, 0x32, 0x24, 0x20, 0x23, 0x20, 0x22, 0x25, 0x24, 0x26, 0x20, 0x24, 0x22, 0x20, 0x20, 0x23, 0x24, 0x36, 0x24, 0x25, 0x27, 0x32, 0x23, 0x22, 0x25, 0x32, 0x26]
def r2sG : List Nat := [0x28, 0x3f, 0x2f, 0x2a, 0x3e, 0x30, 0x2d, 0x2c, 0x2e, 0x3f, 0x35, 0x21, 0x34, 0x3e, 0x2f, 0x29, 0x34, 0x21, 0x2a, 0x21, 0x35, 0x2a, 0x38, 0x39, 0x30, 0x31, 0x3c, 0x3f, 0x31, 0x2f, 0x2e, 0x3f, 0x2c, 0x3f, 0x2f, 0x3e, 0x2d, 0x2e, 0x34, 0x3f, 0x35, 0x38, 0x2a, 0x3f, 0x3e, 0x29, 0x2f, 0x3d, 0x21, 0x2e, 0x34, 0x29, 0x2d, 0x2e, 0x3d, 0x21, 0x35, 0x2f, 0x2a, 0x2c, 0x29, 0x3c, 0x2a, 0x3e, 0x35, 0x38, 0x39, 0x2e, 0x31, 0x34, 0x39, 0x30, 0x3d, 0x28, 0x2e, 0x2c, 0x39, 0x2d, 0x2a, 0x31, 0x3c, 0x2f, 0x35, 0x31, 0x3e, 0x30, 0x34, 0x28, 0x29, 0x30, 0x34, 0x31, 0x38, 0x21, 0x21, 0x2a, 0x30, 0x30, 0x31, 0x28, 0x21, 0x28, 0x3f, 0x2f, 0x35, 0x3f, 0x39, 0x2f, 0x3f, 0x3e, 0x3f, 0x3c, 0x3d, 0x3e, 0x2e, 0x2d, 0x2e, 0x2a, 0x3d, 0x38, 0x3c, 0x3d, 0x2e, 0x2d, 0x29, 0x2e, 0x3c, 0x35]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_583 &&& dom_583
def NN : Nat → Nat
  | 4 => 18
  | 5 => 101
  | 6 => 164
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcb5ff513c2389aa9bec57666a8fc11c69aae6e6d9a9abe108b0d412b5ea5a43f5b1b2c30544f33bd30b0b4f92ea2633f246e57f01932487d17592dd116006a1015a7d06e0438d228
  | 5, 0 => 0xaaa4f051a9aefdbfa72af440a4c1e843a47aba6e9b0baf9c9abdd81998d90178942e1a6693c4282992ed775d9070591790292e128f9a3f028ca0f18d8c75cfe687fdf33f853449a48340f926816fdb267327d2f37230b8ba706da4026c125a2b6a29985569053c5f67540b3567304ae06649f3b76639add26531948f643ba1fd6332a2165e2cb0cb5bc8bb825371d9044f2f28984be3979c4afcfd55451c874541498b433dc1fb693bfc7f6439d210e63770f8a335882ab3330183102da2020c27aaf038239fbeb4221a0c571e537da91dbf46541ce86f85169ce0f114fe12ed13c1151b0da119c90c98d0c70bbd47b90b591e2a078006b200815ede0029e9a7
  | 5, 1 => 0xfe50c894f70f4252f653cd90f4fb5dd8f4e3408df1a6fda2ee3a2d3de7282a1ad9a8a123d8e021e7d824ec65d70c8d3dd6169aabd3ef7145d1fc9bd4d1e92ba8d129852fd0b532d0cf8ab72bce6f2f97c8941d1ec7257505c5a73afdc05b0efbbefd5a5abcb482b5bb521906b9cbd997b772aa16b75cd8d5b19be690af9cf417aca3a6a2ac7884fbac33a1e0abbd4f79abad0994
  | 6, 0 => 0x6f35a4b96ded173d6d36b2406b71363b6ae986db6946c7bd66c08539663051185fa50f0a5e4eb7945cb5a3265b0103e75a1ca86a55719fa555275d2a4dee19bd4dea62284d33fd2b4cb8fbb44c4466bb4a35903249fc9ef749754e5948a4012d485892b14766fc9f455c4e624504c39f45025efc436637cd3d3de73c3afe4ed23860d3b336bcbb6c2f5da9772ea20c0c2d40ec4f2c0dce5c2b4ae6582ab5309227c3567e2574c05d25020e8a23d36bfb237a152320c9b7981f8422301b37ef8316fe9ae1169ce0f1158da825133e749e12c11b5312aa5a2f0f7880150ca2a6980b87d7e609857d4508b692ae0854d8be023a6f200183c7bc00fff5f6009e3c06
  | 6, 1 => 0xca328ef0ca19ede6ca05c197c9927d75c6b892dfc673e01ec56ee521c4658e64c4164757c2358451bc20cec5bc1088e0bbea86bdbb4a7542ba32d5aeba127d0bb82bd7ebb61d8631b4a9007baee4ab0bada40802aba3acdaaadfbeb7a98fc860a7ced7e2a4c1e843a487eb0ca4742f52a09800899d5ba4a79a54b4299a00091c999e4f2c96a501b79679e01096101e9995beaa8e95ae64a9940639eb93b058d492cc950e90e79c948fa8ebf48ed94ada8ec343588ba0f7c589cc1509886884638768a0d3853bdd5b84bf332e83bbcd0482a79fab8160e3c1814bf2d88100845c7ef232a27eb7b5287d2d85b37c9aa77f7a71b42c7617695073cba30a70af24a0
  | 6, 2 => 0xffaf0b69ffa63170ff9167ddfeff6e02fe09cbabfb416925f6fbe5ccf69a2bdcf5ae74b1f51e4f80f3f266edf2de5bacf2db7d0af15e293df0ee8578f0cd2b50ecfe9af5ecb32c79ebfa3947e9a78c85e237ba0be1725757e1109d67dfa37c5bde027222dc13210fdbed3bd2dba858b7db119fa0da12879fd9ff597bd834293cd4369f1ad18b3f1fd129852fccae2b96
  | 7, 0 => 0xec3bca35e9a78c85d4369f1ac5ee96e7be37fa2fb433ea05b393d88ab0753b33ae66e97995a507ef8ec3435879aa470957ee725257380d55534822d245025efc2f061eb40b87d7e600fff5f6009e3c06
  | 8, 0 => 0xbe37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x7a8c90b46c9118547add19247ad982d46c8c98546ca8b8547ed8b9347ad9810498d919248ad919246c8ce054548c58547ed919247ed901347e8c98b47ad8b924
  | 4, 1 => 0x7ed919147ed918f4
  | 5, 0 => 0x86d982338af5b305e5d5b2a466822bd6c64b93562a918b0caf5b2322395eb6345c9abd6cc121757ad918f1caf5b305e8d5b1a2e4c32c76cc152357ad982336af5b32609161c26ca91abd6cc16235
  | 5, 1 => 0x6cc55170caf5b30463d613d6cc952bd6cc132357ad96aa34b0db30548d5eb046705a807ed919348ed951a2eaf58aa2e2d61aa46685ac27aa8b8b5931db2a46b1a1b6548d63b6548ccacc84a92235
  | 5, 2 => 0x7aad19a16af582a2e2d5eb6548c92c36ca8d17586d952332af5b30508d5b30467032c76cc122357ac519316b12136548d5eb6608c8abd464c70b5990952316b09ea3262d582a462c32c584a918b5
  | 5, 3 => 0x6cc15170cb16136545d5eb664c152bd5468b8b57ca919a16ad95233409551a2e2c32bd6ca8d0d59b09b2a46b31eb0488d6136548c1abd6cc0e17584d952300ad98a326195b23263832aa46645865
  | 5, 4 => 0x466898b0caf5b23264963c26ca91acc909119a56cc951a0caf5b2e345d5eb6608ca2bd6cad19a580d951a2eaf5823262d5eb6625c9abd6c5c98e57aa8c9716af5827462d66426ca8bac27ad8b935
  | 5, 5 => 0x7ad98272ea01eb646491e9a2e4c5abd6cc14a357a8cc9316b32136464d5b30464c32c584d919357cd952334b3212a46755b2a325c32bd466898b57ac162316af5824462d5eb664a8cabd6cc11985
  | 5, 6 => 0x36466498657ad981726af5b25345d5b30488c32bf7ad91935
  | 6, 0 => 0x7ae9b2a345d803d6c68b9357aed523342d9eb6548cc9767ad9523343da43d6cc552367ad982a46719eb6548cd0c67ad9523345da0bd6ca919a67ae9b2a4665803d6c8cc9357ad951a2e2d9b2a4668b8667ae9b2a4669803d6c8cd135
  | 6, 1 => 0x7ad982a46759eb6548ce1967ae1b2a46699eb6466898b67aa919a16259eb6688cd136011db2a4669613d6ca9193600f58aa462d5ebb6cc152366ca919c341980427aa918b57ad951a2e599ebb6c8ce1a682f5b2a345da1bd6ca919a6
  | 6, 2 => 0x6ca919d3419803662a918657aedb2a4665a5bd6ca919a690f5523342d9eb6689119a698f5b31548da13d6ca9223698f55244669a2bd6cc552367ae1b2a345d9eb65470d1767aedb2a46699eba6c8cd1367ae95233a699db6548cd066
  | 6, 3 => 0xf582a462d5eb65474d17600f5b31545d40436ca919a57aa919a162980427ad951757af1b2a46699eaa466898b67ad95233a659eb6466899167ad952334259ebb6ca8d17690f5b30548da43d6c8ce1a67ad919a263d9eb64668b936
  | 6, 4 => 0x7aedb23344d9eb662a918b600a919a1619623d6ca919a67ad9a31548da43d6ca9199684f5b2a462da63d548cd0b68af5523342da13d6cd152367ad952334059eb666a919a600f5b3046715eb660a919369521eb6548d9eb660a93a36
  | 6, 5 => 0xf5b31464d403d6c8c98e500f5523322d613d74d952360132136548d40427ad919357ad982a488d804584d952357ad95234269a63d6cc1523690f5b2a345da2bd6cc1523600f5523342d5b2a466898667ad951a2e559eb6548d11a6
  | 6, 6 => 0x98f5b2a4665a2bd6ca9199600f5b30545d66bd6ca919a67ad9523340d9eb65468b9367ad952334019b2a488cd0667ad95233421803d5468b8b57ad98aa465d9eb96ca919a684f5b2a465d9eb6548cc9367ad919d344d9eba6cc55236
  | 6, 7 => 0xd951a2e195eb668c152367ad95233c699eb65490d17600f5b325469663d6ca8d1767ad9a233869a2bd6ca8d17684f5b2a46719eb65ea919a69921b2a4669a43d6c8cd13600d952332195eb6549119967ad1523342da4456ca919a6
  | 6, 8 => 0x6ca919a16199eba6cc1523600f5b30464d5b34548cd0667aedb31548d9eaa4668b8b600f5b2a325d403d6cc13a358ef5b2a4669a13d76d9523690f5b2446699eb65ea8d17600f5b2a345d5eba548cd0b600f519a262d5eb660a918b6
  | 6, 9 => 0x7ad992a46699eb6548cd07674d952334198036466898657ad982a467d9eba6cd151a67ad9523322da73d6ca919a698f5b23344d9eb668a919967ad98aa4675a2bd6c8cd13684f5b2a4675a63d548ce9a67ad982a465d9eb668a919a6
  | 6, 10 => 0x7ad9ab0548d9eb668a8d1767aa919c342d803d6cc12235
  | 7, 0 => 0xf5b2a46694036548cd0657ad95244669a63d6ca919a68af5b2a46699eb6548cd13600f5523342d643d6ca919a67ad95233a69803d6cc552350109eb6548d5ebb6ca919a67ad952338699eb6548cd1767ae9b2a4669803d6c8cd135
  | 7, 1 => 0x7ad9523342d9eb668a919a600f5b2a345d403d6ca91995
  | 8, 0 => 0x3d6ca919a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c000000000a0a0a0a000000000333033300000000030303030000000000ff00ff0000000000f000f00000000000cc00cc000000000033003300000000000f000f000000000000ffff000000000000f5f50000000000003f3f00000000000033330000000000000fff0000000000000f0f00000000000000ff00000000
  | 1 => 0xcccc000000000000ccc0ccc000000000cc00cc0000000000c0c0c0c000000000c000c00000000000aaaaaaaa0000000055555555000000003f3f3f3f000000003333333300000000330033000000000030303030000000000fff0fff000000000f0f0f0f000000000f0f0a0a000000000f000f00000000000ccc0ccc00000000
  | 2 => 0xf3f3f3f300000000f3f0f3f000000000f333f33300000000f0fff0ff00000000f0fcf0fc00000000f0f0f0f000000000f0f0f00000000000f0f0c0c000000000f0f0000000000000f0c0f0c000000000f030f03000000000f000f00000000000cccccccc00000000cccccc0000000000ccccc0c000000000cccc080800000000
  | 3 => 0xffff0a0a00000000ffff00cc00000000ffff000000000000fffcfffc00000000fff0fff000000000ffccffcc00000000ffc0ffc000000000ff33ff3300000000ff0fff0a00000000ff00ff0000000000ff00000000000000fcfcfcfc00000000fcf0fcf000000000fcccfccc00000000fafafafa00000000f5f5f5f500000000
  | 4 => 0xfffffff000000000ffffffcc00000000ffffff0000000000fffffcfc00000000fffffafa00000000fffffaaa00000000fffff0f000000000fffff00000000000ffffeaea00000000ffffcccc00000000ffffcc0000000000ffffc0c000000000ffffaaaa00000000ffff333300000000ffff330000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5c120a6ff19c91e666ba1006cbeca00e0810020df1148144421a000682a8800621adb58000600a101001a77134021ce1000c8500000000000000264110000821ffffffd14eefeefbddcdfffdf71b5ff9a3e170900e636e199945c9b8241357d0de524a514e8fe4ebcdcc588cc319431821adb58000600a101001a77134021ce15c1e8f41408c80e244883645d3080829bbbfff9820e0ea9d589fef7f742addedb3affd9000e06a991885ef7974025de939bfbf8820e08a94509ba777742a9ced21adb58000600a101001a77134021ce1bbbfff9820e0ea9d589fef7f742added181e8f0820808084409a26475028882dbbbfff9000e0ea99588def7d740a5de9
  | 1 => 0x44400067df1f1562a76010808bd522128240403ebf13750dab76488a08f5e3160000002eb11011042232000208e4a006824040100e0364098944488800114310000000000000000000000000000000002b10121dfd56a95dd25a8806a2bac646d4efede202a956a22da577f95d4539b97dbfbfeff1fc9bf676bbb777ffeebcef21adb58000600a101001a77134021ce10000000000000000000000000000000021a1308000600a1010018130240214c0ffffffffffffffffffffffffffffffff5c1e8f6ff19c91e666ba3647dbeca82f4c10026ff11c9166663a10068beca0060000002eb11011042232000208e4a006de524a7fff9ff5efeffe588ecbfde31e
  | 2 => 0xa3edf5900e636e199945eff934135ff1a3e170900e636e199945c9b8241357d021adb58000600a101001a77134021ce1ffffffd14eefeefbddcdfffdf71b5ff9fff37ad14eefeefbddcdd9bce71b57d8a3e170900e636e199945c9b8241357d0004000000e0304008140008000110210824040100e0364098944488800114310004000000e0304008140008000110210824040100e036409894448880011431021a1308000600a1010018130240214c000000000000000000000000000000000de524a7fff9ff5efeffe588ecbfde31e4440006fff1f1566a77210828bf5a216c6404077df1f756baf6458888bd563124c50026fff1f9566e77a10868bfda216
  | 3 => 0x4c50026fff1f9566e77a10868bfda216de524a77df9ff5ebefec588ccbdd631a44400067df1f1562a76010808bd52212fff37affffffffffffffd9beeffff7dea3e170bebf737f1dbb77c9ba2cf7f7d6de524a7fff9ff5efeffe588ecbfde31e8240403ebf13750dab76488a08f5e31621adb5aeb1701b143233a7733ce6bce74c10026ff11c9166663a10068beca0060000002eb11011042232000208e4a00600000026911011002220000008c42002fff37affffffffffffffd9beeffff7dea3e170bebf737f1dbb77c9ba2cf7f7d6de524a7fff9ff5efeffe588ecbfde31eabf1729dff77ef5ddb5fc9bea6bbd7d6f7effdf20eeb7ebbbde5fff97d577ff9
  | 4 => 0xe7e170ffff7f7f7fbf77d9baaff7f7d6de524a7fff9ff5efeffe588ecbfde31e4440006fff1f1566a77210828bf5a216fff37affffffffffffffd9beeffff7deeff172ffff7fff7fff7fd9beaffff7d66f50127fff5fbd7ff77a9886abffe656e7e170f7df7f7f7bbf65d9b8afd777d244400067df1f1562a76010808bd52212ef50527fff5ffd7fff7ed88eabffe756de524a7fff9ff5efeffe588ecbfde31e4440006fff1f1566a77210828bf5a216c6404077df1f756baf6458888bd563126f50127fff5fbd7ff77a9886abffe65665edb5e7df7f1f72b761b7f1bfd73ef344400067df1f1562a76010808bd52212
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x200000800040004400040000240008100004146908905410892000128a88009080053f7fec92f7118d234013db9c211080043f7ba892d61089220013ca8821800001176e6c80b101850140131b1c208000010004440021010401400011140000000000000000000000000000000000800001176e6c80b101850140131b1c20000000176a28809000810000130a08203c3c08b8e1826e085ebb6435602ec9cd2c3c08a880826e084e324435602441cd18280038e1806a005c992411002e88c91808003861802a0018992011000a88c110200038e180420054892400002e880910200038e180420054892400002e8809000000106000000000810000000a0800
  | 1 => 0x27240001000008000188a8800221224367ac080124408c6225caee824631e24367ac080124408c6225caee824631e24167ac000120408822258aee800631624167ac000120408822258aee80063169a495fd4690eb15513d9e996ba9ace4665b6a02b96f14eaaec261669456531b9dbe9853fffedfbf77ddda75117ff9ce9dbc9853f7fedbbf739dda35117db9ce15bc9842811813b463858a21104c080c1cb4981000445292129548151041114c090a0053fffecd2f7558d274013ff9c2910a0043ffba8d2d65489260013ee8829108004177b2890d61089220013ca882010a00428918052465408260000e4800900200000800040004400040000240008
  | 2 => 0xffdfffff7fffbfffbbfffbffffdbfff7ffdfffe815d73f6fbb7efbffecd1f7d7ffdfffff7fffbfffbbfffbffffdbfff7ef5ffbd76e7fadb9abf7d9ffff1b7ff6ef5ffbc004572d29ab76d9ffec1177d6ef5ffbc004572d29ab76d9ffec1177d6ef5ffbc004572d29ab76d9ffec1177d6e757fbc004570529a366d9eeec117716c343f34004550121a14499ca8c1136126f5ffac000132d08aa72d8bfec0063d6ef5ffbc004572d29ab76d9ffec1177d66f5ffac000132d08aa72d8bfec0063d624367ac080124408c6225caee824631e24367ac080124408c6225caee824631e24167ac000120408822258aee800631600027240001000008000188a88002212
  | 3 => 0xd3c3f7577f7d91f7b1cdbbca9fdbbe32c3c3f7471e7d91f7a1449bca9fd13632c3c3f7471e7d91f7a1449bca9fd13632ffffffe895d77f6fff7effffecf5f7dfffffffe895d77f6fff7effffecf5f7df7ffffee891937f4efe7afebfece4e3df7ffffee891937f4efe7afebfece4e3dfffffffffffffffffffffffffffffffff7ffffefffbbbffdefefbfebfffeeebff7ffffee891937f4efe7afebfece4e3df43c3f64010111146a0409a8a8cc02212ef7ffbc084576d29ef76ddffec3577deef7ffbc084576d29ef76ddffec3577de6f7ffac080136d08ee72dcbfec2463deff5fffd46d5fbd7dbbfff9fffe9bffd6effffbeb96f76fabef76dfffed7577ff
  | 4 => 0xffffffef9fffffffff7efffffff5f7ffffffffef9fffffffff7efffffff5f7ffffffffef9fffffffff7efffffff5f7ffefffffc79e7ffdffef76dffffff577feffdfffd77f7fbdffbbfffbffffdbfff6ffdfffd77f7fbdffbbfffbffffdbfff6efdfffc71e7fbdffab76dbffffd177f6efdfffc71e7fbdffab76dbffffd177f6ffdfffd77f7fb5ffb3fffbfeffdbff76e7f7ffc79e7fd5ffe766dfeefff5773ee7f7ffc79e7fd5ffe766dfeefff5773ee7d7ffc71e7f95ffa366dbeeffd17736dbcbffd77f7fb1f7b3ddfbdebfdbfe76dbcbf77f7ffdbbf7b9ddbbdb9fdbbef3dbcbf76f1ffdbbf7b95cbbdb9fd1b6f3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2441000061050001841000061010001840000041000000841400021040000840400021000000001400000040000000c0000002000000040000000
  | 1 => 0x124410004810100120400001210500044414000e10500038410000e10100038400000d10200034404000a10500028410000a101000284000009105
  | 2 => 0x91008810400a20400234404004c100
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 79 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 79 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 79 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 79 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 79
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
  | 4 => 10
  | 5 => 153
  | 6 => 242
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd7501c5d33922527
  | 4, 0 => 0xf297174aee3a2d3de4361d13dab59b9a451c87453849f4a129fe9a29148cd0e010783d0502b6456e
  | 5, 0 => 0x7762ef7e7752a99975549dc473f5a7487392590773867b0672a26b346f35a4b96db1282f6d36b2406b71363b6a3d64cb6946c7bd67eb0b3567665bc15fb8a6055f42b7935df7025d57380d55556eef82543ebfe053f2f233534822d24aeb0cad4a3aafb6495cb40246117bc345b3e2f644e3ccec43ef7a223cd8bc723acff30538c1a14b38ac6a5937801ee73661da0233eb0d21330268e13217da373006187c2f4ce1692e824b862b4ae6582ae857982926bd5727d0c2a927c3567e26f4fc5124ca090923d36bfb23b239f8218cb7a119cf5bd117a12a3011b9c9270e5810340c0e929d0b1881fb091ed4b60854d8be0813ea4f0577b0eb04714961009e3c06
  | 5, 1 => 0xd3d90fbfd1a4488dd192f518d0e135acce57fb1bcb3bb59bca5e0c7aca328ef0c9d566f8c8e4b472c6b892dfc5ee96e7c44af97ec0561316bfc4024bbf34053ebe37fa2fb8595630b7ec7471b7cc86f3b51a03a3b4a9007bb493d252b433ea05add77812acd9b783ab5a3a7aab390086aa97a8ecaa876307a8895732a7837d10a58e3c18a10290e4a05d44349fded0799ee501309eaa5b909a67a9a39788692e9743dc0896a501b79679e01095ae64a994a64b66929525a291bce493913cbd078f4a06228ec343588e034d2a8baa547f8b84d78588e49f598857d01c884eeea78780c7fb85c859d984bf332e8189c443817ded497f182b2d7a71b42c79c0a97c
  | 5, 2 => 0xffd82a92feff6e02fe62a9eafbd62f81facfddecfabf9807fa8d5f65f8c18c32f730250af69a2bdcf240a133f2154564eb9ba22ae86404ffe5522c3be48eba7ae14bf821e1109d67e05528a5debbddbdde9304b1dbed3bd2dacf76f2d941546fd4369f1a
  | 6, 0 => 0x43bd36204377121c41c4e54440180efd3efa483f3e68ca9d3bd8c2aa3adc933338df753537e8d82735fa1eab353b4ef334ec67c23485ec76320a342831d4b28031a48ecd2f061eb42ea51b152dbe91352c5e8c5d2babcda02b3ab83b2b3132c3293cd6652879bb7b2826c38f27b583fd2759ff1526f346c026c523422627820a260b3535254cebe223ba810b2338359e2324783e225049f321944a1520a6c4b31f4b03c71f3caa081d6280541cf2b0081be875bd1bb7b1301ba5e9e21a89ccf81951d696187c0be7153c135015328dd80eba6fac0d7b70380c640bd30c63ee900b774224095a6cda087421500806438c062d6bb7048b280d03cb1e610159d1d5
  | 6, 1 => 0x8738410686e0b68085499d58841f21b383db9f6d7e3f04817d2887a67c2f5f037bacb04e7b45b70c7b1a95657a5f5fe37a4f19fe79f9483879eb2fb879aa470978510e2977a239ea76258d7a7586329a74a02f7473cd701e716c608b71399c1b7024d30c6fa636df6ec4ce346e60441f6bb140056a8d05666821213067358bf164e03a7f63faa34d6365354d632306d961b331c461a2ebdf60c80c6860b5e2175fa4e00a5df7025d5b059c2157ee725257b29b0c57a255275798cfaf57380d55572a3ad455a449525596fb6c551612a5543ebfe0534822d2529263ed51d76795510900ec4de77d124c93ebb04c576101494412a846f169e446a1cbe0458563d6
  | 6, 2 => 0xbbaad95dbb37aaadb9c319b6b9810f83b8595630b83cbd2eb6a84430b662937ab53d10b0b4be542fb44cd2abb433ea05b4141862b401642fb39fddf2b393d88ab2771baab23ef9d3b0753b33ae9d45baae66e979ae3c2676aa8f4c3caa4c3bf3a9a1d130a9356053a8e9d731a716f0c1a7047a4ea6712b09a660e524a63b682aa557716ea54359cda462d94fa30e60c1a271908fa08b3c129f7259fc9eaa5b909d6bddf89d12e0979cfa0b859c4054e89c347dee9be856d19a5e3db299ddc60597f35ff796db129895a507ef94527309935048459267c2139249d672918de1a39184d825903cc33f8e3d0bab8dd615a88d6037328b01ad9d8a4dddb28a382278
  | 6, 3 => 0xfe49da5efcfab673fc0288c6fa8717e3f944128ef90acbf0f883e4aaf8596b49f79a9562f5fa1a61f519dd10f2db931cefc7f331ee476d15edf84320ecf58e13ec3bca35eb0f7b3eea23b14ce97d3298e5c75c79e5bdd701e48eba7ae05280a9de5f2465dce5b67adc3f5ac0db97cad8da0d8518d9c5cecbd5167136d2a30516d2831798d124f02bcf7fb46ecf538750ce19c9ceca35655ac9cf5bb7c80631dac5ee96e7c3c729e0c2ca7b6fc08df127c044ccbdbfed88b2be95a0dabe37fa2fbd1595acbc14713a
  | 7, 0 => 0xd124f02bc3c729e0aa8f4c3ca8e9d731a716f0c1903cc33f71399c1b63faa34d3bd8c2aa37e8d8272dbe91351f3caa08153c135015328dd8048b280d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8e3
  | 4, 0 => 0x8cc8a32e38c1880
  | 5, 0 => 0x84c5478d62910870861cc44234141d0186c75c06617630215522c18c780a05209888048b4525a06402c758608b352094
  | 5, 1 => 0x8232ca1c704d45208908a2cd1414c444675c08649884c54712331100000d0cb44c5c03e011a2d3352641612644107299
  | 5, 2 => 0x127460e130655d4c71130060162c28c41802ce
  | 6, 0 => 0x18444478200400004d0590581820800823463c31110480810845c10834821040480c400600010010348001f482300000
  | 6, 1 => 0x1820c300c0810cb46130d0c45520440c20802c40822130577440c01136411010831132c100410100100704708410b004
  | 6, 2 => 0x160104f1010431040442c200d10110f0040040000444cd0c4119017040098044104081200092100040044097040041
  | 6, 3 => 0x44f0970c410160200364400b0c000c65100a0020810074531001c01010c20000c61023051c2
  | 7, 0 => 0x40041100101040104000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_134 roots_134 6 s ws hint
  | 1 => checkCutEntry dom_330 roots_330 6 s ws hint
  | 2 => checkCutEntry dom_510 roots_510 5 s ws hint
  | 3 => checkCutEntry dom_546 roots_546 5 s ws hint
  | 4 => checkCutEntry dom_573 roots_573 6 s ws hint
  | 5 => checkCutEntry dom_582 roots_582 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_583 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_134 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_330 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_510 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_546 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_573 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_582 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_583 goalM u ys) : RunD dom_583 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_583 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 101 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 101 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 164 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 164 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 20 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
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
def RootG (s : Nat) := ((roots_583.map (· &&& dom_583)).sublists.all
  (rootCheck dom_583 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_583 roots_583 goal_583 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_583

theorem low_583 : Lower dom_583 roots_583 goal_583 9 := S_583.noCircuit

def dom_584 : Nat := 0xffffffffffffffff
def goal_584 : Nat := 0xf333f702ffff0a0a
def roots_584 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_584 : Lower dom_584 roots_584 goal_584 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_583

def dom_585 : Nat := 0xffffffffffffffff
def goal_585 : Nat := 0xf333f702ffff0a0a
def roots_585 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_585
def pairsG : List (Nat × Nat) := [(4, 20), (32, 40), (8, 40), (14, 30), (59, 63), (5, 21), (15, 31), (0, 1), (2, 18), (43, 47), (34, 42), (54, 62), (10, 11), (12, 28), (32, 48), (6, 22), (10, 42), (37, 45), (14, 46), (0, 16), (36, 44), (2, 3), (13, 45), (8, 24), (38, 46), (15, 47), (55, 63), (37, 53), (12, 44), (32, 33), (7, 23), (36, 52), (58, 62), (39, 47), (13, 29), (8, 9), (10, 26), (50, 18), (43, 41), (51, 19), (54, 52), (37, 33), (59, 27), (43, 11), (58, 42), (35, 33), (55, 53), (54, 22), (43, 42), (7, 3), (58, 56), (13, 9), (59, 57), (35, 3), (5, 1), (15, 11), (55, 23), (50, 48), (51, 49), (58, 26), (36, 60), (0, 9), (12, 29), (58, 63), (0, 18), (2, 19), (13, 61), (10, 46), (32, 49), (37, 47), (6, 30), (34, 46), (12, 60), (51, 63), (32, 44), (8, 26), (43, 63), (8, 44), (10, 27), (7, 31), (4, 28), (12, 46), (35, 47), (2, 11), (38, 62), (14, 31), (5, 53), (0, 24), (0, 33), (36, 45), (36, 46), (2, 42), (8, 25), (12, 45), (0, 20), (13, 31), (32, 52), (14, 62), (8, 56), (5, 23), (6, 46), (8, 11), (54, 63), (36, 53), (10, 30), (32, 56), (4, 22), (5, 45), (8, 42), (6, 23), (0, 3), (7, 47), (0, 48), (4, 44), (32, 42), (39, 63), (50, 62), (32, 41), (8, 28), (14, 47), (0, 17), (4, 21), (15, 63), (2, 22), (8, 41), (12, 30), (13, 47), (0, 40)]
def r1sG : List Nat := [0x4, 0x20, 0x8, 0xe, 0x3b, 0x5, 0xf, 0x0, 0x2, 0x2b, 0x22, 0x36, 0xa, 0xc, 0x20, 0x6, 0xa, 0x25, 0xe, 0x0, 0x24, 0x2, 0xd, 0x8, 0x26, 0xf, 0x37, 0x25, 0xc, 0x20, 0x7, 0x24, 0x3a, 0x27, 0xd, 0x8, 0xa, 0x32, 0x2b, 0x33, 0x36, 0x25, 0x3b, 0x2b, 0x3a, 0x23, 0x37, 0x36, 0x2b, 0x7, 0x3a, 0xd, 0x3b, 0x23, 0x5, 0xf, 0x37, 0x32, 0x33, 0x3a, 0x24, 0x0, 0xc, 0x3a, 0x0, 0x2, 0xd, 0xa, 0x20, 0x25, 0x6, 0x22, 0xc, 0x33, 0x20, 0x8, 0x2b, 0x8, 0xa, 0x7, 0x4, 0xc, 0x23, 0x2, 0x26, 0xe, 0x5, 0x0, 0x0, 0x24, 0x24, 0x2, 0x8, 0xc, 0x0, 0xd, 0x20, 0xe, 0x8, 0x5, 0x6, 0x8, 0x36, 0x24, 0xa, 0x20, 0x4, 0x5, 0x8, 0x6, 0x0, 0x7, 0x0, 0x4, 0x20, 0x27, 0x32, 0x20, 0x8, 0xe, 0x0, 0x4, 0xf, 0x2, 0x8, 0xc, 0xd, 0x0]
def r2sG : List Nat := [0x14, 0x28, 0x28, 0x1e, 0x3f, 0x15, 0x1f, 0x1, 0x12, 0x2f, 0x2a, 0x3e, 0xb, 0x1c, 0x30, 0x16, 0x2a, 0x2d, 0x2e, 0x10, 0x2c, 0x3, 0x2d, 0x18, 0x2e, 0x2f, 0x3f, 0x35, 0x2c, 0x21, 0x17, 0x34, 0x3e, 0x2f, 0x1d, 0x9, 0x1a, 0x12, 0x29, 0x13, 0x34, 0x21, 0x1b, 0xb, 0x2a, 0x21, 0x35, 0x16, 0x2a, 0x3, 0x38, 0x9, 0x39, 0x3, 0x1, 0xb, 0x17, 0x30, 0x31, 0x1a, 0x3c, 0x9, 0x1d, 0x3f, 0x12, 0x13, 0x3d, 0x2e, 0x31, 0x2f, 0x1e, 0x2e, 0x3c, 0x3f, 0x2c, 0x1a, 0x3f, 0x2c, 0x1b, 0x1f, 0x1c, 0x2e, 0x2f, 0xb, 0x3e, 0x1f, 0x35, 0x18, 0x21, 0x2d, 0x2e, 0x2a, 0x19, 0x2d, 0x14, 0x1f, 0x34, 0x3e, 0x38, 0x17, 0x2e, 0xb, 0x3f, 0x35, 0x1e, 0x38, 0x16, 0x2d, 0x2a, 0x17, 0x3, 0x2f, 0x30, 0x2c, 0x2a, 0x3f, 0x3e, 0x29, 0x1c, 0x2f, 0x11, 0x15, 0x3f, 0x16, 0x29, 0x1e, 0x2f, 0x28]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0xd0d0d010101]
def goalM : Nat := goal_585 &&& dom_585
def NN : Nat → Nat
  | 4 => 8
  | 5 => 57
  | 6 => 92
  | 7 => 134
  | 8 => 63
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeb6bd052eb698e51688fcd7f5ea4c2ca5dd16006559185aa215a2ddc15ece1f5
  | 5, 0 => 0xf791bf48f6be5c84ed585731e683259ae2c1063ad7ea9c51d628e6ddccc2e18ac994c56ec5090311b83ff497b83db296ac8f0a52a51f12f7a28d89ffa1fc3ec7a1f9fcc69a8c476c9a8a056b969dd855938cb49e8c64703e8c1cbd438b996b3e8458ccd084568acf84064b4b75e942a76e5622b46de5be136da8f11b6b03f59766529e2063c3572963c115285f3df5975d949ef0565bd2f65624a7955553cd00550a21514d50486c4637b1d33b2b42002b78e70f2aa5844b2364e5dd2362a3dc1f5bb7521b27462615c8be781535313f14f55bb41461ce7b0dc539e40cf1d7200b8f5661
  | 6, 0 => 0xb54825bab382c8d7acde7184a7d54439a3ad2e229d7534c89d13f61898ebe0019668e9b396053d6d94c2127c947567b691dd27568f170df78dfd058b896a62bb8942c360886f609c85f980f7833bb76a80b8c11c802533e37ee725387c4d70a67c2cfebf7b9971867b3832d67a68a22278b53c8874ec75c174297a2b70a3ede66ddde67d5f3c4d2a5738c8964fa6e74d4a9dede43d6089e83add939a3796ddf736369d2e335dbd2c32fc7e7c3026e69c2f1171a62bedc5d129cb2fe027ef3df4232ff73b209c9c731d2defd31609d0e816078ee7143ced62139773b7133635070f0e1ef00efd143c0cec416b0c277c5c0ad4fe2507ff6645079a46bf057c4a10
  | 6, 1 => 0xf95df659f524d58ef4149a91f24f3daef1bbb075f15a71c5ef86631eeeb3005aed2150faeb2f9404eb0eb4b0ea4bb91ae963478fe1d0279cd898f3bfd55e8c19d22d3e50d1a23111ceb359cdcd5b0785cc35ed29c8cdd1e8c7a4a122c4c5f5cec1749f08c043cfa4ba04a7adb93516f9
  | 7, 0 => 0x6eac48236cd7fb416a44d0bb69716f05696e78c4689eda76678e9f7965c9429665b9e4e560e5b794605c2bfe5f83829a5dadfbca5c4539315aef23a758c5e6805874c9ef52afc2575237fd6952267abf51bb968e4ee5feae48d89101486c40614266f78e40437f4a3f5b35893de7b2553d1d40f439ae918a3931440c3901216d3582312933bdd48c30d3ff152e55d47d2caf1be12ab9c23325b75869251356ce2352cdb5222b079121701c681ff874121ea89fbe1e69adb71b3609e11acb729918917f94182077a41769b9701747ce4016ef6e791182c6e9110db5a0103915950eeac9300b1ef59b0ad676db077bbb3505a7c763020eb2de01770a73001528ba
  | 7, 1 => 0xf432c604f3c753a4f22dc195efa703a7e9060583e646e1f7e2a3a791e1f74cd8e157eb65dc66fa25dc15be7adb5796e8d92ea3f0d8c3bfbfd7bcbfb8d2b65212d286c187d2677820d16ca0bec7c57366c6af14d6c5c82ef5bf4006dbbeb104f9bcc3dd08b780cfbbb758a4ccb0f8a7a1b08bd20baed822e5ae7a07f8acbf819aacbab3a3aba47018a9114592a76b4f4da658ecc3a63759809e8eb1179e4ff7719afd8f8d9aeb76b19a67f33797925b579563fa099416a15b91e192369061903f8eb3be838cba16758aa2abe88a7a9db88952d7948916dc0f87e29fff87a505d880f9d38c7b144ba7788c2ff5763767a9742fc6e5728a496371fe46de70e541f0
  | 7, 2 => 0xff945926ff570128fce467a3fc8bca0cf713d73ff6b5bc52
  | 8, 0 => 0xfdf4a2a0fb1f0ac0f303c3f4ebc5bbfbe6044e4bde9c7c68d7fdd228d5994774d175aa0ecad7f953c98e47ffc629c73fb5e0fc76b4552c9db3bd8432a8fc3611a60dcd63a02c3f059b4c7f42988d5bb696ccd29d956af0e494ea215094acc95294213f9090c13cd38c0b847c8b9a7c8c8ac1d328878389bf84fccbd183b31a7d60c081b75a9a33624cae6cf64b36c4a043cfd02242a809fe40fa38423cc117773a2919be32ba0bc32b5379482ad2a9b42472ac89225227cd21f40ce01f1e75001cc1ea541c8b4a7a1ae5543519b15e68174164871444561111c9fc590de1f81f0d359d660b8d2fd30b0c603f07540f08046cf47e0402104d022dc36b
  | 9, 0 => 0xf61649e1d43a869fc68acfd0c0a94172c02871deb749d50ab4743d2ab03b1c5f49134c5c44efaef63e51fe3b3d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xcad80e4cad80f4fb28524cad80d4b604464ba24464cad7114c6f80f4
  | 5, 0 => 0xcae4d1017eba34465b698111d7ecad84d5fad851197eba13865fae84f197ec704cf5fb1ba4357eca13485fb2ba0357e8512065fae8111972ba13405ba1446017eca14085
  | 5, 1 => 0xfb2b9d3d7ec6d4cf5fb2751217ec533c85cae751017ecae6cd5fb2b534571b933c05fb2b93397ecae4cf5fb2b9d317ec7080f5c6d80e2971c213c05fb24d1217ec6148f5
  | 5, 2 => 0xb605d11d7ecad84e5fb2b613d7ec603c85c613c8017eca13c85fb2ba0397ecae80f5cae84e0172ba13c05fae84d197eca04485fae85019728512005fb2b5d457ecae74e5
  | 5, 3 => 0x3ecae74d5fae751197ecae7505fb2b95457ec6f84f5fb2b9c457eb934465fb2b934171b6034a5
  | 6, 0 => 0xfb1b6138a603ec613c85fb1ba89d7603ecae84e503ecae84f5fb5cee9e16fa99e02076c699d32006fb1b694d169d84c81c06fb1ba038a6a678481c06fad6134476fada61447603eca14485c6e84e2806
  | 6, 1 => 0xfb2c614486fa75d32076ba75d31c06fb2c6e7516fb1ba74cf6fae5d34476fae84d2876fb1a604486fbac6ea186fa06112076c584d12006c698512006fb2c6e4d168584481c06fb5d2e9e16fb5c6ea276
  | 6, 2 => 0x3ecae84d503eba14465d71b934406fb15d34486fb184d2886fb1ba034a6fb5cee8516fb2c6e84e6fa15d12076fae8174476c6e5d34406fae4d12876c6e84d2806fad9d74c76ba15d11c06fb2ba14466
  | 6, 3 => 0xfb1b9344f6faea534476fb2bab8516d719d32006fb5c6d4d16fa78172076c675d32006fb1b574d16fb1b6134a69e15c81c06fb2ba17516fb5d2e8516fad8574476faea276076fb5c534486fb19e13c86
  | 6, 4 => 0x3ecae751503ec6e4cf5fb1b9b34a6fa99d32076fb2ba1691603ec7084f5fb1b9338a6ba99d31c06fb5c60448603ecae4d15fae84e2876d718512006fb18174486fb14d12886c615d12006fa144a2076
  | 6, 5 => 0xfb1a534486f984d12076fb18513c86fa98512076faea604476c6ea534406fb2c6e84d6fb1ba14466b984d11c06fb1ba168f6fada674c76ba98511c06
  | 7, 0 => 0x3ec675d321be9e16582077fb1ba15d139fec676134487fb8db1ba785c0fa78572076fb1ba99e17dfe9e16112077fb1ba785709fef3ac6e8597fb5c6e85a45feeb1ba16577fb3c6e85845feeb1ba6613703ed71b9345bec6e85a5d17
  | 7, 1 => 0x3ec615d12180fb1b9344a6fb1ba17d845fec6e9a1602703eba144a1dbed71ba784d7fb1ba761339fef3ac67848703ed719d321bed71ba144e7fbac6785721fec6e9e15cd7fae9e160e1dfec6e9e16147fb4c6e85845fec6e9e16097
  | 7, 2 => 0xfae9e15d11dfec6785f6087faea6785a1dfee71ba76137fb1bac9d84dfec6eb299e1703eba99d31d80fb1ba89d86fb185844d21c0fb5c614486fb1ba16112dfec6ea678567fb1ba169129feba78585877fb1ba79617dfeeb1ba160d7
  | 7, 3 => 0xfb1bac85845c0fb1ba94d16fb5c6e9d345fec6e9e16057fb1baa9e15dc0fae613447603ec6e8513d80faea614476fbdc6e9e161fec6e9e16017fae9e16571dfec6e9d74d17fb1ba161645fedf1ba78577fae9e66131dfeeb1ba99d37
  | 7, 4 => 0x3ec699d321bef3ac6e9a17fb1ba15d135c0fa76132076fae85844e1dfeeb1ba68577fb1ba761309c0fa99e1207603ec6e84e298003ecae8515fbac6e61345fec6ea616917fb5c6eaa785c0fb18512886fae85a6111dfec6e9e17987
  | 7, 5 => 0xfb1ba165809c0fb1a614486fb5c6785121c0fa16112076fbbe71ba785fec678595c87fbcc6e9e17dfec678574487fb3c6e9e161fec6e9e17d77fbac6761321feeb1a678487fb5c6e85135c003ec6e84f5fae9e160d1dfec6e61344e7
  | 7, 6 => 0xfb5c6e9e159fedf1ba99e17fae9d84d11dfec6e9e15d67fb19e160809feeb1ba160e7fbac6165821fec6e9e16047fb1ba78580dfed71ba784e7fbac6161121fed719e16487fb4c6e9e161fedb19e1608703ec584d121bec6e9e15ce7
  | 7, 7 => 0x3ec6e84d29bed71ba79937fb7c6e85845c0fae8574476fb1ba79974dfef3ac6e9d37fbac6e9d74dfeba79a15c7703ecb1ba145bef31bac9e17fae9e16971dfebaa9e16077fb9c6e9e15dfec6eb278577fb19e160d21c0fae9d74c76
  | 7, 8 => 0xfbac6e85745fec6eaa1611703ec6e9e13dbeba16113477fb6c6e9e15dc0fb1b974d16
  | 8, 0 => 0xfb1ba98516fbac6e9e17d8803ed71ba78517000fae858447603ec6e9e16577fbac6e9e1698803ec6e9e6613703ec6e9e15d1703eeb1ba7613703eba79a1607703ec6ea6785a703eeb1ba99e1703eba785a607703ee71ba7858703ec6eb278587000fb1ba99d36
  | 8, 1 => 0x3eba78584477000fb18584486fbac6eb27858803eeb19e1608703ec6e9e160d7000fb19d84c8603ec6e85844e7000fb1a678486000fa7858207603ec6e9e1602703eeb1ba1658703ec6e85a611703eeb1ba1611703ed71ba7859703edb1ba78587000fb1b984d16
  | 8, 2 => 0xfb1ba15d1603ed71ba79a1703ed71ba785a703ec6e9e6857703ef3ac6e9e17000fb5c6e9d3603ec6e9e1697703eeb1ba7857703ec6eaa78587fb1ba785a6118fbac6e9e16028000fb1ba75d3603eba7859607703ec6e9d84d1703edf1ba78587000fae9e15c76
  | 8, 3 => 0xfae9d84c76000faea67847603ec6e9e16167fb1baa9e16988000fb1ba144a6fb7c6e9e1698803ec6e9e160e7000fb5c67848603ec678596087000fb19e15c8603ec67858448703ec6e9e17d8703ec6e85844d703eeb1ba68587000fb5c6e8516
  | 9, 0 => 0x3ec678582180fb1ba16116fb1ba79a161fec6e9e16987fbac6e9e161c0fb1ba7613603ec6ea678580fae9e1607603ed71ba785bec6e9e1658703ec6e9e15dbec6e9e16117
  | 10, 0 => 0xfb1ba78586
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0a0a0f0f0a0a0f000f000f000f000c0c0c0c0c0c0c0c0c0c08080c0c08080c000c000c000c000a0a0a0a0a0a0a0a030f030f030f030f00ff00ff00ff00ff0000ffff0000ffff0000f5f50000f5f500003f3f00003f3f000033ff000033ff00000fff00000fff00000f0f00000f0f00000c0c00000c0c00000000ffffffff
  | 1 => 0xccccc0c0ccccc0c0ccccc000ccccc000cccc0808cccc0808cccc080800000000cccc0000cccc0000cc00cc00cc00cc00c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa555555555555555533ff33ff33ff33ff3333f7f73333f7f733333f3f33333f3f33333333333333330fff0aff0fff0aff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 2 => 0xff0fff0a00000000ff00ff00ff00ff00ff00ff0000000000ff00f000ff00f000ff000a00ff000a00fcf0fcf0fcf0fcf0fafafafafafafafaf333f333f333f333f0f0f0f0f0f0f0f0f000f000f000f000eeeeeaeaeeeeeaeacece0a0acece0a0accccfdfdccccfdfdccccfdfd00000000cccccccccccccccccccccccc00000000
  | 3 => 0xffffffff00000000fffffcf0fffffcf0fffffafafffffafafffffaaafffffaaafffff0f0fffff0f0fffff000fffff000ffffeaeaffffeaeaffffcc00ffffcc00ffffc0c0ffffc0c0ffffaaaaffffaaaaffff0f00ffff0f00ffff0c0cffff0c0cffff0a0affff0a0affff0000ffff0000ff0fff0aff0fff0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x100000000412008e353ce100000210104011241000780888151c590081121408100100080c528a8e353cf10021171000100000000412008e353ce100000210000001000000500888151c5100011210000000000004120004312cc00000021099755225598c2e93262020a820a845868b3feed94fdd86f33762e3a2ed3acda3ffefffbffffffdff70eb2a5efbfff7efffefffbffffbedff70ca021efbfff5effb675fadffcf7dbf70692a5cb8fb77a7fb6ffebdffdfadf7706a220ef9fae5a79b6fffbd5fddfcfb30632a5ae9bbd7a799655325598c7c9b2021285820a9578608000100080c508a0021285000211700ffc3fd3ef9ebe94f60ca001c52edb1ed
  | 1 => 0x498a052003082408f96d5a34704885804900042002002008f94d5a10604085800100040000412008f35fde104000a1000100040000412008f35fde104000a1000100040000002008f14d5a104000810048001020020500888951c51020512580488a052003080400182c10247048848440888088044922405fb6ec64e420270bbf777f77fbb6ddbfa049139b1bdfd8ffb7ffefdffdfaff7776ae3aefdfaeda7ffefffbffffbedff70ca021efbfff5effb675fadffcf7dbf70692a5cb8fb77a7f3675eadf7c32d357048020cb8da60a78b3feed94fdd96f3bf77ffe3ed3acfb399755325598c7e9bae353cf920a9579600340201000416908e353ce120004612
  | 2 => 0x100000000412008e353ce10000021074c01126b022790cc89d1c5d12c5325c000000000000100088151c410000021064800002a0220104c89c140512442058000000000000100088151c4100000210668aaddaa673d16cd9dfdf57df57ba79668aacdaa677936455fbefc6df56aa79f7e75eaff7e32d3570c8020cbade60ef668aacdaa673816451cac306df56a86964800002a022010440880004124420484498a85a807492648fffffe74f468a7800100040000412008f35fde104000a10ffffffffffffffffffffffffffffffff003c02c1061416b09f35ffe3ad124e120c98a152083cd2ca8fb7fdf347259f5800180040001412808f35fde305000e10
  | 3 => 0x3c02c1061416b09f35ffe3ad124e12669aaddaa673d36cdfdfdff7df57ba79669aacdaa6779364dfffffe7df56aa796498884aa0669324cfffffe75e462a78669aacdaa6738364dfded7a7df56a87964900042a0220304cf9cd5a5164428584498a85a807492648fffffe74f468a7804900142002052088f95ddf106051a580498a052003082408f96d5a34704885844188848804492248fffffe74e420a701050116410007a088f15ddf904811a1408100140080c528a8f35fdf104211f1000100040000412008f35fde104000a1000100040000002008f14d5a10400081074d01126b0267b0ccebd3cfd12c5325c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x11214224118848132efe2ef820a851809024122418884800289d1c5800811406000450200808480308a31cb000211500000040200008480308a20cb000201100000410200808480008811c1000011400112040201108401224fa2ec8202010809121420411800013267e22e820a841860b016489414000130762e3a0e828c1a1d0a6d8302f0e24a820eb3a4a33771686c08698102e0624a80001100213570606902658202b08240020eb3a48307314869022480023002400206a224830720086902450200908000020eb3a4820211486902450200908000020eb3a4820211486000450200808000000a31800002114002b406528d0a9c84369ea8cbc40a8b1e9
  | 1 => 0x6c98a55a8436daeb890084b347048b586c98a55a8436daeb890084b347048b582c18656a8038da4389a28cb144209958041800420010120080000001040008102c18254a8030da43890084b144008958649c91728c3edae888811c1307051e586c98a55a843692e88100800347048a5857a8e8e8b36cd236e5fa6ece6e6212f0a85717174c932dc91a059131919ded0f9b636e8d73c12517777ee3ecf8fae1a7d3e79a957fc725bc765d734ebbdf66a793675aa57bc9251476ff7b4cb8fb74a793630a8573c12514765c634cb8da60a71b2166ad51c848132ffeeff8e8a8d1a191255224198848132eff3ef820a9558690251204090000100615324020014406
  | 2 => 0xd4bf9a562f1637bc9615324337574e16f4fe9b76bebfffecf89d1c5f17d73e5ed4be9a562e1637ac9015104317570e1664da8b56b6b7ffecd814041717d62a583478036690b9db44f89c0c5d048038586edebdfbee7fffecd981dd17df57be797ffaedfbf77ff7fef5faefcfff76baf9f7fb8bd7f7f7b7fcf65c634fbfde6aff6edaaddbe677b7ecd100c107df56aa7964da8952a637b7ecd000000717562a587fb8edfab77edaffedfaeeff6f669bf83d38656a9138da53adfaaef9642099d8ec9efd7aae3efeeb89a39cb357779f5ec49e98522e1636a88001100317570e166c9cf57a8c3edaeb89a39cb347259f58449c90520c1612a88001100307050e10
  | 3 => 0xd4bf9ad72f5637bc96157343bf574e166fdfbffffeffffffdf95ddb7dfdfff797ffbeffff7fffffffffeeffffffefbf97ffbeffff7fffffffffeeffffffefbf96fdbafdff6f7ffffdf14c5b7dfdeeb796fdbafdff6f7ffffdf14c5b7dfdeeb797ff9effff7ffdbfffffeefffefeefbf96fddb7ffdcffdbffdf95ddb7cf8dff796fd9a7dfd4f7dbffdf14c5b7cf8ceb797ff9efeff3fddb77fffeefffeeeafbf9bf7d37efd8f9db57ff9dddfdcc89fd7f2f5d77efd8f9db57dfb7ddb5cca9fd793f7967efd1f9db57fffeeffdeca8f9f92f5927cfd0f1db57df14c5b5cc88e979f5ffdb76bfbffffffeff3eff37ff7fde
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083800000084180000004206000000210200000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x4883000000204040000010200000000610900000030840000001841c000000c20c0000006103000000308100000018404000000c200000000510200000020808000001040000000042120000002108
  | 2 => 0x708000000034418000001a206000000d1020000006080000000284240000014210000000a10700000050830000002840c0000014204000000a10100000050800000002442400000122100000009107
  | 3 => 0x24083800001204180000090204000004810100000240800000004842400000242100000011109000000888400000038424000001c210000000e10700000070830000003840c000001c204000000e101
  | 4 => 0x460840000023041c00000a22120000050109000002688300000134408000009a202000004d100000002608480000130420000009820e000004910900000248830000012440800000902120000048108
  | 5 => 0xc01100000021208040001090400000081220900004071048000203881c000100c412000080620700000688848000034042400001222120000091108000004688480000234418000011a204000008c109
  | 6 => 0x120510400009028818000480c41000024062060000c0910480006038824000301c40e000180d2030000c0690100006024824000301240e00018052020000c011040000600881800030044040001802201
  | 7 => 0x14031048000a018820000500c40e000280620600014031010000a018804000500c400000280520200014021000000a0088240005004410000280220700014011030000a00880800050044020002802200
  | 8 => 0x1c021000000e008820000700440c00038022020001c011008000e008800000681440c000340620600014091048000a044824000501c412000280e20700014069018000a03480800050124120002809207
  | 9 => 0x1c241000000e028820000701440c000380a2020001c051008000e028800000701241200038092080001c049038000e024818000700c41000038062060001c031010000e018804000700c4000003805202
  | 10 => 0x240710400012028820000901241200048092080002403104000120088200008918410000444c208000222410400011038824000881c410000440a20800022031048001101882000070904100003848201
  | 11 => 0x300510480016244820000b098410000584c2000002a4890400015134808000a09a400000500a208000280510380014028818000a00c40400050062000002446104000121308200009090410000480e209
  | 12 => 0xb04690480058038824002c014412001540e200000aa0510000055008800002a122410001500a208000a8051038004d12080400260144100013009208000980110400048008820000d0124120006491209
  | 13 => 0x12a0110380094134804004a00c400002448c2090012246104000911208240048890410002440e208001220510400091024820004880c410002440220800118031040008c008820002c1a24120016091209
  | 14 => 0x1b005104800d8018824006a81240c0035091208001a805104000d1130824004c9a04120026450209001320910480099038824004c80c41200260d1209001302890480095130820004a80c40c0025406201
  | 15 => 0xc014071840600a038c1c300500c6101802806307002324610480119120824008c8144120046409209002300510480115230820008a89841000454482080022a04904000d8244824006c0a24120036049209
  | 16 => 0x8c8280518436414028c1db20a01460cd9050063024e8340898497119028c24b80d118612580500a3070f2320498487809048c243c0481c6121e024063090e014091848700a038c24380500c6121802812308
  | 17 => 0x674d0024c273a280126139c02811309ac9180318456402120c02b008814611580340a306ac00c0698147418028c263a0481c6131d02406309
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
  | 5 => 48
  | 6 => 344
  | 7 => 1471
  | 8 => 549
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc256eadf6fdc7b2f5b67d16f0eef9afee2ecf86edd5b87fecb001a0e1d0279ce0c218e2d6fc49a1d2fd3ac4cd3053b5c8cdd1e8c2cf4439a760d4c1a28fcc00a1f5a40b9cf00ee99416a15b8294eeb67eb90fb97b144ba767476a095f07e9de5e239a125a221d8953931e9d514601d538dc9cde3607b42533fd6dfa287af532215f870c209c9c731dc528c61d055e71184cfea715bae3d412bcfc7311c9af9b079a46bf0734a20f06d80e3305b25754054cc9170311920b02d8a16c02659d43
  | 6, 0 => 0x32c9a0cc3298687330a42b832caf1be12c69993c2adb04ef2a9b4ae52928827e291d6d442802b8fb26edde9b267ef10a25593a2b23db9a0323b4242b238c923a21f40ce021a84b1b20528c9b20090f3a1fc91a6e1f1e75001e06cafd1d4a6f561c34b9fa1bbda2e91b2342701ae554351a97ec0a19201d8a189917df1885681316157d22153a92c61353169c1250d7651241489110f8acba1079159a106a13d10fbe6a4c0f06c4770e46e5cc0d84ea0a0d7fcea40cf03a770ccad1b70ad9444f0a4540ec09c4c328098e3f75088056db07e0118d07b4d75d0706b98606c6c4ba05ae085d043d125d02eac11802b19481029de1dd028424ba022dc36b0068fbb9
  | 6, 1 => 0x60c081b75d795a565cbac17e5b18a40e5ae640025a06d0b75935cd4f58e91fff58c9254358c5bb2358bbb2a15877eeb4586a75a5585d544f5810769b58062fe557a0044455ae96fc559997ce543c1dca543154da53fa0583528159675101bdf05076c60e501ecdd64f891a084f234c1d4e8adf234b97468e4aed48db4a33b8c74a00eacc4821d8094792b3b74742036c464e8eec451a7cea43dd5aa343cfd022438f3539422ad83241f538a141ec4c4541050eaf40fa384240920eb63edd1e503e9d42563dc055a73d9e981e3cee85ae3cc117773bf8d4763a6ff75939fb5db839256b8f37b2e42e364cc50a35dfcd0334110c5b33bdd48c332e1c4133062eb7
  | 6, 2 => 0x87f561158787d1e386ee4ce08679eb118640ed538543b48384fccbd183ca5560838e0f148280c95f8166de277fbc7de47f5e838d7f3234a87f095b497ed5552f7dacff177d8a11e37c6b0cf57c4b2ea57b144ba77aa4e8857a9cf59879ec39dd79310cb578c7d28f7830bf1a77d749e5778a5a3e76adb38f767f59057623b39075bd173275b4b53b74ef3043742c9cd572e266bd72dd8132728a496371fa9118717a4468715faa0370b60f78703ccbbb6f7601886e857c2f6de077986dc8a4106d4a59446cc90c1d6cbac0b96bdebf846bdcae0e6b83af1b69fd9b4b69904ec969791bc2691dc6ae678e9f796715715166427f5765da61e9656a225a62ba2e55
  | 6, 3 => 0xc58b45ccc50d622ac38e5b11c2dca9edc204e40bc19c86e2c10f87cabebe0d85be88f2bbbd09e412bcd666ffbc48e93eba7fbd88b8a189c0b8576359b8404b10b5aec218b5a7430eb3bd8432b3167837b2658473b190c703b1319265b01d9ca7ae396d0fa8fc3611a7514d50a54c759ba51a2f2fa42d8de1a2522414a22099e1a0f3d1909f1a8b529eed709e9ec44d819d101d8a9cad2f799c6a4db39b45186e99b2b4d997959a1a96dceb7296ccd29d94b579b89416a15b9391693f93502ec2924b4ad091dfe1d890ba2af98faebee28eb70aef8da6c10d8d2ef2898ce4943f8c810a2e8c29bc6e8c0b847c898f820a8914237088e9c4bc88d6d58288cd5fa3
  | 6, 4 => 0xeeea117eee117acbed84f15aed2b0135ed0984d7ecabb2a9ec1115fdeb103c5deab3908deaaec470eaa26410e981cf06e97f8d05e92f85eae83449b9e7054334e6a366c2e6044e4be54cfb07e3e211efe3784a24e3781b84e2eb4b0ce24836b6e192f984e157eb65e0ed0eb8df3a5626deb22a41de8d9b80ddf2ace7dd694d81dc56cd99dc374efedbdeffa1dbcd1d99db36c28adac16ef1da8440d9d9a150bfd88cd284d5f3f83bd5994774d54814eed4f23b79d3315ec6d03a4fa0cee53f90cea998c2ce7b33b9cda1110ecd3fc32fcceeb6e5cc22a61bcb67da27cad7f953c9f7ec82c9af27d2c948a5edc9139cb6c90c04c4c85bf6e1c7bcd49ac5a56b87
  | 6, 5 => 0xff96c22bff636231feccf154fe7cb742fe3290dbfe131240fdf4a2a0fce467a3fc383d12fb1f0ac0fa58f6b8f93ef2ddf7be38a9f723d830f70cbfe7f69881caf47b36eff439b9e0f3f0d40bf3aef5e1f3810d58f1bfa95ef18f2838f1112262
  | 7, 0 => 0xf250b2c0ed4fd100e9b4d760e5684bd0daeef0b0d8687440d37803a0d2cb9c10d0fc52b0cea80400cd494d50cd3e9650c3025590c2225300c0600430bff65300bb355150b7c470e0b0f9f020a56f05a0a55a7470a49c2db097f4255095a8d79090422d808c04d1d08b1646c086df8bb0835910108028ac807e0118d07c6446507a1618d073e6337070b6e270694c2350674bcee064a499906487f4b063906bc0626d8910620bd3c05f6b71805c54fb805b2eac5046cf47e0442ee280402104d039d177a039a82b7036355ec0337938c0331cac602dd52e502c79c5c0229321f021dfac801dfe0b301d52560015f401001189fc600c4ead700252651001c45a1
  | 7, 1 => 0x1a939d131a76b50e1a0a201f1a0397ba19ed676819bede9419ac1751196c97d4192f3fd618c7bb8c1836c62e17bc20f017a485a0178cea6b176707ad173ef4c41714a0de16f1fadc165cb2a9161b607615d2977115c20c2115bf0bfb156d36bf14bb851d149a4ea114723660146dd678140984d713fda56313e34d801375f79e133bd655132f46dc13181fe312cf6971129e49aa128fa588128e03961288b046123e5269123d095611c9fc591194d57e1158bc8d11360b0f10ef39b010b8053910a58657109959ad1099544e108dfb0010873aff107db0951069462410663e75105cb296101cf3100fd4c59b0fcf05c80fa5885c0f88b3880f4df9e70f4449ac
  | 7, 2 => 0x25e93e2c2567284e255eaa50255e619c2554eb342543845224aeb589247fc99524073ecf23efb9852379a87f23771acc233fede82305e8be22fc893722e1c08922a39c5a225227cd2228c59021f0ebfc21d6d2582161cccc215d5ec32132c46a212bd5322118d8ca21125065210940e420fe3bd920fbeb1e20dc8f2f20d1d0a420b14afe209f3731209745b220805a1c1fcef5c61fa9b9161f7cd33e1f2f304f1ec8714f1e85d81f1e4340ea1e2327cd1d64beba1d5587171d5498ce1d0fd23a1ca711891c9476741c8b4a7a1c59986f1c44150a1c02e4e51bf4b44a1bb5a1481bb425cf1b5aa7ce1b4f49211adb9ef91ad9f8181ad3b1b61acdea841a9d137b
  | 7, 3 => 0x2f76da822f15f2d72f14219e2ec7b9562e65c3952e4f101d2e41a82b2e013c092dd0a03b2dccac912d7eac952d6e622a2cf7f6d72ceec5e32ceb62442cbfb75d2cb23a1d2cafca952c46bbda2c35d6762c32b39c2c316a892c23b5592c1eace42bd39e862b931ec52b15f77a2ae3339f2abf74ef2a9043e72a88612a2a6bb0532a20277c2a0b41e229b9ad6e2958a92a2920d6ee28e13c0c28c5433128c3a7c3289b69732896df982885da4d2870857728260cdb27f2fc1927df11be27da4ea927d27a5a27c003a927685faa273f0989273eed21273755502735aa022732ef802726dd47270504e826ffdd6726b7a5be2676ef6926144d36260ff32325f197ff
  | 7, 4 => 0x391ab8063902f64c38f9f1d038f267cf38d7a32138c12eb93899b8e1389113b238876712384d6259383ffab6382e8b05382d8f7738019ffe37a11493376a4f69374565e0372044ff370a73e837085ff936e2ed013661bf2536607174362670f83622fc1e35d968a535747c403505559634eea3f034e1759d34bde41134aeaf24346b68ca346473883457b94233addc9633a5c0d633725b2e337098c0332feeab33036e7132e9deb632c69f3432ba0bc33293c87b327517903270438c3202f7a332003b4231eb022d31e82b6831c427d7314db2283107d3ae30d59b57307b487030566f67303247ff302f8f99302c87ea301ff8712ff270ac2ff107542f9cf25b
  | 7, 5 => 0x43b3b5f043b24b3943a70ae543827cda437cd528435b070242fc4e1d42e7690642a809fe4287a39c426262b4422b9d8a4222f01b41f538a141d36a554184918f41588a4440e06b1a40db27b540bd4a3540ba3bb34098e04540811af040479a7c3ff9d5ab3faff2113f6ffd453f1cfa913ef2c9303e6f2ab73e51fe3b3e24e9a83e2424c43e098a5f3e0301fa3dccbcab3d82a2f13d292cba3d084ce73cc0bad23cb7623b3c9c71603c5fea2a3c4b2c0a3c489b433c1fe1e43c0cb9153bed95723bd5fbc93bd23dc43bbb8b303b7705473b6671ed3b22fa393b1437703ac37f653aa0418d3a6372fa3a1fbb533a1afdc03a128970398cf5a23944bdf9391f6c3e
  | 7, 6 => 0x4d737d174ce69ba94cb689f14ca4bd904c9ad3b34c6a27804c3d8b974c2f80744c19d8654bfe37d34bf1bf454bd380b74ba07d3a4b7b89d44b550f714b4480574b4269114b36c4a04b3259c04b17c2144b1336884aacdde34aac3dc34a48e4f94a17bfa749f621b149f1948249a68b814970ab8a49376d6f491466ee49134c5c48fae86848c4501b48b7e811488e0acc486b9cc54860daab485d290d4843f11247ef23c547a798f0477bdf2a473a6d924721384b470552fe46fbf37746da15bd46938be54691e89a4688992245d63c9845d5b36a45bd00e6459604e5458c1b08457ce1024561370c44efaef644e1097444b0b53e4488eff6446609b643bb3ff1
  | 7, 7 => 0x59d8d2e559b16c675946b61458e4233b58c2ef5958b2d825589a9cc45897919d58198bc7581720255813abce57fe0e88579bb54d57106ce856fb2fd856f24f0c56ca6732568b504c566fadcc56654ff456590b955628b19b560409b255f8209255f3a7e155eaa3655580b5de550f9dbf550d954955073dee54ba88d2548cc5b55471d1aa546713a054617bf9544853f65431b23f5400655a530dd6955285773552368d01522c2f29521c351e52084b2c51fbbbb351fb152a51b72dd5513f899f50b5442c5097018b5047ce894fb750c94f7da1224f5a6fd74f50e2df4f4a256c4ee29ddf4ed214934ebdb7684eb0c7724e6859064e2ab54d4e10be834da171e7
  | 7, 8 => 0x6722ad0067068752670425a966e6d34666e46e6666c18c7966621f5f6658320f663349d2660dcd42655e401c655c4e5a6539ae466536ca4465152ad364b7656c64984a856483cd406438425e642ef58163f0400763843d7a6336181062bc2e5c62adb27b626416666245d479622d0e09621984a861d1bb09618bb5536162aa7e60fd5a8260d3573560abf18660abc951609ba7106051bb74602ebcf16013f4555ffb0ddd5fdec53c5fda68865fa64a485f5776295f455d895f2844725f13a1b05e4cfa725e2d95755d6817ed5cd503df5c8704475c8048ac5c7c04cf5c10fc105b6d297d5b60eb4b5b4c7f215b10def85a9cf1fb5a757c235a5fdbb45a1bbdf8
  | 7, 9 => 0x71d3a02871c573ca71b6c75e71ac95c371ab3a6771a437ce7199f78a718d1728717d774a71541dde70be6121700bae0e6fe68a046fd9346f6f43ea976f2d2a5a6f172c546efe08486e991aae6e8f62fd6e7696f56e0d8dc26df0fec26d60d6bf6d36162e6cfc8ce26cd730016c6b07056b9ca6a46b3017626b1d7a1f6b1330b16ad97ffd6ac5e7666ac4e77d6aa568566aa0135d6a9ddd186a86c4cf6a71efd06a38ec4f69de091c69cae70769bc6b2669956f2569904ec96954d60169548d2468ff83c268fcf56368a31cda687be29a6876c815685feaee67f53bd767f04f8667e20fe067adb0e3676ae4a96767de4a6763546f673d759c6739968e67283fb6
  | 7, 10 => 0x7d6b8e997d4c0a557cf9986b7ca027e27c9f7e7c7c96fbdd7c6585ef7c42fc2b7bf5a1917bc4c7597bac4d1a7b5a16757b3759e07b0c18b17b0c022b7a9eb29b7a6bf5b27a5716df7a33f5d779ef6f1079b5f0017964d959790cff8978ebb70b78e7729778de9bf378bfd33b786dfc597862d6897860e639785ddb12785978f0784b710e77dfd53c77cbd18277c666a777863a7877817eff76e30130768d3e1e762b996975f1658375c946f375b69815759e1ba874de3fe174a266aa7480d2477440f1177419a07b7415db457412504373e300a173dd654a73a86ee7739446207324b6a272bc21e472a9733b7254582d722c32ca7206812871f6bc2a71f2bb81
  | 7, 11 => 0x88d98411888486d18869664f88443f1c883a71fa8833f5518826a03487ec3b4887bae68c87b698fb87a82a1f8778f3be87617603874f8de987299de48711789f86bb989c86b039ef8669f43a865fd91e86453eb9861a5c81860c2be68577d885856000bc850d081f845b963e84135e9583b31a7d8352a48683079e27828ac9e38287b4c88280c95f8277192481ee6249819c32b2817f75818130b7408130b34b8128f3f380ed908980d3e75480a4e2c780739204806c43f7806943d180576af38032d812800cd3047feeb8e87fce8be67fa181447f89bf0c7f6c93bd7f50a3b67f1dbf9e7ef631d37eee8de77e9037aa7e5eb0787e296a9b7e151cff7d9dfa24
  | 7, 12 => 0x93d82a309394ea4a938b73e29386fda99365fa5e93593a8c934eaa9993467ce793384e8a92fb6e8992f2bb9f92eeee7292c9507892baeec8926e1ede92646ea391b813ea9180cfe5916040ff9121273f911fadd991068cda90f2ef9690dbaaa290cd7a0790ccfe8890b5dc0290880b65905f625d905e4e5c903926a69025d6a990116024900fa6578ff47e2c8faebee28facd3798f8ed6c38f2f8aec8f1ce45f8ec451bd8eb6e2ca8e9d47588e902fad8d9ebf6c8d8bf85f8d7869e68cfc5fa38cbb13f68cb5433f8bd6858c8ba622f48b67488a8b2a91f28af426338addc40c8ac1d3288abc8d908a7535398a1656d2898f820a891ffe99891559d088ef6b02
  | 7, 13 => 0x9eefb9a89ea9cf699e7b41be9e59eb029e56811f9e469a269e33d4ec9de739ec9dbc6a389d552e6f9d491c369d3f16bb9d1c0c8f9cf729b79ce940459cdf6a7d9cd5fbe69cbf3d7b9c8b9ad49c6d66999c368c259c0945a09bd8d4009a472a319a4707359a43ff8699d6d2b399bb987e99280b45990ffb6b990e2b4a98f04ae198c6cc95988d5bb69837c2d6982427d298132aeb9811ba8398075cab97fd6b5a97a7d927977f9db29747c87497348f549728c2da96fece1e965c9589964c72dd96305e10961ab301960245c695cb079395c7433b95bec3e3957ce2299553881e954d6df69539e7a395290c0c9522500394188522940baf2d93da0a2093d97343
  | 7, 14 => 0xaad0ee13aaa40d81aa82d705aa687f22aa4ad4a5aa452991a9925c3da98a32b7a9536d8da927f774a8f5230da87db859a87be044a85af38fa84a90f6a82101fba7bd8850a72eb4baa7070867a6d7c214a6d49e51a6ae84b7a6a3182da697cd48a680339fa6768364a63833fca5f6f302a5ef21d7a5ae4bd4a5acc4d2a5a3cc47a596fabaa566c168a5085556a4de7bb2a4d35194a4b7b929a4b11d46a463e71aa42ac53aa4234630a406231da3b74bbea3a0eb84a39c9fa5a304b735a2e78caba2abd7d4a214873fa177ed5aa10dc0fea0e1b3dea0ca5129a042666ba03a73baa02ac64fa022680ca01eb4169fe39e249fd626419f67cab99f0dd7639f0c2405
  | 7, 15 => 0xb5b461f1b5a9d5c7b5902909b528746bb4743d2ab4552c9db4348ac2b4002008b3eefb9ab3c24a54b34d471eb33dffa7b320141eb2e2501cb2a359d7b28f99edb2822919b274a0a9b26a3914b1f47cb3b1f1e989b1ea3e9eb1908a5bb18896bbb177d426b11cca9ab1136b13b104e2a9b0790a9ab0651a68b041fa42b03b1c5fb0181bceafedb434afec201eafe9653dafd5efccafc9b9bfafb5dacfaf8a98efaf7c994caf6bc115af552038af3327ccaf2022c0af1c30bfaee36da8aea402e0ae5dedc6ae49084eae4495acadcd7a96adc35382ada685f3ad8c8e58ad4283eeacd5d560acb391a9aca5b365ac9f7077ac261f43ac203c81ab10e2dfaafbc1db
  | 7, 16 => 0xc12326f1c0a94172c0a7fd53c0324461c02871debff60ab6bfd83e40bfcca165bfc1787dbf114b76becd8a39bec16e29beac79a2beab9042be9b00bdbe83199abe4929dbbe196fedbdff4dc8bd715c0bbd5cac81bd569d44bd35eecabd1b77e4bc7ca571bc51d87cbc4e049dbbfcd59abbe78217bbe6e79bbbde18bbbbd4b934bb6bf353bb66c8b2bac6ac71baaf0255baaab35eba506113ba2fc850b9e170e1b9cec865b9c949d4b9c6ad7bb9b21282b9238bb6b8e55231b7d97460b7bed18eb7b11bceb7aef41ab77e8dbab77ac933b749d50ab745e727b73c8247b737b8cab72f4b60b6fad8c9b6e36c7eb6c51793b6c4937ab67a79c0b63e8ff7b5e0fc76
  | 7, 17 => 0xcc0ce254cb89e404cb7d8f0bcb7d4e04cb7c3922cb31dcaecb26ce06cacf06a6cabe2c2bca9937b6ca2577f5ca04774ec9f8ee7ac9f3d846c9adb614c98e47ffc93615f1c9139cb6c90a77fcc8e2cba9c8c8ea72c8b38556c8a7b624c85bf6e1c85246a6c828d01bc7b58e37c7aac422c740ca57c73df392c72a8082c71fc81ac6a8d038c69e7be3c690441dc68acfd0c6456ce1c629c73fc61b879dc6166d25c5d82793c587fa92c57caec6c53b428bc4dff657c4cca2acc4c66157c49270edc4901686c4884b7cc42a308fc3f04a81c3a4d847c371536ac367f158c35a0575c34d56f3c2e7a497c22b236ac2172a5fc204e40bc1f906ebc15498afc1438dfb
  | 7, 18 => 0xd3f580b8d3ed5080d3d3e2c2d3b5450fd379eceed338bdb8d29a875cd2989cafd28c47b6d273091ed257e8b9d248728ed1cce4d6d1c7e360d1bac628d1a0f434d16ebe10d15fca04d130e37ad106bb02d0bf30ead0b2fbe9d097bb12d06fa9abd062548ed05c65c1d008a737d00843b7cff9f400cfb93b24cf73c5f6cf65523ecf5420d8cf49ee88cf2e0516cf0e9df1cee52e48cee27a34cedaf033ceb198a2ce9a77ddce9708dece7b33b9ce6b0b63ce4a3ee5ce38db95ce2e5755ce07748ecdfbffc3cdefb0f9cd899cf7cd8357a1cd52d7cdcd43454dcd359d45cd32abd7cd08cd63cceca621ccc52a17cc7b4a84cc6e980bcc5e9a47cc46ad02cc2a050d
  | 7, 19 => 0xdf76cc13df56b2f6df38294cdf1c9f79def95fb1deeb28edded09e9ddeb6ced9de9849e3de9530e3de49630fde0db03bdd77a033dd266498dd22f5f6dd193586dce3cb68dce1c4a4dcb0c6e9dc97cb96dc8e32f7dc5f3d6ddc52b190dc0b8b92dba270bddb96031edb94eee6db79602cdb580fabdb3dab48db30f7ccdb27b5cbdb23a2afdb032183da26a05fd98f9349d9757ed3d95b6233d95402cdd8ed43cdd8d69c0bd8a0dad5d8961c4ad8681368d808765ed7fdd228d74112a8d729327fd70437add6827ea1d67e6aedd61d569cd601042bd5aa7164d5a5c189d53d1000d4f0f799d4f02f72d4c5c56fd4b0fdb3d4a4b803d43a869fd4130060d3ff0dd7
  | 7, 20 => 0xeb045f26e9f95dede9d791d3e9a376e3e9840b59e96b01e9e9599804e935373ae8b61f5ee8354fcae818f2fae818e661e7e5d496e7750cb2e71705cde6e489dbe6d70c9be69551c9e6936f92e657861ae62b425de626c786e6044e4be59d96b3e5749600e542f83be521b1c7e4dee232e4de2dade4c367d9e4a63fcce49828f8e41cb054e3eff211e38f2d78e38d55f2e3850de0e3247725e2f73a11e2d452cfe2c9c47fe29557f5e283c095e2785dd5e277a43ce27552aee2672ae6e2664f93e1edd638e1b40182e1962eb7e1560784e1525651e143ccc2e124afe5e0dc783ce0c772e2e0a4b7dfe04d6edde0431105dfb96348dfb245badf90b7b3df86cf84
  | 7, 21 => 0xf480ef67f4764a9ef445597af4375beef42435d0f4081177f3caa704f3b4d4c2f3a8a818f396896af3733036f3431f07f2d88875f2c266d1f280ddebf25261f5f21bf636f1de31ecf1ce8c09f1411580f1350785f11de759f0e3bc15f0c49457f0c0f18af0be3d76f0b6b375f0b61a27f0857a5ff05e0487f02d76b9f0296f4df0260227efe511ddef5ce72fef34ff6def2e9b0feee2b68feeca28f2ee97adbcee903b48ee570dc6ee507b99ee459ecdee1eed6dedf34286ede8a596ede5c546ed6ce84fed663ec5ed64f5b2ed39abf6ecf958ccecb89af9ecb2ef96eca61c17ec99ef6dec41d777ebaed3bfeb897956eb7e1f2aeb5bbcf8eb406b8feb0ebcfe
  | 7, 22 => 0xffa3c156ff86098aff526fafff3d1588ff391afeff123350ff0402b5fe6faf54fe69f639fe554becfe347e57fdf0164bfdeaed64fd67857bfd5fe833fcecae0dfcaa14ddfca7398bfc82180dfc677da8fc47648bfc3c9b70fc2e6ad5fc0263a1fb88fb78fb85e278fb77b89bfafffa33fae284f3fa6851c8fa4e962dfa4e432ff9c44b15f9611aa0f9554771f92dd199f91f3fb8f906eceef8dbc959f848f742f8456696f82e5cddf82ca004f8037aa5f7f54a0af7c46fa3f7a500cdf77e59d5f76b0da0f760f6a9f737e08af6d62584f6c5ab2df68b82c0f6551701f644db99f644b462f61649e1f5f16f3af5e05daef5c74da0f5c605cbf4a423e9
  | 8, 0 => 0x1da0f8bb1d22f2e51d0c61251c7f660e1c1a73291c1160c61c02e4e51b9b06e31b54b30e1ad3e37a1a6beff41a52295d1a51558f1a28899f1983ef5b196926bf191795371867ad1418035660178028051742223f1703b38d167ebc1d14c25be714755aa7147387c813b478a2133606d912b53745126ac74e11f546a611ecc407116ebe31116093e11101c9f510eee49c10dfc44d0f1c517e0ecd7e060e9187990e62c7b30e532e160db6ae630db3a33c0b8bbf6b0b8161930b203b970a9f6c0309d69a710938c8cb0907828d08719fb807f0d024076d9aca0701029106d33f7406c8af810499b2c10346c6ec02fbbdeb01c0cf2f011dc73700f26ece002f4827
  | 8, 1 => 0x414c634940fd5c894066ab093ff9d5ab3fd89f2f3e0800243d0bb5b13d084ce73c8ae61d3c847ce43c5cd0913c2d8a3e3bd5fbc93bcc4b8e3b76d13c39c95bf039559c2f38f6b3ae3860df7e37a8b67b376a4f6936209e1535982e9534bd92e333ac494933740dd1323532a7321505a531c32ec331b30d7c315f0dca313507a630d6b16930797d6f2ee5f83b2d6782ad2cfda1512c9d909e2aa9504829e93d172990644b292e66d927e49567276f815f26c74c0626b60929268e2ccc265c550425029ba324f1d90e241a19e7240356ad23f30f822238b79e21a9023c2136416c20bd10b41feab86f1eb180c41eaec2be1e75c6c31e21c84f1dbf2e791da3c279
  | 8, 2 => 0x5e6214035b919bb95a910ab55a5fb995597ff8b958bcfd23583d6cc1574ecf1556aa60d9567ab1f456713ef9564fc878564cc3ef562852a055fdc57d55b00d5b555e780a552f3dc7552e066a532b31af5310cae8527d3daf5271400e52652dd551529dc450c1bb7d509cfade506e3a1a5046c4424fed6a864fc5f4ae4f85907a4f1c75a54ed214934e7e3e764d2f3c8a4c9baf514c8d80f44c50a0f34c1adfbd4c1021324b43cfa04b0d46544a7e3c954a1cb69d497b091348a30f4847e5621747aec13b46f3f1d646ce968746cd9c5045db640945d1eda14541e848452bb7f644aae862443935d24411bffa42ed440f422b9d8a41f538a141cd32dd417604ab
  | 8, 3 => 0x779b444e76abcfae7670aa4e7663a7c67651891875a3370775910ad3749f06a7745985b373a4843a739f2b3973793d247278be2071e3fb21711403f870821968706ffaba700149d46fef2b266f9675c96f7c68896ee55b736ebd78496e3ca8b56d97aec66d16df326c96dad26bf88c416bbf6b7e6b58cb236aeac5db69904ec969415288690b0d3968c0f37f67f04f8667af13ba679e3ab86722ad0067108e526608c413655e0be164bb1a68643af6726438425e6430b85d63ff7f4763d8096f63a0070f63716914630363cc62df652162a89ff762887401625e958d61d112ae616775856162aa7e602cf47e6013f4555ff63ef25fecffb25f037e3e5eec2d24
  | 8, 4 => 0x92a93537928a057692427637923c767591ffdd0791bd45d2919d2cb590dec3a290dbaaa28fd39d578fbe19f28f95124e8f66a91b8ed4acb68dbf9f568d8425078cb80d3c8ca877188c27a7848b3625d88b1d15ca89d6b791895dd9a188c8f8608863d05b87ec3b48877f470c868acfaf861a5c8185db428985b3ccb1857f377784df166e84d2c17584d0ab2d841693fa84135e9584013fe783a643c38397492683490ab0824f20f6824ebd768208b7c08128f3f38124f5e780b1852280648528804dee4d7f82a65d7f2d59fd7dcefbd27dc3c7c37c40e7c27c3a52057b9abeb87b7c8fb07b5a16757b4367897ac297f57a98c06579fc07f678e4f5a277bcf310
  | 8, 5 => 0xb0b06ff8b0316723af99e6ccaf359018ae9fb3e9ad8c8e58ac94bceeaba7945fab75d046ab7128a0ab2b8525aa7319c3a99d0106a9536d8da837e8f9a7e56db2a7de7870a6ea9da8a68bd339a64e8b36a5fb4e81a5ef21d7a5ef1c78a5dd0329a549f6c7a4c92733a3d3d878a3ac4ce7a304b735a26835d3a1ea2ffda185d949a065672ca039bc459facb8849fab6f719f9b20929df24a1a9d717a869ce2885c9c08a19f9bed4a379bea8a5f9bca85189ba44aeb9ba011c39b87d20b9b237b579a80d3c49a79e24f9a31aaa69a02cdee989ed46797b3be83977c745d966e67f0960bbbd995a70165958aec4594dbd1b49492ddb293a06ffc938a468192bd4609
  | 8, 6 => 0xd48d31c6d35f5289d358ca24d20f18d0d111535ad0e21cd5d0bc3a17cff609b7cee4c42bcedaf033ce63f497ce16f6e3ce0e84ffcdef810bcd95c2e0cd52d7cdcccd458fcca5cfb7cc5e2823cb78c448ca446c1aca373dc7c9ad816cc972257ac8fabac6c8bac5fac7b80108c7abb727c613a061c58557c3c5825014c575c09bc2d474bfc2c42a54c2afbfe3c2157f87c18ac36bc1645d2cc1522335c11b76cfc060a091bfa320febf75efa6bf1a8222be769f18be2c3e52bbe6ae2bbb32f41dbab4727ab9fc0058b9c192a0b96ac126b940c30cb8db3bf4b7f96484b7ba7b55b5bdd37bb41a71fab399a266b19e29acb1838f47b158ad0fb14a7c74b0b62913
  | 8, 7 => 0xef073491ee18b783edacebaceda087bded6973f8ecf3ebfdece124ddeccf062fec85e6b5ec663512ec61777fec58a0dbebc575f6eb500845eb49700beb406b8feb1c83beeacf38b1ea5d0618e9f6ba3be9877a69e7baf5ffe78c552be725d2a5e7125d9fe6a45857e6918e0be62388c3e604fcffe50d18f3e4386609e2760958e1f09bdde08821eadffd34dddf3e7096de8d3599de7c5035de6a2f18de1a1845ddb2f137dd5c7139dd44ebefdccedae9dc5b1b28dc51bba1db2c04c2db27b5cbdae1e332dadd5957dab6ff36da5e734eda1ba67fda067d68d9f67adfd99ad6ebd8d84504d8b0cf2cd749a837d7000549d6363344d505ba3bd4c65289d4b4a79e
  | 8, 8 => 0xff89d50dff33d146ff123350feeb374ffee14d72fddc089cfdb187fafc8f5eb8fc3c9b70fbadfa39fba0a51cfb3c38d9fabb6945fab21684faa3a2ccfa359d84f9ee12aff9dd0963f8da05a4f8037aa5f7fa7a3ef7a272fef779aaaaf7278333f601b9b0f542c7dcf4c886ecf4b6683ef46969daf303e5cdf1de1c4af1dccc71f183bd6ff13196a3efb5a3deef6fa679ef2e9b0f
  | 9, 0 => 0xfe971ab2f9554771f92dd199f582bca8ee12c54deab44034e5f2c308c708d5a6c43bc065bc1d1430ba47a138b40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d95771448b58423ef2c9303ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0bc67278
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x201178048643618607f430170d2fb821b0d7e08e30ca15c49fd0c0545008048644e18fc861e85f0c8745808243cb3229130237d9708
  | 6, 0 => 0x5a02e01034143cbeb78aadd188933ade26913f9c801158a205090f389ccf48730b1e2ab438c4c00b68aad22b124526e2a005b230d0b78b45510b78141e1f0d5b801ba7b6e810cc84
  | 6, 1 => 0x428005a937e0b4168f3ebfc2d0c3c43cbe125a99ce0b74e43e1e91860542c794d20cc3092f9f42c1617a522a6a5baddf0b55ba64150d0cc54ca0a5824408583d3f62a2f45404147a
  | 6, 2 => 0x7ec5509170542cb8c787c1a2a65118be1e2d024292eb7891a56e7000968f6dd41449feb4022dcd90c16a6a042389c55280416c3d2ccb879c9211938454d2098989230043a43c2400
  | 6, 3 => 0x8788cf50d819f4c8b74badd268b5bc0116fd2fc350c1887c4e00655b9d96edd0224628683dc556a7748200c10c7f210f2a33e46138184d9b8c9105ba7627144988cb304038022a79
  | 6, 4 => 0x4bc2d9492410b62ab4122de2e2d16986143b8aafe1f1234810f0722ec49067d4e455100430182288c3d2dd3e3b87bf54c927098917008a4461e2d8ba362a5b5a9c5db018d415c20e
  | 6, 5 => 0x87c3cc4ff389c4d718862b4c10f46a6dfe8c3c980ce168a9a62a2d
  | 7, 0 => 0x317de8ae4209446b75a2947e344a059ea15118045015140d154960aabc58635726846910a908627e3aa90843768a301a300cbec48f25285c04043807c928e040c47eaa0b80c6852
  | 7, 1 => 0x68bd5eaa61a0050d471004c89a2b2c5141601000f0172281cea16072304c1725a4c94f50da884e1e031bc0817090fcecae3d291542d0b1e42c634f288d821042c40e95570a42c7e
  | 7, 2 => 0x57004ea2e143b150bb5022c641e068c95e0313be82c0e18abd864377254c6b11805da81017b896ca46908c5c25128d13023472e026bb391f50c261a2153c0c271e944920a3782a0e
  | 7, 3 => 0x13809ead71c80cc62d58ad8eaa43f0f8689e170cc161a118d016a8510dcbc8b552a4302930a55ea3c4e86010c8451957c9552b885a00070290403690ed30aa3aaf44c2416038281d
  | 7, 4 => 0x12288b00f6d9d0c2b80008148314f00586596b35002167133c5e033da70360b3a99c4c734c09522d2290015e4917b6032da17091582054bad484a120bc5cb8122bcf829520903ec7
  | 7, 5 => 0x38ec18285c19c32967780950a3383e1903d07248a425070c018db75291125226aa422c93da78ea0e6902c546c4d80c18280189890336098cf2492f86934bb0bb20b0d53c04c0207
  | 7, 6 => 0x47895b66d2f8f0a43b17004904a120b9ceab16334ea4e36939920b101b16430240582c3802a904e2e5583cfaa93002ca48e1600d3cab510503c1708251589119278821a0ab94761a
  | 7, 7 => 0x3d9b828243a8803eac193205030019d0a41a4736cde6d0a881c8a1521d13c0f18854da1a018b4660b4f00c140f572ad92355281c4027058dc2e2736a3806a5302fc1e16163113c79
  | 7, 8 => 0x2c914186e5083d7c17270b068ae0d2082a330b09cd6b875a90509b4e88154946a8a14aad1f8c050b80b914665c1fa38026d4b06430792480542073e3ac4add55a1018122d1c82aa5
  | 7, 9 => 0x4a8b16c0b37830420b142a8e24a6b0c4fc1301a608a303805d8a39018480a7e490307e243f02d5e0b528c17042348a0e27c378244e63140fd20d31e3242af805898189a4b8642cb5
  | 7, 10 => 0x1382c1a0c2f9bc5890120fd54bf018483c8e272add634018fc2e006c08d58aa3189d5c024c0c8a65a5eab046063f0b16e03058ec787e1a8fd44af140a060020ab5406191605d7003
  | 7, 11 => 0x21bb126035c0946881168595c081601508ac3d1b5ec613a96d1c0e528101a7643949544a1a0c156010a81494ce438f05005250a0ea0106128166d56094fc054eaf4306d308011803
  | 7, 12 => 0x2706430980a8d0eeb246aad6e1e3c0e492d5598a052674aa90a4a65280006527b3b45cac0b311d80b6bb58142d4f1f82c9c1880d36030725564173ca90581f3fa400a630599c48f6
  | 7, 13 => 0x1e014e0003f01d84f33aab0de0a178009216051bc30750fa4d58c731041ba3359ab83c1769b0144150fa792a330b3115c6d293592a751780c06b8178d06475002f4640c5b818663b
  | 7, 14 => 0x3709d264a1827048b2358cd4ea4182e8148e09a90eaae7a091ec9d0b1f9d80b2d8c07ec2598611008140303c6d0515c68ab379d1606d0b18402a456064c87255bc4fc2c0b2b80019
  | 7, 15 => 0x1282c62a4113702a750f9c53c0f14294667b0a160626d270681ad83d0351c511229cca3a6a8315c0d62a78660b002cdae17611950017140c5e88a621f0ccd633a6da61603054de82
  | 7, 16 => 0x6a11d5c952a804de17040b436a46caf93020473200eb84c22834ae080b55427610bc5aa53cad41c2c140642aa7070502a19578944e39508042c1f0e315b273471f88ad70cb4c62cd
  | 7, 17 => 0x400c9241a018818c134880c060e052ac2c85450294a8e12abc40244ab643403758ddd62553989e850063417c01178b9301510399764e173d0fc72018116a235c0581e1217a24deaf
  | 7, 18 => 0x78f0c427128282c18300744c172fabcfc070a221b02c4b9e8f00c078b5167d0ab21547425ad04e9f379f5ee82758c8480a0b0548a1a118018a9e3f89462806ba611a1622a700e2f
  | 7, 19 => 0x3682840b53f278480731a2050060d0513c31100545001302f80023118201e00132ac58f90384850175c18c62314ab606aac61bbc4ec85298c645d4c020305131b645c055c0a80627
  | 7, 20 => 0x512e02ae93181d448d0e92050070b81c46ae22818022f00a457e0200278000175890503f51138e631270304606542ad5e0e1faa82c4271a609c5f0a288643001adcea630d2880808
  | 7, 21 => 0x32091449012981d00b38254ea120005118ae18821585a0b8bc0c734c1a468f6421ec9415120804a00350c9e03b56091120e0d1f92e2c64028342e491393c304d03c2a2414054b8a4
  | 7, 22 => 0x15c133f00cd4950c9c40ea40622d764e0b8a076643785532981a1d512102709c502805b50fc4c221445c8e498955c0a582bc500222858661500074de14240c86c1748a7972ab
  | 8, 0 => 0x2a00c02342a0904e100e9202e02148040c112780c2a071e04c741b148cc18462a05c1421018789e40248584e52010180c391486c8c540d81c5206290ec42070906c8c010d818601b
  | 8, 1 => 0x250a44206188088c2a2a0dc20390086c9c030188480280605c28390d8140221080a46203108a42a35008e420152000802401482094372a0586a4f00900523b118485203161186206
  | 8, 2 => 0x913c00460d8a4022e10854004e228f472460b950423e0313c72290308c52020101c94000000c06062303836540409c9e37028846a251e8083a240300c72462a080284f160040400
  | 8, 3 => 0x13828523b278402606149240e4e1a82c101d23120a812038080c072281c0c06010fc2609148189e010a808141b120681e210d01c5017008a02c460e080a80101880522f1e09c024f
  | 8, 4 => 0x113c04490388400101700c0e29200582c391f118a82f1a85016101d80c5202070d04a00018584e1e0a8a45c030d8c05035140f00037038f80046039007254178003c491a81c1c01
  | 8, 5 => 0x120c00615018500229018089e000b8c40621010e46e160088c0235231509e391a100063b038a4000709118a802010f436100e8dc06481480c02031e05480020104c94390d80c6e1e
  | 8, 6 => 0x10d42029119001402030a0a40f278306e171405c0225080b05e401489c2429010641037080dc3e35148f88015010f418011985c9e290813c0429250a40c0320118a817148d86a06
  | 8, 7 => 0xf8402a16039382a291e03ca800108746e0f1412000281a8207240228780e490301816270504076290081c02370d0f01603018d40403178806a400e8008048038b0903f180dc0c02
  | 8, 8 => 0x130386442152780c021f0101c0c521c8a02c011e8dc66460b1500e070304880231f8fc32021d8000225
  | 9, 0 => 0x200e02040200408040001001040180c080001c02000302404080402000020082002000401c0e08
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_232 roots_232 8 s ws hint
  | 2 => checkCutEntry dom_388 roots_388 8 s ws hint
  | 3 => checkCutEntry dom_471 roots_471 7 s ws hint
  | 4 => checkCutEntry dom_513 roots_513 5 s ws hint
  | 5 => checkCutEntry dom_532 roots_532 6 s ws hint
  | 6 => checkCutEntry dom_549 roots_549 8 s ws hint
  | 7 => checkCutEntry dom_568 roots_568 8 s ws hint
  | 8 => checkCutEntry dom_583 roots_583 9 s ws hint
  | 9 => checkCutEntry dom_584 roots_584 10 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_585 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_232 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_388 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_471 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_549 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_568 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_583 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_584 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_585 goalM u ys) : RunD dom_585 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_585 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 92 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 92 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 134 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 134 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 63 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 63 → Z 8 i = true := (range_split z8_0 (range_split z8_24 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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
def RootG (s : Nat) := ((roots_585.map (· &&& dom_585)).sublists.all
  (rootCheck dom_585 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_585 roots_585 goal_585 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_585

theorem low_585 : Lower dom_585 roots_585 goal_585 11 := S_585.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17524622167285631498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_585.testBit r.val = true →
    roots_585.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_585.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_585, Avail mask256 roots_585 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_585 hfan 0 roots_585 roots_585 rfl hsup0
  set out := (execN C.gates roots_585).getD C.output 0
  have hout : out &&& dom_585 = goal_585 &&& dom_585 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_585.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_585 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_585 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_585).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_585)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_585).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_585 &&& mask256 = dom_585 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_585 = goal_585 &&& dom_585 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_585, hd63, hout]
  have hncT : ¬ IsConst dom_585 goal_585 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_585 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_585 roots_585 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_585, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_585 roots_585 0 roots_585 from rfl) hwsD
  have hL := low_585 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126772__k11_aux

theorem PEqualNP.Outside.V_meta_126772__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524622167285631498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524622167285631498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126772__k11_aux.upper, PEqualNP.Outside.V_meta_126772__k11_aux.lower⟩
