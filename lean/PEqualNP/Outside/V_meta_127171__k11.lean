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
namespace PEqualNP.Outside.V_meta_127171__k11_aux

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

def dom_104 : Nat := 0x4400440044004400
def goal_104 : Nat := 0x440000000400
def roots_104 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_104
def pairsG : List (Nat × Nat) := [(14, 46), (26, 10), (58, 42), (14, 10), (62, 46), (58, 46), (26, 42), (30, 46), (14, 42), (58, 10), (30, 10), (62, 42), (26, 46), (30, 42), (62, 10)]
def r1sG : List Nat := [0xe, 0x1a, 0x3a, 0xe, 0x3e, 0x3a, 0x1a, 0x1e, 0xe, 0x3a, 0x1e, 0x3e, 0x1a, 0x1e, 0x3e]
def r2sG : List Nat := [0x2e, 0xa, 0x2a, 0xa, 0x2e, 0x2e, 0x2a, 0x2e, 0x2a, 0xa, 0xa, 0x2a, 0x2e, 0x2a, 0xa]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xe0e0e0a0a0a, 0x1a1a1a0a0a0a, 0x1e1e1e0a0a0a]
def goalM : Nat := goal_104 &&& dom_104
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbac4d282
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x110011000000000022000000220000004000400040004000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x128d3f7b6d99
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7d400010b1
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_104 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_104 goalM u ys) : RunD dom_104 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_104 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_104.map (· &&& dom_104)).sublists.all
  (rootCheck dom_104 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_104 roots_104 goal_104 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_104

theorem low_104 : Lower dom_104 roots_104 goal_104 4 := S_104.noCircuit

def dom_105 : Nat := 0x4444444444444444
def goal_105 : Nat := 0x44444400040404
def roots_105 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_105 : Lower dom_105 roots_105 goal_105 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 18, 26)] (by decide +kernel) (by decide +kernel) low_104

def dom_240 : Nat := 0x88008800880088
def goal_240 : Nat := 0x880008
def roots_240 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_240
def pairsG : List (Nat × Nat) := [(7, 23), (51, 19), (7, 3), (35, 3), (55, 23), (35, 19), (51, 23), (39, 23), (7, 19), (39, 3), (51, 3), (55, 19), (35, 23), (39, 19), (55, 3)]
def r1sG : List Nat := [0x7, 0x33, 0x7, 0x23, 0x37, 0x23, 0x33, 0x27, 0x7, 0x27, 0x33, 0x37, 0x23, 0x27, 0x37]
def r2sG : List Nat := [0x17, 0x13, 0x3, 0x3, 0x17, 0x13, 0x17, 0x17, 0x13, 0x3, 0x3, 0x13, 0x17, 0x13, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x70707030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_240 &&& dom_240
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3678e94d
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_240 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_240 goalM u ys) : RunD dom_240 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_240 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_240.map (· &&& dom_240)).sublists.all
  (rootCheck dom_240 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_240 roots_240 goal_240 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_240

theorem low_240 : Lower dom_240 roots_240 goal_240 4 := S_240.noCircuit

def dom_241 : Nat := 0x8888888888888888
def goal_241 : Nat := 0x8800000088880808
def roots_241 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_241 : Lower dom_241 roots_241 goal_241 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 51, 59)] (by decide +kernel) (by decide +kernel) low_240

def dom_257 : Nat := 0x8888888888888888
def goal_257 : Nat := 0x8800000088880808
def roots_257 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_257
def pairsG : List (Nat × Nat) := [(51, 59), (43, 59), (15, 31), (55, 63), (47, 63), (7, 23), (51, 19), (43, 11), (7, 3), (35, 3), (15, 11), (55, 23), (35, 59), (51, 63), (43, 63), (7, 31), (39, 63), (15, 63), (35, 19), (51, 27), (51, 23), (43, 27), (35, 11), (55, 31), (47, 31), (55, 59), (47, 59), (39, 23), (7, 11), (15, 23), (15, 27), (7, 19), (39, 3), (15, 3), (51, 3), (55, 19), (43, 3), (47, 11), (35, 63), (7, 63), (35, 23), (35, 27), (39, 31), (39, 59), (51, 31), (43, 31), (7, 27), (15, 59), (43, 19), (51, 11), (39, 19), (55, 27), (47, 23), (47, 27), (39, 11), (15, 19), (55, 3), (47, 3), (35, 31), (7, 59), (43, 23), (39, 27), (47, 19), (55, 11)]
def r1sG : List Nat := [0x33, 0x2b, 0xf, 0x37, 0x2f, 0x7, 0x33, 0x2b, 0x7, 0x23, 0xf, 0x37, 0x23, 0x33, 0x2b, 0x7, 0x27, 0xf, 0x23, 0x33, 0x33, 0x2b, 0x23, 0x37, 0x2f, 0x37, 0x2f, 0x27, 0x7, 0xf, 0xf, 0x7, 0x27, 0xf, 0x33, 0x37, 0x2b, 0x2f, 0x23, 0x7, 0x23, 0x23, 0x27, 0x27, 0x33, 0x2b, 0x7, 0xf, 0x2b, 0x33, 0x27, 0x37, 0x2f, 0x2f, 0x27, 0xf, 0x37, 0x2f, 0x23, 0x7, 0x2b, 0x27, 0x2f, 0x37]
def r2sG : List Nat := [0x3b, 0x3b, 0x1f, 0x3f, 0x3f, 0x17, 0x13, 0xb, 0x3, 0x3, 0xb, 0x17, 0x3b, 0x3f, 0x3f, 0x1f, 0x3f, 0x3f, 0x13, 0x1b, 0x17, 0x1b, 0xb, 0x1f, 0x1f, 0x3b, 0x3b, 0x17, 0xb, 0x17, 0x1b, 0x13, 0x3, 0x3, 0x3, 0x13, 0x3, 0xb, 0x3f, 0x3f, 0x17, 0x1b, 0x1f, 0x3b, 0x1f, 0x1f, 0x1b, 0x3b, 0x13, 0xb, 0x13, 0x1b, 0x17, 0x1b, 0xb, 0x13, 0x3, 0x3, 0x1f, 0x3b, 0x17, 0x1b, 0x13, 0xb]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x232323030303]
def goalM : Nat := goal_257 &&& dom_257
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1994fef4
  | 4, 0 => 0xa88955c87eccccfa6f71b3b327b2156e003b88ef
  | 5, 0 => 0xdc123ce
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x54204
  | 4, 0 => 0x7542454304875447431476544
  | 5, 0 => 0x75434
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888888888080808088888888000000008888808088888080888800008888000088008800880088008080808080808080080808080808080800008888000088880000000088888888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffffffffffff77f3f7d0ffd7adbebfedcafff9bad7d810a100c0298284952b1a03265224496ebfcccabff838d3c14033354007c72c37ef5eff3fd67d7b60880c082f0028524
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1c10bdc02f93f83f080088c00603701b7cbdffc8efbff87f7cbdffc8efbff87fac6afee057ebf49f141035c02993e83cebefca3fd66c17c38342003710400780f7ff773ff9fc8fe4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 9 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 0 = true)
def wireS (i : Nat) := if i < 9 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 9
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x38bddc0f0dc123ce0d7e53de08a32e9b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_240 roots_240 4 s ws hint
  | 1 => checkCutEntry dom_241 roots_241 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_257 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_240 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_241 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_257 goalM u ys) : RunD dom_257 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_257 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_257.map (· &&& dom_257)).sublists.all
  (rootCheck dom_257 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_257 roots_257 goal_257 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_257

theorem low_257 : Lower dom_257 roots_257 goal_257 6 := S_257.noCircuit

def dom_468 : Nat := 0xc000c0000000000
def goal_468 : Nat := 0x800040000000000
def roots_468 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_468
def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (58, 42), (43, 42)]
def r1sG : List Nat := [0x2b, 0x3a, 0x3a, 0x2b]
def r2sG : List Nat := [0x3b, 0x3b, 0x2a, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_468 &&& dom_468
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbde86adb5e173c1b5e0f421d
  | 3, 0 => 0x9cb75aa35e173c1b5e0f421d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0x393388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000008000800000000004000400000000000000c0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_468 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_468 == dom_468) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_468 goalM u ys) : RunD dom_468 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_468 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_468.map (· &&& dom_468)).sublists.all
  (rootCheck dom_468 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_468 roots_468 goal_468 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_468

theorem low_468 : Lower dom_468 roots_468 goal_468 4 := S_468.noCircuit

def dom_469 : Nat := 0xc000c000c000c00
def goal_469 : Nat := 0x800040008000c00
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_469 : Lower dom_469 roots_469 goal_469 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c0000000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_468

def dom_470 : Nat := 0xc0c0c0c0c0c0c0c
def goal_470 : Nat := 0x8040404080c0c0c
def roots_470 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_470 : Lower dom_470 roots_470 goal_470 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c00, 18, 26)] (by decide +kernel) (by decide +kernel) low_469

def dom_498 : Nat := 0xc0000000c00000
def goal_498 : Nat := 0x40000000800000
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_498
def pairsG : List (Nat × Nat) := [(22, 54), (22, 23), (55, 54), (55, 23)]
def r1sG : List Nat := [0x16, 0x16, 0x37, 0x37]
def r2sG : List Nat := [0x36, 0x17, 0x36, 0x17]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x373737171717, 0x373737363636]
def goalM : Nat := goal_498 &&& dom_498
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc62d317e6124b44e4331bf4a
  | 3, 0 => 0x6124b44e5f7c68db4331bf4a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd2e0ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000000800000008000004000000040000000000000c00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_498 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_498 == dom_498) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_498 goalM u ys) : RunD dom_498 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_498 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_498.map (· &&& dom_498)).sublists.all
  (rootCheck dom_498 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_498 roots_498 goal_498 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_498

theorem low_498 : Lower dom_498 roots_498 goal_498 4 := S_498.noCircuit

def dom_499 : Nat := 0xc000c000c000c0
def goal_499 : Nat := 0x40004000800000
def roots_499 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_499 : Lower dom_499 roots_499 goal_499 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_498

def dom_502 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_502 : Nat := 0x8040404080800000
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_502 : Lower dom_502 roots_502 goal_502 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000, 54, 62)] (by decide +kernel) (by decide +kernel) low_499

def dom_534 : Nat := 0xcc000000cc
def goal_534 : Nat := 0x440000000c
def roots_534 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_534
def pairsG : List (Nat × Nat) := [(6, 38), (7, 3), (35, 3), (35, 34), (6, 2), (39, 38), (6, 3), (6, 34), (35, 38), (7, 38), (39, 3), (39, 34), (35, 2), (7, 2), (7, 34), (39, 2)]
def r1sG : List Nat := [0x6, 0x7, 0x23, 0x23, 0x6, 0x27, 0x6, 0x6, 0x23, 0x7, 0x27, 0x27, 0x23, 0x7, 0x7, 0x27]
def r2sG : List Nat := [0x26, 0x3, 0x3, 0x22, 0x2, 0x26, 0x3, 0x22, 0x26, 0x26, 0x3, 0x22, 0x2, 0x2, 0x22, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x60606020202, 0x70707020202, 0x232323020202]
def goalM : Nat := goal_534 &&& dom_534
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc9feafeb589775e9a095eed78faf39129e95e0e2761865e
  | 4, 0 => 0x9a095eed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3e87aa3d61d80f567a13
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000c0cc00000000c0000000c08800000088880000000044000000440c0000000c00000000cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff9d2ceef3ff2e9d2c00d1110c62d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ba94ba9032104460000fbb9fcdeb456
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_534 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_534 goalM u ys) : RunD dom_534 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_534 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_534.map (· &&& dom_534)).sublists.all
  (rootCheck dom_534 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_534 roots_534 goal_534 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_534

theorem low_534 : Lower dom_534 roots_534 goal_534 5 := S_534.noCircuit

def dom_537 : Nat := 0xcc000000cc0000
def goal_537 : Nat := 0x440000008c0000
def roots_537 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_537 : Lower dom_537 roots_537 goal_537 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c00000, 18, 22)] (by decide +kernel) (by decide +kernel) low_498

def dom_541 : Nat := 0xcc000000cc0000
def goal_541 : Nat := 0x440000008c0000
def roots_541 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_541
def pairsG : List (Nat × Nat) := [(22, 54), (22, 23), (51, 50), (51, 19), (22, 18), (55, 54), (55, 23), (51, 54), (51, 23), (22, 50), (22, 19), (51, 18), (55, 50), (55, 19), (55, 18)]
def r1sG : List Nat := [0x16, 0x16, 0x33, 0x33, 0x16, 0x37, 0x37, 0x33, 0x33, 0x16, 0x16, 0x33, 0x37, 0x37, 0x37]
def r2sG : List Nat := [0x36, 0x17, 0x32, 0x13, 0x12, 0x36, 0x17, 0x36, 0x17, 0x32, 0x13, 0x12, 0x32, 0x13, 0x12]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x161616121212, 0x333333121212, 0x373737121212]
def goalM : Nat := goal_541 &&& dom_541
def NN : Nat → Nat
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0fa38c6928e9bc64b760b5338efb2a522612c16
  | 4, 0 => 0x7f1bf3f17b9d074d66cea1222a5002ad180d0808
  | 5, 0 => 0x2a9360b6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x97337213840341038623
  | 4, 0 => 0x9874487434874247541407413
  | 5, 0 => 0x8743
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000880000cc000000000000c0000000c00000c000000040000088000000cc000088000000880000880000000000004400000044000000000000cc000000000000c00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3cf679ecece7d9cfffff9ecf3d8184c3098613
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1bf792a503c602876ad254a00016ad76ad0142
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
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
  | 2 => 1
  | 3 => 7
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xb0ca8877
  | 3, 0 => 0xeba80dc9d31b6d7a5f505c4a3f26e3b02a9360b61b145e0410421e2a
  | 4, 0 => 0xb682f39f95c08a6c912889602d9ab6b22a9360b62902b5a6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x2
  | 3, 0 => 0x3de
  | 4, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_498 roots_498 4 s ws hint
  | 1 => checkCutEntry dom_537 roots_537 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_541 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_537 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_541 == dom_541) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_541 goalM u ys) : RunD dom_541 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_541 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
def RootG (s : Nat) := ((roots_541.map (· &&& dom_541)).sublists.all
  (rootCheck dom_541 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_541 roots_541 goal_541 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_541

theorem low_541 : Lower dom_541 roots_541 goal_541 6 := S_541.noCircuit

def dom_542 : Nat := 0xcc00cc00cc00cc
def goal_542 : Nat := 0x440044008c000c
def roots_542 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_542 : Lower dom_542 roots_542 goal_542 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_541

def dom_547 : Nat := 0xcccccccccccccccc
def goal_547 : Nat := 0x88444444888c0c0c
def roots_547 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_547 : Lower dom_547 roots_547 goal_547 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 18, 26)] (by decide +kernel) (by decide +kernel) low_542

def dom_550 : Nat := 0xcc00cc00cc00cc00
def goal_550 : Nat := 0x8800440088000c00
def roots_550 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_550 : Lower dom_550 roots_550 goal_550 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000, 10, 14)] (by decide +kernel) (by decide +kernel) low_469

def dom_558 : Nat := 0xcc00cc00
def goal_558 : Nat := 0x88000c00
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_558
def pairsG : List (Nat × Nat) := [(26, 27), (15, 31), (30, 31), (26, 10), (14, 10), (15, 11), (14, 31), (26, 31), (26, 11), (30, 27), (14, 11), (15, 27), (30, 10), (15, 10), (14, 27), (30, 11)]
def r1sG : List Nat := [0x1a, 0xf, 0x1e, 0x1a, 0xe, 0xf, 0xe, 0x1a, 0x1a, 0x1e, 0xe, 0xf, 0x1e, 0xf, 0xe, 0x1e]
def r2sG : List Nat := [0x1b, 0x1f, 0x1f, 0xa, 0xa, 0xb, 0x1f, 0x1f, 0xb, 0x1b, 0xb, 0x1b, 0xa, 0xa, 0x1b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0a0a0a, 0xf0f0f0a0a0a, 0x1a1a1a0a0a0a]
def goalM : Nat := goal_558 &&& dom_558
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd7ee16253689e234
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000c000c0008800880044004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x938dfe762822d7dd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ac700c6cfe73018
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_558 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_558 goalM u ys) : RunD dom_558 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_558 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_558.map (· &&& dom_558)).sublists.all
  (rootCheck dom_558 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_558 roots_558 goal_558 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_558

theorem low_558 : Lower dom_558 roots_558 goal_558 4 := S_558.noCircuit

def dom_561 : Nat := 0xcc00cc0000000000
def goal_561 : Nat := 0x8800440000000000
def roots_561 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_561
def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (62, 63), (47, 63), (58, 42), (43, 42), (47, 46), (62, 46), (58, 63), (43, 63), (43, 46), (58, 46), (47, 59), (62, 59), (62, 42), (47, 42)]
def r1sG : List Nat := [0x2b, 0x3a, 0x3e, 0x2f, 0x3a, 0x2b, 0x2f, 0x3e, 0x3a, 0x2b, 0x2b, 0x3a, 0x2f, 0x3e, 0x3e, 0x2f]
def r2sG : List Nat := [0x3b, 0x3b, 0x3f, 0x3f, 0x2a, 0x2a, 0x2e, 0x2e, 0x3f, 0x3f, 0x2e, 0x2e, 0x3b, 0x3b, 0x2a, 0x2a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x2f2f2f2a2a2a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_561 &&& dom_561
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x47c54d71
  | 3, 0 => 0xa21cd3e5120fec33
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000000000880088000000000044004400000000000000cc0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6996966969969669
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8eb7ac45
  | 3, 0 => 0x8eb7ac4573f19ccc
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
  | 0 => checkCutEntry dom_468 roots_468 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_561 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_468 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_561 == dom_561) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_561 goalM u ys) : RunD dom_561 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_561 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_561.map (· &&& dom_561)).sublists.all
  (rootCheck dom_561 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_561 roots_561 goal_561 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_561

theorem low_561 : Lower dom_561 roots_561 goal_561 4 := S_561.noCircuit

def dom_566 : Nat := 0xcccc0000cccc
def goal_566 : Nat := 0x444400000c0c
def roots_566 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_566
def pairsG : List (Nat × Nat) := [(14, 46), (6, 38), (43, 11), (43, 42), (7, 3), (14, 10), (47, 46), (35, 3), (15, 11), (35, 34), (6, 2), (39, 38), (6, 46), (43, 46), (6, 3), (6, 34), (35, 38), (35, 11), (35, 42), (6, 10), (39, 46), (7, 11), (7, 38), (14, 11), (14, 38), (14, 42), (15, 46), (43, 10), (39, 3), (39, 34), (35, 2), (15, 3), (43, 3), (43, 34), (7, 2), (14, 2), (47, 11), (47, 38), (15, 10), (47, 42), (35, 46), (6, 11), (6, 42), (7, 46), (35, 10), (14, 3), (14, 34), (43, 38), (7, 34), (15, 42), (15, 38), (39, 11), (7, 10), (39, 42), (47, 3), (47, 34), (43, 2), (47, 10), (15, 2), (39, 2), (7, 42), (15, 34), (39, 10), (47, 2)]
def r1sG : List Nat := [0xe, 0x6, 0x2b, 0x2b, 0x7, 0xe, 0x2f, 0x23, 0xf, 0x23, 0x6, 0x27, 0x6, 0x2b, 0x6, 0x6, 0x23, 0x23, 0x23, 0x6, 0x27, 0x7, 0x7, 0xe, 0xe, 0xe, 0xf, 0x2b, 0x27, 0x27, 0x23, 0xf, 0x2b, 0x2b, 0x7, 0xe, 0x2f, 0x2f, 0xf, 0x2f, 0x23, 0x6, 0x6, 0x7, 0x23, 0xe, 0xe, 0x2b, 0x7, 0xf, 0xf, 0x27, 0x7, 0x27, 0x2f, 0x2f, 0x2b, 0x2f, 0xf, 0x27, 0x7, 0xf, 0x27, 0x2f]
def r2sG : List Nat := [0x2e, 0x26, 0xb, 0x2a, 0x3, 0xa, 0x2e, 0x3, 0xb, 0x22, 0x2, 0x26, 0x2e, 0x2e, 0x3, 0x22, 0x26, 0xb, 0x2a, 0xa, 0x2e, 0xb, 0x26, 0xb, 0x26, 0x2a, 0x2e, 0xa, 0x3, 0x22, 0x2, 0x3, 0x3, 0x22, 0x2, 0x2, 0xb, 0x26, 0xa, 0x2a, 0x2e, 0xb, 0x2a, 0x2e, 0xa, 0x3, 0x22, 0x26, 0x22, 0x2a, 0x26, 0xb, 0xa, 0x2a, 0x3, 0x22, 0x2, 0xa, 0x2, 0x2, 0x2a, 0x22, 0xa, 0x2]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x60606020202, 0x70707020202, 0xe0e0e020202]
def goalM : Nat := goal_566 &&& dom_566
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
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 3, 0 => 0x7f455a2a
  | 4, 0 => 0x7f455a2a669c719d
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
  | 0 => checkCutEntry dom_534 roots_534 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_566 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_534 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_566 goalM u ys) : RunD dom_566 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_566 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_566.map (· &&& dom_566)).sublists.all
  (rootCheck dom_566 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_566 roots_566 goal_566 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_566

theorem low_566 : Lower dom_566 roots_566 goal_566 5 := S_566.noCircuit

def dom_570 : Nat := 0xcccc0000cccc0000
def goal_570 : Nat := 0x88440000888c0000
def roots_570 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_570 : Lower dom_570 roots_570 goal_570 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000, 18, 26)] (by decide +kernel) (by decide +kernel) low_541

def dom_578 : Nat := 0xcccccccc
def goal_578 : Nat := 0x888c0c0c
def roots_578 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_578 : Lower dom_578 roots_578 goal_578 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00, 18, 26)] (by decide +kernel) (by decide +kernel) low_558

def dom_581 : Nat := 0xcccccccc00000000
def goal_581 : Nat := 0x8844444400000000
def roots_581 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_581 : Lower dom_581 roots_581 goal_581 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc0000000000, 50, 58)] (by decide +kernel) (by decide +kernel) low_561

def dom_582 : Nat := 0xcccccccccccccccc
def goal_582 : Nat := 0x88444444888c0c0c
def roots_582 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_582
def pairsG : List (Nat × Nat) := [(51, 59), (43, 59), (26, 27), (58, 59), (15, 31), (30, 31), (62, 63), (14, 46), (22, 54), (55, 63), (22, 23), (47, 63), (7, 23), (6, 38), (51, 50), (51, 19), (26, 10), (26, 18), (58, 50), (43, 11), (58, 42), (43, 42), (7, 3), (62, 54), (14, 10), (47, 46), (35, 3), (15, 11), (22, 18), (35, 34), (55, 54), (55, 23), (62, 46), (6, 2), (39, 38), (58, 63), (26, 59), (35, 59), (51, 63), (43, 63), (7, 31), (22, 31), (14, 31), (6, 46), (6, 23), (30, 63), (6, 54), (39, 63), (26, 31), (15, 63), (58, 54), (26, 50), (58, 27), (35, 19), (43, 46), (6, 3), (26, 19), (35, 50), (6, 34), (51, 54), (51, 27), (51, 23), (43, 27), (58, 46), (35, 38), (35, 11), (55, 31), (26, 11), (47, 31), (62, 31), (35, 42), (26, 42), (6, 10), (39, 46), (22, 50), (55, 59), (22, 19), (47, 59), (30, 46), (30, 27), (62, 59), (30, 54), (39, 23), (7, 11), (7, 38), (6, 18), (30, 23), (39, 54), (14, 11), (14, 38), (15, 23), (15, 27), (22, 38), (7, 19), (14, 42), (15, 46), (58, 18), (43, 10), (39, 3), (39, 34), (51, 18), (58, 10), (35, 2), (26, 2), (15, 3), (51, 3), (55, 50), (55, 19), (58, 34), (30, 10), (43, 3), (30, 18), (62, 50), (43, 34), (7, 2), (51, 34), (14, 2), (47, 11), (47, 38), (22, 2), (62, 42), (55, 38), (15, 10), (47, 42), (62, 38), (26, 63), (35, 63), (6, 31)]
def r1sG : List Nat := [0x33, 0x2b, 0x1a, 0x3a, 0xf, 0x1e, 0x3e, 0xe, 0x16, 0x37, 0x16, 0x2f, 0x7, 0x6, 0x33, 0x33, 0x1a, 0x1a, 0x3a, 0x2b, 0x3a, 0x2b, 0x7, 0x3e, 0xe, 0x2f, 0x23, 0xf, 0x16, 0x23, 0x37, 0x37, 0x3e, 0x6, 0x27, 0x3a, 0x1a, 0x23, 0x33, 0x2b, 0x7, 0x16, 0xe, 0x6, 0x6, 0x1e, 0x6, 0x27, 0x1a, 0xf, 0x3a, 0x1a, 0x3a, 0x23, 0x2b, 0x6, 0x1a, 0x23, 0x6, 0x33, 0x33, 0x33, 0x2b, 0x3a, 0x23, 0x23, 0x37, 0x1a, 0x2f, 0x3e, 0x23, 0x1a, 0x6, 0x27, 0x16, 0x37, 0x16, 0x2f, 0x1e, 0x1e, 0x3e, 0x1e, 0x27, 0x7, 0x7, 0x6, 0x1e, 0x27, 0xe, 0xe, 0xf, 0xf, 0x16, 0x7, 0xe, 0xf, 0x3a, 0x2b, 0x27, 0x27, 0x33, 0x3a, 0x23, 0x1a, 0xf, 0x33, 0x37, 0x37, 0x3a, 0x1e, 0x2b, 0x1e, 0x3e, 0x2b, 0x7, 0x33, 0xe, 0x2f, 0x2f, 0x16, 0x3e, 0x37, 0xf, 0x2f, 0x3e, 0x1a, 0x23, 0x6]
def r2sG : List Nat := [0x3b, 0x3b, 0x1b, 0x3b, 0x1f, 0x1f, 0x3f, 0x2e, 0x36, 0x3f, 0x17, 0x3f, 0x17, 0x26, 0x32, 0x13, 0xa, 0x12, 0x32, 0xb, 0x2a, 0x2a, 0x3, 0x36, 0xa, 0x2e, 0x3, 0xb, 0x12, 0x22, 0x36, 0x17, 0x2e, 0x2, 0x26, 0x3f, 0x3b, 0x3b, 0x3f, 0x3f, 0x1f, 0x1f, 0x1f, 0x2e, 0x17, 0x3f, 0x36, 0x3f, 0x1f, 0x3f, 0x36, 0x32, 0x1b, 0x13, 0x2e, 0x3, 0x13, 0x32, 0x22, 0x36, 0x1b, 0x17, 0x1b, 0x2e, 0x26, 0xb, 0x1f, 0xb, 0x1f, 0x1f, 0x2a, 0x2a, 0xa, 0x2e, 0x32, 0x3b, 0x13, 0x3b, 0x2e, 0x1b, 0x3b, 0x36, 0x17, 0xb, 0x26, 0x12, 0x17, 0x36, 0xb, 0x26, 0x17, 0x1b, 0x26, 0x13, 0x2a, 0x2e, 0x12, 0xa, 0x3, 0x22, 0x12, 0xa, 0x2, 0x2, 0x3, 0x3, 0x32, 0x13, 0x22, 0xa, 0x3, 0x12, 0x32, 0x22, 0x2, 0x22, 0x2, 0xb, 0x26, 0x2, 0x2a, 0x26, 0xa, 0x2a, 0x26, 0x3f, 0x3f, 0x1f]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x60606020202, 0x70707020202, 0xe0e0e020202]
def goalM : Nat := goal_582 &&& dom_582
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 142
  | 6 => 438
  | 7 => 204
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78f9ead6
  | 4, 0 => 0xffe24f6af22c5f0fd9d0a2bcc174c7c69a09669a81ad8ba477b122a7728dd46762bc773a4dd095f7084030cd0798787a068a770b
  | 5, 0 => 0x707fbec96d73704d6c215ca76bfb29086ab7ca9d6966bfe368e7824567bb8e356798209367612ef166f4e65366cf9d7e66c0fc476610243765e960a165c8f2436392789862439b2460533eed6044504b5ffe9a625fd63ca35ba69fc85a55950e5761aca65447b48452f16507525befa7507d4736504ba16b4f0553fb4a7de8ba434ac4d2414e778a4013d5f03ded461d37e5535336610cbe3415003530be648929c245322799f2cf2387e2fa218d173b1e367b8f1ce1671c1cd3aaac19c1843117a73458127bec661141701e0fe7b2430f3e17d90c5de9be0aa16ba309240f5c076791410731736a0574f54f052ab60a03a66f7501d41a5e0190e253004fd3c9
  | 5, 1 => 0xde6f3f6ddce60bb8dc831c25dacbbbdfd3a706cfcd71e202cbe1f5f7c7695d6dc61a01cbc4c8f711c171737ebe5f4d03be1ad7d2bc44fd2abb4b2bd9bb08b157b8ee617eb5371e64b42eeb77b26048a9b15c127daf4e222eae539c35adbe26d5ad33d255a18a01b8a02e09a09ec1c3889d7267e69cf42f3e9c215d2c9bd310819b3d26f79b01934c992758ae9900378795d0bd02951603e192a03dac921bbdf08e6f490f8ab35af7893e895287b506e18797c45e85d10d8c85168cf0845de9fc826b4e0a806157c87e539bb07d44cd7a7cef4e697b98feec7b4175357927255c78f33b507842634077fb314c77a3781b72768f547248ed76718786ba70e2ae5c
  | 5, 2 => 0xfbff7578f91f1695f707a7e9f42c10c7f3b10c3df119ea4ceeff9a73ee21ca4cec24c8e8ec02c322e2d7912ee28b0eefe13344badff83233
  | 6, 0 => 0x2c4c653f2c1e581f2c16698a2a50634b2a43204e29eba73d28c7bc7328a348ea2798602f27950792272b5c7e2718bae726b1ccdb26950b912624522625f4bc3225261ef52516a9fa246dab0723c1cc70238ab9d5235b312f23003697229e2086211c08d42114aaa420b5daab20245bfa1fa6c3a01e8e7aa71c2cc0341b637b4e1b1f1a0319f510ec18e2d7a51810e145180cdfa21714e2d115a8fd4314aa9c3513db086f13764c6112fe396b12e46af112df887a12b93bb811e86c7d11d7b02a111facb610abbc1a0fa79dbf0f2d10c40ccc9a2b0975fe7f097011d7073bf747056e62fd0543ca630477cfb603dd02b10206a57d013df55400ad49710005b254
  | 6, 1 => 0x585045995538acc554f587f854a0f8fc52d774af519eec4c51718c46514ae2cf512998fc508ba74f4fc054cc4f5fb33f4e1e18974defbe9a4dcdb8da4d9b6cfc4cc7c91a4c69b9204c3253ba4b51c4ed4abda14d4a771d2e4a53ab494a22057e48dbb80e4864872b477a61ad46b5f88245e45d2345b8d6b44544e61844b45c0d43fc3519427e7db641ba077e418e0e7840b87b2a3f8737743e5434163e0f62553e0918653d8e15c33c6198243c0cc1713be694cb3bbd7f913b906b913b8c04d63a958a113a377a1737efc67537585dfe34c142c6334694253250ebe2319474df3178db933152a7f430a047fd2e7ceaee2e4bbd732e3f01312e3dd9332c7a91ba
  | 6, 2 => 0x79335f9778d5281a7827403f7726dc27770a885476d855ba76b2221b7653317c756daa3a7517ec62739e7b58737c46ad7325c7797319571a7272874871abdf667126bb2870a059b470865d4c707feb567048b30c7029958f6fe1c5006f922af16d4c82ea6c1f51896c020f066b0a38006ab593756a61a1636a5622dc6a31b8e4699a41026741f759670b05b766d33805666066a065f7c0ba64a40b93648e2eb0644f1228633d23f662bde658623229c06191f2486137930460cb4a666097605a5fe6884a5f9f56565f4bf2bc5f2871d85ef84f5e5ed8f5685d2b535e5d05b36c5ca644865bf557105b3440495a29a3005a1ab45e596c6a2458af597b5879ba10
  | 6, 3 => 0x9751bfba9748cbf996cb652196ca93519677b96196487e4995f7c13f95be6e0f94d7f75f93ed997293b1d1e592a03dac926bfff492069005918f3a8d9100c0859037c51c8f8e17318f3e671e8d73c7588d4ba5788ce645af8c76a1bf8bc7bf138b1850db8ab6cc838a13d634898eb1f68948927c8914f896890a94c388e7e224888570858845ad2287b0254186d6aeda86bca9c286bad7e28665e8928638164a85f86e488498544884163f4083de1e6f83dbda2e83c1ddc683bb0d2182b22a5f829faedf827af21580dc64de808856237fa7719f7eecf1037ee9c8ec7d96bdfd7d4892e17cffe6897bcc800b7a7d87217a7d77d37a4462b67a1024fe79d6b74f
  | 6, 4 => 0xbd21a58fbc494f3fbb47d791ba8aa906b8df5f01b835b116b7f13be5b61b613db5bd7588b4df156ab4bc1ae9b3cad996b2c4c591b1657f3db1206f4fb057bf26af905ec5af7e48bfaf0d8277adc9d3a3ad38151cacbdd925ac27ad13ab9a6dcda983fec3a9159888a7fe41c0a79162d1a61fd87ba5dbbe26a5befcdca5a7806ea5085901a4a7a614a451de10a40dba49a3e92234a2f3ef7da285227aa2386c2ea1a46d72a1809a6fa0ceda24a09286889fccfcf49f7fef9f9f2d23ab9efacb619d783e789d1c3eac9d0bf5da9c46153d9bc0f0ff9ba42fb59b1a212d9a53794b9a046db399ce550d9927853b99264222991509bb98f04cf19898279b986a5553
  | 6, 5 => 0xe55643fce536bcf3e4f0e924e4250046e3db0c98e31cf6d4e31c6d1ae2e67165e238e608e1ffa850e181bee2e1353ebbe0f3d573e077cdb7e03f83cde029cda8de650f6ddcd331fcdcadf541dc72737bdc617302dc0e8e54dbd035d1db1e8ce1db0e73c1dab8df09da40fa0ad91bd7cfd8985ce4d8965b6fd6a3bf7dd6598038d6451927d5bcf185d55e8282d4d539a3d389776dd1b568aad118a2d3d035c1f4cee0e920ce7b8e48ce55252ecc88f256cc32d064cbcfa704ca7bb638c9b472ccc8dc34b8c8367217c7d4bd90c79dff69c79c573dc4fc7830c47e21e4c4627cdbc4526d97c28b4df7c26fe0e9c20fc8a9c1cddc07c1c29dcec060e911bf4a72bd
  | 6, 6 => 0xffcfe983ff4b5962ff39b13afeed6dadfebe3e4afeb08c5dfeb009d1fe980aabfdcdea76fc885ff3fb8463e8fb67a29efb56d0f8fb416efffa941014fa8f5ad9f991c7f6f99119b1f93bcf50f8a17422f85e1653f82dc83cf80cba69f7888305f63b2c4af5d5d98bf54befd8f470bf35f431e759f3bb9a76f37b0447f3319ffff2bbe169f25c0cb1f12e39e5f11a2389f0c83466f045994eef0bb64bef057105ee0274daeceefda2ec23c139eb5c8a31eaf04e5feab98f19ea569f86e9263880e8d5fe86e848e36ee776b832e71c4688e6204bc7e5fb2cfb
  | 7, 0 => 0x5abd7c245a16ac5258fed5eb550aa45c54f0a7f45493e03751accc47519e976050270f444ffbdf2b4ecbec0b4e775d0f4e048baa4bac42014b75505f4a620b6249361752469c746844940560446ee2c143e9be834342eeb141108f2e3b906b91376479d6375b1cdf360a06f435bcf8de3593e3a4353f920634f21605346bee24340dde2a3261c65731c62a88307abcea2e5a1d8c28cc1d6e2846f9302846d5c02624522625f859202279acfd20ef1efa1ffab6391efc83081e37a9471d611de81c8ea93d1c42e6d11b62b52d1716707d15e3263b1265208e11e745580ebcdff10e9533100e55f1e50cbacf040c2db3ec0aff563907013d98031f733902c33f0d
  | 7, 1 => 0x9d619a929c5b868d9a68ea9b990387be93cbf1a9933e92d792fca635912823cd8fa266ca8dc3fd858d7fe3308c76a1bf8c4bcb1e8be22acd8a2947848a0e292f89647b44880a6c19874a2b6b868ddcf185eae51783ea3a478365160982be4637824f397d8186895480ad12ed803c4ca5800e7a5d7e6eb85b7deca3537bccf7e87ab2c8f17a4462b6792d0bee78c02cff77d11705770a885476d64a9c7517ec62741ac6c971fda45270e0ec6770aeb9cd7029958f6eee50756d74df6b6cefbb2d6cbb685e6c48eb5b6b8243796afd1f3b6aa30d826a9ac9006a564f696a43d3e96a1f171f688089e864e09c136370a5156036cab35eaead5e5e7a6fa65b42a062
  | 7, 2 => 0xe8e21a5ee42d0399e32888f2e238351ee0f2aa9be0023b5ddfd1ed46df2ca80fddfb6459dcc860fbdbd60c63daecbb07dad5c509da0031bbd6a9960fd5a699e4d3356fabd26cbf82d07a2390d008e8cccfed0878cfc6d4d9ce3e628fccb32e16cac09224ca8a966fc8b74d33c64ed4a3c6093477c59f8963c4a9ce75c4521a4bc38ad6dfc2b298cbc25d0413c174637cc03a8079bfd484f9bf88d789be292faabd02a78cba2d4ec7b6850e2ab61fb352b500d873b4539a72b337d50cb15897d6afbf5214af93d99bada13da9acef6541ac6a4103ac06a1e5a966c2d8a7c2eeeda73dcaafa3ad316ca2ebfc9b9fb222399fb150899f9560ef9dbf86479dbeb010
  | 7, 3 => 0xfd4d224dfb7f2d79fb1a716bfa83ad84f8c3d1c0f7e92250f7e09709f7238660f3adcf32f30a4054ec92457ce956989d
  | 8, 0 => 0xdf84bc13c46c8605ba10e48cb4575320b05b723dab2efbe99737fea58756474383ffab97741ac6c970e0ec676eee50756256edfb60d130f85eaead5e58851171551904755493e03753ed106547daefbd2c382a6a1ffab63908934404
  | 9, 0 => 0x58851171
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
  | 3, 0 => 0x1113a33
  | 4, 0 => 0xc3159ab482ccb854c310b854cf86217488ad1854cf115a3486ccb854d1013a34cf015a44c2ac8854c3115a7482aca854809d1824
  | 5, 0 => 0xdcac7870ab9f0ab1c0170c74e8c12e188cd5855cf015a304b9e027465573972a3c3ac0669d1855665c7870abbb3c04e8d77672e3c3ae8c2ad38f5c2acf0f0aba30c0569d63c656542ae180acf055
  | 5, 1 => 0xcf8558e04ba30d08ead73ce8eac02c75eac3855d11d5a70eb1d59e0e1570b3564c7ae180cd59358ecd58706b015a30a0973ce8eac52e7c25c7805cf8601700bbb3c0508d55951e1c2ae8ceac7875
  | 5, 2 => 0x78cd58f0ebcf3ce8ead7767bf00bae78eccb8b5cf01cb356b6a747561570ab1c1412e7c2f558e592cd5870ab9e3970e0170c77a5c2ae7c25c7825d79e0332eb863bb2e1573e1805c12e7c31d59a5
  | 5, 3 => 0xc31d39704b9f0c7569173c0465caac066b11855c25c78504b9f0bd2e3d6033465c2ac066c0b855c31cc9704b860170a097767808cbac766ac9875cf85d971eb9f0c07a5d75e780acaaeecf018175
  | 5, 4 => 0xdd9e3ab18b019b24e8d602b46542ae8c31d3a35ceac78700b85eab1e15746780ad1aee80ad1855c2ed58f0ab8603d5615774060ac2ae7a93a3ab58ecd58b0ab019970a11404366ac2a679d1d5825
  | 5, 5 => 0xc3215950abbb3e12e3970ab4e3c12e7c31d5a55c3015a704b9e03a66ad70c72e542ae7ab1d9aa5db9e0332eb863972c156747561412c056542845cf1d59518b864332e1573c72e1c12c766ac6055
  | 5, 6 => 0xdd860170ab9f2e12e3d70c266ac2ae156547055c31d5a50aba33e1563963bd561c2ae7563c3825dd8558e0ab563ab0a0973e12e5472e5c31cb8558e5c38504b859971c1573c77a5c3ae7c3099ab5
  | 5, 7 => 0xcf015a300ba33ce8ead74618e9cbaee9d1d5855018622b0a9a30c7566563ab4e1c12e5c2ac7855563c38504b9deab1e1d70972a3c2ae8cf84b8f5c300b950abbb0971e154067c3115a68cf860175
  | 5, 8 => 0x30c9665c2ae178cd58e5c2cd58f06b1cb950e1570c066ac1ae8cf1cb875dd1cb870ab1d9ab201563c6665c2a8082cd5854ab1d9970ab863af2e156433561c2ace8eaca855
  | 6, 0 => 0x8ecd92b0e15b3c066c15856c3019b2569db7678ec95876c2cd58f0a05b0c066ac2816c3623ab0a09b667cb863ab6d99f0b3563980618ecd5935019d5951e1d73ce8ecd59560185e33563d4033563c3855cf86ac7665db3e1af1d9ab6
  | 6, 1 => 0xc31dbb32e15b3e18ead1826d39f0c72e55b3c7665ca876019f0c0560173e18e9d1956d3863b32e15b3d9ab1d9ab6c31d9a74615b6618eaca856c2cd92b4e3db7678eccb876c3563b35615b4e7c31d5956dd9f0c74e8db3c066ad1856
  | 6, 2 => 0xdd9f0c7385db74766ac3856cf863b5665db867c31deab6019f0c72e09766180cd58568ed19ab0e15b4e7c3019ab6e19f0c776adb3d08ecd5876cf863ad568db3d58ecd5976c31d9ab3e15b3c766ad4876c31e33356158067c2ac7805
  | 6, 3 => 0xdd9e3ab2e1db4e7c2ccb8f6cf363b32e1db3e1669d18f68ecd5950e15b667c2aca8f6d39f0c0665db3e18eccb896dd9f0c7508db3b364ac7876cf1d9ab0e05b0c76670b856d9859ab1e15b667c3015956cf863b32e15b4e7c2cd58f6
  | 6, 4 => 0x19f0c77a5d73e180cce176019f0c7765d77618eace056011de33561d70c766ad3056c31d5a30a09b3e16eccb8f6cf1d5972a1da3b358ac3856df9f0c7568db3e166ace0e6d79f0c776ada3b3565c3856cf86037665db3e6cb863ab6
  | 6, 5 => 0xdd9f0c75621a54766ac3856cf863972a15b3d38eaca876cecd5951e1da3b3561c2816a71d9ab0e15b3e18eaca896c31dfab0a09b3e16670b8f6dd9e9c7561db0c766ace85601863970a0973e1c11d9976cf863ab2a15b76766ac7876
  | 6, 6 => 0x1863bd561570c066ace056019f0ab1e097667ab1d9ab6c3623b32e15b767c30159c601af3c066ad40618eed5855019f0c0560973e18eacb806019ed4e8ead70c776ad1856cf859ab1c15a3b364ad3876cf019b0569db3b3565c7876
  | 6, 7 => 0xcf863ab4e49b0c766c95816cf859971e15b3e1bf1d9976cf972618eadb3e180ccb856dd9f0c75661b3e166ac7896cf870475655806780cd1975c2cd59c1e15806780cd8175019e3ab0e0170e08ecd5856dd9f0ab383db0c766ad0056
  | 6, 8 => 0x19f0c07aad406ecf0182b5cf85eab4e3db3e1ad1d9976c31d9ab3615b4e78eccb876cf85dab463db767c31d59b6d99e3ab2a1db3e180f55a76d79f0c7665d806ecf7e02b5019e3b3562d764766ac3856d39e3b3561db3e1a71d5806
  | 6, 9 => 0xe19f0c72e55b3e18eacc956cf8602b2a15b0df8ecd5856e1863b32e15806780ad1955cf863b32e118061563c2825cf1dbb32e1d8067c2f558f501019ab461573e18eacd95601019b05615406180ac282501bb3c0568d4067c2ed58f5
  | 6, 10 => 0xdd9f0c74e5db5e7c31d5956cf86f475655b767c31d8176cf1d99c2e1db3e18ead3956d99d9ab1e1db867cb863ab6c37a3b35615804066ac2845019e3b356317767c37e3976cf863b966adb3e15654785601863ab4e0970c76664b856
  | 6, 11 => 0xcf863ab2e09b3e1a31d9ab6c31d9970a09b3e180cd599601863b32e1573e18e8cb956c31d9ac4615b3e18e9cb956cf859ab363d806ecf863975c31d9a32e15b3ce8ecd5856cf863ab4651b0c7669cb856c31d9b02e15b767c31d1976
  | 6, 12 => 0xc31d9ab5015a3b356703856c3723b32e15b7678eace0760186433561540678eac3825dd9f0dc8e5db3e1a51deab6cf86fb3563db0c7665c2846e1863ab2a15b3e166ad38e6cf859ab323d8067c31cb955cf863ab2a11b3e166ac70d6
  | 6, 13 => 0xc31d5a72a15806dcf019ab5cf1d9970e15b767c31d4176d3863b364adb3e17ecd58e6019f2e18e5d73e180cd3976d19f0c7568d8067c2ccb8e5cf86e472e55b7618ead1856d79f0b3563db3e1bccd58f6cf6a74766adb7618ec15856
  | 6, 14 => 0xcf970dc8e5d8068cf863975dd9f0d18ead806ec31cb855cf859ab1e11b4e18ecd917601863ab2a1573d58ecd5856c31d9b24e8db3e1b91d5866cf859a32e3db3e1669cb8f6cf869c75609b3c066c95a36c31d5a32a15b3e166c0b8f6
  | 6, 15 => 0xcf86e332e3d8047561c2825cf1d9ab401d806166ac7055dd9f0c0569db0dc8eaca856019e3bd561d73e180cd5a8601bb3e1563973d88eccb876dd9f0df563d80618e5ca855c31d5950a11b3c77aad3876c31d5970a09b3e19f1ddab6
  | 6, 16 => 0xc3019ab0a09b3c756543856dd9e033568db0b3568c7856c2cd5a71e15b3e180ad3956c2cd82b1e15b767c2ad18f6019f0ab2a397767c2ad38f6dd9f0b0563db6e7c31d9976cf859ab503db3b35670787601970c7561570c066ad3856
  | 6, 17 => 0xcf019b0565db0c07ecd5856c31d9b15615b3e1971d997601bb3e12e3d73e18eb95a7601860332e1573c066ad1956c34e3ab0a09b667c31d3956c2cd58f0a09806ecf860175cf863ba66adb3e1568ca8f6d59f0c7665db3e1569ca8f6
  | 6, 18 => 0xe19e3b32e1db767c2ad40f6019f2e1563d73e180f19ab6cf1d9ab321db3e1b8aca8f6dd9f0c056a1b0c770cd5856c3719ab1e158067c25ca8f5c2fd9ab1e15b767c37158f6b11d9ab0e158061665c7855019f0c02e5570b3563c2846
  | 6, 19 => 0xcf859b25639b3c7669cb87601855951e1573d68ecd5876cf970dc563d8068cf8558f5018602b2a15406ec2ac7855c31d9b22e158068cf8602b5d99f0b34e3db767c31d917601bb0c056157667c3019a76cf85e33563db3b3563c3856
  | 6, 20 => 0xcf86033645d80618ecd5835d59f0b3563db0c768ccb856019e747565578678eaca876d59f0c066ad804e8ecd5855cf863be66adb8618ef19ab601bb3ce8ead73e170cd58f6db9f0b3563db84766ac3856cf563b3569db3e1bb1d9976
  | 6, 21 => 0xcf859ab2a39b3e1991d9976c31d9ab521580618eacf0558ecd5870a09b3c7569ca876dd9f0b35639b66780cd82b6c31d9972a15a3b3569c3856e59eac766adb7678ead3876cf859b22e3db3c766ad4076019eac7665d77618eccb856
  | 6, 22 => 0xc2cd92b1e15b767c301997601563b356157767c2c958f601863af561573e5c31d5976019e3972a1d73e1a11d5956c3019b25615a3bf66ac3856cf859ab2e39b767c30192b6cf863ab52558047665c385501bb3c72e1d4068c31d5a75
  | 6, 23 => 0xcf859972a3db467c31d5976cecd5a71e1db0c7665c2816cf1de33561db3e18ed99976dd863ab2e15b0cd8eccb856dd9e3ab501db3e180ccb956c36e3bc66adb3e18eaca816dd9f0cd8e5db3e2c3723ab6cf863ab4255b767c2ccb8f6
  | 6, 24 => 0x19d9971e1d776180cd5856011d5950e1570c068cd5856cf970d38eadb0c758aca85601a33c7561d73ce8ecd92b6c31d9b24e5db3e18ead180601ba3ab0e1570c7565ca856d99e3b34e1db0ca8eccb856cf866c72e5580478ccd5855
  | 6, 25 => 0xcf8f0c766adb0b356547856dd9f0c0565d806192cd5855d19f0d38eadb3e166ac7816c3019ab2a15b561b91d9ab6cf859ab423db761a71d5856019f0c72e01776166ac7856cefd9ab1e1db3e180cd5816019e0334e8d70b466ac7856
  | 6, 26 => 0x18603c66ad70b358ac7856cf867475655b0ca8eaca856c2cd5971e15b3e180acb956cf86f47669db0c066b15856c33a3b35615b5678ecd5876dd9f0ab2e3db0c756542816cf863bb5615b767c33a3ab6c34e3ab2a15b0c066acb856
  | 6, 27 => 0xe39e74766ad806eceac7875dd9f0c75689b3c766c8b876cf855972a3db7679d1d9ab6
  | 7, 0 => 0xcf863b3568c2be7c34e3b35655f3e18ecd82b0afbb3e1a71d9ab7019e3b3565c3b67c3723b35671c0678ecd5950ec033e18ecce176cf9b0dc8ecd5b80d99f0b3563d806ecf1d9ab0ed9f0c766acb95701b33e180cd5b6ecf863b3565df3e1a71d9b256e033e18edd9976
  | 7, 1 => 0x19f0c066ace300cf86c47665d8000cf863bb56a033e18ef55a76019f0c776ad1b67c3623b3568df3e1b11d9ab4ef9f0c77ecd5857019f0c7665c2b00cf4e3b3561d8067c31d9ab12c030c766ace056019f0c766ac2b00dd9f0c75671b667c31d9b256e00067c31d5825
  | 7, 2 => 0x33c066c15a80cf863b3566d8061b11d9ab0adc33e18ecd5a37e19f0c766ad3bf0cf863b360adc06ccf1d9ab0ec033e18eaca856019f0b356707b6ccf863b35655f3e1b9623b356e000618eac2825019f0e08ecd5b00cf863b35681b3e4c3723b356e00067c31deab5
  | 7, 3 => 0x19f0c7669cbb00cf863b3605d8067c35a3b356c035e7c31d9ab6019f0de8ecd5b00cf863b3569db867c3723b356faf3e18ecd5a37e19f0c77ecd5be7c31d9b0569dc067c2cd58f0ac033e1bf1d9ab601c33e18eccbb00cf863b356658067c3019ab0ac0006780cd5a35
  | 7, 4 => 0xcf863bd66ad3b80c31d9b05615806ecf863ab46c03767c31d5a76cf86e477ecd5be7c31ddb3568dc06ecf863b056c033e18ecd5a86019e3b356703b00cf86e47665d806ecf86fc756c03867c31d595601c30c766ac2b00019f0c7665d4067c31d9ab08c033e18ecd1976
  | 7, 5 => 0x186e4766ac2b00019f0c72e5540618efd9ab0ac03767c3723ab6cf863b356542b8001863b32e1540618ecd58508c0006ecf86397500033e18eacaa80c31d9ab0a098000c31d9ab0aa033e18ead1956019f0c7569cab0001bb3e18ead40618ecd5a30ac030c766ad3856
  | 7, 6 => 0x3467c31d5ae7c3623b3565dc000dd863ab0abc33e18ecd92b701b33e18ecd3b00cf859ab463d8067c2cd5a71ec033e166c158f6019f0c778cd5b00cf1d9ab0e15806ecf863ab50c00067cb863ab5019f0c066ad3b00019f0b356394067c3723ab2ad9f0c766acb857
  | 7, 7 => 0x19f0c766c8bb00018603356154000dd9f0c056a03567c31d9ab6cf863b364ad1b80cf863b866ad806dcf863b356c033e1b8cd58f6019f0bf66ac7b00cf623b3561d8000cf859971ea000618eaca855019f0c07ecd5b67c34e3b35615c000cf860332ea033e5c3723ab6
  | 7, 8 => 0xcf863b360acbb80c31d9b25615806ecf863b256d9f0c766ad1957cf863b3569cab80019e74766ad4070cf1d9ab0edbb3e18ecd5a37dd9f0c766ad3bf0cf863b3565dc000cf855951ea0006166ac7855e19f0c766acab80019f0c056554000dd9f0ab1eb9f0d28ecd5a77
  | 7, 9 => 0x1bb0c766ac2b00cf8603364ad80678efd9ab0ec030c768cd585600033c7665c3ae7c34e3b360adc067c3423b356d9f0dc8ecd5977019f0c766ad4b67c3723b35655c067c31d9972ac033c766ad3876dd9f0dc8ecd5be7c33e3b3568df667c3623b356e03767c31d9976
  | 7, 10 => 0x30c778cd5a80011d9ab0e154000dd9e3ab0eb9f0c766ace057019f0c7565cab00c31d9ac5615b3e1b94e3b356e030c766acb85601bb3e18eacbb00cf866c7665d80618ecd5950ad9f2e1b91d9ab7019f0b364ac7b00cf863b356058067c31d9ab42c00067ab1d9ab5
  | 7, 11 => 0x33b3563c3a80c31d9b2569d8067c2cd5971ec033e19d1d9ab6018654766ac2b00cf869c756558067c3019ab2ec033e166aca8f601863b356140b00c34e3b356158067c3019ab2adb33e18ecd82b701bb3e1a71d5b00dd9f0b3563d806ecf8603356c000678eaca875
  | 7, 12 => 0x1a73e18eccbb00cf863b34e8d806ccf863ab2ac033e1ab1d9ab6019e3b364ac3b70cf863b35671c06cc31d9ab0ac034e7c31d9ab6cf86c4766ac2be7c31d9b2565dc000cf863ab00bb33e1b91d9ab7
  | 8, 0 => 0x19f0b3563d4067c3019ab5019f0c7565540618ecd585501bb3e18ead73e1b91d9ab6cf863bf66ad8067c31d9975019f0c766ad73e18ecd5a36cf863b3569db3e18ecd82b6e19f0c766adb3e1b11d9ab6cf863b35615b3e18ecd59c6
  | 8, 1 => 0x3667c31d9ab6cf869c766ad80678ecd5875cf863b3565db3e18ecd5956dd9f0c766adb3e18ecd92b6
  | 9, 0 => 0x67c31d9ab5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc00cc00cc00cc000000cc000000c0000000c000000044cccc0044cccc000ccccc000ccccc00040c0c00040c0c0000cccccccccccc0000cccc0c0ccccc0000cccc0000cccc00000c0c0c0c0c0c00000000cccccccc00000000cccc000000000000c8c8c8c800000000c0c0c0c00000000088888888000000000c0c0c0c
  | 1 => 0x880088008888888880808080c0c0c0c0808080808888888880808080808080804444cccc4444cccc4444cccc4040c0c044444444cccccccc444444444c4c4c4c444444444444444440404040c0c0c0c00c0c0c0c0c0c0c0c04040c0c04040c0c04040404cccccccc040404040c0c0c0c00cccccc000c0c0c00cccccc0000cccc
  | 2 => 0xc000c000c0c0c0c08c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0c88888888cccccccc8888888888888888888888888880000088888888880088008888888880808080888888880000000088880000cccc000088880000c8c8c0c0888800008c8c0c0c8888000088880000888800008080000088880000000000008880888088808880
  | 3 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c800c800c8c8c8c8c0c0c0c0c8c8c8c800000000c8c8c0c0c8c8c0c0c8c8c0c088880000c8c88888c0c00000c8c80000c8c80000c4c4c4c4c4c4c4c4c4c4c4c400000000c4c40000c4c40000c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000cccc0000c0c00000c0c00000
  | 4 => 0xcc88cc00cc88cc00cc880000cc880000cc44cc44cc44cc44cc44cc4400000000cc440000cc440000cc00cc00cccccccccc00cc00ccc0ccc0cc00cc00cc88cc88cc00cc00cc00cc00cc000000cccc0000cc000000ccc8c8c8cc000000ccc0c0c0cc000000ccc00000cc000000cc888888cc000000cc880000cc000000cc000000
  | 5 => 0xcccc0000c0c00000cccc000088880000cccc000044440000cccc000000000000ccc8ccc8cc00cc00ccc8c0c0ccc8c0c0ccc88888ccc88888ccc0ccc0ccc0ccc0ccc0ccc088808880ccc0ccc000000000ccc00000ccc00000cc8c0c0ccc8c0c0ccc88cc88cc88cc88cc88cc88cc00cc00cc88cc88c080c080cc88cc8800000000
  | 6 => 0xccccccccc8c8c0c0ccccccccc0c0c0c0ccccccccc0c00000cccccccc88888888cccccccc88880000cccccccc80808080cccccccc44444444cccccccc0c0c0c0ccccccccc00000000cccccc00cc00cc00ccccc0c0c0c0c0c0cccc888888888888cccc808080808080cccc0c0c0c0c0c0ccccc0000cccc0000cccc0000cc000000
  | 7 => 0xccccccccccc8c0c0ccccccccccc00000cccccccccc880000cccccccccc00cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc28c0e5c30bc1f473ea0db66f440f70102880e1010001c0438000240d000c70102800c0010001c0400000200d0000700ccf6414effbc375346e2dfa63f683d92cc7e435eefbc23537ee2dde62f68f8934002404200000043426000a024280002ecf6e1cefffef7db47ebffb63f6b3db6ec7641ceefbc23db47ebddb62f6b3896cc76414eefbc235346e2dda62f683892600240c2000000cb436900b0242b0006a494a180ff7ad588058b7f12194335b42080a0801042d48801092210100305248494a100ff7ad50004827f02194035b08494a100ff7ad50004827f02194035b004040100ac180000000201000840101020000080000000880109001000030004
  | 1 => 0xc664102ac182010404201800a6818128ef4ad0cfffeff140482ff06db403fb00e640d0cac9c2a1400028104ca401a100e640d0cac9c2a1400028104ca401a10fdf7f1effffff7fbc7ffffbf3fff3dfeddf7f16ffffff773c6f6ffaf3ffc3dfab595b1a1ff7bd5a8859f7f1b19d735fcb191b0a15363d5a8859d7e1b119725ecb191b0a15363d5a8859d7e1b119725ec9595a100ff7bd52004827f0319c035f0600a52f3000000cbfb7d00f8243fc00f600250e3000000cbc37d00b8243f000ea494b1a1ff7ad588859f7f1a195735bc200010a100000088811d00180017000c4a6a4e5e00842a577a6080e4e628ca03ce7e4f5eefbc2b577ee2dde6ef68fa93
  | 2 => 0x9df5a100ff7bf53004827f031bc03df06a6a5eff00842adffb7d80fce63fca0f620a5ef3000008cffb7d00f8e43fc20feefeefdefffeffdf7febfff6ff6bffb74e6e4f5eac9c2a577a6281e4ee68da134a6a4e5e00842a577a6080e4e628ca034e6a4f5e8c842a577a6280e4ee28ca134e6e4f5eac9c2a577a6281e4ee68da134a6a4e5e00842a577a6080e4e628ca032288ae901042dc8c39092250d003c725869caf10ff7add043c827f42d940f7b122080e900000088c39090050c003c20502080e100000080438000040c000c20102080e100000080438000040c000c20102080e100000080438000040c000c2010e664d0eac9c2a1440428184ca681a12
  | 3 => 0xdfffef5effffff777ee2ffe7ffe8fff35f7bef5ecfc7ea777a62a4e5efa8caf3dfffef5effffff777ee2ffe7ffe8fff35b6b4e5e00852a777a6080e5e6a8ca439ffdaf1cffffff343c82ff47dbc0fff11b690e1c00852a3438008045c280ca415bebee5e10c7fe777a60a2e5f6a8cf631389ae101043dc2438002241d080c761bff5bdadffffffbc859fff1fdbd73ffc1b611c2d00852a348014800dc2940a483381bca11043dcac811d2219d097076cbff5ad8cffffffbc058bff17dbc33ff49ff5ad0cffffff340482ff07dbc03ff01b610c0c00852a3400008005c2800a403381ac801043dcac01092211d08307641381ac001043dc2400002201d0800760
  | 4 => 0x3f7bffb3cf43e8bcf95f24d9cbbfcaff3309beb10043c8acb91d2059c097c26dbdf3f1a3df63f5b8c5df7e9b1bbf2dfe1963502300012030c054008902bc084a3181b0a11043d4a8811d22191097056cbdf7f1a3ff7bf5b8c5df7f9b1bff3dfebdf7f1a3ff7bf5b8c5df7f9b1bff3dfe3d77f1a3ef5be0b8c15f25990bff18fe3d73f1a3cf43e0b8c15f24990bbf08fe3181b0a11043d4a8811d22191097056cb595b1a1ff7bd5a8859f7f1b19d735fcb595b1a1ff7bd5a8859f7f1b19d735fc3181b0a11043d4a8811d22191097056c3505b1a1ac5bc0a8811f211908d7107c3101b0a10043c0a8811d20190097006c3101b0a10043c0a8811d20190097006c
  | 5 => 0x1389be311043dc24b8142249d094c76913091e3100010824b8140049c094c2493389beb11043dcacb91d2259d097c76d13091e3100010824b8140049c094c2497f7bffffcfc7eafffb7fa4fdefbfcaffbffdbfbdffffffbcbd9fff5fdbd7fffd7fefffffbcdffefffb7fa3fdfeffdf7fbff7fdafffffffbcc5dfff9fdbff3ffe1f675d2fac9d2a34c056818dcafc1a5a1b635c2f00852a34c054808dc2bc0a4a3381bca11043dcac811d2219d097076c730bfef30043c8effb7d20f9e4bfc26f7f7fffffefdfeafffb7fa5fdefffdaff7f7bffffcfc7eafffb7fa4fdefbfcaff5f7fff7fefdfea77fa76a5edeffcdafb5b6b5e7f00852a77fa7480ede6bcca4b
  | 6 => 0xdfffff7fffffff77fef6ffeffffcfffbdfffff7fffffff77fef6ffeffffcfffb5bebfe7f10c7fe77fa74a2edf6bccf6b5f6f5f7fac9d2a77fa7681edeefcda5b5b6b5e7f00852a77fa7480ede6bcca4b5f6f5f7fac9d2a77fa7681edeefcda5bfbfbfeff53e7fffffffdfefff7bfefef7b6b5eff00852afffb7d80fde6bfca4f5b6b5e7f00852a77fa7480ede6bcca4b3f7bffb3cf43e8bcf95f24d9cbbfcaff9ffdbf3dffffff34bc96ff4fdbd4fff95f6f5f7fac9d2a77fa7681edeefcda5b1f6d1f3dac9d2a34b816814dcad4da59730b5ef3000108effb7d00f9e4bfc24f3389beb11043dcacb91d2259d097c76d3309beb10043c8acb91d2059c097c26d
  | 7 => 0xffffffffffffffffffffffffffffffff7bebfeff10c7fefffb7da2fdf6bfcf6f7b6bfeff00c7eafffb7da0fde6bfca6f7f7bffffcfc7eafffb7fa4fdefbfcaff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x12dfdfdd36f614012fac5006f4c6f50000018c1124e614002b2c5000d086d5000000000004c6000028045000c08015001ffff7ffd3ba47cb8ecc48077fff61801ffffffff33857cb87e808073f7fe0800dbff7ff412805ca068800023d7f40009ffefbffff7cd3fff5f11f07bf7bb4b41ffefbfffb38d3cbd5f008073f7ba0841ffe73eed31843cb84c008072f7920800dbefbff692891ca55b000023d7b800484b4ebf72d6c913e71b117029d4b9434800088112c649034713117009002943480204b042d4c903e71b117008c4894348000000004440034200117008000143080204b042d4c903e71b117008c48943404b4ebf72928910a51b000021d4b8004
  | 1 => 0xe0204b042d4db83e71b3b7f88c489e7fe0000000044400342003b7c880001e70e0204b042d4c903e71b3b7c88c489e74e0000000044400342003b7c880001e701ffff7ffd3ba47cb8ecc48077fff61801b4b1408d29246c18e4c480562b461809ffffffffffed7fffffd5f07fffff5b41ffffffffbbad7cbdffc48077fffe1841fdfb4fbd2b247c18e4c480773b761809240000096d64235a8455f05c28035b00dbfffff6929bdca57b800323d7fc00f0dbff7ff412805ca068800023d7f40008dbfffff6d6c95fe77b91702bd7fd4340dbfffff692895ca57b800023d7fc0041ffffffff3ba57cb8fec48077fffe1801fff77eed39a47cb8ecc48076ffd6180
  | 2 => 0xe000000084444234a043bfc982001ef06dbfffff6929bdca57baa0fa3d7fca4fedbfffff6d6dbdfe77bbb7fabd7fde7fe4b4ebf72d6db93e71b3b7fa9d4b9e7fe0204b042d4db83e71b3b7f88c489e7fe00000000c45a8347013b7f880001e7fe02000000909a83e5013a7f808080a7fe0000000044528342003b7f880001e7b60000000000128000002a0f800000a4be00088112c65b8347133b7f890029e7fe00008002c45b8347133b7f880009e7fe4b4ebf72d6db93e71b3b7fa9d4b9e7fe00008002c45b8347133b7f880009e7fe0000000044528342003b7f880001e7b60000000000128000002a0f800000a4be02000000d4da83e7013b7f888081e7f
  | 3 => 0xf2604b04bfdffa3ff9f7fffdcec8bffff26000009b9bea3fd857effd4a882bfff240000096d76a35a847fffdc2803ffb7240000092936a018846e8fd42802bcbf2400800bed7fa35f977fffdc280bffff2400800bed7fa35f977fffdc280bfffe000000004c728342807f7f8c0801f7be00008002cc7b8347937f7f8c0809f7fffdfb4fbd6f647f5ae4fffcff3b77ff07b4b1408d29246c18e4ee8cd62b46bc0e001841104e604342a0ff7c8d0865f70f6f4ebf7bffed33ff9f7ffcfdfcbbff4f240000096d64235a847ffcdc2803ff072400000929242018846e8cd42802bc0e00088112ce690347937f7c8d0829f74e000000004c600342807f7c8c0801f70
  | 4 => 0xed202822ed4dfbfef173bff98b399effe00008002c45b8347133b7f880009e7fffffb4fbdbbbefffde5fefff7bbf6bff7b4b1408d2936ec18e4ee8fd62b46bcbe001841108a3ac345a1fe7f850864b7fedb4ebf7ed6dfbfef1f3bffb9f7b9effed202022cd4debfef053bff98b391effed206b26ed4dfbfef1f3bff98f799effed202022c909ebfed053aff90b390affe00088112c65b8347133b7f890029e7fe0204b042d4db83e71b3b7f88c489e7fe00000000c45a8347013b7f880001e7fe00000000c45a8347013b7f880001e7fe0204b042d4db83e71b3b7f88c489e7fe00008002c45b8347133b7f880009e7fe00000000801a8345013a7f800000a7f
  | 5 => 0xe001040004c72c342a0ff7f8c0845f7be0010c002cc7bc347b3ff7f8c084df7f6001841100a32c000a0ee0f850864b4b6001040000832c000a0ee0f840844b4bff602022db9bebffd857effd4bb92bfff2400800bed7fa35f977fffdc280bfffe0204b042dcfb83e79b7f7f8ccc89f7fff602022dfdfebfff857fffdcbb93ffffb600000dfdfeafff857fffdcab83fff7b400000d2936ac18846e8fd42b02bcbe00000000cc7a8347817f7f8c0801f7fedbfffff6d6dbdfe77bbb7fabd7fde7fed206b26ed4dfbfef1f3bff98f799effed202022c909ebfed053aff90b390affe9000000c4456af4a043bff982301efb69000000c0016ac08042a8f902300acb
  | 6 => 0xfb4b1c08fed7fef5ff7ffffde2b4fffffb4b1408d6d76ef5ae4ffffde2b47ffbfb4b1408d6d76ef5ae4ffffde2b47ffbfb6b5f0cffdffefffffffffdeefcfffffb4b1c08fed7fef5ff7ffffde2b4fffffb4b1408d6d76ef5ae4ffffde2b47ffb7fdfb4fbd2b36fc18e4ee8ff73b76bcb7ffffffffbbbffcbdffee8ff7fffebcf7b4b1408d2936ec18e4ee8fd62b46bcbed212422c98beffeda5feff94bbd4bfff241040096d76e35aa4ffffdc2847ffbe0214f042dcfbc3e7bbff7f8ccccdf7fe001040004c72c342a0ff7f8c0845f7b6dbfffff69abbdca5fbee0fa7dffcb4fe0018c112ce7bc347b3ff7f8d086df7fe00104000883ac345a1fe7f840844b7f
  | 7 => 0xfb4b1c08fed7fef5ff7ffffde2b4fffffb4b1408ded7eef5fe5ffffde2b47ffffb4b1c08fed7fef5ff7ffffde2b4ffffff6b342adb9befffde5feffd6bbd6bff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1082800000084100000004206000000210200000010808000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308300000018414000000c2080000006103000000308100000018404000000a2100000005105000000288200000010420000000820a0000004104000000108500000008420000000420e0000002106
  | 2 => 0x6081000000284280000014210000000a1060000005082800000284100000014206000000a102000000508080000024420000001220a0000009101000000408280000020410000000c2100000006107
  | 3 => 0x708500000038420000001c20e000000e106000000708280000038410000001c206000000e102000000708080000034420000001a208000000d10100000060840000003041c000001820a000000c104
  | 4 => 0x2688380000134418000009a208000004c1080000026082800001304100000092210000004910500000240820000012040c00000902040000048101000002408000000048414000002220a0000010105
  | 5 => 0x428902800021348100001090408000084820200004041020000034441400001a020a00000911050000048082800002344200000118214000008c10500000460820000014441400000a020a000004d108
  | 6 => 0x14289028000a134810000500c410000280620500014031020000a01482000050044100002802205000140110200006230814000301040800018022080000c01102800060088100002804410000088c205
  | 7 => 0x1c249040000e1208100007090404000380a2080001c051028000e028810000701040800038062080001c031028000e018810000700a41000038022080001c011028000e00881000060904040003008204
  | 8 => 0x242890280012134820000909a4080004849208000242410200012120808000901c40a000480a205000240410200012018814000900a410000480220500020469020001013481000070a240a000384d204
  | 9 => 0xa246102800512308100028818410001440c204000a20410200050234810002801c410001400e2040009a241020004d038820002681441000134082040009a0110400049008820000b0a240a000488c205
  | 10 => 0x1a002904000d0014810004881c4100024402204001202690200090038810004801a40800240052040011a031040008d008820004609840a002300c205000aa6810280055040814002a81840a0015012205
  | 11 => 0x8a01c0298425450038c202868890608142344d3040a11a071820508d018c10008a80c40a0045005205001a824902800d4028814006a01240a0034448204001a204102000d1018820006880c4080034405208
  | 12 => 0x11501808304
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 116 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 116 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 116 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 116 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 116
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
  | 4 => 35
  | 5 => 582
  | 6 => 2135
  | 7 => 560
  | 8 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec02c322e4392cb9d3a706cfd3a6e82ccbce50b9bb4b2bd9b59e0452b3506df7b1955326b0decf99adc2dadda71ee65da36ad1cb9d42295c8d1d3c127a702fd6794bd9f9718786ba592babc43fc6efa7366393313574bb013532d9ea31c6c98a2dcbaa5f1f948a811cd6fef41b97bc03196aee94156fee0c0c627d5308c9e4c1063dc25405900a5f039d6e6d
  | 5, 0 => 0x17b4d871166ae88515fee19814cc62cd14858ef2145d994f145098ac13b582e21380ddd413674ca113599ae2130f64f212e5a614124554e4118b3c841175c721116b8ee310e55a1f10a81f7910995592104703720f0b23c20ec20ab00e5467800e4d92ec0e22240d0e1223c90d28b3a30ce5c9050cd59fb10c54ac2f0c24640c0b7f2b130b6d66500b32a8d40b17bc5f0a3301da09088d5f0870f3d20830416a082dc03b08288f6707dc0d280775cece074acff70701cc2b06dc662e067828180635f375062fae0005f666e405969a47057726ff04ee207204d9a5be0410f59503e1de27034c295502d6b7da021e59a30206a57d018c18d500957eca001315db
  | 5, 1 => 0x31c62a8830fb5e003068ba98303363673001aec02d2b5d282cc7d45e2c115dd82bbee0e62b9be04e2b41810a2ae19f142ad5386c2a4b839429f1a85d29f0765029ccc06629a9445c28d3660c28c73cc3288f9b1227e6985027c414382701c13b26bc5e4e266dfebf265f94092648e815262a034225e94eea25daeed125cff46925998baa251cf40524c53209243391062421e7a723e06fed23a6efb823993df92394c460238ab9d522a8950122961a07227d11a92234565b214b25e120d97fbb20a37e15203686b71e56d0101e238aa31d9c5ad51d611de81c3db91d1b637b4e1a9595551a45bf2919b6b1f4197d0f00196aee941969a145180cdfa217ded084
  | 5, 2 => 0x524eba595056f81e4fc75b4b4f694c6d4e1e18974da3fd9a4cc7c91a4cc0c3084c682fef4c3f94c54c3253ba4c016b3c4b6cb8f04b6038944b5c237e4ad872374ab060824a620b624a22057e49e9ffe94936175248dbb80e4822491c47f4fc5d47652964462fad2a45369ca744837e1642dcd52b4265a270420f174241000d9a40d758cf3e33fd7f3de8ffe43d81f1c53ced9f233ce900b93c9f5e1e3c7dc29d3c03f9363bfeff6f3bf21b413be694cb3af4c69c3aeadeb33ac7fce93a35f0e639878d9239453c0638e35ad138db16bf3814ae6c36ead15236b2ab0636293f8f35bcf8de34c142c6346bee2434476974340c54f933bf564433a5904633876994
  | 5, 3 => 0x70f680a470e0ec6770923e5f7083f3627078d0836fc8eae26f592beb6f2c105b6eee50756c8f10806b6f50456af568976a9c748e6a5622dc69b8e47f69286a046924311c686ece66674b96a967355161672bbff36679f38d65f7c0ba65cf6439648e2eb0648c6e2b64676a4e636a609b633d23f662dd8acb62af863f629589d7626b12c0618af4b6616e84a6615660266137930460bcea4d6097605a603bdcec5fe6884a5eaead5e5ca554815c4176d35c1c3ef25a273b6659ed1280597ac399596b7a1f58d52c175885117157d1234157afd172577b30ad567bb89455ab9a08544df6375441564b53c37693539f4e125323d7df5313754f52f31d79524f9b28
  | 5, 4 => 0x8d73c7588d4efab28d127e8e8c76a1bf8c4ca89b8b5c5ec08b12aca58aecff308a5a0ca98a29478489647b44892e26c28924d83a88ebea3087bc10f9874a2b6b870e8be6866edc3d8665e8928648f6b4862306f28547bafc852728e984f712e28328bfad82e14c018288908d821dcf2481fb29eb80e4eff9803c4ca58006168e7feb0aec7fa7719f7f12c24e7eecf1037ee903707e6eb85b7d27a7a07cceb3977cbb70627c97d95e7a7a0ccd7a4462b67998b2bd795dfefc78e9266178d8fd0d776b630a770a88547691d475764b977f75b069b6759c9fa47517ec62749d51c9741ac6c9738fc8b5730d7def72f4fbd372857df6722baaf371d69e8f71414f60
  | 5, 5 => 0xa6784c0aa637ca65a625f38fa5dbbe26a5d71e50a5befcdca5630a47a486cd95a3e92234a3db627aa35ad985a3007a41a2ebfc9ba2bb141da29b7244a285227aa209cba5a1c0563aa1ba7bc9a1b6b12ca1975ffca0e374baa0a18818a0928688a038f6fe9fb222399fa8eda29f9560ef9eaeec269eac68da9ea4d1aa9dbf86479d8e9dc99c71d6579c5b868d9aff19e69ad344d89a68ea9b99f30988999ae4fd997b99909940caef98c5dc3d9898279b985545fb9803539597a87e3a979a4f7e9748cbf99748b03d972951eb95f7c13f94d68c3b949a1e959486a92c94460d0193b705bf93a332bc9088d514903607c08f8e17318f8682fd8eedaf6b8d7fe330
  | 5, 6 => 0xc4521a4bc412c1c1c405980cc3e6758cc2c3661fc22dd6e5c2233375c1725b65c0db81efc07e97a0c03a8079c01532a8bf40fbadbddd0cc5bdcd49eebc795eadbc67e3c4bb47d791bb21b1c2bad2226cbab1e602b835b116b829ec9bb7f13be5b5bf08a5b545e84bb4df156ab4c21c09b491d71ab45b9195b3ecbad2b3dc2468b32fcdd0b2a9d3a4b1fa1ee0b1e082b8b121b733b0fdd9c4b0c22cdeafb625cbaf2f1b41af0d8277ae4c5897ae31f5a8ae0faa5aade838c6ade2f39fad7f50a7ad326731ad0ebca4ac06a1e5abadd899ab0394a4aaf81b46aad73972aa678b29a9e25e7fa9159888a9057f54a87fa6f9a7e9f227a7c9ba42a7b919f3a6e520b7
  | 5, 7 => 0xdd79fe95dd434b5ddccf8d1adcb474dadc6634bfdc19ab8adc144cf8dc06c745dbd035d1dafed590dad25283da96e684d969c6c3d95f0b98d8965b6fd85de2c4d81c821dd7cd9807d7ccd70ed6a5f12dd6a3bf7dd6598038d6132b17d5b65689d5a699e4d54b1a2ed4c3bebad3bddd19d3356fabd2c9512cd26cbf82d25fbaddd21064ced1b86837d12c4193d0918c0cd07a2390cfa5b4d3cef1ffe3ce600e04cdc5f32acdb9b72fcd9f5205cd3af060ccaf1119cc2691a8cb3a2deecb2b2210ca8c18c8ca1fd6daca094d7dc9e20defc8d769c4c8b9f7d7c8997cd6c8783376c816292fc7f147aec7d1284ac71ada7bc5feabbcc5f05ac2c512699cc469137f
  | 5, 8 => 0xf9ba2322f94cec0af912e964f856666cf843aa99f73b5713f6d64e56f66d8d0ff663ca7af5f6505ef553609ff48daccef482b827f39c73f4f3645b3ef333b2adf3173445f316f163f2bbe169f219863df1a9d802f14116bbf0f92e8bf0b9d44df09fd7e5f026ea4befdd1701efc27460efc1db47ef4b1000ef01cc23ee0274daedea7b0fed3abf51ed342f69ec92457cec6bd8b4ebecb877ebb8dee5eaf04e5fe9c8226de9b9c254e979e209e942fe2fe8e21a5ee7f1bbade7e09630e64f365ee6242763e6116b90e44e09b7e3cc276fe24ba459e216cda8e18b67f5e0e4f53ce0720425dfe74734df5909c6deb7c836de58d0b1de197923dded8230ddaad7f8
  | 5, 9 => 0xfeb31b16feb009d1fd451c47fb9040cefb200ed3fa23fab6
  | 6, 0 => 0x7c18949078531580778b34a071899ad070d82c606fc295806d74dde06abb6c906aa6706069daa570681f4ed066af2fd065ff64906578c8606505f2f063f840b060669b305c7836805b79d0e057943810565c7d2055fb561053438720504208404f387a904ee207204e7491904dcd2bc04cff3d004c3568604ad884d0486c60e047a83a40462c070045ffed70427ae7b037c515a036fede9033bb4650314638b03095a9d0305077f02e452c802de36d902c33f0d028da9060267995e020f905201f2f04001d9ffc0018d476901440d580135ff6c0128e60e0121340a011dd9b900edd41900b27d17006dbe29005859000045bcfa0019523d0015e81e000a59b2
  | 6, 1 => 0xf7f61560f6f38020f2290920f1559070ed3712f0ec7eea80e873c280e5bf3050e3391a40df3ceec0dce284c0dc2fe850db845cc0db2cf440d8cc5640d7c9c100d7054860d3db0b40d2ffef50d00e9cb0cd552b60cc746440cb6fc340cb576360c948eea0c8128730c70dc480c6d44c10c40f5b20bf87ad30bf11f550be6a43e0bd82d1d0baeeb320bae33f90b9996cd0b7cd5830b4137e20b1824f50aecf2730aa45ba10a5e2e0b0a52c5040a4c1b5a0a3a3f1109a6fadb095f968709283f6708e09ed908acc9dc089e52bb08990ec3089344040891354b0890464908609dba085c14d7084509ba0843de320842fb21081f071d0807d3f00802087b07d8e394
  | 6, 2 => 0x167f272216503525162c1eaf161df06d161962dc15e3263b15c903be157f3e6515694ce9153c5d9415122fd21511f8f814f57e1614c8c7e3148316bf147f8dd21477bace146bf968145987181441cf5b1427530913edfd9113ecaab113c9ea4513bf867213b6615113a7f88213a17fd01345da2c134005581302e22413022c7912e69ca112e4bc2012dca20a12a9126412a46a5b129a2bac1215978e1201c90a11e85cdf11e7455811722c37116d6c06112f212b1128f2261124ef201116d1561115e51711096af0110899ec10ecec8810ad5ff7109761e510670c0b106425e610515cd61044bc2f103665b4100c11e20fef3e800fd295a50fc73dd20fc3e06d
  | 6, 3 => 0x2121e19820ef1efa20da129520d704fc207cfe7120590bde200b02ae1ffab6391fdd8d7f1fb12b0e1f2224b81f13ad971f0791bf1f05a1251ef9854d1ed7b6621ed642ee1eae48be1e9b5f011e8e84c51e58f4651e235e5e1e15245b1de8e30f1d611de81d53ff0b1d3cb2081d35de851d1f317c1d0963431ce74dae1ce2a1041cc290e41cc17c681ca8c30f1c7ef9141c4235971c36666c1c287b171c0df9a71baf05791bab9d761b391b5b1b2c958a1b0b53161a3de7e819c4381f196fecae192c7e1118fb210b18f6ccfe18c91cdc18a21e761871c3141867fb36182f587817f9b2f917ee167917dfacb617a2777c1768345d17040d8616fc04c316e55ddb
  | 6, 4 => 0x2a22a2c02a09c77a296249bc295e9c40295a16fc2954e356290dc92328d2f0f0289cab202850845c283f2cb828143d46280691a027fb42c727f1601c27d003c627c0e78927931eb4278e2e24276eedf22732fa722730f9d326fb06ec26f9c79f26de45a22635a1902633a68b26203c9a26037b5025fe47aa25eccd9d25df5a2325ad3d6f254aafea253d4984251465f12512d72a2510c72c25086afa24bf30e924b807da243e6be624340813242da0a82421e7a723a46b4023a324792392585e239222d12366a32423664df5233ad8f522c9a0ee2295c9972286f1e0226bd18422600259223d0ce6221db7e921e6add821d5396321b1cf4e2168953d2136f6be
  | 6, 5 => 0x32b9bee43274bc463261c657323fc1e9323be48d322650ef321ab8f73218447d31dc0a7f31cbc7a431c62a8831ba1e3131b8ba4e316bc9113149d5683124f7d23119b5ac30ffe12830e93ec030b0166f3091e7e4307b353f307abcea304a7f383049f16f30398edf30397cad301b0d273013500b300a088a2fd3ed182fc66e262f88382d2f8260092f0df26f2f07b15a2efc8cdd2ee71df02eac101b2e95497e2e7c51f92e5a1d8c2e57557d2e2fe1042dd4f94e2d92f6152d82b6ea2d6e0ac82d0054ac2ced5ddd2c79c1072c382a6a2c21f50d2bfcc1632ba40e792b9082442b8a12112b6ad8f22b4532b02b20397b2b0bd0772a5295492a34e14e2a2c1b3e
  | 6, 6 => 0x3b9fbff63b9807123b7a06303b692df33b3ca3bf3b084d423ae6033c3ad587f33ac996df3ab6c9553aa962ef3a6294653a124a0f39fcf5bd39d1091339cf8cf939b7e9ae391a939238e2ec0138d2676038bbcea538b1abe8388bf59e38796e5938459f1c3835692a37f634ce37e2563b377dffae377ceef3376f888d3752c74336ea5fbb36be0d9336a98a8736a458d73663f53d364f47fc36462c00363f2897362a8b32362a256235bcf8de35988cfe358a5301357cec9b356ee029355fe2cf3513d9c33510b9dd349ffaf23483b979346bee24343ec7f13418ece1340c54f933d1cf8133c99f8833bb221533a5f10c3383cbd1334f8698330c519e33064c87
  | 6, 7 => 0x4571cf0e4565cbe1454bcd1244f4519844f3ed3c44cc148444c7d27744940560448d8726446a43344468a648443e86a5440e49884408620043e89de543c4083943c063fc437c147142e3000b42e2557842c6af2b42b288994287f634427c9cc8421bad96420ab80741e7c38a41cde6b041cb607041ba7736419c50bd4189787f4169a419415f864b415dc0614136eb7a412ecbe6410f9f2940f1bb3840efb98640afa4c94096b5dc402865093fc7db443f8ed5683f3c2ff43f1ce43f3efc034d3ecda40f3e9127de3e3dcaae3df8d53d3dd2c23e3d61df7e3d385d913d15c43c3d0d624d3cb80dab3c8d912a3c84d4523be57b553bc97c373bc228eb3bb25713
  | 6, 8 => 0x4e048baa4dfdb5984df77baf4df447234dd577414da2cce94d93ce3e4d6fb4b94d61abd94d45059b4cfbd5e84cc610554c7331364c6f430e4c2f34c64c257a7e4c1d47e74c03481c4bfd22a84bbda12b4bb706ad4bac42014ba8d10a4b9afefe4b7e60d84b75505f4b0939f64ac034ac4a7693ed4a3c98d44a39aee14a30e8314a1dcc3e4a1868634a0ed3c049928bcd498e1984493fcfb6492c055e490ff3f1490ccff548eaf69248d697e048d4549c48cb055b48c0ac78489bf9d9480f765f4805ae1547e0dbe547daefbd47b1f16d479ff9cc474823ea47425a94473a2b1b46e79e4d46d7e27c46b5eed346a914544670da28466295cb462ab09c45de91e0
  | 6, 9 => 0x57c953bb57a426c257980aea5779ce325777bc1b575f318f56ff2ff1569c823d5655b924564382ec561bbe34561adcee560ceb2f55e69fcb555bf20055190475550aa45c54f0a7f454e4c7a254d9366654c98ef254b90d0954a9e64b5493e037544d8b165439bd7a5433358a542f2272542840fc5427518553ef659e53ed106553c37693538b47c65352dc17532de10952fa2f2e52f22bb052be6f5b52ae2ae9526775b051dcc20151d5ddee51a274ed518236d9512e425650ffe31850ef47e050da200c50d5475e50a8e71550a60dcf506c65cc504bb59a5045b2c14fa393824f690f284f55a14b4f21faeb4f0d47264ecbec0b4e775d0f4e232f274e1c1bdb
  | 6, 10 => 0x6036cab3603405ab6029bab8601a95185fe3cfed5fe2e4d35fcb65495fb163bc5f9544625f5514a45f1f922b5f04ef4a5eb6f0c35eaead5e5e95914a5e8bb4aa5e7a6fa65e62d23e5e5647255e442ec15e3616305e25763b5e1f621b5ddc607d5d71c7805d5971f15d502c8e5d40c4ae5d10f2cc5d0b00945cc4813e5c4176d35c16a7b35c14d4785c0f809f5bf5b8065b4af6d95b1a43e15b009d475afd44645abd7c245a7e545e5a37ed1e5a351a4d5a16ac5259f16f4d59d8e97059d65c9f59d4b7b259b25ac359a38a0c59a1c95c591bc79d5918d6f058851171586182285845512c582fd212582d56cc581ea20457ff4ff357f45b2d57f095f657dc6bc6
  | 6, 11 => 0x678e310967535683674b96a966f0648d66d160a86683260366657493664a72ee6642b9716613c67365f8015f65daffa965c4707d65b7cf05659b95176572c5e165689c0c65500ec76535512065352b0f650efbd16509f54f64e09c1364cbccaa6472d8a1646dcaae64651976644d52cd6431bcac641fe7a46410c7d8640c0bed64081cf763f7447a63edf4ce63c2079e63a2626f638f4892637130c46370a515631e143162d80fec62881c54627eed58627df4a3626f02eb6256edfb623d44106215810561de8f6361d1c1ca619baaac6187e0546185ef0e6132fc29610e7dca6102240660fe32e060f7d4cf60d130f860ba2c2c608b58b160882d3c6062931b
  | 6, 12 => 0x6f09f6156efa6a586ef4fa246eeef7d46eee50756ed046606ecac12c6e891aed6e0d65c66e06d5fc6e05eae26ddff1426d9915086d8bf8436d74df6b6d667f526d662cc86d14e7ff6d11dd196cefbb2d6c8b29546c7fabee6c48eb5b6c2de4146c05b2676bb91d196bb51d726bb429486baf9c576bacc1f26b89bbff6b8243796b79aab46b73e3606b59e6f86b4e06a66b33913c6b2596806afd1f3b6af2d5ff6ad852956acce4b76ac80b6b6ab6ca1a6a9f47586a93c1316a43d3e96a0d126769d7fcf469a53dcd699f4ef56999551d699610526990afb86960f56469573eae6926bb9768a1253f6891fe51688089e86875c1f567b3541e6797c2f167950749
  | 6, 13 => 0x7715a35676d64a9c76d635857691d475766a4c4b7653a134762e984375ac61aa757618b8756ba80375377eb4752518eb75036ec574f31fbc74e3aeaa74948b43746fe6127468fefa74684a8474604cde743071e9741ac6c973f7ce1573f0cda573db2a2f73b82e177391f01e7390fe7773653b32733071e973005fdd72cc3c6172c58b5c72bca25572a516c07234c46672170e8e71fda45271e2b90671d65ddf716a7383715ab0e1713dd5f7712b3aec71115c9870e2537c70e0ec6770be427c70bdf3b370aeb9cd70ac999870919d4c707917bc706d6fd6704d006d700e9f86700b08606fa2ff476f8bb0fa6f6814ef6f67348b6f2080836f1e63616f14f1ac
  | 6, 14 => 0x7ff96b057fb9bade7f6ba8717f56a7db7f3e74887f0fe9777f06ea0d7ee711387ed3dca27ed31f2f7ecd76f57ec8be047e96a4b47e92c24f7e668af47e47edaf7e4455b07e0c0be47e063faa7e038be57dfaa60c7df4e97b7deca3537dec487f7dc477027dabf4e67dabe9bd7d790c7f7d65d0457d640be97d3c77097d0346e17cd5c17c7cd03fa97c8d97a27c4b1b6b7c47fbef7c3c49c37bf848737bb94dcb7baa0b0b7b93c94c7b3d06897b2fc9967b02ab5f7aff24dc7ab2c8f17a216a0279f1f73579e3096e79d6b74f79c7465279ab5d98797f25d0796ce70e792d0bee790e7bda78f34f7f78c02cff78ba599077f4350677dca3bd7761e90777503be9
  | 6, 15 => 0x85eae51785d9894185b4cc778591467885734a0a853985648532c2d385252fa4851c63828517330984f259f184f2211084d755c984c3634384a7ed9b847970118470150084618d5d844fabd0843c5fcb8414f80f8405801883ffab9783f5345883d89da183d585aa83adac1683a66e3c836516098358fa318343a23e832ca3f682e4b9d782be463782a582d38290823d827197dc82714d598256ec7a822a784e82225c1d821877bf81e2e9b8819af15c8194ffe681868954813d26fc8128c0c981219991810cb0028102856980fd003580e5c41f80e4eff980bb59f680ad12ed809faaa7809c4eaa80853e82806b421a805c0332803c4ca58033a72f800e7a5d
  | 6, 16 => 0x8d3e379c8d0749fb8cce003f8cbc86d18c53a90b8c424ef08c1399008bdc51a38bb164d98b96bb7c8b7ca9a08b60738e8aea6f5b8ae686f28a916f4c8a8aaf7c8a81332f8a65fbb88a5f39278a5ec40b8a2d88f38a2947848a1ed0458a0e292f89f509cc89d463ef89cbddda899c8b54896d378e89647b448958b6c989563fe3895017468909bae28908748e88ed784288e1544e88d40c1788886c2c888799c48878d56a8872ff2e8866e356884094e58811302b87e9048687dea0b387d00bbd87564743874ed271874a2b6b872c215687255ec58715d89c870f600c86e4f5e386c9469486bd3a8886b63f7186ac806e86ab351e869a898d8662b0f286506ff3
  | 6, 17 => 0x96938a09966a4e7496483213962f789a962bce0d95e1034d95d0e98f95cc02b79599b14595962ba0954d19509546b8d69531c42794c2c14694b9ed4a94a2e15094754ae8943f389a941528c193fb240e93eb9e9093db2b2193bb0dda9351fda3933657ce92fca63592efceb3929c40509275670b9241dae7911c07f591055e3890d3b94b90caa8ed90848f75906e1bd0905de5a7905b3639904c47979046e57d903e2fd3903ca12e90387eb3901e878890149c9c8fe5f0a78fc257328fac16df8f964af28f6ddf4c8f237d638f0800858eeb3f3b8e8351278e5d740a8e45e2c18e1c71148e0594228d986c378d9359aa8d7fe3308d6f45928d6a38288d3f89a0
  | 6, 18 => 0x9c983ac19c976b6a9c8ca1d99c615b0e9c5b868d9c54241b9c53f2669c47b8189c2953f39c2733be9c0a9f3a9c0249329be001ca9b9ad8c99b90dfdc9b887eec9b5c80319b1393579b064b209afd5fe39acd284f9aadd5939aab14739aa37db29a8a52eb9a7a00759a6be8f19a68ea9b9a68d4879a5e3a7b9a3a99179a2fdb3d9a20ce3a9995e2fa99861446997c1d9599682ec499419f15993aea659913af2e9908ede3990387be98ef799198c5dc3d98c02b7e98b87881988f822598088d779805334497efc85897ed104297c385819777e045976eb859976bc46d9737fea59733b73f97246019971fb6bf9711a98696fcdd9f96d8fb9096d659f996c17c0e
  | 6, 19 => 0xa3b92cc6a37cd550a36fa78fa36ecf2ca3026087a2ebfc9ba2dd0e25a2d770d0a2b50a22a27a00d8a26a0425a25e9b8ea2560b0ca250e4c2a233a23fa1ffa950a1c0563aa1afe14aa1742e6ca10c781ea0fe77f0a0c8030fa0bcedcea0b59030a0b38415a090ab28a08e04c2a05362b8a035cd2d9fcff4069fb9564a9fb222399faa20f59f9560ef9f8eae899f7dcf6a9f5b54329f5117a89f4ad5139eeefda99ec2594e9eb3e4379e6dfed29e5ad0af9e53fb8f9e4d6db99e46c00d9e43313b9e4025829e3a540a9e2ecf319e14bfc79deae78c9de4eed59dbf86479dad9f1c9d89af649d856a339d686a049d65fde99d619a929ceea61c9cd80bce9ca0780f
  | 6, 20 => 0xa9dbdb4ca9b82561a9b2db89a9a7d1dba9a6d83ca99ca15fa98511eba96dbca2a9673d79a965e539a959b2dda9188886a8dd935ba8cf52a3a89a94e9a86e8f88a8284783a822bcaaa81a1a2ca81570aba7e18076a7d97d37a7c86aa9a7b957b2a7b22c5da79197eca77ab914a76ea0d9a73b50e1a739b4eba72c70d4a6ec2c53a6e888a4a6e520b7a6b7a0afa696ce50a67c1122a6344d11a62d6317a62c213aa60ba5cea607f96ea5f3dadfa5dffa69a5d5ceb7a5ceb712a59a1292a58cbc67a52d2f1ca5220dbca4f99061a4ebf53ba4cbb96ba4cb3344a4aa029ba460c88aa442c3f1a43ac725a42d3c89a4241d68a3fab035a3ef6a92a3cf3849a3cbd4e9
  | 6, 21 => 0xb3c3b956b3bc7867b3a7f897b33fe34bb3270c1ab2bfdd4fb28490bcb2303dd2b20ee5a5b20417cdb1fdd9c8b1dc5ffeb186f631b176595eb15f62b4b1593efeb15897d6b149e613b0610e3ab05b723db04cb404b003302aafe9c40cafc2b714af956cb8af93d99baf6cc6c2af5bbed3af50592caf481bdeaf422473af2f6ae3af1c4c5eaed4482faeaa9299aea73e1cae925b8dae51e370ae288c21ae0376d3ade8f0d5ad9aef8aad7f50a7ad7c7103ad01237aac9b1390ac7b1ed4ac7174dcac605e45ac4e590fac3b10aeabb6e6cbabb65854ab58812bab381c22ab2efbe9ab2b1b24ab08bbcfaaf55558aa9890f1aa2606b5aa231817aa19067fa9e60b7d
  | 6, 22 => 0xb9fa89b3b9edebd8b9e61454b9e46b66b9d80e30b9c3d6f5b9ad5fb9b997db62b96b9f8bb920d6d0b90f0f3bb90351aab8feada9b8f74feab8e9dfb8b8e8eebbb8d19f3bb8c7da92b8c5d52ab83444e9b819204eb7fbb7dcb7f1cf74b7d13b03b7c5d498b7bfa76eb76af9e3b74ad89fb72aeb0cb6fd724db6f743c6b6b6aba5b6967777b68a4b00b686c866b6850e2ab67c7b0fb61fb352b5f7ed8db5d87e6fb5c6dd4db5c2b7f2b5af1459b5a5da00b588c355b565a0ebb51e843cb51d8be6b51d233bb5163a60b50ad65bb4f90e38b4d42e86b4afaee6b4993d16b490da97b47dfecbb45d9435b4575320b452c16cb452280eb407ea44b3d44f60b3d0edc6
  | 6, 23 => 0xbf04999dbef12b56bed9d60dbeb92cfdbea94aa0bea3b3e5bea0e79cbe931d7bbe77405bbe3d0270bdff7baebdf450e6bde9435bbde6c6e3bdb5bd71bdb16693bd9540e2bd9495d0bd88267abd863397bd75bcd7bd5270f2bd4596a2bd3afad8bd279461bd1e45c8bd02b1aabcfdb157bcce737dbcbca380bcb3e6edbcb117f3bc9e9ee7bc953357bc7cf819bc4b4588bc49c8c7bc3a1679bc2b133fbc283ae7bc23ba1abbd8b046bbc2d705bbbecaa1bbb750f4bbb4d2d7bba5279cbba27f6dbb9ffbabbb976898bb7f1ffcbb6b98c6bb485ee6bb34f86fbb2d9c77bb0e2269baf9856ebada0885baba7684bab1e602ba4c5935ba374cafba10e48cba0bbc40
  | 6, 24 => 0xc68b0ab0c6846717c678032dc66c6f2ec65e62bcc6025b09c5fd189fc5fcf5bbc5b27376c59f8963c59f7285c599623dc51ac743c513d19dc4d2e68dc4ae3ddec4a9ce75c4912b17c478d5d6c46c8605c460fa82c3ec3ad5c3b87202c38ad6dfc37c0cdfc374777fc36978c4c36496c5c351304ec32c4d97c32c4379c3106e6cc2cf6a43c2a69406c27ef30dc21ea68bc1e32ac1c1877b56c174637cc1736e47c171fad3c164f4afc15e945cc0f13e8ec0f10f34c0eb40f5c0e60d4fc0abc279c08c571bc074d53ac0616ec3c03a8079c02f9e62c013e04cc00642c1bfd001dcbfc0a727bfba193fbfb9d2c0bfb705babf91c6ccbf3891a7bf2b7195bf128aa8
  | 6, 25 => 0xcec06b92ce9d6e9fce6f6b15ce2f139cce28e672ce23f6d5ce074deecdd935b4cdd4be76cdb55e3fcd7a5f32cd72cd29cd6f507bcd1e0b14cd0e1694cd0c0eb6ccf38a04ccee4d2eccb32e16ccae0304cca1e3d6cc9e39d2cc3c9822cc2bf6f6cc295478cc246f35cbe22284cbcec2a5cbc92550cb98c2e6cb3590b3cb2ed15dcb298ef3cafa199bcae06bb2cad36a62cac09224ca9bc57eca8a966fca6ac09bca5d1c88ca4047f1ca327d8eca2cf85aca0c5d03c9eb521bc9d77e79c9d23454c9be4179c98390dcc962d285c8cdd389c8b74d33c89ba096c896cfa5c886a000c82b446ac7f4f6fbc7a3f6d4c7066d8fc6dad5b8c69fe49bc69e7127c695c86a
  | 6, 26 => 0xd4978b00d49322acd473b34dd4660e9bd44ec23cd44c8470d426c16fd4152f0fd3fe7fe6d3bbaff6d3b055b4d39cef3dd39298bfd36be690d3556064d3555cc6d341765ed338baafd3356fabd32f2c89d300af3bd2e6371dd2de0182d2c0a064d28ff532d26cbf82d24e0b22d23a8ce8d2386cb3d22cabd0d2189796d1f2e630d1c27315d161b604d15db09ed1395983d12fd160d125cbd7d11d17a1d0eb6590d082919ed07a2390d05c197bd059ba08d0465391d02be7dad0268fefd01b8264d014ee08cff7a8aacfed0878cfca81b2cfc962afcfc6d4d9cf6b14accf6a04b8cf443e71cf096730cf03f4cdcf00b286cef93ddccef76f76cee625f6ced61024
  | 6, 27 => 0xdad7d7b7dad5c509daca3986dabb594fdab0f863da4c001ada43cd10da35565dda281bd3da252cbfda16f511d9d9f1a1d9c68b2ad9bdab47d9a32647d984782bd96876d8d96070cbd95f0b98d94e7fadd93f9c38d92af63ad90d14c1d8e8264ad8dc90c3d8c64317d8a550b3d8986702d881a5e8d8621db7d837f8aad812ad71d7e9be58d7e4b27fd7dda280d78ec077d7813c0bd7660a2cd74d064cd72d1df0d7263cbbd6dd8abbd6bf651dd6a5f12dd68355f5d66fef7ed6519e4bd6214497d617dbe4d5f2168dd5f11bd8d5f070c6d5b314ccd5ae4be8d5a699e4d583a130d55e8ca0d53ac2b2d525aa3bd5190ec1d509443fd4d8d30fd4c04690d4990702
  | 6, 28 => 0xe0023b5de0006d01dffa8b76dff6afdadfe7cfa3dfd84239dfd1ed46dfcdf624dfae1418dfa86025df84bc13df78766edf549227df504a1ddf2ca80fdf208c37df0f3493deddabd1debfac05de6a51d7de5e35ffde544fe3de484e23de246dcade18d8cbde0101aeddfb6459ddf2b96bddeaeaebddb85c64dd7bc86bdd631c98dd5dae2bdd352aebdd1c98a1dd0a18d4dd074c35dd05a96bdcf9c1f3dcf0f384dceda61bdce14231dcd3d924dccef79fdcc860fbdcc75de1dcbcd578dc46ef23dc3e9c0cdc1ab7c5dc08c867dbe823c8dbd60c63dbc2387adba5bb0adb88288ddb818f32db61cc08db586693db456563db4098fedb257aa9db13b62bdb130d79
  | 6, 29 => 0xe71d2dd2e6ff0834e6cb460be6b157efe69beacbe679dafae6444a68e63c2fb5e63013dde62bd74ae5f88cb2e5f79211e5cb2b71e5c832e6e5c01cdfe5a044eae5760d62e55b80d2e54c7c16e4dcd6a1e4d6c2b0e4c2343be4b87711e47c6fcee474a45ae44a1952e42d0399e42c84fde37b19ffe3621069e35708ade3454f1fe32888f2e325cc2be30ca202e2f1fce8e2e59409e2cf9849e28e5884e28a247fe284911ae2708b10e2490ef5e23f7547e21a1c6fe218be7fe21624f3e1ebd467e1c81fc0e1c6e768e1bead7be1aaeb8fe19ee9cfe19a4d78e16f7477e13adc10e0ff60f6e0f2aa9be0b910dce09bbc92e08eed4ee0686de5e0478f30e00b74bd
  | 6, 30 => 0xeeb587abee74aab5ee6e81ffee64a09bee5a0d5bee59ac6cee5205e1edd79e39edc26128edc18898edb4b8ededaa8ebded8e156eed72d807ed721d6eed029d6cecfa930decd85d7cecc1e991ec92457cec7b13c4ec6109a9ec5a5adcec2feaaaec2bd3f1ec2b7e88ebe06d6febd3dd5eebc7cba4ebb51a9feb99fc4aeb803c15eb77cd6eeb5cf7d2eb5befc0eb4e2debeb34b365eb0ecfcceb0371afeb005e9dea9e4047ea6bc57cea3d4eb8ea1002d9ea07f39be9bffc1be90fc9c4e8f1a426e8e4ce4ce8d92029e8d07236e8cd0b18e8a11442e891f923e87d41b2e861d10be83fc0e0e7fa4470e7e30bcbe7d30b7ae77e668fe76b6dede76477fde738a709
  | 6, 31 => 0xf6642206f65e0740f6373528f614375af6119f29f6053095f5edfb17f5cb0bb5f5c92e71f5c5a4f9f5b532b3f5987f17f597f3f6f595e713f57d73cdf55c6ad6f5559ce9f5147990f5080120f4d390dbf4ca65f2f4c7fc57f4a2ca19f4887950f47f1b80f4765c8af470bb67f464a35df3f9f742f3f8d139f34b0bcff33836a3f32475cff323501df2b3f6e8f2978f43f272d007f23f4b67f23d77f9f1ff013df1da9f2ef1c1a597f186d130f17cf52ff11fc0def11436e1f10ae859f0f862cef0f441f8f0d71372f0acb269f0868a90f05b69fdf024689befea9b6defe8033cefccb471efb69015ef826f9def69c50ceef825b7eef6a705eecb2503eebb9510
  | 6, 32 => 0xfce319fefcd07f50fcb3de7efcae5a70fc99a320fc8ef691fc60d115fc195071fc179704fc01529bfbf6436ffbf4bdb6fbe58b43fbe192ecfb8606c3fb7f2d79fb70cd60fb63ab7cfb3e157dfb378f17fb1b769ffb1a716bfadde35efaca4f5ffaa8c7defa88e12afa703df5fa5bcd28fa44223cfa35b99bf9ea053bf9e979eef9dcf74bf996b706f98dcb47f95d42d2f95bcc41f94f757df94449e5f9238ebbf914a0cef90ffa81f909c58bf8eac844f8ac1a03f8897f29f87f63f7f849f86ef829d11af807c5cdf8043b1bf7eb287cf7ea5a4cf7e0f36bf7e09709f76bc1bbf75be99ff74f06c8f7238660f6f29176f69aa25ef67dcb1ff67a8ad3f66c13b2
  | 6, 33 => 0xfff91d76ffc4ec03ffc2b8f1ffa45c77ff8524a0ff66ff02ff364a1cfefb3827fed5b5f0febb8183fea8ffe4fe536d07fe5107f4fe17cc30fe0a32f6fde759a8fdb1c085fd78a2b5fd4d224dfd40a0e7fd3ec624fd3cf8f9fd31ea02
  | 7, 0 => 0x270e8e9225f0146e2588d18f24e9c1f02428f95c23664df52334aa4321176e24203ec7b420333c31200a0a9e1f2113fd1f13ad971f032c411e80e3581da619061d7b87841d3cb2081c0984ff1bbd11eb1b8e08b61ab076a819d0a50c19678291194b80ce18b4dd0618a4b0fc18879a971831b16c17ee1679156ba1ae155e415a10df638b103f2b5a103c05a50f9f67d10f5094850e9f2bf60dc461a40d7005040c9290540bd82d1d0b48904a0adefdff0ab016890a6dc5f80a0654f408f2aaff089e52bb08934404081c743506abb6c9069daa57063f840b05c783680527370804c3568604a212ca03fb42f803055cb50243067d00b16191009dfb1a0015e81e
  | 7, 1 => 0x456638cc4494eb84449404524330676c42ec623d42de55cb42a1696e42082edc41dc12283f7ac2463f3c2ff43e40a7473dbf01f83c88ecac3c59c36c3c2280bc3ba037d33b56fdc23ac81f4b3ac56d813a8608dc390327c038d2676038a408223876040038269fd937a456f036c98c9e3698c6a73663f53d35988cfe355105e7349ffaf2348449f133d359d033a76d2633a5f10c333ad68932fa2985329ace313277e09c322ea68b319d164a31552504301c4f3b2ef564f92cc5b38f2cb1eee42c79c1072c4b89872c382a6a2c28aeb02bdecaf82bb26e922b704c1d2b422d242b20397b2a867a8229cc92c3297cb576295e9c4028d2f0f027ead65027a0295e
  | 7, 2 => 0x616b6b5c615edd8d6101b28e60d130f860b80dbb607e6eda60794bbf6069a4d05eeae0ff5eb8c52c5eada36d5e8e6b195e65bcc15e442ec15dbeecef5d78c6825d6523fc5cdfffbe5c392fec5c29ec595bef9f3c5be829cd5b5c53215b3d2e7c5b15db115b09603c5ad496f359a1c95c58851171586be4cf586218bd57fc88bf57b2c490572fd6045519047554a5ed1353ed10655359427c52f5c80f52f22bb052c9bb8a5237e63b5127d33b508103695019e6ff4f3256134e1fa9b24e09999d4c4332344c37b3a14c14b9744bb56ab84b6c30a74adaa0664a2219ad492c055e4911ba51482c52464818d89147f9933a47daefbd47cddfc247bb10c747463138
  | 7, 3 => 0x7dabe9bd7c748bd87c71ef2c7c66e6507bb94dcb7b7cdb68790ef3b778a9834277dca3bd77c2ac9277422267773a6ffc76ac258f759e30e9753ba96975136a9c751312d4747ab89873f7ce15735589e37352e82672a4a0b1727886fd720d96ad70f2c9fa70ac9998708e2d4e707b69906fe8189a6fe69c806f82c5bd6f21eb516ed046606ec983cf6e891aed6e3eae976e06d5fc6da373756d9c2e4e6d5614d66c7b7ad36bb91d196b79aab46aeb179e68a6aa7368a1253f685f7f00684073b46811897467c7ebdf674fe9af670fcd7b66facce566cda0c665f2d67465500ec7653a9d776509f54f64b57939646585b3640ea96763aaa4696256edfb61e401cb
  | 7, 4 => 0xa1889070a167fbffa1214787a109db2fa0f46900a08e04c2a050aa589f841e2c9ea197579d5339639c34ffa19b8ab25e9a84da359980850898c8f2a59843ce67981f9efe98053344979cfe959737fea59482d6ed943f389a9346cd6b929ffd99914859db91465c8b905e71a0900c746d8fdc28b78f92eea68f6c8fb38f32d7248f015e658e90515d8e64a5298dd188218d152e2b8cc632c68b8added8a9b5904898cf6cb8924269c8859b53a87d9f237875647438697eb3c85de791485a7dd32850ae5aa84785672843c5fcb840e8b3683ffab97832ca3f682b7b86182aa702a8102856980e5c41f80939e9b7f67aa8b7f0fe9777ee214e27ee09eab7ec88523
  | 7, 5 => 0xb7e53b8cb7cab4f9b7bfa76eb7b81c8db76af9e3b6a4d790b68a4b00b578e380b490da97b469d49cb4575320b4035806b3c26451b3810f1db37b1b70b36e3f75b2d9b5bdb2cdb3fdb2a644cbb29e3ea5b1f249f4b176595eb0eb4624b06621e6b05b723db0387989af991c05aeaa9299ae288c21ad31dd31aceb1f2eac5885d8abc37131ab2efbe9ab08bbcfaaf55558aab9615faa231817a9d4aff7a9188886a7d3c36ca7c5e3d5a75997a7a7439aeca6fa60dba696fadda668d09aa647d8efa606dc2ba5558b9da4e1d0b3a4df1fe2a4cbb96ba4811f28a43c5caaa402fbfba3ef6a92a37cd550a35b75fea34420b5a25e9b8ea1f07e3fa1b0214aa1afe14a
  | 7, 6 => 0xd137835bd0b3eeced095c930d07fe40ecfa61d59cf23d470ceda9a5fce7baaffce6f6b15ce490a1ece36c67dcd4ae49bccb8a58ccc665945cc1bedc2cb063573ca9621f2ca327d8ec8d4a284c896cfa5c7af99c7c7671d6cc6f46f27c6c4b141c6b3599dc6846717c6025b09c5e16069c5a526b8c478ec22c46c8605c460fa82c431c0afc3f590bec3e2c116c3bedccfc2d3b232c13dc179c1225076c1007909c0b89d3bc0b139cbc07d0b3fc07b54cbbef12b56bd9540e2bd5270f2bd266f93bd02b1aabcedbe61bca372a7bc7cf819bb5094ebbb36bdc9ba82268cba2933e6ba10e48cb9e663f6b9a40fa8b9970b3ab901d5a8b8fd3fd6b8a791c4b7f9f93f
  | 7, 7 => 0xe89c5e94e891f923e81a15abe7d0db9ae7488181e73f4b59e679dafae5f79211e5ae5800e58b7eb2e51cc7bfe4fac623e4d6c2b0e4b256d0e4a0c7e9e474a45ae350a0c2e1cae3bfe13adc10e108975ee0503f0de0301606dfdca34edfcdf624dfa86025dfa6cd32df985611df84bc13def32bd2de9216f8dd7e59ffdce43211dc61e928dc5f0dd3dc46ef23dc465cfddc18af17dbf05296dbdcc4eadbb83e01db938ad9db871ed6db818f32db35f518db01fa98dae7ecd5da5b2ac6da58ed1ed97ec438d92af63ad78ec077d612b73cd5f11bd8d58d92fed55e8ca0d5323a78d516fd11d4e6c32cd49eb817d48e1f07d3fe7fe6d3d40fb4d2f7420fd2b2f4d6
  | 7, 8 => 0xfea83290fc99a320fc482e16fbe5f465fb63ab7cfb31d6cafa88e12afa14544ff9257b12f8ac1a03f88e974cf829d11af8074150f7b4c2dcf74f06c8f7135d0cf6b97e11f66c13b2f6373528f5edfb17f5d7b6aef55c6ad6f5147990f40b606df3c166cbf33dbbd7f1da9f2ef0efcb01f050eee6f04277c5f0346b53efe8033cefe7202befa65515ef0e5f71eedeea19ed5d7fcdecd66ac9ec51468bec4fb969ebaa76b9ea31ce10ea221b97e9e1e91de99fd2aee8d6054be8cd0b18e8c5085c
  | 8, 0 => 0xf04277c5e0503f0ddfcdf624def32bd2d97ec438bd9540e29c34ffa168a6aa7365500ec71d3cb208
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3c3d98063d98553d55553d3d55457d45557d454f7db1be7d3d5cbebdc098beba55bbbc
  | 5, 0 => 0x12b220aa5bb3969821125d13987e08aa383e29953e290350b37045b20a9839297e3798132e78281a947e980764975543970ab23c1b394474283f8e93aeab8b5d
  | 5, 1 => 0xa155550d65437998387e989b940c659c4397212c3d01aa43837d7043384f55653e4694ab029c5097070c0e79283d0739944745ab1ca03f8d5b461178455d8d45
  | 5, 2 => 0x4f29af878e2439af39b49899260e65029da47511a598795e0a94040a83391244ab432f8b3f9d1b38373d4313ae27060d084f0c341d017daaa0afa2aeb02e990d
  | 5, 3 => 0x5d423c294562208e52723c5c5e2f62aa8e20063a123f6520985e07619c1c553d0d1b093898559baf9c0f62033d801145720205b46a201d453d3daa443c061bb4
  | 5, 4 => 0x13740a863e931c0c5060b945478b468f0d2f93045b9b025d7e1f5597768ea32fb33c1399b1b67d800d2137638e3e0ab15084859b29755f391e0e3e9b55277d45
  | 5, 5 => 0x3a8d957294621c795e457e986c7867728c3812aab33d555e0388b26650383a6f962a901b879f993d6139ac96799c453999437e9d0a459b0e073964b10c213968
  | 5, 6 => 0xb796987199476a9d133e737e38b429014576507038b11c766734b17039643e46553a5093749d0d1c939e12211caa5d9c0a0cb575653e09992262500c13793d02
  | 5, 7 => 0x2460c9a453c788d643794461c01743c72463cb2932f461b77095507b8b18945082f192e81bf2a370b28aa55435c9b6b370943642cae3443987a0a0c6e024422
  | 5, 8 => 0x765d227c391b6465955d45804f74107939650d7d93948a553245791b872f38789406839145025bb20836af337b934328690d7239438d130d985c553c7d431c5b
  | 5, 9 => 0x12aebe6d3e96
  | 6, 0 => 0x4550120703440050505012271a274d123c1d2d032a06373e9b0a292d2a539902021d011d281a2c2744454e1d013a01624903640b503a21373a640c082f441202
  | 6, 1 => 0xa3a09801d7404223a3e025696220a4d7808470093930a452727033a4d0a621f212c083a1d221b1029b21a19224d2a04083a3e3a15013e340308963a03024901
  | 6, 2 => 0x34032d0803120e3a0e0002073969091a2d2228760469014c78132e061b4703280278011d082f00642f21121d0044272238221203b212040a550a281b16b2023a
  | 6, 3 => 0xb2380150291f474200013a2a962d96160150372a0d762207020757873c990338280034040804452a080b554e9e1d02090d532702383700035022b20a003a03af
  | 6, 4 => 0x2c0347026d47020302292846033a17065000290409287c332133a67c21472c03026769060aab952e014c7895023e070437010e3e3e0226120e2753120b505522
  | 6, 5 => 0x2260e21095007505b091912000e01383400125d0a04000337470347030403220c0b09010d1a39060219342f0007980a22210148271db312a91c03362f0c6d98
  | 6, 6 => 0xa719ab002200043e016b6d01190e925e2227091d03384743ae5007003a7a7c217a2a3e0009340b3e27470a3a6e95952aaa1a0100032a3e032209374d0b263701
  | 6, 7 => 0x9b0d47029e02083a9c12030879300e260737347e280d9849944c9b004d3807343801129c390e0c9712350602090301620e9b090728210308273413380703720a
  | 6, 8 => 0xe000d3e210108aa010137123c033a09477f0a2a01000349143a3449094d07072a300204030347222200092a0d35060b674758099d650327071d0b00433f0398
  | 6, 9 => 0x3a1c393faf030c3e1712213a3c501231363639452a045040461d0eaf4d00034b070100061b4d3744032c008d45763a500a03030a301217451d10094d3a500eb1
  | 6, 10 => 0x3a2a394407220c034e00190a470f4d0c3e4d014d0329560e6b0e381933333903360149501a01ae3901af7a01121a09211903af020d06050e6e1b3e0304443e01
  | 6, 11 => 0x3e6b062206503a0345b1220d472150560854042e340150454d13539c023a14340903001d0e1d1a1d00030a0a3e365950095509393c120e53080e3c1814503a02
  | 6, 12 => 0x8020321520e5e0e1c19044a4d8e3e0a043a2d0936193e0200083e3e21043c500e0a0a39013e09af334721462f3a0303a8141d1bb435082d044d37123e8d1612
  | 6, 13 => 0x193e0d031d2f500c1937021733120a0338030e450d1e1d088e3e0a3e3a3a8e021d030e091238120e07094d2a98084222382103030300033a02023a0301ad074a
  | 6, 14 => 0x22223737034d089e080d474d190e0602084d102d3a01210e3e073a3437340a090e5038090427024d07080e022d0e3e0c508e2d3e820e99371d2d500a0414120a
  | 6, 15 => 0x10328120a5e501645345e673a024d4a03098e1d3e3e541dae724502300901024d470b0b0e98082d50035e2d013e030e043a3a801d033a030b75363653500430
  | 6, 16 => 0x3a9e2a4a380303063a014d9928000003026221292d0e62503e1d45039802030c06473939120e0307011b0a2d1d45384a2b210a723e0362720b12034a563a3909
  | 6, 17 => 0x9b463eb1270e501a160e010a6e390e094d028012011a19190a500d08441d09394404449d9e500708342d3c3a8219090a3922013a1d0d4d4e042724380e3a040a
  | 6, 18 => 0x76363e3e3a09285021460e0a450a0838223e3a219819094d2d01504d0d6b982a0c02b19c01764a4d0a023e1250033a06473fae3e04018051087a566a50129b04
  | 6, 19 => 0x12122104011d380a46490912023e07000a302145472919394d0004343e1d4e3a0e1d501c03022a01025007991b2109501d3e0d2900034d24003730000c061c03
  | 6, 20 => 0xe2a450304220d0e215029030150220212080c0146103a4701671c0745080b3a03020e2f01443e081c36091d4d093a3436394d0c0112990a045029463a21990e
  | 6, 21 => 0x2a50471404190a010a0a1b3a07010a040d8d391e10504d362a380a0801090d2203030245021208470307034c3e393e121d0a4a50340a1c52090101031d4a0d50
  | 6, 22 => 0x12893374d7a4d1234071912190c3a21229324194e27346e4d2201371c3e4d993619430c3633500702013e30509d9947501d50470c2d023e29090f01120a2101
  | 6, 23 => 0x2a021d19013e0e03504d0864100a003e2301980222041f37370b046b120a01503a2a5039472299221d740350399d06123a1d033434342847069d740a38213b3c
  | 6, 24 => 0xb3e045050340945010022030d020103333a9c250e5021390e031d37370e001c210d3c2d17223950344534020e21070e4e0b0b123a093e3f0e47462a12500c64
  | 6, 25 => 0x102f214d4e072a123e04992d02125002340d3774010349349d2d500c00043e0b38960a0034120e0a04022a6e122a50382119020838273a270837093801210b27
  | 6, 26 => 0x246470019032d224d4d1a1a380a3c1f300a01000b503a1c123e6921291c703a084438446933474d375067444430783c67060b2a013702210101213e35123746
  | 6, 27 => 0x224d4e0326504c295e45081a1a4508002c04012a0a1d371d0e293e1d333e2a031c0939012200391d3c0c1202444443101d093a37493a21283a08452d35390064
  | 6, 28 => 0x1dae2d1f03260e5a000e4121623e1d393856041a3908453a50380a2947011b195008023909092d45964d04043a083c0b3e720a0a1d010072010a040912504409
  | 6, 29 => 0x25078456d0e031a090b0012386b03082d1a9e03093e284c022d2f1f197cae210e02043744507a21030b022d789803015004382d1b339502343a076e04091b3e
  | 6, 30 => 0x14b11256300a29191c0150063a3e0e0037010a030607803a44210630801250500303001c473a30130c464d0a1b03383e023700040a0430010d03031b04080c09
  | 6, 31 => 0xa125037930e3429362d0733081c00507c1d071c19533850081b360a3303014d0b472d003e46073e3a4d76464502042a760321500e33374d47261a1d3c0e030e
  | 6, 32 => 0x5e388d0701039307340e0750000993330a21642d380b02073e214301022221472f38538d0e04459c0e07473a3a08034a3e1474080108371d093e0138069b1012
  | 6, 33 => 0x21302f3a1b2d4d4d72020d740314373e4d74016d040e02
  | 7, 0 => 0x530a1706020e360a0101562a2d4a4c4c020409080401220e301447024c011d14014d03040a2d2d0104210808210806033e02265050011d000600020203010101
  | 7, 1 => 0x43502005050031d2a1403080403040e1201021208041d04011d2121010a3a12010304494d024d01500a50213a4c3a0301070450062201040147090402030202
  | 7, 2 => 0x83053014736030208020901090a0804010102264a01080219040402050102040404080408080103080400080808010416041226012608060204210404030002
  | 7, 3 => 0x3a164a034d030e0306043603043e03041d010204020a535617030947494d02530e080e040314170104080e02044d0419023335010136360422013001473e0822
  | 7, 4 => 0x12a03093e041602080808010a04083304030802020309020406140916010403160402080a03560116040308040108353a3a1d02040208043a1d08084d03092a
  | 7, 5 => 0x121063e010801083e02010404490308080249500202010102020102080404060203010100060103043a4a3e0a023e0808084d010119354a0312030412020106
  | 7, 6 => 0x402080204560a07215603140108022d012a040608530803023e0317020e04060e49080e07000e0100011d010304041d040301034d020422082230040247024d
  | 7, 7 => 0x1704190104190e120108124c0a3a300208190200040202081206560108491722083002020101334701080108334c0836041d01083a333a04080801044d040104
  | 7, 8 => 0x4034a1d21022108123a193e12023e044d12500a0450212126043e040608085004350250020833350804530208020408
  | 8, 0 => 0x8040808080408040404
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 13 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_105 roots_105 5 s ws hint
  | 1 => checkCutEntry dom_257 roots_257 6 s ws hint
  | 2 => checkCutEntry dom_470 roots_470 6 s ws hint
  | 3 => checkCutEntry dom_502 roots_502 6 s ws hint
  | 4 => checkCutEntry dom_542 roots_542 7 s ws hint
  | 5 => checkCutEntry dom_547 roots_547 8 s ws hint
  | 6 => checkCutEntry dom_550 roots_550 6 s ws hint
  | 7 => checkCutEntry dom_566 roots_566 5 s ws hint
  | 8 => checkCutEntry dom_570 roots_570 7 s ws hint
  | 9 => checkCutEntry dom_578 roots_578 5 s ws hint
  | 10 => checkCutEntry dom_581 roots_581 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_582 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_257 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_470 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_542 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_547 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_550 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_566 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_570 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_578 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_581 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_582 goalM u ys) : RunD dom_582 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_582 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 142 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 142 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 438 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 438 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192)))) (range_split (range_split (range_split z6_216 z6_240) (range_split z6_264 (range_split z6_288 z6_312))) (range_split (range_split z6_336 z6_360) (range_split z6_384 (range_split z6_408 z6_432)))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 204 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 204 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72)) (range_split (range_split z7_96 z7_120) (range_split z7_144 (range_split z7_168 z7_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 23 0 = true)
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
def RootG (s : Nat) := ((roots_582.map (· &&& dom_582)).sublists.all
  (rootCheck dom_582 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_582 roots_582 goal_582 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_582

theorem low_582 : Lower dom_582 roots_582 goal_582 10 := S_582.noCircuit

def dom_583 : Nat := 0xffffffffffffffff
def goal_583 : Nat := 0xaa777777aaaf0f0f
def roots_583 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_583 : Lower dom_583 roots_583 goal_583 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 33, 35)] (by decide +kernel) (by decide +kernel) low_582

def target (x : Fin 6 → Bool) : Bool := (12283417864524730127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_583.testBit r.val = true →
    roots_583.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_583.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_583, Avail mask256 roots_583 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_583 hfan 0 roots_583 roots_583 rfl hsup0
  set out := (execN C.gates roots_583).getD C.output 0
  have hout : out &&& dom_583 = goal_583 &&& dom_583 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_583.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_583 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_583 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_583).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_583)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_583).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_583 &&& mask256 = dom_583 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_583 = goal_583 &&& dom_583 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_583, hd63, hout]
  have hncT : ¬ IsConst dom_583 goal_583 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_583 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_583 roots_583 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_583, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_583 roots_583 0 roots_583 from rfl) hwsD
  have hL := low_583 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127171__k11_aux

theorem PEqualNP.Outside.V_meta_127171__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12283417864524730127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12283417864524730127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127171__k11_aux.upper, PEqualNP.Outside.V_meta_127171__k11_aux.lower⟩
