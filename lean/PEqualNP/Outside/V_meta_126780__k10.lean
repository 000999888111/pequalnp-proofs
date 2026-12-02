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
namespace PEqualNP.Outside.V_meta_126780__k10_aux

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

def dom_64 : Nat := 0x4400000044
def goal_64 : Nat := 0x4000000004
def roots_64 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_64
def pairsG : List (Nat × Nat) := [(34, 38), (6, 38), (34, 2), (6, 2)]
def r1sG : List Nat := [0x22, 0x6, 0x22, 0x6]
def r2sG : List Nat := [0x26, 0x26, 0x2, 0x2]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x60606020202, 0x222222020202]
def goalM : Nat := goal_64 &&& dom_64
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8538e2a81cc7187f102cb0c7
  | 3, 0 => 0x8538e2a87d307dd61cc7187f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd2e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000000100000001002000000020000000044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 39 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_64 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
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

def dom_65 : Nat := 0x44004400440044
def goal_65 : Nat := 0x40004000000004
def roots_65 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_65 : Lower dom_65 roots_65 goal_65 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44000000440000, 2, 18)] (by decide +kernel) (by decide +kernel) low_64

def dom_117 : Nat := 0x55005500550055
def goal_117 : Nat := 0x40004000000005
def roots_117 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 36, 38)] (by decide +kernel) (by decide +kernel) low_65

def dom_120 : Nat := 0x5500000055
def goal_120 : Nat := 0x4000000005
def roots_120 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400000044, 36, 38)] (by decide +kernel) (by decide +kernel) low_64

def dom_243 : Nat := 0xaa00aa
def goal_243 : Nat := 0x2a000a
def roots_243 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_243
def pairsG : List (Nat × Nat) := [(5, 21), (23, 21), (7, 3), (5, 1), (23, 19), (5, 3), (5, 17), (7, 21), (7, 19), (23, 17), (23, 3), (7, 1), (5, 19), (7, 17), (23, 1)]
def r1sG : List Nat := [0x5, 0x17, 0x7, 0x5, 0x17, 0x5, 0x5, 0x7, 0x7, 0x17, 0x17, 0x7, 0x5, 0x7, 0x17]
def r2sG : List Nat := [0x15, 0x15, 0x3, 0x1, 0x13, 0x3, 0x11, 0x15, 0x13, 0x11, 0x3, 0x1, 0x13, 0x11, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0x171717010101]
def goalM : Nat := goal_243 &&& dom_243
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7218e5bf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000a000a0880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1184bfffef96
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcf4c0419534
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_243 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_243 goalM u ys) : RunD dom_243 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_243 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_243.map (· &&& dom_243)).sublists.all
  (rootCheck dom_243 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_243 roots_243 goal_243 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_243

theorem low_243 : Lower dom_243 roots_243 goal_243 4 := S_243.noCircuit

def dom_244 : Nat := 0xaa00aa00aa00aa
def goal_244 : Nat := 0xaa00aa002a000a
def roots_244 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_244 : Lower dom_244 roots_244 goal_244 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_243

def dom_318 : Nat := 0x3300000033
def goal_318 : Nat := 0x2200000003
def roots_318 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_318
def pairsG : List (Nat × Nat) := [(36, 37), (5, 37), (32, 33), (4, 0), (5, 1), (32, 0), (4, 37), (32, 37), (36, 33), (4, 1), (5, 33), (32, 1), (36, 0), (5, 0), (4, 33), (36, 1)]
def r1sG : List Nat := [0x24, 0x5, 0x20, 0x4, 0x5, 0x20, 0x4, 0x20, 0x24, 0x4, 0x5, 0x20, 0x24, 0x5, 0x4, 0x24]
def r2sG : List Nat := [0x25, 0x25, 0x21, 0x0, 0x1, 0x0, 0x25, 0x25, 0x21, 0x1, 0x21, 0x1, 0x0, 0x0, 0x21, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0x202020000000]
def goalM : Nat := goal_318 &&& dom_318
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8df49ac62efdd135
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000030000000308800000089100000011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99a5f75b2412dbed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45c700c3cfd73028
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 38 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_318 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_318 goalM u ys) : RunD dom_318 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_318 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_318.map (· &&& dom_318)).sublists.all
  (rootCheck dom_318 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_318 roots_318 goal_318 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_318

theorem low_318 : Lower dom_318 roots_318 goal_318 4 := S_318.noCircuit

def dom_319 : Nat := 0x33003300330033
def goal_319 : Nat := 0x22002200220003
def roots_319 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_319 : Lower dom_319 roots_319 goal_319 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000330000, 0, 16)] (by decide +kernel) (by decide +kernel) low_318

def dom_322 : Nat := 0x330033
def goal_322 : Nat := 0x220003
def roots_322 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_322
def pairsG : List (Nat × Nat) := [(5, 21), (16, 17), (20, 21), (4, 0), (5, 1), (16, 0), (16, 21), (4, 21), (4, 1), (5, 17), (20, 17), (16, 1), (20, 0), (5, 0), (4, 17), (20, 1)]
def r1sG : List Nat := [0x5, 0x10, 0x14, 0x4, 0x5, 0x10, 0x10, 0x4, 0x4, 0x5, 0x14, 0x10, 0x14, 0x5, 0x4, 0x14]
def r2sG : List Nat := [0x15, 0x11, 0x15, 0x0, 0x1, 0x0, 0x15, 0x15, 0x1, 0x11, 0x11, 0x1, 0x0, 0x0, 0x11, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0x101010000000]
def goalM : Nat := goal_322 &&& dom_322
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e05711d50d73
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00030003088008910011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9c66f79d2211ddee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46c700c5cfd73028
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 22 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_322 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_322 goalM u ys) : RunD dom_322 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_322 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_322.map (· &&& dom_322)).sublists.all
  (rootCheck dom_322 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_322 roots_322 goal_322 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_322

theorem low_322 : Lower dom_322 roots_322 goal_322 4 := S_322.noCircuit

def dom_370 : Nat := 0xcc00cc00cc00cc
def goal_370 : Nat := 0xc800c80008000c
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_370 : Lower dom_370 roots_370 goal_370 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 18, 19)] (by decide +kernel) (by decide +kernel) low_65

def dom_372 : Nat := 0xcc000000cc
def goal_372 : Nat := 0xc80000000c
def roots_372 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_372 : Lower dom_372 roots_372 goal_372 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800000088, 34, 35)] (by decide +kernel) (by decide +kernel) low_64

def dom_381 : Nat := 0xcc000000cc0000
def goal_381 : Nat := 0xc8000000080000
def roots_381 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_381
def pairsG : List (Nat × Nat) := [(50, 54), (18, 19), (50, 51), (22, 54), (23, 55), (23, 19), (18, 54), (50, 55), (18, 51), (22, 55), (50, 19), (22, 19), (23, 51), (23, 54), (18, 55), (22, 51)]
def r1sG : List Nat := [0x32, 0x12, 0x32, 0x16, 0x17, 0x17, 0x12, 0x32, 0x12, 0x16, 0x32, 0x16, 0x17, 0x17, 0x12, 0x16]
def r2sG : List Nat := [0x36, 0x13, 0x33, 0x36, 0x37, 0x13, 0x36, 0x37, 0x33, 0x37, 0x13, 0x13, 0x33, 0x36, 0x37, 0x33]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717131313]
def goalM : Nat := goal_381 &&& dom_381
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xada9946265867f61
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c0000000c000008800000088000044000000440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x485ba383030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3dd62d9dfb62049
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_381 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_381 goalM u ys) : RunD dom_381 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_381 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_381.map (· &&& dom_381)).sublists.all
  (rootCheck dom_381 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_381 roots_381 goal_381 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_381

theorem low_381 : Lower dom_381 roots_381 goal_381 4 := S_381.noCircuit

def dom_384 : Nat := 0xcc00cc
def goal_384 : Nat := 0x8000c
def roots_384 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_384
def pairsG : List (Nat × Nat) := [(18, 19), (18, 2), (7, 3), (6, 2), (23, 19), (6, 3), (18, 3), (22, 19), (7, 19), (23, 3), (7, 2), (22, 2), (6, 19), (22, 3), (23, 2)]
def r1sG : List Nat := [0x12, 0x12, 0x7, 0x6, 0x17, 0x6, 0x12, 0x16, 0x7, 0x17, 0x7, 0x16, 0x6, 0x16, 0x17]
def r2sG : List Nat := [0x13, 0x2, 0x3, 0x2, 0x13, 0x3, 0x3, 0x13, 0x13, 0x3, 0x2, 0x2, 0x13, 0x3, 0x2]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x60606020202, 0x70707020202, 0x121212020202]
def goalM : Nat := goal_384 &&& dom_384
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x60d97ac0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000c000c0880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ab4ffde4714
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x464400033f5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_384 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_384 goalM u ys) : RunD dom_384 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_384 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_386 : Nat := 0xcc00cc00cc00cc
def goal_386 : Nat := 0xc800c80008000c
def roots_386 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_386
def pairsG : List (Nat × Nat) := [(50, 54), (18, 19), (50, 51), (34, 38), (7, 39), (22, 54), (6, 38), (34, 35), (23, 55), (18, 2), (34, 2), (7, 3), (6, 2), (23, 19), (6, 39), (34, 54), (18, 54), (50, 55), (34, 51), (18, 51), (22, 55), (34, 39), (6, 54), (7, 55), (6, 3), (7, 35), (50, 19), (23, 39), (50, 38), (18, 3), (22, 19), (23, 51), (7, 38), (34, 3), (50, 35), (23, 54), (22, 38), (7, 19), (23, 3), (50, 2), (7, 2), (22, 2), (18, 55), (34, 55), (6, 55), (22, 39), (34, 19), (18, 38), (6, 35), (6, 19), (7, 51), (50, 39), (7, 54), (18, 35), (22, 51), (22, 3), (23, 35), (50, 3), (23, 38), (23, 2), (18, 39), (6, 51), (22, 35)]
def r1sG : List Nat := [0x32, 0x12, 0x32, 0x22, 0x7, 0x16, 0x6, 0x22, 0x17, 0x12, 0x22, 0x7, 0x6, 0x17, 0x6, 0x22, 0x12, 0x32, 0x22, 0x12, 0x16, 0x22, 0x6, 0x7, 0x6, 0x7, 0x32, 0x17, 0x32, 0x12, 0x16, 0x17, 0x7, 0x22, 0x32, 0x17, 0x16, 0x7, 0x17, 0x32, 0x7, 0x16, 0x12, 0x22, 0x6, 0x16, 0x22, 0x12, 0x6, 0x6, 0x7, 0x32, 0x7, 0x12, 0x16, 0x16, 0x17, 0x32, 0x17, 0x17, 0x12, 0x6, 0x16]
def r2sG : List Nat := [0x36, 0x13, 0x33, 0x26, 0x27, 0x36, 0x26, 0x23, 0x37, 0x2, 0x2, 0x3, 0x2, 0x13, 0x27, 0x36, 0x36, 0x37, 0x33, 0x33, 0x37, 0x27, 0x36, 0x37, 0x3, 0x23, 0x13, 0x27, 0x26, 0x3, 0x13, 0x33, 0x26, 0x3, 0x23, 0x36, 0x26, 0x13, 0x3, 0x2, 0x2, 0x2, 0x37, 0x37, 0x37, 0x27, 0x13, 0x26, 0x23, 0x13, 0x33, 0x27, 0x36, 0x23, 0x33, 0x3, 0x23, 0x3, 0x26, 0x2, 0x27, 0x33, 0x23]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x60606020202, 0x70707020202, 0x121212020202]
def goalM : Nat := goal_386 &&& dom_386
def NN : Nat → Nat
  | 3 => 3
  | 4 => 21
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdd519620a8ea3abd03e79bdb
  | 4, 0 => 0xecfed9fbc41098d0bce7525ab4510201ab92ab69a8d38817a31703048a4002d171c2156a706fb37b61aad47260341cc85f16007857f1c61457c8a2064a4b4df039ebf5cc27da3e731fb033730b56b100057cc762
  | 5, 0 => 0xd2d02132c17b7a41b5acd9cd9d2eec6687aae44266d3247d508e297938103c123535e5901cb7f8291b65963a02e7a8d3
  | 6, 0 => 0x32a0c701
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1051ce2829c0c53
  | 4, 0 => 0x820a248396a4620a04624a047290049c16a4831434a414847292049418b4830a3483d6a462d404835484820a44839054
  | 4, 1 => 0x8392549c10548316548290149c1254
  | 5, 0 => 0x418b52027052520c520ab0629255031490241cc5216506290b2831495041882a020c495010729080839494
  | 6, 0 => 0x831494
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00c800cc00c8cc00c000cc00c0cc00c000cc0000cc000000cc0000c800c800c800c8c000c000c000c0880088008800884400440044004444004400440040440044004400000c000c000c000c0c0000000c0000040004000400040000cc000000cc00000c0000000c00000000cc00cc
  | 1 => 0xcc00cc00cc00c0cc00cc00cc0000cc00cc00c000c0cc00cc000c0000cc00cc00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff6ffbffb6f6effffedff7ff6deddeff4536e7e0d9193dfe8a6dcfc1b2327dbae66f397a0f2e1b75ccde72f41e5c068a00b4c540148872ebfe96757fd6efe5d7fd2ceaffaddf4ba3ba59d0fe1abc91466431a17c34792288484340b02072451990c685f0d1e805d648c0f9373600002401001242447df7b779ebd97b72
  | 1 => 0x7fffffffffffffffbfd1ddbdf87f4f5fbf7defff7fdbf7f491466431a17c347820848861426848d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeffff8ffffffd3fed17bf0e773ff85fda2f7e1cee7ff0bfa0565c28c4dfa127effff8ffffffd3fe5062f06463cf05e79f7be3377df34cb0c1083991041966908210032208300d210420064410601a75f3a1f373861f4320464020c40c20061000070000002c017ea68f5cec817b625d081e311800f400a8243e265003e02
  | 1 => 0x757ffc3ddeffe1ffeafff87bbdffc3ffd5f6f0766bff07f7abffe1eef7ff0fff57dbc1d9affc1fd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x922032440050810a1000c2041840428810510004204084041080000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 32
  | 5 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb4886c9f2d8c399d9f967a8b1a45c02a028d1a99bd3149a99bc9b9b984f5ae190559ab08fb7a7dd82668c09810d03c26dc2e5d9698f61cf549453ab515c4bcd4b1eb46846981311466dc3b941c30478378bfc773535e59032a0c70131eb6c4e213f7fd81cb7f8291c97481b1b65963a1685978216466f2908c1927102e7a8d3
  | 5, 0 => 0xfe7852c1f1abf7cbdd2f0abbd5cdb3a9c78d2adac4b11d54c2e6f103c02f9debbdf3db0eb7c0ca06ac555ecca63e69889b0ebcbc9341c96990aff97967451aa54e5537164b1eb4684801a39647d43b2635d0b83d32a0c7012df969af26288d39135d4ff212fab91d0ce90884
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xdbe5c380b3548e05639d85157ac84e2f
  | 5, 0 => 0x27002002002004020000104002
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_65 roots_65 5 s ws hint
  | 1 => checkCutEntry dom_370 roots_370 6 s ws hint
  | 2 => checkCutEntry dom_372 roots_372 5 s ws hint
  | 3 => checkCutEntry dom_381 roots_381 4 s ws hint
  | 4 => checkCutEntry dom_384 roots_384 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_386 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_370 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_372 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_381 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_384 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_386 goalM u ys) : RunD dom_386 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_386 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
def RootG (s : Nat) := ((roots_386.map (· &&& dom_386)).sublists.all
  (rootCheck dom_386 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_386 roots_386 goal_386 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_386

theorem low_386 : Lower dom_386 roots_386 goal_386 7 := S_386.noCircuit

def dom_457 : Nat := 0xf0000000f00000
def goal_457 : Nat := 0xe0000000200000
def roots_457 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_457
def pairsG : List (Nat × Nat) := [(52, 54), (52, 53), (22, 54), (20, 21), (23, 55), (23, 21), (20, 54), (52, 55), (22, 55), (20, 53), (23, 53), (22, 21), (23, 54), (52, 21), (20, 55), (22, 53)]
def r1sG : List Nat := [0x34, 0x34, 0x16, 0x14, 0x17, 0x17, 0x14, 0x34, 0x16, 0x14, 0x17, 0x16, 0x17, 0x34, 0x14, 0x16]
def r2sG : List Nat := [0x36, 0x35, 0x36, 0x15, 0x37, 0x15, 0x36, 0x37, 0x37, 0x35, 0x35, 0x15, 0x36, 0x15, 0x37, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717151515]
def goalM : Nat := goal_457 &&& dom_457
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4d69bb734754a2b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000000c0000000c00000a0000000a0000050000000500000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x20839d341430ebcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7d751d5efba1045
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_457 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_457 goalM u ys) : RunD dom_457 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_457 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_457.map (· &&& dom_457)).sublists.all
  (rootCheck dom_457 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_457 roots_457 goal_457 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_457

theorem low_457 : Lower dom_457 roots_457 goal_457 4 := S_457.noCircuit

def dom_458 : Nat := 0xf000f000f000f0
def goal_458 : Nat := 0xe000e000200000
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_458 : Lower dom_458 roots_458 goal_458 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00000, 5, 21)] (by decide +kernel) (by decide +kernel) low_457

def dom_489 : Nat := 0xff00ff00ff00ff
def goal_489 : Nat := 0xea00ea002a000f
def roots_489 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_489 : Lower dom_489 roots_489 goal_489 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 21, 23)] (by decide +kernel) (by decide +kernel) low_386

def dom_491 : Nat := 0xff000000ff
def goal_491 : Nat := 0xea0000000f
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_491 : Lower dom_491 roots_491 goal_491 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 32, 33)] (by decide +kernel) (by decide +kernel) low_120

def dom_498 : Nat := 0xff000000ff0000
def goal_498 : Nat := 0xea0000002a0000
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_498 : Lower dom_498 roots_498 goal_498 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 21, 23)] (by decide +kernel) (by decide +kernel) low_381

def dom_505 : Nat := 0xff00ff
def goal_505 : Nat := 0x2a000f
def roots_505 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_505 : Lower dom_505 roots_505 goal_505 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 16, 17)] (by decide +kernel) (by decide +kernel) low_243

def dom_506 : Nat := 0xff00ff
def goal_506 : Nat := 0x2a000f
def roots_506 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_506
def pairsG : List (Nat × Nat) := [(18, 19), (5, 21), (16, 17), (20, 21), (18, 2), (23, 21), (7, 3), (4, 0), (5, 1), (6, 2), (16, 0), (23, 19), (16, 21), (16, 19), (4, 21), (22, 21), (4, 2), (6, 3), (5, 3), (4, 1), (5, 17), (7, 21), (16, 2), (18, 3), (22, 19), (20, 17), (16, 1), (7, 19), (18, 17), (23, 17), (18, 0), (23, 3), (20, 0), (5, 0), (7, 2), (6, 0), (22, 2), (7, 1), (6, 21), (20, 19), (16, 3), (6, 19), (18, 21), (5, 19), (4, 17), (4, 3), (22, 3), (7, 17), (18, 1), (20, 2), (20, 1), (22, 17), (6, 1), (5, 2), (22, 0), (23, 2), (7, 0), (23, 1), (4, 19), (6, 17), (20, 3), (22, 1), (23, 0)]
def r1sG : List Nat := [0x12, 0x5, 0x10, 0x14, 0x12, 0x17, 0x7, 0x4, 0x5, 0x6, 0x10, 0x17, 0x10, 0x10, 0x4, 0x16, 0x4, 0x6, 0x5, 0x4, 0x5, 0x7, 0x10, 0x12, 0x16, 0x14, 0x10, 0x7, 0x12, 0x17, 0x12, 0x17, 0x14, 0x5, 0x7, 0x6, 0x16, 0x7, 0x6, 0x14, 0x10, 0x6, 0x12, 0x5, 0x4, 0x4, 0x16, 0x7, 0x12, 0x14, 0x14, 0x16, 0x6, 0x5, 0x16, 0x17, 0x7, 0x17, 0x4, 0x6, 0x14, 0x16, 0x17]
def r2sG : List Nat := [0x13, 0x15, 0x11, 0x15, 0x2, 0x15, 0x3, 0x0, 0x1, 0x2, 0x0, 0x13, 0x15, 0x13, 0x15, 0x15, 0x2, 0x3, 0x3, 0x1, 0x11, 0x15, 0x2, 0x3, 0x13, 0x11, 0x1, 0x13, 0x11, 0x11, 0x0, 0x3, 0x0, 0x0, 0x2, 0x0, 0x2, 0x1, 0x15, 0x13, 0x3, 0x13, 0x15, 0x13, 0x11, 0x3, 0x3, 0x11, 0x1, 0x2, 0x1, 0x11, 0x1, 0x2, 0x0, 0x2, 0x0, 0x1, 0x13, 0x11, 0x3, 0x1, 0x0]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0x60606000000]
def goalM : Nat := goal_506 &&& dom_506
def NN : Nat → Nat
  | 3 => 4
  | 4 => 29
  | 5 => 13
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb7cad9d6951c89266bfd09aa1d98cd66
  | 4, 0 => 0xfd61cf93fb95ffa1f2651495f0454731e04155e8da1aaca9d7d361aac3d4497dab9fd4979c14590199f48b9d960c0cc28a1670c083c9f1157dc1a4d6785844d07638776c71cc08d4600ddce45e6d923c5885da27554f19034f46ccc4435130c2425b3f9f319304d22a15022c13e0678d11c09a29
  | 5, 0 => 0xfe4b2921e75ece4ed0b7ba92cb852236c57cd5f7b98739f5a7c90e059907ccfb8a1670c089d416e187f6a35c71cc08d421d5ddca
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xab127359ce6d59d2713
  | 4, 0 => 0xa4dc94a4d264a2c414a4c624a4de94a4d224acde94a3c6149b96049acc049bd604a3d2149ac404ad18b47ac2049bc604
  | 4, 1 => 0xa4d2549bd204a31614a4d834a4de44a4d894a4dea4a416149b1604a39614a4dc34a2cc14a3d614
  | 5, 0 => 0x149bd695a4deb42d6937ad4149b9680a4d6640526f5a02935892937ac2a0a3d614a4e4f5a829378d0149bd280a4d8b4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cccc0000c000ffc000c0aa00aaaa00a0aa0000a000a08800ff8800888800005500ff5500553300330f000f0000ff
  | 1 => 0xff00f0ff0000f000f0f00000d500d5cf00cf
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd7b38cf9f34514e38b251043c60220c77fc7d3f549fe5f16bd8c27ca9228a608741104d506812c50e82209aa0d0258a14000005000041043a08826a83409629f6174dd507e97c50e020092a08021821400000500004103d7fffff5ffff7df78beefb2af97ed3a5098e60c1975d63800082802a601a0a8d30ba6e083f43c2
  | 1 => 0x3ffffffffffffffff2cf4591f7c0bc3dfffdf5ff567f97d5cb3902468c0220a3feffbfefff5ff7eebd9c77cfde2be75
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2944d729138e54a210002a002400a0079fbb09fe26783e800000000000000007c3bffc17f7df2de30227b00ecc3e0bc6044f601d987c17800004400020d02aefeed77f9b9e5fa25001ae022618a104200054004801400f3f7613fc4cf07d083c4003e80820d21ad7651add8e356bbffffddfffef97eaf3f7613fc4cf07d0
  | 1 => 0x6044f601d987c178c089ec03b30f82f000008800041a05400001100008340aa0f1000fa02083487ffffbbfffdf2fd5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
def CN : Nat → Nat
  | 4 => 23
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf34512b2d895dbf6cb852236c57cd5f7b98739f5add9151aa7c90e0593ec3f5e90bf994c885e113e880b752d87f6a35c7d35afa3712b92956a74caf353910b55511fce3f50e2f0cb451d00b43c6a8404332e33cc32608f6e21d5ddca
  | 5, 0 => 0xc2772336bf0ce86ebe8db99ab9049c2f9b50d43d6874ab8064332150521f5dd5155da4021475c3a9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x253512095565
  | 5, 0 => 0x19484
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_243 roots_243 4 s ws hint
  | 1 => checkCutEntry dom_322 roots_322 4 s ws hint
  | 2 => checkCutEntry dom_384 roots_384 4 s ws hint
  | 3 => checkCutEntry dom_505 roots_505 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_506 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_243 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_322 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_384 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_505 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_506 goalM u ys) : RunD dom_506 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_506 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_506.map (· &&& dom_506)).sublists.all
  (rootCheck dom_506 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_506 roots_506 goal_506 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_506

theorem low_506 : Lower dom_506 roots_506 goal_506 6 := S_506.noCircuit

def dom_509 : Nat := 0xff00ff00ff00ff
def goal_509 : Nat := 0xea00ea002a000f
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_509
def pairsG : List (Nat × Nat) := [(50, 54), (18, 19), (36, 38), (5, 21), (16, 17), (48, 49), (52, 54), (50, 51), (36, 37), (34, 38), (7, 39), (52, 53), (5, 37), (22, 54), (32, 33), (20, 21), (6, 38), (34, 35), (23, 55), (18, 2), (23, 21), (34, 2), (7, 3), (4, 0), (5, 1), (6, 2), (32, 0), (16, 0), (23, 19), (32, 49), (4, 38), (6, 39), (34, 54), (16, 49), (48, 53), (18, 54), (32, 35), (50, 55), (5, 39), (4, 37), (34, 51), (5, 53), (36, 54), (16, 21), (20, 54), (52, 55), (18, 51), (48, 51), (36, 53), (22, 55), (32, 38), (20, 53), (34, 39), (6, 54), (16, 19), (4, 21), (48, 54), (32, 37), (7, 55), (36, 39), (23, 53), (36, 33), (22, 21), (4, 2), (6, 3), (7, 35), (48, 17), (5, 3), (50, 19), (52, 38), (4, 1), (34, 33), (5, 17), (23, 39), (52, 37), (7, 21), (50, 38), (16, 2), (18, 3), (48, 33), (22, 19), (23, 51), (32, 2), (20, 17), (52, 49), (7, 38), (34, 3), (5, 33), (50, 35), (16, 1), (23, 54), (32, 1), (22, 38), (52, 21), (7, 19), (7, 37), (18, 17), (50, 49), (23, 17), (34, 0), (18, 0), (36, 0), (23, 3), (20, 0), (50, 2), (5, 0), (7, 2), (6, 0), (48, 0), (22, 2), (7, 1), (18, 55), (34, 55), (32, 53), (16, 53), (32, 39), (20, 55), (36, 55), (4, 54), (6, 55), (5, 55), (16, 51), (4, 53), (32, 51), (4, 39), (32, 54), (48, 55), (16, 54)]
def r1sG : List Nat := [0x32, 0x12, 0x24, 0x5, 0x10, 0x30, 0x34, 0x32, 0x24, 0x22, 0x7, 0x34, 0x5, 0x16, 0x20, 0x14, 0x6, 0x22, 0x17, 0x12, 0x17, 0x22, 0x7, 0x4, 0x5, 0x6, 0x20, 0x10, 0x17, 0x20, 0x4, 0x6, 0x22, 0x10, 0x30, 0x12, 0x20, 0x32, 0x5, 0x4, 0x22, 0x5, 0x24, 0x10, 0x14, 0x34, 0x12, 0x30, 0x24, 0x16, 0x20, 0x14, 0x22, 0x6, 0x10, 0x4, 0x30, 0x20, 0x7, 0x24, 0x17, 0x24, 0x16, 0x4, 0x6, 0x7, 0x30, 0x5, 0x32, 0x34, 0x4, 0x22, 0x5, 0x17, 0x34, 0x7, 0x32, 0x10, 0x12, 0x30, 0x16, 0x17, 0x20, 0x14, 0x34, 0x7, 0x22, 0x5, 0x32, 0x10, 0x17, 0x20, 0x16, 0x34, 0x7, 0x7, 0x12, 0x32, 0x17, 0x22, 0x12, 0x24, 0x17, 0x14, 0x32, 0x5, 0x7, 0x6, 0x30, 0x16, 0x7, 0x12, 0x22, 0x20, 0x10, 0x20, 0x14, 0x24, 0x4, 0x6, 0x5, 0x10, 0x4, 0x20, 0x4, 0x20, 0x30, 0x10]
def r2sG : List Nat := [0x36, 0x13, 0x26, 0x15, 0x11, 0x31, 0x36, 0x33, 0x25, 0x26, 0x27, 0x35, 0x25, 0x36, 0x21, 0x15, 0x26, 0x23, 0x37, 0x2, 0x15, 0x2, 0x3, 0x0, 0x1, 0x2, 0x0, 0x0, 0x13, 0x31, 0x26, 0x27, 0x36, 0x31, 0x35, 0x36, 0x23, 0x37, 0x27, 0x25, 0x33, 0x35, 0x36, 0x15, 0x36, 0x37, 0x33, 0x33, 0x35, 0x37, 0x26, 0x35, 0x27, 0x36, 0x13, 0x15, 0x36, 0x25, 0x37, 0x27, 0x35, 0x21, 0x15, 0x2, 0x3, 0x23, 0x11, 0x3, 0x13, 0x26, 0x1, 0x21, 0x11, 0x27, 0x25, 0x15, 0x26, 0x2, 0x3, 0x21, 0x13, 0x33, 0x2, 0x11, 0x31, 0x26, 0x3, 0x21, 0x23, 0x1, 0x36, 0x1, 0x26, 0x15, 0x13, 0x25, 0x11, 0x31, 0x11, 0x0, 0x0, 0x0, 0x3, 0x0, 0x2, 0x0, 0x2, 0x0, 0x0, 0x2, 0x1, 0x37, 0x37, 0x35, 0x35, 0x27, 0x37, 0x37, 0x36, 0x37, 0x37, 0x33, 0x35, 0x33, 0x27, 0x36, 0x37, 0x36]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0x60606000000]
def goalM : Nat := goal_509 &&& dom_509
def NN : Nat → Nat
  | 3 => 1
  | 4 => 17
  | 5 => 322
  | 6 => 443
  | 7 => 93
  | 8 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd7044dbe
  | 4, 0 => 0xfd5f2cf4fd5e6d09fbf63998fb7b5bf9d188f516adbbaba0a627f812a4fcbc2f9a3f46697a4de2526b49e9db65cc5f72573d0bd63f340d5438398cc237a059c60f4dbfa8
  | 5, 0 => 0x3639740e356423cd348a7c2f3248a047323d7e9631c1d25d2ee8cea22dc72b872d73391b2bcc0d812a9a356029471ef3257e5d512445f8a923adaa5622b2576922a55996227a3b0e202630b31fd6c75a1cada5f51ade72af1a8bdece1901acc4177c5439171d154b16939c3c166a1f131591ede114822c0a13d5977e112208650f8ac10b0f573e460efcb8350ee284900e1c5c880e18d6390dfea2940c59b7420b5214630af95fcd09b3cc210983309d0968d71d08c862e10851b11006d5f74005fb24fa04c30e4104c02f8104b8eb220466cb7503fa91c403eca6f803e688660297199b027a556c01fecb4801dfe76701b04e8701961ae20134af5300759248
  | 5, 1 => 0x64977603647d425e630b6fa662d09f00615b3f7360540f9e60326beb5f7efce55f3ad3fb5ee9169f5e6b94e85d48c7055c75ed7c5bb134ad5b16f0c25a9e402c5a840c875973aed257f5ea83571d22bc549989de543eedaa53ab1410528f762e501b709c4f8322494e8727eb4e449fbb4ce2e40a4b7cc7494b7cabec47e759ea4731d579472bcb2946e0181d445610ad4425fc86439c83774398c0a843824fd24327af6b429541aa427b0e05427ae05c41d062f641189a0e40de7eb940369cde4022eff83f4dea353ef75f3b3cac76d13c93a8463c7974a13a667c753a14640939d3731639cc696e39629e7d38d552a2382f2f35377a23c737590e6b36a88f9c
  | 5, 2 => 0x92007c7b8e0ff5ca8d272f668d2030b78c5d15d48b745dd788fdfca688c2254e88ba1be8879878cd868f75f784f373cf8489ed63846b82a6832df98f8309ca56824aad4b8162d86e8147d4e5803f16f07ffb73617fbb5cbd7dffd6d87de5a3337ca2ac497b71ebd57ae4ff9d7a4160da7930f7337885932777ca0466772715627674936a74d289aa74d01ed47434b2647420890f739fa22c72733b8c6fe619226f8f446c6e8c52c56e7115d06e6465d66d636ccc6d47e0336c108dab6c05b2476b8b621b69c62e726961b4a56919fbe4683a91a767badbd467a0a82f677079be6756461967432b0366c06777657b57ff6561245a6522ab1c64cf257164b919b6
  | 5, 3 => 0xc75f0775c7110221c4e305a0c2a10049c20a01e5c1c3a5a5bf54eb62bf0963b6bdcdbd62bd5cbcfbbd27b009bcdd4df3bc129714bbdf2337bb37b980bb056704bae82c34ba8c5fb8ba044a38b90c2141b8927780b7d9df3db6ece30db6d2af68b5db1778b5b973c5b583f368b41dbb4ab3f29cc2b249c317b0462bafb00b1461af5608f3ae446e77a9be1c71a8a90826a866dae7a6fe1431a63b7ad6a3a9424ea31cc529a28fc459a2806910a1f0a463a0d03e93a0a8019d9d0888539bec7e869a6163b69a40c49599c089e09988da72991974e6990957ac980215df96168d43953e03ff9523d05a94dc95ac93df81d1937f736f933c6f6b92ad1107924a5f5c
  | 5, 4 => 0xfbc0e648fba6b2a3fba13549fb055787f75bdc30f7090c0ff6356e8ff60fd7b7f5f5a412f5c1af68f54bfdaaf2be359cf2981ef8f1aacd9ff1645f6feffb5c56ef56b8f5ebde477ceb58ec74eaef50d7eaaad834ea309744e9fbba98e92aa66de8cf4a6be70d3173e651a2b2e615087ce3e7dcabe2c25b00e2a8275bdf7c9c70df1de208dee58403deb9f601de492d28ddf07892db088d2ddacf5969daa4a9c1d821097ed7813101d6bdb6bad639fc87d54805c3d41b9596d40644c6d36cab0dd1f08b9fd1c3e61ed1583d4cd06fc0efcf0432f1ceb7ff0dce0cb65ecda5b52ccd2f0a8cccf33334cc9aed48cbb290d6cb37aad1cab95c7eca9f28d9c9a790e9
  | 5, 5 => 0xfdc04de0fd63d53a
  | 6, 0 => 0x2e69ce2e2d7a4ba42d6017ff2c986eab2b8ec59b29ff020229c4b64e29b1c8b229aa82a92973cfa127819b872725fe4726cbd99224665fd32450df3f22f278e520ccc3f61b9f9a8a1b87f9fe1ac62dbd19845393197571e318c696cf188c48b31869743c184f4097183a9025183709d61815f6ca180b7bd417ea053417bcb67917b3bf6f174fed13157048001517936a1511017914b9d9b913d1ffbe13a671bc12e6967e11976e0710eb39670fe011240e84ff120b52e2f00b5214630afb958d09a5345c08748adf07c3c963064650240568907a04bbf4cb0429b46c040f80c703d23f4403c0783b03b5bf6702b4d260025687ad01d0fbc600804d2600759248
  | 6, 1 => 0x55b71e58559afae6558b9056549fd07d548256c05468231b5378856f512dba7d510302ff501b709c4fcf93b74f8322494f80da764e6e90954dd642424d2f26af4d2f17ee4ce2e40a4cda2d654cbff9c04b9682884b360403482a413c47e0cb40477066754768597645f49f6144375dae440a0ef3431d8303415e59f340cbe54640c6c3394057a7ab4024898f3fd2786b3f123fae3e2598643bd9b31c3bbf7f773b81dcb13b0832f03aff7c4b39f23b4439c6ad4239629e7d395b52e93955c9b338dcc86a382f2f353826789037f9aed837b5be7636824f2e364cced13383a1653209991331e5bb5f31c522173142d1e930c663f92f5423f12f0ff4d52ec9477d
  | 6, 2 => 0x754646b97533f10c74e14ff774c71c52747983dd743abcb47420890f72890b7a726ed7d5721e3a5471be67f06f4536996eb5a9a06e8a1b9e6d80e2086d66ae636c71e2096c7176086b4505db6ac496016a509f886a3f452b6a251186695907986950ad0e692d7996691bd7f069129fde68d90d0d688ac3ec67bbd51e672386cb66efac1a66d5817766795c28665eb0ee65876af26538167064cf7c706476d770647402f5642ac01e6317582161e2ae8161bc0a15602d9b225ef32aa95ec575e85d56fffd5d203dc35b68451a5aa854365a8e209159a155e6599688a1596171bd5933722a58cd2d3358902213586494115862d35856feecf056120ec855f7db23
  | 6, 3 => 0x9595c06493b1f77a92fa8c9092e058eb92007c7b91a4f450917273a59130b64c908e91a99070db0e90539c749025f7a98e36e8ae8db0d2218d27fdf38c43bb368c2987918c0f43a28bdb21368bc0ed9189d80328899e4050892a728788e8debb8843c1e1880026be87e8588e867c960d84cfb606842609f783f8eb6e83deb7c983bb0f4a83b18d7c82f5e3bb82e71fd982a68ba2824f385682112b26811fdb768119bafd80f74b8d80e20b8f8092c7077f7038d77f5605327e46d7bb7e36a1b87e0461e37dea2e3e7dc654b37d7b12f77d76d1867d1210237c7d01777c5c37947c2ee8d97bce32f07a9c5efd79ebcb4579d197a0798333d9792d716878859327
  | 6, 4 => 0xc5595988c550e95cc5239aa1c50afd1ac5095a34c4f09bccc34748e8c343bbc5c2edb63dc277e5a1c26a4363c1c3a5a5c1431e09c016c59ebff3b26dbfd7a762bfb12a3dbfac1960bf913fa8bf0963b6bea2dfcabe4f6e8cbd5c83afbc67f6b4bb6cb77fbb106a39b9fb0acfb9d992bab9cec9dbb9853ea7b89e5ffbb821e9d4b75a200eb700379fb6f53a3bb6ac3aecb4d37499b3e76adeb3dc500eb39edd8db3456234b2de07d7b0ba74b7b0a5a4b3b015286bae9c90d0a9f6f27ea9ef2af5a9b9aa98a9a0e0fda8c598eda689632da542467ea52812d9a0dd3c669ffd8ab59dfdb56e9b98809d9a3b12ed99f20fa9990957ac988a5738975c77a597456303
  | 6, 5 => 0xe2c25b00e2a8275be1efed59e1b08f6be147f56be1157af9e0fb83fde0fb4754e0e79b51de66f858de3171c8dd13fb9cdcbb78d1dc9cc4dedbe219bbdb7670e9db671b95d9a75287d965bfa3d9252b6cd8afb585d891550bd88fcaf0d82ae9fbd72b9a76d71166d1d7000c74d6a9c838d63baff3d620cf80d4dd0d0cd477fa28d473ef79d464df12d444f47dd42ac0d8d3713618d3377899d32ee17dd2d6bba7d2040951d19ef66dd0fce35bd0ba5b2bd0a75e7dcfac1132cfaac634cf589f7acec9d765ceac596dce095f35cd7ff2cdcd677582cb5fefc1cb45bc1ccac213c4ca94c509ca74da74c9a790e9c9a42ffbc7e91009c66ec0d4c6123ee7c5fd56d4
  | 6, 6 => 0xff9177f1ff8f2db9fec8b241fead95f5fdf17d95fbf81eaefbc0e648fba6b2a3fa62bf82fa488bddfa140641f9f9d29cf99cd0d2f9715965f955b0d1f904827ff89be87ff75bdc30f7486cc3f6b07824f6644440f5aefc29f231540cf11f8877f0b9b2b7efe94cedefaa781aef3b0eb7eddb176fece08e9dec310020ec09aa0dea9d81b5ea309744e9f04ab8e9e6352ee9b8e673e8939fe4e883b73de86760c5e8395527e823941ae80eac2fe7f1136fe744e0e1e70d3173e6b7be26e652ab42e59b5ebbe59800dae5812b16e56e1000e560516ce55b1352e479f0aae3ee7eb4e3d44b0fe2e3feb3e2d729e9
  | 7, 0 => 0xbe4f6e8cbca28e85aff00714ac3a71beaa8d91b79adf2fac99324fa59661eed3963660d1873043c0869f6fdc826c9fde80816caa7e36a1b87cd87af27c89c1b17b2b9aeb79ebcb4579d197a078d9ffb0783eeb3e7824b799725ca45468c866b268111a2b67e3cb7067d0cec2671b86ab66643a2465381670638b36695f12804e5ea08a5d5d65a04759a155e657f475df56da9a8256baafed5159c67a4dd5ab314a47c5f847cf14f8462234f141189b3a34b409c8300f6a4c27b801ee236d2b7b2352f7d61e286fb21dfa6d7e16ad550e1570480013c367f913c0a56110aca41e0effc4170eb976a60e50dca6066ea6de0322b61c01e5f447007a1d53003c1023
  | 7, 1 => 0xff0cf08cfea4568cfc6186b5f8e75a6af8c743faf7570b67f6b07824f4fec6eaeff69d78ece08e9decb5009bebabc705eb919360eb33ae96e703f20ae1a3ef14dfe6ef12dd1e0fa6da886272d887ca38d6f81230d6daea31d0d27c0ecf589f7acf4fe8d5cdabbf73cb6151a6c5933e73bef1a836
  | 8, 0 => 0xfc6186b5fab4a6aea5e2e6eb6e218275
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8b621b3
  | 4, 0 => 0x8b623d2e4624f3631485622e2548b622e264978a3d2e4973d2e0548562362549762593a48562241b485624536485623f2e4978a3d364978a4436485623621497443605485623f364
  | 4, 1 => 0x853e2e004
  | 5, 0 => 0x6f6236220859b85623d2e5856f624c2e59785622c1c5856f3d36335856f623623585582e1a15597856243365857b62593d59762534f2e595856f593d59785623d2c5856f36221a585623622155856f3d2e055856f624d2e5
  | 5, 1 => 0x9785532e1a5856f653d2e5856f50361a585625036155856f3d2e0956f3d361a085623d36150859785622e26585826f3d2e59d856f3d2e5853d361a1559762564f2c5856f62512e58a856f3d2e56f582e1a08597886256365
  | 5, 2 => 0x623d2e080659795853d2e5978562442e59985623d365856f643d2e59762562c0858583624436585624644365974f36301a5978562552e59785562c1a5856f623b2e59785623c3656f4436080559762532e08585625236155
  | 5, 3 => 0x85806f3d2e5978a562e1a5998556361a58562443606562564f2e005856f622c1c5856f623d2c5857d623d2e585622e1c0056f624d3608585623d2e0058562403d2e5622e1c08065857b622e26595856f2e26556361a15085
  | 5, 4 => 0x97625e532e585562e1a0058785623d2e58575622e1c5856f532e1a58562532e15595857b3d2e5978562542e58575623d2e585625b562c5856f622e265996256360859785623d2e595856f442e5562e1a08065826f3d36085
  | 5, 5 => 0x978544361a597625e562c56f625a440858572623d2e5856f62552e5856f562c1a562562e080058562562c155857562492e5856f5a441a585625a44155857d562e1a58785622e1c5856261562c56f62532e085856f62482e5
  | 5, 6 => 0x85625a3d1559785582e1a58762562e08597856236225856f622e1e59785622e1d58785562e1a578623d36085857b623d2e595856f3d2e58575562e1a585783d361a59785562e1a5853d2e15135976244360856f62562c085
  | 5, 7 => 0x6f3d2e1a085623d2e15085852e1c1a155956f4436085978a625636585623626155853d2e1a15595857c4436597853d361a56f625a3d08595854436155856256363258762562e005978562532c5857f62522e5856f5a3d1a5
  | 5, 8 => 0x8574623d3656f62502e0858570562e1a57b62562e08597623d3a2e5856f522e1a58562522e1556f2e1c1a085622e1c150857856361a08585816244365856f502e1a58562502e15599625e56365857b562e1a56f623626085
  | 5, 9 => 0x95853d3615585622e262458581624c2e56f625e562c58562443615597624f472e5976a6244365625e562e00585625636075856f62492e595856f36225857462361c58562562e0d5857f62562e59785623c2e56f62522e085
  | 5, 10 => 0x6f624d2e08585623d360f5856f622e1d5857456361a58562572e00585623d360d5856f4d2e1a585624d2e155896f562e1a57b623d36085857c62562e597856244355562e1a150856f62443608597625e44365857b3d361a5
  | 5, 11 => 0x978562532e5857e62502e5826f3d2e0858562562f005624f36300058562562c00585826f3626585823d2e155856f62532c5857d62532e58562562e0b5856f624b2e5746256360858562532e00585826f5a3d56f3d2e08055
  | 5, 12 => 0x6256360f0858a856f44365857b62595656f62593d085856f623c2e5978562562c59785625a4458556361a0f5856f593d1a58562593d1559762562e04585716f3d2e5856f62261b586856256365856f44360559785623d355
  | 5, 13 => 0x95856f5a4459b85623d365856f6c3d2e597624f3d2e5856244360c5978556351a57c62563608585622e1c0658562563631599856250365857e62562e5857c56361a585623d2e06585623d2e245857462482e59b8562562e5
  | 5, 14 => 0x978562502e592856f625a597623d2e085978553361a597852e1c1a5978a62562e5856f2e261a585622e261559785623626597853d2e1a585562e1a06562443608065979585443658a856f3d3659762562e0559785625a3d5
  | 5, 15 => 0x95856f5a3d591856f625a58574622e1c56f624e360858574623d2e58562562e005856f623d1b5856f62532e585826f593d597564f2e1a5978562522e597622e1c08585624436005856f6d3d2e56f622e260859585783d365
  | 5, 16 => 0x7b623d2e085856f3d2e015956f3d2e085878562443656f62442e08597562e1a085856f3d2e135857b3d2e1a595856f3626595853d2e1559c856244365857c62442e58562562e0a5856f442e1a58562442e15597856244365
  | 5, 17 => 0x62563632085978a56361a5978a6b563659785823d2e59d97853d2e57462562e085856f622e205856f622e2258581622e1c58556372e1a58574562e1a585623d2e0d58581623d2e585623d36005856f622e1f59785624d2e5
  | 5, 18 => 0x988562562e5856f6259265857b624d2e5857a623d2e5978562593d5856f62522e58581562e1a597625e2e1c58556361a0056f623d2e08597625e3d2e5856f53361a595857b3d365856f3d2e1a585623d2e15585826f2e265
  | 5, 19 => 0x6f562e1a08562562e15085856f62412e5975e562e1a585562e1a1557c62443608585827b3d2e56f44361a085624436150858562562e105856f62593a5857c44361a5978562562d58544361a155625636080758562562e115
  | 5, 20 => 0x978562361d5856f62422e5
  | 6, 0 => 0x85826f3d362e66f62563628086956f625e562e685816b625636685776f625636696856f62361c6856f5636281a6856256362815692856f62563669785625336306856f624f3d2e60085746256365956f6b5636086856f6256522e6856f625d5636600856f624d2e5
  | 6, 1 => 0x856f62593d5976b625e5636685826f62562e69d856f62562e6856f623d2e086857c6b6256366856256361a156856b6256361568a856f62562e6998f856256366856f62472e286856f626156366856f625636336856f62562e0560085826f3d2e5856f6e6244366
  | 6, 2 => 0x97908562562e6856f6236291c685716f562e1a697856256472e685826f624d2e6856f6562562e6856f623d3629600856256360f5856f564f2e1a68562564f2e156856f62562e0966f6256361a086856f62564d2e66f6b625636086856f622e1c0868578625636086
  | 6, 3 => 0x856f623d2e2a6856f5636291a6856256362915697958562562e6625636300806697856f622e1c6856f562e1a08697857962562e68562562e150860097856256355856f66625636697856f623d2e6856f6462562e600857c6256365978568625636685826f563d2e6
  | 6, 4 => 0x8562562e15126009785623d2e5856f623d2e2b6008562562e065856f62362e2669785623d362e6856256362e06685625636300069785625b562e6856f625a3d2e66f62563629086856f622e2a1c6856f625636036856f6259563d6856f6260562e6976f62564f2e6
  | 6, 5 => 0x826f62563608685806f62562e6976f62562e086009762564f2e5857b6f623d2e69762564f362e697856f562e1a6978562562e1560097856253365009785622e1c5856f622e2b1c68a856f56361a68a856f6b5636600856f622e265978562362e1c697856261562e6
  | 6, 6 => 0x856f62442e5009785562e1a5856f562e2b1a68562562e2b156856f6b62341c6978556362e1a685746f62562e6878562563630695856f62522e66f62562e2a086856f623d2e286856f625e2e1c68578625e56366856f562e2a1a6856f625e3d2e600856f624e365
  | 6, 7 => 0x856f623d2e1a68562562e15136856f6b623d2e692856f6244366856f3d36301a685623d36301569795856b56366009762562e085856f62562e26600857b623d2e5978562563d2e60095856f3d2e5976256362e086857b623d362e695856f3d362e6856f6362562e6
  | 6, 8 => 0x856b6256341568c856f625636685816f62562e6856f562e281a68562562e2815695856f62562e69785625636286856f625b4436600857462562e56f623d3630086856f622e1c1a6856f6b622e1c685786256361a6856f625d562e6856f5e562e1a685625e562e156
  | 6, 9 => 0x856f62562e17691856f62562e68562562e15146856f6261562e6857c6b624436600856f623d2e5856f6256442e685846f62361c6856b624436156857c6f6244366856f62443615688856f62563666f6b62563408690856f623d3666f62562e28086857d6b6256366
  | 6, 10 => 0x976f625e562e600858162562e5008562563600585816256362e68562562e1a156856f6b562e1a6856b62562e15697856256361a68f856f623d36697856b6256366855636301a15685796f623d3666f6b62443608600856f6253365857b62563d2e695856f563d2e6
  | 6, 11 => 0x8578625c5636600857c624436590856f56361a69085625636156856f6b623622600856f44361a50085624436155856f4f36301a685624f3630156856f622e291c66f62562e08046856f623d2e2966f62562e1a0866f6b62562e0866f5636301a0866256363015086
  | 6, 12 => 0x8f856f56361a68f8562563615685796f56361a60097625e562e5856f562e1a18685826f3d36306856b623d36156856f6e622e1c685786e625636697625e56362e6846f62563608600856f562e1a5008562562e155856f6e623d2e691856f623d366006f624436085
  | 6, 13 => 0x6f6b62361c086978562562e00685736f62562e697856256362966f625636080268f6f625636086796f62563608685826f622e1c6857b6b625636697856f62532e66f6b623d360869585625636156856f6b361c1a6856b62361c15685826f623d2e6006f62562e085
  | 6, 14 => 0x85623d36155856f5636331a6856f5644361a68562564436156856f62361c1669a978562562e68582625b562e6976f624f363066f62562e2908697856f62562c6856f5638361a600856f582e1a5856f58362e1a600856f6236225856f562e291a68562562e29156
  | 6, 15 => 0x6f6b56361a08600856f625236585826f562e1a6858262562e15600978562532e58d856f625636600856f6250365856b56361a156006f623d360858a856f562e1a697856253362e66f62564436086856f6e562e1a68562562e150e66f62562e0805600856f3d361a5
  | 6, 16 => 0x856256363006697856256532e66f62562e08066856f624436086006f56361a0850062563615085008556361a1556f6256361608685716f62562e6856256361615695856f56362960097624f3630500978562562c5978562562e2a697856256362c6826f62562e086
  | 6, 17 => 0x94856f62562e60099856256365856f562e1a19690856f623d2e60085826f3d365857d6f62562e6856f6c62562e68c856f62562e6856f625c5636697856b6256346856f62562e006856f62473d2e6978562562e2868f6f625e5636600856f624d3659785623d36306
  | 6, 18 => 0x85786f623d36697856b62562e685796f623d2e600856f62532e597855636301a697856f62562e6856f6253362e68a856f6256366856f62562e1268e856f62562e697856b6244366856f623d2e2660062562e0806590856f622e1c697856f62443666256362e08066
  | 6, 19 => 0x856f56472e1a695856f622e1c6958578625636600856f625a44585716f56361a600857d62562e5856f623d3a2e6857d6256362e6976256363008695856f623d2e685796f622e1c6008562562e00595856f3d36306856256362e00685756f62562e6978562562e1a6
  | 6, 20 => 0x8568625636156856f624f472e68578766256366856f6a6244366856f6b625a3d690856f562e1a6908562562e156856f625b2e1c68578625b563668579625b562e600978562443656f6256472e086856f625b3d2e6856f623d2e27600856f62562c5856f6d62562e6
  | 6, 21 => 0x87856256362e685786f56361a685796f562e1a6857962562e156978f856256366856f6b62362666f68625636086856f625e4436697856b623d366856f623d2e15600857562562e5008578623d36597856f623d36691856f623d2e6906f62562e08600978562562e5
  | 6, 22 => 0x856f625a3d366976b62564f366978562562e2966f62562e08026786f625636086856f626056366796f62562e086856f62562e13695856f562e1a6958562562e15695856f6b562e6856f6256532e6857b6f62562e600878562562e597856b62361c6856f622e1c156
  | 6, 23 => 0x856f3d2e1a50085623d2e155856f696244366009785623d3659785625644366856f3d362e1a60095856f4436585623d362e1566f625b562e086856f56382e1a6858162563630600856f625a3d5856f62564a2e6856f5b562e1a6856f62562e016956f62562e086
  | 6, 24 => 0x856f62502e500857b62562e5006f623d2e08597856b56361a6856f562e1a15600856f2e1c1a5857b6256362e60085622e1c15500857856361a56f623d362e08697856f56361a6856f562e1a176856f362e1c1a68562362e1c15600856f62362659785626156366
  | 6, 25 => 0x97625e5636306978562562e2c6856f62562e1a695856f6b361c68f856f62503666f62562e1508600856f62522e5857b6b623d366006f622e1c0850078625636085857b6f623d366856f6252362e697858262562e66f62362e1c0868d856f62562e69d978562562e6
  | 6, 26 => 0x6256362e1508600857b623d365856f62582e1a6856f625f563660095856f3d36595856f56443660085562e1a155856f623d392e600856f624436500978556361a58556362e1a156856f562e1a166978562563616695856f562e296856f62562e046856f676256366
  | 6, 27 => 0x856f6256502e693856f62562e6856f624d362e66f62563d2e08695856b5636156906f625e562e6006f562e1a0850062562e15085856f563d2e1a68562563d2e1566f56362e1a086
  | 7, 0 => 0x8562563615500856f625636166856f62563630087856f6b62563d3670085826f62562e685826f6256362e700856f6b56361a600856f6e62562e6856f6e6256362e70000856f623d36500856f62564436600856f62562e2960095856f625636600856f6b62361c6008f856f62563660085796f6256366
  | 7, 1 => 0x856f625636301a7856f625b56362e70095856f62562e695856f6256362e70085786f62563660085796f62562e600856f6862563660090856f62562e6856f625e563630700856f6256472e6856f625647362e7009785625636306856f6b62564f36797856f62563630700006f6256360850000856f56361a5
  | 7, 2 => 0x856f62563d362e70000856f562e1a500008562562e15500009785625636500856f56362e1a600856256362e156856f6b625e5636700856f62562e1560000856f622e1c50000857862563650097856f6256366856f6256362e15700856f62362e1c60000856f623d2e500856f623d362e600856f625b562e6
  | 7, 3 => 0x97856f62562e697856f6256362e700856f62563629600856f62562e086856f6256362e08700856f62564f2e6856f62564f362e700856f6256361a600856f6b625636685826f62563630700856f625636286856f6e6256363070095856f6b5636600006f62562e08500856f62563d2e6006f6256362e086
  | 7, 4 => 0x856f6256362e1a700856f6b6244366856f6b62564736700856f6b625634600856f62562e286856f6256363015700856f625e562e600856f623d36306856f625e56362e7856f625b56363070000978562562e500856f62562e2b60097856256362e695856f62563630700856f62562e2a60085826f6256366
  | 7, 5 => 0x856f6b623d366856f6b6256443670000856f62562e5856f6b625b563670085846f62563660090856f62563660000856f624436500856f624f36306006f6256363008600856f62562e1a600856f6b62562e600856f5636301a6008562563630156
  | 8, 0 => 0x856f62562e5856f6256362e600856f6256365856f625636306
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x77000000770000550000005500003f0000003f00003700000037000033000000ff00000f000000ff00000f0000000f00000000ff00ff00000000ff008800000000ff000000000000f000f000000000cc00cc0000000077007700000000550055000000000f000f000000000000ff
  | 1 => 0x33003300770077330033003f003f330033003300ff33003300330033150015001500150f000f000f000f0f000f000000000f0000000f00000c000c000c000c050005000500050000ff000000ff0000ff000000000000f0000000f00000cc000000cc0000af000000af0000aa000000ff
  | 2 => 0x550055005500ff55005500550055550055005500505500550055000055005500000000550000005500005000500050005044004400440044400040004000403f003f003f003f3f003f003f00003f0000003f00003a003a003a003a370037003700373700370037000033003f0033003f
  | 3 => 0xc000c000c000ffc000c000c000f0c000c000c000c0c000c000c00000c000c000800080c000c000000000c0000000c00000af00af00af00afaf000000af0000aa00aa00aa00aaaa00aa00aa0000a000a000a000a08f008f008f008f88008800ff0088880088008800ff88008800880088
  | 4 => 0xcc00cc00000000cc00c800cc00c8cc00c000cc00c0cc00c000cc0000cc00c000c000c0cc008800cc0088cc004400cc0000cc004000cc0040cc000000cc0000c800ff00c800ffc800c800c800ffc800c800c800c8c800c800c80000c400c400c000c0c400c000c400c0c000ff00c000ff
  | 5 => 0xf000f000800080f000f000000000f000a000f000a0f0008000f00080f0000000f00000ea00ea00ea00ead500d500d500d5cf00cf00cf00cfcc00cc00cc00ffcc00cc00cc00cccc00cc00cc00c0cc00cc00cc0088cc00cc00cc0000cc00cc00c000c0cc00cc00c00000cc00cc00880088
  | 6 => 0xff000000ff0000ff000000000000fc00fc00f000f0fc00f000fc00f0fa00fa00fa00fafa00fa00000000fa000000fa0000f800f800f800f8f800f800880088f8008800f80088f500f500f000f0f500f000f500f0f400f400f400f4f000f000f000f0f000f000f00000f000f000a000a0
  | 7 => 0xff00cc00ff00c0ff00cc00ff0088ff00cc00ff0000ff00c800ff00c8ff00c000ff00c0ff00c000ff0000ff00aa00ff00aaff008800ff0088ff008800880088ff008800000000ff005500ff0000ff005000ff0050ff004400ff0044ff004000ff0040ff000f00ff000fff000f00ff0000
  | 8 => 0xff00ff00880088ff00ff00550000ff00ff00500050ff00ff00440044ff00ff003f0000ff00ff000f000fff00ff000f0000ff00ff00050005ff00ff000000ffff00ff00000077ff00ff00000000ff00fa00ff00faff00fa00ff0000ff00f000ff00f0ff00f000ff0000ff00f000f000f0
  | 9 => 0xff00ff00ff00f0ff00ff00ff00c8ff00ff00ff00c0ff00ff00ff00aaff00ff00ff0088ff00ff00ff0050ff00ff00ff0000ff00ff00fa00faff00ff00f000f0ff00ff00f00000ff00ff00cc0000ff00ff00c800c8ff00ff00c000c0ff00ff00aa00aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3deb0a2808c401c9aab507d1e7a3530c3ceb0828084400c1aab50591e6a343043d6b022808c401c8aa9507d165a2530c3d6b022808c401c8aa9507d165a2530c3dea4e20c8a4094baea506d0e7c1550c3dcb4e08c8e409cb86b403d1e7e35608280b000808440080021401112422420097d4eed5d6ab6b4bd4ea5acadbddb41a8214e4d5d62b6a02544a580a185ca4128214a0d5160b6200504a580a181ca01215d06ec4d4ab0b4bd4aa12c0d3d5b4080080ec55d4234a0354224008925d240297d4aa9112896149c0ea5acacb89b01a96d4a89112096041c0ea588aca89a01282048011020060000040480a0808001215c04e00c0a0094b84a002c0c3c11408
  | 1 => 0xfffebab13a9de56debeffedeef89f97eff7e92b12a9ce56cabcdfede6d88d97efffe5ea0eabcad6fafedbed6efc1dd7cff7e12a02a9ca56cabcdbed66d80d97cfe7f91bb2b5cf4f4abddfdbf6caacbf7ea0f911b0b44f0940354c93f2c2a42b3680b110a0944909403148135242242a1c20491130300f0140140c82e080800b30001811b0140509000104129002a0283ea0f911b0b44f0940354c93f2c2a42b33deb4e28c8e409cbaeb507d1e7e3570c282b0028084400802a1505112422430415e04e20c0a0094baca106c0c3c1150c00814c08c06008830430010182630600290b4608c8e4098a061403512562560815c04e00c0a0094b84a002c0c3c11408
  | 2 => 0xffffffbbfbfdfdffefffffffefebfffffeffb9bb3b5df4f5ebfffdbfeeabebf7feffb9bb3b5df4f5ebfffdbfeeabebf7ea3fb1bb3b5df4b46b5ffd3f2c2aebf7682b112a295494b42b15a53524224be5c214b1933319f434414af82e0808a8f314f028a030190461e8ab3480c281a9440081a91b1141509140324129822b228300802800100100014022000082012000ff7f93bb2bdcf5fcabddffff6daadbffea3f91bb2b5cf4b42b5dfd3f2c2acbf7c21491932318f4340148f82e080888f3157002a020980568a88936c04180994cff7f93bb2bdcf5fcabddffff6daadbffea3f91bb2b5cf4b42b5dfd3f2c2acbf7ff7f12a82adca5ecabddbfd76da2db7c
  | 3 => 0x15c06e44d4a30b4bd4a202c0d3d5340815c06e44d4a30b4bd4a202c0d3d5340800806c44d4230a0354220000925524000000204414030200500200001014200000004444c4220a0214000000105404000000000000000000000000000000000000002044140302005002000010142000eb0fd75fcfe6fb9e1754cb7f3d7e56bbc20491570702f2141140c82e181c00b301004644c4a20b0a14000240115414080000004404020200100000001014000001004644c4a20b0a1400024011541408ea0fd55fcf66fa961754c93f3c7e46b38214e4d5d62b6a02544a580a185ca41215c04e44c4a20b4b94a002c0d3d5140800004444c4220a021400000010540400
  | 4 => 0x1010a0140109000100121002202810080ed57d5235a1354224028925d24830080ed57d5235a1354224028925d24830000a1571503521050024028101c208300806d46d5231a1354220020925524810000e557d5235a1254024028105c24830001a15f1543529050124129103e22830080a9571503521150224028921d20830000a1571503521050024028101c20833deb6e6cdce70bcbfeb707d1f7f7770c15c06e44d4a30b4bd4a202c0d3d5340800806c44d4230a0354220000925524000000204414030200500200001014200000816d4ed5631a9354320121927726810080ed57d5235a1354224028925d24833deb6e6cdce70bcbfeb707d1f7f7770c
  | 5 => 0x204464e4320e223c01240010540d4400200020201004202801240000000944011066c4f4bb0f2a540a32401154bc48001064c4f43b0e22540a30001054ac40001020c4341b0620500a30001014a84001806e44d4a30b0b5422024093553408fefffdffff7ffef7fffffdbffeffeff7ea8ffd5fdf67fa975776c93fbe7f66b315c1ef5fd5e35bdbd4b243e9d3ff368b0081ed5fd5635a9354324129927f26830081ed5fd5635a9354324129927f26830001e55fd5635a9254124129107e26830001a15f1543529050124129103e228300816d4ed5631a9354320121927726810001214e1543129050120121103622810001454ec5621a921410012110760681
  | 6 => 0xc214b1d7371bf634514af82e181ca8f340001102211094340100a024000008e115f16feef5fb1ffbfcbb37e1d3f7bfcd15f0eff7f5bb5f7bfcab76e8d3ddbdcf15f06ee4f4bb0f6bfcab36c0d3d5bd4c00200020201004202801240000000944001020c4341b0620500a30001014a84015f06ee4f4bb0f6bfcab36c0d3d5bd4c00204464e4320e223c01240010540d44001064c4f43b0e22540a30001054ac407dfb7feefdff9fffffbfb7f5f7f7ffedd7f4fff7f7bbff7ffdebfeeedbddbdff15f1effff5fb5ffbfcbb77e9d3ffbfcf15f06ee4f4bb0f6bfcab36c0d3d5bd4c003020e4341b0620780b34001014a94401204664e4b20f2a3c01264011541d4c
  | 7 => 0xc295fddff77bfeb7557af92f9a7faef3c215f5dff77bfeb6555af92f187eaef3c215b1df375bf6b4515af92f183eaaf3c294fdd7f73bfe37556af82e9a5dacf3c294fdd7f73bfe37556af82e9a5dacf3c214b1d7371bf634514af82e181ca8f3c314f7d7f7bbff3e554afa6e195cbcfbc214f5d7f73bfe36554af82e185cacf340005546e5329e361500a02410540ce140001102211094340100a024000008e1ea3fb1ff3f5ff6b47b5ffd3f3c3eebf7d6f4b9f7371bf675f9ebfcaeda9da9f7c295b9df375bf6b5517af92f9a3faaf3c294b9d7371bf635516af82e9a1da8f3ea1fb1df3f5ff6b4535ef93f3c3eeaf3ea1fb1df3f5ff6b4535ef93f3c3eeaf3
  | 8 => 0x682b556eed769eb63f15a53534764fe5ea3fb1bb3b5df4b46b5ffd3f2c2aebf77cfb39aa395d94f5ebbfb5b5e6a3ebe568abb93b3955d4b56b37e53da62b6be7ea3f91bb2b5cf4b42b5dfd3f2c2acbf7ea2f913b2b54f4b42b55ed3f2c2a4bf7ea2f913b2b54f4b42b55ed3f2c2a4bf7ea2f913b2b54f4b42b55ed3f2c2a4bf77deb5f2ae9f49dffafb5a7f5e7e35fed7deb1b2a29d495fdabb5a7f5e7a35bed682b112a295494b42b15a53524224be5d7f4fff7f7bbff7ffdebfeeedbddbdffc234b1f7371bf634794bfc2e181ca9f7d7f4fff7f7bbff7ffdebfeeedbddbdffc234b1f7371bf634794bfc2e181ca9f755f07fe6f5bb9f7ffdabb6e4d3d5bded
  | 9 => 0xffffffffffffffffffffffffffffffffeabffdffff7ffeb77f7ffd3fbe7feff7eabffdffff7ffeb77f7ffd3fbe7feff7eb3ff7ffffffffbe7f5fff7f3d7effffea3ff5ffff7ffeb67f5ffd3f3c7eeff7feffb9ff3f5ff6f5fbfffdbffebfebf7ea3fb1ff3f5ff6b47b5ffd3f3c3eebf77dfb7feefdff9fffffbfb7f5f7f7ffed7dfb7feefdff9fffffbfb7f5f7f7ffed683b31ee3d5f96b47b1fb5353436ebe5682bb17f3d57d6b47b17e53d343e6be768ab7d6efd779eb77f37a535b6776fe568ab7d6efd779eb77f37a535b6776fe5692b576eedf69fbe3f15a77535765fed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7fb89aa4b4e0a20400804fa9530400003fb810243020800400004ea9020400007ff88bc4e4cba20000900fea510000007fb88a84a4c0a20000800fa8510000007ff88ac4e4c9a20000800fe8510000007ff80bc4e0cba00000100fea400000007ff80bc4e0cba00000100fea400000007ffd6a4d695dc0c008001ff8801a000000456049491d40c008001050801a000000056009091440c008001010801a000000002000080040800800001080080000254040456019804000001268000200007fbd2a0c2944c08008000fb8801800003fb800042000800000000ea8000000007ffd4a4d615d804000001fe8001200007ff80a446049800000000fe80000
  | 1 => 0x4067fbfaa9cadc4f2890a862fb8d93804067fffeaddedddf2c90a863ff8d93a04067fffaadcedcdf2890a862ff8d93804065abfaa988dc472890a862d90d93800003fb800042000800000000ea800000a007fff4bdfe1dfa040c1123fea40b20a000002019280822000c112200240a00a000007401b01140040c102300000b20a0025404147601b8040c110126a008200003fb800042000800000000ea8000010087ff89be4f6ebaa1400d0cfeb57041008000091a096a22a1400d0c003570410080000902016200a1400c0c0011704100825401164722b88140050c26b060410087ff88bc4e6cbaa1000d08fea550010087ff88bc4e6cbaa1000d08fea5500
  | 2 => 0xa0407ff81e647069812414094fe92245a0403fb814243020812414094ea92245a0400000142010200124140940012245a0400000142010200124140940012245a0400000142010200124140940012245a0400000040000000120140900002041a0400000142010200124140940012245a0402500142430208124140942292245a04000001420102001241409400122450e067fffebdfeddff2c9cb963ffad9ba0e060007e19b8d9672c9cb963012d9ba0e060007601b091450c9cb06301088ba0e064047ebdbcddf72c9cb963152d9ba04067fbfaa9cadc4f2890a862fb8d93804060007a0988d8472890a862010d93804067fffabdcedcff2890a962ffad938
  | 3 => 0xf1f9fff81e6472698d363469cfed2645f1f98000142012200d363469c0052645f1f98000142012200d363469c0052645f1f98000142012200d363469c0052645f1f98000142012200d363469c0052645f1f98000142012200d363469c0052645e1f180000400000005223429000420415fbfffffebdfefdffedbebf6bffeddba4fb78007601b091454cbeb26301488ba5fbfc047ebdbcfdf7edbebf6b156ddba5fbf8007e19b8f967edbebf6b016ddba55bf8000a0000e005e9b2ae480149d085bb9ffff4bdfe3dfac52e172bfee44b25bb98045614b4b1f4cd2e9709056849a5bb9fff84b47625b8c52e1709fee04825bb980404143421b0c52e17090460482
  | 4 => 0xfbf98000152212220d36f579c00726c5fbf980405563523b0d76f579d04726c7fbf98000542312300d76f569d00526c7fbf98000542312300d76f569d00526c7fbf98000142212200d36f569c00526c5fbf980404543421b0d72f579904624c3ebf18000542310300566f529500522c7ebf18000542310300566f529500522c7ebf18000440300100562f529100420c3fbf9fff8dfe7f6fbaf76f5f9dfef77c7fbf9fff85f67727b8d76f579dfef26c7fbf980405563523b0d76f579d04726c7fbf98000552312320d76f579d00726c7f1f98000142012200d363469c0052645f1f98000142012200d363469c0052645f1f9fff89fe4f6ebaf3634f9cfef7745
  | 5 => 0xf5ff8000942016201f3f36edc0053f45f5ff8000942016201f3f36edc0053f45f5ff8000a4000e005fbb3eed8014bd49f5ff800024000a005dbb3e6d8014ac49e5f780002400080055ab3e2d0014a849ffffc047fffbdfff7ffffffff157fffff1f9bfb8142432208d363469cead2645fbf9ffff5ffff3ffad76f57bffef66f7fbf9fff85f67727b8d76f579dfef26c7fbf9a5405567723b8d76f579d26f26c7fbf98000552312320d76f579d00726c7fbf980405563523b0d76f579d04726c7fbf98000552312320d76f579d00726c7fbf98000152212220d36f579c00726c5fbf98000152212220d36f579c00726c5fbf980405563523b0d76f579d04726c7
  | 6 => 0xeff78007641b091455ebff2f3014a8fbeff7800204120000152bf72f200428e1ffff8000b5221e225fbffffdc017bfcdffff8000f4231e305fffffedd015bfcfffffc047fffbdfff7ffffffff157ffffffff800295b296a23f3ff7ffe0077fe5eff78007641b091455ebff2f3014a8fbffff8040f5635e3b5ffffffdd057bfcfffff8040d563563b1f7ff7fdd0473fc7ffff804065434a1b5dfbff7d9056accbf5ff8000b4201e205fbf3eedc015bf4df5ff8000b4201e205fbf3eedc015bf4df5ffa500b4243e20dfbf3eedc23dbf4df5ff8000b4201e205fbf3eedc015bf4df5ff8000b4201e205fbf3eedc015bf4df5ff8000b4201e205fbf3eedc015bf4d
  | 7 => 0xffff8007753b1b365dffff7ff017aeffffff8047757b5b3f5dffff7ff057aeffffff8007753b1b365dffff7ff017aeffffff8047757b5b3f5dffff7ff057aeffffff8007743b1b345dffff6ff015aeffffff8007743b1b345dffff6ff015aeffffffc047efdbcfdf7ffbffffb156fdfbffff8047655b4b1f5dfbff7fb056acfbffff80424553421b1d7bf77fb0462ce3ffff8002051202021d3bf77fa0062ce1eff78007743b193455efff2f7015aaffeff78007743b193455efff2f7015aaffeff7a507743f3934d5efff2f723daaffeff78007743b193455efff2f7015aaffeff7ffff6fdfe9dff5ebff3f3ffee8fbeff78007659b899675ebff3f3016e8fb
  | 8 => 0xffff8042d5f3d6bb3f7ff7fff0477fe7ffff800295b296a23f3ff7ffe0077fe5ffff800295b296a23f3ff7ffe0077fe5ffffa50295b6b6a2bf3ff7ffe22f7fe5ffff8007f5bb9fb67ffffffff017ffffffffffffdffff7ffbf7ff7ffffef7ff7ffff8007d5bb97b63f7ff7fff0077ff7ffffbfba95b6b6a2bf3ff7ffeeaf7fe5fffffffa9ff6f6ebbf3ff7ffefef7fe5ffffffba9fb6b6e2bf3ff7ffefaf7fe5ffff800295b296a23f3ff7ffe0077fe5ffffc047fffbdfff7ffffffff157ffffffff8007f5bb9fb67ffffffff017ffffffff8007f43b1f345fffffeff015bfffffff8007f43b1f345fffffeff015bfffffff8002b4321e205fbfffefe015bfed
  | 9 => 0xffff8007f5bb9fb67ffffffff017ffffffff8047f5fbdfbf7ffffffff057ffffffff8007f5bb9fb67ffffffff017ffffffffc047fffbdfff7ffffffff157ffffffff8047f5fbdfbf7ffffffff057ffffffff8007f5bb9fb67ffffffff017ffffffff8007f5bb9fb67ffffffff017ffffffffc047fffbdfff7ffffffff157ffffffff8002b5b29ea27fbfffffe017ffedffff8002b5b29ea27fbfffffe017ffedffff8002d5b396b23f7ff7fff0077fe7ffff8042d5f3d6bb3f7ff7fff0477fe7ffff800295b296a23f3ff7ffe0077fe5ffffc047fffbdfff7ffffffff157ffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2082800000104000000004210000000210600000010828000000840c00000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x608000000028420000001420c000000a105000000508180000028400000001220a0000009103000000308400000018418000000c20a0000006103000000308000000014414000000a2060000004108
  | 2 => 0x248818000012440000000902100000048107000002408300000120414000002420a0000011105000000708400000038418000001c20a000000e103000000708000000034414000001a206000000c108
  | 3 => 0x6808280000244414000012020a000008d105000004688180000234408000011a200000008c105000002888280000140414000009a20a000004d103000002608400000130418000009820a0000049105
  | 4 => 0xc4690180006048814000301c40a00018092030000c029018000600880c000289a40600008d120500004469018000212480c000109040a000081220500004071028000202480c000100c40a00000d1105
  | 5 => 0x20469018000e120814000701440600038092030001c031018000e01480c000700440600028d120500014241028000a048814000501c40a000280620500014031018000a01480c000500440a0002802203
  | 6 => 0xa84890280054234814002a02240a0015009205000a20610180049010800000b1a240a00058482050002a241028001223480c000909040a000480e20500024049018001201480c00088924060004448206
  | 7 => 0x1a809102800d124081400688a040a0034448205001a209102800d102480c006880c40a002500620500122241028009101080c004800440600234482050011a061000008d01480c002a81440a00150d1205
  | 8 => 0x2280111a606004540e205001aa48102800d5140814006a89040a0035404205
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 158 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 158 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 158 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 158 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 158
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
  | 4 => 6
  | 5 => 349
  | 6 => 852
  | 7 => 108
  | 8 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdbdb8d6fdaadbce895533d917eee3bff761dc0e220ac0fe2
  | 5, 0 => 0x3448ccb6324385843119d90330ef6fa130b24ab730a02f422ffdf6432fe3c29e2f9e4c522ecea60b2dece2dc2c8b2a8c2c6774442c4d409f2ac9351b297cd39727b801ee2781370e277a1090276703692738faf526fc732d236d2b7b2352f7d622afcb1522019fab21bbfc2e21a5aa531fa106331e53e9e01c860e171bded5cc19677958186be3ed17e6c56f17b3bf6f17411bbd16b80ff51674826215f2d63e159586a21587127d13c2fe0b134bff7e13478ea811bbf1dd113c3c0a10f1d9f410d7a64f0eb976a60d7ed7690d33c9420c8ccfdc0bf0b62c08f2517d07e756c405f74db2049850f80321a01802f50f0802b4d26002a982df020fd4830121a44f
  | 5, 1 => 0x64698c6a63ea70216385aa6e63502a11633c47d26213d7b661f99e2161803a10606e43435e8877ba5e7d3c4d5d420ed95983992a5933722a57a76970579949ae570148f456d37724568cdf10567e5ba755b2dbff556879e954a3220852f4745752d1fe5e52808eed51590844512dba7d511da3765046cf864fad15044dd7179e4d2f17ee4a8bdf9a47dc8950473484a646c5b6cf4689e88945df3b1e43a731164391b2dd438e760243777f38429ad51c41b8a7964054e6b94037863d3fd2786b3ebac7463d9fa70b3d60e2073becafca3b81dcb13b0832f03a8fdbde3a2169da37f9aed837d171e23791560036e76c8e36b8899e36110fad36050f2a35ba7429
  | 5, 2 => 0x8eb9b3578e6b82e38d906d368d553dc98d3cef8e8c43bb368c2987918ac76c808a7c3a0e8a4af6148a20ac7089c72ea087ca8d5e87861ad78771d8c8867c960d8662626886085fbf856aca78854d45d58450b99f843bdc29842609f78262570381d44879816ea70a81029137803bf47f7fa22fb67f1f56d87e36a1b87d87a4fc7d7b12f77cee0b437bcd5c0f7b4546547ad99d827a7e439179ebcb4579d197a078d9ffb078d7616478395f4378244a1d76d4591e756cf79b7533f10c74749638743abcb46f0ae87d6eee731e6e71fc026dbfbb876d8aa7cc6c7176086b4505db6a0ae7516973cb1f688ac3ec68111a2b67e3cb7066de1d3166a9103f65381670
  | 5, 3 => 0xbf4f5e2ebf3f8d3bbe626b3abe5629d6be3bf631bddf2b49bdc4f7a4bd56f7b4ba995471b9cec9dbb79dbcbeb700379fb669ae52b4d37499b47ac003b32fd6a5b273b1b3b1d31146b13e83a9b0edd6c1b0de55a6ad6e072eac88cca9abfbb5a2ab820be1ab48eaa4a9f6f27ea74bece0a74a4815a5e2e6eba542467ea52812d9a4e4e338a4a930dda486b7bda0dd3c669fb6cec59f73afc69f2feee39f14e0219ab52a8c9aad9b8d99f20fa999eda892997cbc8c98fe871298d8192b981ac08c97e4f93e974a85109523631794da4caa93b1f77a9373ac5593679564917273a590d03caf90c64117908e91a99015f3498fd302e88f783d318f1cbef18f028b4c
  | 5, 4 => 0xe9e6352ee9d6ded5e9d646efe9a4502ee953d8a1e8ff4a37e878bf71e7f1136fe744e0e1e5fad4d7e59b5ebbe5812b16e5385321e4899326e395c43fe3800fcde2e3feb3e1b08f6be1a41161e193d250e17b0f0ee0fb83fde0da6ea1dff9ce9edd13fb9cdbe96a42dbbedeccdb9230abd9fdf6b1d8184798d796431ed6f49951d620cf80d56da026d4e3655bd418bd14d406fb6cd3ce568bd2c87f29cf589f7ace1d47facdc758dfcc26b9cccbfb9b44cbe3c6a9cb82ffe1caefe4e1caaaceccc95d8894c8341b8bc7f755c8c7be11c7c7b1d5c2c61d93d2c6123ee7c6076e4dc53d5868c50afd1ac4f09bccc22a01bcc0708f38bff5e298bfeb7f49bf534697
  | 5, 5 => 0xff6401ecff24d1c4fe1aea14fd2c7446fc6186b5fc196ce4fb948203fabfc7acfaaf1ab3f99cd0d2f904827ff6b07824f6644440f61286e4f5f24f90f4fe277ff33ddc4bf1fedac8f1c7b071f1ad7cccf0d13a31f070af73eebd0491eead5db2ee46910bed1a20deec1baca2eb3a07ccea5fdeef
  | 6, 0 => 0x12c3ee3b12c3d84512bc9db91249c6e811cc405511a9815111927a61112ba98110aca41e10a4e7011085cab810710c50106642801040c136101e66530ffabc5e0fbf396f0f7a2e670f4f573f0eb976a60eaca0b00e50dca60e134ca80cc1f2890c9667e00c107b9b0c087ab00b0410e40ab5c2050a89d50e0a5e13fe0a12195409d6d658092029b208f2517d0893e08408737b8b07ccfd6307c5a52807b0d15307ab7183078317c5074571760719914f068ec322066ea6de06617467052c7e4104f7d9f5042a54d803aeef770322b61c02c2307f026faaf80211824901e5f44701e2f110018699b001035ad000d60c1500d1709f00989ed8003c102300141c50
  | 6, 1 => 0x28015f4c27c837f127c6ef9a27b801ee278dc6b32735642826fc732d26f831bc26f3bc8826f07dea267dc72e2668b15c2659db2825cd91e925b7860d2485f87923863f44236d2b7b2352f7d6232ec2e2231add8a2310a49c2304940f229ac82a21ce839f21922d4c2182bb76216887d120af5c9b2092b5ff205170291ec5ce291ebb52661eab9a841e286fb21deadfb41cb44aaf1cb1a2c91c6486281c4a52831bda94ab1b3fc8261ae3feaa1ac361be186a9eb31760dd5a175c4db41757a8a71728e25d1696a5e5161751111606df6815f3423f153da8bc153225ad14d60b1614b0351514a6b2341464d75313c0a5611383156313665c52135d2ee512de0bea
  | 6, 2 => 0x40d695e940c3f6144054e6b9402f434a3f1df3553eb4265e3ea806b23e8cc70e3e1c6ac33d8291d43d5c8bbc3d22f5d73c7becc63c61b9213c593fc33c24ab443ba4d253399e8c80396af5ab396537eb394d68fa38f99d6738f40db538ecd9a8384a9ffe37b848e4379323e6373da6e43732325736a95e293640c86035ce07a0356e47c0349cc1f0331fa08632f8521732abd2bd32798afa30ee27fb30c95f7630b4804b30a0eeab3091e62c302266fa2ffdf6432ff01c9c2f7892332f18bbbe2e91394b2e4440712e1524402d76b1fa2d32edb22c7743f12b5bf8922afc17e62afb0b6d2aa13bac2a78abc329d1b34729c783a2294d174d28b2eab9284bd6bb
  | 6, 3 => 0x53083dc552a897725246f92351a7f7de515a5ae55159c67a512503d8511c367c5109a15c50ff06d14f577b814f45e3c44f3d47dc4e181c254dd5ab314c6993d84bf6dd5f4bc861d04b8237e74b7d66b449e47ad249a9e3904994d5334990901d4957664548cda31c48bd7ecd4897b98b485833cb483dbd8c48249ca047cf14f847ac06ec479e5ac54791d347477f15a4476c3cb3472ed4d2471d72e44713af8846eac50346b92040469a3b5746753d42459eca23454d86b444e39616448f884c44849bb644608fe243afe0d043034f5e42c8d91542aea5704287af7d422a66cf421e06674210332a420c8e5b420bb76e41b70d80416dcc4a41189b3a40db0b3c
  | 6, 4 => 0x67d8fdf367d0cec267aa494b67046a8266fd6d6d66643a2465f95b6b65f935d465a37c7f6490e5c7648e369a63cc237f638b3669636e44c3635af2f063502a11634da66b6340925363069edd628f1b6562457c06619dd3b5610874d860dcb3c860769a71602887c15fa278a85f12804e5edbf75f5ed6a2bf5e4a22615e4444f25e2a114d5d9831195d7133a25d32795d5c8b04be5bf093045ba630ee5a70b92d5a5ce53b5a3bd4ed59b10f2f5979957f586c49c8583745565769955f575b5a7b57501069574126d656f8bd1d56bd24e056baafed5692bc1a568436f9567cb6dc566a0354560c8b8a55bbd1f45500433354cfd6d553f0475553a251f453224133
  | 6, 5 => 0x77e7279b77ab772a77276c6176ef8fab76d3e1ed7651888a763754e574a70f7c748a31ad743d6be17432a25e73f63aaa73f3ac3e73789b2e7325903173194a0072c56bf172c2b7ec72c2756c72908bda728e10427259347572358e0871d775c471d15a5d716a703f70f3f6446ff0210a6fbbb0286f6a38ad6f149ea96ef600eb6edab9be6ed249926e8fa6f96e7b571d6e507d396e2182756ddf7d246dd648716da330a76cc8a91e6c857f326c816e816c5436476c29b0c96bf945d76beba3996bbc48866b70d9b56b688df26b56a6106b454bb36b2551fe6adaf0ae69428e05693b3d836909d0f968c866b2689b6fea686e7dcd684ae01f68111a2b67f7eb36
  | 6, 6 => 0x86feff6d869f6fdc8661dfde863cd907861e251485a4927c856379f1850fd91584fef1f684f7d11f84d010b884507ccc838c9c91831070d082fb3ca08289d7c08287a9fe82092a6e81d3b814819995cc818189ba817ab7b08179ab37811e803b80f28cbb80acfaac80816caa8043dcac80376d15802b286e7fb17ead7fa22fb67f3ed3297f318a837eede0cc7e9416b87e458f647dac210e7d725c527d4fb6c17cfc66f87cd87af27cb261947c97351c7c89c1b17c4c31b37c36f0b57b2056a37b0498437ab24d3d7a3741957a00701c79e8b27b792e7af2792c266a78fd47dd78ee1f7678e42bde78d9ffb078d1490b784d2369783eeb3e7824b79978015b40
  | 6, 7 => 0x9d18db219c1d69ed9bcc267e9bc66e799bb4d83c9bb2b4429afad6ee9adf2fac9935f85d990c615598f8f6b598d7e6f498ac5e4c984f21ee9835ad4a97ec6c1497973b049661eed3963660d195f8d0d395e39022959c931f952e211b94eb21ea94d0ee45941ee1eb93d979ab93ce1b7693b0425593a195a1938761fc93819df693679564933de6cb929c5f4a928fca0c928fbc509281bf2191f62c1391e8c0fb91c540df91900c659122667691225c2090aa02728ffb421a8fd40b788fa2b8c98f6b79728f1cbef18f028b4c8e71dd088e1cb5098dfb50e08d251d198cd4558e8cbf682a8ca7b0b78c5f2bff8a68fb8788e0a70287b49ac2875761c8871085f6
  | 6, 8 => 0xade83529adacab8aada11da5ad593a4cad3bc4aaad304fadad02d6c3ace8a31eacd804f3acc82eb0ac3a71beabf10b2eab9bb8c1ab7ee2fdab525bfcab4e769fab229a3dab07f9e6aa20f1bea986dd8fa96ded2ca912d827a88d2e80a872fadba82ef62ba7d86644a7abb74ba793e4bca75e4485a6bd2373a6a2efcea69a8b65a5f706b1a5e2e6eba5d61b4ba5bbe7a6a57b393da5797ee4a5604925a5529726a526ee7fa4c44fb6a4b6ada2a496bbefa3f876e6a3eb457ba3e41fb8a3c9ec13a2f2b99ba247019aa22757b3a21616d8a2103d09a1f06101a1e4af07a102bb4ea0c9ccf9a028835a9ff26b249fcaea4a9f797d319effa0a89e1cfa8f9d6964cd
  | 6, 9 => 0xc23cf4a8c1ef797fc1ead472c1db6c5cc1d545dac1d0a0cdc1bbf05bc1975700c0ddadeabf98b147bef1a836beef13aebe98f3a0be9261afbe626b3abe576b4cbde63789bd8ddc01bd0959f0bd065562bcbbc260bcb58b33bc77d59ebc5f6c20bc45387bbc12dcecbbced012ba6c999dba4ac349ba305635ba2e0454ba2312fbb9c2216cb957efecb8d0b775b7fe2bf0b6ffab6fb6a7278bb65ae833b655d6a8b55e7700b490506bb437223bb3b3557db3b11927b3992cbdb39921d8b37ea86eb35159b3b2d2b1f8b2c7a6edb273b1b3b1f781fdb1e02e65b192742bb14dad36b1452999b0b3dfd0b014c865aff00714afe779aaaedd2fb4aeadde77ae2c666a
  | 6, 10 => 0xd66bc8f1d619cee1d512b682d4dd58c8d4d5036ad44aab6dd41bdb6ed3d01655d3935ee6d3806238d34e1230d3461684d33328e8d331015ed32be2dfd2b5907fd220f27ed206bed9d1ec1174d1cd36f1d14efde3d1031aafd0d5cbf4cf4fe8d5cee40b0ace2a16f4cdabbf73cd6e2f75cd04f569cc73d91bcc286e7ccbf24d8ecbbe5cbfcb1aa7e8ca724c08ca4e242cca21c25cca141635c9fb2a5fc9c5fa94c9b1bd17c983fc4ac94157b6c90f2ba4c7f5dfafc63a4ff2c6076e4dc5c844b6c5933e73c53f25e3c53e9485c5179e92c50e46c3c4808260c4655ee0c4478df3c444c1f4c3a4deb1c35e1d13c305b3c9c2ec775dc2d2d611c2991117c28a2df8
  | 6, 11 => 0xe9f50ff6e9d9f28ee9b0a380e9a5e9c5e957fc65e953d8a1e90e69d6e9094b3de8880e68e861f50ae85abfade7d299e1e7a0fbeae79dcaf9e72f800ce728a23ce703f20ae6ef48cce6ddebf2e6c6620ce679e1e4e5da9ff9e588f14fe540dfade4899326e480dc81e3a3bce3e2ec55e1e2e69821e2ddcbc9e2cec930e2c39824e292d218e2756debe271411ae25e28a0e1cc0034e1a7d8c6e114841ce0ba0062dfe6ef12de1e2226dd1e0fa6dcab619cdc829139dc79b24ddb8af949db4eb082dac4321fda8f85f2da6f8831da29c0d5d98f109ad963c6d5d908778ad8f9f269d887ca38d84aa7b3d7eb2e64d79d2005d7968476d70844bdd6f4df29d6b60cdf
  | 6, 12 => 0xfab4a6aefaaf1ab3faa6640efa806707fa3ca624f9f8ebdbf950f3edf8c743faf894b6a2f88edcd3f83c91cdf7ba2963f7815b18f7570b67f72e65a5f6b086e5f65b8d9bf64159f6f5eaf40ef5783d95f4c6081ff3375a94f311f053f24f0352f1b26b2bf1aba172f1890e82f150752ef12d6722f113337df0f1c6abf0e9b9acf0950fbef05239bdeffd3db4eff69d78efb90d7aefb49827ef8b011fef75ff97ef5686beee05fbeced86e39decdd6d98ecb5009bec9ee339ec93ffb2ec84af94ec4a394bec3005a6ec090fb3ebd27d1aebcb2c98ebabc705eb919360eb6e3707eb69c1b4eb540362eb4f8e0feb3e33b2eb33c368eadfba29ea581975ea57f61f
  | 6, 13 => 0xffec8cf6ff936efeff793b59ff387e8eff1c5b1cff0cf08cfecf608efea998f5fea8c4cbfe2a5715fdfa02b5fdc3ecf8fd3bc33dfd218f98fcd1ef96fc6186b5fc29f7a8fb8d36f2fb42ef80fb354d6c
  | 7, 0 => 0xa13b8999a1388df39eda41989a0bd27b95f8d0d39553c75a944bf0cc93a6e75391225c208a3b609887d74cd186b568b982092a6e811e803b7fb17ead7e049ea678d1490b73a322927171fa216f149ea96ebff4bb6e2182756de3f2776ddf7d246c3712706c329d1d6b454bb3697a25236718dd226553873963a6a7325e74fc5b55bbd1f4550dcfe65496adee4c28cb2a446534ef44608fe242b854e83ed52790362910ed302266fa2f7892332f28a1762dcbb22c2b02e9f02932dee3284bd6bb269ef6b42659db281f19360c19986204198658c91760dd5a16175111146a710a1249c6e811927a610ed4e76f0e7be9980c9f2b6c0893e0840713c31a04c1c6d7
  | 7, 1 => 0xff286155fe67ac77fab4a6aefa7716b0f8ca36a9f3763002f341857af1717a6df150752ef08f8a09ee9876b2ede69525eb082094e91abde0e7aa854de0ba0062df0d205bde3a0f0bdb712f9fd9d115ebd8f9f269d71382f9d1cd36f1cda308ceca21c25cc94d6c4fc8b8b8ddc87aabadc874e255c53e9485c4a0223fc3e65e6cc391b47ec2f34238c220b0d7bf98b147bf95a6f1ba2e0454b98f10b8b62530afafec2b2daf45221ca5e2e6eba3f876e6
  | 8, 0 => 0xa3f876e6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x857385602c60
  | 5, 0 => 0x242b3b022347711b606a072d131a026629047a2b0e7e1c257a4a070801020a072710030e240a0a83072d0747102d045b5d2a390653080a0226024a4f2e023b0a
  | 5, 1 => 0x100e2d7f044f731014492c07102e0c0700730262025c0d460d020c0d4c39070a0e7324720d07850c14021b020c0a23474a102c1370470d3a0c0c02000846001f
  | 5, 2 => 0x6a26471702575e592d011d042c3a2c4a50393b6a0263020e390e1d07840d44020d0707042d395143407a1e0d2c2b0218041a0d82592d0d690c477041804f2d45
  | 5, 3 => 0x2024204074a50330a0d047a2774040a715b022406531b3b47206e010e05566402171e552f3b1e0239013b5f073b070007015f2f6f324e6d768165612d0d544d
  | 5, 4 => 0x590878337d6b2b1f46324a506a79070d687c00027f041e0a674766014a7320660c0a104713002b480e022d2d0c140e736206020004110103031147590c03020e
  | 5, 5 => 0xd23021d0b0a071a7b81776c585a472b024c4b52857373600d27070633
  | 6, 0 => 0x61a1a25390c15000c34031411010006040e002a1d11110106230803230a010e00390a38040a130e1a070a010a00180c0000003e0447141104590900010c2213
  | 6, 1 => 0xc0439293b23081d080c01002a241f00611c250e00232b11031f141b230a0413001a01620d13131a062401000700393b23040a0e0800010c01030d044b110713
  | 6, 2 => 0x39080a46080e0a0d47010a140406000004000d010c08002e391d500007081a0a240d070a060a09020400081814100a03060a0e0e07072303182f07071104080a
  | 6, 3 => 0x47260a13110d11010a14011b06000959080e1f0a03010e030a040d0018010a4a1450070d04112339033b23030008060c36010c131a0c13021a010639243b3b
  | 6, 4 => 0x440000a080a1800111104080e0d02080a01212300040a011e010e0c110000131a0104390402240d0d071f0a02000614011b000e001314001b0a29080004243b
  | 6, 5 => 0x500e023b1004070100113906001024110a082e110a0c020a392b21022303000114340001040f000d002d0e04082104180013001a000a000c1a0c0c0700390a07
  | 6, 6 => 0x40a0a181d00040c000824010a0901000a3d0118000a4203070404490e3b0a06390d0a0039060d00010a08042359012b0003001104010806070640000a131a4a
  | 6, 7 => 0x470a00020104180a23010e2e100a3959391c1911390d02131a260e18014a5001240a003b0d0d000708070a0623061d0e2e141b0c0c1406021a001326000c100d
  | 6, 8 => 0xc130c000e004a50233b0d3b0a0d3400022459000621131a24000e0a01141b0407054a5004080002043b080c120d141b140d040a130100032b0a0a07000e4a39
  | 6, 9 => 0x181314021a1b042f39353c0e042d00060810111f000000131a0e08020d043f0a010000231f01110a0110231339031a0a18060d03231f3b590801090000000601
  | 6, 10 => 0x240800231a070e00183b1f1e070d2701141b113004090000040e3947182f0a08070600080a030d1102070d011023031a000c000c000a013b000a0104000d0818
  | 6, 11 => 0x3012f08043b470d0a17180d0c3b0423012103110c002d063b170d080113061a02000a1b392d1b0000080a110c03065916080911090100370d3b2b0a0e03090e
  | 6, 12 => 0xb0808031e2b3b010a1314000a2808041e27092411130e0a39070431141b042623750024242301022e060004001d0206131a060c00141b14131b1a00182d0e39
  | 6, 13 => 0xc1e270406041103140e39064a50160b3b06470d
  | 7, 0 => 0x30003110011000600030408030a0a08031106000303000300000000000000080003000003000000000a000a00030a0a03000011000a0a0603000103060000
  | 7, 1 => 0xa0a040003030103000001010000000003030003000a1100000a000000000011030006030011040503
  | 8, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_244 roots_244 5 s ws hint
  | 2 => checkCutEntry dom_319 roots_319 5 s ws hint
  | 3 => checkCutEntry dom_386 roots_386 7 s ws hint
  | 4 => checkCutEntry dom_458 roots_458 5 s ws hint
  | 5 => checkCutEntry dom_489 roots_489 8 s ws hint
  | 6 => checkCutEntry dom_491 roots_491 6 s ws hint
  | 7 => checkCutEntry dom_498 roots_498 5 s ws hint
  | 8 => checkCutEntry dom_506 roots_506 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_509 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_244 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_319 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_386 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_458 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_489 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_506 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_509 goalM u ys) : RunD dom_509 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_509 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 322 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 322 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 443 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 443 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192)))) (range_split (range_split (range_split z6_216 z6_240) (range_split z6_264 (range_split z6_288 z6_312))) (range_split (range_split z6_336 z6_360) (range_split z6_384 (range_split z6_408 z6_432)))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 4 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 0 = true)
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
def RootG (s : Nat) := ((roots_509.map (· &&& dom_509)).sublists.all
  (rootCheck dom_509 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_509 roots_509 goal_509 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_509

theorem low_509 : Lower dom_509 roots_509 goal_509 9 := S_509.noCircuit

def dom_510 : Nat := 0xffffffffffffffff
def goal_510 : Nat := 0xffeaffea2a2a0f0f
def roots_510 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_510 : Lower dom_510 roots_510 goal_510 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 32, 40)] (by decide +kernel) (by decide +kernel) low_509

def target (x : Fin 6 → Bool) : Bool := (18440833005416746767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_510.testBit r.val = true →
    roots_510.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_510.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_510, Avail mask256 roots_510 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_510 hfan 0 roots_510 roots_510 rfl hsup0
  set out := (execN C.gates roots_510).getD C.output 0
  have hout : out &&& dom_510 = goal_510 &&& dom_510 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_510.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_510 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_510 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_510).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_510)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_510).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_510 &&& mask256 = dom_510 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_510 = goal_510 &&& dom_510 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_510, hd63, hout]
  have hncT : ¬ IsConst dom_510 goal_510 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_510 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_510 roots_510 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_510, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_510 roots_510 0 roots_510 from rfl) hwsD
  have hL := low_510 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126780__k10_aux

theorem PEqualNP.Outside.V_meta_126780__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440833005416746767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440833005416746767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126780__k10_aux.upper, PEqualNP.Outside.V_meta_126780__k10_aux.lower⟩
