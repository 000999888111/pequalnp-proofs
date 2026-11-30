import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76172__k10_aux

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

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xea80ea80ea80ea80ea80ea80ea80ea80ea80ea80ea80ea80ea80ea80ea80ea80
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeaaaea80eaaaea80eaaaea80eaaaea80eaaaea80eaaaea80eaaaea80eaaaea80
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xea88ea88ea80ea80ea88ea88ea80ea80ea88ea88ea80ea80ea88ea88ea80ea80
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeaea8888aaaa8080eaea8888aaaa8080eaea8888aaaa8080eaea8888aaaa8080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaeaea88eaaaea80eaeaea88eaaaea80eaeaea88eaaaea80eaeaea88eaaaea80
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 9), (3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [1, 3, 3, 5, 5, 6, 6, 8, 10, 10, 12, 12]
def r2sG : List Nat := [9, 7, 11, 7, 13, 7, 14, 9, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11008102762249]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7a9feacd
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7800000000000000000000000000000000000000000000000000000000000003660000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a0000000000000000000000000000000000000000000000000000000000000b6e0000000000000000000000000000000000000000000000000000000000000fd50000000000000000000000000000000000000000000000000000000000000a6a00000000000000000000000000000000000000000000000000000000000005bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_15

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 9), (3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (6, 7), (6, 14), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14), (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 3, 3, 3, 5, 5, 6, 6, 8, 10, 10, 12, 12, 33, 33, 34, 37, 37, 38, 38, 40, 42, 42, 44, 44]
def r2sG : List Nat := [9, 7, 11, 35, 7, 13, 7, 14, 9, 11, 14, 13, 14, 35, 41, 35, 39, 45, 39, 46, 41, 43, 46, 45, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [48538063865609, 46342747916558, 46339141273891, 3462450580999, 48542341597454, 11008641737481]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x16d80587
  | 5, 0 => 0xddfd62dfcec1e1d5aeeb55037bde9db25f9ec3ff4384b52f058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000c0c00000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 1 => 0xff000000ff00000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000c0c00000c0c000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ffff0000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x6250c56350b5635a05632095832505732505632545
  | 6, 0, 0 => 0x632505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffff000000000000000000000000000000000000000000000000000000000001ffe00000000000000000000000000000000000000000000000000000000000006c86ce0000000000000000000000000000000000000000000000000000000001fc9fc00000000000000000000000000000000000000000000000000000000001f01f0000000000000000000000000000000000000000000000000000000000018f18f000000000000000000000000000000000000000000000000000000000006c80c0000000000000000000000000000000000000000000000000000000000003603f
  | 0, 1 => 0xfe0ff000000000000000000000000000000000000000000000000000000000070e70f00000000000000000000000000000000000000000000000000000000000c00c000000000000000000000000000000000000000000000000000000000019379310000000000000000000000000000000000000000000000000000000001fff8f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffffad0000000000000000000000000000000000000000000000000000000001ffe00800000000000000000000000000000000000000000000000000000000016db6de00000000000000000000000000000000000000000000000000000000014814800000000000000000000000000000000000000000000000000000000001fa5fa50000000000000000000000000000000000000000000000000000000001cf1cf200000000000000000000000000000000000000000000000000000000016db4da0000000000000000000000000000000000000000000000000000000000b7eb7f
  | 0, 1 => 0x5a05a000000000000000000000000000000000000000000000000000000000030e30d00000000000000000000000000000000000000000000000000000000014d14d200000000000000000000000000000000000000000000000000000000009249210000000000000000000000000000000000000000000000000000000001fffcfa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdde81407
  | 5, 0 => 0xd975ad846f36f0fe3b576e792db83c57
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x84100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 17), (3, 7), (3, 19), (3, 35), (5, 7), (5, 21), (6, 7), (16, 17), (18, 19), (20, 21), (22, 23), (22, 54), (33, 35), (33, 49), (34, 35), (37, 39), (37, 53), (38, 39), (38, 54), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 3, 3, 3, 5, 5, 6, 16, 18, 20, 22, 22, 33, 33, 34, 37, 37, 38, 38, 48, 50, 50, 52, 52]
def r2sG : List Nat := [17, 7, 19, 35, 7, 21, 7, 17, 19, 21, 23, 54, 35, 49, 35, 39, 53, 39, 54, 49, 51, 54, 53, 54]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [40777060583185]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000f80f800000000000000000000000000000000000000000000000000000000000c78e700000000000000000000000000000000000000000000000000000000000364d4e000000000000000000000000000000000000000000000000000000000001b03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8080000000000000000000000000000000000000000000000000000000000fd2fa50000000000000000000000000000000000000000000000000000000000e78e720000000000000000000000000000000000000000000000000000000000b6dd5e00000000000000000000000000000000000000000000000000000000005bf7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 9), (1, 17), (3, 7), (3, 11), (3, 19), (3, 35), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14), (16, 17), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (33, 49), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 3, 3, 3, 3, 5, 5, 5, 6, 6, 8, 10, 10, 12, 12, 16, 18, 20, 22, 22, 22, 24, 26, 26, 28, 28, 33, 33, 33, 34, 37, 37, 37, 38, 38, 38, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [9, 17, 7, 11, 19, 35, 7, 13, 21, 7, 14, 9, 11, 14, 13, 14, 17, 19, 21, 23, 30, 54, 25, 27, 30, 29, 30, 35, 41, 49, 35, 39, 45, 53, 39, 46, 54, 41, 43, 46, 45, 46, 49, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [40777060583185, 24438416541494, 40931678162441, 40932047989027, 41875983765814, 40777427062023, 42030600753462, 3419163988233, 57338434621750, 3548015626019, 3393999539719, 24438414968590, 3393998164231, 3462116282659]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 42
  | 5 => 303
  | 6 => 994
  | 7 => 618
  | 8 => 41
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf77011bdf3d4de48ebc56720ebb0f8eae126e075d15168fdc59c2927bf50aa9db4d5d780b4b1ac8cae0c4593a613186f9d4bc27b9a5dd899986ec28e97395d1990c3c2f98cbdbaf78621ffe87988026768f52ef9650a5b82638e41d7629a50695b60e5e0596b8b13507d8cc64663288938359a473499a3003334c071328ca4ed319b174b3054383728e4632a20fff60920989d621984e012192a07600d320a480c80cbb203255193
  | 5, 0 => 0x2e69ef6f2e0598bb2d56340e2cb1695c2bdfc8e52b73b4ea2aba41712a8c0be92a17fb21286d09a927ef1b2f2769226a268f216925f5c5632486eed51f46f5b61e62bb4b1ddf4d491da2d59e1d5e77581d51b10b1d15426a1b8cae851ac487641a27cbf61a077bf219f67f9819f4117d198a13bc197fb07218d0541618b32dc017ce5d19167b83b6157104a81517fa4b14c313e1137dcdf210e2f4a410cbcbb11013234c0fd76eaf0d2afb910ced2d400ca3b5de0c40e9a70bc9be3a0b8384bf0b6ac2ab0b125bfa0a1e9a050a070029099e6fd40994a860098ec2dd08a2a1c907f3018e061c15c103002fac02fc50570274adcc01ba3c950077eb97001d12e5
  | 5, 1 => 0x632e4ee5617076be616f54fa60cb58465d54ea1959fc925b59df37c559cd2711598e05655856fbb757d82046564fb6245607062054b175ff541b03fd51a6a3564fe83a7e4f69e7ad4d4d36264c9712944c41360e4c22e0704bfd67074a814d5c4a277f2d4a16eb89498d5bee4977fb42490f5ab74757adde46e55615467bbfca457a8313454dfcba4525d77144ca6f9a44bbf5e54459d3ff43e6ca60434d08e1421620ee420ba32e4114d678406f50da3e217b183df765d23bf2829b3b41f1dc3a52abc93a1f2f4539152fc439145db2379508bb377c4b01366c5de634b5f1c13498cb6b34320c6b3378e1793216998b31a441c23062661c303d42c52e768378
  | 5, 2 => 0x9800f3bd96c8e0f894ff5118931ec768928e65ff927b444190a699058ff2190b8efaa8e48df137688d0623f48c93cc2b8c24cee28bd3b57c8a6d870d88f923d187d6888e864d7785855539eb83dd6c6c837da636830b4e6d82b52f988150e41e810a9a3180de8c55808516a77f73ab8d7f61ce137f3059917f13ec907e0cc1677d55daab7cb033ea7b64a36c7ae3434d7aaea716781aaa3d77c32c4a77b6ce7e767a349475ad514e74c8d1db72d1b3097295fe6c70faf41470956ef37023172a6fe54cee6fccddb36d150b6d6c9039b66c01f1796aa815b86a68485369139205686d9fcd67eb7ba36781158066ddbda866b457f66608f82965ab5359647aa25b
  | 5, 3 => 0xd3ed4a53d32b09a1d2b872a5d15168fdd122ef0acfccd920cf1615ebcefa30cccd1e4830cc13875acba49ca0cb1dfd0dc990f401c8a93c79c8373744c819ebfac71047b5c6fd5fa1c6322550c5f77377c59c2927c4b596dac4433939c2073186c1cb4bcfc09d241cbf90bd4dbedc189ebe3b0fd4bdd46967bdb13c6abca46ba8bc44dfb0bc4205fcbbbe1af2bba0f49cba346190b9b1de91b940cc02b85ecb84b8447482b7f49453b434601db3b9928db3577783ae714b9badad0850ad955194ac8f34acab23472da89077d8a74a827ca62193dba3ec0034a1c26001a12aa46f9cf894229ced2a599c7ad2909c049e259bd3bf819b25854399bd0b2a998536c0
  | 5, 4 => 0xff1bf984feef4218fe695a2ffd285c7cfa6ebd7bf9b24696f6aaa796f42515cdf3db1a1cf373d737f33a0242f323ba41f2771d90ef8636d6ef13df0ded7edd94ed265ad4ea2a988fe9dae531e6df452ae6d9769be678862ae4278591e40f73dbe39d1c12e332e4e1e27e8d17e22d262ae12b20b7e11cf354e01ef276df80cbaedef7e31bdee04977dd3f935fdd1a5b1cdbe5e615dac7e9cdd9af9c29d9359145d82dcd65d7bb759cd7365d3ed6c40575d618f383d5c524d9d42e80ad
  | 6, 0 => 0x10886d16101ba3370f97bb250f60152e0f4dc4690f39231c0eccb7400ea563de0e5c2def0e4fbc570db35a570d43751f0cdf040e0c95bc360c76b2fc0c6533990bbe273a0bbbbeee0b8a1e830b0b4f750a5a9dcf0a1e9a05097f42550954772e090a790208d38c9608c0717608b3b506089a0a2808661597082a1dbb0825ce0e0816162107ff569707e346f307b37645074d7544071ebcc6070b6e27063a013b05a60b080567fa510555c6d004a185c90451bde5045182dd0438fa7d03eb2e1503e8417903ac249f036c1df3034befb902d338cd02bef4f1027b432e0274adcc01575cec00fc1f0500e71d0200cc52f70084b00c007eb388007d1f410012918d
  | 6, 1 => 0x1f8294af1f002dd71eef54901ec054711df4c9591df000af1de8e6291d8947221d5f696b1cdca4e31cb356241c6a4d1a1c08b2661ba8fd461b8bd6f01b8989a61b4bbe1f1b2517f01af080381acdc3aa1ac4876419fa4fe8199390e8190d0e0418a1f77718917f941841966d181f27cb1789bd0c175571a1173fcca6170095b516df3153167b58e815f0fa94155cfaf4152f492f151b48d314f8a440149a449b147d1e45146dd678145e7f49142bd22313e889c513b97a5a13a474e1138f3c1d12ffce6912cb0a3212a155e4126993981212edd911fe555911f9fbb61182c6e9116bace111108452110b06a610fafe6d10e4350d10baeea5108dfb001088a6a4
  | 6, 2 => 0x329818b0327f779e32762e4d324f851832008a29315a664f314ec6a0311a8ab2310d147d30f9412f30f8d5e3308b8d4b306b06c7302284993002663c2f92f0ee2f364e4c2ee7d15c2e717f782e70df342e5701362dfe876b2d7eac952d7cfd452d6ecb4f2d514a8c2d0c54cc2c41083f2c07334a2baf016a2b4cdf8429db6eef298caa252974afef2972f74d296764912913cbee28c02976285367de284ad14427e1101527ab8edf276fbc2e265444dd25999f732514869d24ea71572426964e2426833b23a8da9422db2a6522abcb4422a816392265f744225a76ca21f40ce021d6d25821bc88db212acd6b21123aca2090380e2014b884200769371fbf3ceb
  | 6, 3 => 0x41aca56a4183cd8d41814761417ae7e7416fd2d140c03296408110ea405d83e2404ce0eb3ffd045e3ff33be73fef20463fc2fda43fa5d74e3fa021c53f6a22b13f4b285f3eebff8f3ecb2bcb3eb076c03e6d0a443e26d9273de802233de521a83d6993383cf73b6f3cd605ff3cafee803c63ae363bcd60b43bcc4b8e3b7a7d2d3a728eb639f48b3c39a6d15b394fcac63899aedb37be753f37bc732036948cac366985b0362234e335fdbf99358231293580382335660ea43548db4e354550b735389f97351643e7350fd96034f3b6db34bf9fe834bb215934ae5bd4340c055d33eeb11b33bf6f82338a1e193376f899333bee8333344193332ff0823315ebf5
  | 6, 4 => 0x4f8953dd4f5a6fd74f48b4be4eef42b84ee8180e4ecd1a174eb232304e7421054e3e35b04df55e994de987784de1bf624dbd9ea74d6f67994d400b3e4d28a2c64d22e4e84d1090324d089c294ce69ba94cdd3a234c9e5ede4c6ae25a4c47cfd24be7f4694be198184bd0eb074b3060ba4b2d2a544ac954934a9c955e4a41fc2149e0bbd049b025ac494735504926b510490f5ab748e054544863824347c5a96347ac8bfa47a969a647328a6e4661afdc466028f5460a95cc45f82c9945eb319d45d63c9845ba5e48455a3996453b82d9453591d244e317154497508f44753e7a44606dc34440a243441e71a943cfd022433fa33f42fbfe6c421efd3341f44f35
  | 6, 5 => 0x60a45f32605adc25603da032602bb2d3600516d85fae7b465f6cc4755f3c4a0f5f16df6a5f0db5c25f0122605ef83f6a5ec9f2465e71f8f65e38ac715d915def5d6f91905d54ea195d541fdd5cedb5f35c32b0175bef18b95bbbdd605b27aa8e5a85e4375a584bc75a1ac1b159c4be8e59af2fc258ee609a58e4190158bcfd2358a7d9c158814a3c586d653b57edff9957aab69857833295572fec53571622af56d8587356882d2e56803d4a55f891ff55d0e987557784d654d7e45d54b147db54aaacd3547ca7b253b9ba09538b28a75383453b52f4fcfe5270e9b85268f4d052295e30519b213d5196b3ed50fcb6f25051ca7b50069d8a4fdf72b24fad0b72
  | 6, 6 => 0x6eeef9706e8b596f6dfec8b46df384186dcfec3c6d65fc736d5d4dc16d40830a6d3049b76d19a2926c4845706c39e43b6ba2e3c56b4274146ae3ca936ad077f16a962b246a7172ca6a23d35b6a0da576698d9ae0696dd22b68a7e3c6689eda76684124c66821124f681ddbe967fda5b667f9a98867bedbcd66eb74dc66e4cb6d668aec49667b89e26666b71266595b0566236516661766a56606f81565e5e77e64ef0a7e64d5180264acf9ed647cb2b56448e630641a3acf641557546412729763a33f6f638772796377836d63593cf1632c349262e52c2962d8cb5d62c7ad3b62b9dcc9622643676218058a61d2dd3a6163f70961485a9360c1662e60c081b7
  | 6, 7 => 0x8343d9be8333daec82f7a9aa828ebe0682892dfe82771924821890c8815e5125811da4dd8103242c80f382ad80f1fbb87f3bfced7e12fb787dbbec7d7d97a0a27d4b8dba7d4994b47cc86c177cb3fb687c355bb07c2a65757bc583277bb80dac7ba061757b901b097a98c0657a1fcd917a1a3cad7976ef1678f9f42d78734632784a37a4781b8ab1773f037d772d50a876c496da76ad33d2764d3db5760b20f275b1cd9b752742f0744dab4574391d8f738b1988738a45d472eb043272d87a347295fe6c71e260cc719e798370863c85706fc19e706239c3701f7d857008745e70053df86ff14a9a6fec2f566fc54aba6fbb61236fb38f086f06613d6ef97042
  | 6, 8 => 0x92f9ae4292cb97bc92c9c36392ab9340923784189216167b91f1b63691c3067b9151ee569129b3919071b5d490409dbe900f773b8fd91ed38f7d1bab8f6e3ec88f40cfbb8f1475508efbe6ff8e8f081c8e26e5f78db48e2e8d7f28bd8d7ea7078d77fb498d23a8f28ce835058c8712ec8c57b53c8c0b847c8bea21d78bc2729f8bb038a88b992cb38b047cde8ae435ad8adf0bb98adc96ea8aa80eac8a7a9db88a20f8738a0a542789f99f2b89f2d53c88fcfe5588ea863b88b56b8687f329e787e41f3987cd0b018786dcb9871484f086a8be9e8685307186709f75863666d58614f04785d6dadd85a4a1268577d8858532efc9840206a983b6318783924dac
  | 6, 9 => 0xa4bc745ba4a447efa3f1695ca397772da3351181a2dee76ea2c78c72a2b12677a296fa28a2940021a26ace1ca24f97f8a22d274ca221a858a1d5ecdba14b3eada0a4ea16a059fd58a0153735a011c84c9faaeeb09f6861d19f67cab99f4107f29f2750fc9efdaaf79ef472189eeb47399ea8900c9ea165819e8c2bf29e1316ff9d8df54e9d47d3639c7675b69be878cf9bd3bf819b8bfdb19b52b2589b27dcd09b27740c9ab4ea379aac9e129a77817f9a4a83089a48c22a9a3da7c69a3a464998f5ebb898b5e8a798442252979e060d9728d8af9723cc6896e7d77e95d47bb295a58287956457209522500394f1ff5794aff83a93d183e6934f2dc49309a0c3
  | 6, 10 => 0xb2ef1dc7b2c52d47b2a179deb2a00218b2110892b1e70f2cb1aef003b1a7c4f6b15f2690b0e39820b0905d52b083ff86b07cd920b0714057b0499080b00a8157afedb434af52fa75af52b15caef48215aecae8e0aebbf6c4aeb1faadae7a07f8ae77e55fae5de573adf72673add378b9ad2c0b55ac8f34acac637b96abe61769aba8a25fab9ee411ab42051eab3644beaaf860f8aabd1be4aaaeee81aa4ba25ea977c481a9629ffba8fc3611a8fa3d0ba8f04832a8cc5a0fa8ba0a5aa89a1b07a889de48a87daad0a7b0e629a76b4f4da768b603a74f2cc8a6e386d1a6d18e8ca6c7991ca6c7661ca69cc21ea683c8d2a6768364a62193dba5cbd200a5c26085
  | 6, 11 => 0xc47e1d1bc4596798c445d3a9c406c3f6c3ec9935c3a85e1ec33ab815c3248b03c2d474bfc2b6c100c2aec2d5c2621cf6c23ae89fc2073186c2024609c1c0d374c1b27198c1438dfbc0f3a500c0aefa8cc0a2a7aec060a091c03ca2c3bfea19b4bf5b7fb1bf269c5fbec65847be3bf042be226af3bd6d1549bcf80b4bbc886154bbbfeb22bb9554cdbb61a7a0bb218c32bb018637baac8f56baa1d6c5ba45d056ba1e1526b9b6ab6ab9abbd5db93e8312b8c592c8b8447482b840dc95b800ff14b78ea74bb72aadcab6c22164b6b85601b6616a07b6187b80b5faab07b5ed3c51b517311bb4f26a23b4a95c2eb45973bdb41315b9b4081b57b3d88913b37db358
  | 6, 12 => 0xd5480398d50b80bcd4e97d5bd4a0f089d464771fd4196659d403029ad3ca8f6fd2b65212d25267c8d23889ebd2355385d1c2fbbcd02ede41d000bef7cfd0749ccf6ae6fbcdd250afcdcc8220cdb5173bcd6b91afcd530fc0cd143d69cd029b64cc82ff76cc7d1510cc40c9a7cc3dbb03cbf01dc9cbebf870cbda0aa7cbcb633acb5c9090cb5b9707cb1a9116cb11b533cae5ce5acad7f953ca77f1c2c9e7ea80c9e6e84dc949a14ac8bf4a13c8897092c85246a6c82b7ae7c80f9d6dc7e9128dc742e1c0c7152ac7c711fdfbc7052d8fc6da70acc6d99631c665928ec62b88fcc6235251c622b061c5eaeea0c5d354fcc576664ec560fd33c52d6e65c504fdb4
  | 6, 13 => 0xe8ad481ae83107c0e6fc6b80e6df452ae65553bee6352adae5a19da1e59b1a55e55c65b4e542f83be4ca0567e4b03ed0e40f73dbe3dba162e39d1c12e3887ac5e31c0ee9e2c5c287e268fe58e24528ede1973826e161c900e0d17bb7e0b48b42e0b0c46fe0a5521be0a41ba4e07fd6ace017b384e00d7ee3dfeee7a6df9bd708def7e31bded73cb3dd9db31bdd8ac6c1dd8521ffdd580b4fdd56e1a1dd0fc91fdc7f4948dc270072dc240b61dc21e8aedbbb29aedb63c4b4db4cfa0fdae7479ada74efd1da5dc6ded9af9c29d971c8c6d96a2915d933be5fd9150decd83420ded8078597d7d5d77dd7bf8d9ad76f0307d5c5c52ad5ba5b61d55bb967d55324be
  | 6, 14 => 0xf955a2faf914bcf6f891dcc2f7d60029f7c56fdaf794c018f78e65b6f77c0b91f760f6a9f722db94f70840dcf7062ed1f6b5bc52f6436489f6019973f5ece40cf59f4fabf592069cf5719cb0f524d273f4fbad49f4e07db0f49a51a5f477dc2af436058cf421cbc3f41e0716f3f9def8f3ea6d26f2ab5983f25dce30f225748ef1dfc445f1cd96d2f15b131af12bfc8cf111a58af0ffaaaef0c1c55bf0b01f84f081ce62f0251865efa703a7efa50aa1ef95ad4eeeb6c0aeee58d852ee138399ee05fc0ded575de8ed2a5a4aed1d96d0ed0f2146ebed4b1aebe2db01eb7eaeeceb1a9bc8eaa843ffea76f9e3ea48cde2ea04d650e9c4d5cfe973b10be8d75813
  | 6, 15 => 0xffca90a9ff3a2dc7ff2ee50eff0d80a2fee825fffec4a47ffea365bffe9d1e61fe6faf54fe695a2ffe365f61fe2ac698fdc40798fdaefc54fda28674fd93ab53fd73a413fd6e8f3bfd0c3482fd03f230fcae0856fc398a20fc0b05d0fc02cecffba0428cfb9a71fefb8694d5fb49ed4bfb2f6e18fad792e2fad3ffe0facfb439f9e348d9f96ffadd
  | 7, 0 => 0x18bc18ae18b98c20184d71d417c2485d16ed244d16b4e015169ad4dc1658ec5615dadce1159b56a614c25be714445611141f8fdd141a2b17140ddc3213ec0a3313b478a21373217a134220d912a155e411c9fc591157a490108cbea2106602d20ff3ab090f4dc4690eec34c30ecd7e060eccb7400e62c7b30de1f81f0db6ae630d359d660d31a8270cc3448b0c11c00d0bbe273a0b8bbf6b0b5d6d290b19a1d30b198ec00a5133e10a4a180909dedc1809d69a710801277907852a5a07540f0806c8af810626d891062598280544cdf60499b2c1046cf47e0451cc9a02fbbdeb02f5fddb02b51b88021cff9301dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x2d6782ad2d54bb612cfda1512ceb381e2cd93b1d2cc710002c9d909e2c4d451b2b5379482ad2a9b42aa950482a53615b29db6eef2974afef292e66d928f2496d28a5bcb42862de56273fec7027018cbd26c74c0626b609292698e2d324f1d90e241a19e723ea46f4237a559e2315feea22f2b39022ccb64422805bc7225227cd2232fccd2222d26421f40ce0216845b4213fea0120bd10b42039fdd71eb180c41d7d6fd81d0c61251cdca4e31c6a4d1a1c1160c61c02e4e51b9b06e31b92f38f1b28af1a1ae554351ac982de1ab4d5741a2efa081a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b4193f069f18daafeb
  | 7, 2 => 0x4488eff643cfd02242a809fe417604ab4133469f408d44063ff9d5ab3fe16c1f3fd89f2f3f6a22b13ecd8cab3eca17bc3e51fe3b3e22f7d83ddfa6723d084ce73cc117773ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93a9cdd1a3a2919be399a6f8b391c69b53889bf72386dc67538495668381d549c376a4f6936f7f7a036a016f73661bf25363bc04335db2393358f846f35895b0434f9221f34bd92e333ac494933641e9c3357dd27333adb5732ba0bc331c32ec331b30d7c315f0dca3150d6fa313507a630a9414830a331313092a0e2301ce776301873803002663c2ff00c9c2fd35fd92f900e732f55b7b22eb8b4e82eaeae152dadaeb8
  | 7, 3 => 0x608a602b6013f4555fecffb25faaa4325eea3ac05db7a25f5d45da195d017f515b40b6ca5b1760205a0f56b159af2fc2592b668a58bcfd23589696e458845ced57c4634856713ef95656782a563a3637560409b2555e780a54bb116254b147db545907f85391b86c52c780f052b2351452652dd551646639509f8ca3509cfade50429db54f85907a4f2308104f1c75a54eecb50d4eb1e7524e828a574cf00d334cae6cf64c8d80f44c50a0f34c1b292b4c1021324b36c4a04b0d465449d837ae492e513d48a30f484864ec2d481af57147c09368477294e646f3f1d646e757da46cd9c5045db640945d1eda1452bb7f64514c0b444efaef644aae862448b5842
  | 7, 4 => 0x7db0481d7d55c27b7c3a52057b901b097ac3e1087a98c0657a5ac633795af53879200ff078e4f5a278ba6f2e781b8ab177cbd182773a3b4c770282c076abcfae764d3db575a337077530df3e748bed82744dab4572c1bc447278be2071e3fb2171cfa26f7128b497711403f870f150466fb38f086f36b6b86f014b916ef35e706ee55b736e160c566d7b8cdc6d5d4dc16cb455396bbf6b7e6afb3f026a75398c69da4585697c398369415288690b0d3968f8c50e68a7e3c668866d45686021f66814568d67e36ec2679e3ab8679b211f6722ad0067103ec5664a2e4d6640f86d644d152063dabd5763d8096f62a89ff761d2dd3a618d5a7e60c081b760a45f32
  | 7, 5 => 0x95d3ae31956af0e495546bd094ea215094e3c1b294acc9529492ddb29477c9879437159c935864a69353153f92a935379291ef969244de839242763790dec3a290943691906c6bd9902d5b0c900cc7b68fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078e96f8e18e6a85208dbaa4a18cbedd858cac4f718c48bc2d8c0b847c8bfac0a48b9a7c8c8b992cb38b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f8608856a097878389bf872633628704d3d1868acfaf861a5c8185e77d9d85b3ccb1857f377784fccbd184d2c17584135e9583b31a7d83490ab082adecd8824f20f6813bcdaf8130b34b80b185228077f7197f2d59fd7ec97935
  | 7, 6 => 0xb19e29acb1846315b1838f47b0e39820b0b62913b0b06ff8b0714057af99e6ccaf359018aef48215ae35ed45ae08364cadf62d26adf473f8adcd7c31adcd0e94abf80939aba7945fab7128a0aabb0592aa6baa8baa46866fa99d0106a9536d8da8fc3611a8fa3d0ba8aceb64a889de48a888922ba837e8f9a8211e54a77db8c7a768b603a64e8b36a5ef21d7a5157678a3ac4ce7a32013a5a1f4e361a1eb8460a0c6aa12a039bc459fb89e4d9f33e81a9eb318869e2954c09deb9d439ce2885c9ca6bdbc9c31e4e49c0a3ca09bea8a5f9bca85189b4c7f429b0e75849a31aaa699d4553f98d247e09839f57d97e4107296bc0ec5967edfc896221b2195d47bb2
  | 7, 7 => 0xcd52d7cdcd143d69cbd6d1cbcb78c448cb5387c3cad7f953ca65a18ac9d81675c9ad816cc98e47ffc972257ac93ee6dcc90dcec6c8357a45c82a4e78c7abb727c66c1ee5c629c73fc5eaeea0c5ca4838c58557c3c5825014c47d69b0c4782d84c3753fb4c2d474bfc2621cf6c2157f87c18ac36bc169a7a0c11b76cfc0c29e03c0a2a7aec09a3c09c060a091c026c9e4bf75efa6bf0397ddbebd2cbbbea1bb17be769f18be620e8cbd015709baf4e799bab4727abaac8f56ba47a138ba421ab1ba2b822dba11faf3b96af156b9653685b8db3bf4b7f96484b7794bf6b749d50ab71cf227b5e0fc76b4659c05b40748eeb2c52d47b275c1e6b1e70f2cb1d8d9df
  | 7, 8 => 0xe9e3dfc4e9877a69e7c6b1e2e7baf5ffe72b167be6527f1ce604fcffe5f93c5de5f2c308e55c65b4e45de151e44b50b2e4386609e33f4fa2e2760958e268fe58e1f09bdde1edd638e183f5d5df97c44bdf1b03fdde355179dd44ebefdc851221dc64a835dc21e8aedbbb29aedb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da914b03da76303ada067d68d9b635edd80e38fad7b87841d7a32b09d7455584d65b2656d6363344d5f72ec6d53a39dcd4d37adcd4b5a9d7d4a0f089d43a869fd35f5289d358ca24d2e6725bd2c7c583d271ba71d205b6aad175aa0ed111535ad0e21cd5d0bc3a17cff609b7cf931936cdef810bcdef7705cdd250afcd7d2942
  | 7, 9 => 0xff123350ff0a3806fee14d72febb539efdf4a2a0fd76da79fd73a413fd1304b1fc4e4806fbadfa39fab21684fa359d84f92dd199f8ec2452f879cc89f8037aa5f7f3cd67f77c0b91f75ba0adf61649e1f5944dbbf542c7dcf46969daf3c7c120f1dccc71f111a58af04782b3ef2e9b0fee9b0dd6ee12c54dedb87e68edacebacece046c1ec58a0dbec4ae460ebed4b1aeb5f51f7eade399aeac36ef1eab44034ea5d6b67ea5d0618
  | 8, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308dc21e8aed43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8f8b65ae8302b3d677cbd18269904ec962a89ff75d017f515b40b6ca4e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3ddfa6723d084ce73ba45360358f846f242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000003333333333ff33ff000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000000ff000000ff
  | 0, 1 => 0xcccccccccc00cc000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000eeeeee00eeeeee000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000cccccccccc80cc80000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ccccccccc080c080
  | 0, 2 => 0x33003300ff00ff000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000cccccccc00000000
  | 0, 3 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffffff00ffaaff00000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000ffffccccff00cc00
  | 0, 4 => 0xcccccc88cccccc88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000fcfcfcfcfc00fc00000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000c8c8c8c8c8c0c8c0000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000fcccfcccf000f000
  | 0, 5 => 0xffffff88ff00ff00000000000000000000000000000000000000000000000000ffffffccff00ff00000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000fffcfffcff00ff000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0
  | 0, 6 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000cc00cc00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0
  | 0, 7 => 0xf0f0f000f0f0f0000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffffffffff33ff33000000000000000000000000000000000000000000000000c8c8c8c8000000000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fffffffff000f000
  | 0, 8 => 0xfcccfccc00000000000000000000000000000000000000000000000000000000ffffccccffffcccc0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000cccccccc88008800000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c30000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000fffffff0fffffff0
  | 0, 9 => 0xe0c0e0c0e0c0e0c00000000000000000000000000000000000000000000000000000000000cc00cc000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffffffcc00cc00
  | 0, 10 => 0x33333333ffffffff000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000333333333f3f3f3f000000000000000000000000000000000000000000000000ffffffffffaaff0000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fafafafa00000000
  | 0, 11 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000fffaff00fffaff00
  | 0, 12 => 0xfcfcfcfc00000000000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000eecceecc00000000000000000000000000000000000000000000000000000000c8c0c8c0c8c0c8c0
  | 0, 13 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000ffffffffffa0ffa0
  | 0, 14 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffffffaaff00ff00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000c000c000c000c0000000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00
  | 0, 15 => 0xf0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 1, 0 => 0xffffffcc00000000000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000fafafaf0fafafaf0000000000000000000000000000000000000000000000000ececececa0a0a0a0000000000000000000000000000000000000000000000000ffeeffeeff00ff00
  | 1, 1 => 0xffffffffffccffcc000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000dddddddd000000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000373737373f3f3f3f000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 1, 2 => 0x330033ffffffff000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 1, 3 => 0xeeeeeecceeeeeecc000000000000000000000000000000000000000000000000eecceeccaa00aa00000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000ffff888800000000
  | 1, 4 => 0xc0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000fffffffff0a0f0a0000000000000000000000000000000000000000000000000ffffff00aaaaaa000000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000ea00ea00ea00ea00
  | 1, 5 => 0xff0fff0fff0fff0f000000000000000000000000000000000000000000000000cc00cc00cccccccc000000000000000000000000000000000000000000000000ffffffffaaaaaa00000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000003030303ffffffff
  | 1, 6 => 0xffff5500ffff5500000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000ffffffff22222222000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffffffff3333333300000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8
  | 1, 7 => 0xffffffff80808080000000000000000000000000000000000000000000000000ffffffffaa00aa0000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000cfcfcfcf0000000000000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f
  | 1, 8 => 0xccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffffff00ff00ff000000000000000000000000000000000000000000000000003333333330303030000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 1, 9 => 0x32323232323232320000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 1, 10 => 0x5050505050505050000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffffffffaaaaa0a0
  | 1, 11 => 0x3030303030303030000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffffffaaa0aaa00000000000000000000000000000000000000000000000000f0f3f3f0f0f3f3f000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000050f050f050f050f0000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 1, 12 => 0xffff3300ffff3300000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000000033ff000033ff00000000000000000000000000000000000000000000000000000fff00000fff000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0
  | 1, 13 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a00000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000cccc8888cccc88880000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000ffffffff03030303
  | 1, 14 => 0xffff3333ffff3333000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fcccfcccfcccfccc
  | 1, 15 => 0xfcfcfcfc000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d00000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000ff11ff11ff11ff110000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033
  | 2, 0 => 0xf000f000f000f000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a00000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ff00ff00ffccffcc000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000ffaaffaaff00ff00
  | 2, 1 => 0xffffffff00005555000000000000000000000000000000000000000000000000000055ff000055ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000000000005f5f5f5f0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000fffffcfcfffffcfc
  | 2, 2 => 0xa8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000aaaa8888aaaa8888
  | 2, 3 => 0xffff0f0f00000000000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ffff0f00ffff0f000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ccccccccc8c8c8c800000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000003300330033003300
  | 2, 4 => 0xffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000afafafaf0f0f0f0f0000000000000000000000000000000000000000000000001133113311331133000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ffff0000ffffff00
  | 2, 5 => 0x4444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000050505050f0f0f0f000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000cccccccc88888888
  | 2, 6 => 0xf3f0f3f0f3f0f3f0000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000af0faf0faf0faf0f000000000000000000000000000000000000000000000000fcfcfcfccccccccc00000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 2, 7 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f3f3f3f3f0f0f0f00000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f300000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000055ff55ff
  | 2, 8 => 0xc0c0c0c000000000000000000000000000000000000000000000000000000000ffffffff33003300000000000000000000000000000000000000000000000000ccccc0c0ccccc0c00000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa
  | 2, 9 => 0xeeeeeeee000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c00000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000bb33bb33bb33bb33
  | 2, 10 => 0xf0f00000f0f000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa8888888800000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 2, 11 => 0xf0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 2, 12 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | 2, 13 => 0x555500005555000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x98683210402860040140980c220240280c020e40280802174028582a0140a00c0401409848221040283c020e4028340401403824180b402824140140282410014038140c01402808020440180802004
  | 4, 0, 1 => 0x28a8040140280c0429403814042340283c04294028a01e014038244e2640289404014038244823403814440141080c0401402880040140287c1e0140284420024028781e0140e824380140286c1e014
  | 4, 0, 2 => 0x780802004028c01e01402858380141784c0401417014040140280c040140283c04014098b458104028241e2341580c04014
  | 5, 0, 0 => 0x1e81412011da84c623c0100540a03048c802a13188e8382951a07412011da814623a0e00540a39048c802a050184004015098c41a0200a8e00a09190a542602008dc6ca311a840040151a04c620600a814123319005426310482802a131882410015
  | 5, 0, 1 => 0x98c48e0200a81c0a020082d462100100400a07028c064015098c4321000a81c0a091380540e052300802a07190048a005038141e0200a84c620f00839468052200802a131890c040151a04c624200a84c622c0810540e401f8c802a0919004003e5
  | 5, 0, 2 => 0x1a0141e0200a84c62500e005426312784002a05048c8024e51a04c341919284c624d0100542603188041ca13260c404015098c404010ba8d026311912d40e05250c802a2e028246401503814124905a84c62160a805490091900400a071900802005
  | 5, 0, 3 => 0x28241e0200a814120f0082d430131880802a0702804764550284c1e0200a95826310083946210010a4aaa0709910040151a014060200a8148c0907805426311d004a8a0504804763e51a074640122a94c0a091900542002008dca4a510285864015
  | 5, 0, 4 => 0x980c125d00a8140609010054260f010046ea0702970640150284c060200a8d026092d80540e052d0c802a4802824023b50381404011da81c0a59008ed40e58048c802a131880852575028c404012ba8d00a1119009412320780400a340e8c804015
  | 5, 0, 5 => 0x98c4c83200a8141232008114262d0800802a1301808023751a014b43200a8146401228f9428310800802a07318246429509910120f00a84c62620e005426313080802a1318840c001503814be3200a8d00a5e01005406091900400a130f84002375
  | 5, 0, 6 => 0x98c4400200a84c62612780540e69048c802a680282464015028c804011f2814120f008ed426310f83c02a1318844200250381464010728c4ce0200955426310f03c02a05330246401503814123214a84c62101483940a31080041ca65028241e015
  | 5, 0, 7 => 0x1c02464010028d00a02009bd4983101004aaa34188244e265098c404012ba84c066e0100546813188c8daa05048c81a01524014640200a81cd8091900540a030480476a341882448235358c4200200a9582602008dd426033500802a48028c802455
  | 5, 0, 8 => 0x3b0142c3200a84c06023980540e131888802a0702824380150282464010ba9d40a091900542803048c802a051903c024551a0246a7405a84c24103980540a0919004e4a34028c404235098c4ce010729c426310100540a090817402a130d04004705
  | 5, 0, 9 => 0x3d014640200a814063201005468131888802a07048c85200503814363200a81c0a093c8054f0310800802a131889404015098c404011b29dc26310300540a03190048aa070284004015098c42001072814640f0100542610010a46ea050800802375
  | 5, 0, 10 => 0x98c420013fa81c0a1f1900540a6e0800802a070287864015098c43e1014a814621f080054627e0800802a131883c0429503814fa323e2814620f010054267b1880802a05081a804015098c4500f00a814300919005470050480476a13260c4020e5
  | 5, 0, 11 => 0x18840040129281c0a09148ed4262a1880802a1318a10040151a04c620211aa0c26313c8054681d048c852a1333808023751a04c0c011ba81c0a8219005426031880852a05018c4040151a04c5a2c192884621001005426314080802a054002464015
  | 5, 0, 12 => 0x98c41e0200a8d0268a19005468131880512a1326008023750382464010028e00a320100540a20048c802a31440400401543814620200a9582631010a540a561880802a38028c8024550984004011ba81420023980542631048c90ca134284004015
  | 5, 0, 13 => 0x398c12011daa3c0a090780549005048c852a07028c80429509a38123200a81c0a28190054621000838aaa0518840042950980c620200a84c628d010a5468131882518a07028c85245503814121500a8141232148f940e8b0489002a070e82464015
  | 5, 0, 14 => 0x4c04c620200a8ac62100100542631010052ea133a04004015000141e0200a2580a091925540a091900528a0702824023b5098e838011ba84c62010715d40a93048c802a92188243801503a2c0a0200a84c62910e00547a05048c802a0702a4004015
  | 5, 0, 15 => 0x3182464011f28141232078a5426310b07002a000280c0401403814129f00a84c629e01005426030d00802a9d0282464295098c5380200a81c120c1900546813048c936a0702a680401502894123200aa1c263101005468131880532a2e098c404015
  | 5, 1, 0 => 0x3b074123200a81c0a320091540a03048c852a0751024640151a04c620950a84d401001005426311803c02a05048c8023e50398c640122a84c6267010a540a313380802a34098c40c2951a014620600a81c0a091908d516050483c02a05480241e015
  | 5, 1, 1 => 0x1580c123200a81c0a3200a9d468310483016a1301004ae37503814640200a81454091900540e052c8c802a07028254c015098c4200214a814621001005426314680802a10010046e555098c412a500a81d48091909940e631900802aa30282464015
  | 5, 1, 2 => 0x4c2001070dd4063101004aaa05048c81e0151a04c2411192814341001005468052e80802a0702aa4640150384c620600a81c12011d801426310100408a310780802555098c404015428d00a09530054264c1880852a05260c404015
  | 6, 0, 0 => 0x1a04c6209560058683104aac025560004c62670100541232008dca4aa61a04cfa323e0dd8ca1318840040161a0c412491a82d80034098c40c015188c820020095582631280c8040161704c6209190058263119004ae4561a04cfa85191f18263108004764560384c62092482d826310f8c802aa6
  | 6, 0, 1 => 0x1a04c3e32008dd826312c840023b60980c340919005868051897c640161882464012a8f98ec13188e8023b61a0c53402009558a21318858640161a04c3c32008dd8681a048c8e05561a04c620f01005826090800802376038146209190a582631048c8024e64184c627d191f180e054d02464016
  | 6, 0, 2 => 0x1a04c62020082d8681318964040161a024646a0080182631048c95c0161a04c6230190058000501824640151882464292aaa980e05048e8640165681462091900586814188c8024561a04c620913805826311900802576098c4129e190058263108008023b61a0c4fa88191f1868131897c64296
  | 6, 0, 3 => 0x2b04c621e1900580a310480476aa6098c562100100588c13188241e0160004c6210010054681318928640161a04c62092482d8681318ac004016098c412011d8f98680557824640160381412320089986813188c8c00161a18c6209190a580e31190048a5561a04c3409380ed80e13048c802006
  | 6, 0, 4 => 0x1a014340919099868135a0c4f20161a0146209190a5868131880802a765984c62011d91581232008dd645561a04c5a320100586809190a46e5561a024dc320080180e9218824640161a04c0631010058263133824642960381412321200586814188c804016098c412291daa980a313382464016
  | 6, 0, 5 => 0x1a0c4d2091900586813188c802b861a118263154805826310483c040161a04d203100839868b71882464296098c4120f0082d89031048c802556038c46402009558681318ad802a765a84c62091900586813188c8520e61a0246a741900586805188c8020e60384c62011d91582631048c852b26
  | 6, 0, 6 => 0x48c820011b95580e1318964023b6099401232008dd80e3402824023b60004c9831010055661318808023b65984c6259008ed82609008ec6eb26099410a091900586813048a476376098c5763200915868050480476376098c4121f08005868131884464026098c4123200ae997213048c802376
  | 6, 0, 7 => 0x6004c623a1900586813189f4380161a04c246e1900597e131882464016098c464100083997c131882464296098c4123200af5826b418840040160384c625a1900582631048c8202963284c1210008dd80a31048c8200161a0157809190058901318824023b60384c6202008ed8681318aa4020b6
  | 6, 0, 8 => 0x38141232008a58681318a68020e61a1ac62320100582831048c802aa60982464012b8dd868312c8c8025560982420011d8dd8681318804764561a240126a009559881318824023b66184c6209190058260318824040161a04d202835005984131882464c160384c625c190058687818824023b6
  | 6, 0, 9 => 0x1a04c6209638058681318964023b61a0143409190a5868130d0c8e04561a0c4640153955826310800802706099306209190a580e0509824023b6029306209190058681318aac024561a014126a008ed80e0563024640161a04c620900b1580e131897c640161a04cbc310100580e05048c8023e6
  | 6, 0, 10 => 0x1a04c6279009f180e0564824640160382464011b9559661318824642961a04c625c19005966051882464016098c4642922aa9868131880802c863284c62090780586805049b8023b6028c4640122aa982631048c80204618824640f00955868131896864016098c46401228f98681318808023b6
  | 6, 0, 11 => 0x1a0c552320095586805048c8ba0161a0141232008f982631658c802aa61a0c41235190a58003802824640151a04c3432011c180e13188c8020e61a04c62b1010058ac13188240401609b286209008ed868131882492c8609998620919005868131880476a760384c6209190a58681318aac04016
  | 6, 0, 12 => 0x9ad0dc3200aa9868131897c0c0161a0146401228dd80a311900802aa61a04c24323980595a1318824640161a04c620200b398ee13188259a3b65984c12011d8dd86831048c802cc63404c62091900582631140c802aa6028681232080058263119008023e63b84c620919255826310483c023b6
  | 6, 0, 13 => 0x1a2141232009558263108008027c61a04c62a9008ed868131882402cf62404c62320091580e34028c802456018c412320095586813188243829609a40620200aa9868051882438016098c802451bac986813190a48a3760384c12011d8dd826311900852aa6098c4fa100100580013188e838015
  | 6, 0, 14 => 0x98c82001228dd9a01318824640160980c6209008ed868130d024642661a04d2002008dd90631048c8025561a04c62ab2780582632010046eb261a04c6402148dd8680519008023761a04c6210010a586878188c8024561a01462100100582609190046e366098c412011daa986813140c802376
  | 6, 0, 15 => 0x1a01462093c8058263104aac02aa61a04d0a09008ed86813048c8e0d260280c12320800582631048c81a0162404c623201005826310487020016039dc0a09190058683104804765260284c1232008f9826311604004016240d00a091900580e34028c8040161a04d5e3200b4586813188c8020e6
  | 6, 1, 0 => 0x1a04d206a0091582631048c8860166a01c0a091900580e05098c8024564184c6209008ed826314d00802aa61a1e062320100586831048c8520061a014646a00915868051886c640161882464012ab4d868130480476376098681232382a98ec9218824640161a04c62093c8a58ec1318a4464016
  | 6, 1, 1 => 0x284c62100100580e0523024640161a0c4123200b658683144024023b60001c0a09190a540e05048c81e0161a04c6202009bd80e05048c802456098c412791e0058681318b6064d76098c82002008dd80e050d024640161a04c62d6010a58680504b54640161a0148809190058ec131d0c802376
  | 6, 1, 2 => 0x3814263201005826310484002df66f014620919005868134d00802376098c41210010a58263104840ba016028c412100100586805191a804016098c412103c8059ba1318824640161a04c623200b7180e136d824023b6098c412011db4d86813188c802da61a014627d191f186805370c802456
  | 6, 1, 3 => 0x1a0c4fc320100582609190a46eaa60381412320082d80e31048d4640160282464011baa98681318b80640162b04c6209008ed82631048c802726188246410008018263108008020e609b286232009158681318878642961a04d206a010058680518878640162401426091900582609190046e3e6
  | 6, 1, 4 => 0x1a04c6232009fd8681318824025461a04c62e11900586809190a46e5260384c62090e00582631048c8021760384c6401228dd8683101004165561a014dc32010058ea13188246401603814123200aa98ee13188c99a4561a04c621f190a5826311903c024561a014621f1900580e05048c804016
  | 6, 1, 5 => 0x1a0846232010058681318825c80161a0c4123200b8d826311903c04016098c43c32080058680518a08640161a0141232078058263108008023763b04c6216190058f031048c802aa61a0c4123200b8980031080080255509b28623201005868310492416556098c4fa32081f1868050d02464016
  | 6, 1, 6 => 0x3a900a0919005800131880802575048c820011b94986831190048a5261a04c626701005868e718824023b60980c623200915868e6098c4f20161a04c62e50100580e131900802376098c43e320800580e1318840040165984c62091900580e05048c802cd63b84c62320133582631190048aaa6
  | 6, 1, 7 => 0x98c4640200aa98680518824523b6098c4b23200aa986831048c802ec6098c492100100582690049a802aa61a04c62eb010059721318824642961a04c620200ba980e1318824f2016098c5d2320100587031048c80255602ae462091900586813428c80245602824646a00aa99d0131882464016
  | 6, 1, 8 => 0x980c62320100586209190405255603bb862091900580e132202464016098c4a009190a586805018246401609b6c1232008f986813189f464ed6028c4a0091900590613188c8024565a84c6209008ed868131882438016038c412320080186813188b0040b603814123f1900586813190048a376
  | 6, 1, 9 => 0x3815e40919005868f11882464016098c4206a0100586813428c8040160c04c62091900586831440c8024561c04c6209008ed9cc1318840040163284c6209080a58683119008025260284c1232078058ca0518824200163d04c62320100580a09370c802aa61a04c62f0010058263104bbc023b6
  | 6, 1, 10 => 0x98c41210148ed80a31048c802576028c41210008ed90613188c804016098c412107980586846098c4020e61a04c6402008dd86831008ec8a5561a04cb232008dd80e136d8c802456098c4640122b4d80e13189f4647c61a01464023980580e650282464016098c4640153aa9868093a0c802556
  | 6, 1, 11 => 0x1a04c6401538dd8000731824640151a0c510320100586813049d0023b66a3c862091900580e05048c8023b61a04c62093c80580e131887c640161a04c62f4190058689218824023b6098c4dc10010058263133824040162b04c62320091586813188240c016098c412321495d80e131887864016
  | 6, 1, 12 => 0x4c621000839426091903c023761a04c62d601005868310100476556098c5523200aa980a1301824640161a0c4b2011d95580e136d8c804016098c4640200b4d868131886c6401609a00620919005826ca048c8023761a04dea310100586831048c8020061a04c6201058398682b18824023b6
  | 6, 1, 13 => 0x9a14123200aa98263104840040161a22c6209120058681318be4640161a014bc091900580e31048c8525561a04c627d191f19f01318824640161a04c62010729d868f7098c4040160001c0a0919005426311d0c802f661a04c9831010058ac13188c8040161a0506209190a58ee13048c99a376
  | 6, 1, 14 => 0x1a01462321491580e0518824023b61a04df8091900582831048c8200161a3246209190999661318824523b61a04c623200bed9660518824023b67d04c620919005868131887c640160982464011baa98263104ad8200161a04c627d3c9f18681318924164561a0155e320091586813548c802376
  | 6, 1, 15 => 0x1a0146228190058681318a08640161c04c6232009158681318b2c642960381568091900586209008ecaaaa6098c42002398058681318924040b61a04c625f008ed82631778c8024561a04c622c191f18ec34098c4f20166004c620908005868131880802fd60384c6209148ed82603048c802376
  | 6, 2, 0 => 0x3b8d03a09190058688b028c404016098c464101491580a3119040024561a04d2031010a58681a048c8020061a04c62fe190a586805480c4040161a0c46401071558686318824023b61a2210a0919005868135a1b8642961a0146232010a590613048c8023761a04c6228190a58264c1882404016
  | 6, 2, 1 => 0x3b04c6210010058680518824023b61a04e020919005868133a0c8024561c04c6232010058680580024640162304c620200aa986809008ec6e5561c0d00a091900586892188c8024560982464011bb4d8263133824023b6098c4123200bfd82631778c804016098c440091900586888048c802376
  | 6, 2, 2 => 0x9ad0dc320800586813188c803046028c46410010058690318824640163b04c623a190a58ec05188e864016098c45032080058ac13048c80237609c0862091900586813188041c3b60980c123235005826310480476b26098c59632080058681318824523b61a0ac623200915826121884004016
  | 6, 2, 3 => 0x1a04cdc3200c1d868133a0c8040160980c126e19005868460980802376098c4a0093c8058263108008024161a2486232010058681318825562965f84c6232010058681318925520b609a40621001005826310100416aa61a0160c091900597c31048c8025563b84c620919415826311904004296
  | 6, 2, 4 => 0x99306228190058263177aa4640161a04c0401058dd8700509824640161a42026310100580a31048c852aa65f04c6209008ed8263104840023b61a0c4120c1900582631048c8523e61a04c629a010a580a31048c8023e61a014629a010058682b188c804016098c4124905aa9826314d19c04016
  | 6, 2, 5 => 0x231582631010058261a048c820706098c4123200c2d82690260c4040160004c2002008dd4263104aac200161a04c1249058dd86813188c8030a6098c4fa50191f186805188253e0160384c6232149158681318c24640160384c62090a80580e053e824640161a0141232009bd80e05188c802456
  | 6, 2, 6 => 0x384c62281900596631048c8025560982464291bac98a20702824640161a01462091908d868131682464016188c802452aaa98681318808031061a0141232148dda1e131882464016038141232009f1826314d040040161a0c4123200c3986813048c8030d61a014123214c3182631048e838016
  | 6, 2, 7 => 0x9824e83200aa987a1318824640161a01622091900580e13480c4040164784c62090780582609778c8023761a18c6232009158901318824642961a04ce8a91900580e13188c8042961a0143409008ed8681318824931063284c621f0800580e05188c804016038d00a09190a58264c18824023b6
  | 6, 2, 8 => 0x1a0146232009158683104870025561a04c623200c4986832009146e5565984c6209008ed8623201004aaaa6098c4ce3200915868a21882464016038141216190058687818824642963b84c625f19005926131882464016098c4023b22aa980007048c80200503814123200a5585631048c802aa6
  | 6, 2, 9 => 0x4b04c62091925580e05048c820016098c4123200c5582631048c8029461a0c41235008ed868a418824642661a18c62320100586813189f465146098c4640122ac98260919040523761a04c62321491580e1318824023b6028246410008dd8681318c4c640161a04d40320100586813188242a016
  | 6, 2, 10 => 0x1a04d2009350a580e0509824642961a0c804011b95586813188a064016098c4ce3201005800131887c200151a04cbc0900c6186813008ec8a3761a0141232350a5826310100476aa6098c4b2011daa986813188c80c0161a04c620200c5d800131883c040151a04c123200c5986892048c802376
  | 6, 2, 11 => 0x98c43810010058263119040024561a04c62098d00582631048c99b1960384c629a0100586813480c4040161a04c62fe190058ec13188e838016098c4640200ac986813188c8042963c0c41232080058263112824640161a04c6259190a586805188c8040161a1ac620919005868051896464016
  | 6, 2, 12 => 0x2b2862091900586813188c852a768f04c62320091586805188c802a761a04c04011d8dd868138e824650c61a04cb2011d8dd93a1318824642961a0141216190058691c188c8024564184c627d1900586805049b8642961a04c620200c6d86831049e4025565f04c6232009158688b098c404016
  | 6, 2, 13 => 0x5f04c6232010058263104925de0b61a04c62099080582690188241e016900c4123200aa98263119040040163b814620919335826312c8c820016098c41232078a58269004840d4016028c4123207805a3e13188c8024564b01c0a091900580013018c40401502824641035005826ca1882464296
  | 6, 2, 14 => 0x1a04d20315480581232008dcaaaa6098c4641000a9d8681318aa464296098c41232008f98681318a68040161a01462a919005868132f8c8023761a014343200915826310800802296188242002009558264c188c80245602824dc32080058683104804760061a0c4fa323e15580e13048c852376
  | 6, 2, 15 => 0x1a014bc09008ed96613188c8024561a04c63280100586813189f4f83b6098c46401072a9a4e131882464016098c412811900586813188ca4d256098c4123214aa980e4002824640161a04c63240091580a31048c802aa61a0c43e32009558000702824023b51a04c623291805868131882403226
  | 6, 3, 0 => 0x1a01434320100592c3402824640165184c62091900586831048c8525269481c0a09190058681318878023b61a04c62094f8058ec131898864016099306232010058263104808025760384c6232009158260318824642961a04c12493a02d80a03188246401609a4098093500580e050492464016
  | 6, 3, 1 => 0x1a04c6210008398681318824642360384c62095300586813188c8032b603815cc091900586813048c852376098c55232080059921318840040161a118620912005868131887c023b60999c1232008dd86813428246429609824023b1baa980056098c4040159504c621001005868311a8c802456
  | 6, 3, 2 => 0x1a04c6209974b580e13188c804016098a86209190058692c18824640160384c6259190058263104aacc2016038d00a091900582609779d0640161a024023b1b9498681318870024565984c6232010059061318824642961a04c6401070dd82631048c9080165984c625919005906051882464016
  | 6, 3, 3 => 0x29586209190058ee1318824380161a04c04011b9bd8260919040023761a04c621c0100580e13188c802a766204c6209190058681318826600161a0c412291d95582685048c8200160384db609190a582631048c852d36028c4123200b4d8683144024642961a04c62096b4bd868311a8c804016
  | 6, 3, 4 => 0x1a0148c310100586831190048a006000141232008f946813189f4650561a04c62095300580a1a048c802aa61a04c622c191059721318824023b61a04c627900915826ca048c8023e61a04c63320100586805048c802d26438146209190058ac1318824642961a100623f1900582631048c803316
  | 6, 3, 5 => 0x1c0a32009154680504cd4640160384c62a919005868e6188fc640164781c0a091900586813049a8031b61a04c63341900586805188244e0161882420011d95586813188ca66016098c4a009008ed86813188c8040161a04c6259190058263104840020e63b84c62100100586846098c404296
  | 6, 3, 6 => 0x1a01462092482d8263108008024561a04c623200a9d8683119008020061a04c6219190058261a18840040161a04c627d194d980e05048c8020061a04c625900b7d868131897404016098c474320e005868131880816296099301232008dd8680518808020b61a04c627901005868311aaa464016
  | 6, 3, 7 => 0x98c41233190058681318c24023b6001200a091900540007028c804015098c4121c00aa996613048c8023765984c6209080058681318cdc023b6098c412320780582632009146eaa6098c56c100091588c1318840040160004c6210010a54263104804ae3b600014621001005468051892864016
  | 6, 3, 8 => 0x1a04c633a190058263104924200b6098c804011baa980e3144024640161c04c6209190a58681318aa4640161a0506209008ed80a091900555396098c412ef190a580a3104bbc640161a04c624f190058263108008020b6098c4123200ce1868091a8c8023761a0c802451b949868780d02464016
  | 6, 3, 9 => 0x98c4127900aa99801318840040161a0c804011b94980a31048c8202960980c6209190058681318824033b6098c4128d190a580e760282464016098c47209190058681318808032d61a0c464292295580e3104804765560980c6210010058681318824580b61a04c121c008dd966310480476556
  | 6, 3, 10 => 0x1a0c450320095586805048c8034160381520091900597213188c8024561a04c1274190a582631a0040040161a04c2002008dd86831658c802556188246401002a98689218824642961a04c883101005868139f8c4040161a04c633e190058681318cf4640161e84c6209008ed8681318cf0023b6
  | 6, 3, 11 => 0x98c41210a280582631280c8024561a24062020095580e46098c4040161a04c620200d118681342824f20161a0c46402149559061318824640161a2d0dc320095586943098c40401603a2c0a091900580e131883c040161a04c62291d9158680518804764561a0ac6209190a58681318d0864016
  | 6, 3, 12 => 0x5c84c6232010058263104840034a61a04c6228008ed86809190046e0060384c6230190058681318824174965984c620900bf58681318826900161a04c62cb008ed98013188ca8e016a304c6209008ed8ca1318840024561a04c620924d11826313e8c8f8aa61a04c1279008dd86232080048a556
  | 6, 3, 13 => 0x1a04c623200d4182631048c8034f6038d0123200801826093a0c8200161a04c634e190058681318808523b61a04d686e008ed80005048c81e0151a04c6259148ed8680518808023b61a0146259008ed86813188c8f94d6098c43c3200aa9a9813188c8034b6098c4123200b4d80e1318808020b6
  | 6, 3, 14 => 0x158c41232080058683144024f2016
  | 7, 0, 0 => 0x1a04c623201004f8e34098c4123212005c00342304c620200b0d0271d18824640171a04c6209008edfae340a04c620919005c68135a02464011bb8d026315e024640171a04c6209190044cec9098c4123208005c6813189f4640200b8d02631048c803197038d026310480476e002b04c620919005868310492464012abacc681318824023b7
  | 7, 0, 1 => 0x1a0c4126e19004aae34098c412320e005c6813188b0640200b8d02631048c803527000d026310100416c34098c4641000915c681318988123200b81c2631048c8023e70384c62091900452e771a04c6209190a5ea234098c4123200b9dc68051882464017948d026310480476e34098c41249008edc2631048c802705538d06209191a802557
  | 7, 0, 2 => 0x1a1182631048c852e34098c4641001005c6805230c4123200b800680518824642961a04c6209190a48ae34028c4123200915c681318cc8123200b8d0261a18824642971a0143431048c802e000004c6210010055a834028c4123200b8d00a13188c802457000d026310492416c34098c4126a008edc68e6098c412011db8d02609190046e6f7
  | 7, 0, 3 => 0x1a04c6209191e402e131882464013e2a9c0038098c4123200b0d02631048a0640171a04c6209190069ae340284c623201005c681318b2c123200b800263104bbc6401603b242631048c802e34098c4123200cbdc681318b6c12011db8d02631049b8023b71a04c6354048c802e77098c4123208005c26313e82464015538d02631048c803537
  | 7, 0, 4 => 0x1a01462091900554e001a0c464012295586813188c804010738d0269018824040170986862091904002e34098c4123293005c68131882464016fb8d0267d42824640171a04c62091900852e3409ad0126e19005c681318824645d00b8d02631048c8023e71a04c62091900452e34098c41232058a5c680518824640200b8d00a31048c8020b7
  | 7, 0, 5 => 0x3b04c62091d0c802e83098c41232009f1c0034098c4023b22b0d0627d4402464017000d05631048c802c340982464013e0ddc003409824e83200b01c6813188c8024572304c62091904002e34aa84c620919005c001318824641014b0000a31048c8200161a04cfa09190046ee34098c46401228ddc681318824642955384c62091904002457
  | 7, 0, 6 => 0x284c62091900554e13018c4123208005c0e77098c4123200b8d148051882464017948d02631190048ae481a04c620919005c0e34098c4640200b8d02631248c8024571a04c1232008dd64e34098c46402008ddc2631048c8200200b84c620919040020b71a04c62091933452e001a0c46402009558680518824640166b8d254131882464017
  | 7, 0, 7 => 0x1a04c1232080046ee0709868620919005c681318825aa3200b8d0264418824640171a04c62491900802e3409cfc620919005cec341882464012abb500e1318824640171a04c6232350048ae347304c623200915c681318824642960b8d00a31048fc64017000d026310100476c001a04c6259008ed8681318a68120200b8d02631048c8032d7
  | 7, 0, 8 => 0x1a240620919004aae651a014620919005c6813189b8640122b8d00a13048c802377039182631048c802e34098c4123200d11c6805790c4123200b8d02690188a0640170001c2631048c852c34a184c620919005c0e1318824640f00b8000e051882464016949dc2631048c802e07098c4123200915e5234098c4640200b84c6209a00c820017
  | 7, 0, 9 => 0x1a01462091900476e07098c4123201005c68131882464f300b81c2631048c8020b7098c41232008dd54e771a04c620919005c6813ab0c4123200b8d026b4189f464017000c412320095554c761a04c6209008edc0034098c4be3200b01c680509824640171a04c62323500802e347304c623201005cca34098c4123214b8d026316d8c802457
  | 7, 0, 10 => 0xd01232008dcaac34098c492a919005d8434098c4123214b800263133824640160004c6209008ed54c3409868620919005cca1318824641000bb50681318824640171a04c620919006aee34098c5b63201005c6813189b8640200b81c2631048c802aa71a04d20310480476e343c04c620919005c0034318c4123200b0d02631048c8523b7
  | 7, 0, 11 => 0x1a04c6259048c802e001a04c12011d8dd86813188c8024568b8d2b0131882464297098c412320800476e071a04c1232008ddc680509824646a00b81c2631048c802cd71a0c5340919004aae001a04c6232008398001318824640159304c6209248c802aa7000d02631048c852c34098c4123207805c0034028c4123200b0d02631048c802457
  | 7, 0, 12 => 0x2f82631048c802d291a04c1232008ddc263158824641000b8002631048c8200161a5682631048c802e34098c5600919005c6813188256c3200b8d026314d024023b71a04c1249190046ee340284c126e19005c6959098c4640122b84c6209191a802aa764ae42631048c802e34098c4123201005dcc131882464015538d02631048c8020b7
  | 7, 0, 13 => 0x418d02631048c802e34098c5b009190a5c681318826803200b8d02631048c852d771a04c6232011cc02e073284c620919005c6846098c43c3200b8d026311900a8e0171a3982609190046ee3409ad06209190a5c68131882474011db8d00ab41882464017600d02631048c802e34098c4123200a9dc2631049b864015538d026031882464017
  | 7, 0, 14 => 0x1a04c6209191c052e34098c4123200c95c26b418824641000b8d02631048c802d371a04c62091f8c802e3409a40623200915c681318825523200b80068050d024640160384c62091900476e0009930620919005966131882464011db8d148131882464017a60d02631190048ae34098c4fa32009f1c6813ad8c4123200b9d86813188c802457
  | 7, 0, 15 => 0xaf0d02631048c802e3418824640114955c6813578c4640122bd74681318824640171a04c62320100482e3409978620919005c6813480c4640200b994681318824640170001c2631048c802c3409d70620919005c681318824640183b801661318824640163b1dc2631048c802e00098c4640122aa986813090c4640200b9d86813188c804017
  | 7, 1, 0 => 0xd026310800802c34098c4123200d81c681318824023b6fbb08681318824640171a04c6209008a476e131882492ef19005c68131882464016438d02631048c8035f71a04c627d048c852e34028c4fa0919005c681318a68640122b8d02631048c8023b7000d026310487002c13188246410009c1c0034098c802451bb00026311900802aa6
  | 7, 1, 1 => 0x1a04c6209008ee30e13189f4123208005c6813188246401673800681318824f20161a5602631048c802e34098c5343201005ec234098c4123200b9d82631048c802aa71a04c62b1048c802e0709ad0620919005c6813188e8640122b8d02609190046f4171a04c6209191f052e001a04c6402008dd868051882464013e38d0263104aac64017
  | 7, 1, 2 => 0xd026313e8c8f8c34098c41232080a5c680518824641000b8d0263104808020b7000000e05048c802a13188246410009f1cec340982464011bb8d1921318824023b71a04e0031048c802e34098c4743201005c7034098c4123200b8d02609249d064017000d062091900400c13480c4123200aa9cca34098c43e3200b8d08c131882404017
  | 7, 1, 3 => 0x98c534091900554e347304c627d19005cee341882464012ab80068131887c640161a04c62d8048c802e000982464011baa9868131882464016bb8d027631882464017000d026310f0c802c340284c6209190a5c681318826c43200b800263104840040161a04d6831048c802e3409a401232008ddc6813830c4123200b8d0263104804772d7
  | 7, 1, 4 => 0x384c620919004f8e3409a681232008ddc68131882464298638006831048c8525561a04c6232930048ae34098c4640114915c6831048c802452ab9dc681318824023b70284c62091904002e340d0c4123200955c0e13189f4123200b8d02631048c8026f71a04c620919005daf641a04c620919005c681318825ac3214b8006809190046e526
  | 7, 1, 5 => 0x1a04c62320100452e3418824640200955c0034028c412011db0d0620919004165571a04c123a190046ee3409c44620919005c681318824023b22b801721318824640161a04c34310480476e071a04c6209190a5c0e34028c4123200b8d0561318824640171a04c6209488c802e510384c620919005c681348024646a00b8d02631048c852377
  | 7, 1, 6 => 0x98c4123200aaaa4f291a014620919005c0065098c4121000b0d026901882492017098c41232080046ee34098c4fa0919005c681318824923214b8d19213188c802457000c4123208004aac34028c4124919005c001318940123200b01c263104858640170384c6209190052ae342304c6209008edc6840028c4123200b800681318824523b6
  | 7, 1, 7 => 0x38142631048c802e34098c41232350a5ca234098c4123200b8d1cc1318824642971a4a826311900802e34098c6ca0919005c681318824023b5538d00ae618824640171a04c620919004f8e34098c4fa093c805c681318825ca3200b8d0263104808023b70384c62091904002e34098c41201058edc68131896412011dbca468131882464297
  | 7, 1, 8 => 0x1a04c6209b30c802e34098c4be0919005c6813188242c3200b8d02631048059a3b71a04c62db048c852e34098c4126e190a5c68131882464014ab8d02631048b0640171a04c340919004e0e1318824923208005c68131882464eb00b8d02631048c802ea71a32426311900802e34098c4123297005c00131882464012bb000263104840023b6
  | 7, 1, 9 => 0x2cc26310480476c3409868623200915c6813048c802291bb84c6209370c820017328d0620919004aae761a04c627d19005d7c34098c4123200b8000e31048c8025561a04c620919005ece771a04c623200915d2c07098c4123200b84c620919040d40177304c62091904002e001a05062091900582631048c802295538d026317802464017
  | 7, 1, 10 => 0x384c6209248c802e34098c4640122d2dc68132f0c412011db994681318824023b71a04c62096b0c802e34028c4123200801c6846098c4640122b8d062091900476557000d02631190a48ac000384c6209008ed992131882464015538006805188c8024561a04dea31048c802e34098c4123200839cee34098c4640200b8d02631048c803497
  | 7, 1, 11 => 0x1a04c62b6190048ae342304c623201005c6813188c802455538006813188c804296000d026b4370c802c346484c1232008ddc0034028c4640200b0d0263119008024571a04c62320082c8ae001a04c622819005868130d0c4640200ba58681318824640171a0c412491a8c802e347b84c620919005e5207098c4123200b800681318b2c64016
  | 7, 1, 12 => 0x1a04c6209248c816e77098c4123200aa9c6813188c80401553800ec13188e8640161a04c623200b348ae342004c620919005ece34098c4123200b800681318824023b61a04c62320100416e34098c4640122a9dc26313e940123200b81c681318824640170004c6232080048acb31a04c620919005c003409a40620200b01dcc131882464017
  | 7, 1, 13 => 0x4c6209190047cc3445814620919005c0034098c5340200b04c3431048c802aa71a04d2031048c852e3402a40620919005c00340986812323833006813188c8040171a2d0620919004aae34098c4123200b49c0034098c412ab00b0d00a130d024640173b0d02631048c852e00098c46410010058681318824923200b9d868051882464017
  | 7, 1, 14 => 0x1a5a42631048c802e34098c41232a2805c0007098c4640122b0d0263104cd4640171a04d68310480476f681a04c620919005cec1318824641000ba3c0e1318824640172304c62091900554e00098c4123214aa9800051882464015531dc6813048c802377098c412320091554e77098c4123200b35c6813188c8024592b8d026311900802cd7
  | 7, 1, 15 => 0x1a04c6232008ec8ae00038d00a0919005826314d19c123200b8d08c13048c8023770004c1232008dd64c001a04c1232148dd800340282464011bb0d02631048c8034a71a0c41232009c0aae34098246401228ddc2631048c8040155384d2031048c820017098c412320082d54e34098c4123200c51c68130d02464011bb9946813188c802457
  | 7, 2, 0 => 0x1a04c1232008dd54e34098c4123a190a5c680518824743200ba3c68131882464017098c4123200aaa72e001a1e062091900586813048c804011bb8d0260919004163771a04c62090800802e34098c41201380edc6908098c4123200b9946813188c8040171a04c629a048c852e002404c62091900580007098c4640200b0d00a314d02464017
  | 7, 2, 1 => 0x1c0a13048c802c34028c4123212005c68138e8c4123214b8006805048c8d40161a04c62091900620e1318a68123208005c0e76098c4123200b8d00a31048c802267231582631048c802e34189f4123200955c68131882464010038d0263119008023b71a04c62591900476e1348130620919005c0013048c820011bb0006813188c802456
  | 7, 2, 2 => 0x1a04c6209009f076e34098c4121e19005cca131882464015538006805049b8640161a04c627d048c8f8e761a04c62090e005c6813189f412011db8d02631048c8034170384d2031048c802e001a04c62320100580034098c4b23200b000681348024d40161a5642631048c802e341882464013e155c2631048c802aa69b8d02609190059a377
  | 7, 2, 3 => 0x1a04c62092480416e651a04c1232008ddc00070982464011bb53068131882464017098c41232008ed54e003b84c62091933586813090c4123200b8d02631048c8031773b0d02631048c802e00098c412320780586813188243e3200b8d08c1318824920171a04c62099700476e0009b28620919005868135a0c4640122b8006813188c802a76
  | 7, 2, 4 => 0x384c62091d0c802e340982464011d8ddc68131882420011db8002631048c802aa61a01462091900452e34098c4640138115c68131882464018db8d02631048c8024171a22c2631048c802e001a04c62a9190058ee34490c4123200b81c26314d02464017098c4123200aaabee3409a40620919005c68135a0c4640200b8d02631048c8532f7
  | 7, 2, 5 => 0x38d0620919004aae34098c4fa3200915c681318a68123200b8d1921318824642971a0159231048c802e341882464011b955c2631048c8200114b801061318824640161a04c6209190060ae001a04c1232008dd86813188c804013838d026af18824640171a04c1232008dec0e001a04d0a091900586805098c412011db80026031882464016
  | 7, 2, 6 => 0x681318824023b1bb8d02631048c8036a71a04c6232009f08ae34098c4123200cd9c003418824023b2ab0000e136d824640160004c620919005a6c34098c4123294005c26b41882464015538d1ee1318824023b7
  | 8, 0, 0 => 0x1a04c62091900476e651a04c620919005c0007098c4123200b0d02631048c802cd70004c62091904002c34098c4123200aa9c681318824640200b8d02631048c8020b71a1182631048c802e001a04c6209190a580034028c4123200b0d02631048c8024571a04c3431048c802e771a04c620919005c68c9098c4123200b8d02631048c802297
  | 8, 0, 1 => 0x1a04c6209370c802e34098c4123235005c68e6098c4123200bca4681318824640171a04c6209248c802e001a04c6209008ed80e34098c4123200b8d02631048c802377000d0620919004aac340284c620919005c681318824641000b8d02631048c8027c71a04c627d048c802e34098c41232009c1c68135a0c4123200b80068131882464016
  | 8, 0, 2 => 0xd02631048e8640171a04c629a048c802e001a04c1232008dd800131882464015530d0269018824640173b0d02631048c802e001a04c62320100580034098c4640122b0d026316d82464017
  | 9, 0, 0 => 0x68131882464016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc0f8000000000000000000000000000000000000000000000000000000001c00380600000000000000000000000000000000000000000000000000000fffe007fff800000000000000000000000000000000000000000000000000000ce723be7fcfff000000000000000000000000000000000000000000000000000f9bfc47c0f8000000000000000000000000000000000000000000000000000000001c0038060000000000000000000000000000000000000000000000000000000003b80001ff0000000000000000000000000000000000000000000000000000001ff80007ff
  | 0, 1 => 0x318dc41803000000000000000000000000000000000000000000000000000000fffe3ffc7f9ff000000000000000000000000000000000000000000000000000318dc40000000000000000000000000000000000000000000000000000000000318c001ba3000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000318dc41803000000000000000000000000000000000000000000000000000000c631f863cc7c0000000000000000000000000000000000000000000000000000318dc40000000
  | 0, 2 => 0x6403b83f07ff000000000000000000000000000000000000000000000000000c631f8600c000000000000000000000000000000000000000000000000000000318dc41b83600000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000ffc0007ff0000000000000000000000000000000000000000000000000000000f83fc07f8fe0000000000000000000000000000000000000000000000000000000003b80001ff000000000000000000000000000000000000000000000000000318dc40000000
  | 0, 3 => 0xc631f80380600000000000000000000000000000000000000000000000000000c601c063c0600000000000000000000000000000000000000000000000000000fffe007c0f800000000000000000000000000000000000000000000000000000318dc40380600000000000000000000000000000000000000000000000000000c631c063cc600000000000000000000000000000000000000000000000000000f83e3bfc0f9ff0000000000000000000000000000000000000000000000000000001c00380600000000000000000000000000000000000000000000000000000ffcdc47c03000
  | 0, 4 => 0x318c001ba303c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdfc780f000000000000000000000000000000000000000000000000000000318c001ba3000000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000001c00380600000000000000000000000000000000000000000000000000000ffc0007ff0000000000000000000000000000000000000000000000000000000f1bdc4600c000
  | 0, 5 => 0xfffe007c0f800000000000000000000000000000000000000000000000000000ffffc47c0f800000000000000000000000000000000000000000000000000000f83e007c0f8000000000000000000000000000000000000000000000000000000001fb83807ff000000000000000000000000000000000000000000000000000ffcc007ff3000000000000000000000000000000000000000000000000000000ffbffc7c0f800000000000000000000000000000000000000000000000000000ffffc47fffe00000000000000000000000000000000000000000000000000000c031c0638c600
  | 0, 6 => 0x7c1ff83f07ff0000000000000000000000000000000000000000000000000000181c400000000000000000000000000000000000000000000000000000000003180001ba0000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000318dff9803000000000000000000000000000000000000000000000000000000318dc41ba363c000000000000000000000000000000000000000000000000000f83e007c0f800000000000000000000000000000000000000000000000000000c631f8638c600
  | 0, 7 => 0xc6300063cc00000000000000000000000000000000000000000000000000000000000003f07ff000000000000000000000000000000000000000000000000000fffffffc5f9c30000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000ce723be45c9c3000000000000000000000000000000000000000000000000000c631f80000000000000000000000000000000000000000000000000000000000c631fbe00c000000000000000000000000000000000000000000000000000000ffffffe00c000
  | 0, 8 => 0xf1bdc40000000000000000000000000000000000000000000000000000000000ffcdc47ff363c00000000000000000000000000000000000000000000000000039ce079c3383f000000000000000000000000000000000000000000000000000f83e007c0f83c000000000000000000000000000000000000000000000000000318dc400000000000000000000000000000000000000000000000000000000000843c38790e030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffff87ffffc0
  | 0, 9 => 0x1c0038060000000000000000000000000000000000000000000000000000000000003a063c000000000000000000000000000000000000000000000000000c631f80000000000000000000000000000000000000000000000000000000000f9bfc40000000000000000000000000000000000000000000000000000000000c631c3e3cc63f000000000000000000000000000000000000000000000000000c6303863cc1c0000000000000000000000000000000000000000000000000000318dff9ba37ff000000000000000000000000000000000000000000000000000ffffff9803000
  | 0, 10 => 0xce723bfffffff000000000000000000000000000000000000000000000000000ffcdc40000000000000000000000000000000000000000000000000000000000003fff800ffff000000000000000000000000000000000000000000000000000ce723bfc7f9ff000000000000000000000000000000000000000000000000000fffffffc0f80000000000000000000000000000000000000000000000000000007c00003f0000000000000000000000000000000000000000000000000000000ffffffffcffc0000000000000000000000000000000000000000000000000000c631fb8000000
  | 0, 11 => 0xc631fbe3cc7c0000000000000000000000000000000000000000000000000000fe7e3bfc5f9c3000000000000000000000000000000000000000000000000000300c00180303c000000000000000000000000000000000000000000000000000c631fbe3cc7c0000000000000000000000000000000000000000000000000000364c3b98531c3000000000000000000000000000000000000000000000000000c631f8600c1c0000000000000000000000000000000000000000000000000000ce73fbe7dcfc3000000000000000000000000000000000000000000000000000fe3e007fcf800
  | 0, 12 => 0xf7bdfc0000000000000000000000000000000000000000000000000000000000fe3ffbfc0f800000000000000000000000000000000000000000000000000000ffffff9ba363c000000000000000000000000000000000000000000000000000c631f81c3383f000000000000000000000000000000000000000000000000000fffe007ff0000000000000000000000000000000000000000000000000000000c631fb80001ff000000000000000000000000000000000000000000000000000318dc400000000000000000000000000000000000000000000000000000000000001c00380600
  | 0, 13 => 0x181c403a063c000000000000000000000000000000000000000000000000000c03000600c00000000000000000000000000000000000000000000000000000039ce3c1c339c0000000000000000000000000000000000000000000000000000f9be007faf800000000000000000000000000000000000000000000000000000ffc0007ff0000000000000000000000000000000000000000000000000000000300c001803000000000000000000000000000000000000000000000000000000c6300063cc000000000000000000000000000000000000000000000000000000fffffffc0f9c0
  | 0, 14 => 0xffffff80001ff000000000000000000000000000000000000000000000000000ffffffe3cc7c0000000000000000000000000000000000000000000000000000fffe3bfc0f800000000000000000000000000000000000000000000000000000300c001803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067fcfff000000000000000000000000000000000000000000000000000fffdfc00000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 15 => 0x39ce07fc7f9ff0000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000c631fbe3cc7ff00000000000000000000000000000000000000000000000000000003800001c0000000000000000000000000000000000000000000000000000ffbffc0000000000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000001c0038063c000000000000000000000000000000000000000000000000000ffc0007ff0000
  | 1, 0 => 0xffffc4000000000000000000000000000000000000000000000000000000000000003bffffe00000000000000000000000000000000000000000000000000000c03000600c000000000000000000000000000000000000000000000000000000318dc40000000000000000000000000000000000000000000000000000000000ffffff80001c0000000000000000000000000000000000000000000000000000c631f863cc7c0000000000000000000000000000000000000000000000000000318dfc00001c0000000000000000000000000000000000000000000000000000f9bffffc0f800
  | 1, 1 => 0xffffffffafe3c000000000000000000000000000000000000000000000000000f83e0003f07ff000000000000000000000000000000000000000000000000000ffffc40000000000000000000000000000000000000000000000000000000000ce7200645c83c000000000000000000000000000000000000000000000000000ffffc47fffe3c000000000000000000000000000000000000000000000000000c1f007e03c03f000000000000000000000000000000000000000000000000000fffe3ffc7f9ff000000000000000000000000000000000000000000000000000c6000063c0000
  | 1, 2 => 0x6403bfffffff000000000000000000000000000000000000000000000000000fffffffc0f9ff00000000000000000000000000000000000000000000000000000003b80000000000000000000000000000000000000000000000000000000000000001ff3fff000000000000000000000000000000000000000000000000000ffc03bfc00000000000000000000000000000000000000000000000000000000ffc0000000000000000000000000000000000000000000000000000000000000c631f800001c0000000000000000000000000000000000000000000000000000f9bfc47fafe3c
  | 1, 3 => 0x318dc41ba363c000000000000000000000000000000000000000000000000000318dc40000000000000000000000000000000000000000000000000000000000fffffffc0f800000000000000000000000000000000000000000000000000000318dfc000000000000000000000000000000000000000000000000000000000007c1c403f0600000000000000000000000000000000000000000000000000000f7bdfc7bef7fc000000000000000000000000000000000000000000000000000f7bc3c786f1fc000000000000000000000000000000000000000000000000000ffc0000000000
  | 1, 4 => 0x318c04182303c000000000000000000000000000000000000000000000000000318dc4180303c000000000000000000000000000000000000000000000000000318dc4645c9c3000000000000000000000000000000000000000000000000000fffe3bffff9ff000000000000000000000000000000000000000000000000000ffffffe00c1c0000000000000000000000000000000000000000000000000000fffe000000000000000000000000000000000000000000000000000000000000318dff9ba37c30000000000000000000000000000000000000000000000000000000000000000
  | 1, 5 => 0xf9fe07fc3f83f000000000000000000000000000000000000000000000000000300c001ba363c000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000039cfc41fb3e3c000000000000000000000000000000000000000000000000000318dc41ba363c0000000000000000000000000000000000000000000000000000000007ffffff0000000000000000000000000000000000000000000000000000001f803807c0000000000000000000000000000000000000000000000000000084203fffffff
  | 1, 6 => 0xfffe007fff80000000000000000000000000000000000000000000000000000039cfc79fb3e3f000000000000000000000000000000000000000000000000000ffffff80001c3000000000000000000000000000000000000000000000000000fe3ff87fcffc0000000000000000000000000000000000000000000000000000ffffffe45c9c300000000000000000000000000000000000000000000000000007c1ff8000000000000000000000000000000000000000000000000000000000f7bdfc63cc7c0000000000000000000000000000000000000000000000000000c631f863cc7fc
  | 1, 7 => 0xffffff8000000000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000063cc7ff000000000000000000000000000000000000000000000000000c0303be00c1ff00000000000000000000000000000000000000000000000000039cfc780000000000000000000000000000000000000000000000000000000000000007fafe3c000000000000000000000000000000000000000000000000000ffc03b8000000000000000000000000000000000000000000000000000000000fffe07fc7f83f
  | 1, 8 => 0x300dc01b8363c000000000000000000000000000000000000000000000000000fffe007c0f800000000000000000000000000000000000000000000000000000ce723be04c1c0000000000000000000000000000000000000000000000000000ffffffe04c1c0000000000000000000000000000000000000000000000000000ffffffe45c800000000000000000000000000000000000000000000000000000ffffffffffe00000000000000000000000000000000000000000000000000000ffffc40000000000000000000000000000000000000000000000000000000000ffffff8380600
  | 1, 9 => 0xc6303be04c1c300000000000000000000000000000000000000000000000000000323b800c9c300000000000000000000000000000000000000000000000000000003b8000000000000000000000000000000000000000000000000000000000003fff80001ff000000000000000000000000000000000000000000000000000c631f863cc7c0000000000000000000000000000000000000000000000000000f83e007ffffff000000000000000000000000000000000000000000000000000ffc03bfff01ff000000000000000000000000000000000000000000000000000000000000003c
  | 1, 10 => 0xc631c063cc600000000000000000000000000000000000000000000000000000ffffc47fffe3c000000000000000000000000000000000000000000000000000300c3b98031ff000000000000000000000000000000000000000000000000000ffffffffff8000000000000000000000000000000000000000000000000000000000001ba363c00000000000000000000000000000000000000000000000000007c1c403f0600000000000000000000000000000000000000000000000000000380e001c03800000000000000000000000000000000000000000000000000000ffffff80001c0
  | 1, 11 => 0xc63038604c1c0000000000000000000000000000000000000000000000000000fffe3b8000000000000000000000000000000000000000000000000000000000ffffff80001c000000000000000000000000000000000000000000000000000039fe3f9c3f9ff000000000000000000000000000000000000000000000000000f83e00000000000000000000000000000000000000000000000000000000000039ce079c3383f000000000000000000000000000000000000000000000000000000dff80037ff000000000000000000000000000000000000000000000000000fffffc7ffffc0
  | 1, 12 => 0xfff2007ffc800000000000000000000000000000000000000000000000000000fff1f87ffc7c0000000000000000000000000000000000000000000000000000318dfc1ba37fc000000000000000000000000000000000000000000000000000318dc41ba06000000000000000000000000000000000000000000000000000000033ff800cfff000000000000000000000000000000000000000000000000000000fff8003fff000000000000000000000000000000000000000000000000000c631f867dcfc3000000000000000000000000000000000000000000000000000c031f8638c7c0
  | 1, 13 => 0x318dff8000000000000000000000000000000000000000000000000000000000ffc0007c0000000000000000000000000000000000000000000000000000000000003800001c00000000000000000000000000000000000000000000000000000031fb800c7ff0000000000000000000000000000000000000000000000000003180001ba003c00000000000000000000000000000000000000000000000000008420384108030000000000000000000000000000000000000000000000000000001fb8000000000000000000000000000000000000000000000000000000000ffffff8410803
  | 1, 14 => 0xfff23bfffc9c30000000000000000000000000000000000000000000000000000000001c3383f000000000000000000000000000000000000000000000000000ffbffc7fefffc000000000000000000000000000000000000000000000000000c633fbe3ccfc3000000000000000000000000000000000000000000000000000300dc01b83600000000000000000000000000000000000000000000000000000fffe000000000000000000000000000000000000000000000000000000000000fff2007ffc800000000000000000000000000000000000000000000000000000f1bdc47baf63c
  | 1, 15 => 0x7bef7fc000000000000000000000000000000000000000000000000000c631c063cc600000000000000000000000000000000000000000000000000000ce723b8000000000000000000000000000000000000000000000000000000000fe7e007c5f8000000000000000000000000000000000000000000000000000003fce3f9c739ff000000000000000000000000000000000000000000000000000ffffff800c9c3000000000000000000000000000000000000000000000000000c631f803807c0000000000000000000000000000000000000000000000000000ffffff80501c3
  | 2, 0 => 0x1c007803003f000000000000000000000000000000000000000000000000000f83e387c0f9c000000000000000000000000000000000000000000000000000000003b80001c000000000000000000000000000000000000000000000000000039ce07982303c000000000000000000000000000000000000000000000000000ffc0007fffe00000000000000000000000000000000000000000000000000000f83e007fafe3c000000000000000000000000000000000000000000000000000f9fe047c3f800000000000000000000000000000000000000000000000000000f83e3bfc0f800
  | 2, 1 => 0xffffff800fe00000000000000000000000000000000000000000000000000000003fff800ffff0000000000000000000000000000000000000000000000000000601fb83c07ff000000000000000000000000000000000000000000000000000f83e007c0f8000000000000000000000000000000000000000000000000000000000007fffe3f00000000000000000000000000000000000000000000000000039cc041c3303c000000000000000000000000000000000000000000000000000c631fbe3cc7c3000000000000000000000000000000000000000000000000000fffdfc7fff7fc
  | 2, 2 => 0x3800001fc0000000000000000000000000000000000000000000000000000181ff83a07ff0000000000000000000000000000000000000000000000000000000007ff01ff000000000000000000000000000000000000000000000000000ffffc7ffffe3f000000000000000000000000000000000000000000000000000c601f863c07c0000000000000000000000000000000000000000000000000000398e041c2383c000000000000000000000000000000000000000000000000000fe3ff87c0f800000000000000000000000000000000000000000000000000000000000000003c
  | 2, 3 => 0xffce078000000000000000000000000000000000000000000000000000000000ffffff9c03800000000000000000000000000000000000000000000000000000ffffc47fffe00000000000000000000000000000000000000000000000000000ffce007ff380000000000000000000000000000000000000000000000000000006403b80501c3000000000000000000000000000000000000000000000000000318dc4038063c0000000000000000000000000000000000000000000000000000000007fffe00000000000000000000000000000000000000000000000000000c83200640c800
  | 2, 4 => 0xffffff9c3380000000000000000000000000000000000000000000000000000039ce3f9c339ff000000000000000000000000000000000000000000000000000000003800003f000000000000000000000000000000000000000000000000000398fc41fa3e3c00000000000000000000000000000000000000000000000000039ce3f9c3383f000000000000000000000000000000000000000000000000000ce723be45c9c3000000000000000000000000000000000000000000000000000318dc41fb3e3f000000000000000000000000000000000000000000000000000ffc0007fff800
  | 2, 5 => 0x318dc41ba3600000000000000000000000000000000000000000000000000000ce723be45c9ff00000000000000000000000000000000000000000000000000000003b80001c3000000000000000000000000000000000000000000000000000ffce047ff380000000000000000000000000000000000000000000000000000039ce041c3383f000000000000000000000000000000000000000000000000000ffc1c07ff0600000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000318dc4000003c
  | 2, 6 => 0xce33f867ccfc000000000000000000000000000000000000000000000000000000003800001c0000000000000000000000000000000000000000000000000000c03038600c1c00000000000000000000000000000000000000000000000000000001fb838060000000000000000000000000000000000000000000000000000039ce079c3383f000000000000000000000000000000000000000000000000000f7bdfc1ba363c0000000000000000000000000000000000000000000000000000000007ff363c0000000000000000000000000000000000000000000000000003181c01ba063c
  | 2, 7 => 0xf9bfc41ba363c0000000000000000000000000000000000000000000000000000001f80380600000000000000000000000000000000000000000000000000000ce73f867dcfc0000000000000000000000000000000000000000000000000000ce73fbe3cc7c0000000000000000000000000000000000000000000000000000fffe3ffc7f9c3000000000000000000000000000000000000000000000000000c671fbe3dc7c30000000000000000000000000000000000000000000000000000000007c0f8000000000000000000000000000000000000000000000000000000000007ffffff
  | 2, 8 => 0x1c00000000000000000000000000000000000000000000000000000000000ffffffe40c8000000000000000000000000000000000000000000000000000003181c01ba0600000000000000000000000000000000000000000000000000000fffffffffffc3000000000000000000000000000000000000000000000000000ffc0007ff003c000000000000000000000000000000000000000000000000000c631f863c06000000000000000000000000000000000000000000000000000000601f803c07c0000000000000000000000000000000000000000000000000000318dff80001ff
  | 2, 9 => 0x1ba37ff000000000000000000000000000000000000000000000000000c031c0038060000000000000000000000000000000000000000000000000000039ce041c33800000000000000000000000000000000000000000000000000000ffffff9c3383f00000000000000000000000000000000000000000000000000039ce078000000000000000000000000000000000000000000000000000000000000000645c9c3000000000000000000000000000000000000000000000000000ce7200645c800000000000000000000000000000000000000000000000000000ce723be45c9c3
  | 2, 10 => 0xe07800383f000000000000000000000000000000000000000000000000000f83e3b80001ff000000000000000000000000000000000000000000000000000fff1fbfffc7ff000000000000000000000000000000000000000000000000000f7bdfffbef7ff00000000000000000000000000000000000000000000000000000003b800003c00000000000000000000000000000000000000000000000000000000000001ff000000000000000000000000000000000000000000000000000ffffffe3cc7ff000000000000000000000000000000000000000000000000000318c07982303f
  | 2, 11 => 0x63cc7c0000000000000000000000000000000000000000000000000000ffffff9ba37ff000000000000000000000000000000000000000000000000000ffffff800003c000000000000000000000000000000000000000000000000000fe3ffbffcffff000000000000000000000000000000000000000000000000000f9bfffffaffff000000000000000000000000000000000000000000000000000ffc0387ff01c0000000000000000000000000000000000000000000000000000ffce07fff383f000000000000000000000000000000000000000000000000000ffffc47fffe00
  | 2, 12 => 0xfffffffbef7fc000000000000000000000000000000000000000000000000000318dff9ba363c000000000000000000000000000000000000000000000000000f63df87bcf7c0000000000000000000000000000000000000000000000000000fffffffff363c000000000000000000000000000000000000000000000000000fe3ff863cc7c0000000000000000000000000000000000000000000000000000c6003863c01c0000000000000000000000000000000000000000000000000000fffffffff01ff00000000000000000000000000000000000000000000000000000003b80001ff
  | 2, 13 => 0x3fc4000fe00000000000000000000000000000000000000000000000000000ffcdfffff37ff000000000000000000000000000000000000000000000000000fffffffffc7c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff0fca9000000000000000000000000000000000000000000000000000b5adccd38a664000000000000000000000000000000000000000000000000000ffffb37fffd9b0000000000000000000000000000000000000000000000000004a523324f4bd7000000000000000000000000000000000000000000000000000fdbfddff0fca9000000000000000000000000000000000000000000000000000a529c8538a6440000000000000000000000000000000000000000000000000005ad67facf5bff00000000000000000000000000000000000000000000000000000004c8000264
  | 0, 1 => 0xb5adccdb0b4280000000000000000000000000000000000000000000000000005ad637ac759bb000000000000000000000000000000000000000000000000000b5adccd30a420000000000000000000000000000000000000000000000000000ffffb37fffd9b00000000000000000000000000000000000000000000000000010844c88a127c000000000000000000000000000000000000000000000000000b5adccdb8b66c000000000000000000000000000000000000000000000000000e739f873ce7c4000000000000000000000000000000000000000000000000000b5adccd38a664
  | 0, 2 => 0x2402200f0356000000000000000000000000000000000000000000000000000e739f8730e480000000000000000000000000000000000000000000000000000b5adccdb8b66c000000000000000000000000000000000000000000000000000fff9b27ffe592000000000000000000000000000000000000000000000000000ffc1227ff0112000000000000000000000000000000000000000000000000000fd3fd97f8fecd000000000000000000000000000000000000000000000000000fafefffdfffff000000000000000000000000000000000000000000000000000b5adcc8200020
  | 0, 3 => 0xe739f8538a644000000000000000000000000000000000000000000000000000e729e873ca744000000000000000000000000000000000000000000000000000ffffb37fffd9b000000000000000000000000000000000000000000000000000b5adccd38a664000000000000000000000000000000000000000000000000000e739f873ce7c4000000000000000000000000000000000000000000000000000fafefffdfffff000000000000000000000000000000000000000000000000000fd3fd97f8fecd000000000000000000000000000000000000000000000000000ffedeeff0b428
  | 0, 4 => 0xb5adccdbab67c0000000000000000000000000000000000000000000000000005ad6332cf599b000000000000000000000000000000000000000000000000000f7bdfcfb0f4a8000000000000000000000000000000000000000000000000000b5ad805bab4180000000000000000000000000000000000000000000000000005ad67facf5bff000000000000000000000000000000000000000000000000000b5adccdb8b66c000000000000000000000000000000000000000000000000000ffe9a27ffa512000000000000000000000000000000000000000000000000000f5bddcf30e4a0
  | 0, 5 => 0xffffffff0fca9000000000000000000000000000000000000000000000000000ffffffff0fca9000000000000000000000000000000000000000000000000000f83ed97d8fecd000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffeda27ffb51a000000000000000000000000000000000000000000000000000ffbffdff0fca9000000000000000000000000000000000000000000000000000a52980530a400000000000000000000000000000000000000000000000000000e539d8738e6c4
  | 0, 6 => 0x7c16e82f037600000000000000000000000000000000000000000000000000005814c8200020000000000000000000000000000000000000000000000000000ffc1227ff0112000000000000000000000000000000000000000000000000000ffffff8200020000000000000000000000000000000000000000000000000000ffffffff0fca9000000000000000000000000000000000000000000000000000b5adccdbab67c000000000000000000000000000000000000000000000000000f83e917d0fc89000000000000000000000000000000000000000000000000000e739f8738e6c4
  | 0, 7 => 0xe739b073ce58000000000000000000000000000000000000000000000000000000000000f0356000000000000000000000000000000000000000000000000000ffffffff5fdab000000000000000000000000000000000000000000000000000b5adcc82000200000000000000000000000000000000000000000000000000004a52332454983000000000000000000000000000000000000000000000000000e739f80200000000000000000000000000000000000000000000000000000000ffffffff0fca9000000000000000000000000000000000000000000000000000fffffff30e4a0
  | 0, 8 => 0xf5bddc8200020000000000000000000000000000000000000000000000000000ffedeefffb77e00000000000000000000000000000000000000000000000000018c6078c3183b000000000000000000000000000000000000000000000000000f8beddfdafefd000000000000000000000000000000000000000000000000000b5adcc8a01028000000000000000000000000000000000000000000000000000ad6bcb579ae470000000000000000000000000000000000000000000000000000000480080244000000000000000000000000000000000000000000000000000fffffb7ffffdf
  | 0, 9 => 0xe539d8738e6c400000000000000000000000000000000000000000000000000000000000a0254000000000000000000000000000000000000000000000000000f7bdfc8200020000000000000000000000000000000000000000000000000000fdbfdd8200020000000000000000000000000000000000000000000000000000bdef87df3bc3b000000000000000000000000000000000000000000000000000e739f873ce7c4000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffdb0b428
  | 0, 10 => 0x4a52337dfffdf000000000000000000000000000000000000000000000000000ffedee8200020000000000000000000000000000000000000000000000000000003edd800feed0000000000000000000000000000000000000000000000000004a52332c7599b000000000000000000000000000000000000000000000000000ffffffffffdbb00000000000000000000000000000000000000000000000000007c12202f0112000000000000000000000000000000000000000000000000000ffffffffcffed000000000000000000000000000000000000000000000000000ffffff8200020
  | 0, 11 => 0xfffffff3ce7e4000000000000000000000000000000000000000000000000000fa7eb37d5fd8b000000000000000000000000000000000000000000000000000b0acccd9ab67c000000000000000000000000000000000000000000000000000ffffffffcffed000000000000000000000000000000000000000000000000000b26ca2595b50a000000000000000000000000000000000000000000000000000e739f873ce7c4000000000000000000000000000000000000000000000000000ef7bfb77defc7000000000000000000000000000000000000000000000000000ffffb37fffd9b
  | 0, 12 => 0xf7bdfc8200020000000000000000000000000000000000000000000000000000ffffffff0fca9000000000000000000000000000000000000000000000000000ffffffdbab67c000000000000000000000000000000000000000000000000000e739f80e3181b000000000000000000000000000000000000000000000000000ffffb37ff0112000000000000000000000000000000000000000000000000000ffffffaef5bff000000000000000000000000000000000000000000000000000fdbfdd8200020000000000000000000000000000000000000000000000000000b52dc85b8b64c
  | 0, 13 => 0x5814c82a0274000000000000000000000000000000000000000000000000000e03890710e48000000000000000000000000000000000000000000000000000042107820c43c4000000000000000000000000000000000000000000000000000ffffb37fffd9b000000000000000000000000000000000000000000000000000ffc16a7ff0356000000000000000000000000000000000000000000000000000b02c80590b408000000000000000000000000000000000000000000000000000ffffb37fffd9b000000000000000000000000000000000000000000000000000ffffffffcffed
  | 0, 14 => 0xffffffaef5bff000000000000000000000000000000000000000000000000000fffffff3ce7e4000000000000000000000000000000000000000000000000000ffffffff0fca9000000000000000000000000000000000000000000000000000f83e917d0fc89000000000000000000000000000000000000000000000000000a02880510a40000000000000000000000000000000000000000000000000000000000024f4bd7000000000000000000000000000000000000000000000000000fffdfe82000200000000000000000000000000000000000000000000000000005816112c05889
  | 0, 15 => 0x18c607ac759bb000000000000000000000000000000000000000000000000000ffc1227ff0112000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000042107820c43c4000000000000000000000000000000000000000000000000000ffbffd8200020000000000000000000000000000000000000000000000000000ffffffd30a420000000000000000000000000000000000000000000000000000b5adccdbab67c000000000000000000000000000000000000000000000000000ffd7337ff599b
  | 1, 0 => 0xffffff82000200000000000000000000000000000000000000000000000000005ad67fd10a420000000000000000000000000000000000000000000000000000f83e917d0fc89000000000000000000000000000000000000000000000000000b5adcc8280264000000000000000000000000000000000000000000000000000ffffffa2c43e4000000000000000000000000000000000000000000000000000fffffb7ffffdf000000000000000000000000000000000000000000000000000f7bdfca2c43e4000000000000000000000000000000000000000000000000000ffffffff0fca9
  | 1, 1 => 0xffffffffafefd000000000000000000000000000000000000000000000000000f83e9100f0356000000000000000000000000000000000000000000000000000b5adcc820002000000000000000000000000000000000000000000000000000010844c88a127c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000e0f896f13e4b20000000000000000000000000000000000000000000000000004a52332c7599b000000000000000000000000000000000000000000000000000ffc1227ff0112
  | 1, 2 => 0x240227dfffdf000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005ad67fac058a90000000000000000000000000000000000000000000000000000000000cf1b5f000000000000000000000000000000000000000000000000000ffd77fff058a9000000000000000000000000000000000000000000000000000ffc1222ef0112000000000000000000000000000000000000000000000000000e739f822c43c4000000000000000000000000000000000000000000000000000fdbfddffafefd
  | 1, 3 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fdbfddae058a9000000000000000000000000000000000000000000000000000ffffffd30a420000000000000000000000000000000000000000000000000000f7bdfc82000200000000000000000000000000000000000000000000000000005d17112e05889000000000000000000000000000000000000000000000000000f7bdfcfbef7fc000000000000000000000000000000000000000000000000000529434a8651b8000000000000000000000000000000000000000000000000000ffc56e8200020
  | 1, 4 => 0x1084048821038000000000000000000000000000000000000000000000000000b5adccdbab67c000000000000000000000000000000000000000000000000000b5adcca6549a3000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffff3ce7e4000000000000000000000000000000000000000000000000000ffffb32ef599b000000000000000000000000000000000000000000000000000ef7bb3775ed83000000000000000000000000000000000000000000000000000f83e917d0fc89
  | 1, 5 => 0xf8fe97fd3fcbb000000000000000000000000000000000000000000000000000b02c8059ab65c000000000000000000000000000000000000000000000000000ffffffaef59bb000000000000000000000000000000000000000000000000000b5adccdbab67c000000000000000000000000000000000000000000000000000fdbfddffafefd0000000000000000000000000000000000000000000000000000000007dfffdf000000000000000000000000000000000000000000000000000e739f873ce7c40000000000000000000000000000000000000000000000000000842037dfffdf
  | 1, 6 => 0xffe9a27ffa512000000000000000000000000000000000000000000000000000bdefcfdfbbe7f000000000000000000000000000000000000000000000000000ffffffa6549a3000000000000000000000000000000000000000000000000000ff3ff97fcffcd000000000000000000000000000000000000000000000000000ffffffa6549a300000000000000000000000000000000000000000000000000007c16e8200020000000000000000000000000000000000000000000000000000f7bdfcf3ce7e4000000000000000000000000000000000000000000000000000f7bdfcfbef7fc
  | 1, 7 => 0xffffff8280264000000000000000000000000000000000000000000000000000ffffffae058a90000000000000000000000000000000000000000000000000000000007dfffdf000000000000000000000000000000000000000000000000000fafefffdfffff000000000000000000000000000000000000000000000000000bdefcf82000200000000000000000000000000000000000000000000000000000000007dafedd000000000000000000000000000000000000000000000000000ffd77f820002000000000000000000000000000000000000000000000000000018c6078c3183b
  | 1, 8 => 0xb5adccdbab67c000000000000000000000000000000000000000000000000000ffffb37f0fc890000000000000000000000000000000000000000000000000004a52332044180000000000000000000000000000000000000000000000000000ffffffa2441a0000000000000000000000000000000000000000000000000000ffffff8200020000000000000000000000000000000000000000000000000000ffffffd30a420000000000000000000000000000000000000000000000000000a529800200000000000000000000000000000000000000000000000000000000ffffffd38a664
  | 1, 9 => 0x4a5233245498300000000000000000000000000000000000000000000000000000121100048810000000000000000000000000000000000000000000000000005ad67f8000020000000000000000000000000000000000000000000000000000003edd8005aed000000000000000000000000000000000000000000000000000ff3ff97fcffcd000000000000000000000000000000000000000000000000000f83e917dfffdf000000000000000000000000000000000000000000000000000ffd77ffff5bff00000000000000000000000000000000000000000000000000058965daca5afd
  | 1, 10 => 0xa52980530a400000000000000000000000000000000000000000000000000000b5adccdbab67c000000000000000000000000000000000000000000000000000fafefffdfffff000000000000000000000000000000000000000000000000000ffffffffffdbb00000000000000000000000000000000000000000000000000000000059ab65c00000000000000000000000000000000000000000000000000005010002000000000000000000000000000000000000000000000000000000001806010c01809000000000000000000000000000000000000000000000000000ffffffaef43f6
  | 1, 11 => 0x4210302044180000000000000000000000000000000000000000000000000000ffffff8200020000000000000000000000000000000000000000000000000000ffffffaec5bed00000000000000000000000000000000000000000000000000018d6178c358bb000000000000000000000000000000000000000000000000000f83e91000000000000000000000000000000000000000000000000000000000000c0068030032000000000000000000000000000000000000000000000000000003edd800feed000000000000000000000000000000000000000000000000000e739f873ce7c4
  | 1, 12 => 0xffd3337ff4993000000000000000000000000000000000000000000000000000fff9fa7ffe7d6000000000000000000000000000000000000000000000000000f7bdfcfbef7fc000000000000000000000000000000000000000000000000000b5adccdbaa67400000000000000000000000000000000000000000000000000000125d8004ae500000000000000000000000000000000000000000000000000000064d8001a6d000000000000000000000000000000000000000000000000000e739f877defc7000000000000000000000000000000000000000000000000000e739f873ce7c4
  | 1, 13 => 0xffffff8200020000000000000000000000000000000000000000000000000000ffc1227ff01120000000000000000000000000000000000000000000000000005ad07a2cf43d6000000000000000000000000000000000000000000000000000003edd800feed000000000000000000000000000000000000000000000000000b5854cdba127c0000000000000000000000000000000000000000000000000000842030410803000000000000000000000000000000000000000000000000000ffffff8200020000000000000000000000000000000000000000000000000000ffffff8610823
  | 1, 14 => 0xffd3337ff49930000000000000000000000000000000000000000000000000000000000c3181b000000000000000000000000000000000000000000000000000ffbffdffefffd000000000000000000000000000000000000000000000000000e73bf973cefc5000000000000000000000000000000000000000000000000000b52dc85b8b64c000000000000000000000000000000000000000000000000000ffffb30200000000000000000000000000000000000000000000000000000000ffc1227ff0112000000000000000000000000000000000000000000000000000f5bddcfbaf6fc
  | 1, 15 => 0x79ef7dc000000000000000000000000000000000000000000000000000a529c8538a6440000000000000000000000000000000000000000000000000004a52330000000000000000000000000000000000000000000000000000000000f83e917d0fc890000000000000000000000000000000000000000000000000001ac6278c7193b000000000000000000000000000000000000000000000000000ffffff82048a1000000000000000000000000000000000000000000000000000e739f873ce7c4000000000000000000000000000000000000000000000000000ffffff8250122
  | 2, 0 => 0xc0068030032000000000000000000000000000000000000000000000000000fa3ef97dcffcd0000000000000000000000000000000000000000000000000005ad67fa0c43e400000000000000000000000000000000000000000000000000018c6078821038000000000000000000000000000000000000000000000000000ffc1227ffa512000000000000000000000000000000000000000000000000000f83e917dafedd000000000000000000000000000000000000000000000000000f83e917d0fc89000000000000000000000000000000000000000000000000000fafefffd0fca9
  | 2, 1 => 0xffffff820a4200000000000000000000000000000000000000000000000000000028cc800a66400000000000000000000000000000000000000000000000000007c16e82f0376000000000000000000000000000000000000000000000000000a02880510a4000000000000000000000000000000000000000000000000000000000005d3bc1b00000000000000000000000000000000000000000000000000018c4068c3103a000000000000000000000000000000000000000000000000000ef7bfb77defc7000000000000000000000000000000000000000000000000000fffdfeffff7fe
  | 2, 2 => 0x52947ca8e53fc00000000000000000000000000000000000000000000000000007c16e82f03760000000000000000000000000000000000000000000000000000000007df5bdf000000000000000000000000000000000000000000000000000bdef87df3bc3b000000000000000000000000000000000000000000000000000e739f873ce7c40000000000000000000000000000000000000000000000000001886058c21839000000000000000000000000000000000000000000000000000ff3ff97f0fc890000000000000000000000000000000000000000000000000005ac46eacf137e
  | 2, 3 => 0xffc7278200020000000000000000000000000000000000000000000000000000ffffff8e01829000000000000000000000000000000000000000000000000000fd3f917f0fc89000000000000000000000000000000000000000000000000000ffc7237ff191b0000000000000000000000000000000000000000000000000000240220050102000000000000000000000000000000000000000000000000000b5adccdbab67c000000000000000000000000000000000000000000000000000000000510a4000000000000000000000000000000000000000000000000000004812112404881
  | 2, 4 => 0xffffff82000200000000000000000000000000000000000000000000000000005ad67facf5bff00000000000000000000000000000000000000000000000000018c6078c3183b000000000000000000000000000000000000000000000000000bdafcddfabe7d0000000000000000000000000000000000000000000000000005ad67f8c3183b0000000000000000000000000000000000000000000000000000240220050102000000000000000000000000000000000000000000000000000b5adccdfbbe7f000000000000000000000000000000000000000000000000000ffc1227fffd9b
  | 2, 5 => 0xa52980530a4000000000000000000000000000000000000000000000000000005ad67facf5bff0000000000000000000000000000000000000000000000000004a52332454983000000000000000000000000000000000000000000000000000ffc1227ff01120000000000000000000000000000000000000000000000000000000000c3181b000000000000000000000000000000000000000000000000000ffe9ea7ffa756000000000000000000000000000000000000000000000000000fffffffff0132000000000000000000000000000000000000000000000000000b5adcc8aa127c
  | 2, 6 => 0xef3bf977cefc50000000000000000000000000000000000000000000000000005a16792cc5bcd000000000000000000000000000000000000000000000000000e238f871ce7c4000000000000000000000000000000000000000000000000000ffffffd38a66400000000000000000000000000000000000000000000000000058d617ac358bb000000000000000000000000000000000000000000000000000f7bdfcdbab67c0000000000000000000000000000000000000000000000000000000007dfb75e000000000000000000000000000000000000000000000000000b5adccdbab67c
  | 2, 7 => 0xfdbfdddbab67c000000000000000000000000000000000000000000000000000e739f8538a644000000000000000000000000000000000000000000000000000e739f873ce7c4000000000000000000000000000000000000000000000000000ef7bfb73ce7c40000000000000000000000000000000000000000000000000004a52332454983000000000000000000000000000000000000000000000000000e779fa73de7c60000000000000000000000000000000000000000000000000000000007d0fc8900000000000000000000000000000000000000000000000000000000051fa756
  | 2, 8 => 0xa529c80200000000000000000000000000000000000000000000000000000000ffffffa6048a1000000000000000000000000000000000000000000000000000b5a9c85baa654000000000000000000000000000000000000000000000000000ef7bb3775ed83000000000000000000000000000000000000000000000000000ffc56efff137e000000000000000000000000000000000000000000000000000e739f873ca74400000000000000000000000000000000000000000000000000007016802c0344000000000000000000000000000000000000000000000000000ffffffaef5bff
  | 2, 9 => 0x7dfffdf000000000000000000000000000000000000000000000000000e539d8538a6440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8e3183b00000000000000000000000000000000000000000000000000018c6078000020000000000000000000000000000000000000000000000000000000000245498300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a56332c5598b
  | 2, 10 => 0x6058001829000000000000000000000000000000000000000000000000000fafeffacf5bff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005ad67f88a127c0000000000000000000000000000000000000000000000000000000002cf5bdf000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000018c6078c3183b
  | 2, 11 => 0x71ce7c4000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffff8aa127c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffd17a7ff43d6000000000000000000000000000000000000000000000000000ffc727fff193b000000000000000000000000000000000000000000000000000ffe9a27ffa512
  | 2, 12 => 0xfffffffbef7fc000000000000000000000000000000000000000000000000000ffffffdbab67c000000000000000000000000000000000000000000000000000f73df87bcf7cc000000000000000000000000000000000000000000000000000fffffffffb77e000000000000000000000000000000000000000000000000000ff3ff973ce7c4000000000000000000000000000000000000000000000000000e7117873c43c4000000000000000000000000000000000000000000000000000fffffffff5bff00000000000000000000000000000000000000000000000000002c06e80f0376
  | 2, 13 => 0x2880000a400000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffe7f6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 363 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 363 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 363 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 363 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 47
  | 6 => 382
  | 7 => 272
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x61a25f335f7de930
  | 5, 0 => 0xfcc31c74f566c45af3d718b8e8b2ff8fe6fc6b80e33893dae0ff5474dddaca3cdcc3ec05d66eefbbc82b7ae7c51d91f1bbe4e993aebbf6c4a3ffb7afa1ba0f5596b889779579be4c906d5a0086f72450809c2be57bf01e4d744dab457256e1a270aecc1b6e8b596f6147d04a5a7a98315974d4f055f891ff491f7b623eb4e79138a719e637d08b52354550b731cf417a315a664f274ee423271648e12426c2c7187cf3d5110ca9531082bd5c0f4dc4690ed6487d0d429014036c1df3
  | 6, 0 => 0x2732949c2414648d22ccb644226fc5be2261e21c213fea01213c189920f20d0b20d834af204765262039fdd71fe205301f6b357b1f601c511d7da8e61d7550671d0f04c81c2ec0801c05c4e21c0015e91bdc203c1b30be7f1ae5543519264f941914119e18a99743185ae160184d71d41840c5c117f426001783d36c16a7fb44167ee48d1658ec5615e1b86013b13c8e131ce45412f052021274662d126c23b3122e34fb11eec54411ea65d8110c69a710f406d50f3c20c30ec564b10d8687440c5be1980c10b86f0a533d690a0778440930900607d71d6d078288e806b6b9590625982805eb79380573298d0412a3ed02f9ec86024fff2201766d810010041b
  | 6, 1 => 0x547db4535406b7175391b86c5204ed34509b8e21506927074f852c6d4e944b3c4cd065be499b524549875221492e513d481af57147a3798547989971460fc11c4421a80f43df8d0243b89a5d4197cdb1417c5d4240d790203f8b2cfe3f2ff9fb3ecd8cab3ebf5c103e51fe3b3e155e293ddfa6723dd175d73d4cb9023d4337b83d3209773cc117773c46c9e63c394efb3bc9815f3ad1fa313a5309ac395f96ae382f5c61381d549c380480eb371fff313628707535b6e09634bd92e334a3dcdc33641e9c3342c8b82fa6f1122f900e732f2b863b2f27ccae2e00a7792cfd4cb22c05dd8b2bf0eb492b5964802aaf4fd829ea1d3829cdbc9d281d34a227bf8f03
  | 6, 2 => 0x8a42ee2d896611f288ad1ada87428a3186b551a78614974685785a41850580bc84fccbd182e41c91821c663d819b4b08801be8ee7fefa5537ee26c7b7ec979357e6b005c7accb8797a0eec3279e2078079a9ddf479200ff078b9448076c5f4a174289a0073fbe2cc73bdd48373ab0617736c3eab7273e69971c71b6c719412567079e1366ff442ca6fa458616ddc46256cc64b466c5e9d6669f9360569904ec96814568d67851a7466fc38686651dd8a6539ae4664f83f64628562b161da89d060a55353605485335ff2ebbb5f734c1e5e8bb1c25e656a0e5d3edab75d03b9ec5cf3f3cf5b40b6ca5a75721d5a2cc3f45935827558d7e684583e54f355e27372
  | 6, 3 => 0xafe6968baf7b5c6baf47659caec5bf2eaebf2423aeb1bf0aae651889adcd0e94adc5e519ad975e97ab94a992ab3a3f82a99d6bb8a97bfd23a9043c8ca8255610a70aed3fa4d36ceca4549052a406231da3e292d5a3431400a2669114a23eceaea1ff3317a1eb8460a1ea4d8da15e1abc9fa2df6c9f7d76959f12bd119ed629319e5b2f2f9e2954c09dccd3d09d1ecbc39c224ca49c029e899b9ffdd59b5bb1f19ab6c7729a3c86029a15015299357d9196221b21952c8f2194a622e59347c939930c846492db9ffa923b94a091d7069f9180cfe59150aeb2902d5b0c8fd9bcc18ec5c3078e6a85208e54e7568e0be2db8dc010528ce6acb38b34a47b8a6445c0
  | 6, 4 => 0xd45296d2d43a869fd22f524ad205b6aad1c63222d1482c4cd1256833d0ce24c5cfd29977cf85ba7fcef91ce1ce46ef54ce0223a2cdef7705ccdc6cc3cca51854cc03e04ccb7a0fdfcb669deecb5387c3ca65a18aca011952c9ca7c80c89d7b8fc81718c9c751eb93c6fa342cc4a34fb4c3b61eabc24f6655c1fd94bebfcadd86bf147db1bebd2cbbbd61fb40bd015709bc9fcb20bc3c31bdbc2067d6bc16098bbbf07120bb8a5aaab9695cedb9653685b95247afb92f5c87b8d3045eb84c78b1b7e69520b749d50ab6f1867ab62fce1db61b7c3db574c2ceb53ea0b5b533f09fb244fabcb0b62913b06d94bcb06a0cc9b03b1c5fb0264eefb0167aacb00cb81f
  | 6, 5 => 0xffe602bdffdd78bdfeff5658fdf4a2a0fdeac2f9fd76da79fb6d2ecffa9321d7f9963cc4f78944b0f61649e1f60aceadf5ff2455f5dbcf64f5680fa3f51355d5f4895580f40b158cf3ee79bef3c7c120f28fbd76f2437e1df1582cd2ef8bcdfbef502352ee12c54dec9cc97dec96cd11ec6f887bec41d777ec0790f8ebb11d6beb9e1ad9e9378b9ce7c6b1e2e6d5aeade6527f1ce5782921e551181ae54f2f0ae4db98e8e3c4bfade33f4fa2e2295a12e1c1513bdf97c44bde3480bcdcf7b9f8dccce8b7dcc9e4eedb2c04c2da914b03da16b459d9f7d577d9b635edd78489b0d76d37a2d6d828a2d6a61754d5b44c55d51552b6d4cef92d
  | 7, 0 => 0x48be36e947e56217479295b9470ecdb246d957714541e8484433319840fd5c89409f8ab43f1911403ef2c9303d7b1e3a3cf2ea2c3c05e1c63b9517d93a0bdc63375c328c36cd5a4a3578c84e30b17a1b2ee5f83b2cbbaac62563fe19250869ae25029ba324c4815c24bad1af242a74e023bebf212358f6eb212bd5321f601c511ed943511dbf2e791c91f0b51c7f660e19570811189246be186b8f5c1804d3f117a485a017802805167ebc1d161ad83315303b88147be17a147387c8131d3b54122bc8a911f546a60f88aeee0db3a33c0b07701209c8d28f0954eda1082f241e07cb403406d33f7405a02dba0402104d0346c6ec02c7e1c6028b04db0122554d
  | 7, 1 => 0x84013fe7831991368302b3d6824ebd7681a9d2f78128f3f3804dee4d7dd7bdf57dc3c7c37b7c8fb079ff8fe979fc07f67858dcaa77fd2b037547f2db74b31bd7739f2b396f1f7e7a6e84119e6e323f016c96dad26bf88c416bee9c076be6e1566ad5427669904ec96874221a67851a7467108e526608c413655e0be164bb1a686448c29f6438425e6430b85d63ff7f4762a0b64a62125aeb61b0ce8d5eec2d245e4e7aea5d3edab75bcd8fcd5ab5abb15a910ab55a24f22f59bf3e13595bb8d458871ddb57520b7f563d6c9d55fdc57d55e7a0d6538ed0be5310cae8526f455b51529dc450c1bb7d4e31041e4def43ed4d2f3c8a4cfebf194b8b4c2a49c137dd
  | 7, 2 => 0xb8b93da7b83b37d1b6e02c80b5ec2866b259a973b158ad0fb14a7c74b0bd8805b03b1c5fb0316723afe37ca7af0a244ead7136f2acd99b96ac584a90aa7319c3a7de7870a6ea9da8a5dd0329a5937c4ea5312b42a42a80b8a4234630a3dc3944a3bebdf8a3091510a304b735a2c6670da0e18795a022680c9f1f0e929e60f45a9de491ff9dd97e959cee05e09c26fc249b582d4f9b0132a19ada27799aa7bad89972845b98fd6fd7988b180e97941ecf96f519d9966e67f09595db7994ffe11f94f8991b94dbd1b491ffdd07911bcb618ff96af68d8425078be8a1f68a713de38a361f85891056028695eaf185db428985cf5b4385a804b885a3bc0f859d96c6
  | 7, 3 => 0xf2437e1df071128bf05ab396efb5a3deeee8ad45eeca28f2ee18b783eda65fbaed6973f8ec663512ec01c0ebebf3dd49eb781bb7eb406b8feb05af72eace13c6eaac3b0be8f3ed30e78c552be7311744e50d18f3e3412cc1e1d16d94e010dfbade7c5035de53bb01ddb2f137dd21c15adccedae9dc5b1b28dc06615adb7c6105db4ac3adda5e734ed982c8fbd916e5cfd7fdd228d7dfee19d7c3a15ed673bc16d2b37aa2cedaf033ce16f6e3cda49f1acd7353edca94fea2c87c4895c73f73a1c708d5a6c68acfd0c4cca2acc43bc065c3827a75c3101f35c0a94172c09467eac08ae272c088584ac02871debfb0bb14bd15572dbc1d1430bb5f66ffb8e919f6
  | 7, 4 => 0xff33d146fee73185fe971ab2fcd4c3e5fba0a51cfb6d2ecffb23d5c7fb1c975dfaa3a2ccf9554771f85d4df5f7e1aeb9f62f2c48f50962c5f303c3f4f29bf981
  | 8, 0 => 0xf9554771c43bc0658ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x841000000000084100
  | 5, 0 => 0x30000000084101000000008410100000000000000000000084101000000008410000000000841000000000000002000000010d10300000000841010000000000002000000008410000000000841010018425500303000004108420300000000841000000000084101000000000000000000000841010000000084101000000004810100000000000020000000084101000000008410100000000841000000041084203000000008410100000000841010000021104203000004108420300000211042030000000084101
  | 5, 1 => 0x4810100000000481000000000000003000000000000000000000000020000041084203000000008410100000000841010000000084101000004108420300000121042030000000084100000000000000300000000841010000000084100
  | 6, 0 => 0x20000000000001000000000000200000000000020000000000002000000000000200000000000020000000000002000000000000200000000000010000000000002000000000000300000000841000000000104103000000008410100000000000020000000000001000000000000200000000000030000000000000000000010d10300000000000020000000048101000000000a103000000008410300000000000010000000002103000000010d1030000000000002000000000000300000000000010000000000000
  | 6, 1 => 0x2000000010d10300000000841030000000000002000000010d1030000000000002000000010d1030000000084100000000010d1030000000000000000000000000200000000000020000000084103000000000000300000000000020000000000002000000000000200000000000020000000104103000000000000100000000000020000000000001000000000a10300000000000030000000000001000000000e1030000000002103000000000000200000000000030000000000002000000000a1030000000000001
  | 6, 2 => 0x3000000000e10300000000021030000000000001000000000000000000000841030000000000002000000000e103000000000000200000000000020000000000002000000000000100000000000020000041084203000000001210300000000000030000000000001000000000000200000000841030000000000002000000010d10300000000000030000000000003000000000000000000000000020000000000001000000010d103000000000000200000000000000000000000002000000010d103000000000a103
  | 6, 3 => 0x10410300000000000020000000000001000000010d10300000000000010000000000003000000000000200000000000010000000084103000000000e1030000000000002000000000000200000000000010000000104103000000000210300000001041030000000000000000000000000100000000000010000000012103000000000000200000000000010000000000002000000008410000000000000020000000000002000000000210300000000000020000000000003000000000000200000000000010000000000003
  | 6, 4 => 0x20000000000001000000000000100000000000020000000084101000000000000200000410842030000000000003000000008410100000000000030000000000002000004108420300000000061030000000000001000000000e1030000000084100000000008410000000000000030000000000001000000000000200000000000020000000100103000000000000300000000000000000000000001000000000000200000000000020000000000002000000010d103000000000000200000000000010000000000001
  | 6, 5 => 0x8410100000000000010000000000003000000000000300000000000010000000000002000000000000000000000000020000000002103000000000000000000000000020000000002103000000008410100000000000000000000100103000000000e1030000000006103000000000000200000000000000000000000001000000008410300000000841030000000000001000000000000000000000000030000000000001000000000000200000000000020000000000001000000000000100000000000030000000000003
  | 6, 6 => 0x2000000000000200000000000020000000000002000000000000000000000121030000000104103000000000a103000000010d10300000000000000000000000000000000000000200000000000010000000000001000000008410100000000000010000000000002000000000000200000000000010000000002103000000000a10300000000000020000000000001000000000000200000001041030000000000001000000000000200000000841010000000000002000000000610300000000061030000025500203
  | 6, 7 => 0x300000000000020000000000001000000010d10300000000841000000000000002000000000000200000000000020000000000002000000000000100000000000010000000000000000000000000300000000000010000000084101000000000a103000000000000100000000000020000000084101000000000e10300000000000000000000084103000000000000200000000000020000000000001000000010d103000000000000000000410842030000000000002000000000000200000410842030000000000001
  | 6, 8 => 0x2110420300000000000020000041084203000000000000200000000000010000041084203000000000000100000000000020000000000001000000000000300000000000010000000000001000000000000100000000000020000051109203000000000000200000000000010000000006103000000000000200000000000010000000084101000000000000300000000061030000000012103000000000000000000000000020000000000002000000010d1030000000000003000000000000100000000000020000000084103
  | 6, 9 => 0x2000000000a103000000000a1030000000000002000000000000200000000000020000000100103000000000000000000000000010000000000001000000010d1030000000000001000000000000100000000000020000000000002000000004810300000000000020000000000003000000000000200000000000020000000000002000000000e1030000000000002000000000000300000000000020000000000001000000000000200000000000020000000000002000000008410100000000121030000000048103
  | 6, 10 => 0x1210300000000000010000000006103000000000000300000000000020000000000003000000000000100000000000020000000084103000000000000200000000000010000000084101000000000000100000000000030000000000000000000000000200000000000010000000000003000000000000000000000000010000000000002000000010d1030000000084103000000000000000000000000020000000000003000000000000100000000000000000000000001000000000000200000000000000000000000000
  | 6, 11 => 0x10000000000001000000000000100000000061030000000000000000000000000200000000000030000000006103000000000000100000000000030000000000002000000010410300000000000020000000000002000000000000200000000000020000000000002000000000e103000000008410100000000000020000000000002000000000000300000000000030000000000001000000000000100000000000010000000000002000000008410100000000000010000000002103
  | 7, 0 => 0x200000000000030000000000001000000000e1030000000000003000000000000300000000000030000000000001000000000000300000000000030000000000003000000000000300000000000000000000012103000000000000300000000000030000000000001000000000610300000000000020000000000000000000010d1030000000000000000000010d103000000010d103000000010d1030000000000003000000000000300000000000020000000000002000000000000300000000841030000000000001
  | 7, 1 => 0x121030000000000002000000000000100000000061030000000000001000000000000000000000000010000000000001000000000000000000000000010000000000003000000000000300000001091030000000000001000000000000300000000000020000000000003000000008410300000000000030000000000003000000000a10300000000000010000000000001000000000000200000000000010000000000002000000000000200000000000030000000000002000000000000300000000000020000000000003
  | 7, 2 => 0x300000000061030000000000003000000000a103000000000000200000000000020000000000003000000000000200000000000030000000000003000000000000100000000000030000000002103000000000000300000000000010000000000003000000000000300000000000020000000000001000000000000300000000000010000000000002000000000000200000000000010000000000002000000000e103000000000000100000000000020000000000002000000000000100000000000010000000000000
  | 7, 3 => 0xa10300000000000010000000000002000000000a103000000010d103000000000a10300000000000030000000012103000000000000300000000000030000000000002000000000000300000000000020000000000000000000000000200000000000020000000000003000000000000100000001041030000000084103000000000000200000000000020000000000001000000008410300000000000030000000000003000000000000300000000000030000000006103000000000000200000000061030000000002103
  | 7, 4 => 0x200000000121030000000012103000000001210300000000000020000000012103000000000000200000000000000000000000000000000000210300000000000030000000000001000000000000300000000000020000000000002000000000000100000000000020000000000000000000000000300000000000030000000000003000000000000000000000841030000000000001000000008410300000000841030000000000002000000000e1030000000000003000000000000200000000000030000000000003
  | 7, 5 => 0x200000000000020000000000001000000010d10300000000000020000000000002000000000000200000000000020000000000003000000000000300000000000010000000000002000000000000000000000000030000000000001000000000000200000000061030000000000003000000000e10300000000000010000000100103000000000e1030000000000003000000000000300000000000030000000000002000000000e10300000001041030000000000001000000000000200000001041030000000000000
  | 7, 6 => 0x100000000000010000000000002000000000000200000000000020000000104103000000000000000000000000020000000000001000000000a1030000000002103000000000000300000000000010000000000003000000000000100000000000020000000000002000000000000200000000000020000000000003000000000000300000000000010000000000002000000000000300000000000030000000000001000000000000300000000000010000000000003000000000000300000000000020000000000001
  | 7, 7 => 0x30000000000001000000000000100000000000020000000000001000000000000200000000021030000000000003000000000000300000000021030000000000002000000000000300000000000020000000002103000000010d10300000000000030000000000003000000000000100000000000000000000000001000000000e10300000000000010000000000001000000000000200000000000030000000000000000000000610300000000000010000000000002000000000000200000000000020000000000002
  | 7, 8 => 0x30000000000002000000000000100000000000020000000000003000000000000300000000000020000000000001000000000a1030000000000003000000000000000000001041030000000104103000000010410300000000000020000000000003
  | 8, 0 => 0x300000000000030000000000003000000000000300000000000030000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 303 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 303 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 994 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 992 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 994 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608))) (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)))) (range_split (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 618 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 618 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 41 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 41 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16927600023198952064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_76172__k10_aux

theorem PEqualNP.Outside.V_meta_76172__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198952064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600023198952064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76172__k10_aux.upper, PEqualNP.Outside.V_meta_76172__k10_aux.lower⟩
