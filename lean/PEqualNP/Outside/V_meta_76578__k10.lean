import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76578__k10_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xe8e8e0e0e8e8e0e0e8e8e0e0e8e8e0e0e8e8e0e0e8e8e0e0e8e8e0e0e8e8e0e0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xe8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0e8e8e8e8e0e0e0e0
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeae8eae0eae8eae0eae8eae0eae8eae0eae8eae0eae8eae0eae8eae0eae8eae0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8e8e8e8e8e0e0e8e8e8e8e8e8e0e0e8e8e8e8e8e8e0e0e8e8e8e8e8e8e0e0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee88aa88aa88aa00ee88aa88aa88aa00ee88aa88aa88aa00ee88aa88aa88aa00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeae8eae8eae0eae0eae8eae8eae0eae0eae8eae8eae0eae0eae8eae8eae0eae0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeee8eae8eae8eae0eee8eae8eae8eae0eee8eae8eae8eae0eee8eae8eae8eae0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (3, 19), (4, 5), (4, 6), (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 17, 17, 18, 18, 20, 20]
def r2sG : List Nat := [5, 6, 7, 19, 5, 6, 19, 21, 19, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22063550236165, 22003403916550]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c30000000000000000000000000000000000000000000000000000000000000030e00000000000000000000000000000000000000000000000000000000000000cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc80000000000000000000000000000000000000000000000000000000000000eb70000000000000000000000000000000000000000000000000000000000000b6e00000000000000000000000000000000000000000000000000000000000005dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_23

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (3, 19), (3, 35), (8, 9), (10, 11), (17, 19), (17, 25), (18, 19), (24, 25), (26, 27), (26, 58), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [1, 3, 3, 3, 8, 10, 17, 17, 18, 24, 26, 26, 33, 33, 34, 40, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [9, 11, 19, 35, 9, 11, 19, 25, 19, 25, 27, 58, 35, 41, 35, 41, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [53988581577481]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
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
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38e300000000000000000000000000000000000000000000000000000000000334d2e00000000000000000000000000000000000000000000000000000000000c30cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8080000000000000000000000000000000000000000000000000000000000fe0fc40000000000000000000000000000000000000000000000000000000000ebaeb30000000000000000000000000000000000000000000000000000000000b75d6e00000000000000000000000000000000000000000000000000000000005df7ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (2, 6), (3, 7), (3, 11), (3, 19), (3, 35), (4, 5), (4, 6), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 3, 3, 3, 3, 4, 4, 8, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [5, 9, 6, 7, 11, 19, 35, 5, 6, 9, 11, 14, 13, 14, 19, 21, 25, 19, 22, 21, 22, 25, 27, 30, 58, 29, 30, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [46291210146618, 54134610469641, 53988745938195, 3479766176521, 3557057299718, 3419230766597, 3479363523363, 3410912486163, 55234102757690, 55156021594938, 48559723713286, 54057465414947, 57385495169285, 53988581577481, 13207462089477, 3479363520803]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 63
  | 6 => 538
  | 7 => 439
  | 8 => 36
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe98d7d11df46afe4b09033ac7bf2ae6f172e5cd605f3100a
  | 5, 0 => 0xff6223cefbdf4d27f71c1030f6ff61a6dd1a5b1cd2be4b99cf5277b6cd28d0efcba49ca0b56593bfb434601dab23472d9d37dbd69c15e17b9bc12f529bbd820a9b4e42a4993ab0f398b3c56d8f4176b68bc83cde8b89609487d0820d86eba3488586c38b7fbb581a7a4374576eb124dd6dad62df6b54ec6d6a0153b2677ef21a5b1298af59df37c554e965344befb9ba4a8e743f49ef92ad49e66e14493dd1a2489a7fbf457a8313452d39883c6dbcf0377c4b01374fb71a36134dac328da4002f4dcf3d2dc851e92d030393299bdc6928863ff6285e234825376e7823e4979a227ff4881f97fe541bc7b6c70d213aee0ca3b5de074f537201c7db43
  | 6, 0 => 0xda5aee10da2053a0d5091710d31283a0cdced490cd408630c76b2fc0c4b673a0be81d540b2ce6710aa1b20e0a42f4950a0778440a06af5309c80e5009a6a959097f42550979a5d309772b59095022a3094d407908eb11d108a714d30815db4b0764358e071ebcc6070b6e2706ad6fad06974e4706711f8705ff187405c54fb805be4cd205810d2f0573298d0524aa2c0467100f0462e13503fe10b503dcb7ab037c8d3a03343bea033381ae032dcf4702f2e5b202ef67e502e771f102d338cd02b06b5e027b432e026aed280240b0b902249c4401e5bb55016836b801187d9000eab9c300e1b24700cc52f700c62e1f007eb3880018a12b001492510010041b
  | 6, 1 => 0x219084bb2157c1a4212acd6b21259d172113e11420fd647b2014b8841fbf3ceb1f154dd91ed2190f1ea7e76f1e732f6a1df000af1d5b97f41ceeaed11cdca4e31ccae7f81cc1c7601c7283ac1c472a251ba6bd471b4bbe1f1aed17821ae554351a9137701a28a4391a0d025e19ecd0ff19b22bfc19a9dd701996d3a018917f94185ae16017941e371783d36c172ae29c16f4d5dd164cdf4915cd944a157f2c9b156ea404156b738f148feb9a146a442613d4b9421248903712097dca11b8234f11b3f3e41182c6e91175a33c115e8d681113b36110fafe6d108e812e108dfb0010368887100e76b80ffa76940fd3d8060f2e11c00eccb7400eb8d46c0e8fbbed
  | 6, 2 => 0x380a8f3e37cfb53335f050a635bd9f7035ab4dff3596a62c3582312935621de334bd92e334a7d6f334245379340c055d33f951ae33ca9b4233c44d7f33bf6f8233b0f4e332caf5f4329818b0328da4003268995b32008a29319dee29315af5bb308b8d4b2fe2e0532f4082e62f3679eb2f16dd022ee197fb2eb449392ea681922e9f17e82dded6b02d7eac952d2621992cfd4cb22c8dd2522c1701f52a7a04d9298caa2529814ba029676491285367de27bf8f0327ab8edf27a2b1ad26f4fcfd26de998b26d01e05263b7ae226057a5825b515bc24fed6352411b259234f6a07232a0c2122ee70ac225a76ca222e481b22253f4c21f40ce021f05593219f0041
  | 6, 3 => 0x4e6a9c174ce69ba94cdc74604cd1cab54be7f4694be198184ba07d3a4b3060ba4b03fab74ac954934ab457e34a03b319496afadf495345634947355048d5cd9348948327480017ee47b0d43a47a969a647a379854721f71d465dfdcd45d63c9845c4616d4487986f447199144424df64441e71a943e63bc343cfd022433384e642fbfe6c4197cdb1417ae7e740f1111b405380cd401912e63f4b285f3e8fb1d63e8136503e70ce293e51fe3b3e26d9273d9d2ccf3d1009e13cafee803ca962cd3bcc4b8e3bc9815f3bc2caa43b3a508c3a950c4b3a7dbf433a75cc8339f45ca439df606639a6d15b3982d494394b9ea73947cee8386f78c838549b45384e102a
  | 6, 4 => 0x6a8d3dc26a74f53b6a2c09ed6a0b424869520be1689eda7668784c266821124f67ac0d7e6606f81565f04d7865baa7e5654da47864ef0a7e64883e936437af4564127297640cd2ec6387727962f341f562b513026248b6b861c5d6cb6130f73c6117005560cdeb9260c081b7606b7518605cf9925fe924465fe627815fbb14d15f3c4a0f5f16df6a5ecd39a25e656a0e5d915def5d03b9ec5c2756425bfa44205bef18b95b0a17b259e8d94359d2d77958aad32858814a3c5867f08458416599581dc9b75743c5bf557784d65538472b54d7e45d544d5c3653b79f145336b8fd525b665b524263ad5115050e50fcb6f250edc22b50e482754fbba7894e786e63
  | 6, 5 => 0x8ae435ad8a7a9db88a0a542789e9d6fb88fcfe5587b6b26e8786dcb986769e78865d3e2785893b748577d88584fccbd1845d03e983ae4b3c8382099c83083064828ebe0682771924823e560d819fa11d819b4b088103242c8081de637ee26c7b7ed38aac7e78e3fe7d579a2b7d49f8537cd48e7a7cc86c177c85c9b07c6dcf7a7c6007d37bbdeb377ba0617579b6bef17976ef1678ed702f787c20127873463275c5d5cf750a937674ed2c6b747fb36a747a456a74391d8f74347754742c02fe73f50123738ea2f57361579772eb043272593bdc719c4e5b718170d8716d67676fd5c46e6e6a04f06e02eec26df384186dde73c06d19a2926ae3ca936a962b24
  | 6, 6 => 0xad55da60ac637b96a9629ffba945db65a8fc3611a8c7d6e7a898adeca79e5861a77709d8a76b4f4da714e07ba68ad7f7a5da4240a3e292d5a296fa28a1de28c2a19ce39ba14b3eada09a887ca059fd589f67cab99eeb47399edab7a39eccf3839e2dbe589e2191eb9da528ca9cc04a059b9ffdd59b726d579b6995939b52b2589b1414fc9aa9f3c59a4ac63a9a21430a9a150152998bcfd19950b96898d143be98b5e8a797bd395a95d47bb2958ffed7956a5a7b9522500392f9ae4291c3067b914b1dc6913b811e9129b39190d037819081cf048f82660d8f7d1bab8f2aac888f2176da8f037d7a8e8f081c8e26e5f78ce6acb38c0b847c8b5436248af4dc70
  | 6, 7 => 0xe9fd368ee8637a06e59b1a55e4689e05e3879866e2fd77ace2e68f6fe0d17bb7e0b0c46fdf66fd53df04a407de53d5edde4beef0dd580b4fdc468631d51f2d11d436cf52d3d6fe7ad27ddd69d000bef7cf6ae6fbcccc8a9ecb808819cb3a3a7ccad7f953c7704532c6b0bde5c576664ec49eaffdc4956de6c41f12c6c406c3f6c1ea6b0cc1c0d374c1438dfbc0aefa8cc0729fa2c0618c87bf55d49cbe3bf042bcf879d7bcf80b4bbcb5f9c4bb2c7caab9d31f25b9ab0739b7edea51b749d50ab63ed77ab63ea31cb6187b80b3fbf387b2c52d47b2a179deb25b0c10b06b403fb03a9b5bafedb434af11b012aef0183faeb1faadae7a07f8ae0a3b7fade4d713
  | 6, 8 => 0xffd2bb21ffa3c156ff844943ff2ee50efe6faf54fe224973fdaefc54fc02cecffbf5559cfb9a71fefb8694d5fad3ffe0fa9321d7fa8559f5f6b5bc52f4fbad49f3690fc3f2ab5983f17d1e6cf0a82380ef56e8dced27172eec9c2465ec8679c4eb9e1ad9ea4ca000
  | 7, 0 => 0x159b56a615571efa15303b8814c25be7147ef837147be17a144456111435991e141f8fdd141a2b17140ddc3213ec0a3313b478a213a260fd132809e31321916911f546a611c9fc591113b361108cbea210739a89106602d20f741bf20f1633bb0ecd7e060eccb7400e62c7b30e50224f0de1f81f0db6ae630d60e47c0d40c0c30d31a8270c11c00d0b8bbf6b0b5d6d290af2840f0a5133e10a4a18090a42f49509d69a7109c8d28f09bdaa1609ab8b68098a3f7e093db6800801277907f908f70700687906d33f74058c8cb80544cdf6052b8f990499b2c10451cc9a03343bea02fbbdeb02c7e1c602b51b8801dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x2ee5f83b2ea681922dadaeb82cfda1512cf45da32ceb381e2cc710002c9d909e2bf8d6b72b5379482ad2a9b42ac299d12aa950482a7d9d1528f2496d28a5bcb42818739c273fec702733a62a26c74c0625e407c624f1d90e242a74e0237a559e2315feea22f2b39022af2a83225227cd21f40ce020bd10b42070a6002039fdd71f97a2cb1f601c511d7d6fd81d4bffee1cf1298c1cdca4e31cc9b3b41cbb6efa1c1160c61c02e4e51b9b06e31b92f38f1af782c81ae554351a2efa081a01f53119b22bfc19b15e6819728323196926bf194d07b418bc18ae18b98c20189246be184d71d417941e37178028051734dff016ed244d169ad4dc168319a41658ec56
  | 7, 2 => 0x4d5602a84cae6cf64c8d80f44c50a0f34c4e66fc4c26f1244b36c4a049c137dd492e513d48be36e948a30f48481af571480017ee47c0936847b0d43a477294e6470ecdb246e757da46cd9c504514c0b4448b58424488eff643cfd0224353d32142ea7fa942a809fe4133469f40c925684004728e3fd89f2f3ef2c9303e8587753e51fe3b3dad5fbf3d7b1e3a3cc117773ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93b4067bb3a9cdd1a3a2919be386f78c8386dc675376a4f69372ddac83661bf2535895b0434f9221f34dfdb9934bd92e331b30d7c315f0dca30cd8a4230c2219f30bf5dbd30b17a1b3092a0e22ff00c9c2f474c872f1b0839
  | 7, 3 => 0x7723946b770282c076abcfae764d3db575a33707739f2b397357372d72c1bc4471e3fb2171cce639719c4e5b70f15046705ab05b6ee55b736e160c566d7b8cdc6c62464a6c50279c6bbf6b7e6afb3f026ad5427669da458569904ec96977dba8690b0d3968f8c50e686021f6682054d967e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d64bb1a68644d15206438425e63d8096f62a89ff760c081b7608a602b6013f4555fe627815ed2ab605db7a25f5b1760205a0f56b159e4d22057c4634856713ef95656782a55fdc57d555e780a5391b86c52fd234e52e1023b52b2351451b4732951646639509f8ca34f85907a4f2308104f1c75a5
  | 7, 4 => 0x9839f57d97e41072978477cd967edfc896221b2195feb81b95d47bb2956af0e4956a5a7b95546bd094ea215094acc9529477c9879353153f92a935379244de839242763791ebe8bb914b1dc690dec3a2902d5b0c900cc7b68f8b65ae8f0950aa8ed4acb68e9d72eb8d8425078cac4f718c0b847c8b9a7c8c8b3625d88ac1d328895dd9a1895adeb08765a6d0868acfaf861a5c8185b3ccb1859d96c6857f377784fccbd184135e9584013fe783b31a7d82adecd8824f20f68130b34b8128f3f380b185228077f7197fdfe9057f2d59fd7dd7bdf57d80b43b7c3a52057b7c8fb07ac3e10879b6bef1795af53878e4f5a278101b4377cbd18277b25d08773a3b4c
  | 7, 5 => 0xc04a8d0ec02871debf75efa6bf1a8222bebd2cbbbe769f18be620e8cbd015709bc896e54bc1d1430bc0e880fbbc01f92ba47a138ba2b822db7794bf6b749d50ab5e0fc76b5d6d36bb5a1bf82b2c52d47b0fdc4c9b0b62913b0b06ff8b03b1c5faf359018aeec9bcaae107fabadf473f8adcd0e94ad7136f2ad08763cacddf1abacd99b96ac719787aba7945fab7128a0aa9c248faa6baa8ba99d0106a9536d8da8fc3611a888922ba84de7dba79e5861a77db8c7a64e8b36a5ef21d7a45bcc45a3ac4ce7a32c9765a1ad3066a048e4049eccf3839e86591b9ce2885c9ca6bdbc9c31e4e49bca85189b4c7f429b1414fc9aa7bad89a31aaa699d4553f98d247e0
  | 7, 6 => 0xffb3f673ff123350febb539efcbe9363fb81b1b6fa359d84f92dd199f61649e1f46969daef2e9b0fee18b783edacebacece046c1ebed4b1aeac36ef1eab44034ea5d6b67ea5d0618e9e3dfc4e836ca65e7f44a52e604fcffe5f93c5de4386609e2848539e2760958e1f09bdde17cf3aadd44ebefdb2c04c2da067d68d65b2656d647465fd5fbd361d43a869fd3d6fe7ad2c7c583d175aa0ed11892ced111535ad0bc3a17cdef810bcd52d7cdcb78c448cad7f953ca62e07fc98e47ffc82a4e78c6b0bde5c58557c3c5825014c48f09f6c47d69b0c11b76cfc060a091
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871debc896e54bc1d1430ba47a138b749d50ab158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff759e4d2204e31041e481af57144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccc0000cccc0000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000eee0eee0eee0eee0000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 0, 2 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000005555555555555555
  | 0, 3 => 0xfff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fff0faf0fff0faf000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000333333333f3f3f3f000000000000000000000000000000000000000000000000ffcc0000ffcc0000
  | 0, 4 => 0xfffffafaf0f0f0f0000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f0000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000ffffffffff00ff00
  | 0, 5 => 0xffff0000fcfc00000000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000eeeceeeceeeceeec000000000000000000000000000000000000000000000000000f000f000f000f
  | 0, 6 => 0xffff00000000ffff000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f00000000000000000000000000000000000000000000000001515151515151515000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaaa5555aaaa5555
  | 0, 7 => 0xf00ff00ff00ff00f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000ccccc8c8ccccc0c0000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffccccf0f0c0c0
  | 0, 8 => 0xf0f0f0f0000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000ffffaaaaaaaa0000000000000000000000000000000000000000000000000000aa55aa55aa55aa5500000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000009999999999999999
  | 0, 9 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffffaaaaffff00000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000fffff0f0fcfcf0f000000000000000000000000000000000000000000000000033333333ffffffff000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 0, 10 => 0xf0f0f0f0ffffffff000000000000000000000000000000000000000000000000fffaf0f0fffaf0f000000000000000000000000000000000000000000000000000003f3f00003f3f00000000000000000000000000000000000000000000000000005f5f00005f5f000000000000000000000000000000000000000000000000003f003f003f003f000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0
  | 0, 11 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000ff00fff0ff00fff0000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffcc0000ffcc
  | 0, 12 => 0xfef0fef0fef0fef0000000000000000000000000000000000000000000000000c0c0ccccc0c0cccc000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 0, 13 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffff2222ffff2222000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000fffcfffc000000000000000000000000000000000000000000000000000000000f000f000f000f00
  | 0, 14 => 0xecececececececec000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000fff0aaa0fff0aaa0
  | 0, 15 => 0x55550000555500000000000000000000000000000000000000000000000003030f0f03030f0f000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fffffaf0fffffaf0000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ecec0000ecec00000000000000000000000000000000000000000000000000000f0f0f0f00000000
  | 1, 0 => 0xfffa0000fffa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000fffff3f3fffff3f3000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000fffffcfcfffffcfc0000000000000000000000000000000000000000000000000c0c00000c0c0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 1 => 0xffffffff11111111000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 1, 2 => 0xffaa0000ffaa000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000ffccffcc0000000000000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffaaffaa0000000000000000000000000000000000000000000000000000000000000f0f00000f0f
  | 1, 3 => 0xff00aa00ff00aa000000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000001313131313131313000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaaaaa0a0000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 1, 4 => 0xffffffff00550055000000000000000000000000000000000000000000000000cccccccccccc00000000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ff00ff00ff55ff55000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffffaaaaffffa0a00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 1, 5 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000ffff0000aaaa00000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fffffffffaf0faf0000000000000000000000000000000000000000000000000ccccccccc0c00000
  | 1, 6 => 0xfffff0f0ffff0000000000000000000000000000000000000000000000000000ffffffffaaa0aaa0000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000050f050f050f050f000000000000000000000000000000000000000000000000ffff00f0ffff00f0000000000000000000000000000000000000000000000000ffffffff0000f0f00000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 1, 7 => 0xffffaaaa00000000000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000ffaaf0a0ffaaf0a0000000000000000000000000000000000000000000000000ffccf0c0ffccf0c0000000000000000000000000000000000000000000000000dddd0000dddd0000
  | 1, 8 => 0xfffff000fffff000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000fcfcccccf0f000000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 1, 9 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000fffffafafffff0f0000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000f0f0f0f0fcfcfcfc00000000000000000000000000000000000000000000000000000f0f0000ffff
  | 1, 10 => 0xffff000000000000000000000000000000000000000000000000eeee0000aaaa0000000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000ffff0000ffff55550000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000005f005f005f005f00000000000000000000000000000000000000000000000000000000fcfcfcfc
  | 1, 11 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0000000000000000000000000000000000000000000000000ff30ff30ff30ff3000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000fffffffff3f3f3f3000000000000000000000000000000000000000000000000b3b3b3b3b3b3b3b3
  | 1, 12 => 0xccccc8c8ccccc8c80000000000000000000000000000000000000000000000001133113311331133000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000000000000c0c0c0c
  | 1, 13 => 0xffffffff333300000000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ff50ff50ff50ff500000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222
  | 1, 14 => 0x1111111111111111000000000000000000000000000000000000000000000000bb33bb33bb33bb330000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ffff5050ffff50500000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0
  | 1, 15 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000fffffafafffffafa00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa00000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000d5d5d5d5d5d5d5d50000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 2, 0 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 2, 1 => 0xffff00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 2, 2 => 0xaaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ffffffffeeeeeeee0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 2, 3 => 0xffffcccccccccccc00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18141c0440602c1a0a40602c140940401c04004018180a0440180802004
  | 5, 0, 0 => 0x40440a00022878161d0b011416030105838a08030440a045060201a0e0228301006048114180b0886c34a0808800081950c020220502285c061602055422010701028a080880802005060202213022830160809011410110280020a08038001e045
  | 5, 0, 1 => 0x1782022050228202205020b94180b040585aa2c040444a04515820220e0228301603150a543c170b01050a270580c2c045130202225022820480100011416081185808a0c05844142250f05c0616082830161110811440170f85808a0b0180412045
  | 5, 0, 2 => 0x6020223a02287806060b011418170403472a3804044000451b820221602280c0200078114180b0105850a0b018082c0151b0d4061602280c2205000114180b0185868a0c0401804165040cc22050228780616070114180b088c862a0c040442c305
  | 5, 0, 3 => 0x202205070114180b0183472a0c05914482250602c060220a8301608089114180b150282ca43040442c0450602c063904a83016110b10943c170181082a0c05820224050602c7e160228200a00020f947a080885878a0c040a876165
  | 6, 0, 0 => 0x6144a0110b01181808088e49e2260613822160211983c0b040342c046058202205021058184d018442c0460b8200e110b0118180b01858084c60612c10110b011818170f8202c046058202c04250f98180b019242c046058200204208f981808030581e046061201004208f983c082385808466
  | 6, 0, 1 => 0x580c2c01020f98180b2d8442c10606144b4110b0418180b040442c3160f020220002105818080885808596060202216021618180b018581e1060b820ae110b0118180308858084660615810110b011818080885808556060202216021518180b08858085360602c0616048118180b15058a4146
  | 6, 0, 2 => 0x40442c10230718180b27044084160602c2c041f0a181808088105c416059902216008118300808858081c60602c22160218d8c40b308442c0460580c22160281183c0b0411c0841606020c00f0211982e080897c2c0460617822160211981808089742c0460617010110210581808088082c466
  | 6, 0, 3 => 0x580c2c01078118186e040442c046061b410110b01182e080885802106059b010110b0118180b04044044160602cd6113510581669018442c04605858083e340718180b338442c046060202216330118180b018440841604044be4f0b01183c1708858081460619410110210583c030885800046
  | 6, 0, 4 => 0x602c100d088e5818110b04028466060202277000118180b0b03c08286058200e110b011816083b0442c1060605c22450b0118160808840821c60605cea110b0118187401844000460602c0611398118e40808858007160602ce0110b0118180b04044722260602cde11190118180308858082e6
  | 6, 0, 5 => 0x60202216401fd810110b000081c61b0981016020f98180808858087e6040447201000118187d08858084660580c2216080718180b0404452046060204816000118187c040442c0463102cf6110b0118180808810827a60602022773c8118181704010823e604018221602071810110b00008786
  | 6, 0, 6 => 0x428202216000118160808858201560612010110b0418188404044084160f20c10110b01182216008102846606208101107011818080b0107c4661c02c10110b011818080b0107c816060182216020518900808810821c60f02c2216020518180308858087a6061341016020f98180b0884082146
  | 6, 0, 7 => 0xf02022042091983c080b000083e64782c10110b01181808088591c0460605cb6110b01191a0808858000464602c10110b22d8188a0404408416058202c05020f98188904044084164420c10110081181887018442c0464302c10110b0418180b3e8440841606020661102105816080885802106
  | 6, 0, 8 => 0x600c22160224183c0308858084662402022160081181808300cc1e0464902c1011021058188a018442c0460600d12110b011816110b010501c64882022160001183c17018202c0460584402042085181803198442c0463913410110b0118180b04010823e606120220420851818080881082906
  | 6, 0, 9 => 0x602022770211983c0b0184408416058202c101f07183c0b4a8442c0463902022163891982e083b0442c046061201011000118560808858000460602c10110d81186c3d040442c0460602cd616350f981694040442c106061d01000020f98180b041cc083e6058202c101f1e1810110b00008936
  | 6, 0, 10 => 0x602c101102275818084e04408416060204816021198000808814000450f02c10111c889818080893c2c1060602c060d0b011818080b0107c7a60602c10111ca6d9340b04044084164c85c10110b0118189804044084160602022160225d810110b010f04660602c06960b01181817040442c106
  | 6, 0, 11 => 0x600d38110b01194848040442c046058202204209e18180b518442c04606288101107011818a1040442c0460602c2c101f0518180b0185808a06040442c042307181808088581c1060605c2204208518e40b04044e24160605d3e110b0118180b018a82c1a60600c2200021058180808858089e6
  | 6, 0, 12 => 0x5820220420871810112785802046062241016020f994e0b040442c0460401c22160001184c08088594c0460602cd6110b06990a080885808466060206616020f98180b04090084164305c10110b0118e40b018442c7160602c06160829582e0808858020460b82022160205581808088e400226
  | 6, 0, 13 => 0xf2ac10110b0118e80808800081c60602c2216352a9816110b0140814648820221602119810110b0105c1c60585802041f051818080b0107c9060f0202c041f119810110b0041c0460602c10110b04191a0808858084665482c10490b011816080885950046062281016020f9810570885800046
  | 6, 0, 14 => 0x61942216020518160808858081560612010110b0118180b042c02ca561582022160211981016008107caf6040442c01000418180b512b8083e60620c101102105818ad2d0442c0460602022ac0b01181808300441c046040442c042324d82e94040442c0460602c22042085183c110b00008146
  | 6, 0, 15 => 0x602022b80b0418180b3003c0814606021381602241818b7040442c1060582022010481196c0b040442c0460602c22020b0518400b5a844084160620c06110b0118180b0405808b46060200c2a0b01194817040442c046062cc221602051964080885808466060202216022c581817040444a046
  | 6, 1, 0 => 0x602c06110b0c58180b4a8440841606020223911119818ba040442c0460582054160094983c512d0442c046040cc221602071818110b010287a6062e410110b01183c17040442c1060605c2c041f0518e40b04058e23e60600c2204209198180b5104464046060213816020f98180b018a82c106
  | 6, 1, 1 => 0x5f82c10110b0418180b0403c08c16058200e1102105980bf040442c8065f02c10110b011810112f858084660602c2c101f1a18180b1505808286062f41011021058186d04044084160602d78110b0698105708858084660602022165d8118180b040444a046040442c0448071816031505802046
  | 6, 1, 2 => 0x5820225f0210581603038442c046040442c01081198300808858020460620c1016020f981808030442c1060602c06111c88992289040442c0460f30010110b20183cc3040442c0460602c2c041f051818110b010289060f0442c040a11981608610442c0460602022160701184e0b040442c046
  | 6, 1, 3 => 0x18442c00020718180b08810826860612010110810581817018a82c0460580c225f0b01181808021047c4660602c0611148118400b5a858083e6000782e030b01158c0b04044084160585802041f1a1810760885800046040440004208719100b04044021060602c06080105998a0b040442cc46
  | 6, 1, 4 => 0x240202201021058180b088582028606020221602321818c7040442c106062ac06110b011810110b00400046040442c00020558186408858084660580c22160084192818040442c046062602216020518180b08914084160600c2c041f119818ab040440841605820221608129816080880420416
  | 6, 1, 5 => 0x605c1011081058160803858083e66582c10110b0118180b018a82c0460602c1039110f98180b270a82c0460602cc811021058180b12058081460600c2c0f021198180b650442c1060602c0604208f98180b0e8442c0460602c2277020518160823858081560602d2a16020f981608648442c046
  | 6, 1, 6 => 0x602c10490b04181011021048c1c60405800041f07181817018442c1061b09810110b041816082f858083e64405c10110081197e08088580880605b282216008118180b2d84408416058442c01020a1818cd040442c0460602c060f021058180b660442c0460602c06110d8118180b01a5808416
  | 6, 1, 7 => 0x602c8a16020f9818110210428466062ac1016020f981874040441c04605820221602341806110b0108c1c6058202c01080f982e0808858084a60602c06cf0b0119484804044084160602c06ce0b0418180808858204660602c06020b0118184d040442c1060f020221607011818c0040442c3c6
  | 6, 1, 8 => 0x602c06110b0418180b4a858082860602c10391208981865040442c1060602c9c110b0418180808838082263902c10110b3119aa17040442c0460605c2216020a1818080885808d460634c10110b01183c0b0411c2c106061201011023498180b0404420416060202205000118180b0885808d16
  | 6, 1, 9 => 0x580c22160081181848018442c04605938221600811810110b004082e604045ac160081181016020f8f04660605c1016080f981608088140004605820be240b011948170404408416058202201021058180b040442c346061201011021058180b041801e1060602d9c16020a18180b04044e6106
  | 6, 1, 10 => 0x40440200078118169404044084160582008411f1e194808088580846604058083e2307181608300041e0465b02c06110b0118180b08858082861302022160235d81817041242c0460582022020b00586c35040442c0463a0202201000118180808858207a60602cb616020f98180b088e444146
  | 6, 1, 11 => 0x605c1011398118180b0885808da6058442c01080518000c0580c041650602c1016080f99b20b040442c0460f0202216081198181704044084160602c10116c01181816020f82846605820221602065816034a0442c0460622410110b0419560808858081c60602c8a240b01181076198442c046
  | 6, 1, 12 => 0x7209810110b01181898040442c1060602dc6110b38997e080885800046058202c01020f98180b04045c2046061201016020f9816080885808e060602c10111cb7d8180b510455c1060605cd6110b1a983c0808814000460602dbc11023758180b021047c1460637010110b0118180b6d84408416
  | 6, 1, 13 => 0x720b010110b0118180b0404408e66088580814230718180b040902c1060f0302e030b011818031505808466040440200021058169404058083e6058202216081e18180815058a44660602c10113b8418181708858201460602138110b04181808088ec2c04605821ca110b0118180b0404408416
  | 6, 1, 14 => 0x612022160205183c0808858084664d05c10110b0118180b04045d6ea60602c101174ba181883040442c1060605d44115701183c1704044084160602c2216080518180b018a808416060202216021e98180b088e48a2260602cd6490b011806110b004000460605c1011738118180b040a8a4416
  | 6, 1, 15 => 0xba4410110b0118184801844084160602c10f002105810110b038081c67782c1011021058180b04044720960f0208e16000118180b040a82c1a60602c1096023b981616020f8f01460602c0611081058180b768442c1060602d2a110b0418180b08ab808ec6040580200020f98180b021047c686
  | 6, 2, 0 => 0x602c1049021058180b0404472f561b09810110210584c0808858083c60602c1010208f98180b089142c106060d416030b0118180b043d02c0460602c2216081a18180b088282c0460602c062a1c8598180b01bcc2c046063c810110b0418180b0881082286060202200023c583c0808858087a6
  | 6, 2, 1 => 0x1b09806110b0118180b04045f21660602cc8110b0418180b0405808f860602c06ce021058221600800081460602c1016291318180b0404444f760602c0616080f98180b04045ec046
  | 7, 0, 0 => 0x1003016030885808e0c0b820221602119c18a20c020221602383016e3040442c0470602c102a088e42ce0c05820220420bedc180b018442c040a3800180308858084660602c10f30885808e3606020221602119d800b040442c0102383016080885808fa71003016080881082e001582c10110b01181808088e42c04233a90180b0404408417
  | 7, 0, 1 => 0x602c10110b01408e0c058202216023f5c180b0405802041f383016087e0442c047062b416030885808e720602c10110b041d8a0c058202216023800180b01844084161b03016080881082e0c058202216020f1c1817040442c040838302e26040442c0470003016950885808c0c1a82c10110b011c180b04044720420b8302e082d0442c047
  | 7, 0, 2 => 0x602c10110220082e0c058202216080f9c000b0401c22160230301608800442c0471b03180080885808e0c059ac10110b041c3c0c040442c000238d8180b018442c0470614416080b0107ce000602c10111c8898180b040455c0420b87816a2040442c0470605c16080881082e0c058442c040a3fdc18fe0b82022160238301603088e42c047
  | 7, 0, 3 => 0x602c10110b011d4e0c0b8b010110b011c184d05820221602383016085a844084170605d80080885808e0b04046061602071c180b040459c0420b831440808858000470602c11020885808e7205820221600811c1608150442c040e383016080885809017061d016080885820e0c0580c221657011c000b0415c22160230302e0b018442c047
  | 7, 0, 4 => 0x7816110b01028c0c05820221607841c180b040442d05023830160808858081070602c10110b08820e0c05820221604811c16080885808520e3831800808858088070031816080885808c00040442c00020718000c0b8220616023030160308858088070602c10110b01098e0c0582092110b011e080c05820221602380016080897c2c046
  | 7, 0, 5 => 0x3022160001028c00062ac10110b0118e80b040442c01023830100608858000470f02c10110b00008e000582022160084183c0b041802216023800180b08858086860602c54110b01028e0c058202c041f051c180b040442c100e382c10110b004083e70f02c10110b01188e00060202c041f1198166b040442c0102383016035a8442c047
  | 7, 0, 6 => 0x602022470b00008e203902c10110b011c000c0580c2c041f30d8180b04058083e7390302e080885808e0c058207216020f9c18c005820221602382c10110b0041e0470582022160081044e0c05820221638841c1808300442c00023830ca0b040442c047000301608021047cc0c058442c0429051c3c0b041ec2216023800180b089142c046
  | 7, 0, 7 => 0x602c1016022007ce000605c10110b0418160808c242c01023830160808c202c0470602c10110b010f4e0c05c1c10110b011c180b830202216023878180808858084670605cd6080885808e0c058202cae020f9c1817058202c041f3800180b320442c0460602c10110b04116e0c0b820221602241c180b040442c04743944160808858081c7
  | 7, 0, 8 => 0x605c10110b01038e0c05820221619011c180b8582022160238301603040a82c0470605c10110b01044e00040442c04230718180b042d42c041f3831440808858084670f02c10110b01408e920602c10110b011c000c0596c221602300018512d0442c0460602c10110b011eae0c8502c10110b011c18173a0202216023800180b018581e046
  | 7, 0, 9 => 0x3016080885820c0c0580d44110b011c000c60020221640300018110b010284660602c10391205808e8c0602c10110b041c000b041d82216023000160808810821c60602cd6080885808e8805820221600811c3c0b041682216023c30180b040442c0470602c10110b01120e000b8202216008118180b51020220420b83016080885820417
  | 7, 0, 10 => 0x602c10110001082e0c05820c01102105c180b088e42c040a3b017e0b040442c0470602c10110b01044e0c058212c110b011c000c0584408410a30301603308442c0470602022160001020e0c058202c041f1a1c160808858020420b830900808858084178203010110b00008e0c04180221602119c18740582022160238302e080885808717
  | 7, 0, 11 => 0x440302e080885808e0c0b82c221602051c180b01820221608383016080891c084170602c06110b00008e0c0580cc0110b011c180b040442c045038301608088594c0470021816080885808c0b040442c0440071c6c0c058442c040a3800160808858020460002c10110b0102ac0c4c02c10110b011c000c2402022160230301608068442c047
  | 7, 0, 12 => 0x302e080885808c0c05820221635041c180b040442c0488382c060808858020470602022160211a1ee0c05a881016020f9c000b4a02022160230302e0808858084170002c1016020f8f0c0c8702c10110b011c180b018442c040d3830160815058085270602e1a080885808e0c0582160110b041c180b04046121602383016080885820a57
  | 7, 0, 13 => 0x602c4c080881082e0b04044725f0b011c180b040442c044db830160808c0c2c1070602c102a0885820e0c05820220420919c180b041802c041f383016080885808417000301616020f828d110602c10110b011c18080885808102338001808088581c04606020c0330885808e0c05b7810110b011c180b5e020221602383016080885808287
  | 7, 0, 14 => 0x602c06110b01020e0c0589806110b011c180b041802c0f023c50180b040442c0470630010110b0108ce0c058200e110b011c000c058202216023030160308858084670602c22160205226e0c05820221629041c180b04044e6160238302e03040442c0470602c10110b01224e0c05820220420bb9d180c05820221602383016080881020417
  | 7, 0, 15 => 0x630016030885808e0c0593810110b011c180b040440841743800180b040a82c5260602c10110b00420e0c040442c04231e9c1817040442c0435382c10110b004085270630016080881082e1e058202216021c5c000808858020002303016111c9142c0470602022160001038e0c05820220420b75c1608150442c0102383016080885808f17
  | 7, 1, 0 => 0x602c10110b0122ef160602c10110b011c1817040a82216023830160808bac2c1070582022160001038e000f05c10110b0118e40c040442c0423383010110b0108d1570602c10b00885808e000602c062a0b0118180b0f8202216023830a20b040442c107000316e080885808c0c0580c10110b011c180808858000438b83016a20885808147
  | 7, 1, 1 => 0x602cd6080881082e0c0580c221619011c000c05858083e34303016a2088595c0470602c10110b04028e0c05980221602051c1874040442c0423383016080885820e270003010110b0408cc0c058202c04080f9c180b130202c041f383010110b0107c4672882c10110b00408e0c35820221602119c180b040442c047fb83016080b0107c467
  | 7, 1, 2 => 0x602c10960881082e0c3a02c06110b011c000c0580c22160830d8180b040442c1070022016080880408c0c05a8810111c811c180b040a822160238301608088e42c1070630016080b0107ce0c0580cd6110b011c18080885808460e3830e80b04044084170003016080884082c0c040442c0f02119c1808088580822233830160808810823e7
  | 7, 1, 3 => 0x602c10110b46408e0c05820221602305c180b018442c04113830160808859d20470002c10110b01094c0c1e82c10110b011c000b04044020420b0301608088595c1070003090080881082c620602c10110b011c181705820221608383016088c0442c047061442e080885808e0c0582022770b011c180b040441e0420b83016080881044417
  | 7, 1, 4 => 0x4403010110b0108ce0c35a2410110b011c1817040442c040a3800180b650442c0460003016110b01050c0c05820c0111c811c180b0446c2216023830160808c682c0470602c10cf0885808e0c058216a110b041c180b040459c16083800160308858020461b02c10110b00408e0c0582022020b011c180b358442c0435382c10111c85802047
  | 7, 1, 5 => 0xd84c080885808c360605c10110b011c180b04058083e3c383016de04044084170605c10111c85808e0c0582022eb0b011c1874058202c041f383010110b010824670003016080b0407cc0c059bc10110b011c18ad0b8202216023800181704044084160602c10110b011eee0c059ac1016020f9c180b0885808100a38801817040442c047
  | 7, 1, 6 => 0x602c1016020f940ee40605c10110b011c180b018442c0420b80016080b004083e60605c10110b2b808e000602c06ce0b011818c0058442c040a3800180808858084660602c1016020887ce000613410110b0118180b5e00c2216023830900b040442c0470003016082485808c0c0582022160235dc180b018442c041438001817018442c046
  | 7, 1, 7 => 0x62082e080885808e0c0b82c10110b011c180b510202216083800180b040440416600030166b08858d4c0c01820221602119c180b040442c04553800180b04044e60460003016030885808c360602c10110b011c000c328202216023000180b270442c0460602c10111c85808e0c0582022390b089e380c058202216023800180b0404408416
  | 7, 1, 8 => 0x602c22160208828e0c05820220435105c180b04180221608383016080b010823e7061d016110b01028e000602c2216080518180808858020002383016110b0107c1470602cd6110b01028e00060202216021e98180b01820220420bb90180b040442c047000302e080b0107cc1e05820221600811c180b04058083e883800180b041801e046
  | 7, 1, 9 => 0x602c10117481082e0c0580c54110b011c180b018202c041f3830160808810a44170003130080885808c0c05820541102105c000c05a8822ae02303016e3040442c1073a0ac16080885808e1e0605c10110b011c180b018442c04353800180b04058083e60007810110b0108cd1d0602c10110b011c180b088581e040a38001889040442c046
  | 7, 1, 10 => 0x3016110b01028c0c058442c040a449c180b0885808410a38301626040442c1070602c1016021a87ce0c058202216023b1c000c05820481602302c10110b010391e70602d44080885808e0c0580c101607811c180b040442c107538301608088e4082270002c10110b010f0c000602c10113b8118180b32020221602383016080885808df7
  | 7, 1, 11 => 0xc8f82c10110b011c180b0404408410a3830160808858081a739030165b0885808e0c059bc06110b011c180b040a82c041f38301608300442c047
  | 8, 0, 0 => 0x3016080885808c0c05820221602105c000c0b8202216023030160808858087170002c10110b00408c0c05820221607811c180b040442c04113830e80b040442c0470003016080885820c0c058202216020f9c180b358202216023831800b040442c0470602c10110b01020e0c0589810110b011c180b04168221602383016080885808467
  | 8, 0, 1 => 0x602c10116705808e0c05820221657011c1817058202216023800180b018442c0461b03016080885808e0c0582022390b011c000c05820220420b030160808858081470003010110b0108cc0c2882c10110b011c180b040442c01023830160808858085270602c10118185808e0c0582054110b011c180b040442c043538301603040442c047
  | 8, 0, 2 => 0x602c10600885808e000602c2216020518180b510202216023800180b04058083e6
  | 9, 0, 0 => 0x180b040442c046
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
  | 0, 0 => 0xcf8fbc6183180000000000000000000000000000000000000000000000000000cf8c307de318000000000000000000000000000000000000000000000000000003838c0000000000000000000000000000000000000000000000000000000000007003801c07b000000000000000000000000000000000000000000000000000fc0ff07f83f80000000000000000000000000000000000000000000000000000007003801c07b00000000000000000000000000000000000000000000000000003838c00000000000000000000000000000000000000000000000000000000000380001c60000
  | 0, 1 => 0x380001c60000000000000000000000000000000000000000000000000000000cc0c3061831f8000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fff0007ffc0000000000000000000000000000000000000000000000000000000003801c00c000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000f00fc07e03e00
  | 0, 2 => 0xfffc307fff18000000000000000000000000000000000000000000000000000003838c1c60c7c0000000000000000000000000000000000000000000000000000000001e7ce7f0000000000000000000000000000000000000000000000000000ff03f81fc1ff000000000000000000000000000000000000000000000000000038c739c63383000000000000000000000000000000000000000000000000000307043821c203000000000000000000000000000000000000000000000000000cc0c306183180000000000000000000000000000000000000000000000000000ff8ffc7fe3f84
  | 0, 3 => 0xfc0ff06183180000000000000000000000000000000000000000000000000000ffffffe183180000000000000000000000000000000000000000000000000000fc0c307f831800000000000000000000000000000000000000000000000000000000007ffffff0000000000000000000000000000000000000000000000000000003801c00c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc7c73fffffff000000000000000000000000000000000000000000000000000f380007e60000
  | 0, 4 => 0xfffc33e183180000000000000000000000000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000003838c1c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0c301e7ce7f00000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000c73b39d9cd83000000000000000000000000000000000000000000000000000fffffffe03e00
  | 0, 5 => 0xfff0007de0000000000000000000000000000000000000000000000000000000fc7fffe39ffff0000000000000000000000000000000000000000000000000003383cc1e60e04000000000000000000000000000000000000000000000000000fffc300000000000000000000000000000000000000000000000000000000000fff38c0000000000000000000000000000000000000000000000000000000000cc7c33e19f1fb00000000000000000000000000000000000000000000000000003838c1c60c7c00000000000000000000000000000000000000000000000000003f00f807c07f
  | 0, 6 => 0xfff0000003fff000000000000000000000000000000000000000000000000000fffffffffc000000000000000000000000000000000000000000000000000000fffc306183180000000000000000000000000000000000000000000000000000ff8ffc7fe3f84000000000000000000000000000000000000000000000000000cf80007de00000000000000000000000000000000000000000000000000000000003801c00c000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000007ffc001ff84
  | 0, 7 => 0xc3fc0fe07f07f00000000000000000000000000000000000000000000000000033f3cf9e7ce7f000000000000000000000000000000000000000000000000000fff003801c07b000000000000000000000000000000000000000000000000000007003801c0000000000000000000000000000000000000000000000000000000380001c600000000000000000000000000000000000000000000000000000000380001c6000000000000000000000000000000000000000000000000000000003f38f9c7cc7f000000000000000000000000000000000000000000000000000fff38c6180000
  | 0, 8 => 0xcc0c300000000000000000000000000000000000000000000000000000000000000fff8003fff0000000000000000000000000000000000000000000000000000003801c00c0000000000000000000000000000000000000000000000000000003f38f9c7cc07000000000000000000000000000000000000000000000000000fff003801c0000000000000000000000000000000000000000000000000000000f803c01e0184000000000000000000000000000000000000000000000000000fc7c73e39f383000000000000000000000000000000000000000000000000000fc0c7063833f8
  | 0, 9 => 0x3f0001c7c000000000000000000000000000000000000000000000000000000f00fc07e03e00000000000000000000000000000000000000000000000000000fff003fffc0000000000000000000000000000000000000000000000000000003383cc1e60e04000000000000000000000000000000000000000000000000000fffc307de3180000000000000000000000000000000000000000000000000000fc7c73fffffff000000000000000000000000000000000000000000000000000cc0c306183180000000000000000000000000000000000000000000000000000fffc73ffff383
  | 0, 10 => 0xcc0c307ffffff000000000000000000000000000000000000000000000000000fc7c307f9f180000000000000000000000000000000000000000000000000000000fff8003fff000000000000000000000000000000000000000000000000000000fff8003fff0000000000000000000000000000000000000000000000000000ff03f81fc1ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffc07fffe00000000000000000000000000000000000000000000000000000fc0c307f83180
  | 0, 11 => 0x3f38f8000000000000000000000000000000000000000000000000000000000f00ff07e03f8000000000000000000000000000000000000000000000000000003f0001c7c000000000000000000000000000000000000000000000000000000fffc307fff180000000000000000000000000000000000000000000000000000f00fc00000000000000000000000000000000000000000000000000000000000f000007e00000000000000000000000000000000000000000000000000000000000fff8000c7c000000000000000000000000000000000000000000000000000000fcc0003e7c
  | 0, 12 => 0xcc0fb07d83d8000000000000000000000000000000000000000000000000000000038c0000c7c000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000f00fc07e03e000000000000000000000000000000000000000000000000000000ff00381fc07b000000000000000000000000000000000000000000000000000ffffffff83f80000000000000000000000000000000000000000000000000000fc0ff00000000000000000000000000000000000000000000000000000000000cf8fbc7de3dfc
  | 0, 13 => 0xff8ffc7fe3ffc000000000000000000000000000000000000000000000000000fff033fffc183000000000000000000000000000000000000000000000000000fff003fffc003000000000000000000000000000000000000000000000000000ff8ffc6183180000000000000000000000000000000000000000000000000000f07fc3fe1fe7b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8ffc00000000000000000000000000000000000000000000000000000000003003c01e00e00
  | 0, 14 => 0x3838c1c60c7c000000000000000000000000000000000000000000000000000cf8fbc0000000000000000000000000000000000000000000000000000000000f00c007e03000000000000000000000000000000000000000000000000000000fff38c7ffcc7c00000000000000000000000000000000000000000000000000003838c1c60c7c000000000000000000000000000000000000000000000000000ffffff801c07b0000000000000000000000000000000000000000000000000000070038000000000000000000000000000000000000000000000000000000000fc00007f80000
  | 0, 15 => 0xffc0003f840000000000000000000000000000000000000000000000000003073cf821ce7f000000000000000000000000000000000000000000000000000fc0ff07e03e00000000000000000000000000000000000000000000000000000fffc307fff180000000000000000000000000000000000000000000000000000f00fc0600300000000000000000000000000000000000000000000000000000000038c0000c7c0000000000000000000000000000000000000000000000000000380001c6000000000000000000000000000000000000000000000000000000033f3cf8000000
  | 1, 0 => 0xfc70007f9c000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fffc73ffff383000000000000000000000000000000000000000000000000000fff0001c60000000000000000000000000000000000000000000000000000000ffffbc7fffdfc0000000000000000000000000000000000000000000000000000380001c60000000000000000000000000000000000000000000000000000000007000001c000
  | 1, 1 => 0xffffffe3833800000000000000000000000000000000000000000000000000000380001c60000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000ffffffffe3f84000000000000000000000000000000000000000000000000000ff8ffc0000000000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000f070007e1c000000000000000000000000000000000000000000000000000000ffffff9c60c7c
  | 1, 2 => 0xfc38003e7b000000000000000000000000000000000000000000000000000fc7c73e39f383000000000000000000000000000000000000000000000000000cffc3fe1ff1ff000000000000000000000000000000000000000000000000000f38fcc00000000000000000000000000000000000000000000000000000000000000001c60c7c000000000000000000000000000000000000000000000000000ffffffe180000000000000000000000000000000000000000000000000000000f07fc380000000000000000000000000000000000000000000000000000000000003cf8000e7f
  | 1, 3 => 0xf000007e00000000000000000000000000000000000000000000000000000000000fff800007b000000000000000000000000000000000000000000000000000fc7c73e39f383000000000000000000000000000000000000000000000000000cc0fffe183fff0000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000ffffff801c000000000000000000000000000000000000000000000000000000ffffff801c000000000000000000000000000000000000000000000000000000fff0007ffc000
  | 1, 4 => 0xffffff81e018400000000000000000000000000000000000000000000000000003838c1c60000000000000000000000000000000000000000000000000000000cc0c306183180000000000000000000000000000000000000000000000000000ffffffe39f383000000000000000000000000000000000000000000000000000f00fc07fe3f84000000000000000000000000000000000000000000000000000f38fcc7e63e7c000000000000000000000000000000000000000000000000000fff003fffc00000000000000000000000000000000000000000000000000000003838c1c60c7c
  | 1, 5 => 0x33f0001e7c0000000000000000000000000000000000000000000000000000000003801c00c00000000000000000000000000000000000000000000000000000fffff07ffff8000000000000000000000000000000000000000000000000000003f0039c60000000000000000000000000000000000000000000000000000000fff000001c0000000000000000000000000000000000000000000000000000000f803c01e0184000000000000000000000000000000000000000000000000000ffffffe18318000000000000000000000000000000000000000000000000000003838c0000000
  | 1, 6 => 0xfffc307ffc000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000f00fc0000000000000000000000000000000000000000000000000000000000033f3cf9e7ce7f000000000000000000000000000000000000000000000000000fff0307ffc180000000000000000000000000000000000000000000000000000ffffff800318000000000000000000000000000000000000000000000000000000038f8000c7f000000000000000000000000000000000000000000000000000ff8ffc7fe3f84
  | 1, 7 => 0xfff0038000000000000000000000000000000000000000000000000000000000ffffff821c203000000000000000000000000000000000000000000000000000fffc407fff200000000000000000000000000000000000000000000000000000fc7ff3ff9fffb0000000000000000000000000000000000000000000000000000380001c60000000000000000000000000000000000000000000000000000000f07c007e1f000000000000000000000000000000000000000000000000000000f38c007e63000000000000000000000000000000000000000000000000000000ff80007fe0000
  | 1, 8 => 0xfffc007fff000000000000000000000000000000000000000000000000000000ffffffe003000000000000000000000000000000000000000000000000000000ffffffe19f1fb0000000000000000000000000000000000000000000000000000070038000000000000000000000000000000000000000000000000000000000fff000619c000000000000000000000000000000000000000000000000000000cf838c6180000000000000000000000000000000000000000000000000000000307043821c203000000000000000000000000000000000000000000000000000fff003fffc07b
  | 1, 9 => 0xcc7c33e183180000000000000000000000000000000000000000000000000000c00c006003000000000000000000000000000000000000000000000000000000fffc33ffff180000000000000000000000000000000000000000000000000000fc0ff07f83f80000000000000000000000000000000000000000000000000000ffffff8003383000000000000000000000000000000000000000000000000000fc0fc07f83e00000000000000000000000000000000000000000000000000000cc0c307de3dfc0000000000000000000000000000000000000000000000000000003cf8003fff
  | 1, 10 => 0x3fff00000000000000000000000000000000000000000000000000003f000001c000000000000000000000000000000000000000000000000000000ffffbc0000000000000000000000000000000000000000000000000000000000000ffc0003fff000000000000000000000000000000000000000000000000000fff0007ffff84000000000000000000000000000000000000000000000000000fc7000639c0000000000000000000000000000000000000000000000000000000ff03f81fc1ff0000000000000000000000000000000000000000000000000000000007de3dfc
  | 1, 11 => 0x78000000000000000000000000000000000000000000000000000fc7ff3ff9ff83000000000000000000000000000000000000000000000000000f00c406203200000000000000000000000000000000000000000000000000000fffc30001c000000000000000000000000000000000000000000000000000000fc0ff07f83f8000000000000000000000000000000000000000000000000000003f00f807c07f000000000000000000000000000000000000000000000000000ffffffe39f383000000000000000000000000000000000000000000000000000fc7c73e39f383
  | 1, 12 => 0x380001c60078000000000000000000000000000000000000000000000000000fc7c73e39f383000000000000000000000000000000000000000000000000000cfffbfe183180000000000000000000000000000000000000000000000000000ffffffffff180000000000000000000000000000000000000000000000000000ff8ffc7fe3f84000000000000000000000000000000000000000000000000000f00fc07e03e0000000000000000000000000000000000000000000000000000003838c00000780000000000000000000000000000000000000000000000000000000001c60c7c
  | 1, 13 => 0xffffffe39c000000000000000000000000000000000000000000000000000000cc0c306183180000000000000000000000000000000000000000000000000000fc0ff07f83f800000000000000000000000000000000000000000000000000000c7033819c183000000000000000000000000000000000000000000000000000ff8ffc7fe3ffc00000000000000000000000000000000000000000000000000003838c1c60c04000000000000000000000000000000000000000000000000000fc7c73e39f3fb000000000000000000000000000000000000000000000000000007003801c003
  | 1, 14 => 0xfc0c706383380000000000000000000000000000000000000000000000000000fc7c73e39f383000000000000000000000000000000000000000000000000000fffffffffff87000000000000000000000000000000000000000000000000000fc0c706383380000000000000000000000000000000000000000000000000000c07c03e01f07b000000000000000000000000000000000000000000000000000fffc307fff180000000000000000000000000000000000000000000000000000000c738003383000000000000000000000000000000000000000000000000000fc0c706383380
  | 1, 15 => 0x3800c006007c000000000000000000000000000000000000000000000000000fffc33ffff1fb000000000000000000000000000000000000000000000000000000000001c07b000000000000000000000000000000000000000000000000000cc7c33801c07b000000000000000000000000000000000000000000000000000fc7c7380000000000000000000000000000000000000000000000000000000000000007fe3f84000000000000000000000000000000000000000000000000000ff8ffc7fe3f8400000000000000000000000000000000000000000000000000003f38f9c7cc7f
  | 2, 0 => 0xf00fc07e03e78000000000000000000000000000000000000000000000000000f38fcc1c60c7c0000000000000000000000000000000000000000000000000000003801c00c78000000000000000000000000000000000000000000000000000ffffff9c60000000000000000000000000000000000000000000000000000000cc00006180000000000000000000000000000000000000000000000000000000cfffbffdffdff0000000000000000000000000000000000000000000000000000070038000078000000000000000000000000000000000000000000000000000cf8fbc1c60c7c
  | 2, 1 => 0xfff8000000000000000000000000000000000000000000000000000000000ffffc3ffffe7b000000000000000000000000000000000000000000000000000f3ffcffe7fe7f000000000000000000000000000000000000000000000000000ffffffffffe00000000000000000000000000000000000000000000000000000f07fc3801c07b000000000000000000000000000000000000000000000000000fff0007ffc07800000000000000000000000000000000000000000000000000003f38f801c07b0000000000000000000000000000000000000000000000000000073839c1cc7b
  | 2, 2 => 0x7000001c000000000000000000000000000000000000000000000000000000fffffffffcc7c000000000000000000000000000000000000000000000000000000003800007b000000000000000000000000000000000000000000000000000fffffffffc07b0000000000000000000000000000000000000000000000000000c00300180180000000000000000000000000000000000000000000000000000007003801c07b000000000000000000000000000000000000000000000000000ffffff9c7cc7f000000000000000000000000000000000000000000000000000007003801c07b
  | 2, 3 => 0xfff38c1c60c7c0000000000000000000000000000000000000000000000000000000006183180000000000000000000000000000000000000000000000000000fffffffe63e7c000000000000000000000000000000000000000000000000000fffffffde3dfc000000000000000000000000000000000000000000000000000c38f8c7c63c7c00000000000000000000000000000000000000000000000000003f38f9c60c7c0000000000000000000000000000000000000000000000000000380001c60078000000000000000000000000000000000000000000000000000cc0fb07d83d80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xefbfbdf9cb9cd000000000000000000000000000000000000000000000000000efbf397def9ad000000000000000000000000000000000000000000000000000ab9bacd94294c00000000000000000000000000000000000000000000000000054f4d7a6bd6fb000000000000000000000000000000000000000000000000000ff6ffb7fdbf9f000000000000000000000000000000000000000000000000000ddfdffeffffff000000000000000000000000000000000000000000000000000ab9bac9000040000000000000000000000000000000000000000000000000000ab92005d64020
  | 0, 1 => 0x890928494290c000000000000000000000000000000000000000000000000000ab9b285d6692c000000000000000000000000000000000000000000000000000cdbdbdedefdfd000000000000000000000000000000000000000000000000000ffffff9000040000000000000000000000000000000000000000000000000000fff2007ffc020000000000000000000000000000000000000000000000000000ff6ffb7fdbf9f0000000000000000000000000000000000000000000000000008999accd66d7c000000000000000000000000000000000000000000000000000f24fc27e13e12
  | 0, 2 => 0xffff397fff9ad000000000000000000000000000000000000000000000000000ab9bacdd66d7c00000000000000000000000000000000000000000000000000000000006346320000000000000000000000000000000000000000000000000000db03d81ec1ed000000000000000000000000000000000000000000000000000ab96535d652a300000000000000000000000000000000000000000000000000099496a4b52b0e000000000000000000000000000000000000000000000000000cd2d3969cb98d000000000000000000000000000000000000000000000000000ab0b285942904
  | 0, 3 => 0xff6ffb79cb98d000000000000000000000000000000000000000000000000000fffffff9cb9cd000000000000000000000000000000000000000000000000000ff6ffb7fdbf9f0000000000000000000000000000000000000000000000000000000006ffffbf000000000000000000000000000000000000000000000000000ab9bacdd66d7c0000000000000000000000000000000000000000000000000005464d3269969b00000000000000000000000000000000000000000000000000054645326bd6b3000000000000000000000000000000000000000000000000000fbd2007f74020
  | 0, 4 => 0xfffffff9cb9cd000000000000000000000000000000000000000000000000000fff2001000000000000000000000000000000000000000000000000000000000ab9bacdd6696c000000000000000000000000000000000000000000000000000cd2d3969cb98d000000000000000000000000000000000000000000000000000cd2d3906346320000000000000000000000000000000000000000000000000000090848424478000000000000000000000000000000000000000000000000000a62b915c8ac91000000000000000000000000000000000000000000000000000fffffffe13e52
  | 0, 5 => 0xfff2007dec020000000000000000000000000000000000000000000000000000546dffa29bfdf0000000000000000000000000000000000000000000000000006626113089089000000000000000000000000000000000000000000000000000ffff391000000000000000000000000000000000000000000000000000000000fffbac9000040000000000000000000000000000000000000000000000000000ddfdffeffffff000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000090048024060
  | 0, 6 => 0xfff2001003f9f000000000000000000000000000000000000000000000000000fffffffffc060000000000000000000000000000000000000000000000000000ffff3979cb98d0000000000000000000000000000000000000000000000000002202001000000000000000000000000000000000000000000000000000000000efb2007dec020000000000000000000000000000000000000000000000000000ab0ba85d42d1c00000000000000000000000000000000000000000000000000054f4d7a6bd6fb00000000000000000000000000000000000000000000000000054f92826be924
  | 0, 7 => 0xc09d04e82786000000000000000000000000000000000000000000000000000032d2c69634672000000000000000000000000000000000000000000000000000fff6d7b6bd6fb00000000000000000000000000000000000000000000000000054f4d7a6bc060000000000000000000000000000000000000000000000000000efb6117ded0a9000000000000000000000000000000000000000000000000000ab9bacdd6696c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffbacf9ca94c
  | 0, 8 => 0xcd2d390000000000000000000000000000000000000000000000000000000000000dff8003fdf000000000000000000000000000000000000000000000000000f24fc27e13e12000000000000000000000000000000000000000000000000000ff6f7b7bdbb87000000000000000000000000000000000000000000000000000fff6d7b6bc0600000000000000000000000000000000000000000000000000005944ea275171600000000000000000000000000000000000000000000000000054645322992830000000000000000000000000000000000000000000000000000090848424478
  | 0, 9 => 0xfff2007ffc020000000000000000000000000000000000000000000000000000f66fd37e9be9b000000000000000000000000000000000000000000000000000fff6d7fffc0600000000000000000000000000000000000000000000000000002202001000000000000000000000000000000000000000000000000000000000ffff397def9ad0000000000000000000000000000000000000000000000000005464536ffffbf000000000000000000000000000000000000000000000000000dd6dfb6fdbf9f000000000000000000000000000000000000000000000000000fff6537ffd2a3
  | 0, 10 => 0xcd2d396ffffbf000000000000000000000000000000000000000000000000000ffff397fff9ad0000000000000000000000000000000000000000000000000000004d780016d30000000000000000000000000000000000000000000000000000009ee8002f5600000000000000000000000000000000000000000000000000004b01580ac0e10000000000000000000000000000000000000000000000000004424112089089000000000000000000000000000000000000000000000000000ffffc27fffe32000000000000000000000000000000000000000000000000000ff6f397fdb98d
  | 0, 11 => 0xffffff9000040000000000000000000000000000000000000000000000000000f24ffb7e13f9f000000000000000000000000000000000000000000000000000ffff397fff9ad000000000000000000000000000000000000000000000000000fff6117ffd0a1000000000000000000000000000000000000000000000000000f24fc23611612000000000000000000000000000000000000000000000000000f242007e10000000000000000000000000000000000000000000000000000000000dff8002d5c000000000000000000000000000000000000000000000000000000dee8003f5e
  | 0, 12 => 0xff6ffb7fdbf9f0000000000000000000000000000000000000000000000000008909acc942d5c000000000000000000000000000000000000000000000000000fffb287ffe92c000000000000000000000000000000000000000000000000000fb4fea7f53f1e0000000000000000000000000000000000000000000000000000db01581ec0e9000000000000000000000000000000000000000000000000000ffffffffdbfdf000000000000000000000000000000000000000000000000000ff6ffb1000000000000000000000000000000000000000000000000000000000efbfbdfdefdfd
  | 0, 13 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fff2117ffc0a1000000000000000000000000000000000000000000000000000fff6537ffd2a3000000000000000000000000000000000000000000000000000fffffff9cb9cd000000000000000000000000000000000000000000000000000f6ffd7febfefb0000000000000000000000000000000000000000000000000005044c22611612000000000000000000000000000000000000000000000000000ffffff90000400000000000000000000000000000000000000000000000000003242c21610612
  | 0, 14 => 0xefbfbdfdefdfd000000000000000000000000000000000000000000000000000efbfbd9000040000000000000000000000000000000000000000000000000000f24fc27e13e12000000000000000000000000000000000000000000000000000fffbacfffed7c000000000000000000000000000000000000000000000000000fbdfeeff77f7e000000000000000000000000000000000000000000000000000ffffffb6bd6fb00000000000000000000000000000000000000000000000000054f4d78000040000000000000000000000000000000000000000000000000000ff66d37fd969b
  | 0, 15 => 0x92800029040000000000000000000000000000000000000000000000000001040c68210652000000000000000000000000000000000000000000000000000ff6ffb7e13e12000000000000000000000000000000000000000000000000000fffffb7ffffbf000000000000000000000000000000000000000000000000000f24fc278038000000000000000000000000000000000000000000000000000000009ac8002d5c000000000000000000000000000000000000000000000000000efb2007dec02000000000000000000000000000000000000000000000000000032d2c69000040
  | 1, 0 => 0xfff2007ffc020000000000000000000000000000000000000000000000000000ffffffb611652000000000000000000000000000000000000000000000000000ffffffd94294c000000000000000000000000000000000000000000000000000ffff7b7fffbaf000000000000000000000000000000000000000000000000000fff2005d64020000000000000000000000000000000000000000000000000000ffffbdffffdfd000000000000000000000000000000000000000000000000000229200142402000000000000000000000000000000000000000000000000000054f00026bc020
  | 1, 1 => 0xffffff9000040000000000000000000000000000000000000000000000000000ab9284dd64060000000000000000000000000000000000000000000000000000ffffffb0890c9000000000000000000000000000000000000000000000000000ffffffd942944000000000000000000000000000000000000000000000000000ab0b281000000000000000000000000000000000000000000000000000000000fff6c27ffd632000000000000000000000000000000000000000000000000000f6f2007ebc020000000000000000000000000000000000000000000000000000ffffffdd66d7c
  | 1, 2 => 0xdd78003edb000000000000000000000000000000000000000000000000000dd6d7b6bdbb8f000000000000000000000000000000000000000000000000000cdbd3de9ef9ed000000000000000000000000000000000000000000000000000fbdfee90000400000000000000000000000000000000000000000000000000000000004d66d3c000000000000000000000000000000000000000000000000000fffffff9c8040000000000000000000000000000000000000000000000000000f6ffd790000400000000000000000000000000000000000000000000000000000000c68000652
  | 1, 3 => 0xf246c27e11612000000000000000000000000000000000000000000000000000000dff80016db0000000000000000000000000000000000000000000000000001040420210202000000000000000000000000000000000000000000000000000cd2dffe9cbfdf00000000000000000000000000000000000000000000000000050d4c6a63567a000000000000000000000000000000000000000000000000000ffffffb6bc060000000000000000000000000000000000000000000000000000ffffffb6bd0e9000000000000000000000000000000000000000000000000000fff6117ffd0a9
  | 1, 4 => 0xffffff9140144000000000000000000000000000000000000000000000000000ab9bacdd640600000000000000000000000000000000000000000000000000008909284942904000000000000000000000000000000000000000000000000000ffffffb2992c3000000000000000000000000000000000000000000000000000f24fc27f53f16000000000000000000000000000000000000000000000000000fbdfeeff77f7e000000000000000000000000000000000000000000000000000fff6d7fffd0e90000000000000000000000000000000000000000000000000002292849424470
  | 1, 5 => 0x32d2001634020000000000000000000000000000000000000000000000000000a20b805c02c10000000000000000000000000000000000000000000000000000fffffb7ffffbf000000000000000000000000000000000000000000000000000fff6d7dd64060000000000000000000000000000000000000000000000000000fff20036bc0200000000000000000000000000000000000000000000000000000900280140104000000000000000000000000000000000000000000000000000ffffffffdbfdf000000000000000000000000000000000000000000000000000ab9bacd940040
  | 1, 6 => 0xffff397ffc020000000000000000000000000000000000000000000000000000ffffffb6996db000000000000000000000000000000000000000000000000000f24fc210000000000000000000000000000000000000000000000000000000002292049024060000000000000000000000000000000000000000000000000000fff2397ffc1ad000000000000000000000000000000000000000000000000000ffffff90039cd000000000000000000000000000000000000000000000000000000dff8003fdf000000000000000000000000000000000000000000000000000ef2f3979cb98d
  | 1, 7 => 0xfff6d79000040000000000000000000000000000000000000000000000000000ffffff9210242000000000000000000000000000000000000000000000000000fff6427ffd222000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ab92005d64028000000000000000000000000000000000000000000000000000f6ff117ebf8a9000000000000000000000000000000000000000000000000000fbdf287f7792c000000000000000000000000000000000000000000000000000ab92005d64020
  | 1, 8 => 0xffff007fff820000000000000000000000000000000000000000000000000000fffffff803840000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000054f4d7a0890c9000000000000000000000000000000000000000000000000000fff2007ffc020000000000000000000000000000000000000000000000000000efbbacf9c80400000000000000000000000000000000000000000000000000001040420210202000000000000000000000000000000000000000000000000000fff6d7fffd6fb
  | 1, 9 => 0xddfdffe9cb9cd000000000000000000000000000000000000000000000000000c00d006803800000000000000000000000000000000000000000000000000000ffffffffff9ed000000000000000000000000000000000000000000000000000f24fc27e13e12000000000000000000000000000000000000000000000000000ffffff90012c3000000000000000000000000000000000000000000000000000ff6fc27fdbe12000000000000000000000000000000000000000000000000000cd2d396defdbd0000000000000000000000000000000000000000000000000000000c68003fdf
  | 1, 10 => 0x3f9f000000000000000000000000000000000000000000000000000fff20036bc020000000000000000000000000000000000000000000000000000ffffbd90000400000000000000000000000000000000000000000000000000000009280003f9f000000000000000000000000000000000000000000000000000fff2007ffe924000000000000000000000000000000000000000000000000000546000229800000000000000000000000000000000000000000000000000000009902c81641640000000000000000000000000000000000000000000000000000000006defdbd
  | 1, 11 => 0x44b495a4ad4f9000000000000000000000000000000000000000000000000000f66fd37e9be930000000000000000000000000000000000000000000000000005044422211202000000000000000000000000000000000000000000000000000ffff3936bd0a9000000000000000000000000000000000000000000000000000f66fd37e9be930000000000000000000000000000000000000000000000000000db03d81ec1ed000000000000000000000000000000000000000000000000000fffffffbdbbcf000000000000000000000000000000000000000000000000000546453229928b
  | 1, 12 => 0xab9bacdd66d7c0000000000000000000000000000000000000000000000000000420110088081000000000000000000000000000000000000000000000000000fffffff9cb9cd000000000000000000000000000000000000000000000000000ffffffffff9ed000000000000000000000000000000000000000000000000000fb4fea7f53f16000000000000000000000000000000000000000000000000000a20b005802800000000000000000000000000000000000000000000000000000ab9bacdd66d7c0000000000000000000000000000000000000000000000000000000000424430
  | 1, 13 => 0xffffffb2980400000000000000000000000000000000000000000000000000004424112089081000000000000000000000000000000000000000000000000000fb4fea7f53f160000000000000000000000000000000000000000000000000000420110088081000000000000000000000000000000000000000000000000000ab9bacdd66d7c000000000000000000000000000000000000000000000000000ab0b28594290400000000000000000000000000000000000000000000000000054f4d7a6bd6fb0000000000000000000000000000000000000000000000000005464532299283
  | 1, 14 => 0x5464d32699693000000000000000000000000000000000000000000000000000ff6f7b7bdbb87000000000000000000000000000000000000000000000000000cd2d3969cb98d000000000000000000000000000000000000000000000000000d4fdd7eebfefb000000000000000000000000000000000000000000000000000fffb287ffe9240000000000000000000000000000000000000000000000000000004530001283000000000000000000000000000000000000000000000000000dd6d7b6bdbb8f
  | 1, 15 => 0x9902c816416c000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000000000026bd6bb000000000000000000000000000000000000000000000000000ddfdffa6bd6fb00000000000000000000000000000000000000000000000000054645300000000000000000000000000000000000000000000000000000000000000004942904000000000000000000000000000000000000000000000000000ab0b28594290c00000000000000000000000000000000000000000000000000032d2c69634672
  | 2, 0 => 0xf2dfc6fe37e7a000000000000000000000000000000000000000000000000000fbdfeedd66d7c000000000000000000000000000000000000000000000000000a29b84dc26c78000000000000000000000000000000000000000000000000000ffffffdd64060000000000000000000000000000000000000000000000000000cd200069c8000000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000054f4d78424478000000000000000000000000000000000000000000000000000efbfbddd66d7c
  | 2, 1 => 0xdff8000040000000000000000000000000000000000000000000000000000ffffd7ffffefb000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffffffe72000000000000000000000000000000000000000000000000000f6ffd7b6bd6fb000000000000000000000000000000000000000000000000000fff284fffc478000000000000000000000000000000000000000000000000000ffffffb6bd6fb000000000000000000000000000000000000000000000000000f6ffd7febfefb
  | 2, 2 => 0x54f41126bd0a9000000000000000000000000000000000000000000000000000fffffffffed7c0000000000000000000000000000000000000000000000000000004d780016db000000000000000000000000000000000000000000000000000fffffffffd6fb0000000000000000000000000000000000000000000000000000d203901c818d00000000000000000000000000000000000000000000000000004b01580ac0e9000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000010d0c68634672
  | 2, 3 => 0xfffbacdd66d7c00000000000000000000000000000000000000000000000000000000069cb98d000000000000000000000000000000000000000000000000000ffffffff77f7e000000000000000000000000000000000000000000000000000fffffffdefdfd000000000000000000000000000000000000000000000000000eb9facfd67d7c000000000000000000000000000000000000000000000000000ffffffdd66d7c000000000000000000000000000000000000000000000000000ab9284dd64478000000000000000000000000000000000000000000000000000ef2fb97dcbd9d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 288 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 288 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 288 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 288 then wireAt i else 0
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
  | 5 => 4
  | 6 => 314
  | 7 => 199
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xeaf65178a945db655a12ef6b1d55189a
  | 6, 0 => 0x1b086a1c19b9c86819264f941914119e184d71d417f42600178f9dc81788298117802805170095b5167b58e81658ec5615ead3ea15459a96146dd67814498cb913e889c513e23a6c13b13c8e1359c01c132809e312ded9d7122e34fb1213a1ad1110845210ee9665105d60311026e4060f892d350f4a04650f3c20c30f07a79a0d8687440d0ff2510d0994b80ce919930c5e56100baab2fc0b902c6d0af31bda0aa1a232098a3f7e08d38c9608a1f52b073fa10a06b6b95906a5dad8060c226c05ecc2ee05eb79380567fa510518d5c504ad5dac0496165b0453e2e20438fa7d03ac249f0330b35302f9ec8601eda1a0017ce86501766d8100f8abef00412c3d
  | 6, 1 => 0x3d7b1e3a3d4cb9023d3209773cc117773c394efb3b7296e23b2fe9f03b2a790d3b1c0a203aed69dd3a5309ac395f96ae380ca035371fff3136d1397b35389f9734761335332ff082330b986832dfd22e32d838b3324f8518316c6b9a30bf5dbd2f4894ad2f1b08392e51b9772c05dd8b2baecc1d2b5964802af4af062ac299d12aaf4fd82a85910029f9f12b29c4b9f828d427a82733a62a2732949c26c8b86926bcb7da26b8bfe5266a5768264570c023a8da9422abcb4422a81639222f74ff21d6d2582188faba2039fdd71fe205301fbbaa661f97a2cb1f76f96f1f6f8b901f601c511ea65d111d0f04c81cbb6efa1cb356241c0015e91bdc203c1b171d28
  | 6, 2 => 0x6a20aca969904ec969749347684ea6b866e4cb6d66c490a266a1c10c660234196552ddc964f83f64648f1a2b64861f7663663c90628562b15f734c1e5f4a5e6d5e8bb1c25e1792275d9e8de65c624eb45bbb23a85a85e4375a2cc3f459e4d22058d7e6845773bdf356d8587356882d2e56803d4a542488375416fb6f5391b86c52e1023b529e8228509b8e21506d52fe50350d14500332434ecd1a174c272b8049bb56c149a39e0f49875221492e513d481af57146f8474e46c1b2c8463cc7e445eb319d45ba5e484421a80f43b89a5d439a5b434335859242a5c75141cecabe417c5d4241777e7340d79020409f53bf402f62f53fa021c53f313b653ee66aa5
  | 6, 3 => 0xaeec9bcaae651889ae2cb85badcd0e94acddf1abacd99b96ac14a2e9aa4ba25ea70aed3fa66877f9a5da21c6a3593a05a2dee76ea10aac6aa048e4049ed629319ea8900c9dccd3d09d47d3639babfd5e9b8bfdb199357d9197f9279a96221b21956cd1a79263423c909d675b903715b2902d5b0c8f8431c68f40cfbb8c57b53c8a4f9bed896611f288f21cc988d605128765a6d085eb68b784a53b928490d6448199417f8192eb9980f382ad8038e4a07f5b88137d80b43b7be78f4578101b4377ba2a27776a2b53772d50a8764d3db574bcc57d73ab061772d87a3472afaa277211471c71c71b6c71976acb6ff442ca6cd020406c5e9d666b46915f6a5146a3
  | 6, 4 => 0xf61649e1f5ff2455f4b1393ef389f601ebed4b1aebb7756ce836ca65e82aec11e7f44a52e73dcc11e526679de458c67ce17cf3aadfaa6a2ade3480bcdc270072db2c04c2d78489b0d43a869fd39be04fd11892ced079d3c6d02c02fdcf171212ce46ef54cc192f7bc9465d40c89d7b8fc87d0e7ec6fa342cc686746bc52d6e65c48f09f6c463bb14c3248b03c2292b6bc060a091bff6950abf1a8222bebd2cbbbd015709bc896e54bc0e880fbbc01f92bbbfaef8bb8a5aaab9695cedb8a2345fb8852f28b574c2ceb187c3e5b0b62913b0b523e8b03b1c5fb0167aacaff5a17baf6f0579aef7fbef
  | 7, 0 => 0x3578c84e3544324d33513a60313507a630a941482d6782ad2d5cd03e2cbbaac6292e66d928b52a302862de5626b60929257200952563fe192538d7852521fe0625029ba324c4815c241a19e723bebf212358f6eb2232fccd21da3c20212bd5321ed943511dbf2e791c91f0b51c7f660e1c1d526b1b96e8611a28899f19e4b4771983ef5b196939d21957081117c2485d17a485a0167ebc1d161ad833147387c8129b1125122bc8a90f88aeee0f52f7e70dbed9ef0db3a33c0d359d660d16e72c0c23ba7d0c0c577e0b0770120ae68dfb07852a5a07540f0806c8af810626d8910621f9fe05a02dba046cf47e0402104d03edab490346c6ec02f5fddb0122554d
  | 7, 1 => 0x84d2c175848b98f3831991368302b3d67a5ac63379ff8fe979fc07f678ba6f2e7547f2db71cfa26f6f1f7e7a6c96dad26bf88c416986998d694152886640f86d6608c41364a8dd9c62a0b64a62125aeb61b0ce8d618d5a7e603fd0126001d5a75fecffb25eec2d245b8b47325ab5abb15a24f22f59bf3e1358871ddb563d6c9d560409b255e7a0d654bb1162538ed0be5310cae851903a3d51529dc450d632f750c1bb7d4e31041e4d2f3c8a4cfebf194b8b4c2a4b5b950a4b550f7147e5621746f3f1d645d1eda144efaef64433319842d860fb4125de8a40fd5c893f1911403d084ce73cd4cbae3c05e1c63b9517d93889bf7238495668375c328c35db2393
  | 7, 2 => 0xec58a0dbec01c0ebe7303527e666e665e1edd638df1b03fddccedae9dc851221dc5b1b28db7c6105db27b5cbda5e734ed982c8fbd7fdd228d7c3a15ed673bc16ca94fea2c8357a45c73f73a1c68acfd0c5ca4838c4cca2acc3101f35c0a94172c09467eac08ae272bbaec883bb5f66ffb97ac3e0b8b93da7b6df5327b3954d11b19e29acb158ad0fb0bd8805af99e6ccaf0a244eac584a90aa7319c3a837e8f9a5dd0329a5157678a4234630a3dc3944a304b735a0e18795a07a6a93a022680c9f33e81a9f1f0e929e60f45a9de491ff9a79e24f97e8ce81976de83c966e67f09437159c9291ef9691ffdd07911bcb6190016c728ff96af68fe353b785a3bc0f
  | 7, 3 => 0xfee14d72f542c7dcf303c3f4f08a2e90f0336d18efb5a3deeeca28f2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000000000000000000000010000000000002
  | 6, 0 => 0x40000000000000000000000000500000000000050000000000000000000000000500000000000000000000000000000000000000100000000000040000000000000000000000000000000000000050000000000000000000000000300000000000000000000000003000000000000300000000000010000000000000000000000000100000000000020000000000000000000000000000000000000010000000000003000000000000400000000000000000000000005000000000000300000000000030000000000000
  | 6, 1 => 0x50000000000005000000000000500000000000030000000000000000000000000400000000000010000000000000000000000000000000000000020000000000000000000000000300000000000000000000000003000000000000000000000000050000000000001000000000000400000000000040000000000000000000000000300000000000000000000000004000000000000000000000000010000000000001000000000000400000000000050000000000000000000000000200000000000020000000000000
  | 6, 2 => 0x40000000000001000000000000500000000000000000000000005000000000000000000000000040000000000003000000000000300000000000000000000000000000000000000100000000000000000000000002000000000000200000000000020000000000001000000000000000000000000040000000000004000000000000300000000000010000000000000000000000000000000000000050000000000005000000000000400000000000000000000000002000000000000300000000000040000000000000
  | 6, 3 => 0x50000000000003000000000000500000000000010000000000003000000000000200000000000000000000000005000000000000000000000000000000000000004000000000000100000000000010000000000003000000000000000000000000020000000000000000000000000200000000000010000000000003000000000000000000000000020000000000003000000000000400000000000010000000000000000000000000000000000000040000000000003000000000000100000000000000000000000000
  | 6, 4 => 0x300000000000050000000000001000000000000400000000000000000000000000000000000000100000000000040000000000004000000000000400000000000030000000000005000000000000300000000000010000000000002000000000000200000000000010000000000003000000000000000000000000000000000000000000000000000100000000000040000000000000000000000000300000000000040000000000000000000000000000000000000000000000000000
  | 6, 5 => 0x10000000000000000000000000000000000000050000000000001000000000000500000000000000000000000003000000000000300000000000030000000000002000000000000000000000000010000000000001000000000000000000000000000000000000004000000000000500000000000010000000000003000000000000100000000000000000000000004000000000000000000000000040000000000004000000000000000000000000020000000000001000000000000300000000000050000000000003
  | 6, 6 => 0x10000000000003000000000000500000000000050000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000500000000000040000000000000000000000000200000000000000000000000000000000000000100000000000000000000000000000000000000200000000000040000000000002000000000000100000000000000000000000005000000000000100000000000030000000000005000000000000400000000000000000000000000
  | 6, 7 => 0x30000000000004000000000000300000000000040000000000000000000000000500000000000000000000000000000000000000300000000000050000000000000000000000000000000000000020000000000000000000000000000000000000030000000000001000000000000400000000000020000000000000000000000000200000000000040000000000005000000000000300000000000000000000000000000000000000000000000000050000000000003000000000000100000000000020000000000002
  | 6, 8 => 0x5000000000000000000000000000000000000000000000000000200000000000000000000000005000000000000000000000000040000000000000000000000000000000000000000000000000004000000000000400000000000000000000000000000000000000000000000000010000000000005000000000000300000000000040000000000003000000000000500000000000030000000000000000000000000000000000000050000000000004000000000000000000000000000000000000004
  | 6, 9 => 0x40000000000004000000000000000000000000040000000000000000000000000500000000000000000000000000000000000000000000000000000000000000004000000000000500000000000000000000000000000000000000300000000000000000000000004000000000000500000000000000000000000005000000000000500000000000000000000000000000000000000500000000000030000000000000
  | 7, 0 => 0x2000000000000500000000000000000000000004000000000000500000000000050000000000005000000000000000000000000030000000000004000000000000300000000000050000000000001000000000000100000000000000000000000000000000000000500000000000010000000000005000000000000200000000000010000000000000000000000000100000000000000000000000003000000000000100000000000040000000000002000000000000400000000000010000000000000
  | 7, 1 => 0x50000000000000000000000000400000000000000000000000001000000000000200000000000000000000000003000000000000000000000000050000000000002000000000000200000000000010000000000003000000000000400000000000050000000000003000000000000400000000000020000000000004000000000000500000000000000000000000005000000000000400000000000040000000000005000000000000300000000000010000000000005000000000000100000000000000000000000000
  | 7, 2 => 0x3000000000000000000000000040000000000004000000000000000000000000040000000000005000000000000100000000000030000000000004000000000000300000000000030000000000005000000000000500000000000040000000000000000000000000000000000000000000000000003000000000000500000000000050000000000003000000000000300000000000000000000000005000000000000300000000000000000000000002000000000000100000000000050000000000002
  | 7, 3 => 0x300000000000040000000000000000000000000400000000000010000000000000000000000000000000000000020000000000003000000000000400000000000040000000000005000000000000000000000000000000000000004000000000000000000000000040000000000004000000000000500000000000020000000000005000000000000500000000000000000000000000000000000000100000000000000000000000005000000000000300000000000050000000000003
  | 7, 4 => 0x4000000000000400000000000000000000000004000000000000300000000000000000000000000000000000000100000000000020000000000001000000000000400000000000010000000000003000000000000500000000000040000000000002000000000000300000000000010000000000004000000000000000000000000000000000000000000000000000400000000000000000000000002000000000000500000000000050000000000000000000000000000000000000020000000000005
  | 7, 5 => 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000004000000000000000000000000040000000000004000000000000000000000000040000000000000000000000000000000000000040000000000003000000000000400000000000050000000000005000000000000000000000000040000000000005000000000000400000000000000000000000000
  | 7, 6 => 0x40000000000001000000000000000000000000040000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_528 : ∀ i, 528 ≤ i → i < 538 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 528 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 538 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))) (range_split (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)) (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 439 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 439 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 36 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 36 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (17215267861718166240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [11, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_76578__k10_aux

theorem PEqualNP.Outside.V_meta_76578__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267861718166240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267861718166240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76578__k10_aux.upper, PEqualNP.Outside.V_meta_76578__k10_aux.lower⟩
