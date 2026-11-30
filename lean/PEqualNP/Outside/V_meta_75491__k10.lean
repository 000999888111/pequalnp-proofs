import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75491__k10_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe888e000e888e000e888e000e888e000e888e000e888e000e888e000e888e000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa8a8888888880000a8a8888888880000a8a8888888880000a8a8888888880000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe888e888e000e000e888e888e000e000e888e888e000e000e888e888e000e000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8e888e888e000e8a8e888e888e000e8a8e888e888e000e8a8e888e888e000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 19), (5, 13), (6, 14), (7, 15), (7, 23), (9, 13), (10, 14), (11, 15), (11, 27), (12, 13), (12, 14), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 9, 10, 11, 11, 12, 12, 17, 18, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [19, 13, 14, 15, 23, 13, 14, 15, 27, 13, 14, 19, 19, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [30876890238477, 30816743918862, 30834007674381]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x758cecc8
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x7e07e0000000000000000000000000000000000000000000000000000000000061e61e00000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000000000060060000000000000000000000000000000000000000000000000000000000001991dd00000000000000000000000000000000000000000000000000000000000669bb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f47ee000000000000000000000000000000000000000000000000000000000075e6fe00000000000000000000000000000000000000000000000000000000007ff91100000000000000000000000000000000000000000000000000000000007546ee00000000000000000000000000000000000000000000000000000000005bbddd00000000000000000000000000000000000000000000000000000000002efbbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (7, 23), (7, 39), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [3, 3, 7, 7, 17, 18, 21, 21, 22, 33, 34, 37, 37, 38, 49, 49, 50, 52, 54]
def r2sG : List Nat := [19, 35, 23, 39, 19, 19, 23, 53, 23, 35, 35, 39, 53, 39, 51, 53, 51, 53, 55]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [23120433193747, 40712350798627]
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000639cc000000000000000000000000000000000000000000000000000000000005252f000000000000000000000000000000000000000000000000000000000000dadf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe8a000000000000000000000000000000000000000000000000000000000007d1f5000000000000000000000000000000000000000000000000000000000006b9cc0000000000000000000000000000000000000000000000000000000000056f7f000000000000000000000000000000000000000000000000000000000007ffff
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 13), (6, 14), (7, 15), (7, 23), (7, 39), (9, 13), (10, 14), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 19), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 6, 7, 7, 7, 9, 10, 11, 11, 11, 12, 12, 17, 18, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [19, 35, 13, 14, 15, 23, 39, 13, 14, 15, 27, 43, 13, 14, 19, 19, 23, 29, 53, 23, 30, 27, 29, 27, 30, 29, 30, 35, 35, 39, 45, 53, 39, 46, 43, 45, 43, 46, 45, 46, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [40772244280117, 66220763319566, 23348349701645, 66203248954638, 62905065344565, 7941750330147, 7942018769683, 48409485843981, 64017495100691, 30834546320141, 66202979732750, 23334744165685, 13225114350349, 40926929161525, 62905098571043, 48538333352717, 30816760696333]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 89
  | 6 => 559
  | 7 => 463
  | 8 => 35
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x12337cc3
  | 5, 0 => 0xa9bcac83a4147a089c0c59cc9ac9f35e97e0089795776cc59185f1ab911817a58f4176b68ecccb038ca1f6a58a773900881d8a71871d2eb87d06b4c278f95c1f78657161757be2b87470086d73cd00aa724c39b8723e08486b006ef06a0153b2698b786a5e9adde95def06025a10768359df37c558b4d59655d90662541f25c84d33e44a49e555fe4886f7a64620119a45d37124457a831343cc6b6a407261223ed5d0c93e0f01bd3931cda738343d4837b9bc98377c4b01355d1cd434da33003420ed102fa10cb62c79a9c22187b16c20c282d8202215df1e638b3a1a077bf218bfb06716756b9c0eb4da230d213aee0ca3b5de081f80210784ed8800993710
  | 5, 1 => 0xf71c1030f5d743a1ed7400c0e498c4b8e22a7efbe0a520e0de56981fdd1a5b1cdac88053d7c182b5d2b7ea94d214e2d1ccf85c3acba49ca0c8373744c77a450ec564ca62c1dc745ac158c543b99aefc4b7d79a33b4e03a77b434601dafa4f9caab23472d
  | 6, 0 => 0x11c71d001182c6e910fafe6d10d6ef0210adf8ef10ac4a07108dfb000fcbd60f0f39231c0f156b9a0f0a2ca10ef87a470eccb7400ec214200ea563de0d8147990d15d59f0cdf040e0cb543b20c76b2fc0c4321b50b8dbacc0b760dc10ae213d90ac0be340a5a9dcf0a0d2c480a07784409ad6c74097f425508d38c9608c0717608497536082a1dbb081f802107fe25ca07f0940f07bf15ee071ebcc6070b6e2706e534f106d9d89c06b6b9590670b57b0630c5f60573298d0567fa510524aa2c04c1295c0462e13503e84179033c60d90334891e02d338cd027b432e022760e601ccc7a901ba7324011fd1d60104b42a00b05d430084b00c004776160010041b
  | 6, 1 => 0x292d130828ebeb2e2866bf56282d806127ef97a227bf8f0327a448362791efa126b4e9aa267ffb08264570c02608ac4426057a5824df4c9e24afc783243c4f6223a8da9422cb4d0d22abcb4421f40ce021d6d25821cf4961219790b12142aef3212acd6b20962fe2204765262014b8841ee393ee1ed2190f1ea7e76f1df565bf1de8e6291d62fcac1ceeaed11cb356241b8989a61af080381ae554351adaf36e1ad82dc918a1f77718917f94185e1bcc185ae16018055b8e17e5a7ad17da74f31783d36c170d28fa170095b5169d48c8167b58e8165bdebe1654102915f4499915aa80d1151b48d314a3220b14a1cfb5146dd67813e889c513cc3ac31344de6f
  | 6, 2 => 0x3e12c7723d277efd3cc117773c904c443c153f903bcc4b8e3bc2caa43b3a508c3aefc9ab3ae2a9193a7dbf433a728eb63a0064ae39df606639a6d15b396b594f3961e227395f96ae394fcac63837a20037a5ab2f378bca1935fa32953582312935389f9734d6594234bd92e3340c055d33e1110033bf6f82333c765832b9d019329818b03218292a32008a2931e578e531be31623176bc313147a58630a120d93084bfb5306609ba30341d6c3022a2f92f364e4c2f16dd022e68368c2e346ced2e2d1f6d2dc3a2552d7eac952d02a99b2cfd4cb22cdb62292cb4fe952c9221e72c32b8762be944212b48e6342a7a04d92a410c03298caa252967649129450b27
  | 6, 3 => 0x56b21c8456803d4a55a8a4e4557f5c91557784d65528539555034bc2547c7bae542a3bbc541f25c853b79f1453ac12f0531098e052cf0c0851f33a3851eea6ae519eb464518ce16f516453ce50fcb6f24fd63c634ecd1a174e91b96f4dc57d5c4d69c4c14d66390b4d24cf014cee62974ce69ba94cad02654c3ac3c24b3060ba4ab453ea4a993d914a974fec4a42829849771633494735504926b51048ef7a5e485c344347a969a647a3798545eb319d45dc9cc345d63c9845c4616d448e9c83448677754421a80f43cfd02243cc6b6a43a5743a4323f83b42d567a8421efd334197cdb141814761417ae7e740726122405380cd3fd129013fa021c53e51fe3b
  | 6, 4 => 0x6e631fdf6e13b8366df384186d5d4dc16d19a2926cd3af3b6c1c3b6c6c1a783a6be43f45689eda76683745516821124f67ed7c8967b86005670c881e670627f366e4cb6d66b12f21661766a56606f81565c7f1e16515d9bc64ef0a7e64d792ef64127297632c349262b51302628562b1627b8a146218be6a61c51f9f61b265a1617feb5d6130f73c60c081b7606dc522602962276014a9d05f74a5595f726dc35f3c4a0f5f16df6a5e71f8f65e656a0e5dd275755d9e8de65d915def5d03b9ec5cfc81f05cf2b5ff5bef18b95bbb23a85b4dc5895b1d545e5a85e4375a68458d59f16d3b59cc583a5901f2e358fb905e589b9a1a58814a3c56d8587356c1f2db
  | 6, 5 => 0x88fcfe55888a4536886fe80b883d2e4d880cdd5b880a9cf587f0511687b9eaef85d6dadd8577d88584fccbd18490d6448432b50483e4fe5d83b1b73c82d256fe8277192481f06d12819b4b088182b75981414c058103242c80f382ad80ab32448076a51f805cec777fefa5537fde49677fd1af6b7fa1e4517f5d02fb7eed42a27ee26c7b7d73adbe7cea82c67cc86c177bb3936c7ba061757a32935a7a1a3cad79e7b41a79bc3e827976ef16796c4bf678c2f6c07873463277c76e4b772d50a876ec036776583ef0764d3db575f2a478758c4baf74391d8f72eb043272d87a3472d0b0a771b8b9ee711aed5170ed46697086eda06f45fdfc6f0092436efc3534
  | 6, 6 => 0xac3c988dabb4f5adaab60831aa4ba25ea940276aa8fc3611a828d354a76b4f4da5da4240a4e102aba4aa9c84a3e292d5a3a74f86a3622b25a35a4b36a2dee76ea2c78c72a2aec48fa296fa28a1e31c9fa1de28c2a08892499facc0799f67cab99ea165819e31fd9a9e2dbe589bd345fc9b52b25899c2f90598b5e8a797680ef197228fd396bc370a95bdb7e29522500394759ec3933689f892f9ae4292f6b09392bf582292378418916748739129b3918f6a7ab58f5b968a8f4be6f88eee61438e8f081c8e26e5f78dae30668da568f38d7584e38ce6acb38c36af918c0b847c8bece6c98b8a61b18b75b3cb8b047cde8ae435ad8a7a9db88a58178c8a0a5427
  | 6, 7 => 0xd675b0bcd59bfc3bd4d98ad4d43a869fd369ee3ad214e2d1d0ce6803d000bef7cf6ae6fbcd216d2dcd054e22cccc8a9ecc43ba15cc3d6cd0cb5b9707cb17fcf8cad7f953c955416bc8897092c576664ec484c5f5c45ac750c406c3f6c3ac2ab9c3a85e1ec3409628c3248b03c1438dfbc0c020cbc0aefa8cc060a091bf169989beb94159be93f34abe71444ebcf80b4bbcecec10bc9d720ebc8b9d4cbb2c83cfb8110a2fb749d50ab6187b80b5a0c1abb4be85ccb4576ebcb4081b57b3b8f888b3ae3899b34b2de9b2a179deb244fabcb2295fe2b1a4c6bfb084d519afedb434afecda51af197be6aeb1faadae7a07f8ae6d618bad2c0b55ac9a31b2ac637b96
  | 6, 8 => 0xff7df0b5ff2ee50eff0ece98feb49fc9fe6faf54fdaefc54fd6000eefc02cecffad3ffe0fa99b34efa9321d7fa8559f5f9e348d9f794c018f6b5bc52f65e2a99f64e272df6045e65f4fbad49f30425ecf2ab5983f26422c5f15d8e07f0ffaaaef0d41a31eeb6c0aeec9c2465ebf6128debed4b1aebd12c0feb9e1ad9e9d243d8e9bd95f2e9827d08e7d82b47e63e954ee4de2998e3657846e34e74c9e172e9bce0b0c46fe00a1c14dd580b4fdb3264edda383ba1d8bdf00cd8078597
  | 7, 0 => 0x189246be184d71d417c2485d1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147be17a14445611141f8fdd140ddc3213ec0a3313b478a212cc21d111f546a611c9fc59108cbea2106602d20edcd7070ecd7e060eccb7400e62c7b30de1f81f0dd0f89d0db6ae630db3a33c0d7862cc0d359d660d31a8270c11c00d0b8bbf6b0b5d6d290b486ca20ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f7406c8af810670b57b0626d8910544cdf60499b2c1046cf47e0460bdd00451cc9a03a5f4b302fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x313507a630c2219f30b17a1b30a941483092a0e2300c253e2ffd69612ff00c9c2f57be142f1086872ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482b3beed92ad2a9b42aa9504829f7564d292e66d928f2496d28a5bcb42880e0ed280c081527c93ad126c74c0626b609292572009524f1d90e242a74e0241a19e722f2b390225227cd2232fccd21f40ce0218c77bb216845b42142aef320bd10b42039fdd7201138cd1f601c511c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20
  | 7, 2 => 0x470ecdb246f3f1d646e757da46cd9c504621c46945db640945d1eda14514c0b444efaef6448b58424488eff643cfd0224323f83b42a809fe4299a56e4298d5fc419260b74027bccd3fe172993fe16c1f3fd89f2f3ef2c9303e9aa6353e51fe3b3d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93b41294f3a9cdd1a3a36cad53a2919be3a0064ae395780d438f32a203889bf72386dc67538495668381d549c37817243376a4f693661bf2535ef337535db239335895b0434bd92e33387c5c4335a9b0e333c7658332ee49d32b9d0193218292a31b30d7c31b188cf31701ec5315f0dca31438387
  | 7, 3 => 0x69904ec969415288690b0d3968f8c50e686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6640f86d65f3de3e64bb1a68644d15206438425e63d8096f62a89ff761e08fb760c081b7608a602b6014a9d06013f4555fecffb25ed2ab605df820a75dd532095db7a25f5cfc81f05bffbf115b8b47325b1760205a0f56b15901f2e357c46348571071d556713ef9560409b255fdc57d555e780a54bb116252b235145264f30151f33a385169512f5164663950c1bb7d509f8ca34f85907a4f2308104f1c75a54cae6cf64c8d80f44c8364a34c50a0f34c02950f4b36c4a049c137dd48be36e948a30f4847f7376147c09368477294e6
  | 7, 4 => 0x8f0950aa8ed4acb68e6a85208d8425078cac4f718c6c5e0d8c0b847c8b9a7c8c8b3625d88ac1d328895dd9a18863d05b868acfaf861a5c8185b3ccb1859d96c6857f3777852f6aa28507f4ca84fccbd184d2c175842625b584135e9584013fe783b31a7d824f20f681f06d128130b34b8128f3f380b185228077f7197f2d59fd7dd7bdf57c42909f7c3a52057b7c8fb07ac3e1087a5ac63379fc07f6795af53878e4f5a278ba6f2e77cbd182773a3b4c770282c076abcfae768e6365764d3db575f2a47875a33707748bed82739f2b3971e3fb2171cfa26f71cce63970f150466ee55b736e13b8366d7b8cdc6d5d4dc16bbf6b7e6afb3f026ad5427669da4585
  | 7, 5 => 0xb6498d71b5e0fc76b34b2de9b19e29acb0b62913b0b06ff8b03b1c5faf99e6ccaf359018adf473f8ad7136f2acd99b96aba7945fab7128a0aa6baa8ba99d0106a9536d8da8fc3611a888922ba837e8f9a77db8c7a64e8b36a5ef21d7a5dd0329a4b3dbc4a4aa9c84a4234630a3ac4ce7a37ea8d1a32c9765a304b7359f57d0349e60f45a9ce2885c9ca6bdbc9c31e4e49bca85189b4c7f429ae5ef729a7f96a99a31aaa699d4553f9839f57d97e4107297228fd3967edfc895feb81b956af0e495546bd094ea215094acc9529477c9879437159c941af691935864a69353153f92a935379291ef969244de839242763790dec3a2906c6bd9902d5b0c8f8b65ae
  | 7, 6 => 0xece046c1ec58a0dbebed4b1aeac36ef1eab44034ea5d0618e9e3dfc4e9d243d8e6a7cccfe643761be604fcffe5f93c5de4386609e2760958e1f09bdde1edd638e0aae709e00a1c14df1b03fddec06ac0ddaadc85dd5c7139dd44ebefdc851221db3264eddb2c04c2db27b5cbda067d68d7c3a15ed65b2656d43a869fd2c7c583d175aa0ed11892ced111535ad0bc3a17cdef810bcd52d7cdcd216d2dcb78c448cad7f953c98e47ffc8357a45c82a4e78c5e292b9c5ca4838c58557c3c5825014c3254894c11b76cfc060a091c02871debf75efa6bebd2cbbbe769f18be620e8cbc1d1430bb214498bb0f25eaba47a138ba2b822db836d9f6b7794bf6b749d50a
  | 7, 7 => 0xffb3f673ff123350fee14d72febb539efa359d84f92dd199f61649e1f542c7dcf46969daf3c7c120f0457ffeef2e9b0fee18b783edacebaced5a8c58
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a74e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf1957081117a485a0167ebc1d0b486ca2
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaa000a000
  | 0, 1 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 0, 2 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 3 => 0x3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ff0000ffff0000ff
  | 0, 4 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000cc33cc33cc33cc33
  | 0, 5 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000033333333333333330000000000000000000000000000000000000000000000000303ffff0303ffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 0, 6 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000faaafaaaf000f0000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa555500000000000000000000000000000000000000000000000000ff00ff00ff00ff
  | 0, 7 => 0xf0f0f0f0f000f000000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fcfcf000fcfcf000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000f8f8f8f80000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000fafafafa00000000
  | 0, 8 => 0xe0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffaaaaaaff0000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffffcccccccc0000000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000ffffccccffff0000
  | 0, 9 => 0xf0f0f000f000f000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000fcfc0000cccc0000
  | 0, 10 => 0xeeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ffffffffffff0000
  | 0, 11 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffffff55555555
  | 0, 12 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000f0a0f0a0f000f000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 0, 13 => 0x55555555ffffffff0000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffffff00ffff000000000000000000000000000000000000000000000000000000ff00ff00f000f0
  | 0, 14 => 0xffff5500ffff5500000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000f500f500f500f500000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0
  | 0, 15 => 0xf0f0c0c0f0f0c0c00000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffff5050ffff5050000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ff00ff00f000f00000000000000000000000000000000000000000000000000000f000f000f000f0
  | 1, 0 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000ffffffff111111110000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 1, 1 => 0xccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 1, 2 => 0xffff0000aaaa000000000000000000000000000000000000000000000000ff0fff0fff00ff000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000ffffcccc00000000
  | 1, 3 => 0xf000f000f000f00000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000fff0fff0fff0fff0
  | 1, 4 => 0xeeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a80000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 1, 5 => 0x3030303030303030000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000f000fffff000ffff000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 1, 6 => 0xaaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000ccccccccccccc0c000000000000000000000000000000000000000000000000000000fff00000fff000000000000000000000000000000000000000000000000f030f030f030f0300000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 1, 7 => 0xffff0000aaaa0000000000000000000000000000000000000000000000000000000033330000ffff0000000000000000000000000000000000000000000000000f0f0f000f0f0f00000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000ff0aff0aff0aff0a0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 1, 8 => 0xeaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffffff000033330000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 1, 9 => 0xffff0000ffff5555000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 1, 10 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000aaaa8888aaaa000000000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000f0f0f0f0fff0fff000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 1, 11 => 0xccccccccc8c8c8c8000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000000ee00ee00ee00ee
  | 1, 12 => 0xaaaaaa88aaaaaa88000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 1, 13 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000fc00fc00fc00fc000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222
  | 1, 14 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000cccccccccccccc000000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000ccddccddccddccdd
  | 1, 15 => 0xcccccc00cccccc0000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000f300f300f300f3000000000000000000000000000000000000000000000000001111111111111111
  | 2, 0 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa8888888800000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 2, 1 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffccff00ffccff0000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c00000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0
  | 2, 2 => 0xccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffffffffaaaa00000000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 2, 3 => 0xffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 2, 4 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000000ffff00000000
  | 2, 5 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffaaffaaff00ff00
  | 2, 6 => 0x8080808080808080000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000cccc8888cccc8888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x683c3c1c02283c04010287541a070787036a07010680c0450681c161902283430020082941a0c008282ea0d0383c021650683c2a120a281c260b008494040b0080022a0d07808200a50681c1e0e052834180b0082940e020481410a07010180a045
  | 5, 0, 1 => 0x682c020a15281c260b008a541a0f140444ea0d0383c2a26506894160105281c1e240082941a070580424a0d0383c380450382c46010528340e0b0088940e0b0084842a0d05804221250683c18150928340e021002941a07078483ea0d0787022045
  | 5, 0, 2 => 0x68d016010928dc1e021b02941a07058d44ea0d0382c2a125058040a1113a8d066020082941a070781064a0d07808023150982c020a08a8340e15090c140e0f0a81424a0d03804241750681c1e0117a8345c02168b141a0c0582856a0d0383c50275
  | 5, 0, 3 => 0x1a04c16010529001e3f0082941a071f05424a0d078a04e1450382c020a10a8347a0b0082941a070584856a0f0e0040a1151e03c040105281c760b008294180b0082874a0d05804241450681c1e281ca8341e1c0205140e021681458a07078e050275
  | 5, 0, 4 => 0x681c1e2725a8340e0f1a89d41a070785424a0d03870083050681c04012528340e0f0512540e0f0a84842a02030040a1150692016010528340e0f2381141a070e11808a0d0382c022652291004010528340e0f0110d4840f0100414a0d03904020a5
  | 5, 0, 5 => 0xd03818380450681c162813a9401e4f0082941a07270b458a0d0382c380450681c50271828340e4d1409d41a070780898a130602c020a5
  | 6, 0, 0 => 0x396c260b0082981a0f01004145a60681c1e022c8298b00f01004141160683c04570881181a07298044e3060683c04570f01180e0f298040a2760382c020a0295981a3405804142760681c1601050e580e0f01028565562a00816010505181a0729934022760383c0401090858a40f2880414146
  | 6, 0, 1 => 0x681c7c02008a581a0f299880227600034180b0082941a07078fc02296069001e02008a58a8070102c142b62901c1e51050ad81a0f2d854141460681c1e610082981a072d82c02296069801e010517d81a5e07808020a60384c7c020082981a452e808022960697004011605181a070780802226
  | 6, 0, 2 => 0x3501c1e020082981a6907808022962a03c04010504581a072e008582b60681ca20b008a581a0701004146863381c1e02050ad81a0707808021260780834010504581a0707998020a6069941e010515981e020d078020a607808c8010504581e02008a4283a6068d01e010515981a0707808c60a6
  | 6, 0, 3 => 0x383c7e013982981a02008a4601460383c2602008a581e0200814521460681ce40b0082981a0f01004e21160383c0429158e981a070102c5a0a60681c1e700082981a070102c500a603808020a378c181a0f01004dc2960681c1e022b81181a0736808022960681c1e6c0a82981a6b078086c0a6
  | 6, 0, 4 => 0x281f01e010515980e0f010040a0863d81c0401050c181a073d02c142b60681c1e01050c981a0f05044565660681cf202008a581a02008282217606808020a089e181a770780802296068d0040b008a581a0203004141160681c1e76051d581a020f018020a60682c020a1385181a073a00802296
  | 6, 0, 5 => 0x383c04010520981a0740808120a60683c1802050ad90007011cc143060681c1e1c0501180e3801004143060683c020a2b05181a07058284e2b60681cfe0b0082980e3826808020a60681c0429158c18b00707808020560683c0401089f981a072982c022760383c0405148ad81a7d07808020a6
  | 6, 0, 6 => 0x681c1e5b0507d81a0744808020a61a03c0401050e981a07078285656606a2004090505181a3407a1c020a60683c04010521981a0701004147864281c1e020082981a0205804141d6078e0c402008298b00707808028460681c16010504981a2e07808142b64020c1e023982980e0f00828ac556
  | 6, 0, 7 => 0x39b4020a2b0e981a5e07808522b63381c1e010515981e0200814222c6068f804010504581a6b07a34145660683c7e010504581a0746008020a60680816011485181a5b0580414116069705c02008b181a0707a2c020a60683cb60c0a8299144007808020a62a01c16010515980e0205804146f6
  | 6, 0, 8 => 0x681cda0b0082981a070102c522b60383c02292b0e98a007078fc020a64a03c0401028518ce6b07808020a60681d260b0082981a0707808149263d81c040b0082981a51058041411606a44040b008299200f010051a0a62c03c04011485181a07078091e0a60681cb8011615981a074702c020a6
  | 6, 0, 9 => 0x683c38010505181a072d82c020a60683c041e008a5900070102ce60a60681c1e4e008a581a074b004145662801ca20b0082981e130100414116039b4020a0295980e0f0982c020a6078081411158e980e380102c020a60681c1e280509d81a0f0100414956069b404010504581a07079b002276
  | 6, 0, 10 => 0x780802050889d8a07c01004143060681c1e020526981a0205044563060681c16010526581e0205014222b6069e404010504581a07008a4ac30603a601601050e980e0f008145256607808020a0a0e992807078080a2b60683d0e010505181a0f01004149760681c1e3f0082981a0f0100422296
  | 6, 0, 11 => 0x681c1e0200a7981a9d010041411606808020a1805180e98058041405607808020a0285180e0f01028563a6068b81e01051599380707808020a60681c1e87050ad81a07078082a1263e03c04011b02981a4d01004141460681cda020082981a0f06004145660681c1e1c050ad80e0f00a6c14566
  | 6, 0, 12 => 0x2a01c1e5100829914a301004141460681c040a158c18000d0382c021250681c1e0200a8980e0f010280a2b60681c1e02168a581a0707808502963583c048d050e981a0726808142b60681c0401162858000d0383c380455003c04010505180e0200828605560681cda010527d81a070780802296
  | 6, 0, 13 => 0x681c16011495981a0754808020a6039700401028b18ce0701004143060681d500b0082981a0f0100414a760683cc402050ad8d60f01234140560681cb6010505d81a0707a9802a564803c0401050518a4072880414306069781e011495981a07440241456606a0c1e02050ad81a0707a90020a6
  | 6, 0, 14 => 0x68095a0b0082981a0f01004241460683c9c010504592807078040a5660681c04060501181a0707ab0020a6281f0040b0082981a07288041417606808160a088ad80e7a05804143a60780414112b0e980e020580414ab60681cb615050c181a0707aa8020a60383cb615050159140751808142b6
  | 6, 0, 15 => 0x38080205148c181a0f0100414b260681c1eb1008298b00f01004141460683c04570205181a0105044ac3060380816010515581e010501422566069781e02050ad8000d0383c50275078300401050e980e0f010041400607808020a580e981a070580414af60680816010505180e0f012b8020a6
  | 6, 1, 0 => 0x681c1e4e0082985c0f010041405606ad41e02050ad81a0c01004143060681c1e15138118a4072882c020a60681c1e190a82981e02008280ab060681c1e4f0082980e0f012d0142b60681c040b050ad80e0b008280a2760681c1e02090ad81a0707809660a62901c1e3f0082981a070102414086
  | 6, 1, 1 => 0x681c1e4e168299402e07808020a60681c020a2b0c181a075d008020a60680c040b0082980e0f008280a5663381c040b0082981e022b8040a1163d81c1e02008a581a070785414b960681c9a01051599707b07808021160681c1e0200add81a2e01004143065b01c1e020082981e020d00414146
  | 6, 1, 2 => 0x68080c010505181a342d82c020a60683cc401051598a80707808142b60681c1e01052f581a070e118020a64001c1e02398a581a0707af0020a60383c041a050ad80e0f1c0080229606a0c1e010515981a5d0100414bb60683c042d0504581a072d82c2a0a60683c04280504581a070796c2a126
  | 6, 1, 3 => 0x681c180b0082981a07078085a0a60681c0406050ad81a0707808500a606afc1e02050ad81a070791c020a60683c0401052f981a342882c020a6038081601028a581a0f050acac14606808020a0b85191407518041456606808020a3c05181a5e01004523062f03c0401028a580e880102414056
  | 6, 1, 4 => 0x7808020a089bd8040105014223060681c1e530089d81a0705804145660681c1e010915980e0f2880414c06068d01e02008a592807010040a306068b8040b0082980e0f43804143a6069781e010515981a0c0102c020a60683c18020084981a070102856176010041411180e981a070102856786
  | 6, 1, 5 => 0x3d83c04010504581a07078042a12606978040b008a581a0762808020a60681c1e0200b119860707808020a6068f804010505181a070794c502760681c16010530981a0743804143060681c1e570215981a0736804525660696c16010505181a070e004143060383c38010501581a0707b04020a6
  | 6, 1, 6 => 0x7808142b0a0e980e02008280a306281f01e02008a581a0707809900460681c7c02050ad80e0f0d004145660681c1ec70089d81a6d01004141462c1781e02008a581a073602c020a6079880401050e981a07059d8020a60681cb60b050ad80e4d01004140566301c1e02008a581a070780802266
  | 6, 1, 7 => 0x383c04010532981a070780814c960681d4c0b008a581a7901004141460383c040114955928070102c020560683c040a370ad81a0736808142b6069a41e02050ad81a074c02c022960683c04011485181a8301004143060102c020a088e99060f01004140562a01c7e0b0082981e380100414116
  | 6, 1, 8 => 0x6b3c1e02008298a40707944022960681c040b1a82981a0705870020a60681d12010515981ace0780814cd60681c020a0b95981a0707808522b60681c020a2b1e18040b008280a1160681d980b0089d81a0765808020a60681c0c010515981a02050ac601460681cb63e0a82981abf0780414566
  | 6, 1, 9 => 0x380816010501580e0f010040a1260681c1e010534d81a070796c2a2960681da40b008298a03707808020a60681c16010534581a5e01004143060383cc2010501580e0f1c008500a62901cf2510082981a070795c3804606a7404010505181a070580414d060681cf202050ad81a074382c020a6
  | 6, 1, 10 => 0x69a41e010515981a0f0100414d660681c0c1c0082981a07058044e2960784c18020082981a070582856af606808160a1585181e0105158283a60681c04010535581a071f004145663e03c04010535180e4407808020a60681c0457020c181a830102c020a60383c341c0082981a070100424306
  | 6, 1, 11 => 0x681cf201051598b05e07808020a60681c1e4e050ad81a070794c023960681c1e020e01181a07078045256606978040b0082981a010515860146068b81e02008a581a0f00828dc5660681cda010515997e0f01004143a60683c9c010505181a0707ac4142b66b83cf4010501580e020d00414306
  | 6, 1, 12 => 0x681d4c0b0082980e0f01004145560681c1e026f82981a0f0100414de60681cb84e008b181a076e82c020a60681c040b2b81181a0744008122960681db80b008298a0db07808020a60681db4020536581a07050acac3062a00816010504581a0707854141260681c040b0084981a070100414d86
  | 6, 1, 13 => 0x7808020a370e981e0200814222960683c06020082981a0f298044e1460681c1e021409d81a0b00828ac1462297404010501581a0727004142c603808161a0082981a0707808142b60681dc40200b8581a0726804142760683c042d0505181a452ea1c020a60683c04280505180e0f010040ae06
  | 6, 1, 14 => 0x681c0401148c19700f010040a1160681c9a02008a581a070115c0c046068b81e4e0082981ae607808022960681c1e53138ad81a0705828565667281c1e020082981a072e0085a2c60681c1e017234180401050c0283a60681c1e0200b8d81a0707870022960681c1e5b0a82980e0f1f80414056
  | 6, 1, 15 => 0x102c020a0a0e981a2e078085a0a60681c7c020084981a0707804145660681cb60b008498000d0383c2a1250681c1601052e581a0707809d6ea60681c1e0274ba181a0705804142760681c16011381181a8307808022960681c042d050b181a0705864020a60681c1e0200b9d81a075d00414566
  | 6, 2, 0 => 0x7808020a0284581a0707b30022760681c9c01050c181a0707808320462a01ca20b0082981af101004141160681c020a1385d81a0707809e00a60681dde0b0082981a0707bb814af60681c040b008a581a070102414ed6069781e02008a581a070100414ec60681c1e2d0515981a07078a014566
  | 6, 2, 1 => 0x681c1e027b02981a0701004521760681c0401149e181a0701018022960681c1e01053d581a0707bd0020a60681cda0a1595981a075e004143060681c1e020512d81a070780414f360681c1e026381181a7d07808022960681c1e021a82981a0707870020a60681c1e1c0081181a0f0123414f26
  | 6, 2, 2 => 0x1a0707804502760681c1e01053ed81a070782c021260681c9c0b0082981a074c02c142b60681c1e0113be981a077c808142b60681c1e02023e181a0707808ae1b60681c042d050c18a07c07808142b63e03c0401053dd81a07010a0143060681c9a021402981a07078a456566
  | 7, 0, 0 => 0x34bc0f0100414c0d0383c04017f829c1a077103c04010538340e0f0102856fe7068d00e0f0100414e0d038081601050adc1a074c008020a18381d300f01004140570681c1ecc0100414e0d0383c040105381ca00d07808020a0a38340e0f0100414fd7450340e0f0102856e004801c1e020082981a0f0115c020a0a3bf01a0707808142b7
  | 7, 0, 1 => 0x681c1e0200c0c14e0d0383c040105155c1a0707804e60a2b38340e0f81008020a7000340e020580414c000681c1e02008499280d0383c040114bc041a0707808020a7280340e0f0102856e0d0383c0401053ddc1b000383c04010538340e0f0115c142b70383c0401050b074e0d07808020905051c1ad707808020a0a38340e0f0085414277
  | 7, 0, 2 => 0x69ac0e0f0100452e540681c040b00829c1a0707808141115b8340e0f01004525670681c1ea80100414e0d039701e02008a5c0e0f0100414051638348a070780414567000340e0f0115c08c0d0383c0409050adc1ad70383c040a15b8341e0200828222970681c0401050c208e0d07a8c040105051c1a0736808020a2b38341e020580414147
  | 7, 0, 3 => 0x6ae01e020082822e002a01c1e020082981a070780a12010538001ad7079e8020a60681c1e0200829f4e0d0383e100200829cce0d0383c04010538000e0f01068020a60681c1e0200829d4e0d8381c1e0200829c1a0707a8c040a15b81c1e023d004143a70681c1e020582856e0d0383e0c0200829c0e0f29808020a1d38340e0f0100415057
  | 7, 0, 4 => 0x383c047a008280ae0d0383c0401148e9c1adb0383c040105381c1e530100414057000341e010515828c0d0383c040172029c1a0707808020a57b8340e5326808020a70681c1e020085452e0d03a60040b00829c1a0707808022d0538340e0f01004150a70681c1e020082852e0d0383c0401020a5c1a0707808022805381c1e02008284e3a7
  | 7, 0, 5 => 0x6ae00e0f0100414e0d03808020a18431c1a0707808020514b836160707808020a72901c1e022880414e000681c1e0a159598000d03808020a0bb0341e5331008020a7000340e0200828f0c0d03808020a138c1c000d038080c0105301c1e02008280a277000357e0f0100414c0d03808f401050c1c1a0729808020a1838340e0f00828ac307
  | 7, 0, 6 => 0x290341e020082828e0d0383c020905159ca00d3583c0401053835ae0707804145670681c1e02008a508e940683c040105045c1a070796c04150538340e0f0100414e872281c1e020082874e070780a200105015c0e0f87808020a02b8348a0707a1c020a7280340e0f00828acf0e0681c1e0200829c1a078683c04010538340e0f2b80414567
  | 7, 0, 7 => 0x681c1e0b00828acf150681c1e0200829c000d2297404010530348a0701004143070681c1e020082836e0d2e03c040105045c8a0707808020a02b836280707808020a7898341e020082822e0d039701e4e00829c1a070780414112b38340e02009cc143070681c1e026400414e0d0383c040105449c1a074083c04010538340f1107808020a7
  | 7, 0, 8 => 0x681c1e0200c5c14e0d0380816010509dc0e0f0100414301d38340f1607808020a70003c04010505074c000681c7c020082981a6b07808020a08b8001a07078fc020a600034800f0100414c000683c0401088a58000d0396c16010530340e0f51804145670681c047a0580414e0d07808020a08959c1a8807808020a0a38340e530102c020a7
  | 7, 0, 9 => 0x1c1e02050ac74c0d039701e0200829d00070780802730538341e0200828223a78d0340e0f0100414e000683c0401051b981a0707808020a8cb8001a0736808020a60683c04010a82822e0d07808020a08811d140707808020a1d38340e8807808142b706c600e0f0100414e00069a41e02008298000d0394416010530340e0f01004522b7
  | 7, 0, 10 => 0x340e790100414c0d039701e0216829c000d1a00816010532280e0f01004140570683cb6020082828e0d3581c1e0200829c1a078d80816010538001a07078080229600035700f0100422c0707808020a028c1c1a0707808020a2b38001a0200828601460681c1e570e00414e580681c1e02008a5c00070784c04010530001e02008280a146
  | 7, 0, 11 => 0x681c1e024682856e0d0383c047600829c1a070796c040a15b8340e022b804143070383c0457008280ae0d2281c040b00829c1a600383c020a2b3ae0f60707808020a70681c1e020085414e0d0383c040105011c1a0707bb804010538001a0701028563060001c1e020501456c0d0383c020a2b27dc1a070102c02730538341e02008280a117
  | 7, 0, 12 => 0x681e3c0f0100414e0d0383d4c02008a5c1a070780a3a010538340e0f0100452a5706b5c0e020082860e0d03a601e02008a5c0e0f01004120a02b8340e0f01144142b76b81c1e02008280ae0d0383c0401051d5c1a0707808023605381c1e0200828223a7280340e020082860e500383c040105015c1b1c0383c04010538340e0f36008020a7
  | 7, 0, 13 => 0x681e420f0100414e0d0383c040105345c000d03808160a15b0340e0f01004582970683c04010504456e0d0383c040105341c1a07078090e010538341e0200828292070681d100f00828ace0d0383c041c00829c1b1f0383c040105381c1e02058041405700034040b0082828c800683c040105045c1a070794c020a13b8340e020082822307
  | 7, 0, 14 => 0x681c1e02050ac28e0d0383cb60105159c1a0707808020a15b835ae070102c020a7000340e010515860d220681c1e0200829c00070780414052b30341e0200828521470681cda0f00828ace0d0796c180200829c000d07808020a08b1401a070102c020a70681db40f0100414e000681c1e4e0082981a070102cae010538340ed207808020a7
  | 7, 0, 15 => 0x340e0f0100414c0d0383ca20105159c1a070100414303c38340e0f010044e2970681c1e029280414e0d0383c040105491c1a0707808142b57b9601a0707808020a70681c1e02050a456e0d039f01e02050adc0e0f0115c34010538340e0f01004140870681c1e020082a46e0d03808160105045c1a0707808f40114b8340e0f2980802297
  | 7, 1, 0 => 0x340e0b00828acc0d0383c0401398a5c1a07078082a0a0238341e02008282912706ae00e0f0102856e0d03ca01e0200829ca40707808020a02b8340e022b818020a70681c1e02050adb2e000681c1e021682981a0707808020a7938001a0707808500a60681c1e5b0085414f270681c1e0200829c1ab807808020a0a38340e0f93008020a7
  | 7, 1, 1 => 0x383c04014682874e500683c047a00829d280d07808020a0a38341e020082828b070681c1ea60100414e0d0383c040105295c1a0f0100414149538340f2907808020a7069140e0f0100452e0d0383c04dd00829c1a074c03c04010538340e8801004143070681db80f0100414e0d0383c040a15ba1c0e8807808020a02b8001a070794c02276
  | 7, 1, 2 => 0x681c1e02008a5c2e0707808028d05015c0e0f2d808020a02b8001a0f01004521460681c1e0172028ace0d0383cf40b00829c1a070780414292b38340e7c07804145670683c04010515828e0d2e03c040105051c00070100414051830340e0f01004150470681c1e010515828e0d0383c0401054b1e560d0383c04010538340e0f013ac02297
  | 7, 1, 3 => 0x681c1e022b80452e0d5c01c1e0105159c0007078e004010530341e0200828283a7069ac0e0f0102856e0d03a20040b00829c000d0383c042915b0341e0200854141470683c04010501028e0d0383c040a15959c1a072e03c040a15b8340e0f05804142770681d10020082414e0d0383c0401148c1c1a072d808020a183834d60f0100414147
  | 7, 1, 4 => 0x970340e0f0100414e0d6b81c1e02008a5c1a0707cb404010538348ad707808020a70681c1e02008284ee0d0383c040113811c1a070794c04280538340e0f01064020a70681c1e020a82856e8a0383c040139829c1a0707808140415b8340e0f77008142b7280340e0f0100452e50069141e0200829c00800383c04730530340e0f29808020a7
  | 7, 1, 5 => 0x69a40e0f0100414e0d0383e360200829c1a070780a20010538340e0f87808020a70681c1ea30100452e0d0383c040b008a5c1a072d80816010538340e0f2d808021270681c1e026380414e0d039700401050b1c1a070780803300538340e0f0100414b970001c040b008280ac0d0383c040174829c1b2f0383c04010538340e0f0100412297
  | 7, 1, 6 => 0x683c0401050ac28e000681c1e011495981a077783c04010538340e0f01004141f70681c1e0200829f0e0d039701e0105159c1a070100414291838340e7c01004143070681d98020580414e000681cda010515981a450383c0401053a001a0f01004141470383cba02008280ae0d2e0b81e0200829c1a070100414300a3835ae074e808020a7
  | 7, 1, 7 => 0x69781e020082852e0d0383c020a2b1d5c000707808020a2ab0340e0f3b00414567000340e980580414c0d5c01c0401050c1c000d07808020a0a30340e0f00854145670681c1e0105010ace0d6701c1e0200829c1a0707808020a6a3800a07c07808020a60681c1e010515984e0d03b681e02050adc1a0707809d601053834d6070780414567
  | 7, 1, 8 => 0x681cb63e0100414e0d0383c020a2b341c000d0383cb615053035ae0707808020a70681d100f0100452e000681cb802008b181a9807808020a0a38340e0f0100414a17280340e0f0100414e0d038081601050a5c1a073e00816010538340e0f0115c020a70681c1e022b80408e0d03808160105051e620d0383c04010538001a0707808142b6
  | 7, 1, 9 => 0x681c04010a82860e00068b81e020082981a070100414041838340e0f01028582b70681c1e5b0100452e0d0383c020a15959c000d0382c020a13b034d6070100414307000340e02008a460c0d03808020a2b0c1c1a0707808020a1cb8340e5c010041430706ae00e020580414e0d0383c044e00829c1a074c03c040a15bcc81a0707808020a7
  | 7, 1, 10 => 0x69ac0e020580414e000681c040b008a581a070794c040113b8340e02058041456706cd01e020082822e0d03970040b00829c1a070794c040a15b8340e0f010041478700034bc0f0100452c000681d10020482981a600383c04010538340ee207808022970681c1e023900414e6b4801c1e0200829c000d0383c020a2b34cc1a0707808020a7
  | 7, 1, 11 => 0x681c1e0200829dae0d0383c0401054d9c000d0383c380105301c1e0200828752370681d100f0100414e0d0383c040114ba9c1a0707808ae0a0238001e02008280a1160681c040b0085414e0d03808160105011c1a079a83c04010538340e0f01004141270681c1e027482856e0d03a601e0105159c1a0707808142715b8340e0f011fc020a7
  | 7, 1, 12 => 0xd1b81c1e0200829c1a0707808142b1838340e0f008284e5670681c1e020082932e0d0383ca60105159c1a070796c04010538001a0701004143060681cda0f0100414e0d03808020a18491c000d0393404010530340e0f01024140470681c0401050ac60e0d039f01e02008a5c1a0707804142c2b38340e0f2d82c020a7
  | 8, 0, 0 => 0x340e0f0100414c0d0383c0401050adc000d07808020a08b0340e0f01004140570681c1e020085414e0d0383c040105011c1a6b0383c04010538001a0707808022960681c1e0200828ace0d039701e0200829c1ab80383c04010538340e0f01004142970681cf80f0100414e0d0383cba0200829c1a0707808020a0a38001a070102c020a6
  | 8, 0, 1 => 0x340e0f00828acc0d0383c040b00829c1a07078080209053835ae0707808020a7280340e0f0100414e0d0383c045700829c000d0383c040a15b0340e0f0100414307000341e020082828c0d2281c1e0200829c1a070780802730538340e0f01004142770681c1e023d00414e0d0383ca60200829c1a0707808020a1638340e9807808020a7
  | 8, 0, 2 => 0xd0383cb60200829c000d03808020a1830340e8807808020a7
  | 9, 0, 0 => 0x1a0707808020a6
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
  | 0, 0 => 0xfff0007ffc0000000000000000000000000000000000000000000000000000003c03c01e00f800000000000000000000000000000000000000000000000000000c30ce80000000000000000000000000000000000000000000000000000000000000000000e73000000000000000000000000000000000000000000000000000cc3c006677000000000000000000000000000000000000000000000000000000c38c3e61f307c0000000000000000000000000000000000000000000000000003343311988f7b0000000000000000000000000000000000000000000000000000c30ce8000000
  | 0, 1 => 0xfc0fc07e03f800000000000000000000000000000000000000000000000000000f30f087840f8000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000f3c00079f8000000000000000000000000000000000000000000000000000000c00c0060030000000000000000000000000000000000000000000000000000000c30ce8674ef70000000000000000000000000000000000000000000000000003003001800f000000000000000000000000000000000000000000000000000000c00c00600ef3
  | 0, 2 => 0x3ff3ff9ffcfff000000000000000000000000000000000000000000000000000cfbcf0e787e8b0000000000000000000000000000000000000000000000000000300300180078000000000000000000000000000000000000000000000000000000fff8003fff000000000000000000000000000000000000000000000000000f3cf3f000000000000000000000000000000000000000000000000000000000000000e0070e770000000000000000000000000000000000000000000000000000c30000674000000000000000000000000000000000000000000000000000000334cce998b084
  | 0, 3 => 0xfcffcffe7ff870000000000000000000000000000000000000000000000000003f70001ffc0000000000000000000000000000000000000000000000000000000c3000067400000000000000000000000000000000000000000000000000000003003e01f007c000000000000000000000000000000000000000000000000000ffffffffff18c0000000000000000000000000000000000000000000000000003f73ff800000000000000000000000000000000000000000000000000000000033433f19f8f7f000000000000000000000000000000000000000000000000000fc003ffe0007f
  | 0, 4 => 0xe0070074000000000000000000000000000000000000000000000000000fffff1ff8f188000000000000000000000000000000000000000000000000000ffc0007ff8000000000000000000000000000000000000000000000000000000c38c3e1e0cf8300000000000000000000000000000000000000000000000000033433f00000000000000000000000000000000000000000000000000000000000c00ce0670ef700000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000030b30e9874f04
  | 0, 5 => 0x30430f1878174000000000000000000000000000000000000000000000000000fc30007e740000000000000000000000000000000000000000000000000000003003001800f730000000000000000000000000000000000000000000000000000c00c00600e80000000000000000000000000000000000000000000000000000ccbccee6770840000000000000000000000000000000000000000000000000000c3fff8607fff000000000000000000000000000000000000000000000000000f3cf31798b1080000000000000000000000000000000000000000000000000000300300180e7b
  | 0, 6 => 0xfff3311988f7b00000000000000000000000000000000000000000000000000033433119880000000000000000000000000000000000000000000000000000000000000000e73000000000000000000000000000000000000000000000000000fffc007fff000000000000000000000000000000000000000000000000000000cc3ccee003000000000000000000000000000000000000000000000000000000fcffc1fe0ff830000000000000000000000000000000000000000000000000000c3f31067710800000000000000000000000000000000000000000000000000003f03f81fc07f
  | 0, 7 => 0xc38c3e6003000000000000000000000000000000000000000000000000000000f00f007803f00000000000000000000000000000000000000000000000000000f3cc0079fb000000000000000000000000000000000000000000000000000000fff0000003fff000000000000000000000000000000000000000000000000000c38c3e00000000000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000fffff1ff8ff8b000000000000000000000000000000000000000000000000000cfbcfe8000000
  | 0, 8 => 0xe00700740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffc07ffff80000000000000000000000000000000000000000000000000000fc30cefe00000000000000000000000000000000000000000000000000000000c08c006003e73000000000000000000000000000000000000000000000000000fff3311988000000000000000000000000000000000000000000000000000000c07c01e00f003000000000000000000000000000000000000000000000000000fff3317ffc000
  | 0, 9 => 0xc38c006003000000000000000000000000000000000000000000000000000000c00c0e6073074000000000000000000000000000000000000000000000000000cc0cc06603e800000000000000000000000000000000000000000000000000003f73ff9ffc18c000000000000000000000000000000000000000000000000000fcffcffe7f1840000000000000000000000000000000000000000000000000000fc0f10788e88000000000000000000000000000000000000000000000000000f0cf0f787bf07000000000000000000000000000000000000000000000000000f3c0001988000
  | 0, 10 => 0x3f73ff9ffcfff0000000000000000000000000000000000000000000000000003c73c19e0cf830000000000000000000000000000000000000000000000000000000000674ef7000000000000000000000000000000000000000000000000000ffffffe003000000000000000000000000000000000000000000000000000000cfbcfee7f7eff000000000000000000000000000000000000000000000000000ffffffe1f307c000000000000000000000000000000000000000000000000000c38c3e0000000000000000000000000000000000000000000000000000000000fffffffffc000
  | 0, 11 => 0x3c70001e0c000000000000000000000000000000000000000000000000000000ffff317fff108000000000000000000000000000000000000000000000000000fc00007e00000000000000000000000000000000000000000000000000000000fc3fcefe77ff7000000000000000000000000000000000000000000000000000f3cf3f79fbf7f000000000000000000000000000000000000000000000000000000fff8000f7b0000000000000000000000000000000000000000000000000003343311988f7b000000000000000000000000000000000000000000000000000fffffff98b108
  | 0, 12 => 0xffffff9988000000000000000000000000000000000000000000000000000000c38c3e6183078000000000000000000000000000000000000000000000000000fff3c1fffc0000000000000000000000000000000000000000000000000000003f733100000000000000000000000000000000000000000000000000000000003343001988f73000000000000000000000000000000000000000000000000000cfb00067f4000000000000000000000000000000000000000000000000000000c00c0e6003000000000000000000000000000000000000000000000000000000fff3c1fffcf83
  | 0, 13 => 0xf3cf317ffffff000000000000000000000000000000000000000000000000000f3cffff98bfff000000000000000000000000000000000000000000000000000fc7fc1fe0ff83000000000000000000000000000000000000000000000000000c38c3e61f3e7f000000000000000000000000000000000000000000000000000fff3317ffcf7b000000000000000000000000000000000000000000000000000ffffff9988108000000000000000000000000000000000000000000000000000ffffc07ffc00000000000000000000000000000000000000000000000000000003f03f81f007c
  | 0, 14 => 0xffff007fff1000000000000000000000000000000000000000000000000000003f73f19f8cffb0000000000000000000000000000000000000000000000000003043011808f03000000000000000000000000000000000000000000000000000f00f0078031000000000000000000000000000000000000000000000000000003343310000000000000000000000000000000000000000000000000000000000c38c3e61f00000000000000000000000000000000000000000000000000000000c30ce8070074000000000000000000000000000000000000000000000000000c38c0e61f3074
  | 0, 15 => 0xc3803061f0078000000000000000000000000000000000000000000000000000000f310003108000000000000000000000000000000000000000000000000000fffc307fff008000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000fff0ce8000000000000000000000000000000000000000000000000000000000c3800061f0000000000000000000000000000000000000000000000000000000fc0fc0600300000000000000000000000000000000000000000000000000000003803e01f007c
  | 1, 0 => 0xc38c0061f30000000000000000000000000000000000000000000000000000000c30c00674000000000000000000000000000000000000000000000000000000ffffffe003000000000000000000000000000000000000000000000000000000f3cf310000000000000000000000000000000000000000000000000000000000fff000198800000000000000000000000000000000000000000000000000000000000067f7eff000000000000000000000000000000000000000000000000000fc0fc07e03ff3000000000000000000000000000000000000000000000000000ffffff9988f7b
  | 1, 1 => 0x3303301980f7b000000000000000000000000000000000000000000000000000ff8ffe00000000000000000000000000000000000000000000000000000000003340001988000000000000000000000000000000000000000000000000000000fc0fc1fe03f83000000000000000000000000000000000000000000000000000c38c3e61f3000000000000000000000000000000000000000000000000000000fffffffe03f80000000000000000000000000000000000000000000000000000fc4fc17e0bf83000000000000000000000000000000000000000000000000000ff4ff17f8bffb
  | 1, 2 => 0xfff8000ef7000000000000000000000000000000000000000000000000000fc7fc1fe03f80000000000000000000000000000000000000000000000000000000fce8003ff7000000000000000000000000000000000000000000000000000ffffff8674ef7000000000000000000000000000000000000000000000000000f3cc3e79fb07c000000000000000000000000000000000000000000000000000cffcffe7ff08c000000000000000000000000000000000000000000000000000cc30006674000000000000000000000000000000000000000000000000000000fff3310000000
  | 1, 3 => 0x3c03c01e00f800000000000000000000000000000000000000000000000000000c30ce8674ef7000000000000000000000000000000000000000000000000000fc0c007e03000000000000000000000000000000000000000000000000000000ffffff81880080000000000000000000000000000000000000000000000000003c73cf8000000000000000000000000000000000000000000000000000000000ccbccee6770840000000000000000000000000000000000000000000000000000c00ce0670ef4000000000000000000000000000000000000000000000000000ff8ffe7ff3ffc
  | 1, 4 => 0x3ff8000fff000000000000000000000000000000000000000000000000000f3cf3f79fb17c000000000000000000000000000000000000000000000000000c38c306183008000000000000000000000000000000000000000000000000000c38c3e61ff07f000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000000c300e0674e7700000000000000000000000000000000000000000000000000003c0310188008000000000000000000000000000000000000000000000000000fc3fce8000000
  | 1, 5 => 0xc08c0e60730040000000000000000000000000000000000000000000000000003f70ce9988000000000000000000000000000000000000000000000000000000c00fffe003fff000000000000000000000000000000000000000000000000000c30c3e61f307c0000000000000000000000000000000000000000000000000000000001ffcfff000000000000000000000000000000000000000000000000000c3cc3f61fb07c000000000000000000000000000000000000000000000000000fc3fc0fe07f80000000000000000000000000000000000000000000000000000f3cf3f1988f7b
  | 1, 6 => 0xc30ce8674074000000000000000000000000000000000000000000000000000ffffff8604080000000000000000000000000000000000000000000000000000fffcc07fff080000000000000000000000000000000000000000000000000000ccbcce800000000000000000000000000000000000000000000000000000000033433119880780000000000000000000000000000000000000000000000000000003ff8000fff000000000000000000000000000000000000000000000000000c08c0e60730040000000000000000000000000000000000000000000000000000000ce8000ef7
  | 1, 7 => 0xfff0000674000000000000000000000000000000000000000000000000000000000cce8003fff0000000000000000000000000000000000000000000000000003c73c01e0cf80000000000000000000000000000000000000000000000000000c3cc3f61fb07f00000000000000000000000000000000000000000000000000000003f800007f000000000000000000000000000000000000000000000000000fc3fc0fe07f830000000000000000000000000000000000000000000000000000c30c08604080000000000000000000000000000000000000000000000000000fff0cefffcef7
  | 1, 8 => 0xf30fe87f4eff000000000000000000000000000000000000000000000000000fffffff988000000000000000000000000000000000000000000000000000000fc8fc07e03f800000000000000000000000000000000000000000000000000000c30ce8674e80000000000000000000000000000000000000000000000000000ffffff80030840000000000000000000000000000000000000000000000000003c73c18000000000000000000000000000000000000000000000000000000000c38c3e01f007c0000000000000000000000000000000000000000000000000000000001e0cf83
  | 1, 9 => 0xfff0007fff108000000000000000000000000000000000000000000000000000fffcceffff084000000000000000000000000000000000000000000000000000ccb0006674000000000000000000000000000000000000000000000000000000cc3ccee677ef7000000000000000000000000000000000000000000000000000fc4fc17e0bf8000000000000000000000000000000000000000000000000000000000079fbf7f000000000000000000000000000000000000000000000000000cc3ccee6770840000000000000000000000000000000000000000000000000003c33ce9e74ff7
  | 1, 10 => 0xfffc3e7fff07c0000000000000000000000000000000000000000000000000000c3000067400000000000000000000000000000000000000000000000000000003b03e81f407f0000000000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000003c73c19ffcfff000000000000000000000000000000000000000000000000000ff8fc07ff3f80000000000000000000000000000000000000000000000000000007001800c0030000000000000000000000000000000000000000000000000000c30c08604e83
  | 1, 11 => 0x3343310180e7b00000000000000000000000000000000000000000000000000000003f8003fff000000000000000000000000000000000000000000000000000c3800e61f0074000000000000000000000000000000000000000000000000000fc0fce7e73ff4000000000000000000000000000000000000000000000000000ffffc07e03f80000000000000000000000000000000000000000000000000000fcbfcefe77f84000000000000000000000000000000000000000000000000000cc0cc0660308000000000000000000000000000000000000000000000000000003703f81fc07f
  | 1, 12 => 0xc30c00674ef3000000000000000000000000000000000000000000000000000fff3317ffc108000000000000000000000000000000000000000000000000000ffffff98081000000000000000000000000000000000000000000000000000003c73cf9e7cff7000000000000000000000000000000000000000000000000000f3cf31798b108000000000000000000000000000000000000000000000000000ffcff17f8bf88000000000000000000000000000000000000000000000000000f00f0078031000000000000000000000000000000000000000000000000000000c30c00674e80
  | 1, 13 => 0xffcfff7ffbfff000000000000000000000000000000000000000000000000000cfbcfee7f70fc00000000000000000000000000000000000000000000000000000b00e807400400000000000000000000000000000000000000000000000000003c03f01f807f000000000000000000000000000000000000000000000000000f3cf31798bf7b0000000000000000000000000000000000000000000000000003343311988108000000000000000000000000000000000000000000000000000ccbccee677ef70000000000000000000000000000000000000000000000000000c30ce8674084
  | 1, 14 => 0xc30ce86740000000000000000000000000000000000000000000000000000003343311988f000000000000000000000000000000000000000000000000000003ff3f19f8cf8b000000000000000000000000000000000000000000000000000c38c3e61f307c0000000000000000000000000000000000000000000000000003c33c09e04f83000000000000000000000000000000000000000000000000000000cce8003084000000000000000000000000000000000000000000000000000cc0c00660300000000000000000000000000000000000000000000000000000033c3311988f7b
  | 1, 15 => 0x3343001988f00000000000000000000000000000000000000000000000000000ccbcce8000000000000000000000000000000000000000000000000000000000000000798b108000000000000000000000000000000000000000000000000000ffffffe6770840000000000000000000000000000000000000000000000000003c73c19e0cf830000000000000000000000000000000000000000000000000003043011808100000000000000000000000000000000000000000000000000000cc0cc06603080000000000000000000000000000000000000000000000000000c08c006003000
  | 2, 0 => 0xfff0cefffc000000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000c30ce8000e73000000000000000000000000000000000000000000000000000034031018807b0000000000000000000000000000000000000000000000000003343310180078000000000000000000000000000000000000000000000000000cfbcfe8674ef7000000000000000000000000000000000000000000000000000ffffffe7f7eff000000000000000000000000000000000000000000000000000fffc3e61f307c
  | 2, 1 => 0xcfbcfee1f307c000000000000000000000000000000000000000000000000000ffffff9800f00000000000000000000000000000000000000000000000000000ff4fc07f8bf8000000000000000000000000000000000000000000000000000003f03f8000000000000000000000000000000000000000000000000000000000fff0307ffc07800000000000000000000000000000000000000000000000000000000001fc07f000000000000000000000000000000000000000000000000000c30c306183078000000000000000000000000000000000000000000000000000cf8cfe67f3efc
  | 2, 2 => 0x3303301980f78000000000000000000000000000000000000000000000000000fc3fce8674ef7000000000000000000000000000000000000000000000000000ffffffe1f0000000000000000000000000000000000000000000000000000000fff0007ffce73000000000000000000000000000000000000000000000000000ffffff86740000000000000000000000000000000000000000000000000000000003310000f7b000000000000000000000000000000000000000000000000000ff4ff11988f7b0000000000000000000000000000000000000000000000000003f73ff9988f7b
  | 2, 3 => 0xffffceffffff7000000000000000000000000000000000000000000000000000ff7ffffffffff0000000000000000000000000000000000000000000000000003f73ff8674ef7000000000000000000000000000000000000000000000000000fff00e7ffc074000000000000000000000000000000000000000000000000000f34f31798bf7b000000000000000000000000000000000000000000000000000fffffffffff800000000000000000000000000000000000000000000000000000003c18000f83000000000000000000000000000000000000000000000000000fff0c07ffce80
  | 2, 4 => 0xfffffffffcef7000000000000000000000000000000000000000000000000000f3cf3f61f307c0000000000000000000000000000000000000000000000000003f43f11f88ffb00000000000000000000000000000000000000000000000000000300e807407700000000000000000000000000000000000000000000000000000000061f307c000000000000000000000000000000000000000000000000000ffffff9ffcfff000000000000000000000000000000000000000000000000000ffbffefff7fff000000000000000000000000000000000000000000000000000000fff8000000
  | 2, 5 => 0xfff0ce8674ef7000000000000000000000000000000000000000000000000000fffffffff3ffc000000000000000000000000000000000000000000000000000f38f3e79f3f7c0000000000000000000000000000000000000000000000000000c300e0674074000000000000000000000000000000000000000000000000000fffffffffcf7b000000000000000000000000000000000000000000000000000000fc00003f80000000000000000000000000000000000000000000000000000ff8ffe61f307c000000000000000000000000000000000000000000000000000fc3fcefe03f80
  | 2, 6 => 0x70000000000000000000000000000000000000000000000000000ff0ff07f83ff8000000000000000000000000000000000000000000000000000fc3fc07e77f80000000000000000000000000000000000000000000000000000ffffffff8bffb000000000000000000000000000000000000000000000000000ffffffffff07c000000000000000000000000000000000000000000000000000fffffff9fbf7f0000000000000000000000000000000000000000000000000003340001988e73
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0087ffc421000000000000000000000000000000000000000000000000000fe0fe47f23f9c0000000000000000000000000000000000000000000000000005df5df80408420000000000000000000000000000000000000000000000000001551538a9ce73000000000000000000000000000000000000000000000000000fffeac7fff7bd000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000b75b73db9ef7b0000000000000000000000000000000000000000000000000005df5dfa461ad6
  | 0, 1 => 0xfe0fe47f23f9c000000000000000000000000000000000000000000000000000a30a325192378000000000000000000000000000000000000000000000000000ffffff8040842000000000000000000000000000000000000000000000000000fff0087ffc421000000000000000000000000000000000000000000000000000ea0ea4752339c0000000000000000000000000000000000000000000000000005df5dfaefdef7000000000000000000000000000000000000000000000000000b60b605b02f180000000000000000000000000000000000000000000000000005d55d7aebdef7
  | 0, 2 => 0x15f15b8adcc63000000000000000000000000000000000000000000000000000b65b61db0ed0b000000000000000000000000000000000000000000000000000a30a325192378000000000000000000000000000000000000000000000000000000ff78003bde000000000000000000000000000000000000000000000000000ffffff80408420000000000000000000000000000000000000000000000000005df5dfaefdef70000000000000000000000000000000000000000000000000005df0082efc421000000000000000000000000000000000000000000000000000b754845b9d4a5
  | 0, 3 => 0x5cf5cdae6dc87000000000000000000000000000000000000000000000000000fff0087ffc4210000000000000000000000000000000000000000000000000005df48c2efd6b5000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000eaaeac756318c000000000000000000000000000000000000000000000000000ffffff8040842000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fe0013ff20442
  | 0, 4 => 0x49a49e24f12f4000000000000000000000000000000000000000000000000000a20a205102108000000000000000000000000000000000000000000000000000fff0087ffc421000000000000000000000000000000000000000000000000000ebaebe0a4c441000000000000000000000000000000000000000000000000000ffffff80408420000000000000000000000000000000000000000000000000005df5dfaefdef70000000000000000000000000000000000000000000000000005df5df8040842000000000000000000000000000000000000000000000000000b6ab685b42f18
  | 0, 5 => 0x49a49e24f12f4000000000000000000000000000000000000000000000000000fff0087ffc421000000000000000000000000000000000000000000000000000b75b73db9ef7b0000000000000000000000000000000000000000000000000005c05c42e21e9400000000000000000000000000000000000000000000000000048a48c2461084000000000000000000000000000000000000000000000000000000ff78003bde000000000000000000000000000000000000000000000000000a20a205102108000000000000000000000000000000000000000000000000000b75b73db9ef7b
  | 0, 6 => 0xfffb7bdbdef7b000000000000000000000000000000000000000000000000000b75b73db9cc63000000000000000000000000000000000000000000000000000b75b73db9ef7b000000000000000000000000000000000000000000000000000fffeac7fff7bd000000000000000000000000000000000000000000000000000fffffff563bde0000000000000000000000000000000000000000000000000001451418a0cc030000000000000000000000000000000000000000000000000005dfa282efe52900000000000000000000000000000000000000000000000000001f01b80dc063
  | 0, 7 => 0xebaebe75633dc000000000000000000000000000000000000000000000000000fe0fe47f23f9c000000000000000000000000000000000000000000000000000fffeac7fff7bd000000000000000000000000000000000000000000000000000fff008004339c000000000000000000000000000000000000000000000000000ffffff80408420000000000000000000000000000000000000000000000000000000007fbf7bd000000000000000000000000000000000000000000000000000b65b61db0ed0b000000000000000000000000000000000000000000000000000ffffff8040842
  | 0, 8 => 0xebaebe75f33fc000000000000000000000000000000000000000000000000000ea0ea4752339c000000000000000000000000000000000000000000000000000ffffec7ffffbd000000000000000000000000000000000000000000000000000fff5dfff60c420000000000000000000000000000000000000000000000000001551538a9ce73000000000000000000000000000000000000000000000000000fffb7bdbdcc63000000000000000000000000000000000000000000000000000ea5ea5f52f39f000000000000000000000000000000000000000000000000000fffb7bfffcc63
  | 0, 9 => 0xebaeac756339c000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000fe0fe47f23f9c000000000000000000000000000000000000000000000000000eaaeac756318c00000000000000000000000000000000000000000000000000048a48c24610840000000000000000000000000000000000000000000000000005c05c42e21e940000000000000000000000000000000000000000000000000005cf5cdae6dc87000000000000000000000000000000000000000000000000000fff0085bdc421
  | 0, 10 => 0xfffffffffffff0000000000000000000000000000000000000000000000000001451418a0cc030000000000000000000000000000000000000000000000000000000002ebd6b5000000000000000000000000000000000000000000000000000fffffff563bde000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffff5f3bfe000000000000000000000000000000000000000000000000000ebaebe0040040000000000000000000000000000000000000000000000000000fffffffffcc63
  | 0, 11 => 0x1450000a0c401000000000000000000000000000000000000000000000000000fffa287ffe529000000000000000000000000000000000000000000000000000fe00007f20400000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000000ff78002b5a000000000000000000000000000000000000000000000000000b75b73db9ef7b000000000000000000000000000000000000000000000000000ffffffd14294a
  | 0, 12 => 0xffffffdbdcc63000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000fff149fffcc23000000000000000000000000000000000000000000000000000fffb7b8040842000000000000000000000000000000000000000000000000000b75b73db9ef7b000000000000000000000000000000000000000000000000000fff0087ffc421000000000000000000000000000000000000000000000000000ebaebe75633dc000000000000000000000000000000000000000000000000000fff149fffcc23
  | 0, 13 => 0xa20a207fbf7bd000000000000000000000000000000000000000000000000000a20ff7d103bde000000000000000000000000000000000000000000000000000fe5fe5ff2ff9f000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffb7bfffef7b000000000000000000000000000000000000000000000000000ffffffd14294a000000000000000000000000000000000000000000000000000ffffec7ffcc2100000000000000000000000000000000000000000000000000001f01b80d0062
  | 0, 14 => 0xfffa287ffe529000000000000000000000000000000000000000000000000000b75b73db9ef7b0000000000000000000000000000000000000000000000000001451418a0cc03000000000000000000000000000000000000000000000000000ea0ea4752339c000000000000000000000000000000000000000000000000000b75b738000842000000000000000000000000000000000000000000000000000ebaebe75f00600000000000000000000000000000000000000000000000000005df5dfa4f1af6000000000000000000000000000000000000000000000000000ebaebe75f33fc
  | 0, 15 => 0xebaa3a75f2378000000000000000000000000000000000000000000000000000000a200002108000000000000000000000000000000000000000000000000000fffa287ffe529000000000000000000000000000000000000000000000000000fff0080040000000000000000000000000000000000000000000000000000000fff5df8040842000000000000000000000000000000000000000000000000000eba00875f0020000000000000000000000000000000000000000000000000000fe0fe47523b9c00000000000000000000000000000000000000000000000000001a01a00d0060
  | 1, 0 => 0xebaeac75f33bc0000000000000000000000000000000000000000000000000005df5cc2efcc21000000000000000000000000000000000000000000000000000ffffff8040842000000000000000000000000000000000000000000000000000a20a200000000000000000000000000000000000000000000000000000000000fff0085bdc4210000000000000000000000000000000000000000000000000000000007fbf7bd000000000000000000000000000000000000000000000000000ff5ff7ffbffff000000000000000000000000000000000000000000000000000ffffffdbdef7b
  | 1, 1 => 0xb75b73db9ef7b000000000000000000000000000000000000000000000000000ffaffe0040840000000000000000000000000000000000000000000000000000b750005b9c421000000000000000000000000000000000000000000000000000fe0fe5ff23f9e000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000ffffffff63fde000000000000000000000000000000000000000000000000000fe5fe5ff2ff9f000000000000000000000000000000000000000000000000000ff5ff7ffbffff
  | 1, 2 => 0xff78001ad6000000000000000000000000000000000000000000000000000fe5fe5ff23f9e000000000000000000000000000000000000000000000000000000ff78003bde000000000000000000000000000000000000000000000000000ffffffaefdef7000000000000000000000000000000000000000000000000000fffebe7fff7fd00000000000000000000000000000000000000000000000000048a48c2461084000000000000000000000000000000000000000000000000000fff0087ffc421000000000000000000000000000000000000000000000000000fffb7b8040842
  | 1, 3 => 0x1401400a00c000000000000000000000000000000000000000000000000000005df5dfaefdef7000000000000000000000000000000000000000000000000000fe0ea47f2379c000000000000000000000000000000000000000000000000000ffffff80408420000000000000000000000000000000000000000000000000005df5df804084200000000000000000000000000000000000000000000000000048a48c24610840000000000000000000000000000000000000000000000000005da5de2ef1ef4000000000000000000000000000000000000000000000000000ffaffe7ff3ffc
  | 1, 4 => 0xff78003bde000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000a20a205102108000000000000000000000000000000000000000000000000000ebaebe75ff3fd000000000000000000000000000000000000000000000000000fe0fe400008000000000000000000000000000000000000000000000000000005df5dfaefdef70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8040842
  | 1, 5 => 0x48a48c2461084000000000000000000000000000000000000000000000000000fff5dfdbdcc63000000000000000000000000000000000000000000000000000ea0ff7f523bde000000000000000000000000000000000000000000000000000ebaebe75f33fc0000000000000000000000000000000000000000000000000000000000a9c421000000000000000000000000000000000000000000000000000ebaebe75f33fc000000000000000000000000000000000000000000000000000fe0fe47f23f9c000000000000000000000000000000000000000000000000000ffffffdbdef7b
  | 1, 6 => 0x5df5dfaefdef7000000000000000000000000000000000000000000000000000ffffff8040842000000000000000000000000000000000000000000000000000fff48c7ffd4a50000000000000000000000000000000000000000000000000005df5df8040842000000000000000000000000000000000000000000000000000b75b73db9ef7b0000000000000000000000000000000000000000000000000000001538000842000000000000000000000000000000000000000000000000000eaaeac756339c0000000000000000000000000000000000000000000000000000005d78001ad6
  | 1, 7 => 0xfff0082efc421000000000000000000000000000000000000000000000000000000484000339c0000000000000000000000000000000000000000000000000001451400a0cc01000000000000000000000000000000000000000000000000000ebfebff5ff3ff0000000000000000000000000000000000000000000000000000000138000042000000000000000000000000000000000000000000000000000fe5fe5ff2ff9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff5dffffdef7
  | 1, 8 => 0xfffffffffffff000000000000000000000000000000000000000000000000000ffffffd140842000000000000000000000000000000000000000000000000000fe0fe47f23f9c0000000000000000000000000000000000000000000000000005df5dfaefdef7000000000000000000000000000000000000000000000000000ffffff80418c60000000000000000000000000000000000000000000000000001451418000802000000000000000000000000000000000000000000000000000ebaebe75f33fc0000000000000000000000000000000000000000000000000000000000a0c401
  | 1, 9 => 0xfff0087ffe529000000000000000000000000000000000000000000000000000fff48c7ffd4a500000000000000000000000000000000000000000000000000048a0082460000000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fe0fe47f23f9c0000000000000000000000000000000000000000000000000000000007fbf7bd00000000000000000000000000000000000000000000000000048a48c2461084000000000000000000000000000000000000000000000000000fffffffffffff
  | 1, 10 => 0xfffebe7fff7fd0000000000000000000000000000000000000000000000000005df15baefcc6300000000000000000000000000000000000000000000000000001f01b80dc063000000000000000000000000000000000000000000000000000000000000339c0000000000000000000000000000000000000000000000000001451418a9cc23000000000000000000000000000000000000000000000000000ffafec7ff3fbc000000000000000000000000000000000000000000000000000005001800c0030000000000000000000000000000000000000000000000000001451418a0cc03
  | 1, 11 => 0xb75b73db9ef7b00000000000000000000000000000000000000000000000000000001380033de000000000000000000000000000000000000000000000000000eba49e75f12f4000000000000000000000000000000000000000000000000000ffaffe7ff3ffc000000000000000000000000000000000000000000000000000ffffec7f63f9c000000000000000000000000000000000000000000000000000feafec7f63f9c000000000000000000000000000000000000000000000000000480484242108400000000000000000000000000000000000000000000000000001f01b80dc063
  | 1, 12 => 0x5df5dfaefdef7000000000000000000000000000000000000000000000000000fffa287ffe529000000000000000000000000000000000000000000000000000ffffff80408420000000000000000000000000000000000000000000000000005df5dfaefdef7000000000000000000000000000000000000000000000000000a20a205102108000000000000000000000000000000000000000000000000000fe0fe47f23f9c000000000000000000000000000000000000000000000000000a20a2051021080000000000000000000000000000000000000000000000000005df5cc2efdeb5
  | 1, 13 => 0xfffffffffffff000000000000000000000000000000000000000000000000000ebaebe75f33fc00000000000000000000000000000000000000000000000000000a008004000000000000000000000000000000000000000000000000000000001f01b80dc063000000000000000000000000000000000000000000000000000b75b73db9ef7b000000000000000000000000000000000000000000000000000a20a2051021080000000000000000000000000000000000000000000000000005df5dfaefdef700000000000000000000000000000000000000000000000000048a48c2461084
  | 1, 14 => 0x5df5dfaefcc63000000000000000000000000000000000000000000000000000b75b73db9ef7b0000000000000000000000000000000000000000000000000001451418a0cc03000000000000000000000000000000000000000000000000000ebaebe75f33fc0000000000000000000000000000000000000000000000000001451418a0cc030000000000000000000000000000000000000000000000000000004840001084000000000000000000000000000000000000000000000000000fe0ea47f2379c000000000000000000000000000000000000000000000000000b75b73db9ef7b
  | 1, 15 => 0xb75b605b9ef3900000000000000000000000000000000000000000000000000048a48c00400000000000000000000000000000000000000000000000000000000000005102108000000000000000000000000000000000000000000000000000ffffffa4618c60000000000000000000000000000000000000000000000000001451418a0cc030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea0ea4752339c0000000000000000000000000000000000000000000000000000000000000000
  | 2, 0 => 0xfff5dffffcc63000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005df5df8adce73000000000000000000000000000000000000000000000000000015013809c063000000000000000000000000000000000000000000000000000b75b73d192b7a000000000000000000000000000000000000000000000000000ffffffaefdef7000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffebe75f33fc
  | 2, 1 => 0xfffffff5f3bfe000000000000000000000000000000000000000000000000000ffffffdb42f5a000000000000000000000000000000000000000000000000000ff5fe47fbffbd00000000000000000000000000000000000000000000000000001f01b8040042000000000000000000000000000000000000000000000000000fffa3a7ffe779000000000000000000000000000000000000000000000000000000000009c021000000000000000000000000000000000000000000000000000eb0eb675b33fc000000000000000000000000000000000000000000000000000ffaffe7ff3ffc
  | 2, 2 => 0xb70b725b92f78000000000000000000000000000000000000000000000000000ffffffaefdef7000000000000000000000000000000000000000000000000000fffffff5f0862000000000000000000000000000000000000000000000000000fff15bfffce73000000000000000000000000000000000000000000000000000ffffffaefcc63000000000000000000000000000000000000000000000000000000b738002b5a000000000000000000000000000000000000000000000000000ff5ff7db9ef7b000000000000000000000000000000000000000000000000000ffffffdbdef7b
  | 2, 3 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffaefdef7000000000000000000000000000000000000000000000000000fff49e7ffd6f5000000000000000000000000000000000000000000000000000ff5ff7ffbffff000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000001418000802000000000000000000000000000000000000000000000000000fff5cc7ffdeb5
  | 2, 4 => 0xfffffffffdef7000000000000000000000000000000000000000000000000000fffffff5f3bfe000000000000000000000000000000000000000000000000000ff5ff7ffbffff00000000000000000000000000000000000000000000000000001f01b80dc06300000000000000000000000000000000000000000000000000000000075b33bc000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000000ff78000842
  | 2, 5 => 0xfff5dfaefdef7000000000000000000000000000000000000000000000000000fffffffff3ffe000000000000000000000000000000000000000000000000000ffaffe7ff3ffc0000000000000000000000000000000000000000000000000005df49e2efd6f5000000000000000000000000000000000000000000000000000fffffffffef7b000000000000000000000000000000000000000000000000000000fe40003b9c000000000000000000000000000000000000000000000000000ffaffe75f3bfc000000000000000000000000000000000000000000000000000ffffffff63fde
  | 2, 6 => 0x100120090270000000000000000000000000000000000000000000000000000ff0ff67fb3ffc000000000000000000000000000000000000000000000000000ffffec7ffffbd000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b75153db9ce73
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 311 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 311 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 311 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 311 then wireAt i else 0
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
  | 5 => 3
  | 6 => 164
  | 7 => 115
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa85975f3080202ef04356ab2
  | 6, 0 => 0x3d4cb9023d3209773c394efb3a36cad53a0cacde381d549c37817243371fff3136287075344e166f3387c5c4332ee49d32dfd22e30b17a1b2c05dd8b2bb374cb2aaf4fd82a6538b32a6115a229cdbc9d295b6a1c25c57df7228dce74223769d3218c77bb20f0ba562039fdd71fe205301fbbaa661f601c511db48e521d0f04c81bdc203c1b086a1c19b9c868184d71d4178028051658ec56160c18eb156f69b215459a96153315f214498cb913b13c8e126c23b311418fe40f8e901d0d8687440ce919930c5be1980c12d1f90b486ca20a533d69073fa10a06a5dad8065b030405ecc2ee05eb7938046755160330b35302f5b1250208f23601766d8100f8abef
  | 6, 1 => 0xacd99b96a99d6bb8a90c26a0a70aed3fa66877f9a1b5005a9ed629319dccd3d093a0034290fb2869902d5b0c8e6a85208d5a4cea8990c85b88f21cc988d6051288b703e686149746843f67027d58b3167d14ecb875d13e9274a7f769747f6f6a71c71b6c6ff442ca6fcecbca6f6f1e626cd020406c5e9d666b7905a669f194fb69904ec966c490a26624a08364f83f645f734c1e5ef5b1065ec6a52c5e74b1945df820a75a2cc3f458d7e68456257db255e27372540d75f75266ed014fce462c4f852c6d4e226b744c3713e34b83029746f8474e46c1b2c844bbf29f43b89a5d43438c64419260b7417c5d423fe172993f313b653ebf5c103e832efd3d7b1e3a
  | 6, 2 => 0xf61649e1f3c7c120ee9e95a4ed41d198e458c67ce2b8dd6bde3480bcdde79403dcf7b9f8db2c04c2d78489b0d5729a07d11892cecf17ab5ecf171212cd9720e3c89d7b8fc6fa342cbebd2cbbbd4b9465bd31a824bc9fcb20bb8a5aaab9695cedb6f1867ab574c2ceb53b688ab224595eb0b62913b03b1c5fb0167aacafe6968bafa67aadae651889ad84fd33ad209d4f
  | 7, 0 => 0x62615f4b62125aeb61b0ce8d603fd0126001d5a75eec2d245ab5abb15a24f22f59bf3e1358871ddb563d6c9d55e7a0d6538ed0be5310cae851529dc450d632f74e31041e4d8180284d2f3c8a4cfebf194c6505a34c2b379c4b8b4c2a4b550f7147e562174433319842d860fb40fd5c893f1911403c05e1c63bbd9fd83b9517d9375c328c36c151b13578c84e33513a602cbbaac62563fe1925029ba324c4815c24bad1af23bebf212358f6eb21da3c20212bd5321ed943511dbf2e791c91f0b51957081117a485a0167ebc1d161ad833147387c8122bc8a90f88aeee0f52f7e70dbed9ef0c0c577e0ae68dfb05a02dba0402104d0346c6ec0122554d00a44afd
  | 7, 1 => 0xf303c3f4efb5a3deeeca28f2ec01c0ebdccedae9dc5b1b28db7c6105da5e734ed982c8fbd7fdd228ca94fea2c68acfd0c4cca2acc3101f35c0a94172c09467eac08ae272bb5f66ffb97ac3e0b8b93da7b158ad0fb0bd8805af0a244eac584a90aa7319c3a86c13e6a3dc3944a0e18795a07a6a93a022680c9de491ff966e67f091ffdd07911bcb618ff96af685a3bc0f84613cd4831991368302b3d67e86f8c27e13390179ff8fe97547f2db6f1f7e7a6c96dad26bf88c416986998d68c0f37f6724e6de6608c41364f10900
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc810000000000c810000000000c8101
  | 6, 0 => 0x20000000000001000000000000100000000000020000000000001000000000000000000000c8100000000000000200000000000000000000000002000000000000100000000000020000000000002000000000000100000000c810100000000000020000000000001000000000000000000000000000000000000002000000000000100000000000010000000000000000000008c10100000000000000000000000000000000000000100000000000000000000000002000000000000100000000000000000000000000
  | 6, 1 => 0x10000000000000000000000000100000000c8100000000000000200000000c8100000000000000000000000000020000000000001000000000000200000000000000000000000000000000000000200000000000020000000000002000000000000200000000000020000000000001000000000000200000000c810000000000000020000000000002000000000000100000000000020000000000000000000000000200000000000020000000000000000000000000100000000000000000000000002
  | 6, 2 => 0x20000000000001000000000000100000000000000000000000002000000000000000000000000020000000000001000000000000100000000000020000000000002000000000000200000000000000000000000001000000000000200000000000020000000000002000000000000100000000000010000000000000000000000000100000000000000000000000002000000000000000000000000020000000000002000000000000200000000000020000000000001000000000000200000000000020000000000001
  | 6, 3 => 0x1000000000000100000000000020000000000000000000000000100000000000010000000000000000000000000200000000c810100000000000020000000000000000000000000000000000000020000000000001000000000000100000000000010000000000002000000000000200000000c810100000000000020000000000001000000000000100000000c810000000000c810100000000000010000000000000000000000000200000000000000000000000001000000000000200000000000020000000000000
  | 6, 4 => 0x100000000000020000000000000000000000000200000000000010000000000002000000000000100000000c8100000000000000100000000000010000000000001000000000000200000000000010000000000002000000000000200000000c81010000000000002000000000000000000000000010000000000000000000000000200000000000010000000000002000000000000100000000000020000000000001000000000000200000000000010000000000002000000000000200000000000020000000000000
  | 6, 5 => 0x2000000000000200000000000020000000000000
  | 7, 0 => 0x10000000000002000000000000100000000000020000000000000000000000000000000000000000000000000002000000000000200000000000020000000000001000000000000100000000000020000000000002000000000000100000000000000000000000001000000000000200000000000010000000000001000000000000100000000000000000000000002000000000000000000000000010000000000001000000000000100000000000000000000000002000000000000200000000000000000000000002
  | 7, 1 => 0x20000000000002000000000000100000000000010000000000001000000000000200000000000010000000000001000000000000000000000000010000000000000000000000000000000000000020000000000002000000000000200000000000010000000000000000000000000100000000000020000000000000000000000000000000000000020000000000000000000000000100000000000020000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001
  | 7, 2 => 0x20000000000002000000000000200000000000020000000000000000000000000200000000000000000000000002000000000000000000000000010000000000002000000000000200000000000020000000000001000000000000100000000000010000000000001000000000000100000000000000000000000002000000000000200000000000020000000000002000000000000200000000000000000000000002000000000000200000000000010000000000002000000000000000000000000020000000000000
  | 7, 3 => 0x2000000000000200000000000020000000000002000000000000200000000000020000000000002000000000000000000000000020000000000002000000000000200000000000020000000000002000000000000000000000000020000000000001000000000000100000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 89 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 89 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_544 : ∀ i, 544 ≤ i → i < 559 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 544 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 559 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))))))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 463 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 463 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 35 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 35 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764905287601152000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75491__k10_aux

theorem PEqualNP.Outside.V_meta_75491__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764905287601152000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764905287601152000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75491__k10_aux.upper, PEqualNP.Outside.V_meta_75491__k10_aux.lower⟩
