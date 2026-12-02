import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126035__k10_aux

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

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222aaaacccc00002222aaaacccc00002222aaaacccc00002222aaaacccc0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00cc00cccc0000cc00cc00cccc0000cc00cc00cccc0000cc00cc00cccc0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee22eeaacccc0000ee22eeaacccc0000ee22eeaacccc0000ee22eeaacccc0000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfc00fc00cccc0000fc00fc00cccc0000fc00fc00cccc0000fc00fc00cccc0000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfe22feaacccc0000fe22feaacccc0000fe22feaacccc0000fe22feaacccc0000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (16, 18), (17, 19), (17, 49), (50, 18), (51, 19), (32, 33), (34, 35), (51, 35), (48, 49), (51, 49)]
def r1sG : List Nat := [1, 2, 3, 3, 16, 17, 17, 50, 51, 32, 34, 51, 48, 51]
def r2sG : List Nat := [33, 18, 19, 35, 18, 19, 49, 18, 19, 33, 35, 35, 49, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294993170962]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x818a67c1
  | 3, 0 => 0xecbea2eadd3ada37d6dd51707fb1fe474db5b4e307682306
  | 4, 0 => 0xdd3ada37cc3cd03a9a4086d647c8ff9c4213af5929c5ac2a23682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5000500050005a000a000a000a00000000f000fa000a00000000f000f00000000e000a000e000ae000a00000000c0000000c0000
  | 0, 1 => 0xf0000000ff0000000f0000c000c000c000c3000f0003000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x368330633073065330433203
  | 4, 0, 0 => 0x3063a96543a94439064396b43a9643a974
  | 5, 0, 0 => 0x3a964
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5a4a96d01fe900fe029eda602980
  | 0, 1 => 0x183f9f0b63967f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24bf6d06dbe49f927ffff9241b6
  | 0, 1 => 0x38271f636fbe49
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 18), (10, 26), (10, 42), (16, 18), (50, 18), (24, 26), (34, 42), (40, 42), (50, 58), (56, 58)]
def r1sG : List Nat := [2, 10, 10, 16, 50, 24, 34, 40, 50, 56]
def r2sG : List Nat := [18, 26, 42, 18, 18, 26, 42, 42, 58, 58]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [55191169798674]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf4338a9957
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf133bf9bff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (16, 18), (17, 19), (17, 49), (50, 18), (51, 19), (24, 26), (25, 27), (25, 57), (32, 33), (34, 35), (34, 42), (51, 35), (40, 41), (40, 42), (48, 49), (51, 49), (50, 58), (51, 59), (56, 57), (56, 58)]
def r1sG : List Nat := [1, 2, 3, 3, 9, 10, 10, 11, 11, 16, 17, 17, 50, 51, 24, 25, 25, 32, 34, 34, 51, 40, 40, 48, 51, 50, 51, 56, 56]
def r2sG : List Nat := [33, 18, 19, 35, 41, 26, 42, 27, 43, 18, 19, 49, 18, 19, 26, 27, 57, 33, 35, 42, 35, 41, 42, 49, 49, 58, 59, 57, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [56294993170962]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 2
  | 5 => 36
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9cfdce11d3b5aa5
  | 5, 0 => 0xfc923919f508459fe9763762de6796b5dd599b34d5034582c62be9b5bb78fa15a828d88ca6812e0da576a76f810f99d2797e9de3795292f67539f7f972c14cf17130ad8f5ffd09794e5a3f544d507cb849a5ccad480b13b744c40fa441b591713e30e43e38c9eb1633765fcb31a80ded2f47939728402ab722c20153205d02071c2b91e019e4fef40d4100500bb75ff1
  | 6, 0 => 0xe4fac21bdf9b2bafcf7e460ec093b47ebb341e12a967b5099d544d899cc8eb909374a8b27d6da21878f12a1a6ecbae43638b81de5bafac8c4638bc033d562263104786800d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0000c0c00000c0cc0c0c0c00000000a0a0a0a00000000f000f000f000f00e0e0e0e00000000c0c00000c0c0000a0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f00000f0f3030f0f03030f0fe0e0a0a0e0e0a0a00000000f0f0f0f505050505050505f0f00000f0f0000303030303030303f0f0f0f00000000
  | 0, 2 => 0xf0f0c0c0f0f0c0cf000f000f0f0f0fc0c0c0c0c0c0000f0f00000c0c0000e0e00000e0e0000f0f03030f0f0303a0a0a0a0f0f0f0ff0f0f0f0c0c0c0c
  | 0, 3 => 0xf0f0f0f0a0a0a0af0f0a0a0f0f0a0ae0e0e0e0e0e0e0ef0f0f0f0f0f0000f0f000000000000505050500000000f030f030f030f03
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x194244188204
  | 5, 0, 0 => 0x4506702a07338146703d8a890c09550cf162c1432815032840a81812f550ceb62a06703950369c2a33840c54286b4aa8672915030812a819c065
  | 5, 0, 1 => 0x40f8102aac703150ac012aa1812c5de86702a1433e55033adea819c2b542b0702a2e308150ab1c0a819c8f54286d3aa143a815033848aa188e05
  | 5, 0, 2 => 0x50ce462a24338150a1912a850cf15
  | 6, 0, 0 => 0x21433ad40819c2054286708191750ce068214338180850ce45f214338191d50ce0642b4338180a19c0c54286728180850c0954286703190a19c096da14338190a1f0e06
  | 6, 0, 1 => 0x206703d50a19c0f6
  | 7, 0, 0 => 0x850ce05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38e18f7003007b8e3860005102000c30e0f81c70c000e206000511ad9d
  | 0, 1 => 0x3700ffe3bf3ffce237b3a001cfffd7729317e47f8031c79c23ffe3000
  | 0, 2 => 0xfcefff761873ffce386001f903000388de007fcff844a23dfffffe31ee
  | 0, 3 => 0x7ffef677f23ff3a71dbdfffffff007e40c0035dc20018e3cff1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb2e7bf701700522cb80290db70919f34e0f87ffc2566c01ed4cdb7ad9d
  | 0, 1 => 0x3f00aca7fc2567f6fff7e000f6a692429317e07fa993461023fff0959
  | 0, 2 => 0xfeefff779a7dfdacb9efddf81fea6fc0ff537e8ffaddb6fff7ffffffff
  | 0, 3 => 0x7ffeb777f6fff7ffffffffffffffffe0420024900081febc9f1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 34
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9c1c4f866966f5085e0ea236434ce06b3dceb7073b69b7bb36fa02be1ca848e8
  | 5, 0 => 0xf9d48034f0dd32ccec709d3cec490353e3c4be77e1adeda6ddc13115dba06a32d640d3c6d43dba4acc317199bec13e3dbd46e009afd6acad997c171b8e23c4498c0be3bf6b7ed9ce670f24d1670c46a4641c84cb5fa284fe5e0ea6725bf39d3a5862d817518fca974cbd6afb4af2a4bb4a0ded9149ce25c842a5390737bc70d81eda70190f0260ba
  | 6, 0 => 0xff8168a2ff13f26afe4558e9ebb17d13dd329d31bc640ccdbc5f363eb5f0be629113e54389a9dbc07a230fa4771306257407ca1a6cb2dc4843cbfcf30f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x14200000384000001080000061000010820000000004006008000000000420044008430080082421000488420080908400840388010a4210031084200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x76543210
  | 5, 0 => 0xaa8fcbbfddbb989e8fa8eacd8cbaba98
  | 5, 1 => 0x8e
  | 6, 0 => 0x8888aaa88a8888888
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 18), (6, 22), (10, 26), (10, 42), (12, 44), (14, 30), (14, 46), (16, 18), (50, 18), (20, 22), (54, 22), (24, 26), (28, 30), (28, 60), (34, 42), (36, 44), (38, 46), (40, 42), (40, 44), (50, 58), (52, 60), (54, 62), (56, 58), (56, 60)]
def r1sG : List Nat := [2, 6, 10, 10, 12, 14, 14, 16, 50, 20, 54, 24, 28, 28, 34, 36, 38, 40, 40, 50, 52, 54, 56, 56]
def r2sG : List Nat := [18, 22, 26, 42, 44, 30, 46, 18, 18, 22, 22, 26, 30, 60, 42, 44, 46, 42, 44, 58, 60, 62, 58, 60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [61633253347882]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd0d5da75c514cbc2
  | 4, 0 => 0xa84b88c49c8a7a11797d7487569febd7
  | 5, 0 => 0xe12e7098d98acbffb88e7d9f9e7b792b85d3f3cd60e3fb452e159a261a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a11111111111100002a2a2a2a2a2a2a2a5555555500000000a800a800a800a8015401540154015402a2a2a2a000000004444000044440000
  | 0, 1 => 0xaa00aa000000000000000001555555548888888888888888000555500005555aaaaaaaaaaaa00000154015401540156aaa80002aaa80004444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x43032103
  | 4, 0, 0 => 0x49384921844276442504
  | 5, 0, 0 => 0x42780549f7859278e54927d54278c5b427854925854978a5
  | 6, 0, 0 => 0x492785
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31b67229450039f77fffc50000307cc6387c39c500280500
  | 0, 1 => 0xc60000003affd6ba9007c07fffff8039c783f83f8029456f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb5b6726b5fefffffffffe058fff87cfff87cffe058681fa7
  | 0, 1 => 0xffe058001fa794a01007c058ffffff000783f83fa76b5fef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe8572463a92b75240c99170a01e2ab1b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 33), (2, 18), (3, 19), (3, 35), (5, 37), (6, 22), (7, 23), (7, 39), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 44), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 18), (17, 19), (17, 49), (50, 18), (51, 19), (20, 22), (21, 23), (21, 53), (54, 22), (55, 23), (24, 26), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (32, 33), (34, 35), (34, 42), (51, 35), (36, 37), (36, 44), (38, 39), (38, 46), (55, 39), (40, 41), (40, 42), (40, 44), (48, 49), (51, 49), (50, 58), (51, 59), (52, 53), (52, 60), (55, 53), (54, 62), (55, 63), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 2, 3, 3, 5, 6, 7, 7, 9, 10, 10, 11, 11, 12, 13, 14, 14, 15, 15, 16, 17, 17, 50, 51, 20, 21, 21, 54, 55, 24, 25, 25, 28, 28, 29, 29, 32, 34, 34, 51, 36, 36, 38, 38, 55, 40, 40, 40, 48, 51, 50, 51, 52, 52, 55, 54, 55, 56, 56, 56]
def r2sG : List Nat := [33, 18, 19, 35, 37, 22, 23, 39, 41, 26, 42, 27, 43, 44, 45, 30, 46, 31, 47, 18, 19, 49, 18, 19, 22, 23, 53, 22, 23, 26, 27, 57, 30, 60, 31, 61, 33, 35, 42, 35, 37, 44, 39, 46, 39, 41, 42, 44, 49, 49, 58, 59, 53, 60, 53, 62, 63, 57, 58, 60]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [41945574543890, 61637564371498]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 67
  | 5 => 268
  | 6 => 690
  | 7 => 344
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf53edbf6d0a5474ea820529f
  | 4, 0 => 0xf21eaca3e91b88b6e79d9e99e2807393e15cfc48d6e890ceccb15ec1c5dd1bc4be849f1abc16239ebae4e7cbb8d80799b79bd835b4943b65b27996abaeea4efeab211a01a7eb54b0a467c193a220b36f9fdd1c0d9b943e029a42d5fa97af86e9963ebc5d9454d0528ddd323a8aeefbb3839c983081c5a0fb7ea4a7bb7aeb0ef97161822869df99ef696277d8659c48c16447e6a9633d9e0e62871d455ceabf8a5a1cb70252ec58175133d545504adc6e4acf3fcf487e17054623319a438bb567415aa5403fcc8dce3e7df568304890ea29e47cc1250f1a7c2368de2c2132f38a20d2a9961c31fd6d1b5aa5891aa3a1521821205f11b4ff990ec3d8080dfde8bb
  | 4, 1 => 0xfd4dc730f5e3f8acf2bf05e4
  | 5, 0 => 0x2e7eb7ab2aae9bc529edf27e29c8c6b329745792292ca68028dcf10a27da6e9826453396262596212609442a25b5c91d23fe257223f868bb239fe31a2290cb5f21fd128e21d7ae6821ba8e10216530e9207133a5203f1ea21fc2c2d71f8b0aea1e9f595f1e57c9921e3f07e01d9e3ceb1cc04d151c2047fd1b739a3f1aee59e3189263ec1819c38816d9e11a169e73811632425515f0e84315ee40aa14dbc31f12dc9e5410f19d840fefd7f50f1c8b480e034c490d213aee0c2785d10bc93d6f0bb5085209e2e4d9099920da085e96760837209e070aff3206766e6e057299a3052088b50424013d03b183be0376b390028a682f01267ad000ff04f8008219be
  | 5, 1 => 0x71fd33ee719d18a471618228715361626fca43d86af8fab9697b109c67c6bf4467aaaa94678435306755bc25655a49d164e9978562bbdf6d5f1e53535cfc86cd5b17a3815a2db30f59348bdf58c602d158624c6153f0bcac52661a4a51f94c414f6efbd64e8ed0c44e04db434d0bc2944c8acc834ae53ec74a5e00ec499901b447ba8dc7476bacd044ff47384432425d435d2ff642d5ff124299ef4b41f4dea7415aa54040911ace4062111d3f73f6303df395a13c4dbe013bd8f0e73a4c1f523a02289639e8661439bed33f377d550c37078dfd36daa3ec36b19e023671ad68353b338134ca367733a2a3bb32dec13331bb4eab30e38b252f8ff3e12ed71f58
  | 5, 2 => 0xadf6ce16adc7bffdad9a248cad3bbfbbaa383fa1a9719020a8da84eda8267f68a7b401e9a79e44fea703081da6ec8c7fa546502fa4922137a2b01b99a045c8549fe0a69a9f7713dd9eec803c9e0f6f709d7d77909d38178c9cf5fc419cadedb79c8e9ca39b6952e09a9348fd9a0c452299fe92629993dfe896c58aa695e743969512a76892576a969211f7af90a14a0b8fdb5abe8f4176b68e504f1e8e41c6ef8d7be0568cdf46a98b56466588b89a0b87947956857a6c6f83e1dca981fa879981bc2f7381440626802dc6457fc0e8b97f2b39337f2a86267f1658467f0f48c97e7e136e7e185f8478bdceea77304f2275733d6c74905ad3744c1fcf73fc1ea6
  | 5, 3 => 0xf21eaca3f1570bbff04dfea5ef8b8816ed35352fecb9702debe9e654eb3fe9dbeab52651e81ef2d4e779bac4e71bb25ae6d8ff5fe6267c84e560f383e27ca6dce22d262ae2039d1ae0807fc8e05909f0dec8318dddc72c34dbfa2905dbad1c57db1085a1d9a0f86dd93db1acd7a521e6d659c0aad5bdccd6d5b1a842d3a3f490d38a143fd3114748d2d99d83d0f82810cd5f03fdcd4fc2e7ccacb1d2cbaa7b41c8fd07d8c8648fc3c5db8a68c5b648b1c569276ac403d9c1c38d8915c1b5a4e7c15b433fbfe092abbe688b6abb8a0481baa6ec3cba4249ceb9fb7ee4b8a9ba08b6e6a331b6c264f8b5fa52aab4e14fc7b4d79f4fb3de35a5b2127c09af424867
  | 5, 4 => 0xff8c1da3fe80e18bfdc4e537fc1a520df8a346c1f6940b2ef5cf5854f5cafacdf5a3a9b5f475e64bf3a4c6e6f36bce8d
  | 6, 0 => 0x141dba4413ef69b213aae718137c77e512b7be211182c6e91164cd1210f6a35c10cf6e2e10984892108dfb00101f38f20fa4d98d0f9e90ab0f7f57400f5952590ecf81ed0db0d3410da2053a0cce62560caa62900c908a7a0c2387bb0b9560380b781d8b0ae94c140a960c0e0a097ad4097f4255095022a308eb11d108c07176088b9c3707a97aaa079aea7c077e2f710757de720756736a073fa10a06a21a96061ec7a905d3148b0545f51c04de24d704984fe00462e13503fe10b503d7f99c0399a176036a742803217829030d21d302e5c7800237bfe7020d18e4020b384801f3c9d6019e5abc019467fd017efcbc014c34240107f82900fd20bf00f3ca49
  | 6, 1 => 0x2ca22ea92c1701f52c15b1a42b9216822b0055a62afc2a3f2ae868082a8dd8272a4d8afd2a0b41e229d96ff229745792294cfc6729212f9c288da2632868c67527a98b802732ef802703085a266f933a25eb7b9e25a046c4259d2b1124c45f2822fc893722e4e37421f0559321dc168d215a0dca215485e0211dab0820d3d93220c9f23f209974ab1eda97b41ea7e76f1e8b5fba1e6c0ea61d46c4e31d069c011cb356241c7283ac1be9b7251b7151eb1a54058e19ecd0ff19af0e9618a2fca918917f94187385bd180c261f17f55e4117ed2cc8179512581782dbd417744cf816fc5cbb16e678fb16ad495614a16dc514a0bc12146a44261434dc991429475b
  | 6, 2 => 0x46f8474e46675f53464aa44845d3d21a45c4616d4555d85f448eace2448e9c834479c38443be6b5941e6b4da4197cdb14195ebea4132ad32410434be4098909f4070a785401912e63ed158333ebdb0073e63dabf3e471fb43e2214fc3df0cf353cd65af73cc1d84a3c1fbbd13b1ea6523b1949413ab60b583aa5591d39f22ba4395f96ae3900b02a389fd6fb37d7c4ad37c6110237a07e2a37078dfd35bd9f7035bba7a83502ba7d34856d74340feda733b8d61b338dc01b32a284ca32a1d48932637ebb311fba6a305ed943305bb5122fd440192f89bd162f77968f2f670b482f1931be2f14e7322ec74e062e41a82b2e3448982d33046b2cb58dcd2cb0be4c
  | 6, 3 => 0x5d1b453d5cedf7a45c6b967b5c64fbb55c1787ea5bfaccdf5b8fbd8d5b8d4f6b5ab8b33d5a7ef8245a40b6a759d6c128592a4abf58f993735897a314588e5464583302f556b45d5555b373c155852e0a5581669353ba8b4c53b9ba095336b8fd530ce61052ff7b5d5297ab185285527e51ea1f5f513a610b50da5c00505581b44f6f6e774f5a6fd74f47132b4f3c76004f2d34ea4f0fbf454ec6057e4d87ed444d7adcb04d7639994d5aaba94d595cf34cad02654bf0c2b24b3334694a45571649cba35549aef55f499b52454987e87e49473550491590b548dc8d794892e826481c977a47b8fc6b47b74cd347b0d43a47890a4147610a6f473bd4634711334d
  | 6, 4 => 0x75602d0f755c77a17549409075482a5074e8543c73fc1ea673a0196773304e4973241c6272dce86d72b1c49972a2136b71faf6d871e796957168fa19703bd3726e8090c26e7d846d6dc758576d51290c6d0b3b426c9298546c50266d6b7401ba6b680dc46a9f8caa6a2c09ed6a06ec3369fc64d768f9245d68e6e194676ecbc267353b4c6724a555667b89e26586b26f654da478650a986e64ef0a7e6465490f64519a756449b4b66424ceda63e10f1d6390d3ff6383c8326309858a629c0816627b547b62563a99610f5eb560f2734e60ef23e460e59c3060d432255fbe902e5fa49e375f71edf25f4b7adc5f39ebbd5f31b6b85dccc0115daae2ad5d8a8e5a
  | 6, 5 => 0x8fa6d0d78fa68ab98f9b43c08ea313ad8e7eb7328e19b6d98df2281e8d927a558ce6acb38aba417f8a7a9db88a4d0b698a01a808893fe918891ac66488e8713588d6051288b30fa2884bebd2872c3b9786f5a707868e67f0858ef5c185542593852246048490d64484224d36840e973f83fd490b83de0e8283db047683d8db36830151a3828ae03082771924819b4b088197ca2c80c37e9880a2987a804fb5417fa18ab97f7faf457f2f0d3a7e78e3fe7e4fc5dd7dd684707ce563e37c8d51b07c6b304c7b3592ae7a875b9c7a80b8c47a42a7ca7a2baa0179eba11879eb1b297940fc9678c86c1578c3ecff78b9448077a86cd0776a2b5375c117c0758238e9
  | 6, 6 => 0xa51c3a18a4a14780a46e3d62a451d13ca41a194fa3868c16a342a2eca279624ba24ea5a8a23cf1fda1a034daa1745b98a172db3aa1687ceda1024fe2a07ccb62a07836a5a02ac64fa01c79e39f7baeee9f0055839ef3e74c9ed67c129ea6c2f29e626cf09e2dbe589df87e919d533dd29d4b2dbb9d46f8579d2172519bffcc7f9b726d579b6f6d719b68ef7f9b0894669a7ff6a89a42f02f9a40fedb99f7358b99d275cd99b6e7dd997f0c3e9930201498b7531d983b08c797dc90d197cbb2ad9795112096b9352296a27901956a5a7b94bb23f194ba105794866d8d9427501193050fd291d7069f91d6f49e912cd91490b6943690584bd4902306fd8fb7f750
  | 6, 7 => 0xbc4585d5bc3a1703bc299155bb9c4542bb969c62bb756429bb7106a2bb37a523bb21f33dba1bf220b9ca41e6b9aeb3f6b911da62b8b815efb892642bb88f1005b763de43b718a584b6fd1794b6804606b6632867b58cdd66b541d441b5382bc9b398c0aeb334208fb312af53b2db4104b124a52db1136b13b0b8bcfdb0b4915bb05c29aeaf81c9c5af7ea0c3af3e8a8faf202d37ae7d00e3ad40cc1bad408c3aad38d827abcc8859ab94a992ab8a10aaab857edeab3857d5ab16eba0aaf860f8aa9270aeaa54a8d4aa44d782a98920a0a811088da8030824a7ebf9c1a7e6b62da7e4a9e6a7c38a13a7933b20a666bccda6661967a655fa48a556f96ea54674b0
  | 6, 8 => 0xd436cf52d3a9581ed39be04fd31ad94fd2b65212d222218ed1a7ae52d14c6dd9d0e7cdbad03a4ab6cf9e104ecf933ecbcf3814c8ce7d04d9ce683e86ce5dcc22ce4e19d9ce12a4a5cd45960dcccd1d36cccc8a9eccc2b0cacc3b72efcc334abecc1cd73dcbfabb35cac6948aca644b1ac99a55acc91cbf65c89d7b8fc889fe93c85246a6c7e3c5dac76e4c2ec74f6e12c6dcb93bc6cc86a5c6b0bde5c69ee3fec60fb460c5b523b6c55adcc7c5322978c5202933c50e1e92c4f02a4dc4b37115c463bb14c3d250aac36af10cc27345b9c18412e0c17b45e8c15de9bbc1438dfbc13a3941bffc5c13bfa11cd6be495296be2b3004be07c677bd575833bceca5b9
  | 6, 9 => 0xe9c4d5cfe9a43147e978a5eae961a733e8a7455ee7fc7670e7e5867ae7a31e63e6c70988e608e051e5e52a77e5db4872e59a4bdce574e9d2e572acf8e50d3a86e458c67ce3e513b5e3b3e221e34448c0e26658eae1c1513be1abb9bde1989ce6e164f719e0cb2df4e0969de5e09465b8df6c4d61df4a8428ded9f8d0de81e920de77e4a2de3480bcde2821c0de026f3ddd10cae8dd032e55dcf51584dcc4f368dc6325acdc447f56dc31662fdb0b055edaaf4034daa052e4da81cef4da07a48ed8b666fdd87a1049d7e28531d7e1cc10d7a0b6efd78f5c94d78489b0d6f3b692d6d828a2d6c1e524d5ce2eafd595e3cad55cd284d4d3227fd4c16ed4d4438c4d
  | 6, 10 => 0xffc21017ff8e71e9ff74fe66ff52eed6ff0316fafe6d91adfd03f230fc1bd227fbd8e446fba0428cfa9321d7f9ee6814f9963cc4f948af90f91f6938f90dc125f90b4fd6f8f99c2bf80adb2cf7363d9af65e2a99f62991d2f585ad9ef52ebca3f4ca2b9bf459523df43b5866f3daa5f1f3c5c504f37a8aa7f344d7bff330d365f2751bfff1fc972bf1eae380f1a7b5dbf0c5b3ccf0089112ef502352eed2b255ee05fc0ded807a6ded652011ed420c77ec55cda9ec2bbba2ebcba1f6eb9e1ad9ea54bac5e9e6f7e9
  | 7, 0 => 0x352ef43834bd92e332962f0031c32ec3315f0dca2f164a2a2d6782ad2cf45da32c4612372c321ad728a5bcb4257200952563fe192358f6eb22e094e221da3c20202503f9200848ee1fd5f0941f97a2cb1f0415921dbf2e791dba7b791ce606691b9b06e31b96e8611ac1d9641a2ecfee19728323196939d2186b8f5c1844b0bd17941e37168319a4161ad833154fff4914e281d5147387c81435991e14352eb413b478a2131d3b541183fcbc0f52f7e70e82994e0a6e472509d69a71080127790626d89105a02dba058c8cb80545f51c04dec3a60499b2c10430991e0406a80e0320d5bf02ded44202c7e1c601dd076b01c0cf2f010c7f3d00f26ece002f4827
  | 7, 1 => 0x5f10dd595e5337df5e4e7aea5e0ed8325e0c87405db7a25f5d3edab75c7dc4e75c5f40f75c4884d65bcd8fcd5ac80da45a57824c5a24f22f59bf3e13597ff8b9563a363755fdc57d52b235145271400e526f455b50d632f7509f8ca35062e442503ef8504f2308104ef3597f4dabcdca4cfebf194b5b950a4afa316849d837ae49c137dd48a30f48487c560147b0d43a479295b9470ecdb246cd9c504433319843cfd0224317ab4442d860fb40c92568409f8ab44026c4994004728e400015073eca17bc3e22f7d83d4e78a53cc117773c05e1c63bcc4b8e3b8c25f93aef4c653a9cdd1a3889bf72386dc675386a2f35385db809376a4f69375c328c3547cb62
  | 7, 2 => 0x90dec3a2906c6bd99048e8fc902d5b0c8d8425078cac4f718c29f8e18c0b847c8afce0bc89785c7f895dd9a188c8f86087a34c438682d83b85db428985a3bc0f859d96c68547b55084fccbd184689b4d83d13bd983490ab0824f20f6813e6f7280c37e988077f7197e6350fc7dd7bdf57c3a52057ad078527a98c065794a64cd78e4f5a275a3370774c6390c747725a7739f2b3971e7969571e3fb217134998b705ab05b6f36b6b86f1f7e7a6da913f96d7b8cdc6d686cfc6c322cc86afb3f026ad542766a7438dc6986998d6874221a67d3572567108e52668b0c2265c285b86525ac4a6521bac36438425e62740fe8615096cd608a602b603fd0126001d5a7
  | 7, 3 => 0xc0d361dbc09467eac088584ac026c9e4bfb0bb14bf75efa6beb3ccfabe620e8cbd90d5bfbd15572dbbcf9da7bb969c62bb8d2bc0ba11faf3b9e1643bb9c4a930b8b4dfccb6e02c80b682980eb5c668b8b47e39a6b3439a7eb275c1e6b1447d4bb0b06ff8b0316723ae1f5e05ae08364cadf62d26adf473f8adacd301ad7136f2acd99b96ac584a90ab7128a0ab51c995ab4015eaaabb0592aa6b1466a9536d8da8aceb64a7e190d1a7de7870a77db8c7a6ea9da8a5dd0329a3ac4ce7a304b7359eadcef39e626cf09dd97e959cee05e09c9b34849b8b6b209b0132a199e9982299ca9ecb9972845b9839f57d967edfc895feb81b956a5a7b955b050b9492ddb2
  | 7, 4 => 0xec4ae460eb7c0bb4eb406b8feace13c6eaac3b0bea15c0d4e9877a69e90f7b20e8f3ed30e78c552be72b167be59e6d1ae4386609e3c8fa22e3412cc1e2ecd0b8e183f5d5e128ecdfe1175dc0e0cb2df4e08821eae069de67df47c1a2de49087ede199192dd88a1d8dc51bba1dad70576dabcacbbdaaf4034da39b1c2d7c5a81ed71460e3d70ad8e7d68458aed5f72ec6d3ac0cbad35f5289d2c7c583d14ce07acf584eb3ce16f6e3cdc8ba32cda49f1acb78c448caf302b8cad7f953cab9ff7ccaae28b9ca62e07fc9d81675c8f3c315c87c4895c7b1441dc77768a6c6b0bde5c66c1ee5c660988fc5a6a101c3827a75c3753fb4c3101f35c2d474bfc2157f87
  | 7, 5 => 0xffb3f673ff9fd6b2ff37a300ff0a3806fdf4a2a0fd1304b1fcbe9363fc2019cdfc091c04fbadfa39fab21684f80adb2cf79c521ef6c5c63ff604e518f43dcd05f1dccc71f0ef3257ef2e9b0feee8ad45ee9b0dd6ee18b783ed652011ece046c1
  | 8, 0 => 0xf9554771f61649e1ee12c54deab44034bc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959311a7b390600b517319db9a62a89ff75d017f5146d957713ef2c9303e51fe3b3ba45360358f846f26bd9f66242a74e019570811167ebc1d0bc67278
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555555555555aaaaaaaaaaaa0000fc00fc00fc00fc00dddd5555cccc00003333ffff3333ffffffffffff00000000fe22feaafe22feaacccc0000cccc0000
  | 0, 1 => 0xfffffffffc00fc00fcfcfcfcff00ff00ff00ff00fefefefe00000000aaaaaaaa88888888fc00fc00fc00f000aaaaaaaaaaaaaaaafc00fc00f000f000
  | 0, 2 => 0xeeeeaaaaeeeeaaaaff00ff0000000000fcfcfcfcfcfcfcfcaaaaaaaa00000000fc00fc00ffffffffeeeeaaaa00000000fcfcfcfc00000000fc00fc00ff00ff00
  | 0, 3 => 0xaaaaaaaaa8a8a8a85555555500000000eeeeaaaaaaaaaaaaaaaaaaaaffffffff3333ffffffffffff03030303fffffffffe00fe00fe00fe00aaaaaaaa88880000
  | 0, 4 => 0xfe00fe00cc00cc00fc00fc00f800f800fe00fe00fa00fa00111155551111555500ff00ff00ff00ff01010101ffffffffffffffffcccc0000cccc000000000000
  | 0, 5 => 0xccccccccccccccccfe00fe00f000f000ffaaffaaffaaffaa2222aaaa2222aaaaeeeeaaaacccc0000fc00fc0000000000fe00fe00aa00aa00fe00fe0000000000
  | 0, 6 => 0x33333333333333333030fcfc3030fcfcf0f0fcfcf0f0fcfcfcfc0000fcfc0000fcfcfcfcf0f0f0f0ffffaaaaffffaaaa0000ffff0000ffffffff0000ffff0000
  | 0, 7 => 0xffffffffaaaaaaaafcfcfcfcfcfc00003333000033330000fefe0000fefe0000ffffffffffff0000ffff000000000000f0f0f0f0f0f0f0f0cccc3333cccc3333
  | 0, 8 => 0xfefefefef0f0f0f0ff00ff00fffffffffefefefefefefefefcfcfcfcfc00fc000303030303030303ffffccccffffccccfafafafafafafafa0101010101010101
  | 0, 9 => 0x33333333cccccccceeeeeeee00000000fefefefecccccccccccccccc000000000000ffffffff0000ababababababababffff0000fcfc00000000cccc0000cccc
  | 0, 10 => 0xffff0000cccc0000cccc8888cccc88883333cccc3333ccccfcfcfcfcfffffffffcfcfcfcf8f8f8f8fcfc3030fcfc3030eeeeeeeeeeeeeeeeffffffffcccccccc
  | 0, 11 => 0xcfcf0303cfcf03030303ffff0303fffffca8fca8fca8fca8eeee0000eeee0000fcfcfcfcfcf0fcf0aaaaaaaaaa00aa00cccc4444cccc0000ff00fc00ff00fc00
  | 0, 12 => 0xffff00000000ffffff00ff00fc00fc00ff03ff03ff03ff03fefefefefafafafaccccffffccccffffff00ff00ff00000000ff00ff0000000000fc00fc00fc00fc
  | 0, 13 => 0xff00ff00cc000000fffffcfcfffffcfcfcfcfcfccccc0000fcfcfcfcfcfcf0f0fafafafa00000000ffff3333ffff3333fcfcfcfca8a8a8a8fffffffffcfcfcfc
  | 0, 14 => 0x30303030f0f0f0fcccccccc33333333fefefefeaaaaaaaaffff0303ffff0303ff00ff00aa00aa000303030300000000cccccccccccc0000ff00ff00cc00cc00
  | 0, 15 => 0xf0f0f0f0f0f0ffff0000ffff0000cccc0000ffcc0000ffccfcfcfc00fcfcfc00fcfcf0f0fcfcf0f0eeeeeeaaeeeeeeaa0000fcfc0000fcfcfcf8fcf8fcf8fcf8
  | 1, 0 => 0xaaaaaaaaeeeeeeeeffffff0000000000ffff5555ffff0000f0f0f0f0ffffffffffcc0000ffcc0000cccccc88cccccc88ffff0000ffcc0000fefefafafefefafa
  | 1, 1 => 0xcccccc00cccccc00ffffccccffff0000bbbbbbbbbbbbbbbb03030f0f03030f0f3333333333330000fcfcf8f8fcfcf8f8cccc0000ffff0000ffff0033ffff0033
  | 1, 2 => 0x505050505050505ffffaaaa00000000ff00ff00ffccffccaaaaaaaaffffaaaa1111111111111111ccccccffccccccffcccccccccccc8888ff00ff00ff00ffff
  | 1, 3 => 0xf0f0f0f0f0fff0ffccccccccffffffffff00ff00ff55ff553333333300000000ffaaffaa00000000fffc0000fffc0000333333333333ffff5555555555005500
  | 1, 4 => 0xfafafafafffffffffffcfffcfffcfffcf0f5f0f5f0f5f0f50000eeee0000eeeeffffff00ffffff00ffffffff0000ffff0000ffff00000000ffffeeeeffffeeee
  | 1, 5 => 0xffff1111ffff1111f0f0f0f0fcfcfcfcf0f0f0f0fffff0f0fcfcf0f0f0f0f0f0ffccffcc00000000ffffffffff00ff00aaaa0000ffff0000f0f0f0f0f3f3f3f3
  | 1, 6 => 0x5555555544444444aaaaaaaaaaaaffffffffcccccccccccccccccccc88888888ffffffaa00000000ff00ff00ffffff0000ff00ff00ff000033333333ffffffff
  | 1, 7 => 0xf0f0f0f0f5f5f5f5ffff3333ffff0000cc88cc88cc88cc88ffccffccffccffccfcfcfcf0fcfcfcf0aaaaaaaa0000aaaaf0fff0fff0f0f0f00505050500000000
  | 1, 8 => 0xff00ff0033003300aaaaaaaaaaffaaffffff0000ffff33331111ffff1111ffff0055005500550055ccccccccccccffff000000000000ffffaaaaaaaa22222222
  | 1, 9 => 0x3333330033333300cccccccccc00cc00aaaaaaaabbbbbbbbffff0000ffffffff00000000ffff0000ff00ff00ff33ff33fcfcf0f00000000000000000cccccccc
  | 1, 10 => 0xffff0000eeee0000fefef0f0fefef0f0333333ff333333ffeeeeeeeeaaaaaaaaffccff00ffccff003232323232323232ffee0000ffee00000033ffff0033ffff
  | 1, 11 => 0xf0f0f0fff0f0f0fff0f3f0f3f0f3f0f300003333000033330000ffffffffffff0000ffff3333ffff00ff00ff00cc00ccff00ff000000ff00ffffcccc00000000
  | 1, 12 => 0xff00ffffff00ffff000000005555555500ff00ff00aa00aa55555555555500000000000033333333ffffffff33333333ffeeffee00000000cccccccccccccc00
  | 1, 13 => 0xffeeffeeffeeffeeffccffccff00ff00ffffffffffffff00ffaa0000ffaa0000ffffff00ff00ff000000000000ff00fffffafffafffafffaffff0000ff000000
  | 1, 14 => 0xffffaaaaaaaaaaaaffff0000aaaa0000ffffffffffffccccffffffffffffaaaaaaaaffffaaaaffffffffffffeeeeeeeeff33ff33ff33ff33ffffffaaffffffaa
  | 1, 15 => 0x5555000055550033003300330033ffffffccffffffccfffffafafffffafa000000ff000000ffffffffffffccffccfffffffffafafafaffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20504302010330201003
  | 4, 0, 0 => 0x2190009400020500184000517000f400161512004000d1112004001105001440002130009400020512004000d11000b4001000090f400020e00094000d0c09034000205000b400020a000940002080007400020500064
  | 4, 0, 1 => 0x2050903400021909034000d0009224000d11001f400210520094000d0c1700400020809034000205001f4000205001e40002051d0040005001c0f4020500091b5000d00141a4000d11001840002050703400020800144
  | 4, 0, 2 => 0x20817004001300090f400112a00144000500070f4000e00090f400022900094000c2800094000210000940002270009400160c000940002260009400022500094000d111403400020500244000c000923400020514034
  | 4, 0, 3 => 0xd0c00094002d0d0c0040011001423400020517034000205032c4000500140f4000205001c4001900090f4000800090f4000c050009400020d15044000205002c4000d112b004000c1900094000219170040002052b004
  | 4, 0, 4 => 0x161100144000509030f400022e00094
  | 5, 0, 0 => 0x23300092350002192f09315000230080937500020d000936500020d150936500020d3500095000d112f0014500020d1500185000234052f075000d1517000f5000d3300090f500023205000950002082f093150002050009035000215050903500300c2f09235
  | 5, 0, 1 => 0x20d151d005000d0c4100095000d15001c0f500023c052f0950030160c2f095020d1500091b600020d0009405003f02050009500020d3e00095000230190937500023005093d500023c192f095003b3a052f09500020d3938095000215170023500020d1507035
  | 5, 0, 2 => 0x2300514375000216151700500300e2f090f5000216330009500022d0d45005000230051700500020d15001e500150009230f500020d440009500020d1700435000242050009500000205000740002052f0903500300c282f09500020d11170050002052f14315
  | 5, 0, 3 => 0x20d004a09500300d111437500210d15200950030132f090f500020d4500095000249052f095000219342f0950002052f094850030112a2f14500020500090f500020d470009500024615000950030052f070f500020d2f09365000d112f1431500020d15001f5
  | 5, 0, 4 => 0x20800094000234052f145000200094323500300d39094f500020d150903500021100092350016394e0009500300c192f09500161500090f500300d4d4c09500300500090f5000d392f094b5000d0009430f500020d090336500020d3509035000d1100090f5
  | 5, 0, 5 => 0x30192f090f500020d150024500500d110009500020d530009500020d5209375000d0c5100095000d11342f1450002050009375000002190009400020d15140350030082f090f500020d39042f500300c052f095005002050009500023005172f50002330800095
  | 5, 0, 6 => 0xd11001440002581500095000257052f0950030052f140f500300d0c0009500020d3300075000002050014400020d45090350002160009435000230052f1c5000230055609500020d3909555000216110009500020d0c00095000d5400090f50002150517005
  | 5, 0, 7 => 0x16394c0014500020d5d0009500000205090340002084c00095000215000723500302d0d0c2f50030112f14235000d1500070f5000d0c5c2f09500020d5b000950002194100095000205172f00500020d15005a500020d39591e5000205093731500150500090f5
  | 5, 0, 8 => 0xd0c150009500021500096150002054c0009500020d4d00095003016112f145000215000960500020d110007500020d5f0943500020d15002c5000234050937500052f00090f500020500094350002052f095e500020d152b005000211050009500300d0c2f095
  | 5, 0, 9 => 0x205170009500020d15001c50002195100095000230082f075000230052f06500670d392f0950002661500095000265000943500020d6400095000230056309500301639122f500020d330014500026215000950002161500075000230050007500020d0007435
  | 5, 0, 10 => 0x205002009500680d110009500020d69000950030102f090f5000d0c2f000950002300e2f09500300509370f5000d450c00095000d1500140f5003b02050009500020d451700500020d00091a5000230052f0b50002055100095006802050009500052f09310f5
  | 5, 0, 11 => 0xd4500090f500020d6d0009500020d6c00095000215050007500461500090f500300d6b2f1c500026a052f09500020d151703500020d3309035000230190009500020d15032c5003011052f145000230132f095000215001423500300d112f0b50002300800095
  | 5, 0, 12 => 0x300d1100145000d0c3c2f0950002055c2f095000d1509030f5000d0c2f093150002161500145000002051700400023005001450002195c2f09500020d001443500024500092350034052f090f5001639122f00500020d1100145000258342f09500026e0500095
  | 5, 0, 13 => 0x20563093150030052f1c0f500020d1109035000219150009500000500090f400020d000972500300d2f141a500021645000950002052f000750002300a7109500020d54000950002701500095000230082f14500026f1500095000215090323500300d0c09375
  | 5, 0, 14 => 0x300d3976095000215050014500020d5f0009500020d155f095000230052f1f500020d15000b5000230052f1e500020d7500095000d6b4c00095000d0c342f09500021615090350002300509035000274052f09500020d0903435000273150009500020d1500065
  | 5, 0, 15 => 0xd0c00094005030054c09500020d3317005000265150009500023005073750002192f00095000245190009500300d2f09225000d15110014500020d780009500300d112f1f500020d000977500020d15120050002052f073150002082f00095005030084c095
  | 5, 1, 0 => 0x230057109500210d11000950002052f0014500020d5f2f09500023a050009500026a05093750021020500095000205000931500020d522f0950002052f097950002112a000950002450500095
  | 6, 0, 0 => 0x300d0c152f0960002300d7c2f096000230152f0961600020d392f002c600300d6b2f090f600020d7b00093760002300d397a2f6000230052f4c0960050020d15000960002300d4d2f0960002570d392f1460002300d15172f6000230150009236000230152f096060002304109372360002300d112f076
  | 6, 0, 1 => 0x2810d392f09600020d802f0009600020d15000937600020d39143731600023016152f076000230392f1e23600213a0d392f09600020d392f5a3160002300d7f2f0960002392f0009616003046392f090f600026a0d412f09600023046392f1c600020d392f097e600020d392f097d60002300d2f07436
  | 6, 0, 2 => 0x3046392f140f60002300d395a3760002880d392f09600300d392f870f60002300d842f1460086300d392f146000262392f000960002850d392f1e600300d842f1c0f60002306b2f092360002300d332f146000216392f00076000d392f07310f600020d39090337600830d392f090f60002300d3982096
  | 6, 0, 3 => 0x3016392f1c0f600023019512f0960002300d15560960002300d00094360002300d39098b60002392f0723316000002052f0931500020d45342f0960002300d8a2f0960002300d110009600300d3907370f6000230652f0943600020d392f89096000216412f0931600300d7b2f090f60002300d642f096
  | 6, 0, 4 => 0x2303907372360000023005093750000020d15001450002300d418f0960002320d395100600028e0d39000960002307b2f0923600023062397109600023016150009600020d392f001c600023016410937600020d39008d0960002300d2f098c600020d3909374860002300d152f1c60030842f09230f6
  | 6, 0, 5 => 0x2300d692f096000230166b2f0960002570d152f0960050570d394c09600300d450c2f09600300d152f140f6003b0230052f09600023016392f1e6005030394c0923600026a0d392f0760002300d2f091a600023005512f09600023046842f096006a0d3909370f600023090392f09600680230052f096
  | 6, 0, 6 => 0x50300d334c096000216392f073160002300d392f946000230152f14236003b3a62392f09600020d39000993600020d7b172f00600020d1509373160002392f096131600300d3971090f600026a3909372360002300d399209600020d39172f3160068300d112f096000d392f00140f60002300d3991096
  | 6, 0, 7 => 0x20d842f0009600026a0d3900096003046152f090f600020d392f032c600020d15172f00600023095392f09600023039710923600020d332f0009600023070392f146000230390937616003016842f090f60000020d4500095000262392f093160002392f001423600020d394c001460002300d3917376
  | 6, 0, 8 => 0x503016394c09600026e30052f09600000234052f09500023062390937600300d452f090f60002300d398f0760002300d6c2f09600022d0d395100600023015052f07600300d412f1c0f60046392f00090f60002301639073760002420d3917006000230167b2f09600020d39172f03600963016392f096
  | 6, 0, 9 => 0x3b3a392f09236000d7b2f00090f60002300d2f14436000230452f092360030412f09230f600026a1639093760000020d15090350002309d392f0960002300d112f14600020d3900099c60002309b0d412f600020d392f1c31600029a0d152f0960002300d39099960002300d392f98600300d2f09970f6
  | 6, 0, 10 => 0x20d7b4c00096000d392f09030f6000216392f00146000230150500096000d152f00090f6000d392f14310f600020d2f00098c600023046412f09600020d1500094360002320d395c2f600023016152f1460002300d391c37600020d152f095e60002740d2f094360002302f099723600020d151100096
  | 6, 0, 11 => 0xa20d392f09a160002152f00092360002392f142331600020d154c000960002570d390937600300d3914370f60002a00d39000960002300d9f2f09600300d392f5a0f600020d1534093760002300d39122f600420d3900090f60002830d412f09600020d399e0009600027b2f0009236000230163971096
  | 6, 0, 12 => 0x20d842f093160021300d394c0960002423900092360002300d150007600020d392f09a460002a30d150009600000002050009400026f392f000960002392f09032360002300d542f09600020d332f0931600026a0d392f09600020d394c0903600503070394c09600022d0d412f006003b020d398f096
  | 6, 0, 13 => 0x20d4541000960030392f07230f60002300d80172f6000030052f090f50002300d2f09726003b3a16392f0960002300d330937600023016452f0960002a60d1500096003016412f090f60050300d414c0960002303914372360002300da52f0960046392f09310f6000d392f09480f6000270392f00096
  | 6, 0, 14 => 0x20d392f000660002167b2f0009600020d112f0009600023046392f0760002300d152f06600300da72f090f60002300da82f0960002392f09234860002300da72f1c60030463909370f600026a0d41093760002300d156309600020d39170037600026a0d392f1460002300d8409376000230162f09976
  | 6, 0, 15 => 0x30ab0d392f14600300d6b2f4c0960068020d150009600300d842f070f6000216152f00096000216392f143160002300d4171096000d152f09310f600020d151700096000230052f00096000273392f0009600020d7b51000960002830d392f07600aa020d150009600020d2f000943600020d392f09a96
  | 6, 1, 0 => 0x2300d395156600020d392f000b6003b020d15000960002300dad2f09600020d395109036000d392f1ca90f60030392f09610f60002300d7b2f0760002300d152f0b60050300d394c0b600024216390009600020d15510009600300d39172f0f6000216392f090360002300dac2f0960002300d752f096
  | 6, 1, 1 => 0x23039172f236003062392f090f60002af0d392f09600020d150020096000d390009370f6003016392f070f60050300d394c07600022d0d412f3160002300d398f1460002300d6c710960002300dae2f09600023015052f1460002152f09233160002300d397106600023016391437600300d1509370f6
  | 6, 1, 2 => 0x26a0d152f09600023070390937600023045192f09600023900093723600020d390009b0600300d15112f14600303a16392f1460002302d0d4137600020d39122f00600023015093723600026a0d3907376003b3a0d412f0960002300d782f0960002300d2f09776000216392f09486000270392f09316
  | 6, 1, 3 => 0x2302d0d6b2f600020d392f0631600023045052f0960030b2392f090f600026e0d15000960000300d0c2f0950002300d391d2f600210d394c000960002300d397107600020d112f093160002a30d397109600020d3c412f096003b3a0d392f06600300d392f1c0f600023065152f096000230392f09b16
  | 6, 1, 4 => 0x2300d390637600020d39b400096000d15342f090f60002303a052f0960002420d410009600020d4551000960002300d1109376000230392f1c236000216152f0931600020d80172f00600020d412f0903600b3300d392f096000230052f09316000273392f0931600020d2f0943316000230112a2f096
  | 6, 1, 5 => 0x216390009376000215342f09236000d390937310f6003b3a0d392f0760002300d158f09600023046392f0960002300d392fb660002301615093760000020d151700500020d392f0b3160000020d33000950002307339093760002300d15001460002b50d39000960002301639172f600570d392f090f6
  | 6, 1, 6 => 0x20d396309486000d39172f000f60002300d392f87600020dac2f000960002300d842f1c60002300d390b37600300d332f090f600023230052f0960002300d2f09b86000257392f092360030392f14230f600020d155c2f0960002570d394c09600020d412f094860002300d392fb76000215052f00096
  | 6, 1, 7 => 0x230842f092360002bc0d150009600023016392f1c600020d152f000760002300dbb8f09600020d392fba3160002830d392f146000230332f0923600026a0d39093d6000230b92f0961600023909372331600023046392f14600020d392f0018600020d7b2f00076003046392f1c0f60002300d352f096
  | 6, 1, 8 => 0x20d3900bd096003f0230052f09600023034052f09600026a0d390937600020d342f094360002300d3e2f0960002300d7b2f146000d392f89090f600000d1500090f50002420d390007600020d11342f09600300d842f140f6000239172f0023600020d392f0703600020d39174c0060002300d4500096
  | 6, 1, 9 => 0x20d392f074860002300dbf2f096000d392f001c0f6000002150009235020d392f00091b70002be0d392f09600025716392f09600300d0c412f096003016392f140f60050300d394c146000230412f0961600020d15630931600300d152f1c0f600021615342f0960002300d41172f60002300d2f09406
  | 6, 1, 10 => 0x2300d412fc3600021639093731600024230052f09600000230052f07500020d455c2f09600026a0d3914376003046842f090f60002300d39c20960002300d3971096003a0d392f09c1600020d4100093760002300d39c03760002300d15090360002300dbb2f09600020d391d2f0060002740d152f096
  | 6, 1, 11 => 0x2302d0d2f9760002c50d392f0960002300d152f1f600020d392f001e600392f0009230f6000d394c00090f600023016332f0960002300d392f2460002302d0d452f600302d0d412f0f60002300d152f1e600020d392f09c4600020d398f093160030152f09230f6000215052f093160002300d442f096
  | 6, 1, 12 => 0x2300d412f1c60000020d1100095000246392f0009600020d395117006000230150509376000230052f090f60002300d39711460002300d472f09600020d6b2f0009600023062392f06600023046152f09600021639172f006000230c739093760002300d392fc6600023016842f096003070392f090f6
  | 6, 1, 13 => 0x2300d2f4a09600cc0d392f09cb6003095392f090f600025770392f09600000230050009500210d392f20096000230ca392f0960002300dc92f0960000020d000943500020d152f0731600300d399e09c860002394c000923600300d392f940f60002830d152f09600020d39000948600020d395c09376
  | 6, 1, 14 => 0x23062392f076003016152f090f60050300d154c09600020d334c00096003b3a0d392f14600020d390007376003073392f090f60002570d412f09600300d2f09430f600300d392f060f60002300d392fcd60002300d1507376000d842f00090f6000230392f0761600000216150009500300d112f090f6
  | 6, 1, 15 => 0x20d39ce0009600026a0d150937600023033082f0960002302f094323600020d392f090360021020d150009600020d150009316000230392f0623600020d41093731600020d152f097960016392f00090f600500d394c0009600020d451500096000230112f09236000d392f1c310f6003016394e2f096
  | 6, 2, 0 => 0x20d392f09d06000230052f0937600020d152f00146003046412f090f60002300d3909cf600020d392f1e31600020d41172f00600392f0923310f6000216394c0009600021534052f09600300d391c370f600023a0d150009600500230052f09600020d7b2f0014600300d392f0b0f6000d395100090f6
  | 6, 2, 1 => 0x30390937230f600020d397100096000246392f093160002570d392f0b60050300d112f09600020d15000903600020d392f094860002420d39001460002300d532f096000d399e00090f6000230392f0b2360002300d157109600020d392f1403600020d6b2f0931600023951000923600300d0c512f096
  | 6, 2, 2 => 0xd842f09310f60002300d3909d5600020d39d40009600026e0d342f0960002570d392f0760002300d0c2f09600300d542f090f6006a0d392f090f60002300d6b0937600020d392f0024600020d15342f0760002d30d15000960002300d0937d260002320d15000960002d10d392f0960002300d391e376
  | 6, 2, 3 => 0x26a392f09236003b3a0d152f09600020d39090348600020dd65c2f09600020d3907373160002830d390937600020d7b2f09316000230162f0943600023016392f06600020d392f144860002300d392b2f600020d352f093160002300da72f09600023046390937600023016112f09600020d39175c2f6
  | 6, 2, 4 => 0x2300d7b093760000021505000950002300d842f0760002d80d390009600020d2f000997600300da72f1c0f60002d70d392f0960016392f09310f600500d394c0931600020dc92f000960002300d332f0760002300d15093d600300d8409370f600020d452f00096000d412f00090f600000230052f145
  | 6, 2, 5 => 0x2d9392f093160050300d3909b060002300d802f0960030163909370f6000d392f09a90f600020d7b2f090360000300d112f1450002412f000923600020d392f1ca9600020d3c152f09600020d414c0009600023016392f0b60002300d39172f6000216395100096003f020d1500096003046392f070f6
  | 6, 2, 6 => 0x3b0d392f09dc60002420d15000960002300d3951bd60000020d150007500020d152f09036000d395c2f090f6003b3a0d397109600020d392f09db6000230392f09da600020d39000937600022d0d150009600020d152f143160002300dd62f09600300d398f090f6003015052f090f60002420d7b00096
  | 6, 2, 7 => 0x2395c2f0923600300d152f070f600020d392f005a60002300d5b2f09600300dae2f090f60002be0d390937600023a0d39710960002300d15143760002300d152f5a600020d352f094860002300d1517006000230392f146160002420d390903600300dad2f090f60002300d330009600020d397109316
  | 6, 2, 8 => 0xd412f09310f6000230152f07236000230b2392f09600023070392f0b6003b860d392f0960002490d152f0960002300dde2f09600020d152f094860002300d392f1c600020d394e00096000d392f00070f600023062392f14600020d1500090f600020d390009dd600020d39001437600026a16392f096
  | 6, 2, 9 => 0x2570d392f09600020d453c2f0960002300d39e009600023011052f09600023070392f0760002300ddf2f09600020d2f09973160002392f0007236000002052f00095003016392f4c14600020d394c000760002300d5d2f0960002300d397a8f6000230082f4c096000216412f0009600020d452f09316
  | 6, 2, 10 => 0x216395c2f09600300d392f1e0f60002300d392fe460030392f1c230f600300d394c09e360002300d7b172f60002300d093797600e2300d39099c6003b3a0d39093760002412f09233160030e10d392f09600300d1500090f600020d392b2f006000230052f094360002300d450937600300d4109370f6
  | 6, 2, 11 => 0x230392f09e5600020d15342f146
  | 7, 0, 0 => 0x2300d392f8f0973b023a0d392f09702bc830d392f097003046392f090f6023016392f0937702300d3909379c700020d39172f00602300d412f090f70002300d842f09602300d392f001473b020d392f0931702300d392f09e67aa02300d39093770002300d332f096020d39512f09317e202300d3909377
  | 7, 0, 1 => 0xd392f00090f62102300d392f0970230e80d392f09700023016392f14600300d152f090f602e70d392f0931702bc0d392f0009750023070392f0970242300d392f0773b303a0d392f0970230bc0d152f09702300d392f09a170000020d1500095aa02300d392f5a73b02300d390937702300d395109377
  | 7, 0, 2 => 0x2300d152f0009702300d392f1431702300d412f093770002392f000923600020d394c00096020d39632f093170002302d0d412f6000230152f0923602300d392f070f702eb300d392f09702300d7b2f000975002300d412f09702300d392fbd09702300d392f09ea702300d392f09cb70230e90d412f097
  | 7, 0, 3 => 0x3b023062392f097000d392f09310f600023016152f0965002300d392f07702bc0d392f093170002300d2f094360230392f4c0923702300d392f094875002300d392f0b70002300d112f096a3300d392f090f70230d30d392f097300d392f4c090f70242300d390009702303a0d392f14702300d392f09037
  | 7, 0, 4 => 0x300d39512f090f702300d392fce09702300d152f093170002392f09233160230460d392f09700300d3909370f650300d392f4c09702300d45152f097ed02300d392f097aa300d392f090f70230bc0d390937700020d39510009602300d332f4c09702300d392f073770230ec0d392f097000216392f00096
  | 7, 0, 5 => 0x2300d392f710973b0230392f092370242300d392f14700026a0d392f096300d399e2f090f702300d390009377023039512f09237cc300d392f090f7000230390937236023016392f4c097023a0d392f00097026a0d392f093773b300d392f090f702303a0d152f09721020d392f00097020d392f0009317
  | 7, 0, 6 => 0x2300d392f09c87020d392f0931a1702f0300d392f097000216392f0931602309b0d392f09702300d392f09dc70230ef0d392f09702300d392f140f700020d412f0009602300d39d42f09702d30d392f0009702320d392f00097300d392f1c090f7020d392f00090370232300d152f0970230ee0d392f097
  | 7, 0, 7 => 0x3f020d392f000973b023016392f0970230570d392f09702300d412f4c097023046392f090f70230f10d392f09700020d395c2f09602301639512f0973f02300d152f09702300d15342f0970286300d392f0970002300d398f09600023015052f09602300d392f093d702d8300d392f097000230163909376
  | 7, 0, 8 => 0x2320d392f0931702300d39172f00702300d392ff309702420d392f0009700020d392f0007602303a0d39093775002300d392f1470242300d152f097022d0d392f000970002300d152f07602300d39093731702302d0d152f09702a3300d412f097f202300d392f097a202300d392f097023a0d392f09317
  | 7, 0, 9 => 0x2a3300d392f07702300d392f4c0770002300d15000960002300d4109376020d392f093148700300d392f1c0f60232300d3909377aa02300d412f097020d392f00090f730bc0d392f090f702300d394e2f09702300d152f090f702300d392f09dd700020d412f0931602300d392f14377f402300d392f097
  | 7, 0, 10 => 0x2420d392f0931702300d394c0009700020d392f073160002830d392f0965002300d152f0973f02300d3909377022d0d392f093173b02300d392f06700023046392f096f502300d392f0970002300d6b2f096300d392f00090f73f020d392f093170002300d392f1e60030392f09230f63b02300d412f097
  | 7, 0, 11 => 0x3b02300d392f0773b02a30d392f097003016392f090f60050300d394c096020d392f09310f70242300d3909377020d392f00093770002300d39073760002300d7b2f09602300d152f0937702302d0d3909377aa02300d392f07700300d842f090f650020d392f000970230392f00092370230f60d392f097
  | 7, 0, 12 => 0x2300d3951000970002300d3971096303a0d392f090f7300d392f090fcb700020d392f00146023016392f00097300d392f09310f70002300d152f1460232300d39512f7028e300d392f09702300d392f5609702300d392f8d09702f7300d392f09700026a0d390937602a3300d398f09702300d3909370f7
  | 7, 0, 13 => 0x3b3a0d392f0960230ab0d392f0970230f10d39093770002300d452f09600300d412f090f65002300d390937702300d392f4c147020d392f093731732300d392f090f70230bc0d412f09702300d3909373d702300d392f09937a2020d392f0931702303a392f0923750020d392f093170230392f0923317
  | 7, 0, 14 => 0x23016392f0931702300d392f099c702300d412f0009702300d39172f09700020d7b2f00096000230412f09236e202300d392f09702302d0d39512f7023230392f09237020d392ff3093170002300d2f09976f802300d392f097020d39515c2f097026a300d392f09702a3300d392f14702300d392f09c17
  | 7, 0, 15 => 0x2300d391437602300d392f2009730460d392f090f7302d0d392f090f702cc300d392f0970230bc0d392f07702300d152f0943702300d392f09c37aa02300d392f1470002420d390009602300d15112f09700020d392f0903602303a16392f0973f300d392f090f700020d152f0009600020d392f14316
  | 7, 1, 0 => 0x2300d392f1c0f7020d392f4c0009702300d392f09e3700023016412f09602300d392f1c09702300d152f4c097f902300d412f09700020d392f0948602a0300d392f09702323016392f0973b02300d392f14702300d395c2f09742300d392f090f702300d399e2f09700300d392f070f63f0230392f09237
  | 7, 1, 1 => 0x2300d39632f09700020d152f0931602303a0d412f09702300d392f09fb702300d412f093170230392f09230f7fa02300d392f09702300d45412f0970230a60d152f09702300d392f000770230e70d392f09702a30d392f00097024230392f0923702a3300d152f097000230392f0723600000230052f095
  | 7, 1, 2 => 0x50300d392f090f702423016392f09702300d15512f09700020d39000937600023016392f07602300d842f090f7020d39172f000976802300d152f0970002300d1509376aa020d392f00097000230392f09616aa02300d152f097300d392f090fc870002300d39172f602fc300d412f0973f023016392f097
  | 7, 1, 3 => 0x2fd300d392f0975002570d392f09702300d392f0731702a30d392f093170230830d392f097020d392f0020097500230392f09237023016392f090f75002300d394c097020d392f4c09317300d392f09370f73b020d392f0009702300d398d09377020d39512f000970296300d392f0973b02300d152f097
  | 7, 1, 4 => 0x2300d45512f097026a300d3909377aa020d392f093170002570d392f09600300d392f140f6026e300d152f09700020d15342f0960230bc0d392f14702a3300d39093773b02300d39710970230392f093723702300d392f09b0702300d394c0937702303a0d392f0770002300d392f1c602300d392f09fe7
  | 7, 1, 5 => 0x2b5300d392f097000230392f1423650023016392f09702300d392f09ff700020d39093731602300d392fb40973f023073392f0970242300d412f097
  | 8, 0, 0 => 0x2300d392f4c09700020d392f000960002300d152f0960002300d392f14602300d392f093775002300d392f09702300d392f090f70242300d392f0970002300d392f07602302d0d392f0973f02300d392f0970002300d412f0960232300d392f09702303a0d392f09702300d392f0931700023016392f096
  | 8, 0, 1 => 0x2300d392f00097000230392f0923600300d392f090f60230bc0d392f0973b02300d392f09702300d39512f0970002300d3909376aa02300d392f09700020d392f0931602a3300d392f097
  | 9, 0, 0 => 0x2300d392f096
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xeb5ef732949a62214a108cd6b00000000000f0007fe00ffffff018c00000e31ef7fe73fffffffffff018c00000000000fc637ffdd1ce108018c00000
  | 0, 1 => 0xfe73fffff000000f0707fefee00e00fe007ff001fe1fe018c0000014a1080108618cc000000f0007e00014a108cd6b659dd000000f0007e000
  | 0, 2 => 0x1ce108cdef659dde00e000000000001fe1fef1fc7fefe14a108010800000000000fe73fffff1ce108018c000001fe1fe018c00000000000fe007ff00
  | 0, 3 => 0x14a108c168658dceb5ef70084000001ce108cdef659dd14a108ff7bfffffe31ef7fe73fffffe01e01fe73fffff000000fc007ff0014a108010800000
  | 0, 4 => 0x79e00000000f0007f800000000fc007f900e31ef732109a6221ff1ff01ff800ffe01e01fe73fffffffffff018c000001ce108018c00000
  | 0, 5 => 0x1ce1ce018c79eee000000f0007e000f4af08ff6b7ffdd000000cc63659dd1ce108018c00000000000000000000000000cc0065900000000000000000
  | 0, 6 => 0xe31e31fe73861110300f6f0707fefe1f01f6f1f07fefe1fe108f1fc000001fe1fef1fc7e0f0fff108ffffe59dd000ef700007fffffff108ffff80000
  | 0, 7 => 0xffffffcdef659dd1fe1fef1fc00000e31000fe73800001fe108fdff00000ffffffffff80000fff108018c000001f01f0f1f07e0f01cef39018c06111
  | 0, 8 => 0x1fe1fef1fc7e0f0e00e00fe73fffff1fe1fefdff7ffff1fe1fef18c7fe00e01e010e0380101fff1cefffff9eee1fa1f8fdfb7f9fde01e01020080000
  | 0, 9 => 0xe31e31000079eee1ce1ce018c000001fe1fe018c79eee1ce1ce018c00000000ef7fe7380000f4bf09cf6be59ddfff108f1fc000000000c6000079eee
  | 0, 10 => 0xfff108018c000001ce108018c618cce310c6fe73f9eee1fe1fefffffffff1fe1fef1fc7f8fc1fe138f1fc060101ce1cecdef7dfffffffff018c79eee
  | 0, 11 => 0xfcff090f8f80101e01ef70e03fffff14a108f1687fedc1ce108cdef000001fe1fef1fc7fef014a108cd08659001ce1ce018c00000e00000fe007fe00
  | 0, 12 => 0xfff108018c7ffffe00e00f0007fe00e01e01fe03fff011fe1fefdff7f9fd1cefff018c7ffffe00e00fe00000001ff1ff018c000001fe1fe01fc000fe
  | 0, 13 => 0xe00e00000000000fff1feffffffefe1fe1fe018c000001fe1fef1fc7e0f01fa1f8018800000ffff39ffff861111fe1fec1ec658dcfffffff1fc7fefe
  | 0, 14 => 0xe01e010e0381f0f1ce1ceffff861111fe1fecdef659ddffff09ffff80101e00e00cc0065900e01e010000000001ce1ce018c00000e00e00000079e00
  | 0, 15 => 0x1f01f0f1f07ffff000ef7000079eee000ec600007ffee1fe108f1fc7fe001fe1f8f1fc7e0f01ce108cdef7dfdd0000f600007fefe1fa1f8f1f87fefc
  | 1, 0 => 0x14a108cd6b7dfffffff08018c00000ffffffffff800001f01f0fff3ffffffce108ff8c000001ce108018c79eccfff108ff8c000001fe1f8fdff7f9fd
  | 1, 1 => 0x1ce108018c79e00fff1ceffff80000f7bf39ff7be79dde01e070e0381f0fe31e31fe73800001fe1f8f1fc7f8fc1ce108ffff80000fff139ffff80011
  | 1, 2 => 0xe05e07020480602fff108018c00000e00e00fe007ffee14a108ff7be59dde31e313210820001ce1ff018c79eff1ce1ce018c618cce00e00fe007ffff
  | 1, 3 => 0x1f01f0f1f3fe0ff1ce1cefffffffffe00e00fe10fff22e31e31000000000f4af08010800000ffe108fffc00000e31e31fe73fffffeb5ef732841a600
  | 1, 4 => 0x1fa1f8fffbfffffffeffefffc7fffe1f51f7f1f4fe0f20000c600007dfffffff08fffffff00ffffff018c7ffff000ef7000000000fff1cefffffdfff
  | 1, 5 => 0xffff39ffff820001f01f0f1f07fefe1f01f0fff3fe0f01fe1f8f1fc7e0f0fcefce018c00000ffffffff8c7ff0014a108ff7b800001f01f0fff3fe1f1
  | 1, 6 => 0xeb5ef700841862214a108cd6b7fffffff1ce018c79eee1ce1ce018c618ccffff08018c00000e00e00fe73fff001ff1ff01ff80000e31e31fe73fffff
  | 1, 7 => 0x1f01f0f3f0fe6f2ffff39ffff8000014a108010879eccfcefceff8c7ffee1fe1f8f1fc7fef014a1080108659dd1ff1fff1fc7e0f0e05e07000400000
  | 1, 8 => 0xe00e00fe000610014a108cd7be59fffff108ffff86111e31ef73210fffff0b50f70094800221ce1ce018c7ffff00000000007ffff14a108cd6b04111
  | 1, 9 => 0xe31e00fe73861001ce1ce018c79e0014a108ff7be79ddfff108fffffffff000000fe7380000e00e00fe73fff111fe1f8018c00000000000000079eee
  | 1, 10 => 0xfff108cdef000001fe1f8fdff7e0f0e31ef7fe73861ff1ce1cecdef659ddfcef08ff8c7ff00030030fc7306111fce108ffef00000031ef70073fffff
  | 1, 11 => 0x1f01f7f1f07e0ff1f11f1f1f3fe0f1000e31000006111000ef7fe73fffff000ef7fe73fffff1ff1ff018c000eee00e0000007ff00fff1ce018c00000
  | 1, 12 => 0xe00ef7fe007ffff00000032109a6221ff1ff01ef000ddeb5ef7329480000000000fe7386111ffffffffff86111fcefce018c000001ce1ce018c79e00
  | 1, 13 => 0xfcefceffef7fffffcefceff8c7ff00fffffffffffff00f4a108ff6b00000ffff08ff8c7ff000000000073800ffffaff8fffb7fffdfff108ff8c00000
  | 1, 14 => 0xfff108cdef659ddfff108cdef00000fffffffffff9eeeffffffffffe59dd14afffcd6b7ffffffffffcdef7dfffe31e31fe73fff11ffff08fffffffdd
  | 1, 15 => 0xef700001a622031031007380011ffffcefffffffeefff1f8ffffff9fd0000f70000000ffffffffff8c7ffeefffffffdff7f9fdffffffffef7ffdd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xca4ca432949a62235b35bcd6b659dddacca4f6007fe00dacca477bdbae66a73fffa84257599ffffffa84257599fffffffe427ff9958c00057bda8a66
  | 0, 1 => 0x57bda8a66dacca4f7bdffe66facea4fe007ff00ffffffa8425759935b35bcd6b659dddacca4f6007fe0035b35bcd6b659dddacca4f0007f400
  | 0, 2 => 0x7df35bdfffedbfffacea4a80057500dfcdfef7fdffefe35b35b884245199dacca4f7bdffe667df35b884245199dfcdfea04057498dacca4f6007fe00
  | 0, 3 => 0x35b35bcd6b659ddca4ca42000124007df35bcd6b659dd35b35bdfffedbffa73ffffffffffff2032015fbfa8b67facea4fe007ff0035b35bcd6b659dd
  | 0, 4 => 0xfacea4fe007ff00dacca4f4007fc00facea4fc007fd00820ca420001240005315b01ff800ff00000057bda8a66fffffffffffffff58c000000000000
  | 0, 5 => 0x58c5ce57bdf9eeefacea4f8007f500ffffffff6b7ffdd25335b8842451997df35bdfffedbffdacca4a00057400facea4ec0077d00facea4a80057500
  | 0, 6 => 0xa73a31a84206111870dfea040574989f0dfef1f07f4f8dfc000f7fda8a66dfcdfef1f07f4f8fff35bffffedbff000fff000057599fff000ffffa8a66
  | 0, 7 => 0xffffffed6b77ddddfcdfef7fdffefea73000a84200000fff000ffffa8a66ffffffffffffffffff000a842000009f09f0f1f07e0f058ca3157bdaeb77
  | 0, 8 => 0xfffffff9f27f5f9facea4ffbdfff66fffffffffffffffdfcdfef6407fe98203201080200101fff5cefffff9eeebfbbfbfdfb7f9fd000000000000000
  | 0, 9 => 0xa73a31ffffaeb777df7df884255599fffffffffffffff58c5ce000051488000fff57bdfffff35b35bcd6b659ddfff000ffffa8a660005ce000051488
  | 0, 10 => 0xfff000ffffa8a6658c14a57bde9aeea735cea84251488dfcdfef7fdffefedfcdfef5f97fcfcdfc830f7fdaea767df7dfdffffdffffffffffffffffff
  | 0, 11 => 0x78f2015fbfa8b67203fff080257599dfcdfef7697fedc7df000dfffa8a66dfcdfef7f07fef835b35bcc426599958c48457bdb8e66facca4fe007fe00
  | 0, 12 => 0xfff000a84200000facea4fe007ff00fafea5fe027ff01fffffffdfb7fdfd58cfff57bdffffffacea4fe007ff0005315b00420009905015a01fd800fe
  | 0, 13 => 0xfacea4fe007ff00fffdfeffffffefedfcdfef7fdffefedfcdfef7fdffefebfbbfba84257199fffa31ffffaeb77dfcdfee56977cdcfffffffffffffff
  | 0, 14 => 0x2032010e0f80b0758c5ce000051488ffffffed6b77dddfff201ffffa8b67facea4ec0077d0020320108020010158c5ce57bdf9eeefacea4fe007ff00
  | 0, 15 => 0x9f09f0f1f07e0f0000fff000057599000fee000057588dfcca4f7fdffe66dfc9f0f7fdfeaf67df7dfdffffdfff000dfe000057498dfcdfef7f97fefc
  | 1, 0 => 0x35b35bdfffedbfffffea4a84257500fffca4ffffbae669f09f0f7fdfeaf6fac000ffbda8a6658c5ce57bdf9eeefff000ffffa8a66fffbfbffffffbff
  | 1, 1 => 0x58c48457bdf9e66fff5cefffff9eeeb7bb7bed6b679dd20360f080201509a73a31a84206111dfc9faf7fdffafe58c00057bda8a66fff011ffffa8a77
  | 1, 2 => 0x404404020480602fff35ba84245199facea4ffbdfff6635b35bdfffedbff82082020000200058c5df57bdf9eff58c5ce57bdf9eeefacea4fe007ff00
  | 1, 3 => 0x9f09f0f1fdfe0f658c5ce57bdf9eeefacea4fe94fff22a73a31a84206111ffffffa84257599ffc000fffda8a66a73a31a84206111ca4ca432001a600
  | 1, 4 => 0xbfbbfbffffffbffffcffefffdffffe9f09f0f1f4fe0f20007df000055599fffea4fffffff66ffffffa84257599000fff000057599fff7dffffffdfff
  | 1, 5 => 0xfff820ffffaaa669f09f0f7fdfeaf69f09f0f7fdfeaf6dfc9f0f1f07e0f0facfeea80057588fffffffe427ff9935b000dfffa8a669f09f0f1f07e0f0
  | 1, 6 => 0xca4ca432949a62235b35bcd6b659ddfff5cefffff9eee58c5ce452971cccffffffa84257599facea4ffbdfff6605315b01ff800ffa73a31ffffaeb77
  | 1, 7 => 0x9f09f0f3f4fe2f2fffa31ffffaeb7758c5ce572979eccfacfeeffbdfffeedfcdf4f7fdffef635b35b8842451999f39fbf1f27e0f9404404000000400
  | 1, 8 => 0xfacea4a8005750035b35bcdffe59fffff000ffffa8a66820fff20005759900000000948002258c5ce57bdf9eee00000000000000035b35b884245199
  | 1, 9 => 0xa73a20a8420610058c5ce560079e8835b35bcd6b659ddfff000ffffa8a6600000057bda8a66facea4fe007ff00dfc9f0a0405609000000057bda8a66
  | 1, 10 => 0xfff000ffffa8a66fff9f0fffffeaf6a73b7ba842061997df7dfcd6b75dddfacea4ffbdfff66a73a31a84206111fff000ffffa8a66053fff004257599
  | 1, 11 => 0x9f09fbf1f07e0f99f39f1f1f27e0f1000a31000006111000fff57bdfffff000fff00005759905315b01ff800fffacea4a80057500fff5cea84251488
  | 1, 12 => 0xfacffffe007ff9900000012948822205315b016b000ddca4ca432949a622000000000000000ffffffa84257599ffffffa8425759958c5ce57bdf9eee
  | 1, 13 => 0xffffffffffffffffacfeefe007ff88ffffffffffffffffff000ff6b28a44fffea4fe427ff0000000001bd80066fffffffffb7fffdfff000fe4228a00
  | 1, 14 => 0xfff35bed6b659ddfff000ed6b20844ffffffffffffffffffffffffffffff35bfffcd6b77dddffffffffffffffffffeb5fe427ff11fffffffffffffff
  | 1, 15 => 0xca4000012400053011004200011ffffeefffffffeefffbfbffffffbff00015b000000099ffffffffffffffffffffffdfb7fdfdffffffff6b7ffdd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 256 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 256 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 256 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 256 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 3 => 1
  | 4 => 47
  | 5 => 152
  | 6 => 603
  | 7 => 424
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x47c5087d
  | 4, 0 => 0xfba83974fb0b6488f0ba293fe8316310e14b17c3df7fd9d9dc0ffcaad3c7836dd2866fd9d1bec161cd5f03fdcd1f3271c8353490c6e05c15c59ebdccb9fb7ee4b63586c5b34230f4a7481f4ba3c0a6859f438bb09cf6e402937071b38c7017048c382e9a87e136078333a661779893955b8d082d5b17a3815708e65d56208cf852661a4a4faf7ae94cb7ab144ae4321148dc8d7943a56144395425fb385781532fd7e6742fc505422faa247927093fd51d9e3ceb161c54b20e98eea7
  | 5, 0 => 0x6d964dee6a0ed51368747fba63af7740632889c66282f97f6223f2a9615d4bdc5ded6ead57d2b76057c04a0256a159ab5463e1dc54260e8a539c336452a20cfb4d6f0eb94a12a69348dc8d7948bdce18477c2fcf439945a33ae0118e38ca0f973812f8c837b398f1362ecc0532fde4632f59b8e12ea3a38e2e78d44e2d7d42ce2ca3e5562925914e25e1865725adbb6d23d796f22120fdb31ed456051d71b0051b6986541af09210198cf8ec1938871d181c2e60180c261f154de3b6150071c114c506fe11862e7c0fbaa43d0e82994e0e4d89070e15a09d0da87d780d6ea6780cd055600ccc6db609bea80a06794d6f05c19cb50511186404be3f4504b49217
  | 5, 1 => 0xcac61ca2cab9ff7cca007ee4c8d8f229c8a1a481c8353490c5457b0dc0b47ff4bbf1be57ba34f356ba08bba3b2375011b1a27745b0b8bcfdafb7805aaf7a596baf202d37ad38d827ab782fd5ab428ebeaa54a8d4a8e6b1d8a525e5aea387ff15a26924fea21d681d9ff580229ea4ceed9b0eaf729b0894669a9b4d0399a9e0e198c1c8e697cc2cd4955967e79392719c9353879e93050fd292c53e4692c4da8890bd7429907660aa8ff8a8138b44c9a188a1672b87d4d0db8659b74285edc076837797be836f84e0818d0225802fa6e17fa18ab97de53ac67d85ab777c2ec70c7ad9870278e83cc9753de212749c77e773cace577393ff7d6ff667f36e12ca46
  | 5, 2 => 0xfe360704fde00c4dfc9d086efc0015e0f8b5656ff89b1a89f5448bc4f43b5866eb582013e8982809e5924c00e34448c0de800ff6dd98f348dcf51584d8e65860d8e0a019d87a1049d2866fd9d1e83831d18cececd00906cacfb05d2cce951d17
  | 6, 0 => 0x185ae1601783d36c17544cab1736d9ea16b79c5415f6043515e9c5231530f9a114f3930214550ac9138d7ee11330d05112063066112bfec510ee966510943a76108c4f22102dc1210fd3d8060fd008470f39231c0e82994e0d2bdea70d223ba40d0433950cc1278b0c76b2fc0c5be1980bc672780bc0d8f60a7ed92e0a5a9dcf0a0aa76c09b242de0971eb59090ca4c6090119c6088ac142085a0141083729450816162107fe25ca07cb327907456c5a0700674a06e845d50573298d0567fa51055509c1054cf6e30514ad1204ad5dac0430991e041ef0a7041184b103d65aae0320d5bf02cdd66e027b432e01fbc14a012334d300339b29001492510012918d
  | 6, 1 => 0x359964b335823129341736583414c214340c055d3408359e33e111003376f89932c3ca6c32008a2931aadc23317efabd315af5bb30699ebf3022c3092ff9064d2f2fa5122ea62dfa2d7eac952d2000c12cfd4cb22cf97cf32c96e9f42c321ad72bd8dc532baf016a2b7d99b12a2da84129b4f41328ea4da22851cd5a280cfe8c27f4fe5b27c76a4527bf8f03270357b126f8336326caaf1426bd9f66269ebefc2640d4382608ac4425a9ac90256571182500a7c2246ee1062452d88a244697012443e0cd23d557bf239f789821e938f621d6d25821d2f2251f118f3c1e44f6091e38ef461dc63eb81cd7010f1bdc203c1a6c2b541a4bcaee199e25b219868345
  | 6, 2 => 0x516b9576508e320c5051ca7b4f99b7914ef4c8634ecd1a174e1897b44ded216a4ca38ea54c120f084bddf0e74bd0a86c4b7565ca4b3d1b334b3259c04b3060ba4ad4adef4ab6642c4a90d1de4a6e254a4a12a6934978a4044938d51948555c4047d9c6044793bab4476ee9434722ed1046fbf37746de68bf4679461e461b7ae345aec9ad457b42064559780a4421a80f43cd23d843b78a88433fa33f4291f1f7422a1c6e41f3bc06418904ea417ae7e73f6b1e0d3f610f843e74ebec3e51fe3b3e483d793d9ce9473d3e0b653d393a193cc603293bdd8ef93aefc9ab3a3b06ec386a2f35384e102a381d549c371fff313660257f363e5dbd35a3e315359c73c8
  | 6, 3 => 0x6efd33116edad0f46d3592166d1639fd6d074e006c11f35b6bfb202b6ad125e16acefa126a6290656a4a0e8869904ec9692e0aea68fa1d18689eda76687f9415687c5bf36805512f6750c41e66c86788666f045766145154659b8bf765033ab064a334d6644adac262d8cb5d62b51302628562b1624689f46180d103611b224a60f6988460804f1e603861625fae7b465f253bff5ed5eecf5d3edab75cbdcf425cb20cc55c0011e45ac80da45abe121c5a4c1c6059f16d3b59c88521599eef0258ac9326580f57e7578f1a45578136a3564af79455a8a4e4559d70d8557784d6556a4e0b552363f25463e1dc53ddd8b0534d11de5325006e52d59a1351e678cd
  | 6, 4 => 0x85b8fe5a857573518519a7da84b611ad84689b4d845a15cb8449668e8446c8f883b6318783a07057839879038352eaf482e10d77823e560d81f6d6eb816954e980f5fc9980d9ec6780383f3b801379078001c55c7ffa371f7fbd7e507f5b88137eeba6f57eaa45af7e7a7a717e6b005c7e00b2787ddd87e37da35fb77d249d9d7ccfd06b7ca4babe7c810c2f7be0cf6b7bb3936c7ad078527acc2fde7a92d7727a2269da79e743ee793f4342792986907895560c787f67e7772d50a87721fdc77702de8176f1f9cd7603a2dd74f0395774c6390c73e9d9db73bfe0867319db9a72d87a3472d4aa757205e8c471b8b9ee7008d5c36ff14a9a6ff02cf26fbdb6f0
  | 6, 5 => 0xa28fa6e1a269bed8a22d274ca1de175ca106981fa10656559ff203389fd554459fcf7f6e9f67cab99f4e632f9e209c369db572879cce04139b52b258998f80269987677898bcf189987734009859555f97cd170c978e44069780c8e896a1f9f095c9546a9555a6129516b0fa940c5cc693f5e44793bc7377934f2dc49311a7b392ca3ece92bbc7dd928f27af92421dda91fdb4dd912ad3b690c7ef4390600b519048e8fc8f85ef7b8f4c187b8f3773a08ce72b9c8cb996418b566f888b34a47b8aeb86e28aa731ae8a41daa189ae4d6889a3748f8997153a8977e0588888a2cb8884d30c880549f087ecddcd87aa30ae87a34c4387011345867ddada85d89da1
  | 6, 6 => 0xb87e0ee6b8448a1db80c3e08b7beecdcb7a8ead6b749d50ab7012f7eb6f1867ab657fe70b635e234b5a0a8acb533f09fb5001c9ab4db5666b4c9a2bbb47e39a6b2a00218b25b0c10b23f27e3b2003480b15ac357b14211ecb1372ae4b135d172b116ee2fb102daefb0a1a0eeb03b1c5fafedb434afeac0daafc35721af7dbb94af5ab4d1af272989af1ec88daf1527bdaeb1faadae7a07f8adf163efadc821e2ad818e10acfc8439ac49e0c9ab51c995aade6832aab60831aa407691a7f1edd0a7bef85aa78b2d70a76b4f4da7097df3a6d1c606a6768364a5b508f5a51173f3a4261bcba3c7f93da3a74f86a3622b25a314670ba2dcea33a2dae39ea298a4bd
  | 6, 7 => 0xd875daffd82f9641d67f91f3d603808dd5881eb6d4f7e8b3d47f7efed3b5e8ebd39223e2d27d8efbd27d4fe6d23889ebd1793065d0c799fdcf6ae6fbcf4c80bccf171212cedbfaf3cca73040cabed48aca9b7291ca011952c9ccce99c973a685c949a14ac8d43a25c7e9128dc6568818c607f014c572457ac4bc64c2c42a308fc34e45f3c3381743c2ab7df3c264e371c23ae89fc1fd94bec1f7f2dcc1d5e375c1a3601cc17021f1c12c5329c08e90c9bff09f28bf16cf1fbe69df7cbe5b7144bd4686eebd1b77e4bccd274fbcbd8391bcaf6157bc96d025bc81ee9dbc6660adbbdf9a99badd78a4baa42b16baa07b00b9e1643bb9d5a6ccb9910af4b8888053
  | 6, 8 => 0xf3234ea3f2e9c386f2215d5ff20e644df19bf47ef0a1ba83efa703a7ef12d323ef0d7a60ee12c54deddecab8edd2f3c1ed0c677cecfed277ec3795ebebdefaa8ebc90cddeba13c71eb6db66ee97da2c7e94e5ccee9332e28e86f5101e83e85a5e807bb1ee7fcd382e7cfa203e74e08bce60e10cce5fdaed1e58ce943e5877c0ee57ab028e542f83be511e604e4b59193e4606b82e45b8031e40164ace3e26edde3dd051ce191dad0e17ef874e07a9a3edfb141e9df23cf1cdeff5821deec2f4ade6e0245de262b8eddf14ec9dd580b4fdcf0f9e1dc91ce6bdc51bba1dc0b2512dba9e947da984719da6b12d3d9b02963d99dbc05d98bc8e9d912a137d91128d3
  | 6, 9 => 0xfed07470fe8b36cdfe0c390ffd774b2efcfe3153fcae0856fc02cecffbf9200cfbd2d61afb7bd62efaf320d2fad792e2f972afdbf85d53ddf7c1bbc5f79c521ef710fef4f6bfd03bf6b5bc52f61649e1f6045146f602324cf5ece40cf59f4fabf5977fd2f378519af36d449c
  | 7, 0 => 0x212bd53220c3fe2c20bd10b41ede1f2a1eb9c8591eb180c41e586d1a1d4bffee1d0c61251c91f0b51c7f660e1c1d526b1c1160c61b9118e71ae554351a4bcaee19e4b47719b15e68196926bf18b98c20189246be18572f9f17c2485d16ed45d5167ebc1d1599e57a14c25be7147be17a14445611141f8fdd140ddc3213ec0a3311f546a611c9fc59106602d20f741bf20ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d83c2d00d359d660cc8f8e50c11c00d0b8bbf6b0b5e54bb0ae68dfb0aab76dc0a5133e10a4a180909c8d28f093db6800820a78307852a5a07540f0806d33f740346c6ec02f5fddb02b75e6a01b8a8df012250d300339b29
  | 7, 1 => 0x465969df463c5e0645900db24541e848452de031452bb7f644aae8624488eff642ea7fa942b7c1be417604ab4125de8a40971809408d44064038e347403004733fd89f2f3f1911403ecbcf6f3e7442283d7b1e3a3cedab6d3c5cd0913b9517d93b06123038d4e1af37ff7819366d394b35db239334d1c21a33ac494933513a60333c7658331f83ef327eb8fa322f8ea531c1895d30bf5dbd30b17a1b30a9414830472c37301873802fd10e1f2f1086872eb1aa0b2e7627092db401b12c9d909e2aa9504829bc3f2e28f2496d28b52a302818739c27c93ad126c74c06261b7d86258e4d122521fe0624f1d90e241a19e722af2a83224f4f8221f40ce0212e1271
  | 7, 2 => 0x6f014b916ef5db166ee55b736e85fdac6e7107e06e0cb12c6ccb22516c96dad26c3774eb6bee9c076b5b14ca6b2bced16a8b03dc6a75398c69da458569904ec9690b0d39687c5bf367dd5901679e3ab8674696596722ad006689a5d16671e414664a2e4d6640f86d6608c413655e0be164bb1a6863ff7f4762a89ff7625e958d61c88a1060c081b76013f4555e4f53365cfc81f05b1760205a910ab558bcfd2356d55ab6563d6c9d560409b2555e780a54bb116251529dc4512e3a1050c1bb7d50637a814f85907a4f1c75a54e793bc74def43ed4cae6cf64c8d80f44c50a0f34b8b4c2a4b550f714b0d465448be36e947e5621746e757da46d957714691d9b8
  | 7, 3 => 0x9b63f5489b4c7f429b0e758499d4553f9982f7c798548a8b985000ef96f519d9966e67f0956af0e495546bd0950e425494ea215094dbd1b492a935379244de839242763791ffdd07909436918f0950aa8ee1a5988ed4acb68cea63e38b9a7c8c8b3625d88b1d15ca8ac1d328893a84f28828e6b7873e627287263362868acfaf868841c1861a5c8185fc62aa85b3ccb1857f37778436264384013fe783b31a7d831991368169110281555e538128f3f37f2d59fd7dd6920f7db3707d7db0481d7b901b097b7c8fb07b592f407b4d097e79ff8fe979fc07f678ba6f2e77b25d087774f1d577505f96773a3b4c76abcfae7670aa4e7500c0a673125d127278be20
  | 7, 4 => 0xc90dcec6c82a4e78c7abb727c5f4e2d0c5ca4838c58557c3c5825014c3d12e09c18ac36bc182a07dc169a7a0c08ae272bff74d00bf4aad54bebd2cbbbe769f18bdb86e86bb9f4a6ebae239e0bab4727aba2b822db97ac3e0b96d0978b90cbe98b8b93da7b7f96484b7794bf6b1838f47b158ad0fb14a7c74b116ee2fb084e60eb049ceefaef48215ae745bf7ac840cc0ab768fc9aa2f3f5da9d2705ea99d0106a8fc3611a888922ba83403ada6bea662a64e8b36a6304a8da5ef21d7a5bb71b5a57cea9ba50f6f2da467d71ea45e67e1a3bebdf8a14d2a6ca0cd3e61a039bc45a022680c9f52e13b9deb9d439de491ff9c26fc249c0a3ca09bea8a5f9bca8518
  | 7, 5 => 0xe6c17bf1e680a6d9e6527f1ce64eaf5de50d18f3e4d4507ee45de151e382daabe2a22ed1e2a072a0e23f800ce1f09bdde1edd638e157c57de0404e8fdf3e7096dee0faf3ddda770fddc41370ddb2f137dd93ff54dd44ebefdc742200dc06615adb7c6105db2c04c2dae1e332dada05f9dab6ff36da5e734eda53784bda067d68d8286997d80e38fad7c3a15ed7bf7eb3d77ae2dbd6a4388cd696775cd6363344d5e9694bd4d1d63dd41a74ead358ca24d2b37aa2d271ba71d175aa0ed111535ad0bc3a17d0926277d05c4bd1d0145ca1cff609b7cefd33afcdef810bcd52d7cdcd1a8d36ca94fea2ca32ce43ca146f43c9b1feafc9ad816cc98e47ffc972257a
  | 7, 6 => 0xff33d146ff123350fee73185fed07470fdbbdf89fd76da79fc4e4806fba0a51cfb7f4ed8f8ec2452f8d1a3fdf8037aa5f46969daf3caa704f2bcd50cf29bf981f08a2e90f071128bf06727cdf00c28baef7c4fd9edd8922eedbd194fed820230ed6973f8ed36436aec663512ec01c0ebebf3dd49eb0b7cedeac36ef1ea5d0618ea57a2c0ea2a9a5ce9e3dfc4e9a9cac8e884d77ce85619d1e778fdfae725d2a5
  | 8, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871deb158ad0f95c9546a9437159c8ff96af68f8b65ae8302b3d677cbd18269904ec95dbd09884e31041e44efaef6448b58423d084ce7196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6008000081018808000001c200002040e20200000000000000021040000000042000001084200000244210000084018801884202460498410c4302a090862181000c0210800004200440000210c02000019242100000c121080208622006040034484200621088018146041300c050862024604001048420000202421000008403880000621084000001484200621080118126041300c060a42188604d440484300
  | 1 => 0x2280310100000048408000000000400000c01010000000000800d5018808008282440400204c420200188011010008140080800822004040021004200001080910146041310c08004298840400420c42020018803101001043108080062014404004148420200282621010000001840000000142000031084202001020910100094104804002098040200450c420200188801010008431080800620244040045041201
  | 2 => 0x8262101000004104080080014404000180e2020001c0910100095048808006298840400054062020002c6210100100038808008002440400000841020010a4210000105420808000a824404004350c20200192621010010d4208080000188204004200220200000010808010804880800a620a404005110d202000000000180114028808008000c404004140a202002120110100000104404000001c202004540e202
  | 3 => 0x202031010000a038808008081c4040000006102002126210100108018808000020820200350412020020a011010014432480800a020a404002540e20200202621010010d008808008a0824040042100202000000508080115310808000301440400425002020019203101000000484040001014404005010d2020000403101000c903880800428244040052105202000a807101000060488080001024404000080e202
  | 4 => 0x1920110100101420808008680c40400454062020010a8010100109048808000000c202004340e2020012a6210100000104408008081440400028122020020a62101001010488080086988404002540620200280869008000020440800a021240400001081010000080081001054008080082a084040021402202000000108100109018808008401c404004240e202001a8429010010d40080800648244040045002202
  | 5 => 0x21a20200001051020000062881000004344080000212204000000a10200000608810000021440800001922040000101102000008608100000038408000021020400214062020021a05101000c9400808004281c4040043412202002908690100148404808008280c404004140e202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x130202110412110a0a100f0e05040d060c0b0a06020907070807060504030201
  | 4, 1 => 0xa17170a1802101716101502140a02
  | 5, 0 => 0x1719241a021f191b1a1a1b201b23201a221a1b21201f101a1e1b1b1d1c1b1a19
  | 5, 1 => 0xf2026251b251a261f1a1a1a1b1a1f1a1a1b282026271a1a261a0a25021a1a02
  | 5, 2 => 0x1f2a081b1a21251a292c1a25061a1a25051a1a072b1a20222a25071b291a261a
  | 5, 3 => 0x25331a16291a02321a1b1a311d301a1b282f1a1a2e1b25021a2a2226292d0f1a
  | 5, 4 => 0x251a040d021a05281a381a371a36351d11281a0220342a1d
  | 6, 0 => 0x491b1b484746451b444342231f2b19411b1b401a2b1a3f2d3e3d3c1b1b3b3a39
  | 6, 1 => 0x41503c1b4f1b1a1b3d47112e1a4e1a3d1b1b3c373d4d3c422f4c4b1d4a211d3d
  | 6, 2 => 0x255a59421a583d1a573d1b263c563c1b49551a1a29541b531a524a1b3c3e5130
  | 6, 3 => 0x6269683d4b676665643c475a632b1a62291b611b41605f5e5d3d455c3c5b2f2a
  | 6, 4 => 0x1d5c2b2921726a71413c706f1a3e6e613d6d191b6c3a6b1f3c3c1b6a3d2a3d42
  | 6, 5 => 0x7842773b763d594b42371b2d2f2e4c2a751b3d1b1b744b10731b3b2646414747
  | 6, 6 => 0x5b3b1a1d571d3c7b3e371a191b3d3c081b511b1b1a3d1a411b3a1b1f7a791b1b
  | 6, 7 => 0x802b1b4c1d7f1a613d1a5d3d257e5c3c1b62173c3c511a7d5f421d492955307c
  | 6, 8 => 0x7c1b1b473b3b3b261b846a6083823d1b3d41295a4d3a1b556f691f816d3d5a1a
  | 6, 9 => 0x7a1d8a6a1a891a3d8887416287211b05862367426a701b1b1a851b2a4b35473b
  | 6, 10 => 0x8f3d485f1a8e233d1d1f1b3a296f6d4b254b2d2e8d3a788c4c6f8b573e763867
  | 6, 11 => 0x3d8c89707a5030571b5b16518c1b6f1a294d911b1b251b903d3d5a372a1a6a21
  | 6, 12 => 0x262947192a6d56978c5a5a96951e1b1b3d1b7e80946226931a481c905f3a921a
  | 6, 13 => 0x9b67209a9962611b3d2a981d45426a4d6a3a501a3d5926603d8c835b1907571a
  | 6, 14 => 0x61b2f3da06a9f303a6a1b9e1b3d3d2519856f1b9d1a4a891b631b454d1b1b9c
  | 6, 15 => 0x313d6f1b8c2f1b2a67378c193d3d4b1b3c2b291d486f836fa12378471a763a7a
  | 6, 16 => 0x80943d1f42901b3b1f5127478c8c853d763d1b2a3a511b1b472f4d1b1b3b503d
  | 6, 17 => 0x25635c1f794d6083615b1b3b451d493b551a5a25591b2b3ca32e571a7a5642a2
  | 6, 18 => 0x7c80543c1aa84b1a21a74a895a2b5c6a69a667941a3b3da53ca441
  | 7, 0 => 0x4b873b4dad3b2a7c1b29abaa423b5e3b41aa3bac3bab8b6a29aa1b3b8b3ba93b
  | 7, 1 => 0x1b1bb0473bb13d4daf3bb03cb0a9aa3e3d87873e3baf3daeaa1b2a3e7c963e3b
  | 7, 2 => 0x3db387a9a91b1b1b3bae8e8e3b1b3baa3bac3b1a4dadb23b4d4d961b4db07c1f
  | 7, 3 => 0x1b1babaa3b1d3e7c3caa3b1a1b1b423baa3b1a1b3b3b3b3d3e3ba9a91d3b7c1b
  | 7, 4 => 0xacb041293d8e3b3e7c1b3dae3db0b46faf87878b1bb0877c1daa3e6a1b7c3e8b
  | 7, 5 => 0xb43d2a1b4d3c1b1b1b3e42b3873e5e3db01b8e7c8b4b4d8c3b3d1b2a874d7ca9
  | 7, 6 => 0x8e191bb03b1babaa3e3b8baa3b1bb13e3d413b8c3b293d3c3b4d1b4ba9423eb0
  | 7, 7 => 0xa9873b3b8ba9ad1b1b19b15e87417c4b7caa6a3b7caf1baa41b07cb4a94d3d1b
  | 7, 8 => 0xb23d963c7c7c42b387aeb13d8e3b6f8b1b1aaa473b4da9ac1b8b6a1b1d3d4b19
  | 7, 9 => 0x6a1bb41b3d7cb23b3eb23b3b3b4d3baa4d8c1f873b4d8b4d1badb43eb01b3db5
  | 7, 10 => 0x1b3b3d1b1baa3baa471b47876a1db06f4b1fad8bb31b877c5e1b1f3b8b41b03e
  | 7, 11 => 0x8c963b871b3b3d7c1b3b3e7c3d3bb1a9ae1b8b7c4d7caa1b1b1baa1a6f3d1b3b
  | 7, 12 => 0x3b3b3b296f4d3b3b1a3e8c4d8b1b3c4daa3d191b1b423e3bac1a3b4d1bb21ba9
  | 7, 13 => 0x1b2a1b7c4d1b3e3d
  | 8, 0 => 0x3d3d3d3d1b3d3b1b3d1b3d3d3d3d3b3d3d3d3b3d3b3d3b1b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 67 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 67 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 268 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 268 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_688 : ∀ i, 688 ≤ i → i < 690 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 688 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 690 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 344 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (18312479044375674880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 8]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126035__k10_aux

theorem PEqualNP.Outside.V_meta_126035__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18312479044375674880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18312479044375674880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126035__k10_aux.upper, PEqualNP.Outside.V_meta_126035__k10_aux.lower⟩
