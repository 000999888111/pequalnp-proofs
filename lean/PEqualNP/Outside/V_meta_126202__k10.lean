import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126202__k10_aux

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
def goal_23 : Nat := 0x8084c4c08084c4c08084c4c08084c4c08084c4c08084c4c08084c4c08084c4c
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaa88ccccaa88ccccaa88ccccaa88ccccaa88ccccaa88ccccaa88ccccaa88cccc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x2a084c4c2a084c4c2a084c4c2a084c4c2a084c4c2a084c4c2a084c4c2a084c4c
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x8888cccc08084c4c8888cccc08084c4c8888cccc08084c4c8888cccc08084c4c
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaa88cccc2a084c4caa88cccc2a084c4caa88cccc2a084c4caa88cccc2a084c4c
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (18, 2), (7, 3), (4, 6), (7, 6), (22, 6), (17, 19), (18, 19), (23, 19)]
def r1sG : List Nat := [0, 1, 18, 7, 4, 7, 22, 17, 18, 23]
def r2sG : List Nat := [2, 3, 2, 3, 6, 6, 6, 19, 19, 19]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd86d7213b98739f5a7c90e05947df1398a1670c087f6a35c435130c22c857be2279066a0066c47c7
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff880088ff00aaf000f0ff0000cc00ccc000c0aa00aa
  | 0, 1 => 0xa000a0330033cc00000f000f550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x320c434204340b442a04320943428442074342645420432104
  | 5, 0, 0 => 0x34204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xee28fba78f136c9a2aa
  | 0, 1 => 0x22824f4461d55
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff8ae2870e03ff1c38a
  | 0, 1 => 0x380e3c75
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (18, 2), (8, 10), (9, 11), (9, 25), (26, 10), (17, 19), (17, 25), (18, 19), (24, 25), (26, 27)]
def r1sG : List Nat := [0, 1, 18, 8, 9, 9, 26, 17, 17, 18, 24, 26]
def r2sG : List Nat := [2, 3, 2, 10, 11, 25, 10, 19, 25, 19, 25, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699407811074]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4c78a441b2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0d78adffb2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (18, 2), (7, 3), (4, 6), (7, 6), (22, 6), (8, 10), (9, 11), (9, 25), (26, 10), (15, 11), (12, 14), (13, 29), (15, 14), (30, 14), (17, 19), (17, 25), (18, 19), (23, 19), (21, 29), (24, 25), (26, 27), (31, 27), (28, 29), (31, 29)]
def r1sG : List Nat := [0, 1, 18, 7, 4, 7, 22, 8, 9, 9, 26, 15, 12, 13, 15, 30, 17, 17, 18, 23, 21, 24, 26, 31, 28, 31]
def r2sG : List Nat := [2, 3, 2, 3, 6, 6, 6, 10, 11, 25, 10, 11, 14, 29, 14, 14, 19, 25, 19, 19, 29, 25, 27, 27, 29, 29]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 18
  | 5 => 46
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdf836a0f6eeeb22e0d27055c272624bbb93967fa7ba41bca15132a88ed341f6895a33b2849e89548151cf3b7316107154b60267449fc96b35757b1f1c5844aa154ef92c023a37ad
  | 5, 0 => 0xff2d688cfdafc2a0f335599df18a4c6df051077deea19148e947bbffe75593cbdc94bc9bd8f0e129d632fa80ced2532acd39c9f0c2071203bcfbe880b9fd5ffdb4cb3328a9e727019bd4dcb8989598a591a024169036e5af887f5fa97f482aa17bb3048f73aaa0186d349017678271716782115b5c3648b8554a920e4f6731104ed4820d472e25f7470ed3443f47ba243ace816039ccab9436f89a482e29f90627b9bfe11c9905711c80dd311ac2ffc510de97a00fb6015b
  | 6, 0 => 0xe39fa026c730a122b98e8086b762f0afb41bdfa3a78f0814974979bd92b4184b8fd54a877f5dffb962f72036599be9b2412d52ea2c35619124f7b867202fbf561e29e5df14e17f6b0d59fc0a
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55775577f0c0f0c0ffff0000c0c0c0c0f0f0f0f0ccccccccaa88aa880000ffff
  | 0, 1 => 0x33ffffa080a0800f0f0f0fff550000aaaaaaaaa0a0a0a0ffcc000055555555
  | 0, 2 => 0xff00ffffffccffccffccff00f3f3f3f300330033ff00ff00ff88ff8833333333
  | 0, 3 => 0xff55ff55eeeeeeee88888888aaaa88880a0a0a0affffcccccccc0000eeee0000
  | 0, 4 => 0xfcfcfcfcfafafafaffff8888f5f5f5f5aaaaa0a0ffffaaaaaaaa00000c0c0c0c
  | 0, 5 => 0xfffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x14305042432d040c22cf414204d414204e430308b42422cd43030884243081414204a42422ca424308841430874146081414210140c20404
  | 4, 0, 1 => 0x24608b424210b4
  | 5, 0, 0 => 0x5890c22d4548220d50090c22d1a48364b515608b29520d808b515210b41455c308b51560c2214554308b54832d0014549408b514308b4d4548228851510c22d450c22c15
  | 5, 0, 1 => 0x152084215208b28051560cb41520c2200515f0c22d4548b290515f0c221454942d051520c8414548379d515608b354558308150050c2050548309c515208b6d520842c05
  | 5, 0, 2 => 0x9520c22d4524308b51520a129454a408b51561822d5208b34051560842d454a408851520c28d624830a1558308b01570c22c051522d035454822e05
  | 6, 0, 0 => 0x1520c22c860120c22c05a0548308b61529c308b60054832d051520c22e161520c22d061520c22c060054822cd500558308b515298308b60054822ca51520c22dd61520c264b600548308851520de08b6
  | 6, 0, 1 => 0x68548308b600548210b588548308b6
  | 7, 0, 0 => 0x548308b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5de535f88f868ffe111288c868e63e1e2cccc6ca21aca0007bbb
  | 0, 1 => 0x4deeee88682819c1e1fe48444a6dacaa986828fb211116494d5
  | 0, 2 => 0xf83feefecffecfb3ff13bbfbfb04c004fe0ff80fa3fea1333393
  | 0, 3 => 0xf93ff56dfef6ea2120a29b482800c0c0bffcc6cb321112df8444
  | 0, 4 => 0xf73f1f39bfb7afff31b3fcfcfda6da0a3ffef6ea6c0000440404
  | 0, 5 => 0x3fffc7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x353d710f070ffc880000d070c43c1c0cdddffffcac2800ddff
  | 0, 1 => 0x377ff1020003bc3e3ff22200ffcac2b102000ffc880000d4f5
  | 0, 2 => 0xfcbffffffffffffffe0332f2700000003f2ff80ffffe2b322200
  | 0, 3 => 0xfcbffd7ffffff334242bff2b0a3bc2c2bffffff3340003ff2200
  | 0, 4 => 0xf77f7fffffb7affcac2b10f4f5ffc8803ff2b0affc8800cd0d8f
  | 0, 5 => 0x3fff270
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 2
  | 5 => 40
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6d3490174ed4820d
  | 5, 0 => 0xf9777f19f86c3f80f75a2e04f071ae4ce743f508e5577e01e0c3f1ace05b7550dd15b590c63ed705c3efb6a9bf55ea1aaee9ec70ae12477aa4249164a23928b7999316bf94030da792aa97078f9570a78b2aac9d8ad78810867e55407f95d5887bcaebc66c6f13c165168de85e2e0e30563356c552b9fb644b312c99466d415d461d1dc941b11ae939dcb7432bfe5f4f2515df97234f97a020f514d61f16380d
  | 6, 0 => 0xf178adaaea902df2e269044ad5d7a2ceceef2316c3e14ac6aacb8ff09dcd98c6569c8b90564c93565051d66b34b0cb8f258c480e21a8620b1f16380d09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc1100841000e1008010002100061000a100000010000040100c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0xa2531332939324882255733360544322
  | 5, 1 => 0x39776826
  | 6, 0 => 0x22322322232223222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 7, 39)] (by decide +kernel) (by decide +kernel) low_23

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (18, 2), (7, 3), (4, 6), (7, 6), (22, 6), (7, 39), (8, 10), (9, 11), (9, 25), (26, 10), (15, 11), (12, 14), (13, 29), (15, 14), (30, 14), (15, 47), (17, 19), (17, 25), (18, 19), (23, 19), (21, 29), (23, 55), (24, 25), (26, 27), (31, 27), (28, 29), (31, 29), (31, 63), (32, 34), (33, 35), (50, 34), (36, 38), (37, 39), (54, 38), (40, 42), (41, 43), (41, 57), (58, 42), (44, 46), (45, 47), (45, 61), (62, 46), (49, 51), (49, 57), (50, 51), (53, 55), (53, 61), (54, 55), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 1, 18, 7, 4, 7, 22, 7, 8, 9, 9, 26, 15, 12, 13, 15, 30, 15, 17, 17, 18, 23, 21, 23, 24, 26, 31, 28, 31, 31, 32, 33, 50, 36, 37, 54, 40, 41, 41, 58, 44, 45, 45, 62, 49, 49, 50, 53, 53, 54, 56, 58, 60, 62]
def r2sG : List Nat := [2, 3, 2, 3, 6, 6, 6, 39, 10, 11, 25, 10, 11, 14, 29, 14, 14, 47, 19, 25, 19, 19, 29, 55, 25, 27, 27, 29, 29, 63, 34, 35, 34, 38, 39, 38, 42, 43, 57, 42, 46, 47, 61, 46, 51, 57, 51, 55, 61, 55, 57, 59, 61, 63]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 38
  | 5 => 375
  | 6 => 946
  | 7 => 423
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe4c278ffcfcb3e7faeba8fdf781bd13f632496bebf4c0e0db90932cda4077a6d4c628b0d3760d2ad331befbc5b7a6b0be39239aaec4de04a7cc205fa75f3de9a514b7829e4a4d069dd01f999705b51d8c86f1658c56c70585bc86e984fc882483868d767b7ac8f87749877774b05e7c69a29254648d73e35dc309675a7e365b51c13e9a3cbb008c3a696b1535f096100edf83e80815196c
  | 5, 0 => 0x2e3f23ba2df2eea42af1805d2ac40ee62a419f702882576f26e5194126c5ec3126c0f46324e5fe612375aaff23225b2d227fc0ce222c3ace1ff689e71f9ddd6f1ec594c11daa28dc1cbcbfb31b9d609a19d52981198d26c1196523b717b67b60172ee2c016dfbe60169b7031161fbf9b15f56c9915c7736414a9c4ed13761322107981760f7390950f1106f00e1139fb0dc909d50daae2d00d213aee0ca3b5de0c317b390a9381c209ed13ba092157e608921f6707ec48cf07bc89b5075f52160746cf7f06fe9f5906e078540698b9920662513b0555fbe9053045f40495f1ed03956c970229596d01b63a7200661eec00612cbf00428ca3003b1d21002e5abe
  | 5, 1 => 0x59184ee458baf2135703f05b56dade2755b3ac8b557326f554b4591254664fdf546512595412f5ac5403cc8352aa1c3b524d9eec50d74db54fd8e3064e858b324d9be5634d8b6cba4d7abffe4d49e4e74d3962074d0bc2944be6a6524bb4646f4b83347049f1eecc48c9522a48a1d346484da26647c95493464db388463a4c1344d7eda7432c27c342823c804279ca26421b7d8041fee7ae41931a9b41836ace40feea17409751753fe8157b3e555a333bb7d2043b5113043b11cd973af7d33f3a9ada7139c1b2113981d8913882756034f76cc5340f9ddc33d06ff533cf08223310713032b2f9663291b724319a768231863759302d226b300cc0b02efdcf61
  | 5, 2 => 0x784ba76977560fa07720b461764cfcb875fbd1db7534e2cd749e9f8274346eb57402590c73cb8fbc734a770573496d65718c04167039470f6fabd39f6fa93c416f82923c6f560aa36ee544156e6a78516e62a0966e60be536d4ef7956c85ebfa6c4d0ca66c347ede6b5e0f876a5e64876a0153b269ec9f4269b40d9269375a5e68ded1c56802130367e8425d679e19e966eeab0d66b1f77d65bb817e64c0291f64ba93826454f672630e5c2862d3fb676230ab6861bef2e55ffeef835fc0e81c5fa33ed25f37af7f5dcd61fa5d5a89045cd8c7105c8cf9cc5c7dee525c5d21f05c43f1ac5bffa37d5bc877df5bc542bc59df37c559db097759348507592da6b7
  | 5, 3 => 0xa2ff1743a22f6d65a1a0703ea17653a89f000c079de7e7919d2336a79cfe679e9ce4658f9c3c3af79a945b319a2bee1099e1213797ebd3bd9772cf6c970ae9b1969c6015959fcda6952aefd094aebe3e925f320591c9a326903bc2c18fd503c18f467a4a8c86f1658c6de9f18c0ee0748b8834fd8aff38aa8ab31b298a8420238a8188c58a3f39e589715845896e33be892d0a16890a994588e2bfdc88c93f37887b8af1885460b2876e481d8653b0ca8642bba885bc86e985a422b0855f314685295208850027c9843a806783b98d7f82897fea81cdf2fc8189f6368145a8077e1a995d7de07bd77cd0252d7bb2f1cb7b17339479aba5f77888357578566e92
  | 5, 4 => 0xd5e3270bd5a10a48d39eb09dd3604139d2eecf83d21025b3d1eb92cacf8733f0cf1ca5ceceaefa8acb63060acb3a5ec8cb016d08cafa5871c866395ac6f03eacc5f81744c5c807cfc51fde61c4186423c40eae4ec3f5c6dfc39f2e89c37bd55bc35cd5c2c3161b23c2e9c59bc0c9db42c00f8394befd9d53beb72e1ebdafe47fbd62c282bc926b46bc76d340bbdb0cf0bbb6d47bba8af16ab98d5f40b9451918b7681e55b65409d7b52d6de9b434601db4078fc5b2fce03db1adfe16b1392eeeb0e6f418b05e0feaaf433d8fae63036dae1673c7ae06f5a7acf0247faca1efaaabb007f8ab4dcccca9e8ee79a9e3d353a8ff9209a87f3016a635a46ea5ca7683
  | 5, 5 => 0xffd527a6fe2d2011fd515a04fbb0bf96fac5c9cbfa210620fa116d04f9576641f91f6735f9137d4ff8537e8af723fb84f554b7adf4cc61f4f22e8f3af1e79244f0fef3baee8a4d31ee34325dedba20aeedaa1d70ec4b39ccec0026a7eba16dd2e9f57eace9eb2e65e9dc2498e923f7ebe455e656e434d60de34c1adde33e85dee320c3e9e260c524e225d6f9df832967df8063c2df619bd7de3b30cbde0df3d9dde30758dd472dabdd1a5b1cdcd6a57fdcd04ca1dc8aa6dcdc6b74c4db5b6c7ddb5a6904dafc0363d8b8beebd8b5f946d87470bcd6519e6cd64cf9f5
  | 6, 0 => 0xfd654920f1399ff0ee8e5fd0e8a6b6b0e615dc80e4eff330db727de0da2053a0d53e0f30d15d59f0ce919930c86d19d0c232a150bed3f3a0bdb6b530bbbbeee0b1419d90b05271e0ae7c9e50a98adaa0a839a020a58fcf40a51fbae092d9a4b092157e608a714d3081e7b8107eef28307cd136a072c37f0070b6e2706974e47065f930505a8d0ad05a60b080598b7e2057dcee2054bb0ee053194720524aa2c04c7ee69042b874f0406156803fe10b503ca5e7d03b92f86035cac77031f267d031f23ab02ef67e502d338cd02be7c8f02ba592d02b873cd027b432e01b4352501a662a401a2d4d0019e8ae9013b890c0121a70c011ce9dd0084b00c002afec6
  | 6, 1 => 0x1f0bd8fc1ec41a3a1e90a2701e4d301b1de8a87b1daa28dc1d9965041d815c911cad42981c4683981b88304d1b7a5ef31b62e0a11b45590c1b0a252519fa4fe819dd8a8e19b9c8681997b923199390e8196c82b7190e41f518f8713c18917f9418667dc9185ae160184ec8a0182bf68317c7f69e178f9dc81765f31f174b436a173fec1f16e53d6716dfbe60169b703115b202f5159e89ed155db7de1554d5e7151a752614daf7b014c5e08914aea8541467a2ed145e7f49142bd22313e889c5134fe34813078dc312ed9491128e142212865704125d8f2e125b7ec7122c61ce1212edd911f61ac01194a92f1182c6e91044947410349360102f783a1010d5ab
  | 6, 2 => 0x319de393314fc4ae3120af9230c2e3c5304cf1e3302284992fdad49c2fa6f1122fa69e322f69d7dd2ee471112e70df342e0469e22df2d40c2d6297c82d33de6a2ce4d1952c089df22b8ad2742aeb9f6f2a9c14372a410c032a071fb929db6eef2974afef2913cbee28c7430a27dc6ebd27c2728f27c04fb227bf8f032791efa126caaf1426c82c212688c5b0267869602634922a25cdd32a2549423a253f8be524c829682431381523d1a9bb234a42b0232068f422ea3d4d22de102d22cb4d0d2265f74421d1559221bc88db212acd6b20c7072720a99be120a7f50a201ddecc1fbe5b341faf58ad1fa3d4321f90bdff1f3eeec11f32a5791f21d40d1f17db42
  | 6, 3 => 0x43a1de0c439c615842823c8042549ca341c6404c41a7116441814761409900374089babd404969474019483e3f0463d23f019e2d3ef14cd93eb463b03e555a333e18b5bc3df392da3d6993383d2718ad3c3e06c33c2ecbf23becaf2f3bb7d2043b5cfef23b3a508c3b0f39b73b061d533aab21763a9ada713a82a7e33a728eb63a35cb8239eb2b8d39a6d15b39368b3738650d4237f5ab2737f4197e37c194be37839384376fcbc735d2d8d73582312934d7a3ef347150733462204c3456a4b4344e46473429636f33f5467333eeb11b33d06ff53381d57b335e311832aa624932998b1f329818b0324e6973323bf65a322057b632008a2931e0ae5731be3162
  | 6, 4 => 0x57719ec3575be67c571502e85697767c563267f65627d852560852fd557f5c91557784d654d5f218538a35da53409a9352ab3832523987a6522cd75c51ed12b951682264514d96cf510c8edd50e48275507c18da504871945010ae604ffc72f14f8a3cb44f6f88a34e4076434de485074de1bf624d0c06544ce69ba94cad02654c81036b4c7630174c21b4784be0cdb64bd37a904ade5a0e4ac064c54ab096b74a5305234a4de9fd4a1d4cf94a026ac849f67321499b52454997bfc4496c68d0494735504940b5f648cb741f4872a69447bc7be747a969a647989971475821f24708f71346d5cc5c46aed30446a4a05f466a846246419bd844e7cc1143a5743a
  | 6, 5 => 0x6b5ee82c6b214ed26a831c5a6a2f9d676a145e336941b68e691f115e691215b8689eda76684124c667a1484c67735d2967513f6466fae65966e4cb6d66c490a2667b89e266595b0565cca1a3656ee7d06539ae4664e5f09364c1e81463b6134d6335b28362a4bdd96218058a6185b90f61113cc260b994fa605add07603fdd455fc3552a5fb59b435fafa1015f8e256b5f1dbb385f16df6a5f07bf1b5e9c81a65e71f8f65e5b00a55db32f695da62f275d915def5d43d2815d3edab75d22bbac5d132e8b5c8e153c5c45d1c95c24a47f5bfa05395b2712555aa52ace5a22c19f5931249a592a4abf58eb30c758c3baef58a0e85658722ef8584c8a0557ce9d90
  | 6, 6 => 0x7915561478ff101578b65c6a787c2012787346327848b1297846c68b77ce9f7a776db15b775831b37751c4e1770216df76ddf00276c5265d766e5223765cae3c7614a573760b20f275b029e4758101ca757bf8d075303f5a74ce0b2973e023d473cd22f1733dc54a7291a9567215e32872066a1f71ed239271d378c571a8d4f0716d676770df26a970863c8570261c9f701f7d85701c39856fa93c416f8adbd36f88aa5b6f64f7a46f2e33d06f2dc9df6ef6bf536eeef9706ee8d5556eddc44e6e7a0c1f6e1caac56df384186d9274666d4a44406d3049b76d0490da6cfcb91f6ce0cbaa6cd16b296c91334a6c7da07b6bf4a93e6bf1e3996bece08a6b7beadb
  | 6, 7 => 0x8999fbb8897d3228897d0b8e896e521088e9fb9888df83bc88d605128864a7b788567ac0883c2e24880b70ce87a4b1ce873c429a87347efa86709f7586422ece862496c98614f047857a583d8517f0e98507e9eb84c9baf4849e607084569f7283c05e3683b63187838237c8837d504582f6e56a8232a1da81df6e3a81c6378481b299a9816628e08162bb06815e512580fcb82380d20f2f80240ebf7fc97a917f5d02fb7f5769d47eee57b87edd58257ed40d2c7e229c2f7d6b27ea7d384bf87d308eda7d2b63477d235e1e7cdf0fef7cc86c177cbec0a87c2a65757bdfce387bd96b237bd2b8417ba061757b4dbf777b24ee7a7a2973c9797ec6d17976ef16
  | 6, 8 => 0x9bab20199ba3fc9c9b5a8a139b52b2589b3a3cb69b27dcd09a77817f9a3a89ac9a140fb399e7791b99179fc898b43001986c3047985d54bc9803afcb97bf619c97bbf10996f33f2a969c60159684fa60967933609678c7529627c7de95ce122595779210952aefd095225003934b8bf092cb97bc91d7069f91c9a3269180cfe5915e54989155b41f913d25449129b39190ad385e8fae5cd68fa1088c8f8dfb1b8f80f1fe8f6a7ab58f229b408e7f09cc8e68d8138de30e678d7584e38d23a8f28ce6acb38cb0f9de8bfc0a648ba360ba8b986bf18b856d698b34a47b8b047cde8aff38aa8ae435ad8a8ac8b28a7a9db88a4f9bed8a460fa98a4549518a3d4428
  | 6, 9 => 0xac943f9aac637b96abdc16b7ab5002c8ab07cb1faaf860f8aaebac14aab60831aa9b5389aa8cb298a977ccaaa8ba0a5aa84a8c95a8255610a7f3df01a7b0e629a78229f8a76b4f4da74a8efea7454648a6eaaadba6b90569a6128193a60b524da59a5c9ea56f3ef8a5531d02a485984ca42f7d78a4214198a406231da3c2481ca3c1d93ea3b56bc9a3a74f86a37d61dea368a0b9a296fa28a2076730a204a732a20376eba1fb71c2a1d60908a19cb7eba1745b98a059fd58a0575ccea03d920f9efdaaf79ece1a479ea165819e88b2869e7c15d89e6e1c509e4d099c9de7e7919dcf6c159d9a24909c9e363d9c72a3fe9c6e691e9c481b699c18e74f9bce09ba
  | 6, 10 => 0xbed01101bdb4a5cbbd97b5dcbd15044dbcf80b4bbcdf0ae6bcdbc36fbc9404adbc84a587bc7e4087bc0da637bbbecbdcbb80dde8bb6edc96bb514704ba760891ba0e68efb9a1b450b982918eb9720104b853a286b7e923a8b7df31a1b73a5af2b72aadcab6ffe075b6616a07b636683cb61390d7b5faab07b5eb963bb5c42063b5a0c1abb59a72fdb574c2ceb4f46160b4aca29eb3e78a4ab3ab7a3db38506eeb369e4f5b332743ab2ac98abb28503beb1dd3b33b1ced957b1a290c2b18a9ed7b0da6afdb07cd920b03575f9b00cb81fafe72ad6af52b15caec08856ae7a07f8ae68700bae4f062dae243494ad70f268ad213a3ead0c438aad019fbdac99586f
  | 6, 11 => 0xd0973915d093a9dad0441ec9d000bef7cff0a29bcfd0749ccf6ae6fbcf2a76accf171212cec075c8ce8cfd57ce604b23cca51854cc40c9a7cc072665cbf01dc9cbda0aa7cbc2be7fcb5b9707cb063869ca35a829ca011952c9df9ef2c9ccce99c9ac6cdec992f164c926381fc908f3c9c89d7b8fc88fb477c8897092c866395ac803b5f7c7e9128dc7e35d7dc75cace6c729e631c6f03eacc6d99631c60c8d03c5e017a3c576664ec54271a4c4f09b0fc463bb14c4596798c4085a6cc406c3f6c3db5c70c3d630ddc3b8384fc3a85e1ec3a62debc2d89eb3c28f9693c2652823c23e894dc206fc39c0aefa8cbfcda32bbfcadd86bf8029eebf794b9ebf625b31
  | 6, 12 => 0xe268fe58e212fe62e1d78511e1badc72e19ebd67e0c6e272e0c0c3aae0b0c46fe09d1ac5e09246b1e0754c5adfd395e8df9bd708df363f3ddefbfd15debf1ec3de53d5edde3b30cbde2c2554dd61b642dcc1374cdcb9fd54dcadea1cdc530cc6dbbb29aed9899ddbd8ec8c0ad8e1625ed87b0be9d8770289d8144ce9d7d7a8fdd761bad8d752d774d75011cfd69909fdd6681216d5ff7589d5f067afd5ce3723d5af9a04d59f3171d53ad201d4d9d53dd4b61d38d4ae457dd47ef156d47d3f94d45f578fd44ec753d39d019dd3839377d3322f8fd3150ae7d2caa7d0d2b65212d222218ed1ea4df1d1ddd35fd1c4f305d1a51e2fd14460d4d0ad8f86d0a5b7cb
  | 6, 13 => 0xf376e41ef36d449cf353e2dff34bd92af321ae0bf2fcd26ff2ab5983f26836bff22e8f3af1d88a31f1b298b5f1a86602f1a7e117f142d868f0d41a31f0cd2dacf0c67649f08db332f06bfe6befc8e41fefbcfd2cefa703a7ef8f544cef563e2cef46aafaef214f04ef12d323ee138399ee05fc0dedf3b601eda378b1ed2465baec706f5aec452a34ec41d777ec082bd0ebedaf15ebca1145eb9e1ad9eb0db9f7eafe40eeeac8ef1fea3b865bea080e7dea012874e9c4d5cfe9b7d5e2e8ae4481e83107c0e7d59b1de7480676e71f3ea0e6b7ca32e6352adae59a4bdce4ae5858e46512aae43a6ed5e3ff014ce3ef8843e3d77857e3a6f8a8e3879866e32ccdb0
  | 6, 14 => 0xff84739aff844943ff6a265dff541ec5ff2ee50efe9d1e61fe9a1802fe722f0cfe365f61fe2d2011fdc49faefdaefc54fd72fe06fd6000eefd5ca2ebfcf71076fcae0856fc697111fc02cecffb89db93fb8917fafb6e8f8efae84d05fad74509fad3ffe0fa97696efa5a91d5fa4dc5dbf997bd61f95bbbdef8d39dbaf8cfc7b4f8c15160f8b71eadf8751541f83aa22af78e65b6f6fa3532f6b5bc52f6af865bf659bec8f614cd78f5ebb980f5e2db17f5dd3d9ff59f4fabf4fbad49f46fc605f3ccfef2f3c88c5e
  | 7, 0 => 0x21f40ce021da3c2020bd10b41ec41a3a1e5873bd1e3b22fd1dbf2e791d0c61251c7f660e1c1160c61ae5543519c2d80519b15e6819728323194d07b418bc18ae189246be1877a31717802805170861d316fc488916ed244d16b4e01516811ae0159b56a61579d6e9147387c8141f8fdd13cb5eb413b478a21286570411f61ac011f546a611c9fc59106602d20feca8e60ed48efb0ecd7e060eccb7400e6b1e3e0de1f81f0cc3448b0c56f7340c3afa680ae68dfb0ad13d330a6ce67f099993f309508fc60801277906d33f74066458cd0626d891058c8cb80544cdf604d4576d04338c7802f5fddb02e9db24021cff930185e19d00f26ece00cbc9bb002afec6
  | 7, 1 => 0x4b550f714b36c4a04a4a298a4a026ac847c09368477294e6470ecdb246e757da46cd9c504488eff643cfd022434547b2417604ab400015073fd89f2f3f6a22b13dad5fbf3d7b1e3a3cc117773ca49d893a51ea8d3a2919be39a4d20d38db834b386dc67537c1829f376a4f69375d2beb375c328c36cd5a4a3661bf253578c84e34d1c21a32ba0bc3326a887e31c49cd9319de393315f0dca3123d1e43092a0e2301873802ff00c9c2fda20902f69d7dd2f1086872ee5f83b2cf45da32ceb381e2cd93b1d2c2bbc8a2ad2a9b42ac299d129db6eef2974afef28f2496d288a2e3426269d932572009524f1d90e2481a0822358f6eb22ccb644226bc244225227cd
  | 7, 2 => 0x6e8f07bc6e6a20686d7b8cdc6cb455396be6e1566bbf6b7e6ad542766a2f9d676a04d46d6986998d68f8c50e68a7e3c66874221a679e3ab86722ad00664a2e4d65fc46bb64bb1a68644d15206438425e6430b85d63ff7f4763d8096f61b0ce8d60c081b76013f4555f67b3fd5f01c3325e85e40c5db7a25f5d45da195d3edab75cfc81f05b8b47325b1760205a910ab55a24f22f5a18a3d95a0f56b159af2fc25931249a589696e457854950575dd37856713ef955daf933557a73a0556cf3eb555e780a552c15ca52c780f052b23514516466395114940650c1bb7d509f8ca34f85907a4f1c75a54e828a574d2885244cd3f7294cae6cf64ca3de694c8d80f4
  | 7, 3 => 0x94e3c1b29353153f93494f8992a935379244de839242763791ffdd07911bcb618f0950aa8ef463db8ed4acb68cac4f718c0b847c8bfac0a48b9a7c8c8b3625d88b3305c98ac1d3288a1d4ea289995133895dd9a1891056028708e9458614c0f0860a001b85e37b5c85db428985cf5b4385b3ccb1859d96c684fccbd184689b4d84135e9583b31a7d838ada9382cb3e9f825d3957825a76bf824f20f6820172698128f3f380b1852280292f757f2d59fd7dc3c7c37d2b63477c20a1c37b7c8fb07ac3e1087922d59579200ff078e4f5a27799289e770282c076abcfae764d3db5761caa9c74d6105274aebdfc739f2b3972141cea71e3fb2171a8d4f070f15046
  | 7, 4 => 0xba427f45ba2b822db7f96484b7ef4a6cb71cf227b70d940eb5e0fc76b5c668b8b3a2f845b2fa4587b2c1d4feb22c729db1846315b0e39820b0b8a8cbb0b06ff8b08dc948b0316723af359018aef48215ae35ed45adf62d26adf473f8ad1dbec8ad1974e1aca10b94ac8d40bfab7128a0ab07cb1faafd986caa6baa8baa1ba8b3a99d0106a9536d8da8fc3611a888922ba7de7870a77db8c7a768b603a64e8b36a5ef21d7a59a5c9ea4a77657a3bebdf8a31fb0d5a30cf008a304b735a2bb5a21a20376eba07a6a939f57d0349d5433b69d44baad9d22cb0f9c82001a9b384ec69a31aaa69a1c14dc98fd6fd79839f57d97e4107296bc0ec5967edfc894ea2150
  | 7, 5 => 0xe604fcffe603756be5f93c5de4386609e3963e6de2760958e268fe58e1f09bdddf4ab4fcddb2f137dda3d69add44ebefdcf66048dc604a5adbbb29aedb42274adae1e332da067d68d857bca8d80e38fad71460e3d6a4388cd6363344d5f72ec6d53a39dcd4d37adcd2598addd175aa0ed111535acff609b7cff0a29bcef3bc57cedaf033ce16f6e3cdef810bcdc8ba32cd52d7cdcb78c448cad7f953ca86cefdc9ac6cdec98e47ffc926381fc7a4319dc70c5a48c66c1ee5c629c73fc58557c3c41fa15ac3827a75c1cef2b6c11b76cfc0d8a1d6c060a091bf75efa6bf74c458bf36d5aebf0f5fd6bead66f1be769f18be620e8cbd15572dbb2e47fcbb06d224
  | 7, 6 => 0xff0a3806febb539efe3ef46efdf4a2a0fd7d53ebfcf71076fc327fb3fbadfa39fa359d84f9f4960ff9db42bef99e9bb1f8ec2452f3caa704f29bf981f267177bf1dccc71f14add91ef2e9b0fee296cd5edbd194fedbb678deda378b1ed6973f8ece046c1ec4ae460ec271b1aebffa542ebed4b1aeb406b8feace13c6eaac3b0bea5d6b67ea5d0618ea0c031de9e3dfc4e9430aa7e8a202a5e6b7ca32
  | 8, 0 => 0xf9554771f92dd199f61649e1eab44034dc21e8aed43a869fc7c050a8c43bc065c02871deba47a138b749d50ab03b1c5fa42346309437159c8ff96af68f8b65ae77cbd18262a89ff75c62227244efaef6448b58423ef2c9303e51fe3b3d084ce73ba453602f71dd062b694f54242a74e0196926bf167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88aa880a080a08ffffffff0f3f0f3fffff0000ffff0000aa88aa88aa88aa88ffffffff0f0c0f0cffcc0000ffcc0000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff3f3f3f3fffffffff5f5f5f5feecc0000eecc0000ffffffff0c0c0c0c5555555555555555ffffffff0f0f0f0fffccccccffcccccccccc0000cccc0000
  | 0, 2 => 0xeecceecceecceecc8888888888888888ffffffff0a080a08aaaaaaaa0a0a0a0acccccccc0c0c0c0cffccffcc3f0c3f0caa888888aa888888ff550000ff550000
  | 0, 3 => 0xa0a0a0a0a0a0a0a05577557755775577ffccffcc0f0c0f0cffffffff0a0a0a0affffffff5f7f5f7f33333333333333330000ffff0000ffff0033ffff0033ffff
  | 0, 4 => 0xffffaaaaffffaaaaaa880000aa88000000ff00ff00ff00fff0f0f0f0f0f0f0f0faf8faf8faf8faf8a080a080a080a080ff00aa00ff00aa00ffffffff00000000
  | 0, 5 => 0xffffffff33333333ff55ff55ff55ff551133113311331133ff00f000ff00f000aaaaa0a0aaaaa0a0ffccffccffccffccffccfcccffccfcccc0c0c0c0c0c0c0c0
  | 0, 6 => 0xc3c3c3c3c3c3c3c3aaaa0000aaaa0000cccccccc4c4c4c4c0f0f0f0f0f0f0f0fff000000ff000000ffaaffaa0f0a0f0aff00ff00ff00ff000f0c0f0c0f0c0f0c
  | 0, 7 => 0xeeee0000eeee0000fafafafa0a0a0a0af0e0a0a0f0e0a0a0ffffffff08080808ffffffff2a2a2a2aff00ffffff00ffff1133ffff1133ffffcccc3333cccc3333
  | 0, 8 => 0xf3c0f3c0f3c0f3c0ffccff00ffccff00ffffccccffffcccc3300330033003300ffffffff0f0f0a0afcfcfcfcfcfcfcfcffffffff0e0e0e0e8080808080808080
  | 0, 9 => 0xcccc8888cccc8888aa88aa80aa88aa80f0c0f0c0f0c0f0c0ffee0000ffee0000ff88ff88ff88ff88e0c0e0c0e0c0e0c0aaaaaa88aaaaaa88ffff8888ffff8888
  | 0, 10 => 0xf5f5f5f5f5f5f5f533333333f3f3f3f3ffffffff555555550c0c0c0c0c0c0c0c3f3f3f3f3f3f3f3faaa8a0a0aaa8a0a0f3f3f3f3f3f3f3f3ffffaaaa0f0f0a0a
  | 0, 11 => 0xaaffff00aafffff0f3f0f3f0f3f0f3ffffffff0f0f0c0cff440000ff4400000a0a0a0a0a0a0a0a3333cccc3333ccccaa88aaaaaa88aaaae0e0e0e0e0e0e0e0
  | 0, 12 => 0xaa00aa00aa00aa00aaaaaaaaa0a0a0a0ffffffff55775577ffccf0c0ffccf0c0f0f00000f0f000000a080a080a080a080033333300333333aa88a080aa88a080
  | 0, 13 => 0xaa00aa00aa00aaf5f7f5f7f5f7f5f7fcfcfcfc0c0c0c0caaa8aaa8aaa8aaa88888888808080808aaaa8888aaaa8888a5a5a5a5a5a5a5a500ff000000ff0000
  | 0, 14 => 0xf5f5f5f5cccccccc08080808ffff0033ffff0033fffc0000fffc0000f0f0a0a0f0f0a0a0eeeeeeeeeeeeeeee0000ffcc0000ffccaaaa5555aaaa5555
  | 0, 15 => 0x5577777755777777ffccffccff0cff0cf0c0c0c0f0c0c0c0aaaaaaaa2a2a2a2afffff0f0fffff0f0ffffaa88ffffaa88ffffffff4c4c4c4cf080f080f080f080
  | 1, 0 => 0x5544554455445544aabbaabbaabbaabbc0f3c0f3c0f3c0f3f0f00f0ff0f00f0f00000000f3f3f3f3ff00cc00ff00cc00aaaaaaaa08080808ffcc8888ffcc8888
  | 1, 1 => 0xffffffff0f0a0f0afa00fa00fa00fa00f0e0f0e0f0e0f0e0ff555555ff5555555555000055550000f0f0a080f0f0a0808888cccc8888ccccffeeaaaaffeeaaaa
  | 1, 2 => 0x3f0c3f0c3f0c3f0c5f5f5f5f5f5f5f5fffdd0000ffdd00003333ffff3333fffff0a0f0a0f0a0f0a0ff0cff0cff0cff0c9999999999999999ffccaa88ffccaa88
  | 1, 3 => 0xf0f0c0c0f0f0c0c0fafafafafafafafaffffffff0033003355555555f5f5f5f5f0f0f0c0f0f0f0c0fac8fac8fac8fac8fffcf0f0fffcf0f0f0c00000f0c00000
  | 1, 4 => 0xeeeeeeee0e0e0e0eccccccccc0c0c0c0aa88aa00aa88aa00a0808080a08080806666666666666666aaaaffffaaaaffffee00ee00ee00ee000f3f0f3f0f3f0f3f
  | 1, 5 => 0xeac0eac0eac0eac0aaaa8080aaaa8080f0f0f0f050505050ffffcccc0f0f0c0c5555aaaa5555aaaa5f7f5f7f5f7f5f7f00330033003300337777777777777777
  | 1, 6 => 0xfffcfffcfffcfffcff00fff0ff00fff0ccffccccccffccccffffff00ffffff00ff55ffffff55ffff003f003f003f003fff005500ff005500aa00ffffaa00ffff
  | 1, 7 => 0xffffffff0f0f0000aa00a000aa00a000ee000000ee000000ffffffff44444444aa00aaaaaa00aaaaaaaaafafaaaaafafffc8ffc8ffc8ffc800ff00aa00ff00aa
  | 1, 8 => 0x5555ffff5555ffffbbbbbbbbbbbbbbbb0000555500005555ffffffff7777777700aa000000aa0000ff44ff44ff44ff44aa80aa80aa80aa80ffffffff22222222
  | 1, 9 => 0xffffa0a0ffffa0a0f300f300f300f300ffffffff30303030ffffffff111111110f0f00000f0f0000cccccc00cccccc00aaaaaaaa222222225555444455554444
  | 1, 10 => 0xffc0c0c0ffc0c0c0f5f5f0f0f5f5f0f0aa000000aa000000ff00ff0fff00ff0fb0b0b0b0b0b0b0b0fffffffff5f5f5f58888ffff8888ffffff55ff00ff55ff00
  | 1, 11 => 0xff00c000ff00c000b3b3b3b3b3b3b3b34c4c4c4c4c4c4c4cfff0fff0fff0fff0cc88cc88cc88cc88ffddffddffddffddff00ffaaff00ffaaffccff88ffccff88
  | 1, 12 => 0xaaaaa8a8aaaaa8a8f3f3f0f0f3f3f0f0eeeeaaaaeeeeaaaaff00ffccff00ffcceeeecccceeeeccccffffffff00550055ffff00aaffff00aaffff3333ffff3333
  | 1, 13 => 0xffffffccffffffcceeccaa00eeccaa000000eeee0000eeeeff00ff0033003300fafa0000fafa00005050505050505050ffff5555ffff5555d5d5d5d5d5d5d5d5
  | 1, 14 => 0xddddccccddddccccffffffff03030303ff00a000ff00a000ffccffc0ffccffc0cccccccc44444444c0c0f0f0c0c0f0f0ccc0ccc0ccc0ccc0f0f5f0f5f0f5f0f5
  | 1, 15 => 0xf0f0f3f3f0f0f3f3f0f08080f0f080802200220022002200a8a8a8a8a8a8a8a8ffff1111ffff1111f0f0f5f5f0f0f5f555555f5f55555f5f0303030303030303
  | 2, 0 => 0xa0a08080a0a0808000330000003300007777000077770000cceecceecceecceeffc00000ffc00000ffc0ffc0ffc0ffc0aa008800aa0088000f0f0a0a0f0f0a0a
  | 2, 1 => 0xf4f4f4f4f4f4f4f4ffffffff55550000ff11ff11ff11ff11ff00ff33ff00ff33a2a2a2a2a2a2a2a2f7f7f7f7f7f7f7f7ffffffff00003333ffff00000f0f0000
  | 2, 2 => 0x3333000033330000ff05ff05ff05ff05fffffffff3f3f3f3ccccffffccccffff0000cccc0000ccccff008800ff008800ffffffff000f000fd0d0d0d0d0d0d0d0
  | 2, 3 => 0xf2f2f2f2f2f2f2f2ffccffffffccffffffffffff00000f0f4444444444444444ffffffff33330000aa00ff00aa00ff0000000f0f00000f0fff88ff00ff88ff00
  | 2, 4 => 0xff888888ff888888ffffffff0000555500fa00fa00fa00faff880000ff880000ff003300ff0033005555505055555050ffaaffaaffaaffaa0f0f0c0c0f0f0c0c
  | 2, 5 => 0x3300ff003300ff2a2a2a2a2a2a2a2affeeffeeffeeffee080808080808080800ee00ee00ee00eeea00ea00ea00ea0000770077007700771111ffff1111ffff
  | 2, 6 => 0xfafaf0f0fafaf0f0ffffffff05050505fcfc0000fcfc0000a0a0f0f0a0a0f0f05555777755557777f0f0fffff0f0ffff0000f0f00000f0f0fefe0000fefe0000
  | 2, 7 => 0xff50ff50ff50ff50dddddddddddddddd2222222222222222f0f0f0f03030303000ff00cc00ff00ccc4c4c4c4c4c4c4c400ff00f000ff00f00000777700007777
  | 2, 8 => 0xaaaa0000aaaaf1f1f1f1f1f1f1f100220022002200220f0a0f0a0f0a0f0affffffff505050500000333300003333aaaaaa00aaaaaa003030303030303030
  | 2, 9 => 0xeaeaeaeaeaeaeaeabb00bb00bb00bb000e0e0e0e0e0e0e0e0505050505050505aaaaaaa0aaaaaaa01111111111111111aaaabbbbaaaabbbbff00ff55ff00ff55
  | 2, 10 => 0xfafaaaaafafaaaaaf8f8f8f8f8f8f8f8ffa0ffa0ffa0ffa0ffaa0000ffaa0000ffffc0c0ffffc0c0fffffafafffffafac8c8c8c8c8c8c8c8fefefefefefefefe
  | 2, 11 => 0xfff00000fff00000ff33ff33ff33ff33fff0ff00fff0ff00fffafffafffafffa000f000f000f000fececececececececffffffaaffffffaafcfcccccfcfccccc
  | 2, 12 => 0x8888000088880000ffaaff00ffaaff00000000ff000000fffffffcfcfffffcfcffffeeeeffffeeeeccccc0c0ccccc0c00055005500550055fffffff0fffffff0
  | 2, 13 => 0xaaa0aaa0aaa0aaa0fcfcf0f0fcfcf0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x500802004050140211405040020b407014020440781412004070080200405034020040601402044060080200405008020b4050241000403014020440280408074030080200401814020440180802004
  | 4, 0, 1 => 0x78140204405014081a4078080200405008001a405004081940500400184050142e16405040020040a814020440500802044028042804401004001440280426044010042600405014020440284802004
  | 4, 0, 2 => 0x2874020440e0140204405014021e40e808020040e008020040d81402044
  | 5, 0, 0 => 0x1000802001828bc0424000694142a0100400a0a028b80200510014481616a8280a2c00801440021200456a0515004001451001452280028804e240089941e05008004aa0a0280034255100902e0d0b28800a2300889414051080400a20028043e1e5
  | 5, 0, 1 => 0x10008022805a8804801000e5440240084432a2002804083051781448040d28280a2a0081144031120e000a20028c46e005028c4021305a88004011b07d40a31008d400a20120040018510008020b1a28380a330080144009040a000a05190c402005
  | 5, 0, 2 => 0x2081462010028800a2402069440271200422a200285c2c405050c47e01002814623e00801440021e80400a2006804003451e0146201002880042400069440240081032a2002890221a51d8146201002828740100065440101202c34a0518804280b5
  | 5, 0, 3 => 0x501496010028801a4a00801440021200492a201200408185028cc0213002880902400845440052380400a0a0291802005100148428022880122800065440451202008a1c028040025505014020022290c0a310080144002210a000a200680450005
  | 5, 0, 4 => 0x1001402041a28280a2a0006944010008a016a2001090081a5280146201002880122427801440020080068a2002890024e51001402111a282854010006544027048a000a200800416345028cc02000a2880044d00811440481200408a202609002045
  | 5, 0, 5 => 0x60c402000ca95404240082d44005008a008a0a198041000510014a201022880040100151414310082c32a200282400535050086201002880042400949440101200034a2002890021e510008022800288004510080141e051500400a200280450115
  | 5, 0, 6 => 0x10008bc010028800a01130894ba051880400a202e090020b51000802002da880622400169418051880034a20028900259510008b00100283c0a310082d4400500810a8a0a028c4161a5100902e160ca8280a3100811440022b80416a051880400565
  | 5, 0, 7 => 0x5014026705a9540a310099944009040003ea2012000341853281448010228800401020d1440643180400a2002978020451001402043128804808001854400500810b6a20028900260510014b0010228800a4a00811440240082cbea202680400185
  | 5, 0, 8 => 0x50cc02000ca8146201001ad40a2a0e80400a2001004500451004002001a28800424009a9438051500400a0c0280400675100089a000d28809a010206545e050489000a0e188040019510014620134a8280a01001a1414020080068a2001090021e5
  | 5, 0, 9 => 0x10008020011283c0a3300801440053700408a0a0280400045028c4da010028280a330006944045010a000a20080045000510008480136288048040d065440052681034a0e028c4001a505014620115a88090240b859414050081068a20010043e0b5
  | 5, 0, 10 => 0x10008e60100288020570082d4400d008003ea5501090020051000848720b280c0a2a00801414271980400a202281450045100142e161a295420240082d438051880416a201200408715100c4480138288012240402d414050b80400a0a02804006f5
  | 5, 0, 11 => 0x3c81462010028800a780081140a3100800eea20029cc02045028c402760029540a2400811440052380034a200285c50165101d4480102288002001a06141c0500800cea203a0900204510008ae010028280a000d11144005008983ea200280408225
  | 5, 0, 12 => 0x28c426000d288048010f065414050099c2ca2002934021e5100142e4a0b2880480d0082d440020006868a2000810681951880426000ca880f663008114407a120044ca20008a0001851009002002fa8288a31040014405c1200400a200295c02045
  | 5, 0, 13 => 0x1000802041128800a010887d440021400034a1c028cc020051000450040ca880045100069414053f00400a20080043e0b510024fa080028800a040d0d1414050082c4aa0518804007c5051206201002800140200801040050480080a310080028195
  | 5, 0, 14 => 0xe014620100281402130019d440091202000a0e028c4023651009002590ca8800a010207d440051401034a2002944081a5100149a0136280014050081100a310005034a20028903c1a51001448013fa88004010007d41805008004aa20010044c1f5
  | 5, 0, 15 => 0x100c5080100281462010020d41c05008004aa0a02a080200510008020029a88004240082d4400514000c2a05188040081502804001433a8180a2a00801440102b80400a053f004260051020048010028143a31008014aa101200400a203a13402005
  | 5, 1, 0 => 0x1001402280f28280a8e00801440091202022a20012340200510230480145a8800a8a0081144024068042ca2001004081f5100cc480044a88110240089944002120050ea20010900286510014021e1a280c0a31008014400500a1400a200280408535
  | 5, 1, 1 => 0x1001408220d2880049300801440023e80400a0f188040019510014fa0108a82862000d0654140518804d4a2f0109002005060152401002880020411065440054680408a20028c4489151004002000fa8800a091402d44090120046ca8f028c402005
  | 5, 1, 2 => 0x1001534010fa8800a0102259440994c00400a6502890021e5060145401002814021300095440241f80408a200285c3e1651001526010228800a010025d41e051880034a0a028a8020b5178144801022880040100259440951200416a200489000945
  | 5, 1, 3 => 0x100093c010faa74042400801414050480400a0f028040067506014620105a8280a003386940a310080138a200126c02005050147401002880480d0081141405189c82ca0500800282550500400670ca88002000f861440051200422a2008090020b5
  | 5, 1, 4 => 0x1001402220f2880480105861438310080032a20028c448a35100cc02a20fa8280aa1008014aa331200516a9d02890020451000802005028280a2e0082d41c051500400a20010003e1a5100093e0100288002040f865440054d80408a20029b8021e5
  | 5, 1, 5 => 0x10008480b0d28812a2400801440050081080a0e028c4020b51781462a60028700a31000694400500a943ea2001134020b510008480108a880040100101440050084548a200280408a0510014081f0d28800a9f00811414054900400a200282450005
  | 5, 1, 6 => 0x500400250ca88066010fa2d44009010a000a2002824501151001402045528280a24008114380500800cea20080900200510090020808a8300a3300801414021200400a0a0280400a9505014660105a8800a240baa140a315380400a0a0280802005
  | 5, 1, 7 => 0x801208000d1418051880400a051500426005560146201002880480d00069440311200556a0a138c402365
  | 6, 0, 0 => 0x1001462011b101840051200400b26100153c010f89584005199cc020061001562240082d840240080160196100c448721f8598400557804500062a81466240080180020028902e16510014662439059840051889002ae60501462010005980a31122b4020b6100153c8e0087d84005188043e0b6
  | 6, 0, 1 => 0x10014480105aa5840050007c34256100153e010009585e0512000ce1a61001442010007d840051500400536101e80a24008118400518890026c6100146657008018400501090020b61001448b5008018403112004007161001448011599d840b401090020061009c5424008d9840055989002006
  | 6, 0, 2 => 0x10014622400ae9840055c89002006028c40213000d18400516004001f6102d00a240081184005049f402006101ec66630080184005008d8ce1f600080480100061440051200400b86102dc04240080184005008006868605014620100151840050099c16346100c4842800065840b61200400196
  | 6, 0, 3 => 0x100140228001a184005008a0ce0b6100156e240081180020011340200510208480104001840240099c2c196100cc02001a065840751889002006100907ebd00801978051889002006101d06224008018400518a7c026a6100a804010007d840240080176196100145c010007d840051894450006
  | 6, 0, 4 => 0x10014480d008018140518804005b61001454010207d97e051889002006100147424008018403312004008b6100144801432a580a3100800283461781462000d0d1840051895c0200610014480115af9840240082c4a196100146201158d184005150900287610014542400a19840050080080256
  | 6, 0, 5 => 0x1001448010030d8400525890e416600080042400069400201200408195100140200020d184033008a0001961001448670b069800200293402045000380a31008014400561090020b61001466000d0d1840051523402006100140228003059800518890020061001462010594d840241fa8402006
  | 6, 0, 6 => 0x10008487200801840271889002c761001448016319d85e0518944001a61001448010007984005259e002006000280a3300801440051202c342561001442240082d84031120046cc56620146224008018400518804502b6100142e01000d1840271089002366101206224000698400500800686f6
  | 6, 0, 7 => 0x100a804240082d8400517090020b61001484280019d84005000688834610014622400b218002002890081a5100140228000118400516090020b6100146628000698400519944001a61781462010007d8140512004002561009c6601000d1840451202000676100e802000f86585e05188a0001a6
  | 6, 0, 8 => 0x100c4a201000658400528b3802006668146224000699980518890020060501462010032d84005150919400610014487200811840051228402166101ec042400801840050b80450006028c448006486985e0515090020060501462010006984005008a0006f610014622400225840311f804001f6
  | 6, 0, 9 => 0x1001462d3000699a455028c402006101ec0a24008118403112004106a61001450000d11184005288003444610014540100259840311200400d16100cc4801278018400568090020b6100084801000d9840271980450006100a8483f00801840cf188046c1f610014549300801840054909002006
  | 6, 0, 10 => 0x102200424008018400523004001f6102084801000658400518804082261001448011b0118aa3112004161961001402366a87d84005188a0001a6100146251000698403100800a81961001462720b1018404812004006761001402000f9118404812004ce166101146208000d1840056a09002006
  | 6, 0, 11 => 0x100144801002a58aa0518890161a610014122400845840056c890020061009c6624008d984005188003454610015b0240080184045188205000610015ae01140018400501090020061001462d60082d85e0518890020b6100142e4a008018403a1200416196100c4ae01058658400508090020b6
  | 6, 0, 12 => 0x100c402002d86584005188052c0b61001454246d80185e051200034256000800401000d14400525804001f610015b4240082d840055b9340200610015042400069840312c004001961001402670b0d18400519804005361001448011589584031120fc020b6100240424008018400518a4c020b6
  | 6, 0, 13 => 0x1001402283385984005288040067610014625800069840274109002006101150424040018402a008003e19610015be01140018400518b78001a61001402360f89580005188042600510014549b00801840050082c6825610014620100375840051895c161a605015b83100801840481880400346
  | 6, 0, 14 => 0x4e8144801002a5840057209002006100140228058958400518891c6166101206201140018400515278021f64e8145424008018002001004500051001462000d16d9c405188900200610014480102079840e112004006f610014480105911800200280408345103806624008018408e1200400196
  | 6, 0, 15 => 0x100c44801350658400518b98001a6000800a01140114403312394020062a81448013382d840051500400a06100151c24000698400500800ce546100244801040018143100800681961001584240080184005150003e1a610014549f008018400523090020b6000146201000514002002890021e5
  | 6, 1, 0 => 0x100c44801003b584048188900236617815d824008018400518bac021f6100cc02080007d840051895c02ea6103a4622400a2d81405188003434610014122414001840310087c161961001462e80082d8400504890001661001496240082d8400218804001f610014ae013382d840051889002e76
  | 6, 1, 1 => 0x17814662400801840021200400a9605014629e00801840ef01090020061001402003396d8402a1200416196100140200020898400518890d41a610014622400a1d84005188900286610014b0010019d8400517090020061001448ee0080184045120200025610014544d0082d840051500400406
  | 6, 1, 2 => 0x100c402f2000658402718890026a6100140424008118400515091e2006101146224041a98400518805441f6100cc483f008018aa0518890028b6100150401000d18400568090020062a8146201058d1840051887c161a610014629f0082d8400518804081f6100148428000958400518bc002006
  | 6, 1, 3 => 0x10015040114001840057a090020061009c667300801840313980400196101204801000958aa0518804500b6178144801001118aa311200400196100c448720b065814051509002006101ec6263008ad840051200408a96103bc0a2400811840051980400966028c448017982d8400515090161a6
  | 6, 1, 4 => 0x101206224009a98aa0518890001a610015ea010007d840240019c34196101146224278018400512004d4676100cc48010402d8400518b5802006100e84801000658400218890020b610008480104001840022109002006100c4ae01000658400508090020061001462012002d8140500800ce346
  | 6, 1, 5 => 0x10014622400be5840051200410046100146257000698400521090020461001402000f9a184005188a000f861001462247b82d840056d09002006100151c01000d1840050099c3e0b61002448010006584005189cc001a67b014622400801840051189002046100c4483f0080184031120fc02166
  | 6, 1, 6 => 0x103ec622400801840054700450006100c44800448658402e1200416196101ec62630006984033008003e196100141224000698140518890020b6100146263008ad8402e08090020b660014622400069840051895c021f61033c6224008d9814b4028c4020061001462fa00801840051d090001a6
  | 6, 1, 7 => 0x1009c1224008018404818bf8020061001448000d3f58400523090020060e0146201000d185e05188003e1a610014669e0087d8400512004cefc6100c4001a1a065840052880400256100146201350d18400518804561f61001448c63386981805188900200610091420100065840311238c10006
  | 6, 1, 8 => 0x1001402000f9bd8400539804006761001448a100069840051500400306178145424000698400518bfc020062a81448010019d84005121c8ce1661001402000207d8000a18804001951001462010fa2d8400517090161a61001466000f8698400519a7c02006100a80424008118400515090022b6
  | 6, 1, 9 => 0x1040848010006584005150046c1f6100c450000d065840052b80400676100c4a2000d0658aa051200416256000800a01020894400528b38001a6100146201141a984005120040018610014480135405840051880401006100142e010007d8400500800a825610120622439059840051500416346
  | 6, 1, 10 => 0x1000848010006593a051889002006101ecc6010019d84005008a000b2610014001f0d1118000f028c40200510014044d008018000a028c4001a5100146201142b9840052b804162561009c66010007d8400581004500b6100144801059a18400518ba00200610016062400801840052589002006
  | 6, 1, 11 => 0x1000400671a0658400212004000b6100144801004198400581090001a610014b00100095840240080152196100150424009a984033120041619610364480100065840021213402006100c4480100415840052680400a96050146272008018400515004500b610014490400801840051980400406
  | 6, 1, 12 => 0x100147401000d18400515090001a610014042400069840051200408196100161a24008018147b028c402006178146224058698400586090020061001462010042d8400518c28020068481462240080181405840c4020061001462013541d8400500800b62562a8146201000d184005189c82c346
  | 6, 1, 13 => 0x100141201000d18aa051880450006100144801059bd84005189c850166100045000338658140518804003661001400670d0d18400512004080b68701462240082d840051200034a961011462080007d8400519890161a610264042400801840051213402046028c448017980197e051880400346
  | 6, 1, 14 => 0x501402001a0958403100800a61961009c66240082d840051d00450006101180424008018400516090022b6103904801000658000a02804006751009c0424008018400518934020b610014630f0082d8380518804005b6101145424040018401018890020b61001448170082d814051989002006
  | 6, 1, 15 => 0x10014120114001840050099c3e1661001448013509584005170041634610014480100099a2a2f028c402006100c449140044d840051202c3444610122242400801840e019890001a6100145000338698400528800ce1a61001462010fb1da220518890020061001463100082d840051510850006
  | 6, 2, 0 => 0x1038062240045d840050087c162562a81462570082d840052580400406100cc4801003158404818804001f61009c62241b069840058b090020060008004010007d4400550804003461009c0a240081184024000684a196100844801000658400518891ee006100a8480100061840021200400186
  | 6, 2, 1 => 0x100144224000698400517004500b61001454240092584005189c8b0166100b84801000658402a011340200610016302400801840481509002006100146273008d98402c12004001961001448af008018404c15090020062a8146224008d98402e0809002006100152401000d18400518800a61a6
  | 6, 2, 2 => 0x100145c24000698403100a883e196000700a310080145e0576090001a6100145824000698400515134020461033c66010007da360518890020061009002008d0658002004890100051001462421402d840052589002046100154201140018404518890100b6000800a010207d440313180401196
  | 6, 2, 3 => 0x1009c48011b19d8400549004005462a81448010009584005121c82c2561000a42240080184005188040120610014631f0080185e0519890001a6100140401000d1840058f090020068e8146224008018400512004cf1c6100146624008ad840054809002006100a80424000698402a1200408196
  | 6, 2, 4 => 0x930146224008018400515090081a61001448010049584045010900200610014ae01000958404818890020b6100164824008018002001090020b51001466011b07d8400500800ce536100084801000d184005398040025610016462400069840050080068a9610014622400c89840051980416346
  | 6, 2, 5 => 0x1781448000d1118400519804500b6100c5260100065840051200400116100144801020d18400550960020061004048010002d8400590890020461001454011400184005010045000610014480100305840051514402006100c44801004a185e311200400196100164e240080180a311200426006
  | 6, 2, 6 => 0x28c448010005184001000d04a19605014543100801840051200401296100e848000d0658400541004001f6100c402004b065840021889002046100146224008ad8aa05188043e0b6101140a2400811840021200450006100140228002a5840021200400166101ecc60100095840021200400266
  | 6, 2, 7 => 0x100900200220658400512004012b6100902e0d008018400512004500461001448010001184031120fc001a6100144801020598400518a4c001a6870146224008018400512004082662a81454240082d8400595004500061001454010015184027188046c3461001518240082d840051880400306
  | 6, 2, 8 => 0x101184801000658400518944020b6104b40424008018402718804503661011466240400184001140004a19610014630f00801840050006868256100cc480100251840051080400346100146201004b18401018890020061001462004b06980020120340200510014481700859840051515c020b6
  | 6, 2, 9 => 0x100151c010007d814051880426006100c66024008018402a0100400346100145c01000d184005151780200610014480133aa18400515004005b6100145801000d1840051990850006000280a01000954400512004012f6100144801000b5840051516002006100146201004b984031120049e366
  | 6, 2, 10 => 0x10014622400ccd8400541090020b6100cc48010044d8403199004013161012c4801000658400523090001a61781448010019d8aa051895c02006100146201059518400596890020461001450000d09584005108045000610014bc01002a584005288003425605014620104001814051890802006
  | 6, 2, 11 => 0x1001462013507d84045230901000610014020033a59840056b89002006100c53c010f865814051880400146100a80401140018400517004500061009c48011b355840481989002006100144801002c1840051500408346100a89a0100065840241f8040067610014580114001840310080268196
  | 6, 2, 12 => 0x100e802001a0658402a12000341961001463370087da6c051889002006100145401140118400515090026a610014544d000698400518804165b610008480100069840339a890020061001462580082d840310007c34196100c53e0100065814051500400346100145424008798400525890001a6
  | 6, 2, 13 => 0x100144801004ed840311f804003461001462019d02d840051200401396100145c570082d8002008090020b510014629f0006984005150043e0b61000848010001184005121c942166100144801002ed840311200401386100c448010006185e0518804003462a8145c240082d8400518a783e1a6
  | 6, 2, 14 => 0x178146251008018403a008a000196100146224009258400515090026c6100c402002006584027120046c256100a84801001c5840021893402006101206224008018400518802161a6000800424008014400512004081a61013062240080180a31124f0001a6100151c240082d800200289002115
  | 6, 2, 15 => 0x10014624d008118400500800883461000400670f86584005188927d1c6000800a2400811440311f80450006100146224634f5840051500400226100c448e5008d9840051205c020461001466510080181405188041634610114629f0400185e051880450006101140a2a140018400500800a6256
  | 6, 3, 0 => 0x1001474010007d840cf1989002006100cc48080006984075150900200610015182400801814051880400196101d0542400801840311202c341961000862240006980a311200400c96100c4480102065840482589002006060146201000d18400518800801a62a81462010007d84005189c83e166
  | 6, 3, 1 => 0x10370042400801840050019c3e1a6100153e010019da2a2f028c4001a62a81466240082d8140518804000b61001448010018584005151cc02006101d44801002a5814311200400196100146601001518400523004003462a8145424008018400515090e4166100c402081b07d840054f004ce1f6
  | 6, 3, 2 => 0x100167e240082d80020028245000510015b824008118407b1518c02006100148c0114001840051205c001660501462240006984005258040034610014625100801840051995c020b6100146224020698400504804001f61001402280011184005120040822610014a20100111840051515c02006
  | 6, 3, 3 => 0x100146201001518400550804001f65e01462240082d8400500800ce4061001402670b1018402a00800681960509c0a3100801840051894401406100145c010f82d8411e12004001961001466010016d818051880400546100c47e5800801840054d090020061001462011b259840051996002006
  | 6, 3, 4 => 0x10014631f000698400515000343461001474240082d8403312004168b61001462570082d85e0512004002561011462240025184005189cc020b610016060114001840052580450006104080228000658402400800d01961009c6273008d98404818804004068d814622400069840240099c16196
  | 6, 3, 5 => 0x50146601000d1840311200456196101ec62630082d8000a028a8020051001402004b0958400504890020b6100c448080050984005810a0001a61001448000d1a1800200109002045100144867058698400518805bc00610014427300801840241f80400256100146201a087d8402a008a000196
  | 6, 3, 6 => 0x100cc48000d065840330082000346100149a01000118400519890026a610014542800069840310082c68196100084863008018400515144001a62a8145c2400801840024f09002006100086201000d185e31120003419610014625e00801a860518890020b61001462010016d814051200400676
  | 6, 3, 7 => 0x1001402000faa5840311200545476100146224158698402400800de1961001462019d00184005198043e0b610014634600801840051715c02006000802024008014400512004014561009002000206584031008d83e196101140a24338598400501004001f610014620100511840051500408226
  | 6, 3, 8 => 0x100cc02081400181405908c402006100c402280586584002188045000610014620b0d0d18407b1618c0200610014486300811840331200544006100153c24008118400518b9802006100146201020d18403126804001961001448a10082d840054127c020061000848010007d840240b80400196
  | 6, 3, 9 => 0x1001462240b5299a455028c4020b6051140a3100801840050489010006000280a310082d440051205c001a6100146224392a18400512004081f61001448000d1bd8402400068881961001462240087984002122600200610014622400d2584005a4090020061001448000206984005188d83e1a6
  | 6, 3, 10 => 0xe01462240080184027188046c1f61001462010053584005188a0161a610004001f128658402719890001a6100146251058698000c028c4020051001462011401184005188043f4c6100144801002958400567090001a610014c824008018400518890026a610014624d000698400518890034b6
  | 6, 3, 11 => 0x10014494e000698400581090020b6
  | 7, 0, 0 => 0x1001466240080032e20028c4487200069c407b1889002000cb8800a31008003e16710014622400b2800e2015008622400801c4005170c448010038808a051509002007000800a2a1200416c20028c4480100505c40051509002001a38800a314f004500071001455211200400e2018890e40100065c4045028c402000fb8004005188043e0b6
  | 7, 0, 1 => 0x100146224000d834e20028c44801058d1c4005908c4480105b8004005189cc02006001540a311200400c205a0146201000d1c0020028c448720b3000402400800ce196101ec0a311200034e20028c69e0114001c4005150c448010238800a3312004000b7100c44801000d832e20028a8480114001c40051509002000b38819e0518804001f7
  | 7, 0, 2 => 0x1009c6224008006ce2002890e4010019dc00203d8c4c601003000400504890020061009c0a331200400e20028c4480100531c40b4028c402280038800b2d15090020071001462240080238e00100144800338698403a1889002000cb8800a31a809002007100146224008d83ee202281462240082dc0020028e8480100300040051895c02006
  | 7, 0, 3 => 0x800a310006868c20028c4480100251c400512004001f12b800400517090020b6101ec0a2400800cee001001466010007d840311245002000cb882a4051889002007100144863008004ae2002a78480100095c00201880400340cb0800a9e4709002007100146224008a016e20028c448016d801c400518890021605b8800a3112006a2007
  | 7, 0, 4 => 0x100146272008a000e20028a8480100011c407b028c402001a380040058109002006000800a311400034c0010014625100069840051889002009eb8800a2a12004001a70000014051880400a2002918622400801c4005189c802001a38800a31008003e1a7101140a311202000e00100c40228000658400512004003633b882a6051889002007
  | 7, 0, 5 => 0x100146224008028ee203d814620114001c00200280400671a30808a051989002007000800a240080152c20150c4480100065c0020028cc480105b0800a311200400a871001454312680400e2024014622400801c40051989002001a3800400501090020061001642314980400e20028c402001b0d1c400518890020089b8800a4b1889002007
  | 7, 0, 6 => 0x10015b82a1200400e001009c6224008d9800201200400250cb0800a313916002007000800a0114000cec20028c4480100465c40056e0c402000fb8800b5518804001f71001454311200034e20028cc480114001c400518890020b0d38800a33120040016710016a8311200400e20028c40228000d9c40051889002f10038800a319a89002007
  | 7, 0, 7 => 0x1001463321200400e20028c4480100151c0020150084801003000400517090020061033c0a311200400e20028c6ac2400801c40051889010000d38800a3121090001a7100144872008004ae20028c4a22400801c002002890001a12b0800a24008006cd57103a40a311200416e2018890020800065c40312109002000cb80040051880400536
  | 7, 0, 8 => 0x1001454310080068e20028c6b4010007dc5e051889002000d3882b205188900200710014629e008003ee00100145424008118400512004003612b8800b2d18890020071001462571200416e20028c4480105ba9c4045028c53e010038800a31ac090020071001463571200400e203d814480100095c40052589002000b38800adc18890020b7
  | 7, 0, 9 => 0x800a314980400c2002d74622400801c4005ae0c448010038800a3112004168b7100146224008022ee20028a848010007dc4005188900200adb8005e0518890020060008074240080032c2002c08620114001c400512004100033b8800a42120040067710014622400800b6e20028a8486300801c40051989002000d38800a2a4f09002007
  | 7, 0, 10 => 0x102d00a31008003ee20028c448630082dc400518a78480105b8800a3112000341971001462240080196e20028c40208000d1c40051890802001a38800a317589002007000800a01000d04ac2018890020005865c0020028c402004b30800a2400800344471001462010005880e2002d78622400801c4005150c402280038004031120fc02006
  | 7, 0, 11 => 0x101140a31120002ce2002adc542400801c4005188900200a13881d2051889002007100146201040a000e20028c4840114001c40271889002000cb80040052309002006102d00a2a1200400e20028c4480151001c400518890021f05b8004005008a0002561011462240082000e20028c448000d501c400518890000b0d38800a311200400047
  | 7, 0, 12 => 0x1001462571200400e001001462000f86980020028c53e01003081680518890020b71001448010019c16e2002d54622400801c400518890001a9eb800400518a78021f60008054240080032c0010014544d00801840051200400670cb880622400800331370008062010007c32c2013814622400069c00200292c48010030800a243928402007
  | 7, 0, 13 => 0x1001462010002c68e201889002001a065c0020028c402002030800a331218c0200710014669e1200400e201381448010019dc41211889002000cb880f60518804001f7100146201000d032e20028c44801000adc400515090e4010038800a31124f8020b7101ec0a313180400e001001454240006984005189c802000fb88062240080033477
  | 7, 0, 14 => 0x800a311200408c20028c448000d0d1c40051509002001b3800400500800ce1f61001642311200034e20028c4022800065c40051989002000fb8800a31008006c1f7101ec0a2a1200400e00100cc4801040018400512004100012b8800a3112004008b7100148424008004ae20228c4480100065c002018890020b0cb00040021889002006
  | 7, 0, 15 => 0x1054c0a31008a000e20028c4495a00801c4045138c448010038800a31120a0001a71001462240005834e20028c4a22400069c40319909002000cb8800b5f18890020071001462243900416e000501462240080184027028c402001a38808a0518890001a7000800a311202c34c20028c402280002dc40311200450000cb8806224008002c197
  | 7, 1, 0 => 0x800a2a008a000c20028c448010031dc407b028b0480100380040058100450006000800a2400800d0c202281448010019dc002002890026705b0800a2400800ce347100146224a780400e00100145401000d18400518890023605b8800a31120049e00710014622400801f0e2013814620114001c40051889002c6003880f60518890020b7
  | 7, 1, 1 => 0x101140a310080068e201889002000d065c0020028c4020b1a30800ab718890020071001462240006a2ee20028c4480100529c002f028c448000d30800b2118804003471001448010002c4ae00100146224008ad840481889002000b38804e05188900236710014480114000cee00100cc480100065840051200400250cb8800a2400800ce167
  | 7, 1, 2 => 0x1001454021200400e201889002a200065c40051880400161a380040051893402006100164231008a000e2018890e43f00801c40e0028c4480100380040051205c020061001466243900400e00100144801001bd84005150c402000fb8800b5e18890001a7000800a240080008c001001462011b07d84005188927c01003800400519890001a6
  | 7, 1, 3 => 0x101140a821200400e20028c4487200859c4160028c448010038004005008003e256100146201140002ce20028cc4801000d9c40051880400342a38800a311239402007000800a240006888c203d814662400801c400515090020054b881de051509002007101140a31008a000e001001462011402d80020138cc48010030804e051200400257
  | 7, 1, 4 => 0x100146224008d82ce20028c4483f00801c40051895c020005b8800a3100800685b71001448010019c34e001001462421400184005150c4480105b8800a3a12004001971001454240082000e20028a8842400801caa0518890020005b881b831120040019710014622400802c2e0010114622404001840051880410000fb8800a3121004001f7
  | 7, 1, 5 => 0x100146201000d196e20028c448010402dc400518908480105b8800a3a18890020071001462010006868e2022814480100095c002002890020b12b0804e05189cc020070008090311200400c200289002001a095c0000100084801002800400512004ce166000800a330080068c20b1814622400801c40051889003620038800adc18890001a7
  | 7, 1, 6 => 0x100c448010007c32e20028b862240082dc400518804001f0cb8800a3112004006a71001462248a00400e2018890c60100065c40314f09002000cb8800a3112004016571001462011400034e20028c4a20100069c4045028c448013538800a24008a000257100144801000584ae20b2014622400801c000010014480102280040051980450006
  | 7, 1, 7 => 0x1001604311200400e201381462010007dc40051889002007e38800a3112318001a7001540a311200416c2002b706201000d1c0020028c402002a30800a31120003e1a71001454240080016e20028c4486300069c4005150909a010038800a314f090001a71001463371200400e20028a8480100065c0020028c4a2010030800a31008003e0b7
  | 7, 1, 8 => 0x100c448010006662e20028c44801002a5c40ef028c448010038800a3312004100071001466421200400e00100146258008018400518890020b0cb881683112004001971001404311200400e2002b70620114001c400518890020b8e38804e051509002007100146224390002ce2002d98622400801c400518891c60100380040051895c020b6
  | 7, 1, 9 => 0x103800a311200034e20028c53c01000d1c40052309002080038800a2e12004000b7000280a310080068c201381462240082dc400518da048010038800a3112004016771001448010019c3ee205a014622400069c0020028a802000fb0800a24008003425710014486300800cee20188900208000d9c40054f090020033b800400518804005b6
  | 7, 1, 10 => 0x20028c4480100315c4005188900200b4b8804e0510890020070008062240006832c2002c8462010007dc0020028c44801353080f60518890022b7
  | 8, 0, 0 => 0x1001462243180400e20028c53c2400801c40056e0c448010038800a3112004001a7000800a331200400c20028c4480114001c40051889002000b38808a051889002007000800a311200416c20028c44801000d1c4005908c4480100380040051509002006000800a31008003ec2013814622400801c400518890020005b8800a311200400197
  | 8, 0, 1 => 0x40051889002080038800a312109002007000800a24008004ac20028a8622400801c0020028c4022800300040051880400346000800a2400800cec20028c44801000d9c407b028c448010038800a31121c802007000800a311200034c00100c4480100065840b4028c448010038800a3112004001f7
  | 9, 0, 0 => 0x40051889002006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x198000001803fffffc35c0f17ffe224fff421100066034a2d6a8ffffff0c403c13e48893fb10844a92224dace63b01b664b4eed6aa
  | 0, 1 => 0xffffff2d71bc5ffffffcb1d2f57a92224dac42113fffffc2100804f9266d2c44a557fffffc31c0f07f92224fece63b2a488936b10844
  | 0, 2 => 0xa93ba4dacf7bb00000034a290a8ffffff000018001b664800c0602a9222408402013e4ff90b106f04000000d28a42a3e48893f110844
  | 0, 3 => 0x61810d38b42a3ff99fcb5d2957f93fe40c403c13fffffc00c0602ffffff2d74bd5d5b776c94c6713001ddb000bdeec1b776c04ef7bb
  | 0, 4 => 0xfffbb6ffff7bb80000034a000000fc03f03f003ff38f0e3ce3f0f8ce3db8f38fdbe00060034a2d0a8f03b80fc0f7803fffffc0000000
  | 0, 5 => 0xffffff25319c4fe4ffb7f13ff5556c45b2530844fc0f803f03f80006d810d3bb42a3e4ff93fb3ffecf93e24fecfe3b22080834a390e8
  | 0, 6 => 0x98e1e3d6be5fac1b00034ec0000a9222408442110c70f1c31c0f07f02200fc042003dbff4830c0f02f03fc0fc0ffc00c40f103100f04
  | 0, 7 => 0xafe224dbf421133bf6e800c0602ce3830f38f43a3fffffc0000000ffffff0131180bc0ff6ff03ffbb56dddb253bdeeea4ffff6b16f57
  | 0, 8 => 0xd83de0f68fdfa3e4ff93fb3ff44ffe224fffe63b14077009006700ffffff0c70381bbcf8f3ef3f8fcffffff087038180000034a290a8
  | 0, 9 => 0xa92224dace63b00066034a2d6a8c83c20f28fc3a3ff8893ffd0844f03fc0fe8ffea220e0834a3d0e806d980d3bb5aa3ff8893fff98ec
  | 0, 10 => 0xff3e7dffcfe7f55b776fdeff7fbffffff2c44a554840810210080477dfdf2d71bc5c1860434e2d0a8defdfbf7bfdfefffeed831c0e06
  | 0, 11 => 0x6dddb03bbdeef3bf0efceff0fbffffff0c702013e48893f11084400c182003018095b000094e90a8001992d28b5aaa38e0c34e3d0e8
  | 0, 12 => 0x1980d00b58001b664b4e2d0a8ffffff2d74a55fe4f893fb3f8ecce2020f3840100000600000060006dddb01319c4c0060034a2d0a8
  | 0, 13 => 0x6c01203b002abfff9ffffff9ffef3e3c084020101866434e2d6a8000000000000001b00034ee90a8371a55dfcb66b43f00900fc0044
  | 0, 14 => 0xffcfe7f6a488900000000ffe23ffff4215ffc8893ff10844ce3830f38f43a2bfeedb6ffdeee001dc0000bdea01b11274ec2111
  | 0, 15 => 0xffffff2d75bd5fe4ff93f13ff04c82020f28e43a01b664804c4602fffe3cffffe3f3ffee93fffdeecffffff0844211300f003ca3f0a8
  | 1, 0 => 0xf926642c44a5101b666f4eed6bb8ee03bd3be43ef38878fce10743000000f7bfdfefc08803f03980006d99200000003e48893fb398ec
  | 1, 1 => 0xffffff0c303c0b00f603c03f600ce3c30f38fc3a3e499b7f112955f922242c44211338e083ce3d0e8000000d28a42a3ffeedbfffdeee
  | 1, 2 => 0x711fc42c41bc13e79fbcb1d2f57f92224fec421115b776c94ef7bbc63c10f38fc2a3c4ff13f13ff04500449f68ac6e7e4ee93fb3deec
  | 1, 3 => 0xce2020f38e43a33bf6ebceff6faffffff0130004fe499b7ff3f9fdce3c20f38fc3a320f683ca3f6e8ff3e3cffcfe3f3208083ca10040
  | 1, 4 => 0xaffbb60870381aa488934a390e8001980d28b58000000034a290a8affbb6097539181b776f4eef7bba03b80d80f7800df0f7c35c0f17
  | 1, 5 => 0x8839a0d28f5ba01b00034ee90a8ce3c3820048143ff889031c0804f93bb62c4f7bbbff9ffcb5d2f5706c01b0130004ffffffcb5d6f57
  | 1, 6 => 0xff3ffcffcffff3c0ff63f03ffb8afe224dbfe63b3ffff93fffff44f93ffffc4ffffc1f007c05c0017f02640fc04a40000776f402f7bb
  | 1, 7 => 0xffffff0c702010006003402d000a02200d8042003fffffc2110844001992d00b5aa81b674f4eed7abf83fe0fe8fffa03f00d80fc00ee
  | 1, 8 => 0xf93fff2c4ffffd5b776fdeef7bb00044900008447fffffcb5d6f5706c00003b00003e4ff93f13ff44001980d28b5aa3fffffc04c4602
  | 1, 9 => 0xfffa34ffff63b340f703d03f700ffffff21018043fffffc900211131c2040c702012a488936b3984406d9920131180be48890b110844
  | 1, 10 => 0xf82220fe8e63a3fcf8f3ff3f8fc000000d0000003c0ff0ff03ff03461c18f38bc2e3ffffffff3f9fd001ddbd28bdeefe4ff93f13ff44
  | 1, 11 => 0xf02200fc0e60015b776fdeef7bba9222408442113f8ffe3fe3fff8a02200da8e62a3e4ffb7fb3fffdf03fd2fc0ffeabe4ff93fb3ffec
  | 1, 12 => 0x6d810d3bb42a37bf0e3deff0f8affbb6dbff7bbbc0ff03f03ffa8afe224dbfe63b3fffffc0100055ffe236fff423bbffffffffd6f57
  | 1, 13 => 0xffffe4ffffffb2a4ee936b3de44001992000b5aabc0ff009006700cee020f3b401032090a08012050ffe66dfff4a557e499b7fb3b9fd
  | 1, 14 => 0xf92224fece63b3fffffc10c0703f03a00fc0f6003e4ff93fb3ffeca922240844211220f0e34a3f0f8a82220da8e63a33cf0f7cf3f0fd
  | 1, 15 => 0xce3dfbf38fdfef388083ce390e8001980000118001860434e2d0a8ffe66dfff4a55738f1e7ce3f1f9f927ef2c44bd5c43070c10c0703
  | 2, 0 => 0x60000d38a42a01b000004c0000ffe2242d742112bf88db6ff98eef82220fe842103e0ff83fa3ffe8000000d00a4000c70e1831c0e06
  | 2, 1 => 0xef3e3cfbcfe3f3fffffcb110844f03fc9fc0ffc47c0ff6ff03ff1306d992d3bb5aabfffffffffffffffffff00019c4fff889031c0804
  | 2, 2 => 0x56c00025300003c4ff17f13ff05fffffff7bfdfeea4ffff6b3ffff000000000a42a3c08803f039800ffffff0070001f2090a3ca3b0f8
  | 2, 3 => 0xcefdbaf3bfdbebe4fffffb3ffffffffff00001c0ea488902110844ffffff25300000007703402f7000001c300001c0fc0ff03fa3ff00
  | 2, 4 => 0xf02200fe8e62a3fffffc00021110ec03a03b003ebc08803fa10800f03fc0fc05bc03e498b0b112854f6ffd2ffbffea8c7081031c0804
  | 2, 5 => 0x6c01b013002ec1b664804c4602fffff6ffffffb800000000000000fc03603f003ba00e603403d6000fc03f0170015d40776c902f7bb
  | 2, 6 => 0xcefc38f3bfc3e3fffffc3100905ef2224fbc421101870634e2f0b8f93fff2c45bd5f38f7efce3f7fb001c18000bc2e3bf8893efd0844
  | 2, 7 => 0xf83fe8fc0ffd43e499b7fb3b9fd06d9920131180b38f0e084060100fc02403f003b2a488936b398ec0fc03c03f003f000776c0006713
  | 2, 8 => 0x1992000b5aab78f1e7de3f1f906c01201300008c30f0830c0f02ffffff2004814000776c000671306d980d3bb58011870608406010
  | 2, 9 => 0x8ef9b2d3bf5ba9407703d02f70021c38608703818c40914310090506d990d3bb5aa1401124900211106dddbd3bbdeefc0ff27f03ff11
  | 2, 10 => 0xcef9b2f3bf5bab38f0e3ce3f0f8f63fd0ff8ffea3db8803fed0800ffe224fffe63b3fffefbffffefe882020d28e43a3bffefbefffefe
  | 2, 11 => 0xfe2220ff842103dbff6ff4fff13fe3fe0ff8ffd03fbffebfeffffa01c0070070001ebce8d36f3d8ecfffff6ffffffbbbc8893ef398ec
  | 2, 12 => 0xd2800003dbff03fefff0000001b000002effff8f3ffff8fcfffbb6ffff7bbaa488936b398ec09002d00400157fffff3ffffffc
  | 2, 13 => 0x61990d38b5aa3bcf8f3ef3f8fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd9929ef85a2bfffffe7be1f8fffd100fff11003ff664bffe568affffff9ef87e3fff4403ffc4400ab6eff9adeefffff664bffe568a
  | 0, 1 => 0xfffffffff97e3ffffffe7bfbfffffd100fff11003fffffe6b61b8f00266d0006a5d7fffffe7be1f8ffffffffffffffead00026b40000
  | 0, 2 => 0xfffffffffffffead224a6b6128affffff9ef85a2bff664a7be168aab6eff9ad86e3fffffffffe5f8fffd992fff95a2bd24403f484400
  | 0, 3 => 0xce1810e30902000099b4001a975ffffff9ef87e3ffffffe7be168affffff9efefffd5244019484400002eff000eeffc00bbfc003bbff
  | 0, 4 => 0xffd992fff95a2bff4403ffc44000b403f02d003ff38f0e38c3e0f0fffdbaffffdbeb3860438c24080f49980fd295803fffffe0820080
  | 0, 5 => 0xffffffe7291203d2ffb7f4bff7500000000000003d2f403f4be400ffd910fff91203ffffffffffffffffffffffffffe28b0e2083a0f0
  | 0, 6 => 0x9aad38862e93c3ff4403ffc4400ab6eff9adeeffcc70f1c73c1f0ff49100fd211003ffff4a7be1f8af4bfc0fd2ffc00c70f1c73c1f0f
  | 0, 7 => 0xffd100fff11003fff6ea7be168ace1810e3090203fffffe6b6128afffffffff95a2bd2fffff4bffff002eff000eeffead00026b40000
  | 0, 8 => 0xdebd38e72f93c3ffff03fffff00fffffffffffffd5244019484400ffffff9ef85a2bbdfbffef7fbffffffff9ef87e3e2820420820080
  | 0, 9 => 0xab48929ad84a2bff6643ffe5680ce3c38e30f83c3ff4403ffc4400ffffd2fffffe2b38f0e38c3e0f0ffd992fff95a2bff664bffe568a
  | 0, 10 => 0xce3e7de30fa7d5524401949e470ffffff820ea7d4850b1c6341b0f75d3c77df17c3fff6443ffe4480debd38e72f93c3ff664a7be168a
  | 0, 11 => 0xb6eff02deefff38f0e38c3e0f0ffffff9ef87e3fd24403f48440031c1821cf0582952fffd94bffffffd992fff95a2b38f0e38c3e0f0
  | 0, 12 => 0xf49980fd295803ff664b8c24080ffffff820ea7d7fff4e3fffe4f0ce1000e3010000c7060873c160a00000000000003ff6443ffe4480
  | 0, 13 => 0xb401202d0022b38f9f78c3e9f5ef7eff9ad86e3fff664bffe568aab48929ad84a2bff664bffe568ace1a55e30926142d00000b40000
  | 0, 14 => 0x6107a5d6adbbfe6b6128affd100fff11003ff4403ffc4400ce1810e3090203fffffffffffff002eff000eefffffddb7ffded75
  | 0, 15 => 0x266d0006a5d7fffffffffff8fce3c38e30f83c3ff664bffe568afffd38ffff93c3ff664bffe568affffff9adeefff38f0438c3e080
  | 1, 0 => 0x266d0006a5d7ff664bffe568a8a2c38820e83c3384b1f8c05b0f000000652791c3d2ff03f4bff00ffd9929ad84a2bff664bffe568a
  | 1, 1 => 0xffffff9ef87e2bd2f603f4bf600ce3c38e30f83c3d2ddb7f49ed75000000000000033860438c24080ab6eff9adeefffff664bffe568a
  | 1, 2 => 0x75d3c77df17c3cc79fbc73dbf7fffd100fff1100152fffd94bffffce3c10e30f8203d7ff1ff7fff0fab48929ad84a2bff664bffe568a
  | 1, 3 => 0xce3c38e30f83c3fff6ebffff6faffffff820802000099b5841e975ce3c38e30f83c3fff6ebffff6fafffd38ffff93c33840038c04000
  | 1, 4 => 0xffffff9ef87e3eadbbfe083a0f0ffd980fff958033860438c2408054b76d6527b5d7ffffffffffffff4bfc0fd2ffc00c70f1c73c1f0f
  | 1, 5 => 0xfebdb8ff2fdbc3ff6443ffe4480ce3c38820e83c3fffffe7be1f8f00089200084a28c79fbc73dbf7f0000000000000152ddb5949ed75
  | 1, 6 => 0xffffffffffffffd2ffe3f4bfff0ab6eff9adeefffffff03fffff00f4bffffd2ffffc05001c034000ff4b740fd27b403d2fffff4bffff
  | 1, 7 => 0xffffff9ef81203d26403f4a4400f49100fd211003fffffe083a9f5f49992fd295a2bff6f5fffe5f8ffffffaffffffe82d00480b4008a
  | 1, 8 => 0x2eff000eefffff664bffe568a00266d0006a5d7ffffff9cbedf50b400002d00003d2ffb7f4bff75fe9990ff295a03ffffff9ca4480
  | 1, 9 => 0xffd910fff9120352f40394be400ffffffe3090203fffffe082008031c1001cf01002adbb026b7bb00ffd992e72912000099b4001a975
  | 1, 10 => 0xfebd38ff2f93c338f0e38c3e0f0f49100fd211003d2ff1ff4bff0fce1810e3090203ffffff8c3e9f5ab6eff9adeefffd2ff03f4bff00
  | 1, 11 => 0xf4bd00fd2f90037a64439ca44802166ef18d6edfffaffe3fcbfff0ab6ed29adeee2bffffffffffffff4bfd2fd2ffe2bffff4bfffff8a
  | 1, 12 => 0xffd992fff95a2b7af4e39cbe4f0ffd992fff95a2bd2fffff4bfffffffffffffffffffffffe08200f5ffd112fff1122bff4403ffc4400
  | 1, 13 => 0xffffffffffffffff6603ffe5600002eff000eefffd2ff0394a4400ffd100fff110000090a0001a070fff76dfff7b5d628b9f6083a9f5
  | 1, 14 => 0xab6eff9adeeffffffffe18a0480f49900fd291003ffffe3ffffff0ab6eff820ea7d628b0e2083a0f0aa2ef89a0eefc338f0f78c3e0f5
  | 1, 15 => 0xce3c38e30f83c33860438c2408054910065211003bd624bef6528affd100fff1100338f9f78c3e9f50026ef0006edfc4204001080400
  | 2, 0 => 0xce1810e3090200000000000000054910065211002adbbfe6b7bbfffe9100ff211003faffe3fcbfff0f49980fd295800c7060873c160a
  | 2, 1 => 0xce3e7de30fa7d7fffffe0820080f4bfc0fd2ffc03d2ff03f4bff00de9910e72912037afdf79cbedf5ffffff82080203ff44027bc0400
  | 2, 2 => 0x54910065211003d2ff17f4bff05ffffffe72f93c2adbbfe6b7bbff002eff000eefffd26603f4a5600ffffff82d8023e28b0e2083a0f0
  | 2, 3 => 0xdebd38e72f93c3fffffffffffffffffff82086e3c0099b4001a975ffffffe7291203d2ff03f4bff000002c700006c3fffff03fffff00
  | 2, 4 => 0xffd992fff95a2bfffffe083a9f50b403a02d003ebff4403ffc4400f49100fd2110000090a0001a070ffffd2fffffe28c70f1c73c1f0f
  | 2, 5 => 0x3f000003fdd74609f7c560afffffffffffffc850208634120a0b403f02d003ffd2f603f4bf60000002d000001d400bbfc003bbff
  | 2, 6 => 0xfffd38ffff93c3fffffe0820985ef5000fbd1000338f0e38c3e0f000266d0006a5d738fbff8c3fbff002c38000e83c3ff4403ffc4400
  | 2, 7 => 0xf4bfe8fd2ffdc2adbbfe6b7bbff5491006521100338f0e38c240800b403f02d003fe28b9f6083a9f50b403802d003c00099b4001a975
  | 2, 8 => 0x89200084a2b38f0e38c3e0f000000000000000c70f0873c1f0affffff820e83c00000000000000ffd980fff958011040018404000
  | 2, 9 => 0xfffdbaffffdbebd26603f4a560031c3c71cf07c3c0009140000905ffd990fff95a000000000000000ffd992fff95a2bd2ffb7f4bff75
  | 2, 10 => 0xffd992fff95a2bbdf2ebef7f2fafebfd0ff2ffe03ff4403ffc4400fffd38ffff93c3fff6ebffff6faab6cba9adecbebfffffffffffff
  | 2, 11 => 0xfe9100ff211003d2ff03f4bff00febfc0ff2ffc03ffffebffffffa01400700d0003fbdfbffef7fbffffffd2fffffe2bbdfbffef7fbff
  | 2, 12 => 0xab40009ad00003ffff03fffff0000003f000003ffffffffffffffffffffffffffffeadb0e26b7a0f000002d000001d7ffffe3ffffff0
  | 2, 13 => 0xfe9990ff295a03bdf0e3ef7e0f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 362 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 362 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 362 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 362 then wireAt i else 0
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
  | 5 => 244
  | 6 => 958
  | 7 => 495
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb0cf3d304428957
  | 5, 0 => 0x45801c7f456191ab42d844403eb463b03de30e9538e666bb376fcbc736ed69a5329c5d51318eba0e313ed6d331329b192e6ec8ff2c83a6232c15aab52bd1f2d52a746c572a301e282a2bb26329c20ac22856c3d6270928e426269d9325b93ba7252bfc11249c4414236147e7226a5e15210ce32821051301203616c71fb29b811dd1d9981da3c6571d0dd4f71ce000db1cb605dd1c151d211a7b6a901a4278ac19ad66541925811918e8310518520b4d16d95bdb164c19aa154ab2a5153782c7151a752614357602125b169d11f48d870f81af2e0c30dc6007ab927f065c8d2005c33d31056671e404a6731f0330787102dca1e001a2d4d000e12803009cd9d4
  | 5, 1 => 0x7a9593f8796e4f73788bd46477f80bc976db143676b105be76a3125075eed5ac75303f5a7500a24d73b59678705449ce7010a9ba6f4b65a36ef936eb6aea58ad6a8e2e3e6a1553fc69cea3626989df526974a3e7694657c2693bb3e567d6c153677061076767818b6758ffc16710c8b66366468762bfeab762bda74f6179506d610c56d7608e9545600907095ff690965bdde4985bcac5cc5a89cee159ea62a159aaa5e4594549d7593e9c8d592c261a55005b505473191f54405c8b54315f1653bf646553716051531ff82552dba9f652ca61dd51ea082a51950fac4e33e2e94dd52b3f4da8aea34ce8afde4cc709164b72b5304acaa53049a2aebc470ac0c3
  | 5, 2 => 0xc73f726fc704b304c674fda2c2d7d0b7c0f859d4c0a0f181c03d25fac03a4888bfaa9326bf1d50f5bd7d3e55bd5dfc41bcc5d773bcb3529bbbcdb6c7ba2def58b852e679b6b2d3d9b52107ccb17c9588ae7b4943ad0c438aabe97606aa8e205ba9844c0da8bf9dc7a7b0dec7a6f0e002a57ae554a53024e0a2b9e191a299a2cda2759362a22c9f60a12ef9189c00a54f9bcf38519b6234e49b1de6b59a648e9c99d74c6b97c2538c977e73aa94fb7b17945d9b1a930ce1ef92da885a8ea6b7068e4401ff8da3ce6a8d7cf8018b96ea328a79d4b987e9513486bf54f786254b548573626b7f563ee07ec276457e08b26b7cb940287c728e397bcb0cc97b537b85
  | 5, 3 => 0xff9222a4ff563f8afe5d9d16fdf47544fc34cf84fb835f72f88bd50ef72a0ac8f642c32cf56a6508f52616d9f4ef7fb0f4cad8f2f42bb2c5f3df7c8ff322c189f2662642f0daee6fef79153cee251534ee006e76ed47c8e5ed151213eb576d97ea1083f3e94c7d4fe7f834fce7abfe8ee55ba307e54d8389e3855092e12dca80e0425b52e02d7b78de83190dddee1dacdcbae616dbfae751da84eca3da282156d4ca58c2d16b2995d0bbb9f5d0b935e2cff0a29bce5c5fb1ce09dcebcc6287ebca2f7d64c95395c7c926381fc791f535
  | 6, 0 => 0xfb57c4d0fae788c0f64fdc40f39231c0ed48efb0eb9204d0e1ddc420e1bc7b70df47e850d7a66490d2483f40c76b2fc0c30dc600c12d1f90bee33e60bc7beb70b732acf0b33f61c0b0530bd0abd54ce0a762c270a65f1e00a25bb570a077844097f4255094d40790948e86f092abfff0905867808eb11d10866159708461754080d511707ff56970741db670718331806b6b95905eca6a305eb79380573298d0567fa51056671e404fff56604fcf8c604fa332103e46b62038a40a0034c940d023e5948022760e6021add3801f6cdcd01eed61c01eda1a001add9cb0185fdc001766d8101575cec00fc1f0500b03383009c6db9007eb388007770eb001d03d1
  | 6, 1 => 0x2079943f203f2ac81fe205301eef54901ea9381d1e9e8b601df4c9591d7550671cfe78c01cef07261cc996191c97840d1c151d211c05c4e21c0015e91bb2fd861b9f4d361b4bbe1f1b1539dd1af080381a679cc019f58fc019a55505196b4180196191a218dc913518a1f777185e1bcc17fb637317e5a7ad17c83a6f17b900e1170d28fa170861d3170095b516aa8d93167b58e815737464156ab8f715459a9614c746c7146dd678145b541c139d324412e6d71512b89e6212699398121b2f0011bd9e8d118950971184e4d2117a2f93115c12b210fafe6d10f5bbce10f52f2610ee966510d6ef02108dfb00108bbe6d10886d161042be7e10288a3b0feca8e6
  | 6, 2 => 0x2f0b22a42ee713392e9e1f372e7596672e1fa5032df8a9bb2ddd9a1c2d8b17562d7eac952d6929782ceb23a22c5b3a6b2c05dd8b2bde99f52b694f542b47ca5f2ac9d6b52ac4e6222ac299d12a9d0fca2a9abfe92a6c0b5e2a4abc0b2a1cd32229ed288029e3b2762979aac929676491292e56e7291eddde290e84e028d4d032288d1170288c64dc285c234b285367de283a5cab278f668c2709954426dc667f269ebefc2685ed6f2620b926261b04fb25f6380d23fdbfd123ed20eb23e77ca623d0a90e23a8da9422f803f722d74737227d680222616537225a76ca21ffcc3521fb607021df416521d6d25821d6aa3a21c8683521c731312104769e2090380e
  | 6, 3 => 0x405380cd3f9902a03f7d1b763f6a22b13f4b285f3f313b653ecda3643e5747c83e51fe3b3df25aa53da13db43d3317003cf05c6f3cbdbb513c92cbfc3c71c0f03c6b388b3bc9815f3bae98823b8728983b7a7d2d3b15fda93ad448a53acea5463a34dc653a071de939374a3b3928195538f7e1f9387b2ec538256ec937bbcb4237a5ab2f36e6415536e1ee5036d7bb9d3690e87b365cf87636535c573628eebb3628707535f5cbe435660ea4353b1f4f352e5dae34d6594234bf9fe8344b932d33d0eb463395cf303376f899325daed93258c83131a0354c31747fcf314ec6a03123821830fbe12b30d6f4ba2f9f3aae2f8a41a32f800ef02f71dd062f44a3ac
  | 6, 4 => 0x510fcc3150cd6466509ec392505c28da5055c56e505159a9504385ab50337b984fce55994f5a6fd74ecd1a174eccc47a4ec690c94eb4e2dd4eb232304e3654854e2ee3624dd68a124dbd9ea74da8aea34c8fb9c04c539b284c5316da4c3ac3c24c26a8214bd0eb074b8ed0cc4b2d2a544b0cf1054b064ced4aab58034a4a298a49eebe2c48ef7a5e48d5d37548ba440f481af57147a3798547796f674762397847328a6e46c7d16745d63c9845a4d94c4588ac5e45701e224532918a44e3171544cebdf444bd259b44b87fdb44290d3c43df8d0243c96d9d433f26a742fe85d441e301504197cdb1417ae7e741725cc940ee7166409f53bf408a05964073c63d
  | 6, 5 => 0x601e143f5ff996d25fa0b8a45f67b3fd5f3c4a0f5f28adce5f1ac76e5f0cf0095f0122605ef5b1065ed779f55e656a0e5e3446a55e2d04085dded7815d9718bf5d75afaf5d03b9ec5cfc81f05cf3f3cf5c6222725bcac5cc5bb609ef5b2b6ffb5b0453ff5acddf885a85e4375a7b5cc25a56ee1d59cc583a59af2fc2596d21fd58c2049757b8018257ad7c3d57aab69857647e1957258dfa56f3b23556b21c8456afff8c5659909c56459b6155e273725586900f55005b5054d7e45d54a75144547db4535473191f5470ba1b544c135d5430680253aedf29537e54ce537632db5360b6fa53489b9853440dec53044ec452e67d7952597cee51ba10ae51149406
  | 6, 6 => 0x73bfa0a2738a45d472ae9db67291ed637225ef3571bf036071317ba970d388ae706fc19e7026cd1d6ff442ca6ff14a9a6fc856026eaac2436e6a04f06e4321896e1aba406deefbd96de1074a6dde1d586dc9b1f96d640ba96cc5d2916c55d0e46c3a4d1c6baa11a26ba2e3c56b3a40b66ac73ba76a962b2469d48a4a69d4239069bdac7169978bad69904ec96907c70868a8f8486823f7db67954cdf672cccea670920856702d39666eb74dc66cfa9b566af714f661ba8b46602341965e9720465ddc78b65b4e9b464f76e8464a941fd648f1a2b646e22046452eb0d6412729763d9d96f63877279632c349262f341f5628562b16280cd086215813b603da032
  | 6, 7 => 0x841d7e7f838ada9383211e9a82e41c9182c6886182771924819796b08192eb998183ebef817986fa813c58c98103242c80f382ad80af762780962d46808e1d93801009e77fb75be37f33d5ec7e6b005c7e429f527e04d9727de64f3c7de26d157dc44b5e7d4c6e467d3f903c7d2500c27c94136b7c4862047be0d6677bdeda5e7bcf61557bc583277b96578c7b91a72f7b4a9eb57b0ca6c27ad62e367a2be2bb79bb57ff79a9ddf4797d9be279200ff07901513c78ecf16778b9448078a6bb8478249e1f77c76e4b773a6ef67725eced769224527603a2dd75cd541575b1cd9b75346f6c74dbaf4574d610527488ee357469b4d3744fee3073fad28573cb3afb
  | 6, 8 => 0x988a3426981d3a1b97fd494497be04959708cd889679f1149678914495d47bb295715e5f956cd1a795256dc5950934c2949e7306949420f2946f1f6a945f6d9c93d52444934f2dc49309a0c392f9ae4292ed94c292b50c7c922d9eed921d97bc90c0113e900dafa98f6e3ec88f434f738ef463db8e8f2bde8e150a0a8d7f28bd8d7ea7078d54cdcb8c4f67a28c0521f78c04e08e8ba865708b3305c98b2bb23c89f2d53c89cec5d189b1589389acecce899271c789883f1488ea863b88e6a6df88d133a788b602fc88a64f5b885da751880cdd5b8786dcb986f221ac868a634f8642a48d85a45f1c8577d885853d82e784ad754a84689b4d8430e6bc84250346
  | 6, 9 => 0xa6b3d8b2a6768364a66fd72ca66f40c7a62ed845a5d0888ea59700f0a57be626a4e81d8ba4d670c4a4c46b8ca4aca001a474a5f2a35a4b36a34690bea3431400a30cf008a2e28504a2dee76ea2bd9981a24d3e86a21388caa1c655bea153fa1aa14b3eada0fdb8f19ffc394e9fa032739f67cab99f18498f9eeb47399ed629319ec7b3c09e607a359dd03df19dc7b8199d5433b69d44baad9d390e8c9d05054d9d00bb7c9c8b5c7e9c82001a9c029e899befd8419bc6cc179b9ffdd59b8ad8579b5bb1f19b27740c9adb35989aa6da719a6cd13e9a6950da9a45416f9a3c860299fc4d6d997f147c9978295398f5ebb898c0a2c398b5e8a7989179c8988d0e03
  | 6, 10 => 0xb5b4c94fb5a64868b5630f5ab55bc617b54ed320b54cec62b53b688ab49157f0b3ec4e61b3d7d98ab3a2f845b34b2de9b327a1c2b30d58ecb25ce461b2295fe2b2003480b1d916a6b1caed59b1aef003b1164a17b0d968a4b0b8a8cbb03b1c5fb016ae11b0041179afedb434afecda51afa67aadaf451055aef48215aecae8e0aeb1faadaea6d975ae7b4943ae5de573ae5456afadf72673ade90eb5adce3011adc6ed74ad7e62ffad5665aaad5514aaad39ab43ad1dbec8aca10b94ab6b67d5ab05e902aa9e82cdaa9e3d6baa72d6a1aa4ba25eaa15462ea9629ffba923e927a8cc5a0fa8371386a7b0dec7a768b603a74f2cc8a6e386d1a6cff7bda6bf7766
  | 6, 11 => 0xc737a63cc6da3a2cc62c0dbec6235251c5d98af8c597fd4dc5627f99c54270dac44d56c2c4374b3ac3ec9935c361d323c3248b03c2d1ac7ac28ba3fdc223b521c1fd94bec1f6045cc1438dfbc13d0596c0f3a500c0b26cbfc0a8d512c035b98bbf8a4174bf77cb01bf0ddd28bed46111be9c7916be44abafbe3bf042bde10f89bdb056aabd7806c4bd6f777fbd5b8588bd47c05ebcfdf515bc9768a7bc3686dfbb9554cdbb81b3c2bb43fb0ebb2d697cbb2c83cfba45d056ba0b094cb9f20c3eb9719e2ab96b9d0cb962ed9bb95247afb92f0a95b8383cd0b8040a5cb749d50ab70ac9d7b6ecff02b6a19dffb69d323ab69cbd02b6205a17b6187b80b5b59220
  | 6, 12 => 0xdc21e8aedbc77223db81b71edb4c4734db38df94da46ab16d984f472d9150decd91128d3d8c239dfd86832f2d83420ded831ece1d80e30dcd757804fd6bed869d66d61e3d65c4ea1d6443990d6244cbbd61722cdd6142e93d5e22a4fd5dcd35bd5dc8df9d5ba5b61d5970a8ad58a9b5ad51552b6d4deb343d4aba7edd43ad46ad43a869fd1a2f49fd1256833d0aa0524cfd58439cfa9f353cf51676bcecca00ece978d00ce84e14cce6a62a9cdf6d17ecd029b64cca6b5f8cc2e1f59cbe3e4b8cb9f62becb4445e2ca77f1c2ca441c4aca2c216cc955416bc8eb2a81c8bf4a13c89b3aa8c85246a6c84bbe41c842aec0c7c479c3c7c050a8c7733f8ec757fbbe
  | 6, 13 => 0xecf5c4e6ec9b9a5cec9aa4e8ec9a86ffec6f887bebed4b1aeb41d72eeb1a9bc8e9827d08e96307a8e95df88de918fde8e8e14559e8d6a521e8aa9c7ce899d616e87db70be7be2ccde74804e4e73dd231e6fb4eb8e67a2904e65be278e5a19da1e55e5784e551181ae54da7b3e542f83be53c6fd6e526679de50b47cbe4db98e8e3ea2a81e3a2e59be3963e6de3855092e2be3320e2989d2ce25f9695e1fdc4b7e1f43d90e1da9663e1c1513be17ef874e05b4bdedfc7e309df4d29cddf4068ffded7794bdeb5a56ede6ca74ade43b0b0de3eef08ddc5ea5bddb39b1edd580b4fdd411ad5dd1d3196dceeb737dcc9e4eedcbae616dc7f4948dc3a7a93dc240b61
  | 6, 14 => 0xffdd78bdffc5927afe6faf54fe124f86fdee401bfda54c19fda28674fd82f821fd73a413fd4ec0e2fd0c3482fccebbc2fcc5c9a5facfb439fa9f2120f99e9bb1f9963cc4f96ffaddf95886d6f95590f2f914bcf6f7889153f760f6a9f72c45a5f705f1c8f696936ef62b4b74f61649e1f60aceadf609c098f6045146f593087bf56a71faf524d273f4897dfef48206f7f42f8431f4047d91f3ca7f98f30425ecf28a7aa6f13e2b22f110fdacf0c1c55bf080c168f07657baefe61ae5efe52022efe3320aef8bcdfbef62f239eeb213ebee774f8eee34f61bedc639dbedb79a80ed7ac553ed575de8ed2a5a4aed23d1e5ed14e65eecf8e290
  | 7, 0 => 0x1b9b06e31b92f38f1b6588df1ac982de1a4d160f1a2efa081a28899f19e4b4771983ef5b197346a9196926bf18f5eb0e18b98c201862227317c2485d168319a4167ebc1d1658ec5614c25be7147be17a144456111412925b140ddc321373217a121b9e40107ac064100a04a90f52f7e70e62c7b30dfc83ae0db6ae630db3a33c0d359d660ce9f5680cc27f900cbae5ae0c28dbba0b8bbf6b0a5133e10a4a180909f3f5fc09d69a7109aaf7d808b257fc08a31ba207540f0806c8af810621f9fe0499b2c10451cc9a0402104d04008a6d03a5f4b302c7e1c602b51b88028b04db0253480f020c3b2301c0cf2f00f8abef007bfa2a002f48270024e540001d03d1
  | 7, 1 => 0x4102d7c740fd5c893eca17bc3d084ce73c5cd0913c394efb3c153f903bcc4b8e3b9517d93aefec363aecc91a3a9cdd1a39ab2b1a399a6f8b391c69b537bf22d73746e7ae35958136356e0b5e34bd92e333ac494933513a60333adb57325683a631c32ec331b30d7c313507a630c2219f30b17a1b30a941482ffd69612eaeae152e7627092d6782ad2cfdd4b62c9d909e2b5379482aa950482a136a14292e66d928a5bcb42861581826f479f926c74c062698e2d325029ba3241a19e723ea46f4237a559e2315feea22f2b39022e30d8e22d42c94212bd5322039fdd7201138cd1eda7fdc1eb180c41d7d6fd81cdca4e31c91f0b51c8eac3c1c02e4e51bd38e27
  | 7, 2 => 0x603fd0126014a9d06001d5a75fecffb25faaa4325eea3ac05e4f53365cf741575cc71c915bcd8fcd5ab5abb159bf3e1358bcfd2358845ced5820063957c46348571cea835656782a560409b255fdc57d55e7a0d655a9608454bb1162539a73d95391b86c52bef5e252877727526f455b52652dd551e6ac3251d26b8151529dc4509cfade50429db55015e3964fd352fa4f3901574eecb50d4de5a5bd4cf00d334c50a0f34c42c72c4c1021324c02950f48e4421348bfad1f48be36e948a30f4847e5621746f3f1d646514a8f4621c46945d1eda14541e8484514c0b444dbb46144aae8624422c4e743a4ce574323f83b43068afd42a809fe4133469f4125de8a
  | 7, 3 => 0x812fe8bb80cb92078077f719804dee4d7eed2fb77df614bb7dd7bdf57db0481d7c3a52057b3302f57a98c0657a9238007a5ac63379ff8fe979fc07f679e8d72b794886ac78ba6f2e77e48d25778709f0773a3b4c768e6365763d4dee75e0497975a3370774cad6bb7331ad9a72c1bc447278be207239d8cd71bc7d327128b4976ff6d0696f36b6b86f1f7e7a6ee55b736e84119e6e323f016e160c566c96dad26c4c1a4e6bfb0bf96bf88c416bb216cb6afb3f026a9da52b69904ec969415288690b0d3967fc0bdf67a98919679b211f67108e5267103ec566c315d26608c41365e97204655e0be162ba882062a89ff7626c61f960a45f32608a602b606aaea5
  | 7, 4 => 0xa3ac4ce7a38e18eda32013a5a2c6670da258df4ea039bc45a022680c9ee8d9bc9ec6680a9eb318869deb9d439bea8a5f9bca85189b4c7f429b0132a199d4553f98d247e098a953c098a25c379794217296f519d996ae0ced96795847966e67f095d47bb2956af0e495546bd094ffe11f94dbd1b49492ddb293bf864e93b35b3e90dec3a28ec5c3078e6a85208d8425078cea63e38c6c5e0d8be8a1f68b607f798b1d15ca8a7a9a9d8a361f858a0e7ad088e1d63188c8f8608863d05b868acfaf861a5c81857f3777852f6aa28507f4ca84d2c1758458706784013fe783490ab082e694cb82adecd8828241fd824ebd7681fea26d81f06d1281c3b1568197e12a
  | 7, 5 => 0xc3cb5e91c3753fb4c2d474bfc2157f87c18ac36bc0c29e03c09467eac08ae272c0701b3dc0425ccac026c9e4bebd2cbbbea1bb17bd66d24bbb4c0037bb318130bab4727abaac8f56b96af156b8db3bf4b7b7f427b7aa7e56b7794bf6b7437285b6e02c80b523cd87b4659c05b40c0b47b3f4538ab2c52d47b275c1e6b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0049811afebc5d8afe37ca7af99e6ccaf0a244eaeeee7d9ae31a166ae08364cac6105fdac584a90abd45145aba7945faabb0592aa7319c3a8aceb64a837e8f9a8211e54a7cbc393a6ea9da8a6cff7bda6bea662a64af750a5dd0329a5cfa42ba54349f0a5095950a3dc3944
  | 7, 6 => 0xe3425aeae3412cc1e1edd638e0e498f6e0637ff5df38964edf1b03fdde7c5035dd8613dddc754a8cdc5b1b28db7c6105db54fe9fdb30089cdb2c04c2db27b5cbdab6ff36da5e734ed97d862bd8c496b1d7fdd228d7dfee19d7d06e5cd7b87841d65b2656d6443990d5fbd361d4b5a9d7d4a0f089d44580a7d3bd1fd5d35f5289d358ca24d2c7c583d14e23ded0c9d227d0bc3a17d0774f61d0657b73cf931936cddc4f2fcc3c097fcc39a4bbcbd6d1cbcbcb9f73cbbcb7cecade8301caccec61ca2c216cc9ad816cc972257ac93ee6dcc90dcec6c8e27018c8357a45c82a4e78c7abb727c77e7691c69023d5c5ca4838c5825014c51c98aac478a8efc3cfca56
  | 7, 7 => 0xff33d146ff123350ff118974fee73185fee14d72fe48ee2bfc68aba3fc4e4806fba0a51cfb7112acfab21684faa3a2ccf9a8b337f8037aa5f7f3cd67f76884faf687dafdf5944dbbf542c7dcf50962c5f46969daf4297b0ff3c7c120f38a0ecff205a4eff168ee5bf05ab396efb5a3deeeca28f2ee9b0dd6ee82c328ee18b783edacebacec7b5624ec663512ec58a0dbebf3dd49e9877a69e899d616e83c45a3e7baf5ffe78c552be774d76de7311744e72b167be50d18f3e4e004de
  | 8, 0 => 0xfe971ab2f56a71faee12c54de5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa5d0888ea0e187958302b3d67d24fcc069904ec95d017f514e31041e481af57146d95771358f846f1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2880510042514314c00000502440098500c53008c18a20180460c5008c0108a018a60149500c53008ca806298006940314c00348a18a60185430843008c18a421806150c410c02928a18a60180314803008a2806298000000000004b2600806011831480300ca98020180600c5018c0290a018a6019543104300c028a86180460d5008c00006001440000000401028c18a03180600c5048c030062814601183140a300
  | 1 => 0x308180000310408000b10040085500c53008c18a429800010c02880132a018a60041500c53000000405100460c5104c000062814400005000a2008aa80629800000000000e0aa018a60189450c53000022a0510145514314c020a8a18a600c1500c5300a0a806298030514314c02828a18a60185450c53000002c4210045148314c03028a18a600000500a200000a80510042540314c02302a980600000280e200
  | 2 => 0x1080310000140424800004a0804000025406200002806290000002038800008a880400000000210200000070810008001880000a420a4000030040200001920510000081200800006290a40000314122000018a0310000000000000004202440000204842000029062900001143148000000000004c9500c530064a286298020540314c00000301440101500c53008c18a4098040514314c00b2a018a600d9500c5300
  | 3 => 0x1c0910000081038800008480c40000000841020010860100000d42048000062804400004040e2000018a401000010904880000030244000010006200000000508100085008800000100c40000501052000002c629000010c0088000000004200002100e200001804010000000120408000000c204004308020000218421000004004880000862084000032484200002282090000002048800006a9084000043041200
  | 4 => 0x212051000009504880000420804000035480200001080110000101430800002a980400000500e200002908090000100200800008610a40000430062000008005100000800088000040024400005150c200000006088100109300800006000c40000354022000021809100000c5210800006a82440000250412000012a01100000000284000020880400000180e20000180091000011403880000600044000040500200
  | 5 => 0x20a051000014c4048000060814400001040620000102011000010100880000829804000050484200001926290000041048800000a80c40000324802000021207100000c52048000062a02400001000e200001aa2010000000020408008280c40000404802000000003080000d5410800008282440000304062000010a421000010541080000608244000042484200001000710000148304800006a00c4000000080102
  | 6 => 0xaa09100000c530480000a098a400004250c20000182401000010c10080000a6212400002140a200000820710000109008800000000820400054122000010a60100000400088000062a1240000424802000020a0710000085018800006288040000104842000010020100000850488000086102400001040a20000292629000014c414800008a900400004250820000082601000010521080000648044000030484200
  | 7 => 0x400800000032440000000242000000101100000008008000000300400004290040000404842000010205100001010288000082a184000015402200001026010000041008800008098040000324062000022a42100000c904880000628824000020406200002020310000041200800008280440000204122000020209100000c1008800006a082400002140e200000aa40100001153148000062a0a4000041480200
  | 8 => 0x82200000010d100000002008000000424400000020a20000000c1100000008408000000210400000020820000000851000000062880000004304000000102200000000e100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200
  | 5, 0 => 0x402e160a82c281309004220e060401e0d07038000d0602c1409030200e06028100602
  | 5, 1 => 0x12854262406884460f110841420030643e1e01808161a0b03c3a130e004361a0c8482418
  | 5, 2 => 0x170b4582b0682c320a0e03854290402c0e280981c060203058121c080200e2703098320c
  | 5, 3 => 0xb0dc1813008181e360703024100003c380e1a850140c070506833070c86230178082809
  | 5, 4 => 0x1028120e1d80c0426048bc74151c8985e19070541a210b068020d0e04032061c068202f
  | 5, 5 => 0x60640216048841c130000420210a0bc3826000307e1a058f8383d050481007030bc063c
  | 5, 6 => 0x218bc4c1d2108432150a00416132083400100401c0c1a078481c060106420400b03c2a13
  | 5, 7 => 0x130241e48050704c470a00c0409230701215229100e26
  | 6, 0 => 0x2e970b65a071649c582b9281c562a9501c3a29948a250070389e0e27134984b071149449
  | 6, 1 => 0x2d9b8ba0e36974d86b25138d4692d93894681019c1c0e33194c863311841c6027928be5e
  | 6, 2 => 0x2d924f04a071acee4e270381c4a3b16c1c3e329d4e8732d9c81c051f188e2702a928de0e
  | 6, 3 => 0x258f8927c118d44e493b95c924e2da009c4a379fc087e2d9f4924a3e1ecf46d2e1c4f204
  | 6, 4 => 0x460bd027924a2c080e252287c891a9a51059348390e862da1508832a150ae612aa09026a
  | 6, 5 => 0x4aa2d28934892514771b96c080e24a49220e309241c9047a389c5e26891107330a091a4a
  | 6, 6 => 0x5027cb6964f274d29c24a51369a2b0dcf84a07038964a46264bc7c4c17d2e5b2da58a057
  | 6, 7 => 0x528bd420e100394861310f49c0e47a6d34a34918c92a23516c9a4b3aa5ce05b4ca614289
  | 6, 8 => 0x34298f8aa272a514a83615ce66b25138dea71a838dc492728c7c4a2fa98b07b399249c79
  | 6, 9 => 0x4003922b13fac0a4af571681c49449255a872c9a4f84a072b0b6a72a03874ab42929064a
  | 6, 10 => 0x599f0ac5542074465a2ea6d0e4e2c928a4505316c96b2270dca86725a40e6871d1ed1a5b
  | 6, 11 => 0x28165220e5d2e5204d5c138968022928948c5bad9404e4596c9e7c4619c1c682bad556b4
  | 6, 12 => 0x2d9849c85501acb84f4b184460e2b17c9ca125970b65b5f1957abc29189764a2b970ba5c
  | 6, 13 => 0x7308f887120e81c63440389c0e360149423578bc7a6f271b912c1601297e87399c41c70
  | 6, 14 => 0x41038b65862a041cc440038480e3f9289c35432207c6b3d95cee0e2d96c96c333939460e
  | 6, 15 => 0x1a8385eca071d5160e439c192c8071b1408a4216d8e69438109249552685e772f3189c61
  | 6, 16 => 0x6796cf892452640898671d4a0cd2da599855381e52858368dcb84a4632cb0af490f81c5e
  | 6, 17 => 0x4b280940e44a8d0eab44838945b248bd2e70502154e73418f942d1279e5369a4312da04b
  | 6, 18 => 0x2da250e9130924b6a010354b0c42da5d4c9039949a88524b4d06504698cca4b2e220c4d2
  | 6, 19 => 0x2115544a2a13874a336158924e30b11187c2ba41ae6824a40d48d27b5896710e8394e4e
  | 6, 20 => 0x34934b65f489715e452519cee492d92492d92c21d18a0071a0b48a0716494ab26b60921d
  | 6, 21 => 0x271b8ac612e1ac925b25038d24e25038a0ae1f038920e25a091e7f40810b0a024984f8a7
  | 6, 22 => 0x4a1bd3258271b8949242b6c948657171145b2713c1c4e2f18536755101516da309bcb05f
  | 6, 23 => 0x50b84f68a3587492874d1384e5b07381be6540280fe6211a6494986f375b87b2d8146a4e
  | 6, 24 => 0xea69cea63ba10be4a07231cc277291448af2709d100e36a0136e43fa10e24d71a0cb6e2
  | 6, 25 => 0x26924e0772a1a1040e072054eeb751a4b60e270d4924a2499c924e463a4b64974160b82f
  | 6, 26 => 0x1ea8cda5b3c8f9444e34978c6a2779ed168f3ba48b48a7717512692c814b64e251d5daec
  | 6, 27 => 0x4183840f3270387af25701132634c289e24902038b6963397128ab27039e0201b925124e
  | 6, 28 => 0x1f2409cf6349b1468d7a839409744bd10e4927039424e122a92e7907248ae853626d449a
  | 6, 29 => 0x9c3e34be522562aabc9c8c7c010d052282189c1d25a99ee692b96c9c91579fd88aa
  | 7, 0 => 0x2bc16090381218db017faae00ff2495c1c0e5592492fa7f3f5f80e24925564e7daadf449
  | 7, 1 => 0x36a1a020e7d4201c0e24c0cdaff7fc181d057e939570734c0e03067fa19fe4e34c0c92fd
  | 7, 2 => 0x24c00dafd399b5fa0e8640a06868313a007c8342cdb038512492ff7fa1a126d27038e707
  | 7, 3 => 0x8113a1a8636939faab273ee050c81418f8fc7d41608fd55924f90036a18e707249261906
  | 7, 4 => 0x433fdf702841f0930655bea0d0a24925f70024838930d073f5f8a0853e892ab819cd563e
  | 7, 5 => 0x7ea19fa0e85838af067d1381c4e4341a1658273f81cfd271b41cfa273f6124e431b41c49
  | 7, 6 => 0x8140c9c698383a02495023c93037e1249c8624c19fe6d55c360649249a5feab0741a1afc
  | 7, 7 => 0x8342e120e433fe0b047ec26006d07124af034303a10fa24c0d56ff3692540ff8040dff06
  | 7, 8 => 0x36bf49cfd819260cfe80138f80e7f9b540492c1620b04071250cab02431407381c01fe4e
  | 7, 9 => 0x7ec1e02fb7ea1892ab85c28daab36961fa4986c0e044e24924924955961fc4e7eaadf502
  | 7, 10 => 0x43402004924bf1fe4e07126040e843e89d03432ac92fc07419fefd24839f5007f1b5f449
  | 7, 11 => 0x27424db00434189c4e7f92610498340a06fa36c1a0c868603a08ff273ee02fe81a19560e
  | 7, 12 => 0x36c0c930634bfe17068693a0f0480c2157093695e0d0385a181c4943420920e8512606fd
  | 7, 13 => 0x831381d028640c1c492492492497d3fc920e80139410224c15f7048492493038040a1500
  | 7, 14 => 0x7fc34f80e7e9260c4955926044e2492556ab369cdfa5807126004981219faff272ac9249
  | 7, 15 => 0x124d2fa2483a070a7f03a06fd07138ae6d
  | 8, 0 => 0x9c4e271389c49249389c4927138924e271389c4e271389c49
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 375 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 368 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 375 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368)))))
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
private theorem z6_944 : ∀ i, 944 ≤ i → i < 946 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 944 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 946 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944))))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 423 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 423 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (12288296760530979916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [14, 13]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126202__k10_aux

theorem PEqualNP.Outside.V_meta_126202__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288296760530979916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288296760530979916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126202__k10_aux.upper, PEqualNP.Outside.V_meta_126202__k10_aux.lower⟩
