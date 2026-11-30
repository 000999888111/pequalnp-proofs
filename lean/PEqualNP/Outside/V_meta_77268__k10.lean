import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77268__k10_aux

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
def goal_31 : Nat := 0xeac0c000eac0c000eac0c000eac0c000eac0c000eac0c000eac0c000eac0c000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e88888c0c00000e8e88888c0c00000e8e88888c0c00000e8e88888c0c00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaa0aa00aa000000aaa0aa00aa000000aaa0aa00aa000000aaa0aa00aa000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xea88ea88c000c000ea88ea88c000c000ea88ea88c000c000ea88ea88c000c000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeae8ea88eac0c000eae8ea88eac0c000eae8ea88eac0c000eae8ea88eac0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (7, 15), (7, 23), (9, 25), (10, 14), (11, 15), (11, 27), (12, 14), (13, 15), (13, 29), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [6, 6, 7, 7, 9, 10, 11, 11, 12, 13, 13, 17, 18, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28]
def r2sG : List Nat := [14, 22, 15, 23, 25, 14, 15, 27, 14, 15, 29, 25, 22, 23, 27, 22, 23, 29, 25, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [12125013087758, 20920971890198, 14324069897742]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xda86b9b4
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0x63870f00000000000000000000000000000000000000000000000000000000001870ef00000000000000000000000000000000000000000000000000000000007ff80000000000000000000000000000000000000000000000000000000000007c07f0000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000036edc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x73b76f000000000000000000000000000000000000000000000000000000000059f3ef00000000000000000000000000000000000000000000000000000000007ffc9a00000000000000000000000000000000000000000000000000000000007e4ff5000000000000000000000000000000000000000000000000000000000051b36f00000000000000000000000000000000000000000000000000000000002f6edc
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
def pairsG : List (Nat × Nat) := [(3, 35), (6, 22), (7, 23), (7, 39), (18, 22), (19, 23), (19, 51), (20, 22), (21, 23), (21, 53), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [3, 6, 7, 7, 18, 19, 19, 20, 21, 21, 33, 34, 37, 37, 38, 38, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [35, 22, 23, 39, 22, 23, 51, 22, 23, 53, 35, 35, 39, 53, 39, 54, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [23120433193750, 23172174127894]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x13439ec0
  | 4, 0 => 0x127e3791
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | 5, 0, 0 => 0x68cd5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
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
  | 0, 0 => 0x3ffc00000000000000000000000000000000000000000000000000000000000003376d00000000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000030f38e000000000000000000000000000000000000000000000000000000000030038000000000000000000000000000000000000000000000000000000000000cc87f0000000000000000000000000000000000000000000000000000000000033400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe490000000000000000000000000000000000000000000000000000000000177f6d00000000000000000000000000000000000000000000000000000000003fa3f600000000000000000000000000000000000000000000000000000000003af3be00000000000000000000000000000000000000000000000000000000003aa3b600000000000000000000000000000000000000000000000000000000002dddff0000000000000000000000000000000000000000000000000000000000177e49
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(9, 25), (9, 41), (13, 29), (13, 45), (17, 25), (21, 29), (21, 53), (24, 25), (28, 29), (33, 41), (37, 45), (37, 53), (40, 41), (44, 45), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [9, 9, 13, 13, 17, 21, 21, 24, 28, 33, 37, 37, 40, 44, 49, 49, 52, 56, 60]
def r2sG : List Nat := [25, 41, 29, 45, 25, 29, 53, 25, 29, 41, 45, 53, 41, 45, 53, 57, 53, 57, 61]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [23146202999065, 40738120603945]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222222222222222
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f0000000000000000000000000000000000000000000000000000000000006318f0000000000000000000000000000000000000000000000000000000000052d6c000000000000000000000000000000000000000000000000000000000000ce7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe4a000000000000000000000000000000000000000000000000000000000007c9f5000000000000000000000000000000000000000000000000000000000006b7bf0000000000000000000000000000000000000000000000000000000000056d6c000000000000000000000000000000000000000000000000000000000007ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 35), (6, 14), (6, 22), (7, 15), (7, 23), (7, 39), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (13, 45), (17, 25), (18, 22), (19, 23), (19, 27), (19, 51), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 41), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (38, 54), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 6, 6, 7, 7, 7, 9, 9, 10, 11, 11, 11, 12, 13, 13, 13, 17, 18, 19, 19, 19, 20, 21, 21, 21, 24, 26, 26, 28, 28, 33, 33, 34, 37, 37, 37, 38, 38, 38, 40, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [35, 14, 22, 15, 23, 39, 25, 41, 14, 15, 27, 43, 14, 15, 29, 45, 25, 22, 23, 27, 51, 22, 23, 29, 53, 25, 27, 30, 29, 30, 35, 41, 35, 39, 45, 53, 39, 46, 54, 41, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [53923635468585, 7954903671574, 54134742519349, 14324069897742, 20920971890198, 66220631335694, 40772244280885, 40932048440867, 21140468862489, 53923938642201, 40712215793187, 7954633659918, 7946009908750, 40729294605865, 7954499178006]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 30
  | 6 => 439
  | 7 => 526
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc293ff6f71c1030e6eb6b22e22d262ade56981fcc577924cba49ca0c9f3807bc3a8c80fba346190b434601dad02cee6ab23472da2ff174399bd0b2a92610ff58f4176b68dbab4a5808516a76a0153b2686d9fcd59df37c54c13feee457a8313377c4b01202215df1a077bf20d213aee0ca3b5de000483b4
  | 6, 0 => 0x212acd6b2062120c204765262014b8841f8294af1df565bf1de8e6291cb356241b8989a61af080381ae554351932068f18a1f77718917f94185e1bcc185ae16017e5a7ad1783d36c170d28fa170095b5167b58e8151b48d3146dd678145b541c13e889c51182c6e910d6ef02108dfb000f39231c0f0a2ca10ed48efb0db0d3410cdf040e0c76b2fc0a5a9dcf0a3edfed0a0d2c480a077844097f42550924f539082a1dbb08161621076a3e3a071ebcc6070b6e2706b6b95906a21a9605a60b080573298d0567fa510524aa2c04fa332104d6122403e84179030101b402d338cd027b432e022760e602187aa10184b62a0104b42a0084b00c0012918d0010041b
  | 6, 1 => 0x499b5245494e12bb494735504926b51048ef7a5e47a969a6479899714762397845eb319d45d63c9844e317154479c3844421a80f43cfd022433fa33f4323f83b421efd334197cdb141814761417ae7e7405380cd3fd129013fa021c53e51fe3b3cc117773c904c443c153f903bcc4b8e3b3a508c3aefc9ab3a728eb63a60712939a6d15b396b594f395f96ae394fcac636948cac369255f03666b6bc3582312935389f9734d6594234bd92e3340c055d33e1110032a284ca329818b032008a2931747fcf314fc4ae2f364e4c2eb1aa0b2e80e4e22d7eac952cfd4cb22aa184d62a410c032967649127bf8f032608ac4425999f732431381521f40ce021d6d258
  | 6, 2 => 0x706fc19e701c39856ff14a9a6fbb61236df384186d89a1566d3049b7689eda766821124f670627f366e4cb6d667b89e2661766a565c7f1e16539ae4664ef0a7e6452eb0d64127297632c349262d8cb5d628562b1618082b260c081b7602bb2d36014a9d05fae7b465f4948a55f3c4a0f5f16df6a5e71f8f65e656a0e5dd275755d6eca4c5d03b9ec5c8e153c5c32b0175bc4aaa55b59c6745a85e43758bcfd235745e0fb56b21c84557f5c91557784d654aaacd353ddd8b053b9ba0952b7de0e50fcb6f25051ca7b4f5a6fd74ed591294ecd1a174e4076434de1bf624ce69ba94c7d48184c3ac3c24bd170314bd0eb074b6645494b3060ba4af4a5534a974fec
  | 6, 3 => 0x934f2dc492f9ae429237841891d7069f9180cfe59129b3918f1475508e26e5f78c0b847c8b34a47b8b047cde8ae435ad8a7a9db889cec5d188d133a7880cdd5b87f329e787475200862eae4f85d6dadd85a4a1268577d88584fccbd1849fcae68430e6bc8277192481f06d12819b4b08817f34c48103242c80f382ad80c29efb80a2987a7fefa5537fc490577fa1e4517f5d02fb7e6b005c7cc86c177c6b304c7bb3936c7b901b097acc2fde7a98c0657a707c197a1a3cad79bc3e8279a9ddf4797ec6d17976ef1679200ff07910669b7891b1e478734632784a37a477c76e4b772d50a8764d3db5755c77a174391d8f72d87a3471fe05ed71faf6d871b8b9ee
  | 6, 4 => 0xb9bd8043b80fdac9b75e26bbb6b24ed4b6187b80b5ed3c51b533f09fb4576ebcb40a363cb4081b57b3b8f888b34b2de9b334208fb31642bcb2a00218b244fabcb1a7c4f6afedb434af7e4e4baf5aa227af197be6ae7a07f8adce3011ad2c0b55ac637b96ac142108ab42051eaaf860f8aa4ba25ea8fc3611a8cc5a0fa87daad0a8255610a76b4f4da6bf7766a6768364a655fa48a4bc745ba406231da35a4b36a2dee76ea2c78c72a296fa28a22d274c9f67cab99efdaaf79ea165819e6fe6599e2dbe589d69c5889cc4bb989c029e899bd345fc9b5bb1f19b5a8a139b52b2589b27dcd09b27740c9aa6da71995be1e198b5e8a7958263799522500394759ec3
  | 6, 5 => 0xe19e1548dfa8f2e8df9bd708dd580b4fdc240b61dbe1a6e5d97f6913d8cca263d83420ded8078597d7bf8d9ad72ca6dad6d828a2d666a11bd51552b6d43a869fd2b65212d29d8d76d23889ebd1256833d03db7cad02ede41d000bef7cfa9f353ce6a62a9ce1ce117cdb5173bcd029b64cca51854cc7d1510cb5b9707cad7f953ca2c216cca011952c955416bc949a14ac92eff1fc89b3aa8c8897092c85246a6c7e9128dc6d99631c576664ec406c3f6c3a85e1ec3248b03c2d474bfc2b84153c2aec2d5c23ae89fc1fd94bec1f7f2dcc1438dfbc0df6e12c0aefa8cbff74d00bfcadd86bcf80b4bbc8b9d4cbb9554cdbb61a7a0bb37a523ba8bcd3cba5b0813
  | 6, 6 => 0xff99db15ff3a2dc7ff2ee50eff0d80a2ff0316fafe6faf54fdf4a2a0fdaefc54fda28674fd93ab53fd03f230fc02cecffb964055fad792e2facfb439fa9321d7f9f5fb7ff9e348d9f93770f2f914bcf6f794c018f760f6a9f71c9745f6b5bc52f5ece40cf52ebca3f524d273f4fbad49f4e87bcaf3ea6d26f35752b0f2ab5983f1dfc445efa703a7eed7267aee58d852edf3b601edad006bed36436aed2e695fec9aa4e8ec41d777ebed4b1aebb2e6e3eb9e1ad9eb1a9bc8e9c4d5cfe918fde8e65553bee59b1a55e542f83be3e26edde3963e6de1d78511e1c1513b
  | 7, 0 => 0x1ab4d5741a28899f19e4b47719c2d80519b15e681983ef5b196939d2196926bf194d07b418b98c20189246be17c2485d1780280516ed244d169ad4dc168319a41658ec5615303b8814c25be7147be17a14445611141f8fdd140ddc3213ec0a3313b478a211f546a611c9fc59108cbea2106602d20edcd7070ed48efb0ecd7e060eccb7400de1f81f0db6ae630db3a33c0d359d660c11c00d0b8bbf6b0b5d6d290a6e47250a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f7406c8af810544cdf60499b2c1046cf47e0451cc9a03a5f4b302fbbdeb02f5fddb02c7e1c6028b04db0253480f01dd076b01c0cf2f00f26ece
  | 7, 1 => 0x3a2919be3913ae5c3889bf72386dc67538495668381d549c376a4f6935db2393358f846f35895b0434d1c21a34bd92e333c5ae8333ac494931c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941482ffd69612ff00c9c2ee5f83b2eb1aa0b2d6782ad2cfda1512ceb381e2cc710002c9d909e2b5379482ad82ba32ad2a9b42aa95048292e66d928f2496d28a5bcb42880e0ed280c081527c93ad126c74c0626b609292572009524f1d90e242a74e0241a19e722f2b390225227cd2232fccd21f40ce0216845b420bd10b42039fdd7201138cd1eb180c41d0c61251c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1ae55435
  | 7, 2 => 0x560409b255fdc57d555e780a54bb1162537f76e652b2351452652dd55264f3015164663950c1bb7d509f8ca3509cfade50429db55015e3964f85907a4f2308104f1c75a54e828a574d2885244cd3f7294cae6cf64c8d80f44c8364a34c50a0f34c1021324c02950f4b0d465449d837ae48be36e948a30f4847f7376147c09368477294e646f3f1d646e757da46cd9c504621c46945d1eda14541e848452bb7f64514c0b444aae86243cfd0224323f83b42a809fe417604ab409f8ab4408d44063fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c153f903bcc4b8e3ba453603aefec363a9cdd1a
  | 7, 3 => 0x79200ff078e4f5a278ba6f2e77cbd182773a3b4c770282c076abcfae768e6365764d3db575a3370774febb12739f2b397278be2071e3fb2171cfa26f71cce6397128b497711403f870f150466f36b6b86f014b916ee55b736d7b8cdc6d5d4dc16cb455396afb3f026ad542766a75398c69da458569904ec969415288690b0d3968f8c50e686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6640f86d655e0be164bb1a68644d15206438425e63ff7f4763d8096f61d2dd3a60c081b7608a602b6014a9d06013f4555fecffb25faaa4325d3edab75d017f515b8b47325b1760205a910ab55a0f56b158bcfd2357c4634856713ef9
  | 7, 4 => 0x94dbd1b494acc9529492ddb29437159c935864a69353153f90dec3a290943691906c6bd9902d5b0c8f8b65ae8f0950aa8ed4acb68e6a85208d8425078cac4f718c8c40a78c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f86088ad1ada878389bf87263362861a5c8185db428985b3ccb1859d96c6857f3777852f6aa28507f4ca84fccbd184d2c175842625b584135e9584013fe783b31a7d83490ab082843189824f20f6824ebd7681f06d12813e6f728128f3f380b185228077f719804dee4d7f2d59fd7dd7bdf57db0481d7c42909f7c3a52057b901b097b7c8fb07ac3e1087a98c0657a5ac63379fc07f6795af538
  | 7, 5 => 0xb5c668b8b4659c05b40748eeb34b2de9b19e29acb1838f47b0b62913b0b06ff8b03b1c5fb0049811af99e6ccaf359018ae08364cadf62d26adcd7c31ad7136f2acd99b96aba7945faabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba7de7870a77db8c7a6bea662a64e8b36a5ef21d7a5dd0329a54349f0a4234630a3ac4ce7a37ea8d1a304b735a258df4ea1f4e361a10a5eb9a0c6aa12a039bc459e60f45a9deb9d439cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a31aaa699d4553f9972845b98fd6fd7988b180e97e4107295feb81b956af0e495546bd094ea2150
  | 7, 6 => 0xd6363344d5f72ec6d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed111535ad0c9d227d0bc3a17d0657b73cff609b7cedaf033ce16f6e3cdef810bcdc54d36cd52d7cdcbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8e27018c8357a45c82a4e78c7abb727c77e7691c66c1ee5c5ca4838c58557c3c5825014c3753fb4c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc060a091c02871dec026c9e4bff74d00bf75efa6bebd2cbbbead66f1be769f18be620e8cbd15572dbc1d1430bab4727aba47a138ba11faf3b9653685b8db3bf4b7f96484b7794bf6b749d50ab5e0fc76
  | 7, 7 => 0xf92dd199f8ec2452f8037aa5f75ba0adf61649e1f56a71faf542c7dcf46969daf3caa704f3c7c120f1dccc71ef2e9b0fee82c328ee18b783ee12c54dedacebaced6973f8ed36436aece046c1ec663512ec4ae460ebed4b1aeb406b8feace13c6eac36ef1eab44034ea5d6b67ea5d0618e9e3dfc4e9a376e3e9877a69e9430aa7e8dba282e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e3963e6de2760958e1f09bdde1edd638e183f5d5e173acfedf1b03fdde53bb01de355179ddb2f137dd44ebefdcf66048dc851221db2c04c2db27b5cbdae1e332dabcacbbdab6ff36da067d68d80e38fad7c3a15e
  | 7, 8 => 0xffb3f673ff123350ff0a3806fee14d72febb539efdf4a2a0fda9c5a0fd76da79fc4e4806fb6d2ecffab21684faa3a2ccfa359d84f9a8b337
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000ff0000ffff0000ff0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 2 => 0xeaea0000eaea0000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000008888888888888888
  | 0, 3 => 0x9999999999999999000000000000000000000000000000000000000000000000aaaaaaaaaa0000000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ffff00000000ffff
  | 0, 4 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000005555555555ffffff000000000000000000000000000000000000000000000000ff00ff0000ff00ff
  | 0, 5 => 0xffffffff000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000cccccccc33333333
  | 0, 6 => 0xcdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000055555555ffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0
  | 0, 7 => 0xffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0
  | 0, 8 => 0xffffff00ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000f0f0c000f0f0c000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 0, 9 => 0xffffaaaa000000000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffff5500ffff5500000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000ffffffff55555555
  | 0, 10 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 0, 11 => 0xff55ff00ff55ff00000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffffff00ff000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c000000000000000000000000000000000000000000000000000000000fafafafa
  | 0, 12 => 0x5555555555005500000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000003333333330303030
  | 0, 13 => 0xffffffff00550055000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ccccccccc0c0c0c00000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f000f000f000f000
  | 0, 14 => 0xf5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f00
  | 0, 15 => 0xecececececececec0000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000f0f3f3f0f0f3f3f000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea0000000000000000000000000000000000000000000000000000eeee0000eeee
  | 1, 0 => 0x303030303030303000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 1, 1 => 0xf0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000ffff1111ffff11110000000000000000000000000000000000000000000000000f0f0f000f0f0f00000000000000000000000000000000000000000000000000fffff0f0fffff0f00000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000000000fafa0000fafa
  | 1, 2 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000555555555555ffff
  | 1, 3 => 0xfff00000fff0000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00
  | 1, 4 => 0xffaaaaaaff0000000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000aaaa8888aaaa8888
  | 1, 5 => 0xffffaaaa0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000ff00ff00aa00aa00
  | 1, 6 => 0xaaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee
  | 1, 7 => 0xaaaaaa88aaaaaa88000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ffffffff55005500
  | 1, 8 => 0x330033003300330000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0000000000000000000000000000000000000000000000005555555555ff55ff000000000000000000000000000000000000000000000000fcfcfcfccccccccc0000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffff0505ffff0505
  | 1, 9 => 0xf0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000ffffffffaaaa00000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000ffffffff44444444
  | 1, 10 => 0x55555555555500000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000c8c8c8c8c0c0c0c0
  | 1, 11 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f00000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee
  | 1, 12 => 0xff00ff00000000000000000000000000000000000000000000000000000000fffffafafffffafa0000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888
  | 1, 13 => 0xeeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffccffcccccccccc0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffccff00ffccff00
  | 1, 14 => 0xffffa0a0ffffa0a0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 1, 15 => 0xffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 2, 0 => 0xfcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fffafffafffafffa
  | 2, 1 => 0xff000000ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa00000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000fffffffff000f0000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffffffffffffaaaa
  | 2, 2 => 0xffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffffffffffffcccc
  | 2, 3 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa00000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 2, 4 => 0xffffffffffccffcc00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0
  | 2, 5 => 0xffaaff00ffaaff00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f000000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000f0f0f0f0f0f00000
  | 2, 6 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x381812010d281804010b065430060480400a060485c02165038540c140028100c090084d408090904420a0403818020f502018040107281c0c0d00801408070483000a0405824020050201c0c010528100c0904001408070301400a040180802005
  | 5, 0, 1 => 0xe020085856a0403844541050382452010b281c0c091400140807138984aa0403818282450201c120111a81c0c010f08940e060480442a0710024020050201c0c090fa81c0c090f075408070e00400a040306c02005
  | 6, 0, 0 => 0x106c3c0480476c00020e81201158b1800040381812011230000e061c80400166000100e061c00400c000201c0c091b801800041b01812010730000807188044a336000100c091a84820c000381862010b095800070302402191a30000e0900858323360001c0c090007464c000201c62270089580007030c0020017b0005c0616804002c6
  | 6, 0, 1 => 0x108e060480476c000201c74091587580004038188c01003000084503024020060001088060080044c00030248612008018000604804762c17b00008070310802006000100c31208044ac000201c6001000cd80007030c002000b30005c07030b4001d6000100c400a00058c00020fc0c01000f98000403024023d16300008071c80400336
  | 6, 0, 2 => 0x1c0c090b0ec3ac00291440c0100089800070302402162830009e070480400336000100e06008009cc00021340c09008ed8000403818980025b000080703128280060001012120880400c0002024023b198b180006048042c3b1630000e06048ec3a2f6000100e062480400c000382402001a0cd800480381812010030000807030247a1d6
  | 6, 0, 3 => 0x1700e060480400c002d81c0c0900839800062a1041201003000900703024025a6001640e061680400c00038180200110c9800070302402002c3000ae070495800336000100e061500020c00039501201000cd80004030040022163000aa0703024020060001ca8270480400c000201c123b0e8cd800480381812010b300008060480432536
  | 6, 0, 4 => 0x1c0c0900858ccc002401c0c091d87580004038184c0012b000080703024020e600010ca060480432c0003818023b110bd800640302402161630000807030047a226001200c09008ec58c000201c7401158898000431818c40011300008070318402006000100e0604800c0c000201cbe09008ed8000403818001d113000085e04974002c6
  | 6, 0, 5 => 0x100e06150003ac0003818026e000898005228824020019b000080703024006d6000100e06049b076c000381812010b1ad800073501812010b30000807008ec443360001cd268008005ec000381802161d8898000604804002c17b000c807030242c1d6000100c020080058c000201c0c090099d80004030a80200163000080604848023b6
  | 6, 0, 6 => 0x100e060489876c00318181262000bd800040389c12000eb00008070480456736001c80c090080058c00038240200198c980004039c40200383000080703024023b6000101201000cc58c00039a4d00100059800060480400161630000e06048003a2f6001bc0e060480400c000201c0c0200075800041382402001630000e0604804001e6
  | 6, 0, 7 => 0x10c6093100066c001b01812010b065800040302402003c3000080620824001d60018c0c09310002cc000201c0c77009d9800043a818120135b0000e7203024001d6000b80e2d0080066c000201cbc5d000898000703100280017b0000e06048047a2f60016ce8090080058c000201c12000e8cd800071d024022b17b0000e06048002c1d6
  | 6, 0, 8 => 0x1900e060085844c000201c0c30008ed8000704804763317b0000e3a39024022b6000100e063d80400c002401c0c011d889800040381872011db00008072005000336000100e09008f466c00038188014000598000703024023d0b3000080703004007a6000100e020080056c002d81ce809000758000703024f2010b30000e3a048042c2b6
  | 6, 0, 9 => 0x2100e060480476c00030248601000b1800480381812000eb00008070320c280060001104064000400c00020190280008018000403818fe140030000e0600800442f60001c0c09008d076c000382402161d8cd800480302402001630000806048d4202c6000100e0600800fcc002d81ce809008f58000403818fa01003000f8070302402166
  | 6, 0, 10 => 0x1ce4060080044c0003818124300075800070315012011db0000e7404804008b60001078090080114c000381812010b2258000403804002219b000080604804008860001c0c010005844c0003978125d000bd800000381812010f28009e0703024023b6000100e060a0010ec000201c4e0100089800862781812010cb00008070302402856
  | 6, 0, 11 => 0x1c0c2a008005ec002401c12011d8cd8000403819240100300008074881828006000100e09088003ac000201c0c0900a4180004038191e01003000080600074442c60016c0e740080044c0003978125d0005980004048440200163000088e0302402006000100c410080044c000201c0c0100235800044601900000eb000ae0703024ac3b6
  | 6, 0, 12 => 0x1200e060080044c000201c0c3508089800040381872010030000e060100400166000112606048003ac000201c5401000cd8000713824020017b0000e061500400166000100e064a80400c000201c0c31008958000403024020e1630000e061680400946001900e090085866c00021a5266800801800522881812010730000e0601004002f6
  | 6, 0, 13 => 0x100e060480538c00031041201000bd800070326c02000b30000e270480400166002680e060480476c00020d87809000758000403a6412010030000807030241c1d6000100e060480530c000201c0c3000801800040381812014bb0000e0900800662f60001812010b0ac58c000201c0c31130958000403808020019b00008960320002006
  | 6, 0, 14 => 0x1082090080066c00031041201000598000739024020019b000084703024001d60001082270480400c000201cd268008ed8000403024023b163000080604804009f6000100e064f00400c0003024001d160bd8000704804001619b000a45103024023b60001c0c090b0ac3ac00038188601000898000403818f20112b0000e9d048042c2b6
  | 6, 0, 15 => 0x1c0c091a8405ec000201cd0010029180007031501226003000086303024c43b6000100c800080146c000201c0c3515041800040381802005130005c07030b4023b6000100e06048ec3ac00022180c090c8758000403a841201003000080708804002260001012000e8cc58c000302400160e8b1800070302402165030000e060480476326
  | 6, 1, 0 => 0x1440c090080152c000224c0c010a00180007032a012010b3001180640004002f60001d4e060480400c00020d87801000898004803824020019b0000807048d420336000100e06008014cc000381862540089580007030246a160830000807030041c2260001c0c431500400c000224c0c0100089800040381880141db0000807529a002006
  | 6, 1, 1 => 0x110c060086444c00020040022198b180006008002c221630000e0600074442f6000100e060480558c00038242201000bd8000446200020019b001180640004001660001c12430080066c000211c0c010008980004038445401003000ae07030c0ac006000180200110b05ec005581c0c0900801800040382402005530000e060085856226
  | 6, 1, 2 => 0xb80e06169b000c000201cbc092e8ed8000703024021659b001260604804002f60014964060480400c000201c001d110cd80007030002c1d11300008070305000b16000100e090080160c00038242201000598000703024020057b000080604848001d6000100e06188055cc000201c0c011d88980004038195a010030000806049b0002c6
  | 6, 1, 3 => 0x1480e06048047ac000201c0c09008798000449824020019b00126060480400166000100eb90480512c005c01c0c09008ed800361e024020017b00008361e00802006000100e06048056ec00020181226000b1800070302402165b30000e0604804003260001c0c09008385ec001b01c12010b0ad800070302402165ab00008060480400b46
  | 6, 1, 4 => 0x100e065d80044c00020186001000b18008603024021917b000080703008023b6000240200198b05ec00038181201158d1800040381854011db000080703024023d6000100c390080058c00020186201128b1800361e02402000b30000e06048d486106000100e0604ae800c000201c1201070cd8000703024020e0b3000ca06048042c196
  | 6, 1, 5 => 0x1c0c090085876c000221812010c8cd800860302402160cb0000807030c0001d6000181201000d058c00048040016198b1800040389c12011db0000e0900074662f6000100c120080044c000201c0c390007580004038246a110830000807030c44a1d6002f80e060480400c000201c0c015eaf18000703024023b17b0000e0604858321d6
  | 6, 1, 6 => 0x100c091d87458c000381812010030d8005b039d012011db0009e0604804002c60001c0c09000d03ac00020188209008ed800040381812c260b0000e09000583a3360001ce4060480476c0403a940c010a001c00046001812010030000e09218440200600010c6061c98800c000201c0c6c00089800040381812015fb00008070480476336
  | 6, 1, 7 => 0x100c020080032c000381802160c8898000403048540100300008070497400c760001c0c54048003ac000201c0c01003198005202018040100300008070302402c560013c0e06048003ac000201c0c260008980004038198814003001080703024021e60015c0c092b00058c004201c0c0900075800062a024020016300008070300400226
  | 6, 1, 8 => 0x1c0c01000d044c00038040016110cd800044601900011db0000807030a802006003300e06048042cc000201812620032d800070302486011db00008090900400336000181212008002cc0003818126c000bd800040381994000eb0000e0100088662f6000100e060480592c002401c0c09008ed800c80381812011db0000c0909004002f6
  | 6, 1, 9 => 0x100e061d87444c000201c0ccf0080180004038199c010030009e070300400226000100e090880476c000201d3a09008ad8000403819360100300108070300400226000100e066680400c00038181226000bd80004030047622163000080604a00020e6000100e093600066c002a81c0c09008ed8000703024d8000b300008070300802006
  | 6, 1, 10 => 0x100e0600895acc00038187201000bd800d50381802006a30000e060495800d36000100e0604841a4c00038181201003458005703818ac001130000e06188044a2f600148a206048003ac00030240200160c980004038244c0019b0000e0604898001660001c0c540080044c000201c4e091300180004349a002001630000e0604b4000166
  | 6, 1, 11 => 0x224c0c09008ed8000403104122600300008070300400d960001c0c0900801b0c000201c0c0900b5d80004039a4d0000eb0000806048003a2c6
  | 7, 0, 0 => 0x201812012e80058e04460181201000b1c080703004280012b8100eb903024020070201c0c0900075b6e044101c0c0900801c080734824020019b81cd20604804001670201c0cda0480400e04038181201002d9ca4040302402001638100e064000428007020d80e090080056e04038181201002d5cb6040381812000eb8100c091a804002c7
  | 7, 0, 1 => 0x100e06048d420c044601c0c0900075c08070480400336fb8100c7404804002c70201812680080058e04038181201000c9c080703004ac001138100e066f024020072d8100e06048047ae640201c0c09008eddba04038181201003948080703024001d70201c0c09008001ce046e01c0c0900801c0807030246a000eb81c0c0900800562f7
  | 7, 0, 2 => 0x1c0c092180400c043281c0c0900801c0807031d012000eb81c0c0940004002f70201c0c09340003ae0403819c20900801c0e0618824020017b8100e060480400e070218c0e060480476e040381812000c875c080703024023b1138100e0662024020070201c74060480476e070302402000b0adc00480381812010030106c070300400227
  | 7, 0, 3 => 0x201cbc060485000e040381812015e801c080703024020072b8100e3113824020070201c0c090085076e04039a4126800801c080703024020045b8100e0604804003b70201c0c090084076e07030240200128bdc08860302402000cb8100e0604b90020070001118064000400c0403818120100359c08070338c1201003b8808070302402007
  | 7, 0, 4 => 0x1701c0c091680400e000201c0c000e889808061890412010038100e09008004a337000100e090880400c070302402000b095cb604038180200113811cc0703024020070201c12800080066e04038c41201000cdc080703004002219b81c0c0940004001670201c0c09008ec5ee045901c0c0900801c0e061882402000b3800080600800442c6
  | 7, 0, 5 => 0x22300e060080044e040381812011d969c08070310012140038100e060480400ec71b01c0c09008005ee0703025d60100059c0e067502402000b38106c070300802007290100e060080044ee90201c0c0900801c08077401812010038100e061a80400227022180e060480400e0403824020019b9dc08070302402161db8112c070302402007
  | 7, 0, 6 => 0x21780c090080058e0403818d00100089de20403818120100380008361e02402006020d80e090080066e3603818120100059c08f00381812010038100e060080032227000100e06048041cc04038240256000cdc080703025de010038100eee03024020070201dda060480400e2e020181201000b1c080703004ba0011380008930302402006
  | 7, 0, 7 => 0x201c0c090080146e0434a4c0c0900801cb60703024020017b8100e5e03024001d7023d00e060480400e000211c0c09008018080703024023b0eb81c0c0900800662f7320100e060480400e0403bcc0c0900801c08070302402007938000c0900800582f60001c0c090085856c2e0201c0c0900075cae040381812011db8100e063a00400227
  | 7, 0, 8 => 0x2d81c0c09008002ce04031001201000b1c086303818120100381c0c091a804002f7000100e060480476c00022180c090086580e0604804001619b8100e060480400227000101201000cc58c04038186a2a00801c90040381812011db8000c09008002c2c60001c0c09000745ec04038e80c0900801d9804038181201003bd408070302402007
  | 7, 0, 9 => 0x201c0cf60480400e0403818124c00801c08070310012000eb8100e091a80400337038181235008002ce041f81c0c0100089c0806048b4020016381c0c0900974002f74313c0e060480400e8c038181201000bdc000403824001d19b0000e06048002c1d60201c0c0100088e0e043a81c0c09008edca40703024020017b96c08070480400337
  | 7, 0, 10 => 0x201c0c09008ecece043181c0c3900801c08070312812010038100e067c82402007022300e090080066e04039a40c09008edc0e0604804ba000b38100e06048b4001d72c8100e060480400e8c03818120100059c0e06049a0020017b8100ef80302402007038181201000645ee520201c1201000cdca4070302402000b3811ee070302402007
  | 7, 0, 11 => 0x201c0c090100400e04030240200163fdc08072f01802001138100e06048a8020070201dfc060480400e047e81c0c0900801daa0403818020011381c0c0934004001670201c0c31008004ae040382402000c8cdc08077e01812010038b8080703004002277d8100e060480400e070302402000b065c0807031dc12011db8100e0604be802007
  | 7, 0, 12 => 0x100e06049b000c000201c0200110cda04040381812010038000e06008002c226020181201000ec58e04039c40c0100089e0204038181201003800080604848020062b8100e060480400e0403a940c0900801c08078001812010038100e0604804766b70201c0c090080148e00038180200110bd8080703024022b1db8100e060480400bc7
  | 7, 0, 13 => 0x201c0c090089476e0403818130500801c08070302402008238100e06048003ae57240100e060480400e040381812001d875c08072881812000eb81c0c091a90c020070201c0c0900800a0e040381812010040dc0807030f012000eb8100e0604a00023b70201c0c310480476e040381812000e8b1c080703004c4001138100e062000400227
  | 7, 0, 14 => 0x201c0c2d0085000f0a0201c0c0900801c0807048d4220100381cbc0604804002f72b8100e061800400e040381812000ec25c080703024020065b8000807030244c006021d40e060480400f080201c0c0900801c08860302402001638b80e0604804002f70201c0d070480400e000201c0c090080180807030b402001138100e090080067067
  | 7, 0, 15 => 0x100e061c80400c041b01c0c09008edc0807030261a010038100e6903024020070201cbc090080066e0403c300c0900801c080703024001d76381cbc060480400167000100e06188044ac040381812012b0edc00070302402160cb0100c0900800590b7170100e090080066e044301c0c0900075c08074e81812010038b80e060480400167
  | 7, 1, 0 => 0x201c0c010008858e0403818120100199e2004038181201003811180604a00020070201c0c096100476e07030240262000bdc0e0620024020017b948080604a0002007320100c090080058e000201c0c30008018080604804002c7938100e063b824020070001c1201000cc5ec04038181201001d9c080604804002c87b8100f0e0302402007
  | 7, 1, 1 => 0x218c0c090080058e040381812011da25c0e0604804c4000b381c0c400480400167000100c09008ec58c040381802bd00089c080703200d0010038100e0600800762270201ca2060080044e04030240200110b1cc8040381812000eb8000e060480400346020e80c090080058e0403818780100089c000704804001619b148080703024020e7
  | 7, 1, 2 => 0x201c0c090085856e000201c0c091d875808060480428001638100c0900800202c70201c122d0080066e0403c4c0c0900801c080703024001d1138009e0703024020060201c7406048003ae5b0201c0c09008edc0084038181201003012240703024020070201c0c098880400e040381812011d8cdc080704804c40019b8100e400480400337
  | 7, 1, 3 => 0x201812010005858e040381a280900801c080703024001d17b8100e0604804002570201c0c310489800e0403818127f00801ca4040381812011db81c0c09008005e327290106c060480400e002b81c0c092b00180807030c412010038100e06048d4023b7022180e060080044e0003818a809008018080604804002c17b810c60703024001d7
  | 7, 1, 4 => 0x201c0c098c00400e040381812000b075c0807031d012011db8100e06049a0023b70201c0c09008007ae07030240200160bdc080703024f2010038100e3a04804002b70245c0e060480400e040381812010c8edc08360302402000cb8100e060480400877024580e060480400e040381812012e8ede2a04038181201003811180703024023b7
  | 7, 1, 5 => 0x20d80e060480400e57020181201000b1c0e061e02402000b38100e0900800662c70381812010005858e7c0201c0c0900801cca070302402000b38100e060480400947320100e060080044e042381c0c0900801c0e0604804003b17b81c0c09008005f1a70201c0d190480400e040381812eb00801c0807033a8120100381c0c3c04804002f7
  | 7, 1, 6 => 0x148a2060480400c0403818020011351cae040381812000eb8100e0604b08020070218c0e060080044e040302402000e8b1c000403818023b1132180e0604804002f70201d22060480400e040381812000ec71c08070302402006938100e0604804011b70201c74060080044e040382402001d8cdc080728824020019b81c0c09008002c3b7
  | 7, 1, 7 => 0x201c0c098f00400e07030c4a80900801cb6040381812010038000e0604804003260201c0c4c0080044e04038180200110bdc0004039a4d0010030110c070480400337000100c090080058c8603818120100059c08070300428001138100e0600800202278e8100e060480400e04030246a1200801ca45b0381812010038100e060480400a97
  | 7, 1, 8 => 0x201cbc060480476e000201c7409008ad890070302402001db810d20604804002c70201c0c0900800e6e000218c0c09310018a4040381812010038b8080703024023b70201c0c091a80400e64038181201000bdc002e038185a010030100e06008002c227024800e060480400f1f0201c0c0900801c00040381812000eb0100e0600800444b7
  | 7, 1, 9 => 0x2b8100e060080044e071d018120100059c09230381812010038100e0604c88020070201cd206048003af210201c0c0900801cc60703024020017b8000e0604804762f6320100e090080066e07030240200110bdcc8070302402000b38100e060080044bc7000100e062005000c044601c0c0900801c0e3a03024020017b800080703024023d6
  | 7, 1, 10 => 0x201c0c400480476e040381812010b065c080703004001d11381c747203024020070218c0e090080066e000201c12011d8cd8c6070302402000b38000e06048042c3b60201c0c0900801a6e04030240200158b1c080704804002219b81c0c0900850002f7038181201000405ee070302402000b089c08070302402005738100e3a0480400337
  | 7, 1, 11 => 0x201862090080058e0403818120100229c00040381802001130100e0900800662f70201c0c091680476f270201c0c0900801c0e0604804002f9338100f2503024020070201c12010a00066e04038240200080cdc0e060480428000b38100e0604800561d70381812010005820e049201c0c0900801c08070300400221f38100e0604804c43b7
  | 7, 1, 12 => 0x420100e060480400e0403818620900895c092b0381812010038b8080703024d80070201c0c09400003ae0403818620900075c0807034a812010038100e060480401067000100e5e0497400c041f81c0c0900801c080604804002516381c0c09008005f2970201c12010005866e0403ae40c09008edc08070302402005038100e0604ca002007
  | 7, 1, 13 => 0x2b81c0c09008002ce0403818132e00801daa040381812010038100c0900958002c7038181201000745ee003201c0c0900859808079681812010038100e060480400b17170100e060480400e0403824020019cb1c0807030246001003800900703024023b60201cd2060080044e0403818120012875c080703024720100395c0e0604804002f7
  | 7, 1, 14 => 0x20181201000b236e000201c0c02008018080703024020063b8100e061e024023b7024c40e060480400e000201c0c2a008018080703024023b1638106c0604804002c7038181201000be06e04039780c0900801c08073481802140038100e060480476c170201c0c091a80020e0403cc00c0900801cae0403824020019b8100f2f0302402007
  | 7, 1, 15 => 0x201c0c400480400e044301c0c09008edc08060480400331638100e060480401337000100e090080066c0003818120100059808073881812010038100e0900800670470201c0d320480400e000201c4e0900801808360381812000eb8100e09008003a337038181201000583ae04039440c09008edc000703024020017b0100e060080056227
  | 7, 2, 0 => 0x9340381812010038100e06048003a3370201c0c0900800a6e0403818020012889c080703024020059b8000806048003a2c603a740c09008002ce002d81ce8090080180e6903024020017b800080620824020062d8100c090080058e0403819000100089c0807030c402001138000e720302402006
  | 8, 0, 0 => 0x201c0c09008003ae570201c0c0900801c08070302402000b38100e0604804002f70201c0c090085000e0403818120100041c0863038181201003800080703024023b60201c0c090080044e04038e80c0900801cc8040381812010038110c0703024020070201c0c090080076e04039440c0900801c0807030f012010038100e0604804002c7
  | 8, 0, 1 => 0x201c0c090097400e044601c0c0900801ca4040381812010038100e06048d402007000100e06048003ac5b0201c0c0900801c080703024020019b800080604804002c6020d80e060480400e040381812012b001c080703024020012b8100e0604a00020070201c0c310480400e04038181201000adc080734818120100380008070302402006
  | 8, 0, 2 => 0x201c0c091680400e0403818120131001c0807031001201003800080704804003360001c0c09008002cc00038181201000bd808072f01812010038b808070302402007000100e060080044c0403818e80900801c080703024d0010038100e060480400197
  | 9, 0, 0 => 0x8070302402006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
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
  | 0, 0 => 0xfff0003fff000000000000000000000000000000000000000000000000000000f80f803e00ffc0000000000000000000000000000000000000000000000000000870f0c20100fe00000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000f80f803e00000000000000000000000000000000000000000000000000000000c60c0031e0f000000000000000000000000000000000000000000000000000003183710c1e0f3f0000000000000000000000000000000000000000000000000000700ec1ddeef9
  | 0, 1 => 0x39838f0fc2e1380000000000000000000000000000000000000000000000000000700ec1dd000000000000000000000000000000000000000000000000000000c60c7e0e1f0fc10000000000000000000000000000000000000000000000000036730ecde10f0000000000000000000000000000000000000000000000000000f8007ffe00003f00000000000000000000000000000000000000000000000000c67c70f03d1ec700000000000000000000000000000000000000000000000000c60c7e31e0f03e00000000000000000000000000000000000000000000000000318c8ecc1ef0c0
  | 0, 2 => 0x700001dd00000000000000000000000000000000000000000000000000000000700ec000000000000000000000000000000000000000000000000000000000ff8fff00000000000000000000000000000000000000000000000000000000000000700000003e00000000000000000000000000000000000000000000000000007ff101dd11060000000000000000000000000000000000000000000000000031f0000ddf0000000000000000000000000000000000000000000000000000003003000c00efc000000000000000000000000000000000000000000000000000000000001c0e39
  | 0, 3 => 0xce0c80323c1e390000000000000000000000000000000000000000000000000000700ec000000000000000000000000000000000000000000000000000000000ce7c8ef3e1f0c000000000000000000000000000000000000000000000000000c1fc01f01ff00100000000000000000000000000000000000000000000000000c60381f1e00fc10000000000000000000000000000000000000000000000000000700efe2211060000000000000000000000000000000000000000000000000000700001dd000000000000000000000000000000000000000000000000000000fff0000000ffff
  | 0, 4 => 0xc00c003000fec000000000000000000000000000000000000000000000000000000070001c0e3f0000000000000000000000000000000000000000000000000000000e01c0e0380000000000000000000000000000000000000000000000000000000e01dceef9000000000000000000000000000000000000000000000000000780710022eec60000000000000000000000000000000000000000000000000039f381ce1f0fc100000000000000000000000000000000000000000000000000ff8ff13fffffff00000000000000000000000000000000000000000000000000f80f8001ff003f
  | 0, 5 => 0x3fffffff00000000000000000000000000000000000000000000000000fffffff1e0f03e00000000000000000000000000000000000000000000000000c60c7e0000000000000000000000000000000000000000000000000000000000000fffc000ffff000000000000000000000000000000000000000000000000000000000000eec00000000000000000000000000000000000000000000000000000007e01c0e03e000000000000000000000000000000000000000000000000000000000000eec00000000000000000000000000000000000000000000000000031837133e1f0c0
  | 0, 6 => 0x3983f10e1e0f3f00000000000000000000000000000000000000000000000000ffff803fffffc00000000000000000000000000000000000000000000000000031f37fcddfefff00000000000000000000000000000000000000000000000000ff8ff13fffffff0000000000000000000000000000000000000000000000000007f07fc1ff003f0000000000000000000000000000000000000000000000000000000001ddeef900000000000000000000000000000000000000000000000000c67c7ef1fdfeff00000000000000000000000000000000000000000000000000c60c7e0000003e
  | 0, 7 => 0xfff381ffff0fc10000000000000000000000000000000000000000000000000039f0000e1f00000000000000000000000000000000000000000000000000000000700ec000eec000000000000000000000000000000000000000000000000000f800003e00000000000000000000000000000000000000000000000000000000ff8ff13e22110600000000000000000000000000000000000000000000000000f87f8effddfff900000000000000000000000000000000000000000000000000c6007031e0003e00000000000000000000000000000000000000000000000000c600700000003e
  | 0, 8 => 0xffff803fff000000000000000000000000000000000000000000000000000000c60c7e3000f03e00000000000000000000000000000000000000000000000000fff001ffff000100000000000000000000000000000000000000000000000000fff381ffff00000000000000000000000000000000000000000000000000000031f37fc000000000000000000000000000000000000000000000000000000000c6000031e0000000000000000000000000000000000000000000000000000000c6700031fd000000000000000000000000000000000000000000000000000000f78f7f3dfeff3f
  | 0, 9 => 0xfff00ec000000000000000000000000000000000000000000000000000000000ffff81fe3f1fc100000000000000000000000000000000000000000000000000ffff803fff11000000000000000000000000000000000000000000000000000039f3f1ce1f0fff000000000000000000000000000000000000000000000000003183010c1e0f0100000000000000000000000000000000000000000000000000f783713dfe0f3f00000000000000000000000000000000000000000000000000c60c0e31e0f03800000000000000000000000000000000000000000000000000fffffffe221106
  | 0, 10 => 0xffffffcc1e0f3f000000000000000000000000000000000000000000000000003183710000000000000000000000000000000000000000000000000000000000fffffff020100600000000000000000000000000000000000000000000000000c67c7ec000000000000000000000000000000000000000000000000000000000000ff10000110600000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000000001ceef9
  | 0, 11 => 0xff8f803e22ffc000000000000000000000000000000000000000000000000000f98ff13e1effff000000000000000000000000000000000000000000000000003003000c000f0000000000000000000000000000000000000000000000000000fffffff220100000000000000000000000000000000000000000000000000000fffffffe00ffc000000000000000000000000000000000000000000000000000ff8ff10000000000000000000000000000000000000000000000000000000000ffffffc000003e0000000000000000000000000000000000000000000000000000000031fdfeff
  | 0, 12 => 0xff8ff13e0011000000000000000000000000000000000000000000000000000000700e01dde03800000000000000000000000000000000000000000000000000fff00effff000000000000000000000000000000000000000000000000000000ffffffc1ddeef900000000000000000000000000000000000000000000000000fff3713fff0f3f000000000000000000000000000000000000000000000000003180000c1e000000000000000000000000000000000000000000000000000000c60c7e31e0f00000000000000000000000000000000000000000000000000000ce7c8ef1e0f000
  | 0, 13 => 0xffffffc02200060000000000000000000000000000000000000000000000000039f38fc000000000000000000000000000000000000000000000000000000000c67c0ef1e1f0c0000000000000000000000000000000000000000000000000003183710000003e00000000000000000000000000000000000000000000000000ff80003e22000000000000000000000000000000000000000000000000000000fff00001dd000000000000000000000000000000000000000000000000000000fe0ffe3fe0fffe00000000000000000000000000000000000000000000000000c00c003000f000
  | 0, 14 => 0xff8fff3fe2f13e00000000000000000000000000000000000000000000000000c60c703020100600000000000000000000000000000000000000000000000000fffff13fff110600000000000000000000000000000000000000000000000000f80f8000000000000000000000000000000000000000000000000000000000000780710022000600000000000000000000000000000000000000000000000000f87f8ec000000000000000000000000000000000000000000000000000000000f9ff81fe1fffc1000000000000000000000000000000000000000000000000003803800e000fc0
  | 0, 15 => 0x31837f0ddeef3f0000000000000000000000000000000000000000000000000039f381ffffffc100000000000000000000000000000000000000000000000000c60c7e33e1f0fe00000000000000000000000000000000000000000000000000ffffffc000eec000000000000000000000000000000000000000000000000000c00c7e31c0f03e0000000000000000000000000000000000000000000000000039ff8fce1fffc10000000000000000000000000000000000000000000000000000707ec1ddeeff0000000000000000000000000000000000000000000000000000037fc000efff
  | 1, 0 => 0x87080c20100c000000000000000000000000000000000000000000000000000fff00effffeef90000000000000000000000000000000000000000000000000000700ec1dde03800000000000000000000000000000000000000000000000000fffffffe00000000000000000000000000000000000000000000000000000000f78f7f0000000000000000000000000000000000000000000000000000000000fffc003ffff00000000000000000000000000000000000000000000000000000f80c003e00f00000000000000000000000000000000000000000000000000000c6000031e00000
  | 1, 1 => 0xc60cfef1e0f0fe00000000000000000000000000000000000000000000000000fffc803fff10000000000000000000000000000000000000000000000000000039f3800e1f0fc000000000000000000000000000000000000000000000000000fffc7e3ffff03e0000000000000000000000000000000000000000000000000000000001ff003f0000000000000000000000000000000000000000000000000000007fc000003f00000000000000000000000000000000000000000000000000f80f803e00110000000000000000000000000000000000000000000000000000000c7ec000feff
  | 1, 2 => 0x700ec1dd0e3900000000000000000000000000000000000000000000000000fff0703fff003e00000000000000000000000000000000000000000000000000c60c7e01c0e03e000000000000000000000000000000000000000000000000000000000e1f0fc100000000000000000000000000000000000000000000000000fe00003fe0000000000000000000000000000000000000000000000000000000c60c7031e0f03e00000000000000000000000000000000000000000000000000ff8fff3ffeffff00000000000000000000000000000000000000000000000000ff8ff13e22ffff
  | 1, 3 => 0xffe0000fffe0000000000000000000000000000000000000000000000000000007001c0003e00000000000000000000000000000000000000000000000000f87f8efe00ffc00000000000000000000000000000000000000000000000000000700ec1ddffff0000000000000000000000000000000000000000000000000000007e0000003e00000000000000000000000000000000000000000000000000fffffffe22000000000000000000000000000000000000000000000000000000fe0f803e20ffc00000000000000000000000000000000000000000000000000000700ec1ddeec0
  | 1, 4 => 0xf8700efe0000000000000000000000000000000000000000000000000000000039f3010e1f0f0100000000000000000000000000000000000000000000000000fe0f803fe0ffc00000000000000000000000000000000000000000000000000001f001c01f000100000000000000000000000000000000000000000000000000000381c0000fc10000000000000000000000000000000000000000000000000039f381cc1e0f0100000000000000000000000000000000000000000000000000f98f813e02ffc00000000000000000000000000000000000000000000000000000700001dd0e39
  | 1, 5 => 0x3fffeef900000000000000000000000000000000000000000000000000fffff1fe3f1fc700000000000000000000000000000000000000000000000000c6007e31e0e03e0000000000000000000000000000000000000000000000000000700ec1ffeeff00000000000000000000000000000000000000000000000000ffffffc00011060000000000000000000000000000000000000000000000000006707ec1fd003f000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000f80f800000eec0
  | 1, 6 => 0x700ec1c0eef80000000000000000000000000000000000000000000000000000700001ddeec0000000000000000000000000000000000000000000000000000000003e2211060000000000000000000000000000000000000000000000000000007fc000ffff0000000000000000000000000000000000000000000000000000000e01c0eef800000000000000000000000000000000000000000000000000ffff803e00ffc00000000000000000000000000000000000000000000000000000000e01dcee390000000000000000000000000000000000000000000000000001f07fc1df003f
  | 1, 7 => 0x700001ddeef900000000000000000000000000000000000000000000000000ffffffce0201000000000000000000000000000000000000000000000000000039f38fcfdfeff900000000000000000000000000000000000000000000000000007000c01d0ec1000000000000000000000000000000000000000000000000003983f10e1e0fff000000000000000000000000000000000000000000000000003183710e1f0fff00000000000000000000000000000000000000000000000000ff8ff13e22ffc600000000000000000000000000000000000000000000000000fffffffe001100
  | 1, 8 => 0x6700ec1e100000000000000000000000000000000000000000000000000000039f3ffce1f0fff00000000000000000000000000000000000000000000000000ff8ff13fff113f00000000000000000000000000000000000000000000000000f78f7f0c1e0f3f0000000000000000000000000000000000000000000000000000000001ffffff00000000000000000000000000000000000000000000000000ff8ff13e3e1f3f000000000000000000000000000000000000000000000000003183710c02010600000000000000000000000000000000000000000000000000fff3813fff0100
  | 1, 9 => 0xc60c7e31e0003e00000000000000000000000000000000000000000000000000c60c7ff1e0f03f00000000000000000000000000000000000000000000000000ce0cfe33e0f03e00000000000000000000000000000000000000000000000000ffffffc1dd000000000000000000000000000000000000000000000000000000000c8ec000f0c000000000000000000000000000000000000000000000000000ce0cfe33e0f0fe0000000000000000000000000000000000000000000000000000700ec01ceef900000000000000000000000000000000000000000000000000ffffffcc020106
  | 1, 10 => 0xff8ff13e220000000000000000000000000000000000000000000000000000003983810e02010000000000000000000000000000000000000000000000000000ffffffce1f0fc10000000000000000000000000000000000000000000000000039f381c00000000000000000000000000000000000000000000000000000000000000033e1f0c000000000000000000000000000000000000000000000000000ce0c8032201000000000000000000000000000000000000000000000000000000000003fddfff9000000000000000000000000000000000000000000000000000000700000003e
  | 1, 11 => 0x18071001e003f00000000000000000000000000000000000000000000000000c67c7ec1ddeef900000000000000000000000000000000000000000000000000fffffff1fdfeff00000000000000000000000000000000000000000000000000fffc7e31e0f03e00000000000000000000000000000000000000000000000000ce7c8ec000000000000000000000000000000000000000000000000000000000c07c0ef1ddfef90000000000000000000000000000000000000000000000000031f301cc1f0fc1000000000000000000000000000000000000000000000000000000000ddfefff
  | 1, 12 => 0x7f07fc000000000000000000000000000000000000000000000000000000000fffc7efffffeff00000000000000000000000000000000000000000000000000c60c0e31e0f00000000000000000000000000000000000000000000000000000c00c703000f03e00000000000000000000000000000000000000000000000000c60c7e31e0fefe00000000000000000000000000000000000000000000000000ffffffcc1e000000000000000000000000000000000000000000000000000000f7ff7ffdffffff0000000000000000000000000000000000000000000000000000700ec01c0e39
  | 1, 13 => 0x30730ecdddeff900000000000000000000000000000000000000000000000000f80f803e1cfff900000000000000000000000000000000000000000000000000f98ff10c1e0f3f0000000000000000000000000000000000000000000000000000700ec1c1e0c00000000000000000000000000000000000000000000000000031f37fcc1e0f3f00000000000000000000000000000000000000000000000000c67c7ef1e0f03e00000000000000000000000000000000000000000000000000ffffffcc000f0000000000000000000000000000000000000000000000000000f98f803e1effc0
  | 1, 14 => 0xfff00e3fffe03800000000000000000000000000000000000000000000000000c60c7e31fcfe3f00000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000fff0003fffeec000000000000000000000000000000000000000000000000000f87f8ec1ddeef90000000000000000000000000000000000000000000000000000000ec000eef900000000000000000000000000000000000000000000000000fffffff1e0000000000000000000000000000000000000000000000000000000fff0003fff0e39
  | 1, 15 => 0xfffc000000000000000000000000000000000000000000000000000000000f8700effddeef900000000000000000000000000000000000000000000000000ffff8efffffff900000000000000000000000000000000000000000000000000f9ffffffdfffff00000000000000000000000000000000000000000000000000ffffffc1c0e0380000000000000000000000000000000000000000000000000031f37fc1ddeef900000000000000000000000000000000000000000000000000c6700ef1fdeef900000000000000000000000000000000000000000000000000f98ff13e00ffc0
  | 2, 0 => 0xf78f7f31e0f03e0000000000000000000000000000000000000000000000000006007e01e0003e000000000000000000000000000000000000000000000000003183710c1eefff0000000000000000000000000000000000000000000000000000700ec1dd00390000000000000000000000000000000000000000000000000000000031e0f03e00000000000000000000000000000000000000000000000000ffffffcddfefff00000000000000000000000000000000000000000000000000ffffffc01c0e3900000000000000000000000000000000000000000000000000fe7ffefffdffff
  | 2, 1 => 0xf800000ffc000000000000000000000000000000000000000000000000000fe0ffe31e0f03e00000000000000000000000000000000000000000000000000c6000e31e0e03800000000000000000000000000000000000000000000000000f80f8e3fc0fff80000000000000000000000000000000000000000000000000000037100000f3f00000000000000000000000000000000000000000000000000fffffff000f00000000000000000000000000000000000000000000000000000c80c803200f0c000000000000000000000000000000000000000000000000000ffffffffffeef9
  | 2, 2 => 0xfff3713fff000000000000000000000000000000000000000000000000000000fff00ec1ddeef900000000000000000000000000000000000000000000000000ffffffffe0fffe00000000000000000000000000000000000000000000000000f60f7e3de0ff3e00000000000000000000000000000000000000000000000000fe0ffe3e00ffc000000000000000000000000000000000000000000000000000fff3003fff0f0000000000000000000000000000000000000000000000000000c60c7e01c0e03800000000000000000000000000000000000000000000000000ffffffffff0f3f
  | 2, 3 => 0xfffffffdfeff3f0000000000000000000000000000000000000000000000000031f00ecddfeef900000000000000000000000000000000000000000000000000ffffffffddfff900000000000000000000000000000000000000000000000000ce700033e1000000000000000000000000000000000000000000000000000000000c7e0000f03e000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000000f18f713c1eff3f00000000000000000000000000000000000000000000000000c60c7e3000f000
  | 2, 4 => 0xfffffffe1effff000000000000000000000000000000000000000000000000000000003e00ffc000000000000000000000000000000000000000000000000000f983713e1e0f3f00000000000000000000000000000000000000000000000000ffff7f3fffff3f00000000000000000000000000000000000000000000000000fff37fffffefff00000000000000000000000000000000000000000000000000c00c0e31c0f03800000000000000000000000000000000000000000000000000fffffffffff03e00000000000000000000000000000000000000000000000000fffffe3ffffffe
  | 2, 5 => 0xf87f803fddffc00000000000000000000000000000000000000000000000000031f3710ddf0f3f00000000000000000000000000000000000000000000000000f80ff03e00fffe0000000000000000000000000000000000000000000000000007f00001ff000000000000000000000000000000000000000000000000000000fffc7e3fff000000000000000000000000000000000000000000000000000000c67c7e31fdf03e000000000000000000000000000000000000000000000000000000000c1e0f3f00000000000000000000000000000000000000000000000000c60c7e31e00000
  | 2, 6 => 0xfff3710c1e0f3f0000000000000000000000000000000000000000000000000000700ec1c0e03800000000000000000000000000000000000000000000000000f78c7e3dfef03e00000000000000000000000000000000000000000000000000fffff13fffffff00000000000000000000000000000000000000000000000000fe0c7e3fe0f03e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0483fff445400000000000000000000000000000000000000000000000000f84fa4be89ffca00000000000000000000000000000000000000000000000000ad4af2aa6733fe00000000000000000000000000000000000000000000000000ffffffc11088a100000000000000000000000000000000000000000000000000f84fa4be89ccc000000000000000000000000000000000000000000000000000e72e6c39e6f31e00000000000000000000000000000000000000000000000000b59b736c7e3f3f000000000000000000000000000000000000000000000000005af59fd7ddeef9
  | 0, 1 => 0x42241e11c4e238000000000000000000000000000000000000000000000000005af59fd7ddccf100000000000000000000000000000000000000000000000000e72e7e0709846000000000000000000000000000000000000000000000000000b22b282d083f0a00000000000000000000000000000000000000000000000000f840137e89446100000000000000000000000000000000000000000000000000bddbe1ee3b1dc700000000000000000000000000000000000000000000000000e72e7e39e6f33e00000000000000000000000000000000000000000000000000b594c4ac7e8494
  | 0, 2 => 0xfff0483fff4454000000000000000000000000000000000000000000000000005af59fc11088a100000000000000000000000000000000000000000000000000ffffffc11088a100000000000000000000000000000000000000000000000000a50a722866333e000000000000000000000000000000000000000000000000005afa2817dd555200000000000000000000000000000000000000000000000000fff0483fff445400000000000000000000000000000000000000000000000000f84fa4be89ffca00000000000000000000000000000000000000000000000000109113445c2e39
  | 0, 3 => 0x109113445c2e39000000000000000000000000000000000000000000000000005af59fd799cce1000000000000000000000000000000000000000000000000004a648c9381c0c000000000000000000000000000000000000000000000000000e09e257890f30b00000000000000000000000000000000000000000000000000e721c9f9e64895000000000000000000000000000000000000000000000000005af59fe93299a7000000000000000000000000000000000000000000000000005af00817dd445000000000000000000000000000000000000000000000000000fff0480110330a
  | 0, 4 => 0xf84fa4be89ffca00000000000000000000000000000000000000000000000000b59b736c7e3f3f0000000000000000000000000000000000000000000000000042241e11c4e238000000000000000000000000000000000000000000000000005af59fd7ddeef9000000000000000000000000000000000000000000000000005d45c496abeecc0000000000000000000000000000000000000000000000000018d181c6190cc100000000000000000000000000000000000000000000000000a50a602866331e00000000000000000000000000000000000000000000000000f84fa480668894
  | 0, 5 => 0x3eef775e00000000000000000000000000000000000000000000000000fffffff9f6fbbf00000000000000000000000000000000000000000000000000e72e7e0100802000000000000000000000000000000000000000000000000000000fb7c000bbab000000000000000000000000000000000000000000000000005845849689eec800000000000000000000000000000000000000000000000000e72e7e39e6f33e00000000000000000000000000000000000000000000000000f84fa4be89ffca00000000000000000000000000000000000000000000000000b59b7352914861
  | 0, 6 => 0xb59b736c7e3f3f00000000000000000000000000000000000000000000000000ffffecbfffffde00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000a50a603eef775e0000000000000000000000000000000000000000000000000007b05b417600350000000000000000000000000000000000000000000000000000000016cd665800000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000e72e7e2966b33e
  | 0, 7 => 0xfff1c9ffff4cd50000000000000000000000000000000000000000000000000018d00006190440000000000000000000000000000000000000000000000000005af59fd799eee900000000000000000000000000000000000000000000000000f840003e89444000000000000000000000000000000000000000000000000000a50a602822110600000000000000000000000000000000000000000000000000faffbfffddfffb00000000000000000000000000000000000000000000000000e72a7a39e6733e00000000000000000000000000000000000000000000000000e72a7a2966333e
  | 0, 8 => 0xffffecbfffccd400000000000000000000000000000000000000000000000000e72e7e39e6f33e00000000000000000000000000000000000000000000000000fff0497fff445500000000000000000000000000000000000000000000000000fff1c9ffff4cd500000000000000000000000000000000000000000000000000ffffffc11088a100000000000000000000000000000000000000000000000000e72a6839e6731e00000000000000000000000000000000000000000000000000fff0483fff445400000000000000000000000000000000000000000000000000f7bf7f7dfeff3f
  | 0, 9 => 0xfff5dfc11088a10000000000000000000000000000000000000000000000000018d181c6190cc100000000000000000000000000000000000000000000000000fffa683fff555600000000000000000000000000000000000000000000000000bddbf3ee7f3fff0000000000000000000000000000000000000000000000000010910144180c0100000000000000000000000000000000000000000000000000f7bb7b7dfe7f3f00000000000000000000000000000000000000000000000000e72e7e39e6f33e00000000000000000000000000000000000000000000000000ffffffe93299a7
  | 0, 10 => 0xffffffed7ebfbf00000000000000000000000000000000000000000000000000b59b734010082100000000000000000000000000000000000000000000000000ffffffe93299a700000000000000000000000000000000000000000000000000ffffffc11088a100000000000000000000000000000000000000000000000000000a200000110200000000000000000000000000000000000000000000000000ffffffffffccf500000000000000000000000000000000000000000000000000fff048011000000000000000000000000000000000000000000000000000000058d597d6ddeef9
  | 0, 11 => 0xfd4fe4beabffce00000000000000000000000000000000000000000000000000fddff7feffffff00000000000000000000000000000000000000000000000000b00b202c083f0a00000000000000000000000000000000000000000000000000ffffffc11088a100000000000000000000000000000000000000000000000000ffffffff99ffeb00000000000000000000000000000000000000000000000000a50a600000000000000000000000000000000000000000000000000000000000ffffffe976bbbf000000000000000000000000000000000000000000000000000000003eef775e
  | 0, 12 => 0xa50a6028001102000000000000000000000000000000000000000000000000005af41e17dde67800000000000000000000000000000000000000000000000000fff5dfffffccf500000000000000000000000000000000000000000000000000ffffffd7ddeef900000000000000000000000000000000000000000000000000fffb7b7fff7f7f00000000000000000000000000000000000000000000000000b590402c7e041400000000000000000000000000000000000000000000000000e72e7e39e6f33e000000000000000000000000000000000000000000000000004a648c9180c080
  | 0, 13 => 0xffffffc13288a5000000000000000000000000000000000000000000000000005af59fc11088a1000000000000000000000000000000000000000000000000004a648c9381c0c000000000000000000000000000000000000000000000000000b59b7368763b3f00000000000000000000000000000000000000000000000000a500402822000400000000000000000000000000000000000000000000000000fff04817dd445000000000000000000000000000000000000000000000000000ff6ffebfeffffe00000000000000000000000000000000000000000000000000e00e243880f30a
  | 0, 14 => 0xe72e7e39e6f33e00000000000000000000000000000000000000000000000000a50a602822110600000000000000000000000000000000000000000000000000fffa683fff555600000000000000000000000000000000000000000000000000f84fa480008880000000000000000000000000000000000000000000000000000500400022000400000000000000000000000000000000000000000000000000faffbfc11088a100000000000000000000000000000000000000000000000000f8dfa5fe99ffcb0000000000000000000000000000000000000000000000000018418086090cc0
  | 0, 15 => 0xf7bf7f7dfeff3f0000000000000000000000000000000000000000000000000018d181d6994cc100000000000000000000000000000000000000000000000000e72e7e3be7f37e00000000000000000000000000000000000000000000000000ffffffd799eee900000000000000000000000000000000000000000000000000e72e7e39e6f33e0000000000000000000000000000000000000000000000000018d585c6198cc100000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000fb7c000bbab
  | 1, 0 => 0x84080820100c000000000000000000000000000000000000000000000000000fff5dfffffeefd000000000000000000000000000000000000000000000000005af59fd7ddeef900000000000000000000000000000000000000000000000000ffffffff99cce100000000000000000000000000000000000000000000000000f7bf7f4110882100000000000000000000000000000000000000000000000000fffe6c3ffff75e00000000000000000000000000000000000000000000000000f84e243e89f74a00000000000000000000000000000000000000000000000000e7204839e64014
  | 1, 1 => 0xe72efeb9e6f3be00000000000000000000000000000000000000000000000000fff0483fff44540000000000000000000000000000000000000000000000000018d18086190cc000000000000000000000000000000000000000000000000000fffe7e3ffff77e0000000000000000000000000000000000000000000000000000000000660014000000000000000000000000000000000000000000000000000000134000002100000000000000000000000000000000000000000000000000a00a202800110200000000000000000000000000000000000000000000000000000fb7c000bbab
  | 1, 2 => 0x5af59fd7ddeef900000000000000000000000000000000000000000000000000fffa7a3fff777e00000000000000000000000000000000000000000000000000e72e7e39e6f33e000000000000000000000000000000000000000000000000000000000609044000000000000000000000000000000000000000000000000000ff60483fef445400000000000000000000000000000000000000000000000000e72e7e39e6f33e00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000a50a602822330e
  | 1, 3 => 0xfb68000bbaa00000000000000000000000000000000000000000000000000e72a7a39e6733e00000000000000000000000000000000000000000000000000faffbfff99ffeb000000000000000000000000000000000000000000000000005af59fd7ddfffb00000000000000000000000000000000000000000000000000e72e7e2966b33e00000000000000000000000000000000000000000000000000ffffffe93288a500000000000000000000000000000000000000000000000000f84fa4be89ffca000000000000000000000000000000000000000000000000005af59fd7ddeef9
  | 1, 4 => 0xfaf59fff99cce10000000000000000000000000000000000000000000000000018d10146190c4100000000000000000000000000000000000000000000000000ff6fecbfefffde000000000000000000000000000000000000000000000000000090014010000100000000000000000000000000000000000000000000000000000181c00008810000000000000000000000000000000000000000000000000018d181c4180c8100000000000000000000000000000000000000000000000000f84fa4be89ffca000000000000000000000000000000000000000000000000005af11b57dd6e79
  | 1, 5 => 0x3eef665c00000000000000000000000000000000000000000000000000bddbe1ee3b1dc700000000000000000000000000000000000000000000000000e72e7e39e6f33e000000000000000000000000000000000000000000000000005af59fd7ffeefd00000000000000000000000000000000000000000000000000ffffffc11099a30000000000000000000000000000000000000000000000000007b05b41760035000000000000000000000000000000000000000000000000000000000000330a00000000000000000000000000000000000000000000000000f84fa49689eec8
  | 1, 6 => 0x5af59fd7ddeef9000000000000000000000000000000000000000000000000005af58c97ddeed80000000000000000000000000000000000000000000000000000000028221106000000000000000000000000000000000000000000000000000000134000332b000000000000000000000000000000000000000000000000005a659e97cdeef800000000000000000000000000000000000000000000000000ffffecbf99ffca0000000000000000000000000000000000000000000000000052b51f55dcee390000000000000000000000000000000000000000000000000007b05b41760035
  | 1, 7 => 0x5af59fd7ddeef900000000000000000000000000000000000000000000000000ffffffc11088a1000000000000000000000000000000000000000000000000005af59fd7ddeef90000000000000000000000000000000000000000000000000018d181c6190cc100000000000000000000000000000000000000000000000000bddbf3ee7f3fff00000000000000000000000000000000000000000000000000b59b736e7f3f7f00000000000000000000000000000000000000000000000000fd4fe4beabffce00000000000000000000000000000000000000000000000000ffffffe91099a3
  | 1, 8 => 0x22008010000000000000000000000000000000000000000000000000000000018d193c6190ce100000000000000000000000000000000000000000000000000a50a602866111600000000000000000000000000000000000000000000000000f7bf7f6d7ebf3f000000000000000000000000000000000000000000000000000000000066331e00000000000000000000000000000000000000000000000000b59b736c7e3f3f00000000000000000000000000000000000000000000000000a50a602822110600000000000000000000000000000000000000000000000000fff0483fff4454
  | 1, 9 => 0xe72e7e39e6f33e00000000000000000000000000000000000000000000000000e72e7f79e6f33f00000000000000000000000000000000000000000000000000e72e7e39e6f33e00000000000000000000000000000000000000000000000000ffffffd7ddccf1000000000000000000000000000000000000000000000000000004848000808000000000000000000000000000000000000000000000000000ef6efebbe7f3fe000000000000000000000000000000000000000000000000005af59fd7ddeef900000000000000000000000000000000000000000000000000ffffffe93299a7
  | 1, 10 => 0xa50a6028220004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffc7198ce10000000000000000000000000000000000000000000000000018d181c010088100000000000000000000000000000000000000000000000000000000128140400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ecd775a00000000000000000000000000000000000000000000000000b59b7368763b3f
  | 1, 11 => 0x590534076003500000000000000000000000000000000000000000000000000ffffffd7ddeef900000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffe7e39f6f33e000000000000000000000000000000000000000000000000004a648c8100808000000000000000000000000000000000000000000000000000faffbfffddfffb0000000000000000000000000000000000000000000000000018d181c6190cc1000000000000000000000000000000000000000000000000000000003eef775e
  | 1, 12 => 0x7b05b4110002100000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000042240c1180c00000000000000000000000000000000000000000000000000000e50e7638e6f33e00000000000000000000000000000000000000000000000000ff6ffebfeffffe00000000000000000000000000000000000000000000000000ffffffed7e8cb500000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000005af59fc55caeb9
  | 1, 13 => 0xfaffbfffddfffb00000000000000000000000000000000000000000000000000f8dfb7feddfffb00000000000000000000000000000000000000000000000000fddff7ec7ebfbf000000000000000000000000000000000000000000000000004a648c9381c0c000000000000000000000000000000000000000000000000000ffffffed7ebfbf00000000000000000000000000000000000000000000000000fffffff9f6fbbf00000000000000000000000000000000000000000000000000ffffffed18bfab00000000000000000000000000000000000000000000000000fddfe4beffffde
  | 1, 14 => 0xfff45e3fffe67c00000000000000000000000000000000000000000000000000f7bf7f7dfeff3f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fff5ccbfffeedc00000000000000000000000000000000000000000000000000faffbfd7ddeef900000000000000000000000000000000000000000000000000000597c000aaa900000000000000000000000000000000000000000000000000fffffff9f6c8b500000000000000000000000000000000000000000000000000fff15b7fff6e7d
  | 1, 15 => 0xfb7c00088a100000000000000000000000000000000000000000000000000faf59fffddeef900000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffffd1d4eab900000000000000000000000000000000000000000000000000ffffffd7ddeef900000000000000000000000000000000000000000000000000fff5dfffffeefd00000000000000000000000000000000000000000000000000fddff7fe99ffeb
  | 2, 0 => 0xf7bf7f79f6fb3f0000000000000000000000000000000000000000000000000007205a0166003400000000000000000000000000000000000000000000000000fddff7feffffff0000000000000000000000000000000000000000000000000002b01b415400310000000000000000000000000000000000000000000000000000000038e6731e00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffffc55caeb900000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 1 => 0xfa48000bb8a00000000000000000000000000000000000000000000000000ff6ffeb9e6fbbe00000000000000000000000000000000000000000000000000e7245e39e6e23c00000000000000000000000000000000000000000000000000fa6fbebfcdfffa00000000000000000000000000000000000000000000000000000b3340003b2b00000000000000000000000000000000000000000000000000fffffff990fbab000000000000000000000000000000000000000000000000004844849281c0c000000000000000000000000000000000000000000000000000ffffffffffeefd
  | 2, 2 => 0xfffb7b7fff4c7500000000000000000000000000000000000000000000000000fff5dfd7ddeef900000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000f72f7e3deeff3e00000000000000000000000000000000000000000000000000ff6ffebf89ffea00000000000000000000000000000000000000000000000000fffb683fff7f5e00000000000000000000000000000000000000000000000000e72e7e11c4e23800000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 3 => 0xfffffffdfeffbf00000000000000000000000000000000000000000000000000fff5dfffffeefd00000000000000000000000000000000000000000000000000ffffffffddfffb000000000000000000000000000000000000000000000000004a60081381404000000000000000000000000000000000000000000000000000000e360000b32a000000000000000000000000000000000000000000000000000000003eef445400000000000000000000000000000000000000000000000000f59f777cfeff3f00000000000000000000000000000000000000000000000000e72e7e3980f32a
  | 2, 4 => 0xffffffffffffff000000000000000000000000000000000000000000000000000000003e89774a00000000000000000000000000000000000000000000000000fddb737eff7f7f00000000000000000000000000000000000000000000000000ffff7f7fffff7f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000e22e3e39c4f33a00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffffebffffffe
  | 2, 5 => 0xfaffacbfddffda00000000000000000000000000000000000000000000000000fffb7b7fff7f7f00000000000000000000000000000000000000000000000000fd4ff6beeffffe0000000000000000000000000000000000000000000000000007b0480176001400000000000000000000000000000000000000000000000000fffe7e3fffc47400000000000000000000000000000000000000000000000000fffe7e3ffff77e000000000000000000000000000000000000000000000000000000002c6e371e00000000000000000000000000000000000000000000000000e72e7e39e6c034
  | 2, 6 => 0xfffb7b6d7e3f3f000000000000000000000000000000000000000000000000005af59fd1d4eab900000000000000000000000000000000000000000000000000f7be7e3dfef73e00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ff6e7e3feff77e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 309 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 309 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 309 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 309 then wireAt i else 0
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
  | 5 => 6
  | 6 => 188
  | 7 => 210
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xebcf43bda5f4163b6dac286c5f4948a53398a04e1f6ec514
  | 6, 0 => 0x549f33f1547ca7b2513d65404fce462c4f852c6d4b83029749ee7a4948d2974946f8474e46c1b2c8417c5d4240fb2d0a3f313b653ebf5c103d7b1e3a3d320977381d549c3803efc0371fff3136287075352437813506da83344e166f33c5ae83310d147d30b17a1b2c05dd8b2ad82ba32a4abc0b29cdbc9d298caa2523a8da94223769d320f0ba562039fdd71fe205301fbbaa661f04e6621d7550671bdc203c1b30be7f1a49943a1a3d0b5f19b9c8681780280516cbbec01658ec56153315f213b13c8e12d55598126c23b30eccb7400ea563de0d8687440ce919930c5be1980a0ee3b508c07176088b9c37078288e806a5dad805ecc2ee0330b35301766d81
  | 6, 1 => 0xbba988a8bb3f33fab9720104b9653685b95247afb749d50ab6f1867ab574c2ceb2a179deb0b62913b03b1c5fb0167aacaf81c9c5aeb1faadae651889ad81abe0ad209d4facd99b96ab94a992aa939139a99d6bb8a89a1b07a70aed3fa1745b989e8013fc9dccd3d09d1ecbc3902d5b0c8e6a85208e0be2db8ce6acb38a7a9a9d8a45c3a888d6051288b703e688ad1ada8614974685b1d12f8341e6cc82843189807da9b37f3bfced7a2269da78b944807603a2dd74febb12736c3eab6ff442ca6fa458616d5d4dc16c5e9d666b42741469f194fb69904ec966c490a26624a08364f83f6461d2dd3a60f461d05d3edab75cfc72835a2cc3f458d7e68458814a3c
  | 6, 2 => 0xffe602bdfd76da79fba0428cfb6d2ecffad3ffe0f9a8b337f9963cc4f75143c9f65e2a99f61649e1f56a71faf3c7c120f36d449cf0ffaaaeef8bcdfbef502352eeb6c0aeee12c54dec6f887bebb11d6be8197b1de6527f1ce64c55b1e59a4bdce4db98e8e458c67ce0b0c46fde3480bcdcf7b9f8dcc9e4eedb2c04c2d78489b0d57dcc5cd45296d2d3ca8f6fcfd29977cf9c3dfecf6ae6fbcf57e870cf171212cec12179cd4d4423cc03e04ccb7a0fdfc8b74ff0c89d7b8fc6fa342cc4a941b9c4a34fb4c4374b3ac3f777cdc060a091c04ba99bbebd2cbbbd15572dbce92dbfbcd4bababc9fcb20bc2067d6bbf07120
  | 7, 0 => 0x4d2f3c8a4cfebf194c6505a34b8b4c2a4b550f714b36c4a049c137dd47e56217479295b9470ecdb246d9577144efaef6448b58424488eff64433319840fd5c89400015073f1911403e22f7d83c05e1c63bbd9fd83b9517d93b8c25f9375c328c36c151b13661bf253578c84e33513a603092a0e22cf45da32cbbaac62563fe1925029ba324c4815c24bad1af23bebf212358f6eb21da3c20212bd5321ed943511dbf2e791c91f0b5197283231957081118bc18ae186b8f5c17a485a0167ebc1d161ad833159b56a6147387c8131d3b54122bc8a90f88aeee0f52f7e70e62c7b30d31a8270ae68dfb0626d89105a02dba0402104d0346c6ec0122554d002f4827
  | 7, 1 => 0x9de491ff9dd97e959839f57d97941ecf96f519d9967edfc8966e67f09595db7994ffe11f92a935379244de839242763791ffdd0791869cbe911bcb618ff96af68a713de3868acfaf85cf5b4385a3bc0f84613cd4831991368302b3d68130b34b7dc3c7c379ff8fe9748bed826f1f7e7a6c96dad26bf88c416bee9c076bbf6b7e6986998d6874221a6724e6de6608c41364f109006430b85d62a89ff762125aeb61b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5db7a25f5bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb563d6c9d563a363755e7a0d6538ed0be5310cae852e2f8d7526f455b51529dc450d632f74e31041e4def43ed
  | 7, 2 => 0xec01c0ebebf3dd49eaac3b0be8f3ed30e7311744e4386609e3412cc1e010dfbade7c5035dccedae9dc5b1b28dc06615adb7c6105db4ac3adda5e734ed982c8fbd916e5cfd7fdd228d7ca020fd71460e3d6a4388cd2b37aa2d0e21cd5cdc8ba32ca94fea2c87c4895c708d5a6c68acfd0c629c73fc4cca2acc43bc065c3827a75c3101f35c0a94172c09467eac08ae272c088584abfb0bb14bb5f66ffba2b822db8b93da7b7aa7e56b6e02c80b275c1e6b158ad0fb14a7c74b0bd8805b0316723afe37ca7af0a244eadf473f8ac584a90ab7128a0aa7319c3a86c13e6a837e8f9a6ea9da8a5312b42a42a80b8a3dc3944a3bebdf8a0e18795a07a6a93a022680c
  | 7, 3 => 0xff33d146fee73185fe971ab2fd1304b1fcd4c3e5fbadfa39fba0a51cf9554771f303c3f4f29bf981f071128bf05ab396efb5a3deeee8ad45eeca28f2ee9b0dd6edbd194fec58a0db
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10010100000001001000000000100101000000010010100000001001010000000100100
  | 6, 0 => 0x200000000000010000000000001000000000000200000000c810100000000000010000000000001000000000000200000001001000000000000000000000000000000000000000000000000100101000000000000200000000000010000000000001000000010010100000000000010000000000003000000000000300000000000030000000000000000000000000200000001001000000000000003000000000000000000000481020000000000002000000000000200000000000020000000000002
  | 6, 1 => 0x1001000000000000003000000010010000000000000010000000000001000000000000200000000000020000000000000000000000000000000000000020000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000010010100000000000020000000000001000000010010000000000c81010000000000000000000010010100000000000030000000000001000000000000100000000000000000000000002000000000000100000000000030000000000003
  | 6, 2 => 0x1001010000000000000000000000000100000000000010000000000001000000010010000000000000000000000000002000000000000000000000000030000000000001000000000000200000000000000000000100100000000000000200000000000020000000000002000000000000300000000000010000000000003000000000000200000000000030000000000000000000000000000000000000020000000000003000000010010000000000000000000000000001000000000000100000000000010000000000003
  | 6, 3 => 0x1001000000000000002000000000000000000000000020000000000002000000000000300000000000010000000000000000000000000300000000000010000000000000000000000000100000000000020000000000003000000000000100000000000010000000000002000000000000000000000000020000000000001000000000000000000000000030000000000002000000000000000000001001000000000000001000000000000100000000000030000000000002000000008410200000000000030000000000002
  | 6, 4 => 0x2000000000000300000000000000000000100101000000000000100000000000030000000000002000000010010100000000000030000000000000000000000000000000000000020000000000002000000000000100000000000000000000000002000000000000000000000000010000000100101000000000000100000000000020000000000002000000000000300000001001010000000000001000000000000300000000000010000000000002000000000000200000000000020000000000002
  | 6, 5 => 0x2000000000000100000000000030000000000000000000000000300000000000020000000000002000000000000000000000000030000000000001000000000000200000000000010000000000000000000000000300000000000020000000000002000000000000300000000000020000000000002000000000000200000000000000000000000002000000000000200000000000030000000000002000000000000000000000000030000000000003
  | 7, 0 => 0x20000000000001000000000000100000000000010000000000000000000000000300000000000010000000000001000000000000000000000000030000000000003000000000000000000000000030000000000000000000000000100000000000000000000000000000000000000300000000000000000000000000000000000000200000000000010000000000002000000000000300000000000030000000000000000000000000300000000000020000000000001000000000000300000000000020000000000003
  | 7, 1 => 0x10000000000002000000000000200000000000020000000000000000000000000300000000000030000000000001000000000000200000000000030000000000002000000000000300000000000030000000000003000000000000200000000000020000000000000000000000000200000000000030000000000002000000000000200000000000000000000000003000000000000000000000000010000000000003000000000000000000000000010000000000003000000000000300000000000020000000000002
  | 7, 2 => 0x3000000000000200000000000010000000000002000000000000000000000000030000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000300000000000020000000000000000000000000000000000000020000000000000000000000000000000000000020000000000003000000000000200000000000010000000000001000000000000200000000000020000000000001000000000000000000000000020000000000001
  | 7, 3 => 0x10000000000002000000000000300000000000020000000000000000000000000300000000000010000000000001000000000000200000000000030000000000003000000000000300000000000000000000000001000000000000000000000000000000000000002000000000000300000000000000000000000000000000000000000000000000020000000000001000000000000300000000000000000000000001000000000000300000000000020000000000001000000000000100000000000020000000000003
  | 7, 4 => 0x20000000000003000000000000300000000000000000000000002000000000000200000000000010000000000003000000000000100000000000000000000000002000000000000300000000000010000000000001000000000000100000000000000000000000002000000000000100000000000030000000000002000000000000300000000000010000000000002000000000000300000000000000000000000002000000000000100000000000010000000000000000000000000300000000000000000000000001
  | 7, 5 => 0x10000000000001000000000000000000000000020000000000002000000000000300000000000020000000000001000000000000100000000000010000000000003000000000000100000000000010000000000002000000000000300000000000010000000000001000000000000100000000000000000000000000000000000000000000000000020000000000003000000000000000000000000010000000000002000000000000100000000000010000000000003000000000000100000000000000000000000000
  | 7, 6 => 0x300000000000010000000000002000000000000300000000000010000000000003000000000000300000000000030000000000003000000000000300000000000020000000000002000000000000300000000000030000000000001000000000000300000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 439 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 439 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)))))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 526 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 526 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16927037073246961664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77268__k10_aux

theorem PEqualNP.Outside.V_meta_77268__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037073246961664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927037073246961664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77268__k10_aux.upper, PEqualNP.Outside.V_meta_77268__k10_aux.lower⟩
