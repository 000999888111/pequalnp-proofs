import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75859__k10_aux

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
def goal_31 : Nat := 0xe8a8c000e8a8c000e8a8c000e8a8c000e8a8c000e8a8c000e8a8c000e8a8c000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa88888888880000aa88888888880000aa88888888880000aa88888888880000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaa8c888e8a8c000eaa8c888e8a8c000eaa8c888e8a8c000eaa8c888e8a8c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 19), (5, 21), (6, 14), (7, 15), (7, 23), (10, 14), (11, 15), (11, 27), (12, 14), (13, 15), (13, 29), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 10, 11, 11, 12, 13, 13, 17, 17, 18, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [19, 21, 14, 15, 23, 14, 15, 27, 14, 15, 29, 19, 21, 19, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [14341316612878, 27518041263637, 27518074949139]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3e7898b0
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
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
  | 0, 0 => 0x7ff8000000000000000000000000000000000000000000000000000000000000061edb00000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061c71e000000000000000000000000000000000000000000000000000000000019a0fd0000000000000000000000000000000000000000000000000000000000061800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc9300000000000000000000000000000000000000000000000000000000002efedb00000000000000000000000000000000000000000000000000000000007f07ec000000000000000000000000000000000000000000000000000000000075d77e00000000000000000000000000000000000000000000000000000000005babfd00000000000000000000000000000000000000000000000000000000002efc93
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (11, 27), (11, 43), (17, 19), (18, 19), (25, 27), (25, 57), (26, 27), (33, 35), (34, 35), (41, 43), (41, 57), (42, 43), (49, 51), (49, 57), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [3, 3, 11, 11, 17, 18, 25, 25, 26, 33, 34, 41, 41, 42, 49, 49, 50, 56, 58]
def r2sG : List Nat := [19, 35, 27, 43, 19, 19, 27, 57, 27, 35, 35, 43, 57, 43, 51, 57, 51, 57, 59]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [27535726945043, 45127644549923]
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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 21), (6, 14), (7, 15), (7, 23), (7, 39), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (13, 15), (13, 29), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (41, 57), (42, 43), (42, 46), (44, 46), (45, 47), (45, 61), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 6, 7, 7, 7, 10, 11, 11, 11, 12, 13, 13, 17, 17, 18, 20, 22, 22, 25, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 45, 45, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [19, 35, 21, 14, 15, 23, 39, 14, 15, 27, 43, 14, 15, 29, 19, 21, 19, 21, 23, 30, 27, 29, 57, 27, 30, 29, 30, 35, 35, 39, 53, 39, 46, 43, 57, 43, 46, 46, 47, 61, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [27518612739347, 64004428469518, 53983563681337, 59567909441063, 14341316612878, 27720695746069, 27681183961913, 54069461978681, 53906557702947, 27681250020885, 66203451724558, 27720726941203, 63965369277198, 54126085082681, 27535726945043, 12288724898574]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 138
  | 6 => 836
  | 7 => 691
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc63681c46d31bd52604b94a
  | 5, 0 => 0x70129c356d27b7b26cfcbc4a6b3f50086a0153b26926e5bd686d9fcd658b6d1c6520cebe6465a44a62423a6f5fd667735f72e2345e4628bc5def06025ca912165c74a19559df37c558b4d59655e0f59e55a3fd58557bf8c5541d97234d0bc29449ef38174886f7a645d37124457a8313439b65653e0f01bd3acd4ed438b34bc3377c4b0134da330034cbd517348167d93420ed103241d3e130513f0f295bb347285ad5fb25637b53202215df1e4adc7b1ddc9d3f1c815cad192e22171551224c135c954a133e84c112881a4c12380ed911b3dfff10ce3d5f10a3d2310ebb1b540e757bcd0d213aee0ca3b5de067f12b905eb4e4205cb1fd30546bbe702274e7b
  | 5, 1 => 0xeb337e26eaf9c582eadfa96fe98e6124e8fa9cade6bd2d42e5fc05cee594636fe498c4b8e312bec2e22d262ae207f94adff948f9de56981fdd87f494dd1a5b1cd95c5494d410831ccf0572a9cd1dcea2cc4c8453cbcb64c9cba49ca0ca3c8cd9c71ed96bc67cb4afc5eecab7c564ca62ba346190b5a82bdcb434601db2cbece3b26a6467afcd51d7aded29d5abf42c89ab23472da7fed1d9a3cb43f7a2ff17439f36a4059bd4dae39b41166c99bd0b2a98f28dab95a1244592610ff5919c01dc911817a58f6629ac8f4176b68eaafb138d1ec74a8aa95f9a8a1869478a0ad1698056d14d8009ee257c33061e7965532a78f95c1f78138511777fc09a731d0194
  | 5, 2 => 0xfccf8a2ffc218ed8fa210620f71c1030f6695488f184ca38efbe0b3dedea79aaedb15372ed3afeaf
  | 6, 0 => 0x165bdebe16541029152bd00a151b48d314a1cfb51411bdaa13e889c513b13c8e126c23b31182c6e911418fe410d6ef0210ac4a07108dfb0010886d160f0a2ca10ef87a470ed48efb0eccb7400ebb1b540ea563de0d8687440d8147990d15d59f0ce919930cb543b20c86d19d0c76b2fc0b8dbacc0b760dc10ac0be340a533d690a0ee3b50a07784409ad6c7409962958097f425508c07176082a1dbb07f0940f07d36c82071ebcc6070b6e270670b57b065b030405a60b080573298d0567fa510524aa2c04fa33210467551603e84179033c60d90334891e02d338cd027b432e022c4bdc022760e602187aa10208f2360184b62a0104b42a0084b00c0010041b
  | 6, 1 => 0x2bac739c2b8ad2742a6115a22a410c0329c9f845298caa252967649128ebeb2e2866bf56285367de282d806127bf8f032791efa126786960264570c025b515bc234d886f23197be922cb4d0d228dce74223769d321f40ce021d6d25821bc88db212acd6b20c3fe2c204765262039fdd7201d075f2014b8841fe205301f6e31711f601c511ed2190f1ea65d111df565bf1de8e6291de8a87b1d815c911d7550671d62fcac1d3ed48e1cf69e0d1cb356241ca505a11c4c67451c47a89d1bdc203c1b8989a61b086a1c1af080381ae554351a8a316f1a49943a19b9c86818a1f77718917f94185e1bcc185ae16017e5a7ad1783d36c173fcca6170095b516fa6efa
  | 6, 2 => 0x3d3209773d277efd3d2718ad3cc117773c904c443c153f903bcc4b8e3bc2caa43b5893fa3b3a508c3aefc9ab3a728eb63a36cad53a1aabca39a6d15b3961e227395f96ae394fcac639385a32390d0b5438650d423837a20037a5ab2f378bca19369255f03666b6bc3628707535fa32953582312935389f973524378134d6594234bd92e334b63239344e166f340c055d33e1110033bf6f8233639ec43342c8b832b9d01932998b1f329818b032008a2931be3162318eea8b31747fcf314fc4ae30b17a1b30341d6c3020be7a2f364e4c2f16dd022eec00002eb1aa0b2e80e4e22ddb3bc92d7eac952d3cb38d2cfd4cb22cdb62292cd85ddb2c9221e72c05dd8b
  | 6, 3 => 0x513d654050fcb6f2507c18da4fd63c634f8a3cb44f852c6d4f5a6fd74ed591294eb232304e4076434e226b744de1bf624d24cf014ce69ba94cad02654c3ac3c24b3060ba4ab096b74a974fec4a42829849e34a3c499b5245494e12bb494735504940b5f64926b510490705cf48ef7a5e48bfad1f47f98a4a47a969a647a37985479899714762397847610a6f46f8474e45eb319d45dc9cc345d63c9845a5371e44e317154421a80f43cfd02243c057a643a5743a43a1de0c43611f16433fa33f4323f83b42d567a8421efd3341d18a474197cdb1419260b741814761417c5d42417ae7e7415cb16f40599961405380cd3fd129013ebf5c103e51fe3b3d7b1e3a
  | 6, 4 => 0x6539ae4664ef0a7e64d792ef64818a936452eb0d64127297632c349262d8cb5d628562b1627b8a1461c51f9f617feb5d6147e0bb6130f73c60f461d060f0e55260c081b7602bb2d36014a9d0600b42b25fb4db715fae7b465f726dc35f3c4a0f5f16df6a5ef83f6a5ec6a52c5e71f8f65e656a0e5df820a75ddc019c5dd275755d9e8de65d3edab75d22bbac5d03b9ec5cf2b5ff5c8e153c5c74a1955b141d745a68458d59cc583a5932157958d7e68458bcfd2358814a3c5745e0fb56cac6b856c1f2db56b21c845683799a559b0952557f5c91557784d655285395547db453547c7bae542a3bbc53ac12f0531098e0527c9356524d8c2651eea6ae516453ce
  | 6, 5 => 0x7965532a7910669b7898b89a78734632784a37a47846c68b780a48d977c76e4b76ec036776583ef076158052760b20f27603a2dd75d13e92755c77a174febb1274391d8f72d87a3471faf6d871c71b6c71b8b9ee711aed5170ba280f706fc19e70259ab4701c39856fcecbca6f384a306f0092436ec539806e7d846d6e13b8366df384186d89a1566d87e1ce6d5d4dc16d3049b76d19a2926cd020406c8913746c5e9d666c1c3b6c6bb59c5b6ba2e3c56b7905a66ab50f9369d4239069627b62689eda766821124f67b8600567a1484c676ecbc2670c881e670627f366e4cb6d66c490a2667b89e26624a083661766a56606f81565d40dfd65c7f1e165533e69
  | 6, 6 => 0x8b34a47b8b1d8f938b047cde8af32bff8ae435ad8a7a9db88a0a542789cec5d18990c85b897d0b8e88d6051288d133a788b703e6888a4536883d2e4d880cdd5b87f329e787f051168792896387475200862eae4f861497468604fe9385b1d12f85a4a1268577d88584fccbd184bd5b5584952cea8408da6a82d256fe8277192482212cd381f06d12819b4b088182b759817986fa8103242c80e86ade80a2987a8076a51f8073565a7fefa5537fa1e4517f9ad7a77f5d02fb7ee26c7b7e6b005c7e4fd77a7d9e80da7cc86c177c6b304c7c4862047bdfce387bb3936c7ba061757acc2fde7a98c0657a5d67a27a2269da7a1a3cad79bc3e82797ec6d17976ef16
  | 6, 7 => 0xa2dee76ea2aec48fa296fa28a1745b98a14b3ead9f67cab99efdaaf79ea165819e8013fc9e589e249e2dbe589dd91c739dd084b49dccd3d09d6407ef9d1ecbc39c224ca49c029e899bd4dae39b5bb1f19b5a8a139b52b2589b41166c9b27dcd09b27740c9adb35989aa6da719a3c8602995be1e1992c3d6a98b5e8a797c6c60c96bc370a96793360958dbf9b95225003945f6d9c934f2dc4933689f892f9ae4292f6b093927e36f2924ad8ac9237841891d7069f91880d4b9180cfe5916748739129b39190fb28698fdf0cbf8fa1088c8f6a7ab58f4be6f88e8f081c8e6dd7328e26e5f78ddc96dc8dcccf308d7ea7078d7584e38ce6acb38c0b847c8b6e3602
  | 6, 8 => 0xb334208fb324fe99b2a179deb2a00218b2454cc9b2295fe2b224595eb194ccd3b18a9ed7b03b1c5fb0167aacafedb434afcf8922afa67aadaf4f6175aef39f1aaeb1faadae7a07f8ae651889ade4d713adce3011adcd0863ad81abe0ad40cc1bad2c0b55ad0c5bd1acbd3eedac9e215dac637b96ac3c988dac142108abe61769abb4f5adabb1a6e8ab9587ddab42051eab3a3f82ab3644beaaf860f8aab60831aa9b5389aa939139a8fc3611a8255610a801fc3aa7b2ffc7a76b4f4da6bf7766a6768364a5da4240a54674b0a51dfaf1a4e102aba4d36ceca4c46b8ca4bc745ba4b8fe18a406231da3e292d5a3cb43f7a3a74f86a3622b25a35a4b36a34fd1ce
  | 6, 9 => 0xc6bcc5edc614d73bc610ee06c576664ec5627f99c52d6e65c484c5f5c45ac750c406c3f6c3a85e1ec3409628c2d474bfc2c2898fc2b84153c1fd94bec1f7f2dcc1438dfbc0aefa8cc00bab3abfcadd86bfb4dfb5bf3fcb31bebd2cbbbeb94159be93f34abe3bf042bdbc8780bd15572dbcf80b4bbccf522bbc8b9d4cbba988a8bb9554cdbb8a5aaabb37a523bb2c83cfba8bcd3cba839583ba5b0813ba39020eba0e68efb9a1b450b9720104b792a617b749d50ab73c469db6dc7f86b6db23feb6187b80b5ed3c51b5a0c1abb574c2ceb53b688ab53b33b9b533f09fb4c8726fb4be85ccb45f1edeb45dd411b4576ebcb4081b57b3b8f888b369e4f5b34b2de9
  | 6, 10 => 0xdb3264eddb2c04c2daba50fad96a2915d947d6bcd8bdf00cd83420ded8326b5dd8078597d7fe104bd78489b0d6d828a2d5ba5b61d59bfc3bd55324bed51552b6d499d050d3ca8f6fd2e04dfdd2b65212d23889ebd22be54ed1256833d11892ced03db7cad02ede41d02316fed000bef7cfa9f353cf93d6a0cf6ae6fbcf171212cf16e621ce8e225cce6a62a9cdd98301cdb5173bcd6c83e8cd4223a3cd029b64cca51854cc636159cc43ba15cb7a0fdfcb5b9707cad7f953ca2c216cca0622f2ca011952c95c486fc955416bc92eff1fc8a2587dc89d7b8fc89b3aa8c8897092c8863972c85246a6c803b5f7c802f5cdc7e9128dc7979c0bc75cace6c6d99631
  | 6, 11 => 0xf04f83c2efa703a7ef9917deef6847e7eeb6c0aeee108515edff4ae2edf3b601ed2e695fed14e65eed0f2146ecde4c59ec9c2465ec9aa4e8ec41d777ebf6128debb2e6e3eb9e1ad9eb1a9bc8eaf9c582ea7e1bbfea72c138ea61fcb4ea3b5d21ea1a7b81e9d243d8e9c4d5cfe9b624cde9827d08e95e0499e940361fe918fde8e8d6a521e82f92fee59a4bdce542f83be4e004dee4de2998e41d95bbe3963e6de34e74c9e2d0e57ee27a972be25e7820e2331972e1d78511e1c1513be19e1548e17ef874e172e9bce164f719e12b8cdfe0cf1febe0b0c46fe0551cf8e054a0c7e01ab8c1e017b384e0081713dfa8f2e8df9bd708dd580b4fdcf7b9f8dc240b61
  | 6, 12 => 0xff2ee50eff0d80a2ff0a572aff0316fafe6faf54fe2c1ca4fdf4a2a0fdaefc54fda28674fd890f63fd6000eefd03f230fcf71076fc91d61bfc02cecffba0428cfb964055fb6d2ecffad792e2fad3ffe0facfb439fac5e212fa99b34efa9321d7fa8559f5fa0bebf0f9f5fb7ff9eddb67f9e348d9f93770f2f914bcf6f8e7657ff8d39dbaf837603df794c018f779d19df760f6a9f75328d7f6b5bc52f6af865bf65e2a99f61649e1f585ad9ef5607dcdf549d645f52ebca3f524d273f4fbad49f46fc605f421cbc3f407a890f3c7c120f36d449cf2ab5983f2a008caf2962ebaf1dfc445f1deac57f1d10e6ff15ee254f15d8e07f0ffaaaef0d41a31f07657ba
  | 6, 13 => 0xffe0783cff4ea4d4ff49e5b7ff3a2dc7
  | 7, 0 => 0x167ebc1d1658ec56161ad833159b56a615303b8814c25be7147be17a147387c81444561114352eb4141f8fdd140ddc3213ec0a3313b478a213a260fd131d3b5411f546a611c9fc59108cbea2106602d20f88aeee0edcd7070ed48efb0ecd7e060eccb7400ebb1b540e62c7b30de1f81f0dd0f89d0dbed9ef0db6ae630db3a33c0d359d660d31a8270c11c00d0c0c577e0b8bbf6b0b5d6d290ae68dfb0a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f740670b57b0626d8910544cdf60499b2c1046cf47e0451cc9a0402104d03a5f4b302fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482b3beed92ad2a9b42aa9504829f7564d28f2496d28a5bcb42880e0ed280c081527c93ad126c74c0626b609292572009524f1d90e24c4815c24bad1af242a74e0241a19e72358f6eb22f2b390225227cd21f40ce021da3c20216845b4212bd53220c3fe2c20bd10b42039fdd7201138cd1f601c511ed943511eb180c41dbf2e791d0c61251c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1ae5543519c2d80519b15e6819728323196939d2196926bf194d07b418bc18ae18b98c20189246be186b8f5c184d71d417a485a01780280516ed244d169ad4dc168319a4
  | 7, 2 => 0x43cfd0224323f83b42a809fe4298d5fc419260b7417604ab409f8ab4408d44064027bccd400015073fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403cc117773ca49d893c5cd0913c153f903bcc4b8e3ba453603b8c25f93b41294f3aefec363a9cdd1a3a36cad53a2919be395780d438f32a203889bf72386dc67538495668376a4f69375c328c3661bf2535db2393358f846f35895b043578c84e34d1c21a34bd92e333ac4949335a9b0e33513a60332ee49d32b9d01931c32ec331b30d7c31701ec5315f0dca30c2219f30b17a1b30a941483092a0e2300c253e2ffd69612ff00c9c2f57be142f1086872ee5f83b2eb1aa0b
  | 7, 3 => 0x5a24f22f5a0f56b1595bb8d458bcfd2358871ddb57c46348571071d556c7b29456713ef9563a363755fdc57d555e780a5391b86c538ed0be537f76e65310cae852b235145264f3015169512f5164663951529dc450c1bb7d509f8ca3509cfade50429db55015e3964f85907a4f2308104f1d7d8f4f1c75a54e828a574def43ed4d8180284d2f3c8a4d2885244cd3f7294cae6cf64c8d80f44c8364a34c50a0f34c1021324c02950f4b550f714b36c4a04b0d465449d837ae49c137dd48bfad1f48be36e948a30f4847f7376147e5621747c09368477294e6470ecdb246e757da46cd9c504621c4694541e848452bb7f64514c0b444aae862448b58424488eff6
  | 7, 4 => 0x71e3fb2171cfa26f71cce639711403f870f150466f36b6b86ee55b736e13b8366d7b8cdc6d5d4dc16cb455396c96dad26c33a3606bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec96986998d690b0d3968f8c50e68c0f37f6874221a686021f667e36ec2679e3ab8679b211f6781ad786722ad0067108e5267103ec5664a2e4d6608c413655e0be164bb1a68644d15206438425e6430b85d63ff7f4763d8096f62df652162a89ff762125aeb61b0ce8d60c081b7608a602b603fd0126014a9d06013f4556001d5a75faaa4325e4f53365e4e7aea5df820a75ddc019c5db7a25f5d3edab75d017f515cfc81f05b8b47325b1760205a910ab5
  | 7, 5 => 0x8c6c5e0d8c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f860889ee77a878389bf868acfaf861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f3777852f6aa28507f4ca84fccbd184613cd484135e9584013fe783f3378c83b31a7d83490ab08302b3d682843189824f20f6824ebd7681f06d12813e6f728130b34b8128f3f380b185228077f7197f2d59fd7dd7bdf57dc3c7c37db0481d7c3a52057b7c8fb07ac3e1087a98c06579ff8fe979fc07f6795af53879200ff078e4f5a277cbd182776a85b4773a3b4c770282c076abcfae768e6365764d3db575a3370774febb12748bed82739f2b397278be20
  | 7, 6 => 0xa3dc3944a3bebdf8a3ac4ce7a37ea8d1a32c9765a304b735a258df4ea1f4e361a10a5eb9a0c6aa12a07a6a93a039bc45a022680c9f57d0349e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249bea8a5f9bca85189b4c7f429b0e75849b0132a19a31aaa699d4553f9972845b98fd6fd7988b180e98440b229839f57d97e4107296f519d9967edfc8966e67f095feb81b956af0e495546bd09549597394ea215094e23c7194dbd1b494acc9529492ddb2935864a69353153f92a935379244de839242763791ffdd0791869cbe911bcb6190dec3a290943691902d5b0c8f8b65ae8f0950aa8ed4acb68e6a85208d8425078cac4f71
  | 7, 7 => 0xbb5f66ffbaf2a1aebab4727aba47a138ba427f45ba2b822dba11faf3b9653685b95ca379b8db3bf4b8b93da7b7f96484b7794bf6b749d50ab6498d71b5e0fc76b5c668b8b5111350b4f2b450b49043bcb4659c05b40748eeb37b151bb34b2de9b275c1e6b1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b084e60eb03b1c5fb0316723b0049811af359018af0a244eaeaf7316ae08364cadf62d26adf473f8ad7136f2acd99b96abb1a6e8aba7945fab7128a0aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca7de7870a77db8c7a6ea9da8a64e8b36a5ef21d7a5dd0329a5c07eeda54349f0a42a80b8a4234630
  | 7, 8 => 0xd2c7c583d271ba71d2598addd24ac501d175aa0ed15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cedaf033ce8e225cce16f6e3cdef810bcdc8ba32cdc54d36cd52d7cdcbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8e27018c8a2587dc82a4e78c7abb727c77e7691c66c1ee5c629c73fc58557c3c5825014c4cca2acc47d69b0c43bc065c41fa15ac3827a75c3753fb4c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0cf08e9c0a94172c060a091c02871dec026c9e4bf75efa6bebd2cbbbead66f1be769f18be620e8cbdf4d4f6bdbc8780bd15572dbc1d1430bb70a784
  | 7, 9 => 0xebed4b1aeb5f51f7eb406b8feace13c6eac36ef1eab44034eaac3b0bea7e1bbfea5d0618e9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e8dba282e8a202a5e78c552be72b167be703cb5fe6527f1ce604fcffe5f93c5de5f2c308e50d18f3e4e004dee4386609e3963e6de27a972be2760958e1f09bdde183f5d5e173acfee010dfbadfb8f64bdf1c1212de53bb01ddb2f137ddaadc85dd44ebefdd09d483dcf66048dc06615adb7c6105db3264eddb2c04c2dae1e332dabcacbbdab6ff36da5a94e6da067d68d982c8fbd80e38fad7fdd228d7fb8f7bd7a32b09d71460e3d6a4388cd65b2656d6363344d5f72ec6d4b5a9d7d43a869fd35f5289d358ca24
  | 7, 10 => 0xffb3f673ff33d146ff123350ff0a3806fee73185febb539efdf4a2a0fda9c5a0fd76da79fd1304b1fcf71076fcd4c3e5fc4e4806fbadfa39fb6d2ecffab21684fa359d84f9a8b337f9554771f92dd199f8ec2452f8037aa5f75ba0adf61649e1f56a71faf46969daf3caa704f3c7c120f303c3f4f2feec90f29bf981f1dccc71f0457ffeefb5a3deef2e9b0feeca28f2ee9b0dd6ee82c328ee18b783ee12c54dedbd194fedacebaced95a377ed6973f8ed5a8c58ed36436aece046c1ec663512ec4ae460ec01c0ebebf3dd49
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaa8888aaaa0000
  | 0, 1 => 0xff00ff00ff00ff000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 2 => 0xfa00fa00f000f000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 3 => 0xffff8888000000000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000eeeecccceeeecccc0000000000000000000000000000000000000000000000008888000088880000
  | 0, 4 => 0xe0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffaaaaaa00000000
  | 0, 5 => 0xfafaaaaa00000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000ff88ff00ff88ff0000000000000000000000000000000000000000000000000000005555ffffffff000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 0, 6 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ececccccececcccc0000000000000000000000000000000000000000000000003333cccc3333cccc000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f
  | 0, 7 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000555555555555ffff000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5
  | 0, 8 => 0xaa88aa88aa88aa88000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000f0a0f000f0a0f000000000000000000000000000000000000000000000000000ffff0000cccc0000
  | 0, 9 => 0xffff00000000ffff000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000aaaaaaaaa8a80000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | 0, 10 => 0xf0f00f0ff0f00f0f00000000000000000000000000000000000000000000000033cc33cc33cc33cc000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ee00ee00cc00cc00
  | 0, 11 => 0x55aa55aa55aa55aa0000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000f00ff00ff00ff00f00000000000000000000000000000000000000000000000000ffff0000ffff00
  | 0, 12 => 0x6666666666666666000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000aa88aa88000000000000000000000000000000000000000000000000000000000000ffff5555ffff000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000555577775555ffff000000000000000000000000000000000000000000000000ff00ff0000ff00ff
  | 0, 13 => 0xff00f000ff00f000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000eeeeaaaa00000000
  | 0, 14 => 0xaaaaaaaa000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000aaaaaaaa888800000000000000000000000000000000000000000000000000005555aaaa5555aaaa000000000000000000000000000000000000000000000000aaaa888800000000
  | 0, 15 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 1, 0 => 0xffffffff44444444000000000000000000000000000000000000000000000000fffffffff000f00000000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000eeeecccc0000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 1, 1 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f800000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 1, 2 => 0xff00ff00ee00ee00000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000ffffaaaaffffaaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffff5500ffff5500
  | 1, 3 => 0x5555444455554444000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 1, 4 => 0xfff0f0f0fff0f0f00000000000000000000000000000000000000000000000000505ffff0505ffff000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff111111110000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000fffffffff0f0000000000000000000000000000000000000000000000000000000000000fafafafa
  | 1, 5 => 0x3377337733773377000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000ffffffffaaaa00000000000000000000000000000000000000000000000000000055ffff0055ffff000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000ff0cff0cff0cff0c
  | 1, 6 => 0xaaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaffaaff000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ccccffff0000ffff
  | 1, 7 => 0xffffffff005500550000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa00000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ea00ea00ea00ea000000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ffffffffff00ff00
  | 1, 8 => 0xaaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffff0000fafa0000
  | 1, 9 => 0xffff8888ffff8888000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 1, 10 => 0xaaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f500000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000000000eeee0000eeee
  | 1, 11 => 0xf0f0f000f0f0f00000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ff00f000f000f000
  | 1, 12 => 0xffffffff88880000000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000000033330000ffff000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fafaaaaafafaaaaa
  | 1, 13 => 0xffffffffa0a00000000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ff00ffffff00ffff0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffffffffcc00cc0000000000000000000000000000000000000000000000000000ff00ff0fff0fff
  | 1, 14 => 0xfffffffffcfc0000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ff00ff33ff00ff33000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ff00ff00ff00cc00
  | 1, 15 => 0xcccc0000cccc000000000000000000000000000000000000000000000000ff00ff00ff00f0000000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000aaff0000aaff0000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000ffffffff55550000
  | 2, 0 => 0xf0f00000f0f000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000ccccffffccccffff
  | 2, 1 => 0xffff00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ff00ff00fa00fa000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000ff00cc00cc00cc00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000ff00ffff00000000
  | 2, 2 => 0xffffaaaa000000000000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000f030f030f030f0300000000000000000000000000000000000000000000000001111ffff1111ffff000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 2, 3 => 0x330033003300330000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ff30ff30ff30ff30000000000000000000000000000000000000000000000000ffff00ffffff00ff00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000ff00ff00ff33ff33000000000000000000000000000000000000000000000000bbbb0000bbbb000000000000000000000000000000000000000000000000000000ee00ee00ee00ee
  | 2, 4 => 0x55555555000000000000000000000000000000000000000000000000fff0fff0f0f0f0f000000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000f300f300f300f300000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ff33ff33ff33ff33
  | 2, 5 => 0xff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8
  | 2, 6 => 0xffccccccffcccccc000000000000000000000000000000000000000000000000eeee0000aaaa000000000000000000000000000000000000000000000000000000ff00ff33ff33ff0000000000000000000000000000000000000000000000005555777755557777000000000000000000000000000000000000000000000000f0f0fffff0f0ffff0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000eeeeccccaaaa0000
  | 2, 7 => 0xfff00000fff00000000000000000000000000000000000000000000000000000ffee0000ffee000000000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000ffff0000fcfc000000000000000000000000000000000000000000000000000000ff00f000ff00f0000000000000000000000000000000000000000000000000ff00c000ff00c000000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505
  | 2, 8 => 0xaaaa000000000000000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffff5555ffff0000000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88
  | 2, 9 => 0xff00ff00ff0fff0f0000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000ffff0000eeee000000000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 2, 10 => 0xff33ff00ff33ff000000000000000000000000000000000000000000000000ff00ff00fc00fc000000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000ccddccddccddccdd000000000000000000000000000000000000000000000000fffcfffcfffcfffc00000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030
  | 2, 11 => 0xffaa0000aaaa000000000000000000000000000000000000000000000000000037373737373737370000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000000000003333ffff000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000ffff5050ffff50500000000000000000000000000000000000000000000000000000333300003333
  | 2, 12 => 0x1111111111111111000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1
  | 2, 13 => 0xfffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee000000000000000000000000000000000000000000000000555555555555000000000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000000000033333333
  | 2, 14 => 0xfffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa
  | 2, 15 => 0xf000f000f000f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0
  | 3, 0 => 0xffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffffffffc0c0c0c00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 3, 1 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee
  | 3, 2 => 0xfcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f00000000000000000000000000000000000000000000000000f0f00000f0f0000
  | 3, 3 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffffaaffaa0000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fffffffffff0fff0
  | 3, 4 => 0xffffffffff000000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0
  | 3, 5 => 0xfcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ff00ff00aa00aa0000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0
  | 3, 6 => 0xcc000000cc000000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000cccccccc88888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x38180205402008020040180802004
  | 5, 0, 0 => 0x5008021d02a828041c04015414020d8200aa0a030080205505068020802a82804190406142e02008200aa0a01004100550b028020508283014020a849418140504c24a0a0081422105008200a1007a8381402008354180a0102c0aa0a0480410055
  | 5, 0, 1 => 0x6050042b09283014270289945402008200aa0a010040a29506028502713283014010004142c02008141ea0a1280410055010040a1107a828040112015418230100424a0a11004100551082804080f288014020081543e0a010040aa0c05008001e5
  | 5, 0, 2 => 0x500810050f2830280a008e141837010706ca07170041005505004102c08282804350401541802008001ea0c0500824345010cc020802a830141b028c9418311700424a14050c002125050bc040102a830282e008b54420a0082020a0a01020581e5
  | 5, 0, 3 => 0x6008900523a8f014020687941402009180aa0a0111402055060280401222830044302899418021410c4ca0a210e81005505104020802a90014020083547e0a0100400a3e05008020d51e828040106a8f01402008ed4280a1d02072a2101004100f5
  | 5, 0, 4 => 0x509c020802a808a0010401549e0a0100424a3e050889c1250a00c040106a8301422271354780a0083420a4c010041005525808900802a8581402008b14280a0100494a0a008200a1050a028921b19282804011604540401040b01ea0a010900a1e5
  | 5, 0, 5 => 0x288100401092828b6010416942804010041aa3c010041a0f506050b20109283004010916142c0a010040aa0c0515c021250605004122b282804010284540401040141ea1405008025552a008020802a94c04010401541452008200aa510180802125
  | 5, 0, 6 => 0x5198040102a9940401040154140200814c8a0c050940a2650a0284e0813282804010418d4181401004c4a0c0500802615050200a1e082830143a028e540602008200aa0221804100550a180040109283028020097d4181405008bca5d01004105c5
  | 5, 0, 7 => 0x3682804010028280401040b14d80a010049aa0a01014221e5010200a1e07a8100401040154180a3586c64a0c010700a36506050121c1b28500e06008494280a011a824a0a34808020550a028360819283028540d8c941402340040aa0c0a02804675
  | 5, 0, 8 => 0x2803011cc24a0a01004e405506028040138a8302843138994184c011389aa16050080a1e505008027002a9bc04010401541802198144ca14051b84e265
  | 6, 0, 0 => 0x60501402008b58280a1100424086360280401091d18181405008f41263c8280401090158180a011e00a26606050ec011903d8180a011e0502661f8280401040158280a3b004103260a0280401028458185d01004245c60a00802080283d8280a010483c77606050ec54008c98da0a3a80424746
  | 6, 0, 1 => 0xb05014020081581402370a002126050090601090158180a011200a26605008027c3a20981814050090212606028ec6b008c98185105008027c6050080208028798da14051d4241e606028843a091d181880050080212606050de7f008498181411004240f6061f8fa02009f18187b010046c746
  | 6, 0, 2 => 0x60280401161f18f21405008021260605014023c0998000a010041005506050148a1d0498181425808248960622014023984990e140500802126060c414020084990c0a010042405606050142200935818143d8086c1e6060500401092158d81405008241e605008dc01090158180a4200802126
  | 6, 0, 3 => 0x602824050f0418181402008027c60600c0401090158189005008027c6060088601090158188f3e80802126060085043008498181447004248d60605004010923181802009f01e746362201402270498140200820f8746060280401458158280a011f03c8261f0501422008498280200848220f6
  | 6, 0, 4 => 0x60501427090998180a01004246360a12404010903d8180a0084820746498500602008498280a010052c086062541402008b1828492a0080212606050047c0f03d8f214050080208606028040102a518280a01020f81e6498f01401090418280a01004249260b05004010903d9220a0100410056
  | 6, 0, 5 => 0x60841402008498183705008241e6508280401091d18280a00848207760a0280401092818181405008029f606050de02009f1818144f00802126060513a0224049818144e008901260382804010401587e140126c240f6060513402008498180a4c808020560602804120f261818144b80802126
  | 6, 0, 6 => 0x61940401090158180a010041a0560605150020084981814538b8021260602804010929981814050483c1060612c0448091d194a1405008241e65205014020084981814018080212605124d60200849818140110c021260a01004014d8498f2140500802a36060514402008498003c05008020d5
  | 6, 0, 7 => 0x568f01402008498184c0100424746060280401162618f20a01004f8746060280401092b181814050095612606050f6011b0418188005008f81e636050140109041828aa05008027c6050080208028d9818880513824106060515202008498180a010049c4d6061ec6e02008d99421405008241e6
  | 6, 0, 8 => 0x61f8fa020084981402090143c8260a00802b60903d818140506c24326060280401092d58180a010040ab4606050140200835818b30500802056060501402008018280a009f020826060280401590159620a0100410746362201402008498180a012c002126060501402092bd818145700802126
  | 6, 0, 9 => 0x500802123a20981476010041005606028b67f008499621405008101e606028a401091d18180a0100424ba60a029720200835970140200802126060280401029f18181426008241e6060284e01091d18180a010a0027c6060501409009f18180a010640a2660a0280401042dd8f21405008f81e6
  | 6, 0, 10 => 0x498f004010903d818140500824be60602802120826187e1405008e61260622098022704981802090143c0f6060505c01092f581402090200a1e60a0280401042f18282105008020860605004bb0084981804010042405606050027c0803d82807170042482605008fe01040158280a00820f8106
  | 6, 0, 11 => 0x63001402008498186f01004240560605014020c89981802008481e7460a01c5c01090218140200848107460a02804120f2098183705004241064985008020084997e14050080212606050145209079818540100424746060280401090b18180a010044c2c60605014270907981402008200a326
  | 6, 0, 12 => 0xa0280412040798181405008387c60605014020d9f181402640041005644028044e0920981814020080212606050a8020907981814010058ec660605004011b315814c40100410056062401402008499860a01004247460a0080212079dd984140100424c16060501402009f1818950500802056
  | 6, 0, 13 => 0x6200140200af1828c305008241e61f85006024d8499980a0100424cb636850ea010903d8188005004f81060605096480904181402008200a2c60a028843a09209970b901004247460605004120f03d8180a01004102c606050140200b298180a010049a7466485004010903d8287b010046c826
  | 6, 0, 14 => 0x5c05172020907981814050089a1e60a1ec0401040d98d81401004240f606028040102b458188801138240f63f0280401040158180a0100424d060633c1402008158180a35808241e6050080208029719100a011382408606050de02008499540a01004240560605014ce00b3587c0a0100424746
  | 6, 0, 15 => 0xa0280401040b196214050041010606220140227135818140110c242660605098010904181814698b8021260a008027c07a098287b61808023661f0501402090798f21405004f810606028040102a618181405088027c60500424050820981814210e8240f60605014d2008498280a210e824086
  | 6, 1, 0 => 0x605004480911d8280200820f80f60500802080283d86e0a01004248263c8280401091d18180a011e04c7460600424050803d9103e050089c126050042408028418188005008241e60a0280401091198140200849308260602804d4008498da1405008020d60a0280445008498180a0480424056
  | 6, 1, 1 => 0x60dc04010903d8180a010a002126060280428008998140237004247461b8280401090218f21405008241e60002804080287941802008481e986050080212042618280a01090241e65c0280401040158181401358901260a0280212082098181405009aa1260a0280401089f18da510500802126
  | 6, 1, 2 => 0x605002120803d8180a0100424da60a0280212040418180a01064241864002804013e2098284b011202482605008f0010401582c1405008027c606050143a0936590c0a010042474606051b00200849818142a004241064a8581402008158180a010042405606028040102899818140500802d76
  | 6, 1, 3 => 0x6378147f0907987e1405009367c60605014dd008499421401004240f60a30c1401090418280a011b8241e60a0289202009f1828b90100424dc6061f404010936d8180a010702405606028041b0901581814050243812649828040104015986370500802126050080296041d18180a0d00424056
  | 6, 1, 4 => 0x6028241e081d1970145c804241060620004013e03d81814050049a1060600c0401091d19000a01004107c60a12c04480902181802218042474606028041927049818e1050080212606029c002008158180a3580424106430501402090798140200920100560605014010937d9bc0a0100410056
  | 6, 1, 5 => 0x60500443090798181405008023b6060284401090158181405008361260605014e6008498182105008241e6063941402008158181405068021260605004e40938d8180a0100424e26050085c010401587c140500424106060502e02008498180a3b0040a3260a0280401269c18284c0100424826
  | 6, 1, 6 => 0xa028ea01093ad9621401004100f6498f0140200835818ea05008021260a028a401092098188005004241060a1300401090218280a1380424826748517202008498f21401004f80f6060500401093a18180a010040aa3601004240507a099ce0a010042405606050060209079818140500838126
  | 6, 1, 7 => 0x280208028414280a2900424086060284a01090158181413804240f60a1500401092098181426008024d6778280401090158280a13804240860500802120284580401090200a0f60a008a001090219dc140500802126063b40401093b18185d3e80802126060280401069d18280a0100410056
  | 6, 1, 8 => 0x7b850140200849818140500802f6606051ea020084981814050081a1e61f050980200849818147a0080212606050140200bcd9e414050080212606050140200bc582802008481e826738501402008498181478008021260605014760d8c98181429004240f63c85014010904181814051e04c106
  | 6, 1, 9 => 0x516c0401040158280200848100f6498f01402009f18181405009f42660a028040126a098280a370042410606144140209079818140500802f963ca001402009f18180a01014f81e6051ac0401092098285401004240860602804010291d9f01405008027c60b0280401090158187e3e808241e6
  | 6, 1, 10 => 0x61ac04010903d8180a01048581e60a2e404017e0498146b01004240860a30c04010903d818144c80802366062001402008158283c05008020d6061aca8020084981814038b8027c60602804013e1d18180200bec240f61f828049b090158182a0100424056051240401090158140209078e8826
  | 6, 1, 11 => 0x62541402028798da0a0100410056060520402008499000a01004248260605086010904181802090781e7460608414010904181402090203c7460602a02020084981814010049a0f6060280500093fd8280a01004104d606051fc0200849818140500824fd6060100401091d18280a01004f8776
  | 6, 1, 12 => 0x6050147813899819063e8080212625828040104015818141500802126061bc0401091d18181402008241e6064141402008498ba0a0100410056368501475009f18180a010e80a2660500832010401587c1401004240f6060515001090418190405008250360605014023e079818140180424106
  | 6, 1, 13 => 0xa0280401040e58181437808241e6060521402008498181405108747c61f0501402009358280a011e04c826498381402008498181417004250960620004010903d8d81405008027c6400280401090218280a2480836126062201402271f1a100a010042474606028fe010941d8da14021d402126
  | 6, 1, 14 => 0x588841402008219bc0a3f80424826000280401028454187e3e804241063c85004010903d81814011e04c0f60000802080283d4181405004250c60a028ec49008c98140200c2c247460a0280478040999540a0100424746060501401068418180219804240560a028dc270084981402008200a186
  | 6, 1, 15 => 0xa008dc010903d8180a0100424006060508627008498180a01004251260a2a81402090798140109040e88268885014020084981814010042510605008024e040158144201004100561e02804010943d81851050042410606220140200835818143d808030e60602802053e041818148680802126
  | 6, 2, 0 => 0xa028241e082098183705008027c60a00c0401092098180717004240560602802121604190c1401004240f60605004330084982802218042482606028043509015818de3f804240f610828040109209800160500802055060281201091d1818140544c241e66f028fe01090218180a01004f8986
  | 6, 2, 1 => 0x3ca001402008498180a010480a1e6060280405130798280a0100425176108280401090218280a0100425166060280428090798181405024241e67c0501402008498187e01004251560605014013e04181895050040a1068a05014020084981402008480a776060042410079d1814010902020746
  | 6, 2, 2 => 0x605240020947d8181409078200f606050040109479818148e808241e60a02824080f0418da0a3a804240560647004010946d818148d0080212606050143a090e58180a0100632126508501402009f1828030100424086060500401094618181402004241060a0088601090218182101004240f6
  | 6, 2, 3 => 0xa028040106a098187b010040a366060501402940498280a0100411276060524c2e00849818143d8240236636028040109015818140100425256060280401920158180a01004247460605004fa008d98181425808907c60602804019181581814910080212606484140200815814020083410056
  | 6, 2, 4 => 0x60525e0200cb9a5a1405008027c606050a801090c98180a9600802126060525602008498180a010200a1e63f1f40401092098180a210e82405606028041c091d18180a0100654056060288201090158187e3e9480212606028041b091d18280a010041129606050de01090418280a0100424776
  | 6, 2, 5 => 0xa0280478370998180a014d8021260605004010683d8181404804243660a02804010682190c145c808021265982804010401581814010042535606050140200cd18181426008027c60602a6601094c9819310500802126060501402090798140200814f882606028053000849992140500802126
  | 6, 2, 6 => 0x1004240f3a209818140509c027c60a028cc02008498180a11004247460614404010903d8180200814f80f606050f602008d9814020084858826050080208029f1828aa05004241063605014020084981888050089c12606028ec01191d18147d01004100563f1f404010902181402008200a746
  | 6, 2, 7 => 0x600802121603d828040100424826050080212040b181814011e086266060527402008498284b5500890126060dc1409008498193905008027c606050147619079a7014050080212606050f6020e0d98280a01004f8826060526e02240498280a010200a1e64a828040102a098181405148027c6
  | 6, 2, 8 => 0x625404010283d87e1405008020d64a828040104015814020084822746060280212028418193e0500802126010042408079d1818142a008027c60602802051304182802090781e826060500401094f58193c0500802126060285001090418000c0500802005060500401094ed8181405088241e6
  | 6, 2, 9 => 0x650c1402009f18180a01004249860a30c1402009f187e510500802126065081402008498280401004240860a1bc040109209828023710c02126062201422270499420a010042405606050041c090d981941050080212606050140200d018181401004f80f60a0280401041f1818149f8b802126
  | 6, 2, 10 => 0xa1bc040109021818140500a901265682804010951d8180a011f03c7465c0517202009f18180a008200a1060b0280401091d18183705008021260a0280412088798180a35808027c600084140200821418140500a8cb460a00824080f03d8184b011202405606050140291d158180a0151002056
  | 6, 2, 11 => 0x62001402009f181814258089012658828040104015818140500a98126061300401090158181405070241060b0501402090798280a01004254b606050141b090418f20a010040a7c60652814020084987e0a0126c247461f0501402009f18183705008381260a028040109525814490100424746
  | 6, 2, 12 => 0xa02812010920981814a98b80212606050040109549a5a1405008021263d828040104015818140554425506060284e010901581814a78080212656828040104015828aa01004240f606050fa52008498280a008200a106060285027008498181401120254e606028054d008498280a24808241e6
  | 6, 2, 13 => 0xa0281201090218185401004240560622014020955582801090401e82606050980200849818530100424056440280401040158f21405008027c6060501402aa0498280a010042472605008021202a0981402008144c8260500802080284190e1405008027c6050085001092098180a2900424056
  | 6, 2, 14 => 0x568501402008218180a01138255860a028046e009f18000a01004102c50600802120283d8181401004255760600802051303d81814011400212605008023a040158140200848100560600850010903d81402008200a2660605012010903d81814ab0080212649830140200935814021400424086
  | 6, 2, 15 => 0x430500802008498180a009f020746064e4140200849828aa0100490126060501402ae0999860a01004240560a02804010956dab41405008027c60a028021208841828c30502402126430501402009f19263d0500802126065641402009f18280109020200f606378147f009f1818140500816126
  | 6, 3, 0 => 0x60509822008498182105008027c60600802080283d818142a008021260602804014b2618181405580021260657c1402008498280a01070248260a028041b09209970b90100424056499001402008498180a010049a05606051ba010903d8181405008255e606050140109575818142980802126
  | 6, 3, 1 => 0x6050140200d8d8180a01005f612606050a8020d8498185105008020060601c5c01091d182817010042408606050147c0f041818de379fc02126060501402b10498181401004240f6060500602009f187c0a01004240560a2a8042e008498181405584021260b050140109041818140110c027c6
  | 6, 3, 2 => 0xa0280401095918180a35808021261f850149b090418181405008f0d160a028ec01192098180a01464241e606050041c0903d9263c05008241e61e0280401090358280a01004241d60500802123a1dd8280a010702408606050041b0903d8280a0106c240860a0289201090418280a0300802126
  | 6, 3, 3 => 0x60501401095b18280a01004256b606028b601091698181405008036a6060500e2e09079828c305008381260602804120f1d18181405004656960a0284401092098180a0148c0a1e6060524402090798280a0126c25686060501402009358181605008020560605014021359dacc140500825656
  | 6, 3, 4 => 0x5008020802969828030100536126060280401028e58180a3580836126
  | 7, 0, 0 => 0x31000a0100424c0c0a0280401b6849c1814978280401093830280a010483d65706418280a0100424e0c0a01c04010903dc1814051bc04010938500e0a01004240870605014990100424e0c0a0280401094a5d260c0500802123a3830280a01004252775c030280a010483ce001f0501402008498180a011e002123a3d98181405008241e7
  | 7, 0, 1 => 0x6028042e00848e8e0c0a0280401b8849c18140500802123bb830147d01004240570605014014d84820e0c0a02ae00200849c180a0100424053a3ac4181405008027c7b7830280a0100424e9306050140209079c181405008021206b832dc1405008021270605014023c0483ce140500802121b209c180a0100490123a3831bc0a0100424747
  | 7, 0, 2 => 0x60501402090143ce0c0a02804013e041c1814055c80401093830287b05008027c7060500401090d81ee14050080212040d9c00790a0280401093030fc14050042410700030280a011e04cc0000028040104015418140500890120f3831bc1405008241e706028040109014f8e0c1e028040109015c181401004240f71b83014b90100424747
  | 7, 0, 3 => 0x6050140200848e8e000a028046e0084981814ba0280401093830280a0100424b47062cc280a0100424e0c0a029720209079c280a011fc0212413831da0a0100424747060501402170483ce3f06050060200849c1814055cc0401093850147601004248270605014020084964e0c440501402009f1c1814038080248093a4c283c0500802127
  | 7, 0, 4 => 0x6050ec540100424e0c0a02804011d1f1c181405008021c093830280a0100424dc706050140200848f8e0c0a0280401131f1c181405008021b09385014020084864827062541402008480ae0c0a0280401095d5c00860a0280401093030280a3e8080212700031bc0a3f80424c0c0a0280401095a5c18140534c04010939b018140500802127
  | 7, 0, 5 => 0x60500401090c81ee00060500443008498280a01004240819380018210500802126060500401240486ceb806050140109041c180a0140002123a3832ee14050080212706050047f008481ee0c0a1d804010903dc181405004241007b85014023f80424087060501402009f104e0cbb050140200849c280a3b0080212043800180a0084820746
  | 7, 0, 6 => 0x49830280a0084820ee906050140200849c1814bc8280401093830280a3c0042410761030280a0100424e0c0a0085c01090d9c18950a02804010938302802008481ec1706220280a0113824e0c0a0280401041f1c19780a02804010938001814050483c1060605014020084aaae0c051d8d60200849c18140500802128fb80018140180802126
  | 7, 0, 7 => 0x605004014d8481ee0c0a02804fa00849c18140500802127fb830289d050080212706051380a0100424e6d060280401091d1c1814050049012083a4c1888050080212706378280a0084820e0c0a02804013e28dd620c05008021202b830280a01004254573f05014020084904e1405009900109021c280a620080212043830fc140514802127
  | 7, 0, 8 => 0x30140200814f8c3f060501402009f1c1814052e402120838301402008480a1070612c140200848e8ea106050140200849c000c3f1f40401093030fc1401004240f706050140200849a2e0c3d828040109015cfc140500802120438319e140500802127568301402008480ae0c0a1ec140900849c1814050042405083800181405008020d6
  | 7, 0, 9 => 0x5c05014020084904e0c0a12c140209079c197d0a0280401093830280a01004f81e7060506e0a0100424e0c0a0280401be049c280a01004240f413ac41814050080212706052f60a0100424e0c0a02af40200849c18140500802124c3800140200848e882636830280a010483ce0c44028040109015c181405008021276380018510500802126
  | 7, 0, 10 => 0x312a0a010040ac140500802120403dc000c01004240f3a3030280a3c09c021273c830280a01004f8e00050080212041d18001405008241e413030287b05008021271f850140200a6c24e0c05008021202a09d5a0c0a0280401093df8181405008021270003014020084858c0c0a02804010941dc180a01004741202b8301402008480a267
  | 7, 0, 11 => 0x302802090781ec000a02804120407981814050042410bfb830140200848100570003028040100424c0c400501402009f1d2614050080212413ae0181401004240f706050f60a0107024e0c05008024e091d1d70140500802120438301442010042474706220280a0100424e1405008f00109209c000c0a02804013e3030280a01005f8127
  | 7, 0, 12 => 0xa02804010901504e930605004010903dd2614050080212043830280272004240f706600280a0100424e0c0a029140200849c1814050089c120f3830280a21008241e7060500478008481ee1405008f00109021c180a011d402123a3850140200920248274a858280a0100424ede0a028040109209c1814050080212133830280aa880802127
  | 7, 0, 13 => 0x3605014020093824e0c0a00802480903dc1814056100401093830280a7000802127063782802008481ee0c0a01c1402009f1c280a010049012043830280a011d4241e7c1830280a0100424ede0a028040109021c1814054cc0401093830280a01004258270a028042e0084904e0c0a604140200849c181405008027309380018143780802126
  | 7, 0, 14 => 0x6624280a0100424e14050085c0109021c7e0c05008021202b830280a3b00424327060511c02008481ee0c0a00802120283dc1814c402804010939b418140500424107c3830280a0100424e1405008021204015c18140533804013e3830280a016180212706028040109014b4e0c0a02804013e335c18880a0284401093830280a0100425857
  | 7, 0, 15 => 0x605014020084a06e0c0a028040109425c18141e8280401093800280a00848208260605014020084a36e0c0a02804011b1f1c180a0100424050f3a4c7e1405008021270605014020084b16e0c0a028040109629c180a01004247465b830284b050042410700051540a0100424c0c0a2e404010903dc1814728280401093830280217004240f7
  | 7, 1, 0 => 0x66030280a0100424e000a0280212040418180a01004247c3a3830780a0100424747c7030280a0100424e0c051f40401091d1c1814200280401093800180a0100424056000301402008144cc0c0a480140200849c000c0500850010930fc1814050080212700030280a0480424c0c0a634140200849c1814c60280401093830280a01004f8bc7
  | 7, 1, 1 => 0xa02804783700424e0c0a02804010911dc1814010058e1207b830280a3e808241e70605014023f804f8e0c0a028ec02009f1c181405008241e3a3830280a01004259070605014012704820e0c0a028840109041c18145c8080248093830280a01004241e70605014020084a1ce0c0a028d60200849c000c0a004241007b63c18140500802127
  | 7, 1, 2 => 0x6254140200848e8e6d0a028040109209c18140564404010938001814050080212606050140200a5824e0c0a008021207a35c18140500802323e383028b9010b8021270622014020093824e0c0a02804d600849c1814050080212633830280a010483d5073c830280a0100424e00060280401040158181405008247c0f3830283c05008241e7
  | 7, 1, 3 => 0x6254280a010483ce0c0a244140200849cda14050080212043a18181405008021270605004782180424e1425828040109209c181405008241e8fb800181405008381260605014020084ab0e000605014020d849818800a0280401093832381401004240f70601c1402008480ae0c0a01c142e00849c181405108023a093e4818140500802127
  | 7, 1, 4 => 0x60280401091d1d8e0c0a498140200849c000c0a0284401093030fc1405008027c7060500e0a0100424e0c050080212028d9c181425808021207b830299305008021270605014020907a8ae1425828040109021c000c0a028ec01193030280a01005367c7000501402008200ac0c0a028043a09099c180a0100424747fb9b4181401004240f7
  | 7, 1, 5 => 0x6050147d0084820e000a00802120403d9260c0a028040106b830280a0100424e3706050140109040e8e0c0a0280401092ddf280c0a0280401093830280a01518027c70a02804012704904e0c6f050147f00849c280a210080212413ac4180a0100424747060280401091d130e0c0a0299c0200849c001401004240f413030287b0500802367
  | 7, 1, 6 => 0x60508402008481ee0c0a084140200849c18880500802123a3830280a01004f92e70a02804012704810e1405108040109021c000c05008027c3a303014023f80424057060501401091f020e0c0a0f0140109041c180a3b008021202b8301402008482074758830280a010483ce0c0a0280401090d9c001405008021208b030f60a0100424747
  | 7, 1, 7 => 0x605096021700424e000605014023e0798180a0100474123a38301402008484c747060500475008481ee0c0a654140200849c181405008241e0838002c14050080212606050f60a010483ceb8060501402009f1c180a0100424051938311e1405008021270605096020092024e0c0a02804013e03dc1814010049c1207b830280a0100424bc7
  | 7, 1, 8 => 0x60501402cb00424e0c0a028043a09079c18140500824260f3830280aa8808241e70602a660200848e8e0c0a028040109455c18149f8280401093a4c181405008027c70a028040109208eee001f85014024d84981814051d80401093830280a011e0027c706254280a0084820e000a0289202008498180a010042474413831101405008241e7
  | 7, 1, 9 => 0x6028040109014b8e0c0a028040192049c18140500802126cb830fc143e8080212706050140200c8c24e0c0a12c140224049c19210a0280401093830280a01004907c7cc030280a0100424e0c05008029b09015c18de0a02804013e38301402008480a2c706028040109020e8e0c0a02b2e0200849c181405008241e413830280a3b00836127
  | 7, 1, 10 => 0x6050159a0100424e14050080212415d5c1814056640401093830280a01320021270605014c40100424e14051f4040109209c18140500824080f3830280a5c808027c706050140217004f8e0c0a0280401094a9c280a010042474413830280a015700212706050f602008486ce0c28850140200849c18140500802053e3830fc0a0100424057
  | 7, 1, 11 => 0x6050140200848b8e0c4a850140200815c7e0c0500802123a3850147d0100424087061ec6e0a0100424e0c0a0080212079d1c280a0100424083a3e70181405008021275985014020084810e0c0a0280401093adc1814050080212163ac41814050042410706050144c0100424e0c6f050de0200849c199b0a0280401093850140200848f8827
  | 7, 1, 12 => 0x6220280a0084820e0c0500802120f1d1c000c0a028027c083254280a010042482706052a60a0100424eb806028040109015c181405008241e81b830280a010042567766030140200848e8e0c0a1ec140109041c181401004247c07b830283c01004240f7060280401090141ee14050080212041f1c18143e808021207b830fc140500802127
  | 7, 1, 13 => 0x30140200848e8c0c050080296091d1d2a14050080212043830280a008484c1070605014540100424e0c05008f00109015f3c0c0a028040109383014023c0a00212706410280a0100424e0c0a02804010943dc00931e0280401093000180a010480a1e6060501401090433ae0c0a480140209079c7e0c0a02804120f3830280a0151802127
  | 7, 1, 14 => 0x60501402a200424e0c05008024809015c180a010042405a3b831bc0a01004240570a028ec490100424eb806050140200849c18143e8080248093800280a0100424776b3030280a0100424e0c0a028021208209c181405008021207bb08181401004240f70605014020084a5ce00060500e2e00849818950a008021207ba4c180a0100424057
  | 7, 1, 15 => 0x605014027200424e0c050085c0109015cda0c0a02804013e3830280a011e00212706220284c0100424e0c0a028047800899d6214050080212413800da14051d40212606050fa021700424e0c0a028021204041d7014052e4040109383340140500802127cf830280a0100424e0006050140209079818800500802123e3830280a0084821827
  | 7, 2, 0 => 0x605014010904316e930a029720200849c18140500802480938001814051087412606378280a0100424e143d828040109209c18142582804013e380018143d808023663c850140200848f8e0c038280401091d1c181405008021262b9b418140200802127001b0280a0100424c00062201402270499260c0a028040109383014b90100424057
  | 7, 2, 1 => 0x1f830280a0084820e143d828040109021c19a30a0280401093830280a0100744127060500e0a010483cfa106050140200849c18140523804010939b4280a0100536127060501402008480ae0c0a028040102899c1814050085001093a20280a0100424827000501402009f104cb10605004010903dc280a010042410413ac4280a0100424087
  | 7, 2, 2 => 0x6051da0a0100424e0c0a028040104015c181405004241e083850f6c30500802127062202802008481ee000605004013e03d91014050080212043800280a01004107c60605014020084ad0e0c0500802121b1d1c181401004241007b8501402008e8248270a02804010909904e1405008021204041c000c050042405083030287b01004240f7
  | 7, 2, 3 => 0xd2830280a0100424e1405008021241615c18880a028040126b830293705008021270605004011d0481ee0c0516c040109015c000c1b82804010930302802008484c0f70a02804011d04810e0c0a02804121b079c280a010042408133833481405008021270605014010904320e00060280401092618181405008024e3e3830280a21008027c7
  | 7, 2, 4 => 0x368301402008480ae0c0a4bc1402009f1c18140500802c7093830280a01004244d70605014020084afee00508501402008499706d0a0280401093830280a014000212706028047f00848e8e881f050140200849c180a3b00802123a3830280a0100424db70a12d540a0100424e00060501401090418181401004240f413830280a011d4027c7
  | 7, 2, 5 => 0x6470280a0100424e9336850140200849c184b05008021202b8334c1405008021270605014023f8483ce0c2e828040109015c1814051d804120f383014020c8042405706050145b0100424e0c0a028060200849c1814050088601093800188005008027c600030284b0112024c0c050080212191d1c280a010042482c53830280200848100f7
  | 7, 2, 6 => 0x602804014d848e8e140500802120f209c180a0100424050c38016214050080208606053500a0100424e0c0a0280401090e5cda0c0a02804010938302802008481f1b700030284c0100424c0c0a028052309079c00790a02804013e30001402008480a826060500e0a0084820e0c0a028041219079c7e14050080212413e9c18140500802127
  | 7, 2, 7 => 0x30280a1380424cb106084140200849c181405008027c3a3830fc0a01004247470a02804010920b54e0c0a12c140200849c1814d482804010938001802008480a0f6060501402009f168e0c0a028047809099c000a01004240802b03028a705008021271f8302802008481ee0c0a174140200849c7e14050080212043830280a0106402127
  | 7, 2, 8 => 0x605015ad0100424e0c0a028049b09079c280a0100424080f3830283c05008027c70005014020084904c0c05008024e09015c181405004243608383014420100424057060280401091d264e0c0a028842e00849c000c0a028a401093030280a01004254e706050147d01004f8e0cd6050140200849c1814056ac0401093830fc0a3e80802127
  | 7, 2, 9 => 0x605014420100424e0c4a8501402009f1c180a01004240f3a3830280a01004248b7000302802008481ec000a0280401090218181401004240f633830280ad7808021270003028540100424c0c0a028040109225c180a011d4021202b830280a0100424187061f8280a010483ce0c0a028044809099c1814050080212d738302802008483c0f7
  | 7, 2, 10 => 0x605014020084928e0c0a02b620200849c18140500802125eb800180a010483c7460a24414020084810e005c051720200849818140500803b0093800181405008024d60605014040100424e1403828040109209c19040a02804120f3800180a35808021265c030140200848e8e0c0a028ec0109041c0014618280401093030280a010049c127
  | 7, 2, 11 => 0xc07050140200849c18140500803b2093830280a010483c0f7
  | 8, 0, 0 => 0x301402008480ac3f06050140200849c1814050080212043830280a0100424827060501402008e824e0c0a028040109099c18880a0280401093800181405008027c60605014020084820e0c0a1ec140200849d620c0a02804010938312a14050080212706050140200848f8e0c0a0f0140200849c1814051f40401093830280a0100424747
  | 8, 0, 1 => 0x6378280a0100424e9306050140200849c181405008f001093800181405008241e65c030280a0100424e0c0a02804010903dc000c0500802123a3030fc14050080212706050140200a6c24e0c0a0280401090c9c181405008fe01093830280a3b00802127060501402008486ce0c0a01c140200849c000c0a0280401093030280a01004241e7
  | 8, 0, 2 => 0x30280a011d4021270605014020093824e0c0a028840200849c000c0a008021207b000280a01004240860005014020084904c0c0a12c140200849cda0c0a0280401093800181405004241060605014b90100424e0c0a028042e00849c181405008021202b830280a0100490127
  | 9, 0, 0 => 0x18140500802126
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
  | 0, 0 => 0xff0ffe7fe3ffc000000000000000000000000000000000000000000000000000c07e66e003800000000000000000000000000000000000000000000000000000007000070c000000000000000000000000000000000000000000000000000000f80fe06003800000000000000000000000000000000000000000000000000000f80fe01800780000000000000000000000000000000000000000000000000000c70e1e60e387c00000000000000000000000000000000000000000000000000036819918d07fb000000000000000000000000000000000000000000000000000007000070c000
  | 0, 1 => 0x7f01f80fc07f000000000000000000000000000000000000000000000000000fff19918d07fb000000000000000000000000000000000000000000000000000007c66870c000000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000773000000000000000000000000000000000000000000000000000f80fe07f03f80000000000000000000000000000000000000000000000000000c00e066003874000000000000000000000000000000000000000000000000000007c668000000
  | 0, 2 => 0xc00e606003800000000000000000000000000000000000000000000000000000fffc668000000000000000000000000000000000000000000000000000000000368e6698d3804000000000000000000000000000000000000000000000000000fff0007ffc0000000000000000000000000000000000000000000000000000000e707887cc078000000000000000000000000000000000000000000000000000007c66870f777000000000000000000000000000000000000000000000000000ff83997ffffff00000000000000000000000000000000000000000000000000038f1e19f1c783
  | 0, 3 => 0xfff0000000000000000000000000000000000000000000000000000000000000c97e66e72f804000000000000000000000000000000000000000000000000000007c66800000000000000000000000000000000000000000000000000000000030018018007f300000000000000000000000000000000000000000000000000006001800c077b000000000000000000000000000000000000000000000000000c70e1e60e387c00000000000000000000000000000000000000000000000000036f1991fdc7fb0000000000000000000000000000000000000000000000000000000000000000
  | 0, 4 => 0x60c1e00c307c000000000000000000000000000000000000000000000000000000000000077300000000000000000000000000000000000000000000000000006001800c0078000000000000000000000000000000000000000000000000000c97e668000000000000000000000000000000000000000000000000000000000f8001fff0007f000000000000000000000000000000000000000000000000000c7001860e0078000000000000000000000000000000000000000000000000000fff000070c000000000000000000000000000000000000000000000000000000f87c668000000
  | 0, 5 => 0xc77c668000000000000000000000000000000000000000000000000000000000c00e006003800000000000000000000000000000000000000000000000000000000c660703777000000000000000000000000000000000000000000000000000ff8ffff8f3fff000000000000000000000000000000000000000000000000000317186982c784000000000000000000000000000000000000000000000000000f80fe07f03f800000000000000000000000000000000000000000000000000000003997ffffff00000000000000000000000000000000000000000000000000036f0001fdc000
  | 0, 6 => 0xf870007f0c000000000000000000000000000000000000000000000000000000000c60070370000000000000000000000000000000000000000000000000000036819918d07fb000000000000000000000000000000000000000000000000000c97199672c7fb0000000000000000000000000000000000000000000000000003001801f00780000000000000000000000000000000000000000000000000000000c060003074000000000000000000000000000000000000000000000000000ff80007ff0000000000000000000000000000000000000000000000000000000c70e1e1f1c783
  | 0, 7 => 0xffffff98d07fb000000000000000000000000000000000000000000000000000fff1990000000000000000000000000000000000000000000000000000000000fff00060e0000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000ff839978f3fff00000000000000000000000000000000000000000000000000006001800c0078000000000000000000000000000000000000000000000000000000c060003777000000000000000000000000000000000000000000000000000388d8718130f4
  | 0, 8 => 0xc600703773000000000000000000000000000000000000000000000000000007c66800300000000000000000000000000000000000000000000000000000036fc6698d0000000000000000000000000000000000000000000000000000000007399070c888000000000000000000000000000000000000000000000000000300de01f03780000000000000000000000000000000000000000000000000000f78f9f78f3fff000000000000000000000000000000000000000000000000000c00e006003800000000000000000000000000000000000000000000000000000fff00018d0000
  | 0, 9 => 0xfff0000003fff00000000000000000000000000000000000000000000000000036800018d0000000000000000000000000000000000000000000000000000000007000070c773000000000000000000000000000000000000000000000000000f801807f00780000000000000000000000000000000000000000000000000000fe8ff97fd3ffb000000000000000000000000000000000000000000000000000007c668000000000000000000000000000000000000000000000000000000000c77e7e80000000000000000000000000000000000000000000000000000000003001801800780
  | 0, 10 => 0xc701e1e0e0783000000000000000000000000000000000000000000000000000ce8e7967d387b000000000000000000000000000000000000000000000000000007c66f8f0888000000000000000000000000000000000000000000000000000c00e606703f00000000000000000000000000000000000000000000000000000c00e006703800000000000000000000000000000000000000000000000000000c70e0060e3800000000000000000000000000000000000000000000000000000fff1997ffc000000000000000000000000000000000000000000000000000000300de01800780
  | 0, 11 => 0xf87386f80c8f7000000000000000000000000000000000000000000000000000c902006020f73000000000000000000000000000000000000000000000000000f87fe07f0ff800000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000c77e1e67ef87c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0fe01e01f80300000000000000000000000000000000000000000000000000007ffe000fff80
  | 0, 12 => 0x36fdff9fdf08c000000000000000000000000000000000000000000000000000c77c66e0e0000000000000000000000000000000000000000000000000000000f80fe07f03f80000000000000000000000000000000000000000000000000000000c600000000000000000000000000000000000000000000000000000000000000ffff8f3fff000000000000000000000000000000000000000000000000000078c7907f3708000000000000000000000000000000000000000000000000000ff8ffff8f3fff000000000000000000000000000000000000000000000000000f80fe000fc07f
  | 0, 13 => 0xf80e007f0380000000000000000000000000000000000000000000000000000036fdff8000000000000000000000000000000000000000000000000000000000ffffffe0e387c000000000000000000000000000000000000000000000000000ffffff98d0000000000000000000000000000000000000000000000000000000c7700067ec000000000000000000000000000000000000000000000000000000368199672f804000000000000000000000000000000000000000000000000000c07e66800000000000000000000000000000000000000000000000000000000036fc668000000
  | 0, 14 => 0x70f777000000000000000000000000000000000000000000000000000c77e7ee7eff7f000000000000000000000000000000000000000000000000000c70e1e0000000000000000000000000000000000000000000000000000000000000fff8003fff00000000000000000000000000000000000000000000000000036819918d0000000000000000000000000000000000000000000000000000000007c668000000000000000000000000000000000000000000000000000000000ff8c66f8f37770000000000000000000000000000000000000000000000000000070000000000
  | 0, 15 => 0xc7000060e0000000000000000000000000000000000000000000000000000000ffffe07ffff80000000000000000000000000000000000000000000000000000f800007f00000000000000000000000000000000000000000000000000000000ff839978f0888000000000000000000000000000000000000000000000000000f87fe6ff0fff70000000000000000000000000000000000000000000000000003e819918d07fb000000000000000000000000000000000000000000000000000fffffff8f088800000000000000000000000000000000000000000000000000036fdff9fdf7ff
  | 1, 0 => 0xffffff98d0088000000000000000000000000000000000000000000000000000ffffffe00380000000000000000000000000000000000000000000000000000007f01f80e007c000000000000000000000000000000000000000000000000000c77000070c00000000000000000000000000000000000000000000000000000036f19900000000000000000000000000000000000000000000000000000000000000007ffffff00000000000000000000000000000000000000000000000000036818018d07f3000000000000000000000000000000000000000000000000000fff3997ffc888
  | 1, 1 => 0xfff1807ffc780000000000000000000000000000000000000000000000000000c7fe1fe0ff87f00000000000000000000000000000000000000000000000000007001e00e007c0000000000000000000000000000000000000000000000000003ff19f98fc0ff000000000000000000000000000000000000000000000000000007c668003074000000000000000000000000000000000000000000000000000c70e1e60e3f7f000000000000000000000000000000000000000000000000000cffe7fe7ff87f000000000000000000000000000000000000000000000000000fff1997ffc7fb
  | 1, 2 => 0xf80fe01f03780000000000000000000000000000000000000000000000000000007fff870ffff000000000000000000000000000000000000000000000000000fffc66ffff7770000000000000000000000000000000000000000000000000000003990000888000000000000000000000000000000000000000000000000000fffffffffc0000000000000000000000000000000000000000000000000000000000007fd3ffb000000000000000000000000000000000000000000000000000f87fe6ff03f80000000000000000000000000000000000000000000000000000fff3807ffc880
  | 1, 3 => 0xff819978f0088000000000000000000000000000000000000000000000000000f80de07f03780000000000000000000000000000000000000000000000000000f80fe07f03ff3000000000000000000000000000000000000000000000000000fe8ff918d07fb0000000000000000000000000000000000000000000000000003681990000000000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000c07e66e70ff77000000000000000000000000000000000000000000000000000000c668003777
  | 1, 4 => 0xff0e1e7fe387c000000000000000000000000000000000000000000000000000388fff9813fff000000000000000000000000000000000000000000000000000ffffffe023804000000000000000000000000000000000000000000000000000ffffffe020800000000000000000000000000000000000000000000000000000ff83990000000000000000000000000000000000000000000000000000000000f80e607f03f00000000000000000000000000000000000000000000000000000ffffffe0e000000000000000000000000000000000000000000000000000000000000067eff7f
  | 1, 5 => 0xcffe7fe7ff80c000000000000000000000000000000000000000000000000000f00fe07f03f80000000000000000000000000000000000000000000000000000ffffff870c000000000000000000000000000000000000000000000000000000078fff80f3fff00000000000000000000000000000000000000000000000000036019818c07fb000000000000000000000000000000000000000000000000000fe8ff90000000000000000000000000000000000000000000000000000000000f80fe1ff03f83000000000000000000000000000000000000000000000000000f88fe17f13f83
  | 1, 6 => 0x7c06070f07400000000000000000000000000000000000000000000000000007fc7f8000000000000000000000000000000000000000000000000000000000000fe68003ff700000000000000000000000000000000000000000000000000036819918d0088000000000000000000000000000000000000000000000000000fffc66fffc000000000000000000000000000000000000000000000000000000007c668000773000000000000000000000000000000000000000000000000000ffffff870f777000000000000000000000000000000000000000000000000000368fff8003fff
  | 1, 7 => 0xffffff80f0008000000000000000000000000000000000000000000000000000c17e66e72f804000000000000000000000000000000000000000000000000000000c660703774000000000000000000000000000000000000000000000000000ff800078f0000000000000000000000000000000000000000000000000000000000c600703700000000000000000000000000000000000000000000000000000000fff8003777000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000ffffffff03f80
  | 1, 8 => 0x7fc7f87ff77f000000000000000000000000000000000000000000000000000007006800c07700000000000000000000000000000000000000000000000000007801900f0008000000000000000000000000000000000000000000000000000c77e7ee0e387c000000000000000000000000000000000000000000000000000f87fe68000000000000000000000000000000000000000000000000000000000ffffff80fc07f00000000000000000000000000000000000000000000000000007f01f8000000000000000000000000000000000000000000000000000000000fff00067ec000
  | 1, 9 => 0xfff0007ffc773000000000000000000000000000000000000000000000000000ff8f9f78f38fc000000000000000000000000000000000000000000000000000c7021860e0808000000000000000000000000000000000000000000000000000ffffff8003fff000000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000000007c06070f777000000000000000000000000000000000000000000000000000ffffff80fc00000000000000000000000000000000000000000000000000000036fdff98d07fb
  | 1, 10 => 0x7c66870f074000000000000000000000000000000000000000000000000000368df91fd37fb00000000000000000000000000000000000000000000000000036819918d00780000000000000000000000000000000000000000000000000003070001f0c000000000000000000000000000000000000000000000000000000c70e7e67e3f7c000000000000000000000000000000000000000000000000000c78e1f60f387c000000000000000000000000000000000000000000000000000ffffffffff88c000000000000000000000000000000000000000000000000000000dff80037ff
  | 1, 11 => 0x38f1e01f1c780000000000000000000000000000000000000000000000000000fffe1e7fff87c000000000000000000000000000000000000000000000000000c78e1f60f387f00000000000000000000000000000000000000000000000000000000000fc07f00000000000000000000000000000000000000000000000000000001f800007f000000000000000000000000000000000000000000000000000000e7e8003f7f000000000000000000000000000000000000000000000000000087060870c000000000000000000000000000000000000000000000000000000f80e006003800
  | 1, 12 => 0xffffff8000000000000000000000000000000000000000000000000000000000c70e7ee0e387c000000000000000000000000000000000000000000000000000f87c66ff0f77700000000000000000000000000000000000000000000000000037f19f98fc7ff00000000000000000000000000000000000000000000000000006801900d007b000000000000000000000000000000000000000000000000000000e668003fff000000000000000000000000000000000000000000000000000fff2007ffc800000000000000000000000000000000000000000000000000000c77c66e7ef777
  | 1, 13 => 0xffffff8000000000000000000000000000000000000000000000000000000000ffffff802c004000000000000000000000000000000000000000000000000000f80fffff03fff000000000000000000000000000000000000000000000000000000fe00003f800000000000000000000000000000000000000000000000000000000001f1c783000000000000000000000000000000000000000000000000000fff0007f0c000000000000000000000000000000000000000000000000000000ffffff980078000000000000000000000000000000000000000000000000000007f01f9ffc7ff
  | 1, 14 => 0xfffffff8f0000000000000000000000000000000000000000000000000000000007c668003777000000000000000000000000000000000000000000000000000f90fe07f23f80000000000000000000000000000000000000000000000000000f80fe6ff03f84000000000000000000000000000000000000000000000000000007c66870f700000000000000000000000000000000000000000000000000000ffffff8003804000000000000000000000000000000000000000000000000000007c66870c773000000000000000000000000000000000000000000000000000f80fe07f00780
  | 1, 15 => 0x19900007fb000000000000000000000000000000000000000000000000000f80fe07f03800000000000000000000000000000000000000000000000000000c87e66e70f804000000000000000000000000000000000000000000000000000368199180078000000000000000000000000000000000000000000000000000007f00007fc000000000000000000000000000000000000000000000000000000307de69f0f7f7000000000000000000000000000000000000000000000000000007c66870ffff000000000000000000000000000000000000000000000000000fffffff8f0000
  | 2, 0 => 0x1e18000783000000000000000000000000000000000000000000000000000fffe007fff800000000000000000000000000000000000000000000000000000fff0007ffc888000000000000000000000000000000000000000000000000000fffe66ffff804000000000000000000000000000000000000000000000000000c97000672c000000000000000000000000000000000000000000000000000000f88fe17f13f80000000000000000000000000000000000000000000000000000c07000670c000000000000000000000000000000000000000000000000000000368fff98d3fff
  | 2, 1 => 0x3fff000000000000000000000000000000000000000000000000000fff39ff8fc8ff000000000000000000000000000000000000000000000000000f80fe06703f0000000000000000000000000000000000000000000000000000038f1811f1c783000000000000000000000000000000000000000000000000000007fff8000000000000000000000000000000000000000000000000000000000f80180180078000000000000000000000000000000000000000000000000000000f001801c003000000000000000000000000000000000000000000000000000f80fff8000000
  | 2, 2 => 0x7fff7770000000000000000000000000000000000000000000000000000000001ffc7ff00000000000000000000000000000000000000000000000000007ffff80fffff000000000000000000000000000000000000000000000000000ffffff9800000000000000000000000000000000000000000000000000000000c10e066023804000000000000000000000000000000000000000000000000000c90fffe023fff000000000000000000000000000000000000000000000000000ffffff800088800000000000000000000000000000000000000000000000000007701e80ec07f
  | 2, 3 => 0xc80e606703800000000000000000000000000000000000000000000000000000cff21fe0fc87f000000000000000000000000000000000000000000000000000f90fe67f23f84000000000000000000000000000000000000000000000000000fff01ffffc07f00000000000000000000000000000000000000000000000000007f00000fc000000000000000000000000000000000000000000000000000000f80fe07f2ff84000000000000000000000000000000000000000000000000000c97000672c00000000000000000000000000000000000000000000000000000006f01f80dc07f
  | 2, 4 => 0x78f0888000000000000000000000000000000000000000000000000000ff0ffe60e387c00000000000000000000000000000000000000000000000000007f1ff80fc7ff00000000000000000000000000000000000000000000000000036800018d0773000000000000000000000000000000000000000000000000000c97e66e72ff77000000000000000000000000000000000000000000000000000c80e606703800000000000000000000000000000000000000000000000000000fffc66870f777000000000000000000000000000000000000000000000000000f97fe6ff2ff84
  | 2, 5 => 0xff8ff97ff3f88000000000000000000000000000000000000000000000000000f803807800880000000000000000000000000000000000000000000000000000fffffff800880000000000000000000000000000000000000000000000000000f7f0007ffc000000000000000000000000000000000000000000000000000000f80f807f03f80000000000000000000000000000000000000000000000000000007c668703700000000000000000000000000000000000000000000000000000007c60070f70000000000000000000000000000000000000000000000000000036819900c077b
  | 2, 6 => 0xfe81997fd07fb00000000000000000000000000000000000000000000000000036f000070c00000000000000000000000000000000000000000000000000000007f01fe7ff87f000000000000000000000000000000000000000000000000000ff8ffff8f388c000000000000000000000000000000000000000000000000000c70fffe0e3fff000000000000000000000000000000000000000000000000000000e1e000387c000000000000000000000000000000000000000000000000000fff0197ffc00800000000000000000000000000000000000000000000000000036f199070c000
  | 2, 7 => 0xff00007fe0000000000000000000000000000000000000000000000000000000fef0007fdc00000000000000000000000000000000000000000000000000000007f01900fc07b000000000000000000000000000000000000000000000000000fff00078f000000000000000000000000000000000000000000000000000000007f01e00fc07c000000000000000000000000000000000000000000000000000f800007f00000000000000000000000000000000000000000000000000000000fff1997ffc088000000000000000000000000000000000000000000000000000ffffff9810080
  | 2, 8 => 0x70000000000000000000000000000000000000000000000000000000000000ff839978f0ffb000000000000000000000000000000000000000000000000000007c66870f00400000000000000000000000000000000000000000000000000036fc669fdf777000000000000000000000000000000000000000000000000000fff3997ffc000000000000000000000000000000000000000000000000000000fff1817ffc080000000000000000000000000000000000000000000000000000ff70007fec000000000000000000000000000000000000000000000000000000007c60070f773
  | 2, 9 => 0xf80fe07f1ff83000000000000000000000000000000000000000000000000000017006802c00400000000000000000000000000000000000000000000000000006700007cc00000000000000000000000000000000000000000000000000000036819918007f30000000000000000000000000000000000000000000000000000000001f1ffff000000000000000000000000000000000000000000000000000fff0001fdc0000000000000000000000000000000000000000000000000000000000007ffc7fb00000000000000000000000000000000000000000000000000036801818d077b
  | 2, 10 => 0x7fe7f80ff87f000000000000000000000000000000000000000000000000000f80fe07803f80000000000000000000000000000000000000000000000000000c97fffe72ffff00000000000000000000000000000000000000000000000000037819918f07fb000000000000000000000000000000000000000000000000000ff8fff7ff3fff00000000000000000000000000000000000000000000000000007f01f80d007b000000000000000000000000000000000000000000000000000cf7e7ee7ef87c000000000000000000000000000000000000000000000000000c10e066023804
  | 2, 11 => 0xf87000070c000000000000000000000000000000000000000000000000000000f9ffe7ff3f8840000000000000000000000000000000000000000000000000003871e09f0c783000000000000000000000000000000000000000000000000000067c7e87cf77f000000000000000000000000000000000000000000000000000000000672ffff000000000000000000000000000000000000000000000000000ffffffe0e0808000000000000000000000000000000000000000000000000000fff2187ffc808000000000000000000000000000000000000000000000000000000e668003804
  | 2, 12 => 0xc902006020800000000000000000000000000000000000000000000000000000ffffffe72f804000000000000000000000000000000000000000000000000000c97e6680000000000000000000000000000000000000000000000000000000000000007f0fff7000000000000000000000000000000000000000000000000000007e66870ff7700000000000000000000000000000000000000000000000000036819918d0780000000000000000000000000000000000000000000000000000c70e1fe0e387f000000000000000000000000000000000000000000000000000cf0e1e60e387c
  | 2, 13 => 0xffffffe7eff7f000000000000000000000000000000000000000000000000000fffe1e60e387c00000000000000000000000000000000000000000000000000036818018d078000000000000000000000000000000000000000000000000000030f1e19f1c7830000000000000000000000000000000000000000000000000000000001fdf7ff000000000000000000000000000000000000000000000000000ff839978f00000000000000000000000000000000000000000000000000000003881811810080000000000000000000000000000000000000000000000000000000000672f804
  | 2, 14 => 0xfffe7efffff7f000000000000000000000000000000000000000000000000000ffffe07f03f800000000000000000000000000000000000000000000000000000000007ffc000000000000000000000000000000000000000000000000000000fff0007f00000000000000000000000000000000000000000000000000000000f7fffffffffff000000000000000000000000000000000000000000000000000f78f9f18d07fb00000000000000000000000000000000000000000000000000036819900c0078000000000000000000000000000000000000000000000000000c77e7e870f777
  | 2, 15 => 0x3801e01f00780000000000000000000000000000000000000000000000000000fffffffffff80000000000000000000000000000000000000000000000000000fffc607fff70000000000000000000000000000000000000000000000000000036019818c07f8000000000000000000000000000000000000000000000000000f87fe6870f777000000000000000000000000000000000000000000000000000f7800078f0000000000000000000000000000000000000000000000000000000fe8fe07fd3f80000000000000000000000000000000000000000000000000000fff0187ffc078
  | 3, 0 => 0xffffff800307400000000000000000000000000000000000000000000000000036fdff870f7770000000000000000000000000000000000000000000000000000000007f03f80000000000000000000000000000000000000000000000000000f7819978f07fb000000000000000000000000000000000000000000000000000ffffff80c00780000000000000000000000000000000000000000000000000003081811810783000000000000000000000000000000000000000000000000000fe8ff97f03f80000000000000000000000000000000000000000000000000000fffc067fff074
  | 3, 1 => 0xffffff9fdf7ff000000000000000000000000000000000000000000000000000ffffff8000773000000000000000000000000000000000000000000000000000ff0fe07fe3f80000000000000000000000000000000000000000000000000000ff7ffeffeffff000000000000000000000000000000000000000000000000000007060870c70300000000000000000000000000000000000000000000000000000000018d07fb000000000000000000000000000000000000000000000000000ffffe6ffffff7000000000000000000000000000000000000000000000000000feffffffdffff
  | 3, 2 => 0xf70f9e78e3ffc000000000000000000000000000000000000000000000000000368d9f18d37ff000000000000000000000000000000000000000000000000000ff0ffe7f03f80000000000000000000000000000000000000000000000000000fffffffffc7fb000000000000000000000000000000000000000000000000000f80fe67f03ff4000000000000000000000000000000000000000000000000000ffffffffff777000000000000000000000000000000000000000000000000000f78f9f60e387c00000000000000000000000000000000000000000000000000038f0001f1c000
  | 3, 3 => 0xfffffff8f3fff000000000000000000000000000000000000000000000000000ffffffff0fff700000000000000000000000000000000000000000000000000038f1e18000000000000000000000000000000000000000000000000000000000ffffff8703700000000000000000000000000000000000000000000000000000ffffe07ffc000000000000000000000000000000000000000000000000000000f80fe07f00000000000000000000000000000000000000000000000000000000f68f9978d3ffb000000000000000000000000000000000000000000000000000ffffffffe3ffc
  | 3, 4 => 0xffffffff00000000000000000000000000000000000000000000000000000000fffe1e7ffc000000000000000000000000000000000000000000000000000000ffffffffd3ffb000000000000000000000000000000000000000000000000000ffff9f7ffffff000000000000000000000000000000000000000000000000000fffdffffff7ff00000000000000000000000000000000000000000000000000036801818d0078000000000000000000000000000000000000000000000000000ffffffffff87c000000000000000000000000000000000000000000000000000fffffe7fffffc
  | 3, 5 => 0xf78e1e78f387c0000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000f00f807803f80000000000000000000000000000000000000000000000000000fffff97fffffb000000000000000000000000000000000000000000000000000f80fe0070370000000000000000000000000000000000000000000000000000000000060e387c000000000000000000000000000000000000000000000000000fe80007fd0000000000000000000000000000000000000000000000000000000fe0ff87fc3ff8
  | 3, 6 => 0x3000001800000000000000000000000000000000000000000000000000000000f80c607f037000000000000000000000000000000000000000000000000000003681990000773
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff6ffe7febffc000000000000000000000000000000000000000000000000000fffffff683dda0000000000000000000000000000000000000000000000000005bf8442f7e225000000000000000000000000000000000000000000000000000fc4ff07683d98000000000000000000000000000000000000000000000000000fc4ff05d81f98000000000000000000000000000000000000000000000000000e72f1e72eb9fc000000000000000000000000000000000000000000000000000b697bbd9d5ffb0000000000000000000000000000000000000000000000000005bfcefaf7e667
  | 0, 1 => 0x3b00f807c067000000000000000000000000000000000000000000000000000ffffffddd5ffb0000000000000000000000000000000000000000000000000005bfcefaf7e667000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000e72f1e72eb9fc0000000000000000000000000000000000000000000000000005bfcef8400442
  | 0, 2 => 0xfc4ff07683d98000000000000000000000000000000000000000000000000000fffcef8400442000000000000000000000000000000000000000000000000000b6900059d4221000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000ae475a54c19f80000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000a403107bffbbd00000000000000000000000000000000000000000000000000018d0e18d14603
  | 0, 3 => 0xfffcef8400442000000000000000000000000000000000000000000000000000496844262a0040000000000000000000000000000000000000000000000000005bfcefa66a466000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000f7bf1e7bffbfd000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000001290000954221
  | 0, 4 => 0xe72f1e72eb9fc0000000000000000000000000000000000000000000000000001294ab8955773000000000000000000000000000000000000000000000000000e72f1e72eb9fc0000000000000000000000000000000000000000000000000005bfcef8400442000000000000000000000000000000000000000000000000000fc484bff82242000000000000000000000000000000000000000000000000000e72f1e72eb9fc000000000000000000000000000000000000000000000000000fff8442f7e225000000000000000000000000000000000000000000000000000fffcef8400442
  | 0, 5 => 0xfffcef8400442000000000000000000000000000000000000000000000000000e40f1072839980000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000a407bbd081dda000000000000000000000000000000000000000000000000000b527b459a9f9c000000000000000000000000000000000000000000000000000fedff07fd7fb90000000000000000000000000000000000000000000000000000003107bffbbd000000000000000000000000000000000000000000000000000fff8447ffe225
  | 0, 6 => 0xfff8447ffe225000000000000000000000000000000000000000000000000000584ce02f03710000000000000000000000000000000000000000000000000000f7bfbffbfffff000000000000000000000000000000000000000000000000000496fffa62bdde000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000432c0e226b174000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000e72f1e0914241
  | 0, 7 => 0xffffffddd5ffb000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000fff84476ea024000000000000000000000000000000000000000000000000000fff8440400000000000000000000000000000000000000000000000000000000a403105081998000000000000000000000000000000000000000000000000000a6071a50c19f800000000000000000000000000000000000000000000000000053bcafab7f777000000000000000000000000000000000000000000000000000432c0e226b174
  | 0, 8 => 0x5adcebaf577730000000000000000000000000000000000000000000000000005bfcefa603552000000000000000000000000000000000000000000000000000fffcefddd46630000000000000000000000000000000000000000000000000005bfb542f7eaad000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000f7bfbffbfffff000000000000000000000000000000000000000000000000000e72f1472eb9bc000000000000000000000000000000000000000000000000000fff8445dd4221
  | 0, 9 => 0xfff8440401998000000000000000000000000000000000000000000000000000b6900059d42210000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000fedffbffd7ffb0000000000000000000000000000000000000000000000000005bfcefaf7e667000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000b407b05981f98
  | 0, 10 => 0xe728a5f2ea4260000000000000000000000000000000000000000000000000004ad84ba6560630000000000000000000000000000000000000000000000000005bfcefd480cca000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000fc4f507f83b98000000000000000000000000000000000000000000000000000e72f1472eb9bc000000000000000000000000000000000000000000000000000fffffffffe667000000000000000000000000000000000000000000000000000fc4ff05d81f98
  | 0, 11 => 0xa7b31fd0fc8ef0000000000000000000000000000000000000000000000000001294ab8955773000000000000000000000000000000000000000000000000000fffff47ffffbd0000000000000000000000000000000000000000000000000005848402f02200000000000000000000000000000000000000000000000000000ffff5e7fffbfd000000000000000000000000000000000000000000000000000432804226a024000000000000000000000000000000000000000000000000000e49f11f29799b00000000000000000000000000000000000000000000000000003b7b4007ddbd
  | 0, 12 => 0xed6b5476aa88c000000000000000000000000000000000000000000000000000fffceff6ea466000000000000000000000000000000000000000000000000000ff6ff47febfbc0000000000000000000000000000000000000000000000000005adceb84004420000000000000000000000000000000000000000000000000000007bbd081dda000000000000000000000000000000000000000000000000000584ce02f03710000000000000000000000000000000000000000000000000000a403105081998000000000000000000000000000000000000000000000000000fc4ff0047c425
  | 0, 13 => 0xfc4f507f83b98000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000fffffff6ebdfe000000000000000000000000000000000000000000000000000ffffffddd4663000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000b697bba22a446000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000fffcef8400442
  | 0, 14 => 0x2b7f335000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000e72f1e00000400000000000000000000000000000000000000000000000000000007bb8001dda000000000000000000000000000000000000000000000000000b697bbd9d46630000000000000000000000000000000000000000000000000005bfcef8d54663000000000000000000000000000000000000000000000000000a404abd0815520000000000000000000000000000000000000000000000000005bfcef8400442
  | 0, 15 => 0xe7280472ea024000000000000000000000000000000000000000000000000000fffff47ffffbd000000000000000000000000000000000000000000000000000fc48407f82200000000000000000000000000000000000000000000000000000a403105080888000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000ffffffd480cca000000000000000000000000000000000000000000000000000fffffffffffff
  | 1, 0 => 0xffffffd480cca000000000000000000000000000000000000000000000000000fffffff683dda00000000000000000000000000000000000000000000000000003b00f8068066000000000000000000000000000000000000000000000000000fff8442f7e225000000000000000000000000000000000000000000000000000ffffff84004420000000000000000000000000000000000000000000000000000000007bffbbd000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000fffb547ffeaad
  | 1, 1 => 0xfffff47ffffbd000000000000000000000000000000000000000000000000000e7bf1ff2ff9ff00000000000000000000000000000000000000000000000000003200e006806400000000000000000000000000000000000000000000000000003b00f807c0670000000000000000000000000000000000000000000000000005bfcefa66b576000000000000000000000000000000000000000000000000000f7bfbffbfffff0000000000000000000000000000000000000000000000000004bf84fa67e067000000000000000000000000000000000000000000000000000fffffffffffff
  | 1, 2 => 0xfc4ff07f83f980000000000000000000000000000000000000000000000000005bffffaf7ffff000000000000000000000000000000000000000000000000000fffcefffff7770000000000000000000000000000000000000000000000000000003100000888000000000000000000000000000000000000000000000000000fffffffffe6670000000000000000000000000000000000000000000000000000000007bd7bb9000000000000000000000000000000000000000000000000000ffffffff83fda000000000000000000000000000000000000000000000000000fffb547ffeaad
  | 1, 3 => 0xa403105080888000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000fedffbffd7ffb000000000000000000000000000000000000000000000000000fedffbddd5ffb000000000000000000000000000000000000000000000000000b697bb8000442000000000000000000000000000000000000000000000000000fc4ff05481d98000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000004ab8001552
  | 1, 4 => 0xff6f5e7febbfc0000000000000000000000000000000000000000000000000000007bb8001dda000000000000000000000000000000000000000000000000000ffffffa62a446000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000a403100000000000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000fffffff6ea4660000000000000000000000000000000000000000000000000000000007bffbbd
  | 1, 5 => 0x496844262a004000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000ffffffaf7e6670000000000000000000000000000000000000000000000000000007bb8001dda000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000fedffb8400442000000000000000000000000000000000000000000000000000fc4ff1ff83f9a000000000000000000000000000000000000000000000000000fcdff1ff97f9b
  | 1, 6 => 0x5bfc4e2f7f3750000000000000000000000000000000000000000000000000005bfcef84004420000000000000000000000000000000000000000000000000000007bb8001dda000000000000000000000000000000000000000000000000000a403105080888000000000000000000000000000000000000000000000000000fffceffffe6670000000000000000000000000000000000000000000000000005bfcef8d55773000000000000000000000000000000000000000000000000000ffffffaf7f777000000000000000000000000000000000000000000000000000b697bb8001dda
  | 1, 7 => 0xffffff8400442000000000000000000000000000000000000000000000000000496844262a0040000000000000000000000000000000000000000000000000005b6cee2f6b774000000000000000000000000000000000000000000000000000a400005080000000000000000000000000000000000000000000000000000000fc4ff07f83f980000000000000000000000000000000000000000000000000000007bb8001552000000000000000000000000000000000000000000000000000fc4ff00400400000000000000000000000000000000000000000000000000000ffffffff83fda
  | 1, 8 => 0x5bfcefaf7f77700000000000000000000000000000000000000000000000000003b00f807c0670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffff6ebdfe000000000000000000000000000000000000000000000000000ffffff8400442000000000000000000000000000000000000000000000000000ffffff847c46700000000000000000000000000000000000000000000000000003b00f8000042000000000000000000000000000000000000000000000000000fff8447ffe225
  | 1, 9 => 0xfffcefffff777000000000000000000000000000000000000000000000000000e72f1e72eb9fc000000000000000000000000000000000000000000000000000a403105080888000000000000000000000000000000000000000000000000000ffffff8401dda0000000000000000000000000000000000000000000000000000007bb80004420000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000ffffff847c467000000000000000000000000000000000000000000000000000ffffffddd5ffb
  | 1, 10 => 0x5bfcefaf7f777000000000000000000000000000000000000000000000000000fedffbffd7ffb000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000ff6ffe7febffc000000000000000000000000000000000000000000000000000e72f1e72eb9fc000000000000000000000000000000000000000000000000000ed6b5476aa88c0000000000000000000000000000000000000000000000000000007bb8001dda
  | 1, 11 => 0x18d0e00d14601000000000000000000000000000000000000000000000000000ffff5e7fffbfd000000000000000000000000000000000000000000000000000e7bf1ff2ff9ff000000000000000000000000000000000000000000000000000000000007c02500000000000000000000000000000000000000000000000000000000b80000420000000000000000000000000000000000000000000000000000007bb8001dda0000000000000000000000000000000000000000000000000000840400400000000000000000000000000000000000000000000000000000000fc4f507683998
  | 1, 12 => 0xffffff8d54663000000000000000000000000000000000000000000000000000e72f1e72eb9fc000000000000000000000000000000000000000000000000000fffcefffff777000000000000000000000000000000000000000000000000000b7b7bfd9fdfff00000000000000000000000000000000000000000000000000002900b80540630000000000000000000000000000000000000000000000000000000000001998000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000fffcefffff777
  | 1, 13 => 0xffffffa66a466000000000000000000000000000000000000000000000000000ffffff8428446000000000000000000000000000000000000000000000000000fc4ffbff83fda0000000000000000000000000000000000000000000000000000007b00001d980000000000000000000000000000000000000000000000000000000000914201000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000ffffffdd81fda00000000000000000000000000000000000000000000000000003b00f897c267
  | 1, 14 => 0xfffffffffe6670000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000fc4ff07f83f980000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000ffffff84004420000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000fc4ff07f83f98
  | 1, 15 => 0x7bb8001dda000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000496844262a004000000000000000000000000000000000000000000000000000b697bbd981fda0000000000000000000000000000000000000000000000000005bf8442f7e225000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005bfcefaf7ffff000000000000000000000000000000000000000000000000000ffffffd480442
  | 2, 0 => 0xa18000402000000000000000000000000000000000000000000000000000ffff547fffbbd000000000000000000000000000000000000000000000000000fff8447ffeaad000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000496844262a004000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000b697bbd9d5ffb
  | 2, 1 => 0x1998000000000000000000000000000000000000000000000000000a7b31fd0fc8ef000000000000000000000000000000000000000000000000000fc4ff07f83f9800000000000000000000000000000000000000000000000000018d0e18d146030000000000000000000000000000000000000000000000000005bffff8400442000000000000000000000000000000000000000000000000000fc4ff05d81f980000000000000000000000000000000000000000000000000000090018014003000000000000000000000000000000000000000000000000000fc4ffb8400442
  | 2, 2 => 0x7bff335000000000000000000000000000000000000000000000000000000000097c22500000000000000000000000000000000000000000000000000003b7bf807ddff000000000000000000000000000000000000000000000000000ffffffdd80642000000000000000000000000000000000000000000000000000e52f1472ab99c0000000000000000000000000000000000000000000000000000007bb8001dda000000000000000000000000000000000000000000000000000ffffff8400cca00000000000000000000000000000000000000000000000000003b00f807c067
  | 2, 3 => 0x484840260200000000000000000000000000000000000000000000000000000003b00f807c067000000000000000000000000000000000000000000000000000fd6ff47fabf9c000000000000000000000000000000000000000000000000000fff84ffffe26700000000000000000000000000000000000000000000000000003b004007c025000000000000000000000000000000000000000000000000000fc4ff07fabf9c0000000000000000000000000000000000000000000000000005bf8442f7e22500000000000000000000000000000000000000000000000000003b00f807c067
  | 2, 4 => 0x5080888000000000000000000000000000000000000000000000000000ff6ffe76ebdfc00000000000000000000000000000000000000000000000000003b0af807c467000000000000000000000000000000000000000000000000000b694abd9d57730000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000ec4f507683998000000000000000000000000000000000000000000000000000fffcefaf7f777000000000000000000000000000000000000000000000000000fd6ff47fabf9c
  | 2, 5 => 0xfc4ff07f83f98000000000000000000000000000000000000000000000000000a403105080888000000000000000000000000000000000000000000000000000ffffffd480cca000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000fc4ff07f83f980000000000000000000000000000000000000000000000000005bfcefaf037520000000000000000000000000000000000000000000000000005bfce42f7f735000000000000000000000000000000000000000000000000000b697bbd9d5ffb
  | 2, 6 => 0xfedffbffd7ffb000000000000000000000000000000000000000000000000000fff8442f7e22500000000000000000000000000000000000000000000000000003b00fa27e067000000000000000000000000000000000000000000000000000a403105080888000000000000000000000000000000000000000000000000000e72fbff2ebdfe00000000000000000000000000000000000000000000000000000071a00019d8000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000ffffffaf7e667
  | 2, 7 => 0xff68447fea224000000000000000000000000000000000000000000000000000fff8447ffe22500000000000000000000000000000000000000000000000000003b00f807c067000000000000000000000000000000000000000000000000000fff8447ffe22500000000000000000000000000000000000000000000000000003b00e007c065000000000000000000000000000000000000000000000000000fc4f507f83b98000000000000000000000000000000000000000000000000000fffb547ffeaad000000000000000000000000000000000000000000000000000ffffff8400442
  | 2, 8 => 0x5bf8440400000000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000496844262a004000000000000000000000000000000000000000000000000000fffcefffff777000000000000000000000000000000000000000000000000000fffb547ffe225000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000fff8447ffe2250000000000000000000000000000000000000000000000000005bfcefaf7f777
  | 2, 9 => 0xfc4ff07f97f990000000000000000000000000000000000000000000000000000120040028004000000000000000000000000000000000000000000000000000fff8447ffe225000000000000000000000000000000000000000000000000000b697bbd9d5ffb0000000000000000000000000000000000000000000000000000000000915b99000000000000000000000000000000000000000000000000000fff8447ffe2250000000000000000000000000000000000000000000000000000000007bffbbd000000000000000000000000000000000000000000000000000b697bbd9d5ffb
  | 2, 10 => 0x3b00f807c067000000000000000000000000000000000000000000000000000fc4ff07f83f98000000000000000000000000000000000000000000000000000496fffa62bdde000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000003b00f8054063000000000000000000000000000000000000000000000000000ef6f5e76eb9fc000000000000000000000000000000000000000000000000000412804222a004
  | 2, 11 => 0xfff8442f7e225000000000000000000000000000000000000000000000000000496844262a00400000000000000000000000000000000000000000000000000018d0e18d14603000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000000000222b99c000000000000000000000000000000000000000000000000000ffffffd480cca000000000000000000000000000000000000000000000000000fffb547ffeaad0000000000000000000000000000000000000000000000000000000000000000
  | 2, 12 => 0xffffffa62a44600000000000000000000000000000000000000000000000000049684404000000000000000000000000000000000000000000000000000000000000007bffbbd0000000000000000000000000000000000000000000000000005bfcefaf7f777000000000000000000000000000000000000000000000000000b697bbd9d5ffb000000000000000000000000000000000000000000000000000e72f1ff2eb9fe000000000000000000000000000000000000000000000000000e72f1e72eb9fc
  | 2, 13 => 0xfffffffffffff000000000000000000000000000000000000000000000000000ffff5e76eb9fc000000000000000000000000000000000000000000000000000b697b059d5fb900000000000000000000000000000000000000000000000000018d0e18d146030000000000000000000000000000000000000000000000000000000007bffbbd000000000000000000000000000000000000000000000000000a4031050800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222a004
  | 2, 14 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fffff47f83f980000000000000000000000000000000000000000000000000000000007bfe225000000000000000000000000000000000000000000000000000fff8447f82200000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000f7bfbfd9d5ffb000000000000000000000000000000000000000000000000000b697bbd0c1dfa000000000000000000000000000000000000000000000000000ffffffaf7f777
  | 2, 15 => 0x1840e00d00600000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffce47fff735000000000000000000000000000000000000000000000000000b607ba59c1ff8000000000000000000000000000000000000000000000000000ffffffaf7f777000000000000000000000000000000000000000000000000000f7b8047bfe225000000000000000000000000000000000000000000000000000fedff07fd7fb9000000000000000000000000000000000000000000000000000ffff5e7fffbfd
  | 3, 0 => 0xffffffa66b576000000000000000000000000000000000000000000000000000ffffffaf7f7770000000000000000000000000000000000000000000000000000000007b83b98000000000000000000000000000000000000000000000000000f7bfbffbfffff000000000000000000000000000000000000000000000000000ffffffd4c1dfa0000000000000000000000000000000000000000000000000001090a18914603000000000000000000000000000000000000000000000000000fedffbff83fda000000000000000000000000000000000000000000000000000fffc4e7fff375
  | 3, 1 => 0xfffffffffffff000000000000000000000000000000000000000000000000000ffffff8d55773000000000000000000000000000000000000000000000000000ff6ff47febfbc000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000018d0e18d1460300000000000000000000000000000000000000000000000000000000059d5bb9000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff
  | 3, 2 => 0xf72fbe7bebffc000000000000000000000000000000000000000000000000000f7bfbffbfffff000000000000000000000000000000000000000000000000000ff6ffe7f83fd8000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ff6ffe7febffc000000000000000000000000000000000000000000000000000ffffffffff777000000000000000000000000000000000000000000000000000f7bfbff2ebdfe00000000000000000000000000000000000000000000000000018d0400d14201
  | 3, 3 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000018d0e18400402000000000000000000000000000000000000000000000000000ffffffaf03752000000000000000000000000000000000000000000000000000fffff47ffe625000000000000000000000000000000000000000000000000000fc4ff07f82600000000000000000000000000000000000000000000000000000f69fbbfbd7ffb000000000000000000000000000000000000000000000000000ffffffffebffe
  | 3, 4 => 0xffffffff82642000000000000000000000000000000000000000000000000000ffff5e7ffe265000000000000000000000000000000000000000000000000000ffffffffd7ffb000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b6971a59d5bf9000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffe7fffffd
  | 3, 5 => 0xf7bf1e7bffbfd0000000000000000000000000000000000000000000000000001004a00901710000000000000000000000000000000000000000000000000000f40fb07b83f98000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fc4ff02f0371000000000000000000000000000000000000000000000000000000000072eb9bc000000000000000000000000000000000000000000000000000fed8407fd6221000000000000000000000000000000000000000000000000000fe4ffa7fc3ff8
  | 3, 6 => 0xb400005980200000000000000000000000000000000000000000000000000000fc4ce07f83710000000000000000000000000000000000000000000000000000b697bb8955773
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 435 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 435 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 435 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 435 then wireAt i else 0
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
  | 5 => 19
  | 6 => 156
  | 7 => 124
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe69ded7dd02316fecc4990c4c7979c0bc6a20bd2bb163816a36303776c4d5557679f7a3364d3abf15efff9315d3cd68d56ed5c575371bf3c4c1a128f3a4163b03474af251f6e31711e97c32f
  | 6, 0 => 0x6cd3af3b6c33a23169904ec96781ad78664f68736602341965b5aefd64f83f645ff2ebbb5f734c1e5cfc81f05bc4aaa55a85e4375a2cc3f459cbf0e056d8587355a8a4e4550e493254306802540d75f75391b86c533ce857500ea8604ecd1a174bd0eb074b8302974add3fb549ee7a4946c1b2c8460c542042a5c7513fa021c53f313b6537e0d956371fff3135e29a0f332ee49d32dfd22e2baf016a2a4abc0b28e9a9222608ac4423a8da9420f0ba561fbbaa661db48e521b30be7f184d71d417802805167b58e81658ec5615459a96146dd678145b541c0f39231c0c5be1980c12d1f90924f53906b6b95906a5dad805ecc2ee0330b35301766d8100f8abef
  | 6, 1 => 0xdbe1a6e5d7fb8f7bd6a61754d66d61e3d43a869fcfd29977cd4d4423ca9741c3c8b74ff0c6fa342cc4374b3ac3248b03c1bcbd40c060a091bff60233bf0907cebe81d49cbcd4bababc2067d6bbf07120bb3f33fab9695cedb9653685b95247afb7b15b21b5b4c94fb187c3e5b0b62913afecda51af81c9c5ad209d4facd99b96ab94a992aa4ba25ea8cc5a0fa70aed3fa3c1e73da39ac3629ed6293194759ec39347c9399291bd31902d5b0c8e6a85208a7a9a9d8a2f0bc185eb68b78430e6bc82f7a9aa8284318980f382ad807590387e41b25a79e2078079a9ddf479200ff078b944807834c395772d50a8764d3db5736c3eab6ff442ca6ff14a9a6fa45861
  | 6, 2 => 0xffe602bdffdd78bdfeff5658fd93ab53fd76da79f9a8b337f9963cc4f5ece40cf56a71faf49b75c0f49b6d07f30425ecef8bcdfbee12c54ded41d198ed36436aec6f887bec0423fcebed4b1aebb11d6be9bd95f2e6527f1ce64c55b1e4db98e8e458c67ce1ccf1efde3480bcdcc9e4ee
  | 7, 0 => 0x8726336284d2c175842625b583199136804dee4d7a5ac63378ba6f2e7547f2db6f1f7e7a6bee9c076a801d69694152886724e6de6640f86d64f109005fecffb25eec2d245bcd8fcd5ab5abb159bf3e13563d6c9d560409b255e7a0d654bb116252e2f8d7526f455b52652dd550d632f74e31041e4cfebf194c6505a34b8b4c2a479295b946f3f1d646d9577145d1eda144efaef64433319840fd5c893f1911403d084ce73c05e1c63bbd9fd83b9517d9313507a62cbbaac6292e66d92563fe1925029ba323bebf212232fccd1c91f0b51a28899f19e4b4771983ef5b1957081117c2485d122bc8a90f52f7e706c8af8105a02dba0346c6ec028b04db0122554d
  | 7, 1 => 0xfee14d72fe971ab2fe64aba8fba0a51cfaa3a2ccf7e1aeb9f542c7dcf071128bf05ab396eee8ad45ec58a0dbe8f3ed30e7baf5ffe7311744e45de151e3412cc1e1edd638df1b03fdde7c5035dccedae9dc851221dc5b1b28db4ac3addb27b5cbda5e734ed916e5cfd7c3a15ed2b37aa2ca94fea2c87c4895c8357a45c708d5a6c68acfd0c5ca4838c3101f35c09467eac08ae272c088584abfb0bb14b7aa7e56b6e02c80b19e29acafe37ca7af99e6ccac584a90aa7319c3a86c13e6a837e8f9a6bea662a5937c4ea5312b42a0e187959dd97e959c0a3ca097941ecf94ffe11f9437159c8ff96af68a713de38863d05b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100100000000001010000000001001000000000100100000000010010000000001001000000000100100000000010010000000001001000000000100100000000010010000000000101000000000100100000000010010000000001001000000000100100000000010010000000001001000000000100100
  | 6, 0 => 0x10000000000000000000000000000000001001000000000000000000000000000000000000000010000000000000000000001010000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000
  | 6, 1 => 0x10000000100100000000000000100000001001000000000100100000000000000000000001001000000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000010010000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000000000000000000000000010010000000000000010000000000001
  | 6, 2 => 0x1000000000000100000000000000000000100100000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000000010000000100100000000010010000000000000000000000000001000000000000100000000000000000000100100000000000000100000000000010000000000000000000000000000000000000010000000000000
  | 6, 3 => 0x10000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000001001000000000000001000000000000100000000000000000000100100000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000
  | 6, 4 => 0x1000000000000000000000000000000000000000000000000000100000000000000000000000000000000010010000000000000010000000000000000000000000000000000000000000000000001000000000000000000001001000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000010010000000000000000000000000000
  | 7, 0 => 0x1000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001
  | 7, 1 => 0x10000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
  | 7, 2 => 0x100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001
  | 7, 3 => 0x1000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 138 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 138 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 836 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 836 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 691 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 691 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16908985291307008000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75859__k10_aux

theorem PEqualNP.Outside.V_meta_75859__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908985291307008000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908985291307008000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75859__k10_aux.upper, PEqualNP.Outside.V_meta_75859__k10_aux.lower⟩
