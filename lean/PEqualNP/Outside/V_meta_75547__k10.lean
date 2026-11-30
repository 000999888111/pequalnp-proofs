import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75547__k10_aux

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
def goal_31 : Nat := 0xea88c888ea88c888ea88c888ea88c888ea88c888ea88c888ea88c888ea88c888
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8a8a888888888e8e8a8a888888888e8e8a8a888888888e8e8a8a888888888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8a8e8a8c888c888e8a8e8a8c888c888e8a8e8a8c888c888e8a8e8a8c888c888
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeae8e8a8ea88c888eae8e8a8ea88c888eae8e8a8ea88c888eae8e8a8ea88c888
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (6, 7), (6, 14), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 19), (17, 25), (18, 19), (21, 23), (21, 29), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 6, 6, 9, 9, 10, 10, 12, 13, 13, 17, 17, 18, 21, 21, 22, 22, 24, 26, 26, 28, 28]
def r2sG : List Nat := [3, 3, 7, 7, 14, 11, 25, 11, 14, 14, 15, 29, 19, 25, 19, 23, 29, 23, 30, 25, 27, 30, 29, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [24245561789955, 28677866652441, 24245444346638]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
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
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000c78e1c000000000000000000000000000000000000000000000000000000000036419a000000000000000000000000000000000000000000000000000000000001bc65
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8400000000000000000000000000000000000000000000000000000000000fd2ff00000000000000000000000000000000000000000000000000000000000e78f1c0000000000000000000000000000000000000000000000000000000000b6d7bf00000000000000000000000000000000000000000000000000000000005bfcef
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (22, 54), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 17, 18, 21, 21, 22, 22, 33, 33, 34, 36, 38, 38, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [3, 3, 7, 37, 7, 19, 19, 23, 53, 23, 54, 35, 37, 35, 37, 39, 54, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [24280326087939, 41872008807205]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe1109710
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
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
  | 0, 0 => 0x7ff800000000000000000000000000000000000000000000000000000000000061c79c00000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061c000000000000000000000000000000000000000000000000000000000000019a65200000000000000000000000000000000000000000000000000000000000619ad
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffd08000000000000000000000000000000000000000000000000000000000075d79c00000000000000000000000000000000000000000000000000000000007f07e0000000000000000000000000000000000000000000000000000000000075d50800000000000000000000000000000000000000000000000000000000005baef700000000000000000000000000000000000000000000000000000000002efbff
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

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 14), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 25), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 10, 12, 13, 13, 13, 17, 17, 18, 21, 21, 21, 22, 22, 22, 24, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [3, 3, 7, 37, 7, 14, 11, 25, 11, 14, 14, 15, 29, 45, 19, 25, 19, 23, 29, 53, 23, 30, 54, 25, 27, 30, 29, 30, 35, 37, 35, 37, 39, 46, 54, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45330093903363, 23146219834905, 14551721837349, 28682617431310, 42039359636278, 14543400346905, 24447308072718, 24447174381110, 23348082183705, 14543449555726, 45338649497125, 24280326087939, 41876151671094, 54125547882265, 14543767539211, 41837630395150, 6653912946947]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 75
  | 6 => 605
  | 7 => 590
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2a01f55
  | 5, 0 => 0xd2aca144d0d2746bcda9a18ccd55bc56cd2f0d72cba49ca0cb073395ca77ae4cc9c56f38c8373744c62054c7c4721e2bc3e8cb37c2f2f18fc229342bbd5a12cdba346190b79dbc8cb604b11ab434601dab23472da3d32317a2ff1743a002bcf99f86b0f49bfbe40f9bc7570799bd0b2a95de1d13954ea56191c655dd8f4176b68d18dfb1898d221b877a8ed48613ed5b8318ee2a7f75873170913f406b88b7446a0153b26910729159df37c5591714a3543736a35387c43c457a8313435afbd940cfc13e377c4b013420ed10240dc12d2187b16c202215df1a077bf2159170b014f3bade0de502330d213aee0ca3b5de0aed73e0099ae3f202c31dfc01e740e7
  | 5, 1 => 0xf9932ca3f71c1030f0e1ac22e5fc05cee5de9730e22d262ade56981fdd1a5b1cdc579d0bd899566dd73887ab
  | 6, 0 => 0x1ae554351ae508631a81704b19f58fc018a1f77718917f9418622273185ae16017fb63731783d36c176c3e871765f31f170095b516e53d67167b58e8151b48d3149a449b146dd67813ffc75f13e889c51305faff12e6d7151182c6e910fafe6d10ee9665108dfb00107ac0640f39231c0efc98350eccb7400ea563de0e615dc80da2053a0d7a66490c76b2fc0a5a9dcf0a3edfed0a077844097f425508eb11d108e5298e08c07176082a1dbb0816162107fe25ca071ebcc607183318070b6e2706e4120e06b6b95905eca6a30573298d0567fa510524aa2c03fe10b503e8417902d338cd02ba592d027b432e023e59480084b00c0012918d0010041b000f0637
  | 6, 1 => 0x37ad689436e641553582312935389f9734e1be4134bd92e334b9efcf3459aef93456a4b4340c055d33f5467333bf6f82333c765832998b1f329818b0325683a632008a2930c2e3c53007fae52f364e4c2e631e682e43076c2d7eac952d6ecb4f2d02a99b2cfd4cb22c5e54df2baf016a2b8ad274298caa2529767d2f29676491282d84df27bf8f032791efa12620b9262608ac44254f9c34241a1c8a23ed20eb23a8da9422cb4d0d228ee92222725c4621f40ce021d6d258212acd6b21203ea320476526203f2ac82014b8842000c6c11f8294af1ec054711ea9381d1de8e6291d815c911cb356241c5406471ba8fd461b8989a61b7a5ef31af080381aed5d0e
  | 6, 2 => 0x54f6b5bf54aaacd3549d984f542533df53c061ca53b9ba09514d96cf50fcb6f25051ca7b4f8a3cb44f5a6fd74ecd1a174e7421054e2ee3624dcd39b04d8edfa44ce69ba94b3060ba4b0cf1054a94ba174a81d6d9499b5245494735504926b510484290cf47fe60ff47a969a647989971475821f24693772e466a846245eb319d45d63c9844e31715448e9c83448677754421a80f43cfd02243bdc42543a5743a433fa33f421efd334197cdb141814761417ae7e740cfc13e404969473fa021c53ec0ecb33e51fe3b3cc117773c9b41913c5d338d3bcc4b8e3bb15ba63a728eb63a34dc6539a6d15b395f96ae394fcac639368b373899aedb38650d4237bf889d
  | 6, 3 => 0x6ee8d5556ebef2bf6df384186da41e236d5d4dc16d40830a6d19a2926cf1b3e06c55d0e46b2ac9b66a145e3369627b62689eda766821124f671865686700302366fae65966e4cb6d66cad823667b89e2661ba8b4661766a565b4e9b4658913c66539ae4664ef0a7e6412729763b6134d632c34926327452262fdd92b62d8cb5d628562b16280cd086242053b60c081b7602bb2d35fded18a5fae7b465f3c4a0f5f16df6a5f0cf0095e71f8f65e656a0e5e3446a55d915def5d8023c65d6eca4c5d03b9ec5c7a379c5bfa05395ba056165b33ec8a5a85e4375a1ac1b1592a4abf58dbfe4c58c2049758bcfd23586d653b57258dfa563267f6558acbc4557784d6
  | 6, 4 => 0x89f2d53c88fcfe5587f329e787347efa862496c985a4a1268577d88584ffe6e484fccbd1849fcae68498e7e7847b5ba0846fbb3c83e1371582e41c91827c97cb827719248232a1da819b4b088103242c80f5fc9980f382ad801009e77fefa5537f7587317ee26c7b7e6b005c7da27d9b7d384bf87d1d729b7cc86c177bf891e37bdfce387baa5c767b901b097acc2fde7a98c0657a9238007a70f6017a2be2bb7a1a3cad79e9aa4579e743ee79bb57ff798360047976ef167901513c7891b1e478734632784a37a478249e1f776db15b772d50a8764d3db574391d8f72d87a3471fe05ed71a8d4f0718e49e471347e7f70802da0706fc19e6f7cb01d6ef97042
  | 6, 5 => 0xa4bc745ba406231da3e292d5a2dee76ea2b12677a296fa28a22d274ca204a732a0fdb8f19f6861d19f67cab99f6427a59efdaaf79ea165819e6e1c509e2dbe589d00bb7c9c887de89c6f54319c224ca49c029e899b5bb1f19b52b2589b3a3cb69b27740c9a00616199965362997f147c99428cac993cbbb599179fc898b5e8a797ef9c399679336095bdb7e29582637995225003942d0a499419aea4936a0d26934f2dc49309a0c392f9ae4292b50c7c923784189223dc8591d7069f9180cfe59129b39190defff58f6a7ab58f1475508ef463db8e8f081c8e26e5f78d7584e38ce6acb38c0b847c8bea21d78b34a47b8b047cde8ae435ad8a7a9db88a0a5427
  | 6, 6 => 0xc1438dfbc13d0596c0aefa8cc0a8d512c060a091bfc27170bf625b31bf169989bcf80b4bbb9554cdbb2d697cba0abab5b9a1b450b853a286b7d054ceb7beecdcb75e26bbb749d50ab6c22164b6187b80b5ed3c51b56049b5b533f09fb4081b57b369e4f5b3667e10b2a179deb2a00218b28d777ab13c9edfb0b75f6cb068d3c5b0499080afedb434af5aa227aecae8e0aeb1faadae7a07f8ade90eb5ad2c0b55ac637b96ac207a85ac0d8531abe61769ab7045a5ab6b67d5ab42051eab3a3f82aaf860f8aa9e82cdaa4ba25ea9d0c5fca9a8a6c1a99d8786a8fc3611a8cc5a0fa8255610a76b4f4da7454648a6e386d1a6768364a5c26085a505814da4e81d8b
  | 6, 7 => 0xdd580b4fdcadea1cdc530cc6dc240b61dbc78eb0dba5c180d96a2915d83c1955d83420ded8078597d7bf8d9ad6d828a2d66e3168d666a11bd59f3171d51552b6d43a869fd3ca8f6fd2b65212d29d8d76d290422dd24b31b6d23889ebd222218ed1c4f305d1a51e2fd1256833d1085540d0473762d02ede41d000bef7cf6ae6fbce604b23cde714bccdb5173bcd4223a3cd029b64cc90497ccaf6f347cad7f953ca011952c9e6e84dc9ac6cdec949a14ac8bf4a13c8897092c85246a6c84bbe41c80f6476c803b5f7c7e9128dc75cace6c73a349dc7230208c5e610b9c576664ec4f09b0fc406c3f6c3cecc72c3a85e1ec3248b03c2d474bfc23ae89fc1fd94be
  | 6, 8 => 0xf7f56088f794c018f760f6a9f6b5bc52f6af865bf62b4b74f615496af6045146f6019973f5ece40cf524d273f4fbad49f4dab931f421cbc3f3ea6d26f38a0ecff35752b0f2ab5983f1dfc445f115b5b9f0ffaaaeefa703a7ef83d443ef12d323ef0690bfeec8be8beeb6c0aeed9afd1ced354b82ed23d1e5ecf662d8ec7b5624ec5ed828ec41d777ec2e8c2bec17723aebed4b1aeb9e1ad9eb34bbdaeb1a9bc8ea5f97caea0d4859e9c4d5cfe8434d79e7b6c98ee6bd54c5e54da7b3e542f83be53c6fd6e3e26edde2923d9de271cd96e23c15bbe1c1513be0b0c46fe0a810e3e0a41ba4df9bd708df4068ffdeb9fbbcdea4ce9ede3eef08ddbc8b86dd71a4da
  | 6, 9 => 0xff99db15ff6a265dff3a2dc7ff2ee50eff0d80a2fe6faf54fe6c20c9fdf4a2a0fdaefc54fd93ab53fd90beb6fd6000eefd03f230fca0da56fc02cecffba0428cfafd6680fad792e2fad3ffe0facfb439fac0f34cfa9321d7fa8559f5f9e348d9f99e9bb1f9997546f9669f98f95590f2f914bcf6
  | 7, 0 => 0x18bc18ae18b98c20189246be1862227317c2485d1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147be17a14445611141f8fdd140ddc3213ec0a3313b478a2134220d911f546a611c9fc59108cbea2107ac064106602d20ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d7a66490d359d660d31a8270c11c00d0b8bbf6b0b5d6d290a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806e4120e06d33f7406c8af810626d891058c8cb80544cdf60499b2c1046cf47e0451cc9a02fbbdeb02f5fddb02cb099502c7e1c601dd076b01c0cf2f0185e19d00f26ece007bfa2a002f4827
  | 7, 1 => 0x34d1c21a34bd92e333ac4949333c7658325683a631c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941483092a0e22ff00c9c2ee5f83b2e7627092d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482ad82ba32ad2a9b42aa95048292e66d928f2496d28a5bcb426f479f926c74c0626b609292572009524f1d90e242a74e0241a19e722f2b39022d42c94225227cd2232fccd21f40ce0216845b4213fea0120bd10b42039fdd71f601c511eb180c41d0c61251c7f660e1c1160c61c02e4e51b9b06e31b96e8611ae554351a93f4c61a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b4
  | 7, 2 => 0x4d2885244cd3f7294cccf8674cae6cf64ca3de694c8d80f44c50a0f34c1021324b36c4a04b0d465449d837ae49c137dd48bfad1f48be36e948a30f4847c09368479da6ee477294e6470ecdb246f3f1d646e757da46cd9c5045d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff643cfd02242a809fe417604ab409f8ab4408d44063fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d084ce73cc117773ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a2919be3913ae5c3889bf72386dc67538495668376a4f693661bf2535db239335958136358f846f35895b04356e0b5e
  | 7, 3 => 0x6bbf6b7e6afb3f026ad542766a75398c69da458569904ec969415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6640f86d655e0be164bb1a68644d15206438425e63ff7f4763d8096f62fdd92b62a89ff7626c61f960c081b7608a602b606aaea56013f4555fecffb25faaa4325db7a25f5d3edab75d017f515b8b47325b1760205a910ab55a0f56b158bcfd2357c4634856713ef9563a3637560409b255fdc57d55a96084555e780a54bb116253e4bf65537f76e652bef5e252b2351452652dd55164663950c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54eb1e752
  | 7, 4 => 0x87263362868acfaf861a5c8185db428985b3ccb1859d96c6857f377784fccbd184d2c17584689b4d84135e9584013fe783b31a7d83490ab0824f20f6824ebd768130b34b812fe8bb8128f3f380cb920780b185228077f719804dee4d7f2d59fd7dd7bdf57db3707d7db0481d7c3a52057b901b097b7c8fb07b3302f57ac3e1087a98c0657a9238007a5ac63379fc07f6795af538794886ac78e4f5a278ba6f2e77e48d2577cbd182773a3b4c770282c076abcfae764d3db575a33707748bed82739f2b397278be2071e3fb2171cfbe3471cfa26f71a8d4f07128b497711403f870f150466f36b6b86f014b916ee55b736d7b8cdc6d5d4dc16cb455396bfb0bf9
  | 7, 5 => 0xa039bc459f57d0349ee8d9bc9e60f45a9deb9d439cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a31aaa699fd434d99d4553f9972845b9941b91698fd6fd7988b180e9839f57d97e4107297942172967edfc895feb81b956af0e495546bd094ea215094dbd1b494acc9529492ddb29437159c935864a69353153f93494f8992a935379244de839242763790dec3a290943691902d5b0c8f8b65ae8f0950aa8ef463db8ed4acb68e6a85208d8425078cac4f718c6c5e0d8c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f86088ad1ada8875e2ba878389bf
  | 7, 6 => 0xbebd2cbbbe769f18be620e8cbd15572dbc1d1430bbc46b4fbab4727aba47a138ba427f45ba2b822dba11faf3b99fd817b9653685b8db3bf4b7f96484b7794bf6b749d50ab65b2236b5e0fc76b5c668b8b4659c05b40c0b47b40748eeb401a675b275c1e6b19e29acb1838f47b0b62913b0b06ff8b03b1c5fafd73875af99e6ccaf359018ae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96aba7945fab7128a0aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba85bc329a837e8f9a7de7870a77db8c7a6bea662a64e8b36a5ef21d7a5dd0329a5d0888ea5cfa42ba4a77657a4234630a3ac4ce7a304b735a1f4e361a0c6aa12
  | 7, 7 => 0xde53bb01ddb2f137dd44ebefdcf66048dc851221db2c04c2db27b5cbdae1e332dabcacbbdab6ff36da067d68d80e38fad7c3a15ed6363344d5f72ec6d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed111535ad0bc3a17d0774f61d03a22d3cff609b7cedaf033ce16f6e3cdef810bcdef7705cd52d7cdcc3c097fcc39a4bbcbd6d1cbcbcb9f73cb78c448cad7f953c9d81675c9ad816cc9ac6cdec98e47ffc972257ac90dcec6c8357a45c82a4e78c7abb727c724aea6c66c1ee5c629c73fc5ca4838c58557c3c5825014c3753fb4c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc060a091c02871dec026c9e4bf75efa6bf42ed9b
  | 7, 8 => 0xfab21684faa3a2ccfa4e329afa359d84f99e9bb1f92dd199f8ec2452f85d4df5f8037aa5f75ba0adf687dafdf61649e1f542c7dcf46969daf3caa704f3c7c120f38a0ecff2c3d571f1dccc71f04782b3ef2e9b0fee9b0dd6ee18b783ee12c54dedacebaced98e6d4ed6973f8ece046c1ec7b5624ec663512ec58a0dbec4ae460ebed4b1aeb5f51f7eb406b8feace13c6eac36ef1eab44034ea5d0618e9e3dfc4e9a376e3e9877a69e9430aa7e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e4e004dee45de151e4386609e2760958e1f09bdde1edd638e1df1b87e183f5d5e173acfee0637ff5df1b03fddea4ce9e
  | 7, 9 => 0xffb3f673ff18459fff123350ff0a3806fee14d72febb539efdf4a2a0fd76da79fd1304b1fce97b37fc68aba3fc4e4806fbadfa39fb6d2ecf
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa5d0888ea4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000fff0f0f0ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 0, 2 => 0xc8c8c8c8c8c8c8c800000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 0, 3 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f050005000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ff0000ffff0000ff0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a
  | 0, 4 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000f0f0f0f0c000c000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000cc33cc33cc33cc33
  | 0, 5 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000f300f300f300f300000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ffff0000ff000000
  | 0, 6 => 0xff000000ff000000000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000f8f8f8f888888888000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0
  | 0, 7 => 0xf00ff00ff00ff00f0000000000000000000000000000000000000000000000000f0f0f0f3fff3fff000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000aaaaaaaa88888888
  | 0, 8 => 0x3737373737373737000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000fff00000ff000000000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000009999999999999999
  | 0, 9 => 0x6666666666666666000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cc88cc88cc88cc8800000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000f0f0f0f0c080c0800000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c
  | 0, 10 => 0xfafafafafafafafa00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000f8f8f8f80000000000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 11 => 0xffaaffaaffaaffaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ff005500ff005500000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 12 => 0xf0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 0, 13 => 0xffffffffcc00cc00000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ffff0033ffff0033
  | 0, 14 => 0xaaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffff5500ffff5500
  | 0, 15 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000f0f0f0f050505050000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000fafafafa00000000
  | 1, 0 => 0xe0e0e0e0000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ff0cff0cff0cff0c0000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555500000000
  | 1, 1 => 0xcccccccccc00cc00000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000
  | 1, 2 => 0xf000f000f000f000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffff0c0cffff0c0c0000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000ff00ffaaff00ffaa000000000000000000000000000000000000000000000000ffffcc88ffffcc88
  | 1, 3 => 0x5555000055550000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a80000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 1, 4 => 0xf0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000f0f0f0f0f00000000000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 1, 5 => 0xffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000000033ff000033ff000000000000000000000000000000000000000000000000ffff0000ffffcccc0000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f0000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 1, 6 => 0xffff1111ffff11110000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffff0000333300000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffffff03030303
  | 1, 7 => 0xff00ff33ff00ff33000000000000000000000000000000000000000000000000fcf0fcf0cc00cc00000000000000000000000000000000000000000000000000f0f0f0f0fafafafa000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffff0a0a0a0a000000000000000000000000000000000000000000000000ffffffff0c0c0c0c
  | 1, 8 => 0xfcfcfcfc000000000000000000000000000000000000000000000000ffffffff000f000f0000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ff550000ff5500000000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000ffffffff0f0f0000000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 1, 9 => 0xf3f30000f3f3000000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000f0f0f0f0808080800000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05
  | 1, 10 => 0xfffff0f0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ffffffff00000f0f00000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000f0f0f0f0fff0fff000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 1, 11 => 0xf0f0e0e0f0f0e0e00000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000077777777
  | 1, 12 => 0xff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f5f5f5f5000000000000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000ffff333300000000
  | 1, 13 => 0xff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000ffff0000ff00000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000ffff8080ffff8080
  | 1, 14 => 0xffff0505ffff050500000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00f000ff00f00000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffffffff0f000f00
  | 1, 15 => 0xfaaafaaafaaafaaa000000000000000000000000000000000000000000000000ccccc8c8ccccc8c80000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222
  | 2, 0 => 0xaaaaaaaaaa88aa880000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000cccccccccc88cc88
  | 2, 1 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c00000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000faf0faf0faf0faf0
  | 2, 2 => 0xeeeeeeee0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000777777777777777700000000000000000000000000000000000000000000000000000000fff0fff0
  | 2, 3 => 0xfefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 2, 4 => 0xffccff00ffccff0000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffaaaaffff0000
  | 2, 5 => 0xffffaa00ffffaa00000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc
  | 2, 6 => 0xeeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffffffff00
  | 2, 7 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000000000000cccccccc0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 2, 8 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | 2, 9 => 0xffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a00000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0
  | 2, 10 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffff00ffff000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00
  | 2, 11 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 2, 12 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000ffffffffffccffcc00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc
  | 2, 13 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffaaff00ffaaff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x6840181700281c1a051000140e100f87834a0d080740216506814381b0d281c32050080140e0d0800430a0d080302e1650685018000aa85018010004d40e100284800a070684022005068401e0e002834180b00801414090400400a070301408005
  | 5, 0, 1 => 0x684062300028bc0605008014200c0b80026a0d080305c005068b4180100283420250080141a2c0600400a2b08014022a5038400a0114a8a0200f0080140e0d080044ea260a03002005068404a010b283448230080141a101100400a0d0805c00215
  | 5, 0, 2 => 0x69080a010028f020050090546e0c0100400a07068400a405038347e010028342001000f940e101e80400a34060cc020051e0180a01002834280c0085940e371d80400a0d08014023a51c8400a011c281c6e051b00146a341980400a320801402005
  | 5, 0, 3 => 0x809818170028345a0c0005540e4d0293000a0d0605c004b5068404a000aa81c1a050092941a140605c00a0d081240200506850020010a81c1a1000121420250080026a0d08030004750691818010028a08a230080141a100611034a43060cc02005
  | 5, 0, 4 => 0x13418330080140e0d0d87834a0d0814c2e005038404c1728283418010014941a100294400a07068502e50503834200527a824180800801472100780400a0d081382e005
  | 6, 0, 0 => 0x3183420050080180e620800400616300400a0c0080180e2f1b814021660397c0a012f04d80e0d08014025d6038400a010017180e0d08014b600603834ae012812d80e0d2d01402166038400a590f86981a35080040058603834ae140094181a1007804005662a84018010004d81a54060cc02006
  | 6, 0, 1 => 0x39a020050080181a10028040067603834be052f05580e0d081980200603994200500801820050e07c020060801402160995989a100280400566038240a080080180e0d080146c00603840ae260094180e0d07804004b6038342023008598aa0d08030001560681418010b12d80e10320c000136
  | 6, 0, 2 => 0x378400a010004d80e0d081b8006d606840d80c1800180e050f86c02006068400200109618141002804001360381402162584d81a102701402166039340a010012d81a10028582a5660684018010016180e0d080ec0200631834d6050080180e0d08014b21a603834206a1800180e0602804d2006
  | 6, 0, 3 => 0x384002002c04d81a103503002006038a02001001618140d0801400156069e028050080180e0d028582a4b60684018011800180e1002804ee76606840ea0c008018e82b0800400586069cc0a0c3900180e6008014001561e0340a010012d80e0d35814b21a6038342001001c580e700801402166
  | 6, 0, 4 => 0x81e04c050080180e4d02804e400640834200500a0180e0d0a030020063f834200c008018fc0d0801402006068401801001b581a1002804007d6038341205008598f80d029ec004b603834207a008018de0d080140015603834201e000698f20d02804004b6069e00a010012d81a10008c000216
  | 6, 0, 5 => 0x6840181e0080180e8a081a4005860383512050080180e4d028cc020060383420880080180e103500400136068d40a010012d81a100f21c020060383420640021980e0d42814020060684018010b2119061002804001360383420000a96180e73029c8001364103420050080181a060283002006
  | 6, 0, 6 => 0x38400a1f0085980e0d4881402006068500a0c0080180e0d0805c00506038ac0c050080180e9008014020060684002162c1598f80d080151e0063a03420230080191c10028051a13603834206a0005580e0d0823002006038180a010004d80e0d08015160060684018020080180e0d2f804bc586
  | 6, 0, 7 => 0x80980a0c008018140d08004005860383402162c12d81a9419804005660681402001092d82005008002656603a4c2005008018501002804005660398020010016191c0d080151a15603834e6052600180e1002804009260383420230080180e0d0301400156038403c010004d81a0506004004b6
  | 6, 0, 8 => 0x3980206a0080180e0d08014021660381402002584d8de0d0809402006038a00a010012d81a10028002a566140400a010023580e1402804001360801418000a84d80e0d08078001563a0ac0a010012d80e0d080140096603a540c05008018de0d080040058603a280c053480181a102b83002166
  | 6, 0, 9 => 0x3834e6720016181a10320c00056603834209d008019380d08030020064d9140a010004d80e0d028002a4b64d8a08a050080180e0d08014029a60697c0a012f15980e0d080142e166450400a690015980e0d0a01400156038340a012f2658000d080302e0053c84002002c04d80e0d4c00400976
  | 6, 0, 10 => 0x3834c8300012d9360d2281400156068400a0c2c86981a1002a90020063e0a020050080180e8a029a4004b6038400a010028d80e1013014001565103420050080181a10060c0001a60383420a100a1180ea008014029f63c83420000a9618209e028300200603834d605008598aa0d06004004b6
  | 6, 0, 11 => 0x38342001002a980e0d0800400a96318342005000558200500800266765404018080080180e0d0829c0200603a5420050090591c0d080051a58603834200f0085980e0d03004005860681402162595980e0d0829802006068400a01002958c0100280400566068401801002118c6100280400136
  | 6, 0, 12 => 0x801438010004d81a050606c0200603a28200502001872100283002006068400a000a99d80e0d082b460006068401e013d80180e4d08014021661a8d02005008018140d02804004b60684002002c15980e100280400ac60803002002c04d80e6002804004b6558400a010015980e100296434136
  | 6, 0, 13 => 0x38dc0a01002d581a105a0140015603acc20050005580e0d00800b04b6038400a01002c981a73060cc02006069cc0a72001598780d0801402166038342030002c58200c008c0001360383428010016192a3c08014027760684018000a9619600d0801402006578400a0c0080195c0d0801402166
  | 6, 0, 14 => 0x5c03420050080180e050d8040013606840ae0c0b80180eb708014020060684018300005580e10130040058606840ea0c0005581a102b8040021603aa02008000558f80d08014f6166068400a1c000558f20d080140216606840f0050085981a10350040056606840ae0c0080181a450280400b66
  | 6, 0, 15 => 0x398020052c86981a10060cc02166038340a1b0005581a1006110020060383420050b8019360d0803c02006038e420050005585e370283002006068d420050085980e0d35004004b65c83420010016181a0602804005660384000152c04d9360d22804005861a0400a0c008018c6600801402006
  | 6, 1, 0 => 0x38343c010012d81a1402804005660684002002c19d80e9102804001360383420bc0080180e0d0815c02506068401801002ed91c0d028051a4b603a5068330080180e0d3581402006318342001001619742b08014020060680c20050080181a100f0040056606840460c0080180eaf0801400156
  | 6, 1, 1 => 0x38357e050080181a10060040086603834200f0080180e0d08014022a60681402002595981a100283002166068417c05008019500a08020020060383420570b94180e0d082f4020060384046010004d92a100283002776038a020230080180e0d08164345860283002002584d80e340801400156
  | 6, 1, 2 => 0x801400150995980ec308014021663a0ac20050085981a100e004005860383420230005580e0d08110025060681418000a92d82026028040056600034202500801478100280400776038bc6e050005580e0d0800400c266083420010016181a10028042c216038358005008018c60d081a802006
  | 6, 1, 3 => 0x68409c050005581a100280400c76038980a010012d98c0d08014020063c83402002c12d80e260a014020060383528330085981a090283002006038400a010b04d80e100280400c56038a020050085980ec402804004b6218400a0c0080180e0d081a8b21a6081380a010004d81a100a03002006
  | 6, 1, 4 => 0x383420590f06981a1002b3402006038240a010004d80e0d0800400cc63c83420050080180ecb08014020062a834200c0085980e0d428040058603b2820050032580e0d080142c15603abc20010016180e9508014ee1560383590050080180e0d0d804005860381400152584d80e390800400586
  | 6, 1, 5 => 0x383420010035180e0d04814001560383420010034d80e3408004005860383420641805980e0d081902e00603b482005008018c60d02804004b6068400a590d15981a1032138600060383466010034580e3702805a000606840f0050b80180e10678140015603a2820053485980e100400400ce6
  | 6, 1, 6 => 0x683002002c12d81a101980400216068400a010036191c3908014028d65404010010015980e2f1b80400586038340a590d12d80e4d2f8140200606840ae780094181a05008009667603834200c0b801820050607c02006068400a010035d81a1006358020066a83420050080181a100e07802006
  | 6, 1, 7 => 0x681436010015980ea804004004b61c8400a010015981a050e004004b63783420050085980e0d0d878020063e034200f3d80180e0d2f81402dd60503420050085980e0d6e014020060800400580995980e9308004005866d83420050080180e0d0280400da603980200500859856100280400d96
  | 6, 1, 8 => 0x38400a1f0005581a10710140216603834205700b859c00d08014001560815c18010004d81a10028302e0060383420010b16180e0d0837c0200603a5420013b96180e010016096136038340a010037981a1027004005860684000152c15995e100280400566038180a080080181a0c008c0004b6
  | 6, 1, 9 => 0x3ba020050080180e0d39814e41661a0400a010015981a10270046000603835ce050039980e0d00054b04b6069ac0a0c0080180e0d080c000e56038340a01003918c60d08014b21a6470342005008e180e3902804004b60684018010025d8140d0481402006068400a010038d8721002804008d6
  | 6, 1, 10 => 0x38d00a010012d80e0d08014001567803420010016180e0d7781402ee67683420050085981a10063b002006178dc0a010015980e100285c001360383412010016180e0d081a8021660383420051700181a10028051aeb606840ae0c0094180e100280400ea606840ae0c0005581a107483002006
  | 6, 1, 11 => 0x2804004b0995982005060042c13603834201e0085989a1002830020060383420641800180e0d11804004b603834d6050005581a1011804008d603840ae012804d81a1002964381a63c834200c008018f8390801402006038340c050085980e6b0280400136068401e0c0080181a101180400566
  | 6, 1, 12 => 0x3834205700b9580e0d0280400f66038403e010016180e0d0280400f5600034280c008015360d2288c020060684062050080180e0d02964361a6038400a01003d180e0d0815ca015603834a833008019e60d0801402006038342001793c581a10028042c566038401e010004d92a1002804ee566
  | 6, 1, 13 => 0x3c83420010b1618f80d0808c0200603bdc20050080181a09028040056606814381b0080180e34028cc0200606840d4530080180e0d028042c4b603a540a013b92d80e8a08015a00060398020050080180e0d0803c00156069380a010012d80e0d0a014021660681400152595981a10028302c156
  | 6, 1, 14 => 0x383420010016180e0d08015fc006038400a160a84d81a100280400fd6068ac200f00801878101b814020064d8348a050085980e4d080140015603980d605008019700d08004005861e0400a010004d80eab080140200606841f80c0080180e1013014021660383420057dbe980e0d08015f2f86
  | 6, 1, 15 => 0x38340a72004058f20d080140015603834d6010016181a103c01400156418342005008018c60d08014021660383420058000180e0d08094020061e03420050005580e0d0805c0058603834206c180018f810029ec0013606841fe0c0080195c0d08014001563c8400a010004d820780280400136
  | 6, 2, 0 => 0x684018010b16180e0d0801403076038dc0a020080180e0d081a82e006068400a010b19d820050f80400566038342075004198200c19804001360684018018280180e100f8780200603c106e050080181a941a8cc0200603834206a0080186a10028040013681834200c0080180e0d0800401026
  | 6, 2, 1 => 0x3e03420050700180ea808020021660684018010b80185010028300200603834201e0080180e10029a4010b606840190a0080181a1002870021660684018010042581a108403002006038143e010012d81a1002894020060684018330005580e0d359a802006068d420050005581a010016096566
  | 6, 2, 2 => 0x5703420010016180e0d0843002006068400a170015980e0d081e8021660383420050011d80e1000858b01360695c18010012d80e4d08004005860801402001084d91c0d0803c020060383420052206981a1006005e40060695c280c0080181a10060046016606a50183300801820050600400136
  | 6, 2, 3 => 0x3b1020050080180e0d0a0142e00603a5066010004d80e0d080582a58603aa012080080181a6b0280400566068400a000a88580e7326814e400603abc20050085980e0d08438020061e03420010016180e0d0286c021660815c4c0c0080180e39080140216603834210d0080181a100283000156
  | 6, 2, 4 => 0x6840c80c1800180e0d08014351468983420050044981a5f02830025e63e034207b0016180e0d08014b311606840ae012815981a1002804011063a0ac2005000558561002804010f6038340a170012d8f20d0800400586450f020050080181a102715c02006450400a0c3480181a103c00400586
  | 6, 2, 5 => 0xe3408014021665c83420050080180e10130142e0060383420010046181a1002804011760383528330005581a105e80400566038400a000a84d80e0d08004a10963c83420010045980e280801400156038345a050005581a10029ec01156
  | 7, 0, 0 => 0x3834200500b4000e0739934200500801c0e0d778400a0100381c1a10028002b12703c681a100280400e0706a500a010012dc0e0d083fc0a0100381c1a100280401197068400a0c1980400e74038400a010004dc0e0d08014020075ba6c0e0d080140015703834e65f0280400e0708014b2010004dc1a100283002003bbc4c0e0d0801400157
  | 7, 0, 1 => 0x38400a330080026e07068400a0182801c0e0d0801402008eb81c1a10009ec0058703834211c0280400e8e03834200500859e0607068400a010039d00e0d0801400157038342005008021ee078d834200500801c0e0d08014b2000ab834200500800bc567038400a013900026e003183420050080180ea808014020009b81c1a10008c000507
  | 7, 0, 2 => 0x6840ae0500800ace07068400a01000e1c0e8a068400a010b381c5e8a0801402007038342005001dc2ae07068400a010b161c0e0d081b00a010038001a10060040058603834be10028042ce0717834200100161c0007068400a590d301c1a10029c80015703aa01a10028002ae0706814020025c79c0e1022814020009b8001a100280400676
  | 7, 0, 3 => 0x383420050085c00e0d08014020028159c0e950801402003bb8001a1006004600060383420058500400e0003aa020080080180e0d08014020084b81c1a1084014020079081c1a100280400e00068400a1c0080180e0d0801402007d381e400d0801402007038342045028002ae0d08014100100159c0e0d0801466000ab81c1a108f81402007
  | 7, 0, 4 => 0x38340a080080096e070695c0a010012dc0e0d08004005825b81c1a10028042c56703c8c1a100280400e000384002002c04da440d08014180100381c1a1002805e4007038342005008020ce070695c280500801c0e0d0801402300b381c1a94028cc020070383420050093000e07068400a01002d9c0e0d0801402000b381c1a100280434167
  | 7, 0, 5 => 0x38364e100280400e0706840b20100161c0e95068400a0100381c1a05008009726703834200500a342cea805034200500801c0f25068400a010039541a1002830020070001c1a1000054b0c070815c4c0500801c0007578400a0100301c1a0500800a04b70001c1a050d80400c00038e4200500801936070684002002c381e480d0801402007
  | 7, 0, 6 => 0x38340a013d80096e07068400b2a00801c0e0d08014020094b81c1a6b08014020070383650100280400e55038400a010004dc0e0d08004e4002c38000e34080140200603aa01a1000800b0e07068400a010b201c0e0d081900a3000381c1a100280400f8717834200500800ace0d398400a0c00801ce8070684002002c39bc0e0d0801402007
  | 7, 0, 7 => 0x383420050080258e00080140200099598aa07068400a000ab8000e0d0808c02006000340a0c0080096c7c03834200500859c0e0d0811402002c381ce610028040013703834203300800b0f2b03834200500801c0007178dc0a0100301c5e0d02804004b70383420050080222e0730034200500801c0e0d0800400772c381c1a5f1b81402007
  | 7, 0, 8 => 0x3834be100280400e7c068400a013d801e6207068400a01003cc00e0d0801402007038342005008019ce074a0d0200500801d360d0801402002b381c1a73080140015703cbc1a100280400e07068400a010b055c0e0d08014032e00383420050080096567068400a0c009a400e8e03834200500801c0e0d968400a0100383420640283002007
  | 7, 0, 9 => 0x3a801a10028042ce74068400a0100159d360706814020025ba6c1a1002804008d703840c8050080026e0745034200500801c1a100296402002b38000e0d080140216603834200500a3c00e0003a542005009dd80e0d0801402002c38000e0500800961360383420590f00400e8103834200500859c000d081380a010030001a10028002a566
  | 7, 0, 10 => 0x684238050600400e0706840d40500801c0e0d08014d2000ab81c1a10029b802007038342064028002ae0706814b2010012dc0e620684002002c381c20050600400137068400a0139000ace951e034200500801c0e0d080140230003aa01a1002804005670383420050080034e0706840ea0500801c000706814001525b01c1a1000800b0977
  | 7, 0, 11 => 0x383421360280400e07068426a0500801c1a1036014180100381d500d02804004b703834d6050080034e0706a50200500859c0e0d0801418000ab9fc0e0d080140200703834200500800dae0d08014660100159c0e0d9a0400a0100381c1a1002806660070001c1a090280400c0d0801402003b959ce80706814020025b81e640d0801402007
  | 7, 0, 12 => 0x3834e61000800b0e07068400a1e00801c1a101b814180100381c1b3a0801402007068400a0c0080026e0782034200500801cf2070684002002c381c1a102b80400507038340a01001dc96e0706ce4200500801caa070684002002c3ce00e0d08014020070383420a1028042ce07068400b3700801c0e0d080140216423a6cf80d0801402007
  | 7, 0, 13 => 0x3835301000800b0e6303834200500801c0e0d738400a010038000e100287c020063e01c1a100280400e0706cf8200500801c0e0d9e8400a0100381c1a10028042c9f703834200500801a2e000684002002c15980e0d08014025e0b381c1a100280400f170383420050080278e07068400a0200801c0e100280400139db83420050600400167
  | 7, 0, 14 => 0x68400a590e00400e07068400a0100375c0e0d08014020033b81c1a101b81400157038342005040042ce0706840ae0500859c0e0d08014001509b81c1a10009a40058703834206400800b0e0006840ae0c0080180e0d0801402000ab9e41a1002804005870001c1a010016096d3f03834200500801d2a0d08014180100381c2005008002c137
  | 7, 0, 15 => 0x38342064008c000f4403834200500801c0e9508014020009b9541a1002804005670383421430280400e000383420050080180e0d0803002002c381c1a050080097427038342005009402ce07450400a0134801c0e0d08016820100381c1a100280401407038342005000560ce8103834200500801c0e0d0801400160ab81c1a2b0801400157
  | 7, 1, 0 => 0x38400a010004e52e55038340a010012dc0e95068400a000aba381a100283002007038368a100280400e0003834d6050080180e0d080300230003a700e0d0801402007038340a590d80400e0d398400a0100159cf807068401e0100381c1a10028002ae670383420050080216e000383420050b80180ea0068400a0100381d2a101b81402007
  | 7, 1, 1 => 0x340a010012cacc00068400a0c0085980e0d08014020042381c200500800274970383690100280400e0d08014180100161c0e2f068400a010b381c1a1002d1c020070697c20050600400e0706a50200500801c0e0d39814020025b81c1b46080140200703834200500055f0e000383420570094180e0d08014027b0b381c1a10028c0001a7
  | 7, 1, 2 => 0x38342005008023ce0d08014180118001c0e0d08004005809b834200506004001a70383420050080294eba03834200500801c0ea808014100100381c1a1002bec02167068400a0134800ace9b03834202300801c1a103201402002b3a380e1002804001370001c1a100780400c0708014020009cb1d140d08014180100381c1a105081402007
  | 7, 1, 3 => 0x38342005a580400e07069cc0a0139001c0e0d08014021625b81c1a05009a4004b703834c8050080096e07450400a010004dc0e0d0801402167738000e10028042c13603834200179000b0e000393420050080180e0d0800400162c381c1a2b0800400587038400a010016026e8e03834200500055c0e5f08014020009b81c1a101b80400587
  | 7, 1, 4 => 0x3420780280400c0708014020009959c0e8a068400a000ab81c1a73028cc020070001c1a10028582ac070801402300004dc0e1002804001a09b81c1a0506004004b703834a8100280400e07068400a000a961c003c068400a0100301c1a5f08014001574d81c1a10028042ce005703420050080180e8a158400a0100381d5e0d0801402007
  | 7, 1, 5 => 0x3834214c0280400e07068400a000a959c0e0d08014020028381c1a102b8142e0070383420055680400e0745254200500801c0e0d0801460000ab81c1a100280034157038342075028002ae7403834200500859c1a100280400568eb800f80d08014f60060383420570280400e07068400a5900859c0079068400a0100301d2a0d0800400587
  | 7, 1, 6 => 0x383420052200400e000684018330080180e0d2f81402002f381e9e0d08014020073e03420050600400e07068400a013b859c0e2f0801402003bb81c1a1002804080070383420050080162e00068d420050080180e0d0801402f900381e9c0d0801402007038342005009c82cf4d03834200500801c0ea8068400a010b381c2005008011a137
  | 7, 1, 7 => 0x4701c1a1000800b0e0754034120500801c1a100283002000ab81eaa0d0801402007068400a0100058ace0d0801402002b551c0e0d0854c0a0100381c1a1002d48020070383421510280400e0d080dc0a0100159c0e0d08014460100381c1a10028011a157038342045028042ce07068400a3300859c0e0d080140200a8383420050080026567
  | 7, 1, 8 => 0x3420050080042c07068400a0100219c0e0d08014001564b81c1a10028040114703834200500802aee070697c200100161c0e0d02804001625b81c1a2b02804004b70003420050600400c0d4a0d4200500801c0e600801402000d381c5e0d08014020073e01c20050080026e070681402002584deac07068400a0100381c1a100280400bb7
  | 7, 1, 9 => 0x3834200100068b0f5903834200500801c0e10029643e0100381d940d08014020073a26c1a100280400e07068400a0100365c0074158400a0100301c1a1000800b116703835ce10028002ae7c03834200500055c0e0d08015f60100381d140d0800400587038400a010005426e000383420010b16192a0d0801402002b381c1b580801402007
  | 7, 1, 10 => 0x1c1a10028002ac0706840c85700801c0e0d08004005836b81c1a1002d680200706840ae780280400e0d4a0400a0c00801d3607068400a010039f01a2b08014020078981c1a100280400e0706840dc0100161c0e0d0800400582b38000e0d4a0cc0200603a541a050080096e00038400a010004d80007140400a0100301c1a10008c000587
  | 7, 1, 11 => 0x1c1a5f02804bcc074a0400a010004dc0e0d0801402004cb8000e8a08014d20063a01c1a100280400e0706840ae0c00801caa07068400a010b381c1a10029640200703a281a060280400e07068400a5900869d1c0d0801402002b381c1a1035004001a7001541a100600400c0706840020046961c0f5c068400a01003d6c0e0d0801402007
  | 7, 1, 12 => 0x3d7c1a100280400e07068400a01af001c0e0d08015ac0100381c1a940801400157ae81c1a100280400e8a068400a0100159c000d0801402162b32380e0d02804004b7068400a0100160ace8e068400a0100235c0e0d08004005878b8000e0d081906000603aa01a100280400e0d2f8400a0100159c0e0d398400a010b3834200506004005e7
  | 7, 1, 13 => 0x281a100280400c0d08014180800801c1a10321380a010038342057028300200703a281a050080096e00038340a010b12d80e0d0801402008ab81c200500800bc1370001cc0100280400c070681402002c12dc1a100280460002b38342005008003456703834200500801c2e070697c0a010012dcf8070684002002c3834a8100283002007
  | 7, 1, 14 => 0x38340a010012cace07068400a0c00859ec607068400a01003834200500800ad62703836c2100280400e070681402300012dc0e0d02804001a25b81c1a1002800bc157068400a0c00800a0e7c47034200500801c0f60068400a0100381c1a1000800b0617038342005009a42ce0706840c80500859c006f068400a0100301c1a10008002a587
  | 7, 1, 15 => 0x3c881a100280400e07068400a0800055c0e0d0815c0a000ab81c1a1074814020070383420050080284e0003834e6053900180e62068400a0100381c200500800a0137068400a010015a78e070681402004692dc0e0d778400a010b381c1a100280400417038342005b200400e070815c0a010004dc0e0d0801402005ab8000e0d0800400586
  | 7, 2, 0 => 0x3836cc100280400e07068400a0100395caa07068400a0100381c1a0500800976570001c1a060280400c07068400a0f00801c0e0d08015f2000ab81c1a940800400587038342005001402ae07068400aec00801cc60d0801402000d39f01a1002804005675701c1a100280400e2f068400a0c00801c0e0d0815c0a012838000e0d081a802006
  | 7, 2, 1 => 0x1c1a100f00400c8e038e4200500801c0e0d08014021609b81c5e100280400137068400a0100158cee07069cc200500801c0e0d0801402167d381c1a1002964001a703836d2100280400e7c038340a010012dc0e0db40400a0100381c1a1002d9c020073c81c1a100280400e0708014027b0004dc1a100280400152b38011c0d08014028d6
  | 7, 2, 2 => 0x342005060002ac0706840183300801c0e2f068400a000aba6c1a100283002007038340a010005496e07068400a7b00055c0e0d158400a010b38001a10028040056603834200100178b0e0d0801418010012dc0e10028040013abb81c1a100280401017000400a0c0080026c07068406e0500859c0e0d080140200b5b81ed40d0801402007
  | 7, 2, 3 => 0x4d81c20050080026e0706840100100161d3607140400a0100381c1a102b80400587001e41a1000800b0c0706840c80500801c0e95068400a010b39d01a100283002007038400a010012c26e07068400a01005b5c1a1002830b2010038000e0d02804004b60383530100280400e0706814020025d01c0e0d085b00a010038000e0d0a01402006
  | 7, 2, 4 => 0xf6f068400a0100381d141002820020070383420050005496e07068400a01001d9c0e0d0800400502c381c1a1002804016e70001c20050005426c004d8348a050080180e0d08014020e003834200506004e40075403420050600400e0d4a0400a0100159c0eca068400a000ab8000e101301402006
  | 8, 0, 0 => 0x38342005008002ae7c03834200500801c0e0d08014020046b81c1a100280400567038342005008c000e07068400a0100069c0e8a068400a010038000e0d080140216603834200500800b0e070697c200500801d1c07068400a0100381d2a0d0801402007038342005008002ce07068ac200500801c0e0d080dc0a0100381c1a100280400137
  | 8, 0, 1 => 0x3aa01a100280400e7403834200500801c0e0d08014b2010038000e0d08014001564d81c1a100280400e07068400a010012dc000708014020009b0001a100283002006038bc1a100280400e07068400a013d801c0e0d08014020028381c1a1002820020070383420570280400e07068400a0100179c0e0d4a0400a010038000e0d0801402006
  | 8, 0, 2 => 0x383420050600400e07068400a0134801c0e0d081900a010038000e0d02804004b600034200500800acc07069cc200500801caa07068400a010038000e0d08004005860383420450280400e07068400a3300801c0e0d0801402003bb81c1a1002804e4007
  | 9, 0, 0 => 0xe0d0801402006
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
  | 0, 0 => 0x3ffffff0000000000000000000000000000000000000000000000000000000003e00c00f800300000000000000000000000000000000000000000000000000003183078c7e3c3c000000000000000000000000000000000000000000000000000c600003710000000000000000000000000000000000000000000000000000003f83078f800000000000000000000000000000000000000000000000000000003183000c7e3c00000000000000000000000000000000000000000000000000000c60c74371033200000000000000000000000000000000000000000000000000001c38300ef8cd
  | 0, 1 => 0x31830780700030000000000000000000000000000000000000000000000000000c60c740000000000000000000000000000000000000000000000000000000003ffc000fffc000000000000000000000000000000000000000000000000000003183078000000000000000000000000000000000000000000000000000000000000038000038c0000000000000000000000000000000000000000000000000003fff0780000000000000000000000000000000000000000000000000000000003e03000f803c00000000000000000000000000000000000000000000000000003180000c7e0000
  | 0, 2 => 0x700700030000000000000000000000000000000000000000000000000003fe3c7cff1073200000000000000000000000000000000000000000000000000339f38bc8efccd000000000000000000000000000000000000000000000000003003380c003cc0000000000000000000000000000000000000000000000000000003fff0003fff000000000000000000000000000000000000000000000000000c6338b3713ccd00000000000000000000000000000000000000000000000000021c3f30f0c0f1000000000000000000000000000000000000000000000000003e03f80f803fc0
  | 0, 3 => 0xc7c00037fc00000000000000000000000000000000000000000000000000000000007007e383c000000000000000000000000000000000000000000000000003183078c000400000000000000000000000000000000000000000000000000000c7cff70000000000000000000000000000000000000000000000000000000000c00f803003bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e0007ff80003f00000000000000000000000000000000000000000000000000319f3fbc70c4f1
  | 0, 4 => 0xe60c0438f3b0e00000000000000000000000000000000000000000000000000319c000c7ec0000000000000000000000000000000000000000000000000000031830780000000000000000000000000000000000000000000000000000000003e03f80f800000000000000000000000000000000000000000000000000000003183078c003c00000000000000000000000000000000000000000000000000003183078381c3c3000000000000000000000000000000000000000000000000000e7cf87fffffff000000000000000000000000000000000000000000000000000d9cc0b30ec30d
  | 0, 5 => 0x3ffff80fffffc0000000000000000000000000000000000000000000000000000c60c740700030000000000000000000000000000000000000000000000000003203380c803cc0000000000000000000000000000000000000000000000000003e03f80c003cc0000000000000000000000000000000000000000000000000003ffc000000000000000000000000000000000000000000000000000000000000001c38300ec00000000000000000000000000000000000000000000000000000001fc7c00ec732000000000000000000000000000000000000000000000000003ffc000f800000
  | 0, 6 => 0x3e00000f800000000000000000000000000000000000000000000000000000000c60c003710300000000000000000000000000000000000000000000000000003f83ff80000000000000000000000000000000000000000000000000000000003f80000ffe0000000000000000000000000000000000000000000000000000003003000c003c00000000000000000000000000000000000000000000000000003ffc0000003fff00000000000000000000000000000000000000000000000000318307800000000000000000000000000000000000000000000000000000000000000700700030
  | 0, 7 => 0x307f007c01fc03000000000000000000000000000000000000000000000000000e7cf87fffffff000000000000000000000000000000000000000000000000003180f87c7e03c3000000000000000000000000000000000000000000000000003ffc3830000000000000000000000000000000000000000000000000000000003183000c7e3c0c00000000000000000000000000000000000000000000000000001c383ff10732000000000000000000000000000000000000000000000000003ffc00000ec00000000000000000000000000000000000000000000000000000001c3830000000
  | 0, 8 => 0x3ffff8ff8fffcf000000000000000000000000000000000000000000000000003003000c003c00000000000000000000000000000000000000000000000000003e03f80000000000000000000000000000000000000000000000000000000000001c3f307ef8fd000000000000000000000000000000000000000000000000003f80000f800000000000000000000000000000000000000000000000000000003e03f8007fc03f00000000000000000000000000000000000000000000000000001c00000ec000000000000000000000000000000000000000000000000000003383008c800400
  | 0, 9 => 0xc7cff737ffbff000000000000000000000000000000000000000000000000003de3c7c0000000000000000000000000000000000000000000000000000000003e60000ff10000000000000000000000000000000000000000000000000000000c00c0030003000000000000000000000000000000000000000000000000000001fc07f07fc03f0000000000000000000000000000000000000000000000000001e03fc07138f20000000000000000000000000000000000000000000000000031830780000000000000000000000000000000000000000000000000000000003de3c0cf0f3f0e
  | 0, 10 => 0x319f3fbc7efcfd000000000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000003ffffffc7e3c3c000000000000000000000000000000000000000000000000003f83ff8f803fc00000000000000000000000000000000000000000000000000031830780000000000000000000000000000000000000000000000000000000000ffcc7f3ffc33f000000000000000000000000000000000000000000000000000c60c74c8efccd00000000000000000000000000000000000000000000000000000000000e380c
  | 0, 11 => 0x3e1ff83f8effcd00000000000000000000000000000000000000000000000000000038000038c000000000000000000000000000000000000000000000000000000038000e38cc000000000000000000000000000000000000000000000000000003ff40003ff2000000000000000000000000000000000000000000000000000e60c743f10332000000000000000000000000000000000000000000000000003e03c00f800700000000000000000000000000000000000000000000000000000c7cff737ffbff000000000000000000000000000000000000000000000000000e7cf87381c3c3
  | 0, 12 => 0xc7e3c3c000000000000000000000000000000000000000000000000003183078c703c30000000000000000000000000000000000000000000000000003ffc007fffc003000000000000000000000000000000000000000000000000003de3c7cf7f3f3e000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003ffcf87fffc3c3000000000000000000000000000000000000000000000000000e7c000381c000000000000000000000000000000000000000000000000000003ffc000fffc000
  | 0, 13 => 0x3ffffff3000300000000000000000000000000000000000000000000000000000e7cff73f1c3f3000000000000000000000000000000000000000000000000000c60c043010302000000000000000000000000000000000000000000000000003de3c7c3710332000000000000000000000000000000000000000000000000003e03f80f803fc0000000000000000000000000000000000000000000000000003183078c7e3c3c000000000000000000000000000000000000000000000000000c600003710000000000000000000000000000000000000000000000000000003ffc00bfffc00d
  | 0, 14 => 0x1c00000ec000000000000000000000000000000000000000000000000000000003c7c000073200000000000000000000000000000000000000000000000000339f3fbcfefcfd000000000000000000000000000000000000000000000000003fffffffffc000000000000000000000000000000000000000000000000000003e63ff4ff13ff2000000000000000000000000000000000000000000000000000c00c003000300000000000000000000000000000000000000000000000000003ffff8ff81c7c3000000000000000000000000000000000000000000000000003fffc00fffc700
  | 0, 15 => 0x3ffffff0700030000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000000000000c7efcfd000000000000000000000000000000000000000000000000003ffffff3710332000000000000000000000000000000000000000000000000000c60c740000000000000000000000000000000000000000000000000000000003183078c700430000000000000000000000000000000000000000000000000003ffffff381c3c300000000000000000000000000000000000000000000000000319f3fb0000000
  | 1, 0 => 0x700000000000000000000000000000000000000000000000000000000003ffff8ff8fffcf000000000000000000000000000000000000000000000000003e63f84f813fc2000000000000000000000000000000000000000000000000003183078c700430000000000000000000000000000000000000000000000000003ffffff0000332000000000000000000000000000000000000000000000000003ffffffc800400000000000000000000000000000000000000000000000000003ffffffff10732000000000000000000000000000000000000000000000000003fe3c7c0000000
  | 1, 1 => 0xc60c743000300000000000000000000000000000000000000000000000000003ffffff00ef8cd00000000000000000000000000000000000000000000000000001c3830000000000000000000000000000000000000000000000000000000003183078c0e3c0c000000000000000000000000000000000000000000000000000c00c703700330000000000000000000000000000000000000000000000000003ffcc74fffc332000000000000000000000000000000000000000000000000003e03f87f803fc3000000000000000000000000000000000000000000000000003183078c7e3c00
  | 1, 2 => 0xe00f8038003c000000000000000000000000000000000000000000000000000319f38bc0efccd000000000000000000000000000000000000000000000000003ffc383ffff8cd000000000000000000000000000000000000000000000000003f83ff8ffe3ffc000000000000000000000000000000000000000000000000003ffcc04fffc302000000000000000000000000000000000000000000000000000003fff00038cd000000000000000000000000000000000000000000000000003e03f83f803fcd000000000000000000000000000000000000000000000000003ffcc00fffc300
  | 1, 3 => 0x3fe0000ff1000000000000000000000000000000000000000000000000000000319c00000ec000000000000000000000000000000000000000000000000000003183078c7ffc3f000000000000000000000000000000000000000000000000003ffffffc003c00000000000000000000000000000000000000000000000000003fffffff803fc000000000000000000000000000000000000000000000000000001c00000ef80c0000000000000000000000000000000000000000000000000001e007c0710032000000000000000000000000000000000000000000000000003e7ff87f81ffc3
  | 1, 4 => 0x3183078cfefcfd000000000000000000000000000000000000000000000000003003070c7e3c3c000000000000000000000000000000000000000000000000000000000cfffcff000000000000000000000000000000000000000000000000003183078c000000000000000000000000000000000000000000000000000000000000ff70003bff000000000000000000000000000000000000000000000000003ffffff3000300000000000000000000000000000000000000000000000000003fe3c7cfff3f3e000000000000000000000000000000000000000000000000003fffc7cfffc732
  | 1, 5 => 0x3ffcc00fffc300000000000000000000000000000000000000000000000000003fffffff800000000000000000000000000000000000000000000000000000000c60c7437f3b3e0000000000000000000000000000000000000000000000000000033ff0003cff000000000000000000000000000000000000000000000000003ffc000fffc332000000000000000000000000000000000000000000000000000e7cf87381c3c3000000000000000000000000000000000000000000000000000e7cf87f8fffcf000000000000000000000000000000000000000000000000003fff078ffffc3c
  | 1, 6 => 0x3fff008fffc40000000000000000000000000000000000000000000000000000000000007fc03f00000000000000000000000000000000000000000000000000000007f000003f00000000000000000000000000000000000000000000000000339f3fb0000000000000000000000000000000000000000000000000000000003ffc000c8ec0000000000000000000000000000000000000000000000000000000033fb0003cfd00000000000000000000000000000000000000000000000000021c383080c0c1000000000000000000000000000000000000000000000000003ffffff080c0c1
  | 1, 7 => 0x3e03f8bf803fcd000000000000000000000000000000000000000000000000003d83c783000300000000000000000000000000000000000000000000000000003183078c7efcfd00000000000000000000000000000000000000000000000000318307807e383c000000000000000000000000000000000000000000000000000000000381c3c3000000000000000000000000000000000000000000000000003fffffffffc332000000000000000000000000000000000000000000000000003ffffff000c0c1000000000000000000000000000000000000000000000000003ffffff3010302
  | 1, 8 => 0xf7f3f3e000000000000000000000000000000000000000000000000003ffffff001c003000000000000000000000000000000000000000000000000000003ff80003ffc000000000000000000000000000000000000000000000000003ffc003fffc00d000000000000000000000000000000000000000000000000003fe0000ff10000000000000000000000000000000000000000000000000000003183078c7e3c3c000000000000000000000000000000000000000000000000003ffffff381c000000000000000000000000000000000000000000000000000003f83f88f803fc0
  | 1, 9 => 0x339c000cfec000000000000000000000000000000000000000000000000000000000f8700003c30000000000000000000000000000000000000000000000000031830780000000000000000000000000000000000000000000000000000000000e7cf873010302000000000000000000000000000000000000000000000000003ffc000fffc732000000000000000000000000000000000000000000000000003fff38bffffccd00000000000000000000000000000000000000000000000000339c000c8ec000000000000000000000000000000000000000000000000000003e63f84f813fc2
  | 1, 10 => 0xffffc3c000000000000000000000000000000000000000000000000003003000c0e3c0c000000000000000000000000000000000000000000000000003ffffff00003c3000000000000000000000000000000000000000000000000000e7cf87381c3c3000000000000000000000000000000000000000000000000000e7cf873ffc3ff000000000000000000000000000000000000000000000000003ffc000fffc03f00000000000000000000000000000000000000000000000000007c007001c003000000000000000000000000000000000000000000000000000c60c003710300
  | 1, 11 => 0x3180070c7e383c0000000000000000000000000000000000000000000000000001fc07f07fc03f00000000000000000000000000000000000000000000000000000038000038c0000000000000000000000000000000000000000000000000003e03f80f803fc0000000000000000000000000000000000000000000000000003ffffff000073200000000000000000000000000000000000000000000000000019c07b07ec03d0000000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000000000fffffff
  | 1, 12 => 0x3f9ff8bf8effcd000000000000000000000000000000000000000000000000003203380c803cc000000000000000000000000000000000000000000000000000000000000e380c00000000000000000000000000000000000000000000000000007c07707fc03f000000000000000000000000000000000000000000000000000000000ffff8cd000000000000000000000000000000000000000000000000003fe3c7c0000000000000000000000000000000000000000000000000000000003ffffffff1c7f3000000000000000000000000000000000000000000000000003fff38b0000000
  | 1, 13 => 0x3fe3ffcff13ff2000000000000000000000000000000000000000000000000003e03c00f800700000000000000000000000000000000000000000000000000003fffffff800700000000000000000000000000000000000000000000000000003180070c7e0030000000000000000000000000000000000000000000000000000000000ff10732000000000000000000000000000000000000000000000000000003fff0003fc000000000000000000000000000000000000000000000000000319f078c7efc3c000000000000000000000000000000000000000000000000003ffc000fffc000
  | 1, 14 => 0x3ffcc04fffc3020000000000000000000000000000000000000000000000000001fc07407fc0320000000000000000000000000000000000000000000000000001fc07807fc03c000000000000000000000000000000000000000000000000000003fff0003fff000000000000000000000000000000000000000000000000003ffffff3810302000000000000000000000000000000000000000000000000000e7cf8738ffbcf00000000000000000000000000000000000000000000000000001c383000c0c1000000000000000000000000000000000000000000000000003ffffff38003c0
  | 1, 15 => 0x301f383c0efccd000000000000000000000000000000000000000000000000000c60070371003000000000000000000000000000000000000000000000000000000000007fffff000000000000000000000000000000000000000000000000003e03f80c003c00000000000000000000000000000000000000000000000000003fe3c7cff10732000000000000000000000000000000000000000000000000000c60c74371033200000000000000000000000000000000000000000000000000339f38bc8efccd00000000000000000000000000000000000000000000000000001c38300ef8cd
  | 2, 0 => 0x1c38300038c0000000000000000000000000000000000000000000000000003183008c0e3c0c000000000000000000000000000000000000000000000000000c60c740700030000000000000000000000000000000000000000000000000003ffff83fffffcd000000000000000000000000000000000000000000000000003ffffffc7efcfd000000000000000000000000000000000000000000000000000e7cf8738003c000000000000000000000000000000000000000000000000000019c00b00ec00d000000000000000000000000000000000000000000000000000c60c743000300
  | 2, 1 => 0x1c38300ec000000000000000000000000000000000000000000000000000003183078c7e00300000000000000000000000000000000000000000000000000000000700700030000000000000000000000000000000000000000000000000003383078cfe3c3c00000000000000000000000000000000000000000000000000000338b0003ccd000000000000000000000000000000000000000000000000003003070c703c30000000000000000000000000000000000000000000000000000e60c0438103020000000000000000000000000000000000000000000000000031833f8c7e3cfc
  | 2, 2 => 0x37ffbff000000000000000000000000000000000000000000000000000e7cf870000000000000000000000000000000000000000000000000000000000000000c8efccd000000000000000000000000000000000000000000000000003383008c800400000000000000000000000000000000000000000000000000003ffffffc8efccd00000000000000000000000000000000000000000000000000339f38b0000000000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000000000ffe3ffc
  | 2, 3 => 0x3dffffff7fffff000000000000000000000000000000000000000000000000000060074071003200000000000000000000000000000000000000000000000000000000000ef8cd00000000000000000000000000000000000000000000000000319f3fb00ef8cd000000000000000000000000000000000000000000000000003fff078c7e3c3c000000000000000000000000000000000000000000000000003fff000ffffc0000000000000000000000000000000000000000000000000000001c38000ef8c0000000000000000000000000000000000000000000000000000c7cf87301c3c3
  | 2, 4 => 0x3e63f80ff13fc00000000000000000000000000000000000000000000000000001fc07f0000000000000000000000000000000000000000000000000000000003ffc070fffc030000000000000000000000000000000000000000000000000003fff3fbffffcfd000000000000000000000000000000000000000000000000003ffff80f803fc0000000000000000000000000000000000000000000000000003fff078fffc000000000000000000000000000000000000000000000000000003ffffff3710000000000000000000000000000000000000000000000000000003ffc383fffc000
  | 2, 5 => 0x3ffc380ffff8c0000000000000000000000000000000000000000000000000000c00c703700330000000000000000000000000000000000000000000000000003e1ff8300ef8cd00000000000000000000000000000000000000000000000000000038300038cd000000000000000000000000000000000000000000000000003ffffffc7e0000000000000000000000000000000000000000000000000000000c1cf8330efbcd000000000000000000000000000000000000000000000000000000c740000332000000000000000000000000000000000000000000000000003e63ff43710332
  | 2, 6 => 0xc7cff700ef8cd000000000000000000000000000000000000000000000000003de0c74f7f033200000000000000000000000000000000000000000000000000319c383c7ef8cd000000000000000000000000000000000000000000000000003e63ff4f803fc0000000000000000000000000000000000000000000000000000c60c743710000000000000000000000000000000000000000000000000000003ffc000ffff80c000000000000000000000000000000000000000000000000003ffffff00ec000000000000000000000000000000000000000000000000000003fffffffffffc0
  | 2, 7 => 0x3ffffff37ffbff000000000000000000000000000000000000000000000000003f83f80ffe3fc0000000000000000000000000000000000000000000000000003f9fffbffefffd0000000000000000000000000000000000000000000000000000000003710332000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000003e1c383f8ef8cd000000000000000000000000000000000000000000000000003e7fff7fffffff000000000000000000000000000000000000000000000000003ffffff00e380c
  | 2, 8 => 0x3180000c7e380c000000000000000000000000000000000000000000000000003e03f80f8e3fcc000000000000000000000000000000000000000000000000003e1ff83f803fc0000000000000000000000000000000000000000000000000003ffffffffff8cd000000000000000000000000000000000000000000000000003de3c7cc7e3c3c00000000000000000000000000000000000000000000000000018007807e003c000000000000000000000000000000000000000000000000000c60ff43713bf200000000000000000000000000000000000000000000000000001c00300ec00d
  | 2, 9 => 0x3ffcc74fffc000000000000000000000000000000000000000000000000000003ffc38300ef8cd000000000000000000000000000000000000000000000000003ffffffffe3ffc000000000000000000000000000000000000000000000000003d83c78f7e3f3c00000000000000000000000000000000000000000000000000318307800e380c00000000000000000000000000000000000000000000000000001c00000ef80c000000000000000000000000000000000000000000000000000003f800003fc0000000000000000000000000000000000000000000000000003f83ff8c7e3c3c
  | 2, 10 => 0x30780003c3c000000000000000000000000000000000000000000000000003ffffff00038c0000000000000000000000000000000000000000000000000003ffff80fffc000000000000000000000000000000000000000000000000000000000000fffc000000000000000000000000000000000000000000000000000003c63c74f713f32000000000000000000000000000000000000000000000000000c7cff7371033200000000000000000000000000000000000000000000000000319f3fbc7e3c3c00000000000000000000000000000000000000000000000000001c38300038c0
  | 2, 11 => 0x3ffcff7ffffbff000000000000000000000000000000000000000000000000000c600703710030000000000000000000000000000000000000000000000000003ffffffffffc3c000000000000000000000000000000000000000000000000003fffff8ffffffc000000000000000000000000000000000000000000000000003fffffff7f3f3e000000000000000000000000000000000000000000000000000c7c38337ff8cd000000000000000000000000000000000000000000000000003fffffff8effcd000000000000000000000000000000000000000000000000003fe3ffcfff3ffe
  | 2, 12 => 0xc7cc7437fc332000000000000000000000000000000000000000000000000003e03ff0ff03ff00000000000000000000000000000000000000000000000000001fc00007fc000000000000000000000000000000000000000000000000000003183078c7e0000000000000000000000000000000000000000000000000000003ffffffff13ff2000000000000000000000000000000000000000000000000000000000f803fc0000000000000000000000000000000000000000000000000003e60c74ff10332000000000000000000000000000000000000000000000000003fffc7cfffff3e
  | 2, 13 => 0x3ffcc74371033200000000000000000000000000000000000000000000000000000038000e38cc00000000000000000000000000000000000000000000000000001c38300e380c000000000000000000000000000000000000000000000000003de3078f7f3c3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffff4ffffff2000000000000000000000000000000000000000000000000003f83078ffe3c3c000000000000000000000000000000000000000000000000003e1ff80f8effc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff0482008000000000000000000000000000000000000000000000000003e12ea0fa49fe00000000000000000000000000000000000000000000000000039cb97ae7e3e3c000000000000000000000000000000000000000000000000002d644d5b734957000000000000000000000000000000000000000000000000003fdbb7afecb0880000000000000000000000000000000000000000000000000039cb960e7e3e20000000000000000000000000000000000000000000000000002d66cf5b734f770000000000000000000000000000000000000000000000000016bd79f59ff9df
  | 0, 1 => 0x39cb97aa7a2e3c000000000000000000000000000000000000000000000000002d66cf51534957000000000000000000000000000000000000000000000000003ffc240fffd0800000000000000000000000000000000000000000000000000039cb97a0482008000000000000000000000000000000000000000000000000003e13fa0fa4bfe0000000000000000000000000000000000000000000000000003fffb7a0482008000000000000000000000000000000000000000000000000003e13b20fa4bea00000000000000000000000000000000000000000000000000039c8040e7e1000
  | 0, 2 => 0x2d66cf5b734f77000000000000000000000000000000000000000000000000002942860a60062000000000000000000000000000000000000000000000000000129930a48cb088000000000000000000000000000000000000000000000000003e13fa0fa4bfe0000000000000000000000000000000000000000000000000000003dbf0002f7f000000000000000000000000000000000000000000000000002d6514ab736008000000000000000000000000000000000000000000000000002b52a70af28eb4000000000000000000000000000000000000000000000000003e13fa0fa4bfe0
  | 0, 3 => 0x3ffc240fffd0800000000000000000000000000000000000000000000000000039cb97ae7e3e3c0000000000000000000000000000000000000000000000000039cb97aa682628000000000000000000000000000000000000000000000000003ffffff0482008000000000000000000000000000000000000000000000000003e13fa0fa4bfe00000000000000000000000000000000000000000000000000004244951134957000000000000000000000000000000000000000000000000003e1021ffa4909f000000000000000000000000000000000000000000000000002f76ee5be1c7e3
  | 0, 4 => 0x108911a41e381c000000000000000000000000000000000000000000000000003ffc240fffd0800000000000000000000000000000000000000000000000000039cb97aa682e28000000000000000000000000000000000000000000000000003e13fa0fa4b0800000000000000000000000000000000000000000000000000039cb97ae6c3e280000000000000000000000000000000000000000000000000039cb97a1c9e1cb000000000000000000000000000000000000000000000000000634685fb7dff7000000000000000000000000000000000000000000000000002c8acaab280f68
  | 0, 5 => 0x3ffffe0fffffe0000000000000000000000000000000000000000000000000002d66cf5b734f77000000000000000000000000000000000000000000000000003a13b20ea4bea0000000000000000000000000000000000000000000000000003e13fa0fa4bfe0000000000000000000000000000000000000000000000000003ffc24004800000000000000000000000000000000000000000000000000000016bd79f59ff9df0000000000000000000000000000000000000000000000000016bea2059fd6a0000000000000000000000000000000000000000000000000003ffc240fec9080
  | 0, 6 => 0x3e10200fa49080000000000000000000000000000000000000000000000000002d66cf5b734f77000000000000000000000000000000000000000000000000003fdbffa0482008000000000000000000000000000000000000000000000000003fd8240ffe9080000000000000000000000000000000000000000000000000003803920e243e20000000000000000000000000000000000000000000000000003ffc2400480f77000000000000000000000000000000000000000000000000003defdff15b695f000000000000000000000000000000000000000000000000002942870a720e34
  | 0, 7 => 0x3827925e257e23000000000000000000000000000000000000000000000000000634685597d1d70000000000000000000000000000000000000000000000000039c84c5e7e1143000000000000000000000000000000000000000000000000003ffd7df04820080000000000000000000000000000000000000000000000000039cb97ae7e3e3c0000000000000000000000000000000000000000000000000016bd79fa282628000000000000000000000000000000000000000000000000003ffc2405dfd0800000000000000000000000000000000000000000000000000016bd79f11b695f
  | 0, 8 => 0x129930a48cb088000000000000000000000000000000000000000000000000003e13b20fa4bea0000000000000000000000000000000000000000000000000003e13fa00002000000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fd8240fec9080000000000000000000000000000000000000000000000000003e13fa001360170000000000000000000000000000000000000000000000000016bc69559fd9d70000000000000000000000000000000000000000000000000004244951134957
  | 0, 9 => 0x3bdbb6aeecb6a8000000000000000000000000000000000000000000000000003defdff0482008000000000000000000000000000000000000000000000000003f74240ff7d080000000000000000000000000000000000000000000000000002c26cb5b334f770000000000000000000000000000000000000000000000000001ec05f05b401f0000000000000000000000000000000000000000000000000017517c05c4b9c00000000000000000000000000000000000000000000000000039cb97aa7a2e3c0000000000000000000000000000000000000000000000000014ad58f50d714b
  | 0, 10 => 0x3fffffffffffff000000000000000000000000000000000000000000000000000000000fb7dff7000000000000000000000000000000000000000000000000003ffffffe7e3e3c000000000000000000000000000000000000000000000000003fdbffafecbfe8000000000000000000000000000000000000000000000000003defdff04820080000000000000000000000000000000000000000000000000001ec05f05b401f000000000000000000000000000000000000000000000000002d66cf54c4908000000000000000000000000000000000000000000000000000108911a41e381c
  | 0, 11 => 0x3ebffbffbfffff000000000000000000000000000000000000000000000000001611780584b9c00000000000000000000000000000000000000000000000000016bd79f59ff9df000000000000000000000000000000000000000000000000000003db50002f77000000000000000000000000000000000000000000000000002d66cf5b734f77000000000000000000000000000000000000000000000000003e12a20fa496a0000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000634685181c1c3
  | 0, 12 => 0xe361e340000000000000000000000000000000000000000000000000039cb97ae7e3e3c000000000000000000000000000000000000000000000000003ffc245fffd083000000000000000000000000000000000000000000000000003defdfff7f7f7f000000000000000000000000000000000000000000000000003ffffff15b695f000000000000000000000000000000000000000000000000003ffc6c5fffd1c3000000000000000000000000000000000000000000000000000634200181c080000000000000000000000000000000000000000000000000003ffc6d5fffd9d7
  | 0, 13 => 0x3ffffffb682f68000000000000000000000000000000000000000000000000002f76ef5bf3cff70000000000000000000000000000000000000000000000000004244851014143000000000000000000000000000000000000000000000000003defdffb7b6f7f000000000000000000000000000000000000000000000000003e37fb5fb7fff7000000000000000000000000000000000000000000000000003defdfff7f7f7f000000000000000000000000000000000000000000000000002d64040b734000000000000000000000000000000000000000000000000000003ffc24afffd088
  | 0, 14 => 0x16bc20059fd0800000000000000000000000000000000000000000000000000000028200000620000000000000000000000000000000000000000000000000003bdbb7aefebebc000000000000000000000000000000000000000000000000003ffffffffff088000000000000000000000000000000000000000000000000003f77ff5ff7fff7000000000000000000000000000000000000000000000000002c02ca0b200f60000000000000000000000000000000000000000000000000000634685181c1c3000000000000000000000000000000000000000000000000003ffea60fffd6a0
  | 0, 15 => 0x3ffffffa7a2e3c000000000000000000000000000000000000000000000000003ffffff05a281c000000000000000000000000000000000000000000000000000000000fb7dff7000000000000000000000000000000000000000000000000003ffffffb7b6f7f000000000000000000000000000000000000000000000000002d66cf504000000000000000000000000000000000000000000000000000000039cb97aa682628000000000000000000000000000000000000000000000000003ffffff1c9e1cb000000000000000000000000000000000000000000000000003ffffff0482008
  | 1, 0 => 0x39cb97a04820080000000000000000000000000000000000000000000000000016bd78f58df1cb000000000000000000000000000000000000000000000000003e37fa5fa5ffe3000000000000000000000000000000000000000000000000002942860a600620000000000000000000000000000000000000000000000000003ffffff0482f7f000000000000000000000000000000000000000000000000003ffffff0482008000000000000000000000000000000000000000000000000003ffffffa6826280000000000000000000000000000000000000000000000000029428600400000
  | 1, 1 => 0x2d66cf5b600f60000000000000000000000000000000000000000000000000003ffffff5dff9df0000000000000000000000000000000000000000000000000016bd79f00820080000000000000000000000000000000000000000000000000039cb97ae7e3e3c000000000000000000000000000000000000000000000000002d66cf5b734f77000000000000000000000000000000000000000000000000003ffeef5fffdff7000000000000000000000000000000000000000000000000003e13fa5fa4bfe30000000000000000000000000000000000000000000000000039cb97ae7e3e28
  | 1, 2 => 0x61068018081c000000000000000000000000000000000000000000000000000129930a48cb088000000000000000000000000000000000000000000000000003ffd7dfffff9df000000000000000000000000000000000000000000000000003fdbffaffebffc000000000000000000000000000000000000000000000000003ffc6c5fffd1c3000000000000000000000000000000000000000000000000000003dbf000295f000000000000000000000000000000000000000000000000003e13fbffa4bfff000000000000000000000000000000000000000000000000003ffeef5fffdff7
  | 1, 3 => 0x2940040a600000000000000000000000000000000000000000000000000000003ffc2405dfd0800000000000000000000000000000000000000000000000000039cb97ae7f7e3f000000000000000000000000000000000000000000000000003ffffffe6c3e28000000000000000000000000000000000000000000000000003fffffffecbfe80000000000000000000000000000000000000000000000000016bd79f59ff9df0000000000000000000000000000000000000000000000000001400400400000000000000000000000000000000000000000000000000000003e37fa5fa5ffe3
  | 1, 4 => 0x39cb97aefebebc0000000000000000000000000000000000000000000000000039cb97ae7e3e3c000000000000000000000000000000000000000000000000000000000497d0970000000000000000000000000000000000000000000000000039cb97ae6c3008000000000000000000000000000000000000000000000000000003dbf0002f7f000000000000000000000000000000000000000000000000003ffffffb7b6f7f0000000000000000000000000000000000000000000000000039cb97ae7e3e3c000000000000000000000000000000000000000000000000003ffea60fffd6a0
  | 1, 5 => 0x3ffeee0fffdfe0000000000000000000000000000000000000000000000000003fffffffecb088000000000000000000000000000000000000000000000000003defdfff7f7f7f00000000000000000000000000000000000000000000000000000111f000201f000000000000000000000000000000000000000000000000003ffc240fffdff7000000000000000000000000000000000000000000000000000634695193c9d7000000000000000000000000000000000000000000000000000634685585d1c3000000000000000000000000000000000000000000000000003fffb7affffebc
  | 1, 6 => 0x3ffc240fffd080000000000000000000000000000000000000000000000000000000000013401700000000000000000000000000000000000000000000000000000001f000001f000000000000000000000000000000000000000000000000003bdbb7a0482008000000000000000000000000000000000000000000000000003ffc2404cc9080000000000000000000000000000000000000000000000000000003dbf0002f7f0000000000000000000000000000000000000000000000000002102000808080000000000000000000000000000000000000000000000000003ffffff0c8a088
  | 1, 7 => 0x3e13faafa4bfe8000000000000000000000000000000000000000000000000003dcbdfab682f680000000000000000000000000000000000000000000000000039cb97afffffff0000000000000000000000000000000000000000000000000039cb97ae7e3e3c000000000000000000000000000000000000000000000000000000000181c1c3000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffff1c9e1cb000000000000000000000000000000000000000000000000003ffffff149614b
  | 1, 8 => 0xf375f77000000000000000000000000000000000000000000000000003ffffff049600b000000000000000000000000000000000000000000000000000003dba0002f7c000000000000000000000000000000000000000000000000003ffc25ffffd09f000000000000000000000000000000000000000000000000003f50240fe490800000000000000000000000000000000000000000000000000039cb96ae6c3628000000000000000000000000000000000000000000000000003ffffff1c9e088000000000000000000000000000000000000000000000000003e13fa0fa4bfe0
  | 1, 9 => 0x3bd8240efe908000000000000000000000000000000000000000000000000000000048500001430000000000000000000000000000000000000000000000000039cb97a05a281c0000000000000000000000000000000000000000000000000006346851014143000000000000000000000000000000000000000000000000003ffc240fffd6a0000000000000000000000000000000000000000000000000003ffd34affff08800000000000000000000000000000000000000000000000000129820048c9080000000000000000000000000000000000000000000000000003e13fa0fa4bfe0
  | 1, 10 => 0xfb7deb400000000000000000000000000000000000000000000000000388b93ae3e3e3c000000000000000000000000000000000000000000000000003ffffff048214b0000000000000000000000000000000000000000000000000002102000808080000000000000000000000000000000000000000000000000000634685193c1d7000000000000000000000000000000000000000000000000003ffc240fffd0970000000000000000000000000000000000000000000000000000240050014003000000000000000000000000000000000000000000000000002d66ce0b734f60
  | 1, 11 => 0x39cb97ae7e3e3c0000000000000000000000000000000000000000000000000001c804a0480008000000000000000000000000000000000000000000000000001635795597f9d7000000000000000000000000000000000000000000000000003e13fb0fb6bff4000000000000000000000000000000000000000000000000003ffffff04826280000000000000000000000000000000000000000000000000001ec05f05b401f0000000000000000000000000000000000000000000000000000000000000f77000000000000000000000000000000000000000000000000000000000ea496a0
  | 1, 12 => 0x3e9bfaafacbfe8000000000000000000000000000000000000000000000000001211300484b0800000000000000000000000000000000000000000000000000014ad59f51f795f0000000000000000000000000000000000000000000000000001ec05f05b401f000000000000000000000000000000000000000000000000000000000fb7d9d70000000000000000000000000000000000000000000000000039cb97a0482008000000000000000000000000000000000000000000000000002f76ee5be1c7e3000000000000000000000000000000000000000000000000003ffd34a0482008
  | 1, 13 => 0x3f53fe0fe4bfe0000000000000000000000000000000000000000000000000002802820a200620000000000000000000000000000000000000000000000000003ffffffa6826280000000000000000000000000000000000000000000000000039ca870e7e1e34000000000000000000000000000000000000000000000000000000000a200620000000000000000000000000000000000000000000000000000003dbf0002f68000000000000000000000000000000000000000000000000003fffb7affffebc000000000000000000000000000000000000000000000000003ffc250fffd894
  | 1, 14 => 0x3ffc240fffd0800000000000000000000000000000000000000000000000000001ec05505b40170000000000000000000000000000000000000000000000000001ec05a05b401c00000000000000000000000000000000000000000000000000000392a0002628000000000000000000000000000000000000000000000000003ffffff04820080000000000000000000000000000000000000000000000000016bd79f59ff9df000000000000000000000000000000000000000000000000000634685181c1c3000000000000000000000000000000000000000000000000003ffffff1c8a1c8
  | 1, 15 => 0x3ebffbffbfffff000000000000000000000000000000000000000000000000002d66cf5b734f770000000000000000000000000000000000000000000000000000000000134f77000000000000000000000000000000000000000000000000003e13fa0e243e20000000000000000000000000000000000000000000000000002d66cf5b734f77000000000000000000000000000000000000000000000000002942860a6006200000000000000000000000000000000000000000000000000016bd79f59ff9df00000000000000000000000000000000000000000000000000129930a48cb088
  | 2, 0 => 0x16bd79f59ff9df00000000000000000000000000000000000000000000000000108910a40c3008000000000000000000000000000000000000000000000000002d66cf5a720e34000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000063468518081c000000000000000000000000000000000000000000000000000008800a0080008000000000000000000000000000000000000000000000000002d66cf5b734f77
  | 2, 1 => 0x16bd79f59ff0880000000000000000000000000000000000000000000000000039cb97ae7e3e3c0000000000000000000000000000000000000000000000000039cb97aa7a2e3c0000000000000000000000000000000000000000000000000039cb97ae7e3e3c00000000000000000000000000000000000000000000000000000110a0002008000000000000000000000000000000000000000000000000003943970e763e340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fdbffaffebffc
  | 2, 2 => 0xfb7dff7000000000000000000000000000000000000000000000000000634685000000000000000000000000000000000000000000000000000000000000000048490800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffff4ccb08800000000000000000000000000000000000000000000000000129930a0082008000000000000000000000000000000000000000000000000003bdbb6aeecb6a8000000000000000000000000000000000000000000000000000000000fb69ff4
  | 2, 3 => 0x3fffffffffffff0000000000000000000000000000000000000000000000000001640550534017000000000000000000000000000000000000000000000000000000000597d9d7000000000000000000000000000000000000000000000000003ffffff5dff9df000000000000000000000000000000000000000000000000003fffb7ae7e3e3c000000000000000000000000000000000000000000000000003fffb60ffffea00000000000000000000000000000000000000000000000000016bd78059ff9c0000000000000000000000000000000000000000000000000000634685181c1c3
  | 2, 4 => 0x3f77fe0ff7ffe00000000000000000000000000000000000000000000000000001ec05f0480008000000000000000000000000000000000000000000000000003ffea70fffdeb4000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffe0fecbfe0000000000000000000000000000000000000000000000000003fffb7affff088000000000000000000000000000000000000000000000000003ffffffb7b6008000000000000000000000000000000000000000000000000003ffd7dfffff088
  | 2, 5 => 0x3ffd7c0ffff9c0000000000000000000000000000000000000000000000000002d42cf0b720f74000000000000000000000000000000000000000000000000003ebffbf59ff9df00000000000000000000000000000000000000000000000000000159f000295f000000000000000000000000000000000000000000000000003ffffffe7e3008000000000000000000000000000000000000000000000000003ebffbffbfffff000000000000000000000000000000000000000000000000000002cb50000f77000000000000000000000000000000000000000000000000003f77ff5b736f77
  | 2, 6 => 0x3ffffff5dff9df000000000000000000000000000000000000000000000000003deecf5f7f5f77000000000000000000000000000000000000000000000000003ffd7dfffff9df000000000000000000000000000000000000000000000000003f77ff5fe4bfe0000000000000000000000000000000000000000000000000002d66cf5b734000000000000000000000000000000000000000000000000000003ffd35affff89c000000000000000000000000000000000000000000000000003ffffff5dff088000000000000000000000000000000000000000000000000003fffffffffffe8
  | 2, 7 => 0x3fffffffffffff000000000000000000000000000000000000000000000000003fdbfe0ffebfe0000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000000000b334f77000000000000000000000000000000000000000000000000000003dbf0002008000000000000000000000000000000000000000000000000003ebd79ffbff9df000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffff45e381c
  | 2, 8 => 0x39c915ae7e381c000000000000000000000000000000000000000000000000003e9bfbafbebffc000000000000000000000000000000000000000000000000003ebffbffacbfe8000000000000000000000000000000000000000000000000003ffffffffff9df000000000000000000000000000000000000000000000000003defdffe7e3e3c0000000000000000000000000000000000000000000000000001c805a05a001c000000000000000000000000000000000000000000000000003f77ff5ff7fff70000000000000000000000000000000000000000000000000000ac01f01b401f
  | 2, 9 => 0x3ffeef5fffd080000000000000000000000000000000000000000000000000003ffd7df5dff9df000000000000000000000000000000000000000000000000003ffffffffebffc000000000000000000000000000000000000000000000000003dcbdfaf7e3f7c0000000000000000000000000000000000000000000000000039cb97a45e381c0000000000000000000000000000000000000000000000000016bd31a59ff89c000000000000000000000000000000000000000000000000000003da00002f60000000000000000000000000000000000000000000000000003fdbffae7e3e3c
  | 2, 10 => 0x393a0002e3c000000000000000000000000000000000000000000000000003ffffff5ccb9c8000000000000000000000000000000000000000000000000003ffffe0ffff080000000000000000000000000000000000000000000000000000000000fb7d080000000000000000000000000000000000000000000000000003d67df5f777f77000000000000000000000000000000000000000000000000003ffffffb7b6f7f000000000000000000000000000000000000000000000000003ffffffe7e3e3c0000000000000000000000000000000000000000000000000016bd79f58cb9c8
  | 2, 11 => 0x3fffffffffffff000000000000000000000000000000000000000000000000002d66870b734e34000000000000000000000000000000000000000000000000003ffffffffffebc000000000000000000000000000000000000000000000000003fffffaffffffc000000000000000000000000000000000000000000000000003fffffff7f7f7f000000000000000000000000000000000000000000000000003ffd7dfffff9df000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 12 => 0x3ffeef5fffdff7000000000000000000000000000000000000000000000000003f53ff0ff6bff40000000000000000000000000000000000000000000000000001ec04005b40000000000000000000000000000000000000000000000000000039cb97ae7e3008000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000000000fa49fe0000000000000000000000000000000000000000000000000003f76ef5ff7dff7000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 13 => 0x3ffeef5b7b4f7700000000000000000000000000000000000000000000000000169979a59eb9dc0000000000000000000000000000000000000000000000000016bd79f41e381c000000000000000000000000000000000000000000000000003def97af7f7e3c0000000000000000000000000000000000000000000000000000000100120814000000000000000000000000000000000000000000000000003fffff5ffffff7000000000000000000000000000000000000000000000000003fdbb7affebebc000000000000000000000000000000000000000000000000003ebffa0fbfffe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 368 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 368 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 368 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 368 then wireAt i else 0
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
  | 6 => 211
  | 7 => 175
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc73a349da96a853159870ac30bfb8249
  | 6, 0 => 0x48bfad1f482f817746f8474e46c1b2c845701e22446a564443b89a5d417c5d4240fb2d0a3f8b2cfe3f313b653ebf5c103d7b1e3a3d4cb9023d3209773c3ea6853c394efb39b36bea37ee6b11371fff3136287075344e166f30b17a1b2df8a9bb2c05dd8b2bf0eb492bac739c2ad82ba32a4abc0b26833e65253f8be524c51141228dce74223769d3213fea012039fdd71fe205301f601c511e8569621dd2e05f1d7550671bdc203c1b30be7f1b086a1c1a3d0b5f19b9c868178028051658ec56153315f214c746c714887efa1411bdaa13b13c8e1274662d126c23b30d8687440d7be6840ce919930c5be1980a533d69088b9c3705ecc2ee05eb79380115eb39
  | 6, 1 => 0xaa939139a99d6bb8a85bc329a8251c4ca70aed3fa5d0888ea4c46b8ca24d3e86a190249aa1745b989ed629319dccd3d09d1ecbc39c8fa01699fd434d983f16299794217292db9ffa90fb2869902d5b0c8e6a85208d52ba738ccf16f68bc0dc318a7a9a9d88d6051288b703e688ad1ada8614974684689b4d8341e6cc807da9b37de26d157d3586167a2269da78b944807751c4e17603a2dd73fbe2cc736c3eab71c71b6c6ff442ca6fa458616ed9c95b6c5e9d666c375dea69f194fb69904ec9684ea6b866c490a26624a08364f83f645d3edab75c173fbb5a75721d5a2cc3f458d7e68455e27372506d52fe4fce462c4f852c6d4ccd68b54bfbcd8a4ae1d105
  | 6, 2 => 0xe6527f1ce59a4bdce4e004dee4db98e8e458c67ce319d0ffde3480bcdcf7b9f8dcc9e4eedcb029fddb2c04c2d78489b0d5dcd35bd454066cd45296d2d2303464cfd29977cf57e870cf2c69f5cf171212cf104267cef40486cdef7705ccd7abf8cc3c097fcb9f62becb7a0fdfc89d7b8fc6fa342cc6d23c35c5627f99c463bb14c4374b3ac2c2898fbebd2cbbbd47c05ebd15572dbc2067d6bbf07120bb8a5aaab9720104b9719e2ab9653685b95247afb92f5c87b574c2ceb53b688ab2003480b194ccd3b0b62913b0414e66b03b1c5fb0167aacafd73875afcd8ea5afa67aadaf81c9c5af4f6175ae651889adc5e519ad81abe0ad70f268acd99b96ab94a992
  | 6, 3 => 0xffe602bdfd76da79fb6d2ecff9963cc4f943fd5ff82d452cf61649e1f3c7c120f36d449cf1582cd2f14e522ff07657baef8bcdfbef6b2279ee12c54dec6f887bebb11d6bea72c138e8197b1d
  | 7, 0 => 0x5a24f22f59bf3e13595bb8d458871ddb563d6c9d55e7a0d6559741d6538ed0be5310cae8526f455b51529dc450d632f74e31041e4def43ed4d2f3c8a4cfebf194b8b4c2a4b550f7147e56217479295b946d95771443331984125de8a40fd5c89400015073f1911403d628f123c05e1c63b9517d9375c328c36c151b13578c84e33513a602cbbaac62563fe19250869ae25029ba324c4815c24bad1af23bebf212358f6eb21da3c20212bd5321ed943511dbf2e791c91f0b519570811186b8f5c17a485a0169ead13167ebc1d161ad833147387c8131d3b54122bc8a90f88aeee0f52f7e70dbed9ef0ae68dfb05a02dba0402104d03490f6b0346c6ec0122554d
  | 7, 1 => 0xc09467eac08ae272c088584abfb0bb14bb5f66ffb95ca379b8b93da7b7aa7e56b6e02c80b37b151bb158ad0fb14a7c74b0bd8805b0316723afe37ca7af0a244eac584a90aa7319c3a6ea9da8a5312b42a42a80b8a3dc3944a3bebdf8a0e18795a07a6a93a022680c9de491ff9dd97e959b2c66e997941ecf96f519d9966e67f094ffe11f91ffdd0791869cbe911bcb618ff96af68a713de385cf5b4385a3bc0f84613cd4831991368302b3d67dc3c7c379ff8fe97858dcaa77d5519e6f1f7e7a6c96dad26bf88c416bee9c076986998d6608c4136430b85d62125aeb61b0ce8d61279f2a603fd0126001d5a75eec2d245e4f53365e4e7aea5bcd8fcd5ab5abb1
  | 7, 2 => 0xff33d146fee73185fe971ab2fcd4c3e5fba0a51cf9554771f303c3f4f29bf981f071128bf05ab396efb5a3deeee8ad45eeca28f2edbd194fec23b66cec01c0ebebf3dd49eaac3b0be8f3ed30e7311744e3412cc1e010dfbade7c5035dd21c15adccedae9dc5b1b28dc06615adb7c6105db4ac3adda5e734ed982c8fbd916e5cfd7fdd228d7ca020fd71460e3d6a4388cd2b37aa2cdc8ba32ca94fea2c87c4895c708d5a6c68acfd0c4cca2acc43bc065c3827a75c3101f35c0a94172
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x108100000000010810000000001081000000000108100
  | 6, 0 => 0x2000000000000000000000000000000000000000000000000000200000000000010000000000001000000000000000000000000000000000000001000000000000200000000000020000000000002000000000000200000000000010000000000000000000000000100000000000020000000000000000000000000000000000000000000000000000000000000000000000000000010000000000002000000000000100000000000020000000000002000000000000100000000000010000000000002
  | 6, 1 => 0x2000000000000200000000000010000000000001000000000000200000000000010000000000000000000000000200000000000000000000000002000000000000000000000000020000000000001000000000000200000000000010000000000001000000000000100000001081000000000000001000000000000000000000000020000000000000000000000000000000000000000000000000001000000000000200000000000020000000000001000000010810000000000000020000000108100
  | 6, 2 => 0x1000000000000000000000000010000000000002000000000000200000000000010000000000001000000000000200000000000010000000000001000000000000200000000000000000000000001000000000000100000000000000000000000002000000000000200000000000020000000000001000000000000200000000000010000000000000000000000000000000000000000000000000001000000000000200000000000000000000000000000000000000100000000000010000000000001
  | 6, 3 => 0x2000000000000100000000000020000000000001000000000000100000000000000000000000000000000000000100000000000020000000000001000000000000000000000000000000000000000000000010810000000001081000000000000001000000000000000000000000000000000000001000000000000100000000000000000000108100000000010810000000000000010000000000002000000000000000000000000000000000000000000000000000200000000000020000000000002
  | 6, 4 => 0x10000000000000000000000000000000000000010000000000002000000000000100000000000010000000000002000000000000200000000000010000000000001000000000000100000000000000000000000002000000000000000000000000020000000000000000000000000000000001081000000000000002000000000000000000000000020000000108100000000000000000000000000010000000000002000000000000000000000000000000000000000000000000000200000000000020000000000001
  | 6, 5 => 0x10000000000002000000000000000000000000010000000000002000000000000200000000000010000000000002000000000000100000000000010000000000000000000000000200000000000010000000000001000000000000000000000000020000000000001000000000000200000000000010000000000002000000000000100000000000020000000000000000000000000100000000000010000000000001000000000000200000000000020000000000000000000000000200000000000000000000000002
  | 6, 6 => 0x1000000000000000000000000020000000000001000000000000100000001081000000000000000000000000000000000000000020000000000002000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000002
  | 7, 0 => 0x1000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000200000000000020000000000000000000000000000000000000020000000000001000000000000200000000000020000000000000000000000000100000000000020000000000002000000000000200000000000020000000000001000000000000000000000000010000000000002000000000000200000000000010000000000000000000000000100000000000000000000000001
  | 7, 1 => 0x20000000000001000000000000200000000000020000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000200000000000010000000000000000000000000000000000000010000000000001000000000000200000000000000000000000001000000000000100000000000010000000000002000000000000100000000000020000000000001000000000000100000000000010000000000002000000000000200000000000000000000000002
  | 7, 2 => 0x10000000000002000000000000000000000000020000000000002000000000000100000000000020000000000002000000000000200000000000010000000000000000000000000200000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000002000000000000000000000000020000000000000000000000000200000000000020000000000002000000000000200000000000000000000000002000000000000200000000000010000000000002
  | 7, 3 => 0x20000000000002000000000000100000000000010000000000000000000000000000000000000000000000000002000000000000100000000000000000000000000000000000000000000000000000000000000002000000000000100000000000000000000000001000000000000000000000000020000000000001000000000000000000000000000000000000002000000000000100000000000020000000000000000000000000000000000000010000000000001000000000000100000000000020000000000000
  | 7, 4 => 0x200000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000020000000000002000000000000200000000000010000000000002000000000000000000000000010000000000000000000000000000000000000000000000000002000000000000200000000000010000000000000
  | 7, 5 => 0x1000000000000000000000000020000000000002000000000000000000000000020000000000001000000000000100000000000000000000000001000000000000000000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 605 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 605 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 590 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 590 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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

def target (x : Fin 6 → Bool) : Bool := (16927035011658991752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75547__k10_aux

theorem PEqualNP.Outside.V_meta_75547__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035011658991752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035011658991752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75547__k10_aux.upper, PEqualNP.Outside.V_meta_75547__k10_aux.lower⟩
