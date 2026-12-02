import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126039__k10_aux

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

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf0a0a000f0a0a000f0a0a000f0a0a000f0a0a000f0a0a000f0a0a000f0a0a0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccf00000ccf00000ccf00000ccf00000ccf00000ccf00000ccf00000ccf00000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0000000f00000fff0000000f00000fff0000000f00000fff0000000f00000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xccf02020ccf02020ccf02020ccf02020ccf02020ccf02020ccf02020ccf02020
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfff0a0a000f0a0a0fff0a0a000f0a0a0fff0a0a000f0a0a0fff0a0a000f0a0a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff00000ccf00000fff00000ccf00000fff00000ccf00000fff00000ccf00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfff02020ccf02020fff02020ccf02020fff02020ccf02020fff02020ccf02020
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (4, 20), (9, 13), (12, 13), (29, 13), (16, 20), (17, 21), (28, 20), (29, 21)]
def r1sG : List Nat := [1, 4, 4, 9, 12, 29, 16, 17, 28, 29]
def r2sG : List Nat := [5, 5, 20, 13, 13, 13, 20, 21, 20, 21]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [32010878125317]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00033003300c0c0c0c22222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8338cdaa9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1038ffebb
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 20), (6, 22), (10, 26), (14, 30), (16, 20), (18, 22), (18, 26), (28, 20), (24, 26), (28, 30)]
def r1sG : List Nat := [4, 6, 10, 14, 16, 18, 18, 28, 24, 28]
def r2sG : List Nat := [20, 22, 26, 30, 20, 22, 26, 20, 26, 30]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [30906820858900]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc38ca2c6e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff4caef6e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (4, 20), (7, 5), (6, 22), (7, 23), (9, 13), (10, 26), (11, 27), (12, 13), (15, 13), (29, 13), (14, 30), (15, 31), (16, 20), (17, 21), (18, 22), (18, 26), (19, 23), (19, 27), (28, 20), (29, 21), (24, 26), (25, 27), (28, 30), (29, 31)]
def r1sG : List Nat := [1, 4, 4, 7, 6, 7, 9, 10, 11, 12, 15, 29, 14, 15, 16, 17, 18, 18, 19, 19, 28, 29, 24, 25, 28, 29]
def r2sG : List Nat := [5, 5, 20, 5, 22, 23, 13, 26, 27, 13, 13, 13, 30, 31, 20, 21, 22, 26, 23, 27, 20, 21, 26, 27, 30, 31]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [16557350913285]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 14
  | 5 => 70
  | 6 => 26
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf3cf0c7aebfbb56bcbc89c4eca93ee138d18af3588cd454e7903b0306950486a58d4ea9e56f60dd545d37f8d2b75ada529588372227003ba
  | 5, 0 => 0xeea19148ea902df2e96f84dfe743f508e5647722e2870527e05b7550de2a5e55ced2532ace52c4facd39c9f0bf55ea1ab9aca26cb41bdfa3b401ba48b13857dfac12b6d8a9e72701a55e3c6ba3a4acb0a09c79bd9d0fb1089acea376906efd648b2aac9d8aaaef80887f5fa9867e5540829cf62f7f95d5887ddddbc87bcf2fcb6f7226a56c6f13c16c6d7dca65463a1e65168de864d175ab5f84236f5e2e0e30599be9b258ee850b584d6a3b56f60dd553a6b7795192c0e7518966644f6731104aa0e6ac45c913603d3b006339ccab94365280ab2c0e991a2bfe5f4f27b9bfe12515df9720f514d618ebec0b170d0f42142c985d1302018505f0395405ea80fa
  | 5, 1 => 0xffde325cfc8b13baf9777f19f2c4d105f178adaaf16e564e
  | 6, 0 => 0xf178adaaea902df2e39fa026e269044ad5d7a2ceceef2316b98e8086b41bdfa3aacb8ff0a78f0814974979bd92b4184b7f26f0c76ad88ac662f72036599be9b2569c8b90564c93562c356191258c480e1f16380d170d0f4214e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8888ff00ff00f0f0e0e0ff000000ffff0000f0f0a0a0cccccccc00ff00ff
  | 0, 1 => 0x333333330f0f5f5f33332222f0f0f0f0ccccddddf0f00000a0a0a0a0ff00aa00
  | 0, 2 => 0xecececec0f0f0f0fffaaaaaaaaaaaaaaffffaaaafff000000000ffffffffa0a0
  | 0, 3 => 0x5555fff0fff0f000f000fafaaaaafcfc000055555555ff00ffffeeeeeeee
  | 0, 4 => 0xfc00fc00ff00cc0011111111505050500000aaaafff0f0f0ff00f00000ff0000
  | 0, 5 => 0xffccffccffaaffaa00ffffffffffff00fffff0f0ffffeeeeafafafafe0e0e0e0
  | 0, 6 => 0xffffccccfcfcfcfcfafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4860494182051440628140c608f40c604e40c630d40c630b410a04940c808140c608140c608740c614140c408140c20404
  | 5, 0, 0 => 0xcc049014318a04950c4318054364c05450cc601014318c5c150c405459463143d150c1516014320c05454c320c05530c6301518c0494543546301510c28151530c63075
  | 5, 0, 1 => 0xe2101514384c05450de181254330152050c43143d4318c05f50de74151433143c050c6054594319c301519b30151400c608140c630205530c605650c430125431816965
  | 5, 0, 2 => 0x4c6301454630169150c6601594318c06950c6328054388605450e7301515218c05450e630151530c630f50c631a3d4430151150c6301954c05401150c630191463014635
  | 5, 0, 3 => 0x181516454330150054c310c054310c05a50d510c05530cc04050cc05a0143181a56564c054456c10c05450c650f596b18a05450c60495946301511540318c056a0c63015
  | 5, 0, 4 => 0x18c601454330152d50c6081514318c24f50c430151530c60815
  | 6, 0, 0 => 0xc6c4c054600318c50f500318c049500318c60150c6301511600318151650c631d05460c630151660c6c0c05460ef18c054600318c05450130c6301500318c05a50c631805460ee18c05460de18c0546
  | 6, 0, 1 => 0x310c05450033015005c8318c05460c630a05460c610c05460c630150064c318c05460063015115b0318c0546ac318c0546
  | 7, 0, 0 => 0x318c0545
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
  | 0, 0 => 0x3c94a3f03fc0cc0f0e3f00800fff2003302c2803cd6e00fc03f
  | 0, 1 => 0xfc3291ccfd3d7fc32107303e3e03cdefb300800880b0a3f02d40
  | 0, 2 => 0x8bcf6e0cfc1c1ff2b5a6acad69fffb5a7f00800000dfffffec28
  | 0, 3 => 0x4a5bf03ffecc0f803bcad69cfc2001535296fc0fffeafbdf9
  | 0, 4 => 0xcc0fe03f03d80541081910121600095a7f03e3efc0f8000fc000
  | 0, 5 => 0xffcffe3fcbfe903fdfffffffc0ffff8fbfffdf9bbfb7a6203c38
  | 0, 6 => 0x3fffdb8cfcfefbbcbf7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3cc6c3ca3fc0cd7f9ffca3180fffc6d335fe7ff3cc6c035c03f
  | 0, 1 => 0xc3393cca01800c3393f35fe7ff3cc6c335f034892b9afca3fc0
  | 0, 2 => 0xfbeffecca0180fbaffaeacaf6bffffffffff1b4000392fffffff
  | 0, 3 => 0x3ffffffc00f903bdff7ffffc6d1535094f28ff2fefbffb
  | 0, 4 => 0xf28ff03ca31800410011115014000392ffffffff28ff0035c034
  | 0, 5 => 0xf3cffc3eebfeb0d739fffffff4fffffffffffffbbabfaf25be7b
  | 0, 6 => 0x3fff1b4fffffffbdff7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 25
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe6c98835de766b04dc94bc9bd8f0e129d50d9a65d33acc35a53c8c18989ce8d792b4184b8f9570a77f482aa17f26f0c76ad88ac66aba946b52b9fb64472e25f7441fe1cb433f09702f7dd14f266f74b71f16380d14e17f6b0df3a9c508417fda004cc024
  | 6, 0 => 0xc3e14ac6b762f0af9dcd98c68fd54a877f5dffb934b0cb8f21a8620b202fbf561e29e5df
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8d1e64
  | 6, 0 => 0x151
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 70 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 70 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (4, 20), (9, 13), (12, 13), (29, 13), (16, 20), (17, 21), (28, 20), (29, 21), (24, 56), (25, 57), (28, 60), (29, 61), (33, 37), (36, 37), (36, 52), (40, 56), (41, 45), (41, 57), (44, 45), (44, 60), (48, 52), (48, 56), (49, 53), (49, 57)]
def r1sG : List Nat := [1, 4, 4, 9, 12, 29, 16, 17, 28, 29, 24, 25, 28, 29, 33, 36, 36, 40, 41, 41, 44, 44, 48, 48, 49, 49]
def r2sG : List Nat := [5, 5, 20, 13, 13, 13, 20, 21, 20, 21, 56, 57, 60, 61, 37, 37, 52, 56, 45, 57, 45, 60, 52, 56, 53, 57]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [32010878125317]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x232bb91
  | 4, 0 => 0xf94610508299ae2e
  | 5, 0 => 0xe335c3d3d56418a179ad02ed788d028530ead967
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cf333222233332222c0c0c0c0c0c0c0c3333000033330000cc00cc00cc00cc03333333300000000cc000000cc000003030202030302020
  | 0, 1 => 0x3030303030303030000cccc0000ccce222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2615424304
  | 5, 0, 0 => 0x2438a5241585264355235895245875
  | 6, 0, 0 => 0x243585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf07031fcc7fe90c6ccdbc03fe00f8fce3ffc000000fc80003320
  | 0, 1 => 0x3ce4cc90ff007f0c6aa9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5070f1fffffff5d7cfffeb3fc4af8f0e3fffc00aa8f00175f3ff
  | 0, 1 => 0x28a0c0005300ef1ceabb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5eee4dae3c1d732782e51cd76e6845d672a002a653667d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x15
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 24, 26)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (4, 20), (7, 5), (6, 22), (7, 23), (9, 13), (10, 26), (11, 27), (12, 13), (15, 13), (29, 13), (14, 30), (15, 31), (16, 20), (17, 21), (18, 22), (18, 26), (19, 23), (19, 27), (28, 20), (29, 21), (24, 26), (24, 56), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (33, 37), (36, 37), (36, 52), (39, 37), (38, 54), (39, 55), (40, 56), (41, 45), (41, 57), (42, 58), (43, 59), (44, 45), (44, 60), (47, 45), (46, 62), (47, 63), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [1, 4, 4, 7, 6, 7, 9, 10, 11, 12, 15, 29, 14, 15, 16, 17, 18, 18, 19, 19, 28, 29, 24, 24, 25, 25, 28, 28, 29, 29, 33, 36, 36, 39, 38, 39, 40, 41, 41, 42, 43, 44, 44, 47, 46, 47, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [5, 5, 20, 5, 22, 23, 13, 26, 27, 13, 13, 13, 30, 31, 20, 21, 22, 26, 23, 27, 20, 21, 26, 56, 27, 57, 30, 60, 31, 61, 37, 37, 52, 37, 54, 55, 56, 45, 57, 58, 59, 45, 60, 45, 62, 63, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [48503855645972]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 204
  | 6 => 789
  | 7 => 398
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb8c540eb948d2a1b5d5b4e4a5304dd912d6cdb44
  | 5, 0 => 0x50871c234fadcce64e8500cf4b2650964b0ca01a4904e7a047dd1c244598685344a657414497ae97447395f443e8520f4378ec29415425b44139eabd3da537873cf59fa73c56b5ea3aaeefcd3a2b32123958e9cf384e3a283747db9133f23058331ab394330ca91932aae0a7325484de2eb1613e2b76eca22b200dd12afa8a4829fdad66294a8d542843a3fb2800eddc27a7540b2476563323c91be9224bacab219d28e7202215df1dd65f851d99971c1c0f25e919693d1d18d796d1162aec5c145fff211404deb811baa74c119a03aa10b6034d0f1501bb0e367a260806491005b8e6ca054b2314046bd7530375ae9f0351d1ce0265768b00fee36600dca614
  | 5, 1 => 0xa7c9b119a399de96a2ff1743a1896b299f0fc1089e1ffec29e09a7f49df4154c9c5dc4679aaf921097e822dd974320d19425109192637f699234dbb79107709f8fdeca818e2b02e08d8165b98d4c2fae8c7cfd6489c37f918559175385276cae828f06a3819a332980f48cce80065f947d4f84c87d2b8e067d073ca57b804df876cb40437560da4c73f521d572b0a9cb71991a44717992806e5221a16e007a3b6c43058a6a42dc906a0153b26889ec4667e7bc4f6608f0c265b202d76569ecee635c2a6b6103cfd15f5389eb5eabbf6f5d4f4b2e5ca386315c0619de5a3b2ca359df37c5564825d155cdf39a5594cd86550b9da95404387f53d5a37a5102fd29
  | 5, 2 => 0xf380647cf00f5822efc3e66eefa70195ebb2346beb87d5d0eb2736c9e8ba8200e7ccd07ae6523825e6102debe5771313df276c05ded4d992ddcb889ddc21711bd77db476d77b91e7d7520407d6899817d500da7fd4e92906d405a30fd3ec466cd2be6f87d238782cd21dff70d20368e4d0cd1a5fd054eac0cf801ec6cedb5324cdb5318bcd94e40acba49ca0c95415a4c939d439c5238176c414f94dc401210bc3cd72aec30cef51c251f26fc15b7b7ac0870534bfed5117beda7ff6bc19cc2bb9defa86b7fb81b6b6f2f111b6d2f4b4b3522183b23be7e6b1722927b0253677ac6f3d3cac44a20eab23472daaf22fd2a9c4c4baa9949e54a8caf615a7fed1d9
  | 5, 3 => 0xff36a4e3fecb29bffe147330fd9dbea7fd3d8479fbf6abb4f983ce40f7d0bc2ef6478248f61d5d3cf4dda380f40812b7
  | 6, 0 => 0x13df56a013b13c8e1312ecc613115dd91308f5b91305c50112e4e49812d28b1a12a8bcce12865704124c5a8312172755119a03aa1182c6e91165e16110449474103477ae0feca8e60fc5ca4e0f39231c0ee9fff00e5222a80e11ba3c0dc19a3a0db727de0d9ccffb0d5babb30ce919930c676d090b5c9e590b1419d90b0f9f020a5b29360a51fbae0a3edfed0a37fac909edd58508e5298e08a714d3084d7e8007eef2830754094806fa354a06e984f906b6b95906974e470629e3f605e4c06f0573298d0567fa51051e2e2c04ee497a034976e803413e1503004c1902d338cd02be7c8f02b0a1d102aa84e102a877cd01eda1a001770a7300ea61a60045c762
  | 6, 1 => 0x27a7540b2791efa1265652fe25d3d7df24f7ed0f24b41ebd246f37c6241b04b323fdbfd123f30f8223ca24ee2352cdb522e6249122e5baf6228dce7421107050210d82f720ee227120d54d321fe205301fd586631faca7e11fa76a351f11a54f1ef70ec31e6c83fa1e2327cd1e0a2fbf1dfc4fb01df766ad1da9ff4c1d815c911d7550671cef07261c44150a1bb968751b8d8d871b804eff1b1e7a201abd9dc01a3d0b5f19b7757918d450f918ad19f318a2887018917f9418667dc9185ae160181928c2180126b8178f9dc81788ef5016c4e32b16a8c414169bf8971675fec315ff4f9d152b19b514cd083e14c5e08914403723142861a113e9ada913e23a6c
  | 6, 2 => 0x3e12c7723db78e6c3d9545a13d292cba3cc5e1b93cac84333c74589b3be520053b3a508c3b1005903aa1aa6a3a7f4ed939feb9dd39ee3c1338b4222d384de50e3806e7e337ef5911373f3ec33710c81937085ff936a8270e3682f7d336419409363fc54d3629af92361a740f35e95c4c3582312934ef611e34d58062346fa32d33cd00b333c91f573395cf303385f826334cda4d322057b63216e77831ffc3f731e334c43149310a310afcac304cf1e33003045b2f8b98402e4dc3a52df2d40c2da709172d4599c22ceb62442ccee7532c3375952c02a5fe2bc998c72b8ad2742b5f9e7a2ad82ba32a9101a72a68b8562a44c0c92a2941c2296764912842aab2
  | 6, 3 => 0x51af8c1e51a7e82b518f293a518ce16f515f7d32509481e44fcce5404f8a3cb44f5855754eb0c7724e6822964e63b4894e47e56f4d96b5c94d8440ef4c8c6d3f4c4ad1124c32b65c4be4637b4b60c7774b08190f4af29064495b6f674953456348bfad1f4872a694486933b647f6dbed479e198d46b73ed8469c5f25465d31f045d333c344c1e7d3446637554438b24143a6d47543a4ce5743611f164357dbe943575b694311031b424d1f39422a291e421d8d7541d93827419e1923417c5d42417ae7e740fb2d0a40f5df2d40f3b5ac40ee716640e81f6040dbef8c40d12eb840437f4a3fddda9a3fa021c53f8979b43f658dc73f313b653f11611b3e4e5651
  | 6, 4 => 0x6a41252269d29980698d16a6691f115e689eda7667b5e9b66797fc2867848dec670fc65466d3900e66a4ac76658297b76539ae46648ea24e63eb98e063e357fa6335b28362c2ccc962ad9431628562b16215f55361b6f8ac6186cf606175c9e860e58bdf6065046660649ab0605add076058ae2e603fdd456018d5cf60050ef15f7c47355f7b3e8d5ef9a1e55ef768e45e8da9895da9a92c5da62f275cc760535c4e2ac45bda7d1f5b540f715b3e9c8f5ad097475a56ee1d59606bb05931249a58ec8b5b58e4233b58b161ee5896ffd458017ea857c88997578562665708dc3d5697767c55ff2e375597600d5532c42f55178715538a35da532a81d7527ccdf0
  | 6, 5 => 0x828fed9b828f06a3827f83dd80d5b09b8041186a80004ef87edd58257e80a88a7e6b005c7dd4c7e17dce3af67d308eda7d1967d97cc7b8407c9ddea87bf5a1917bdfce387ba061757b804df87ae0c2057a67c9f279a44cd9796125a878c1b50e7891b1e478684e6277dda36877daf17977ce9f7a77b7c638776db15b7611a2df760b20f27603a2dd75d742a0758c4baf74fcc20174e96a3d7452eaad72ba8240722375c472066a1f71fe05ed71bccea571ac95c3718d17287183ab2f70eed7f470e1522b7043e5d87032209c6f6877c96f2dc9df6d11c6576ca96ae46c75bc876c173d306bf7dfed6acd02376aca05646a9ddd186a85f1cb6a74f2846a4ef8b0
  | 6, 6 => 0x984f4b6e97680ef1967933609669b5ff95826379950e821f93ff3906935f6e719350dccd933784ad93373ad593346ca693157a5292f9ae4292b76db6928c0e32928a7379924e3f009227c8cc92157158920de3de920a199591d0016991b1507e9180cfe5915e549890fb286990857e2090751a53903926a68fbe19f28fadb0348f80f1fe8f6a7ab58e9d47588e4e62f08e1f5cec8dd203c08d2051f08ccae75c8c9621f18c50b5c68b6da3778ac8737d8a7a9db88a4f9bed8a1a44dd899ea64688a51e9d888a4536884f57a2882680ef87347efa8731d6b7870de19f86ac546e85bc2eb1858cd2d18577d8858575342884c9baf4849fcae6846f005e8408a2fd
  | 6, 7 => 0xac472fcaab80eccbab0dc064ab05e902aab9a7a6aa97474aaa939139aa7ce676a9bb98f1a98e52bca8cc5a0fa8c0c2e9a89c4f66a8255610a813889fa76b4f4da750f76aa73deb49a6eaaadba68f57dba672a7b1a651a406a65095b0a63d7091a62f3de2a538771fa4d93d1aa406231da317abf2a30cf008a306ec2da2d4afa7a26028aca0e9fd23a0bf9eaaa078558ea077f2d7a06fa8c19f439daf9f39f7ff9f2eb7e69f18498f9efdaaf79e6c565d9dfd1bd19db3a9d39da346aa9d85ed599d44baad9c8d6c9a9c72a3fe9c5150c19c18e74f9bdd91c59bce09ba9b5bb1f19b1533cb9a8bc5439a7559129a6cd13e998bb42899179fc898e8d47d986c3047
  | 6, 8 => 0xbf7654e6bf3863ecbf2ffbccbf131bf8becfc2e1bea0557ebe9dade6be8bda16be74c352be5fd70abdd26a4ebd661093bcf80b4bbc0c403cbac497bfba62f125ba5251daba4d0256b9a1b450b9720104b944f842b8f3a84cb8ce435ab8679c3bb8205c29b7d7aa90b7d4727fb7bc51e7b77fc725b75e26bbb7323d45b7029cadb6f2f111b6db23feb5f971cdb5c73723b58ff299b53b688ab4be85ccb4686c21b369e4f5b354387ab34d8d02b332886db2614162b22ac669b1e4efa1b194ccd3b09b9061b0790a9ab06f4629b0502006b04fd04ab02a2632b003443fae7a07f8ae4f062dae1a8a93ade2b5cdada61f2ead81abe0ad7e5da4ad437eb0ad30f568
  | 6, 9 => 0xd1adc1ced139a9afd0654eeacf801ec6ced14e85ce978d00ce8f36dcce24143bcdb5318bcda1faddcc90497ccbce7048cb975c33cb7a0fdfcb5c187fcb0f3c3cca4f699fca2c631eca011952c9ea9cccc9842607c947f882c8bad58ec8afae3fc87d69bec8357b33c803b5f7c7807e31c77b2eadc75cace6c6fa342cc6efaa1ec660c4d6c621d4a3c5da9c46c5ad6535c582ca07c56975efc4d78a53c474c93ec4730332c464d16cc4630271c416c343c401210bc3ef848ac3db5c70c3c4356fc346ea28c34137aac3372293c32e2226c3248b03c22655b0c206fc39c1969878c1610a85c15b7b7ac152b6cdc0d37634c0c020cbc0a122a0c04eb674bfec80b1
  | 6, 10 => 0xe7480676e6fc3b81e64094aee5ee6b45e557d868e51c3929e51551c6e50ae659e4ec07f4e4e75cafe4ae5858e44e20b4e44e1440e3ef8843e3d77857e36a4b83e34e74c9e3128638e2e9b739e2923d9de2417a22e1c3edb6e112c699e08bcb3fe0508694dff0256adfacfe39de609f6cde4f6cbbde29ad41de26ca0add9663e9dd77a033dc67067bdc3aed60dc049fe3dbc2fd6ddbbbbc27daf02c62daaa069cda499838d9faecedd9bbff7fd8f90c96d8f58235d8bdf00cd854acfdd852c547d847fa4bd76bb5dbd753a2bad6985041d68fbe69d660aba2d6443990d5e459e1d5773a0dd500d448d308c89dd2cf6d85d2b65212d2a5f73fd260218cd228ce82
  | 6, 11 => 0xfa4b1197fa48e816f9fa5aa8f9ab4702f93847edf92f65fcf8cfc7b4f859bc6ff7a388bbf7751f32f771d5aff760f6a9f71a13bff7198568f7032598f6b5bc52f6af865bf675da86f5ad2c0ef48d8363f3dbc2fef380647cf36d449cf36537fff29c8e57f237bfbbf2158906f2095497f19531a0f1494e53f0c67649f0b9b9e0f0666687efa703a7ef594c6aeebc20afeea7e7deee3f0278ee2d6990ee1eed6dedea070ced899b62ecfd23f0ecd458fcecb12c2eec452a34ec41d777ec1879e4eb7f9cfdeb5cccebeb13a4a1eafe40eeea8f8fe2ea72c138ea012874e9fc6f8de9eb5911e947ae2fe8f129c4e85192bee8436f09e82a1266e8197b1de7da0a89
  | 6, 12 => 0xffb25b1cff99db15ff6502c3ff63888bfee6ba51fedd227bfe6faf54fe42c9bdfe078f10fdb3e782fdaefc54fd977f69fd3d8479fcf84dfafcda5616fc47648bfc0a9c74fb6b201bfa99b34efa6851c8fa4df9e5
  | 7, 0 => 0x2a36041226f8d6fa267c853925db464a24f1d90e23f30f8223ca24ee23a42b1a2327cbea21f40ce020bd10b41e75c6c31dbf2e791d0c61251c8b4a7a1c879ee11c7f660e1c1160c61c02e4e51b2750f31b22957d1ae554351a28899f19c3701b1983ef5b17c2485d1780280516fc488916ed244d169ad4dc161a6e1f147387c814445611141f8fdd13c64d7e13b478a212895f391286570412766fe611c9fc59106602d20feca8e60fb8102d0f88aeee0ecd7e060de1f81f0d359d660c3afa680ae68dfb0ae213d909508fc607793dee06d9735906d33f7406a906ea059994e10587e8c6052b8f99046cf47e0451cc9a0402104d02fbbdeb00f26ece00e84b5e
  | 7, 1 => 0x52b235145223ea5a51d26b8151529dc450c1bb7d509f8ca34f1c75a54e240b844d2885244cd3f7294cae6cf64c8d80f44c034b734b550f714ae5bac349dab08a48bfad1f48bd6fe847e5621747c0936846f3f1d646cd9c5046514a8f45d1eda145a5e83043cfd02243a4ce5742a809fe4027bccd3fd89f2f3f11611b3ecde4943dad5fbf3d7b1e3a3cc117773c2af9bb3c0c48d03be520053a43de833a2919be39a4d20d3913ae5c38495668375c328c35c89bc93578c84e34d5806233513a60323532a731dfadd331c49cd9315f0dca313507a63123d1e430b17a1b30a941482fda20902ee9e7722ee5f83b2e7627092e3e9ca72ad82ba32ad2a9b42aa4095a
  | 7, 2 => 0x79fc07f679a3e8de78e4f5a278ba6f2e78684e62773a3b4c770282c076bb42fd764d3db575d4877f73ba132f73a7844471e3fb2171bccea571631f67711184516f7c68896f0e63416ee525036d7b8cdc6d7263e76ca96ae46c96dad26bf88c416bb673cc6b3a220b6ad542766a9da52b6986998d690b0d39673423ef660e5a6c6608c41365962e4f655e0be164bb1a68644d15206438425e6430b85d63d8096f6285b16961b0ce8d61356e3460c081b76013f4555fecffb25e8da9895e4f53365b8b47325b1760205ad310425a910ab55a0f56b159ba99965931249a58871ddb5883ea50583d6cc1574ecf15560409b2555e780a53ca8b7c537f76e65310cae8
  | 7, 3 => 0xa3bebdf8a30cf008a304b735a065672ca022680c9fab6f719f57d0349f439daf9e9b8e0a9da346aa9d44baad9ce2885c9b4c7f429a7f96a999ca9ecb993e76f19825ead297e41072975031b796f519d996ccd29d96ae0ced94ea215091ffdd07919d2cb591869cbe911bcb6190dbaaa290c0e8458fbe19f28ed4acb68e82677f8d44af8b8c97eb368c1ee6088c0b847c8b33f1af8ac1d32889bfb9c8895dd9a18708e945861a5c8185cf5b4385b3ccb1859d96c6857f377784fccbd184d2c1758458706784135e9583b31a7d83a643c3833fcf3682cb3e9f825d3957824f20f6824ebd768128f3f380d5b09b804dee4d7dc3c7c37b7c8fb07a5ac63379ff8fe9
  | 7, 4 => 0xcdc8ba32cc669043cc5e2823cbfdef38cb78c448cad7f953ca86cefdca373dc7c9ad816cc98e47ffc82a4e78c75b6fd1c70c5a48c692210fc66c1ee5c63fb68ec5ca4838c58557c3c51c98aac4cca2acc11b76cfc0b770c8bf75efa6bf74c458bed51344bebd2cbbbe769f18be620e8cbb5f66ffba427f45b95ca379b83becbbb7f96484b7aa7e56b70d940eb6c9277eb467ab42b3bd8432b2fa4587b2a876d2b24f2404b19e29acb1447d4bb1295a81b0bd8805b0b62913b0b06ff8b0316723af0a244ead1974e1abf1c0c1aa1ba8b3a9bb98f1a99d0106a8fc3611a888922ba77550a7a6bea662a64e8b36a60dcd63a5ef21d7a5ef1c78a59a5c9ea42a80b8
  | 7, 5 => 0xf7278333f70cc0d6f601b9b0f542c7dcf46969daf3b2e47ff1dccc71ef6fa679eeca28f2edacebaced6bfb6ded6973f8ed1e51c1ece046c1ec663512ec4ae460ebffa542ebf3dd49eb54f661eb406b8feace13c6eaac3b0be9a376e3e9430aa7e50d18f3e4e004dee3bdeac0e2760958e1edd638e010dfbadf890945df1b03fdde8d3599de7c5035de6a2f18ddb2f137dd8613dddd44ebefdcf66048dccedae9dc851221dc754a8cdb27b5cbdae1e332d982c8fbd8fc9c9fd8b0cf2cd7fdd228d7ca020fd7b2eb4bd71460e3d6a4388cd64ef1c4d6443990d6363344d5f72ec6d5994774d24ac501d2024c5dd14e23decff609b7cf548207cedaf033cdef810b
  | 7, 6 => 0xffcabaaeff123350ff0a3806fee73185fee14d72fe3ef46efdf4a2a0fc8f5eb8fc327fb3fb34fe8ffaa3a2ccfa359d84f8ec2452f8037aa5
  | 8, 0 => 0xf92dd199f61649e1eab44034df3078b4d43a869fc68acfd0c43bc065c02871deba47a138b91fed18b749d50ab158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd1825c62227249134c5c3ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf17a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0a0a0f0f0a0a0ccccccccccccccccf0f0c0c0f0f0c0c0a0a0a0a0a0a0a0a0ffffccccffffccccffff0000cccc0000ff00ff00ff00ff00f0f0e0e0f0f0e0e0
  | 0, 1 => 0xffff0000ffff0000ffccccccffccccccff000000cc000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffff00ff00fffff00000fff00000ff000000ff000000
  | 0, 2 => 0xffff0000ffffccddddddccddddddff00aa00ff00aa00aaaa0000aaaa0000f0f00000f0f00000ececececececececffffffff00000000000fffff000fffff
  | 0, 3 => 0xff00f000ff00f000ffffa0a0ffffa0a03333333333333333f0f0f0a0f0f0f0a000ff00ff00ff00fffff0fff0fff0fff0ffffffffccccccccdddddddddddddddd
  | 0, 4 => 0xfff0a0a0fff0a0a033332222333322220f0f0f0f0f0f0f0fff0000ffff0000fff000f000f000f000aaa0aaa0aaa0aaa0fff0f0f0fff0f0f0ffffffff0000ffff
  | 0, 5 => 0xccccddddccccdddda0f0a0a0a0f0a0a0d0d0d0d0d0d0d0d000000000333333330f0fffff0f0fffffaaa0a0a0aaa0a0a0fff0aaa0fff0aaa0ff00ffffff00ffff
  | 0, 6 => 0xf0ff0f00f0ff0f033222222332222220f0f5f5f0f0f5f5fcc88cc88cc88cc885f5f5f5f5f5f5f5ff0a0a0a0f0a0a0a0ccc0ccc0ccc0ccc0ffffffff00005555
  | 0, 7 => 0xffffaaaa0000aaaaffcc0000ffcc0000ffffeeeeffffeeeecccc8888cccc8888ff00cc00ff00cc00ffffaaaacccc8888ff00a000ff00a000ff00ff00cc00cc00
  | 0, 8 => 0xccccdcdcccccdcdccccc8080cccc8080aaaa5555aaaa555500ff000000ff0000ffff000000ff000000ffffff00ffffffa5a5a5a5a5a5a5a5a8a8a8a8a8a8a8a8
  | 0, 9 => 0xff00ee00ff00ee00ccc0cc80ccc0cc800ff00ff00ff00ff00f0f1f1f0f0f1f1ffff0ffa0fff0ffa0f000a000f000a000ffffccccccffccccffffaaaaffffaaaa
  | 0, 10 => 0x5555555555555555ffaa0000ffaa0000dcdcdcdcdcdcdcdcff00aaaaff00aaaaffa0a0a0ffa0a0a0ffffffff00ffffffff00ff55ff00ff55ff005555ff005555
  | 0, 11 => 0xe0e0e0e0e0e0e0e0ffffffffccccdddd3333202033332020fffa0000fffa0000f00ff00ff00ff00f00ffff0000ffff00f0f00f0ff0f00f0fccccc8c8ccccc8c8
  | 0, 12 => 0xffaaaa00ffaaaacccccc88cccccc8800ff00aa00ff00aaffffe0e0ffffe0e0ccccdfdfccccdfdffff0ff00fff0ff00aa55aa55aa55aa55f0f0f000f0f0f000
  | 0, 13 => 0xff00fa00ff00fa00ccccc0c0ccccc0c000005f5f00005f5f00ff55ff00ff55ffaaaaa0a0aaaaa0a0fcfcccccfcfcccccffccffccffccffccfafa0000fafa0000
  | 0, 14 => 0xfafafafafafafafa0000aaaa0000aaaaffffffff0000f0f0f0c0f0c0f0c0f0c0afafafafafafafafffffff00ffffff000000333300003333f0f0f5f5f0f0f5f5
  | 0, 15 => 0xffeeeeeeffeeeeeeffff0f0fffff0f0f0f0f00000f0f0000ff00fff0ff00fff0ffaaffaaffaaffaaaa00aa00aa00aa00ff0f0f0fff0f0f0fffaaaaaaffaaaaaa
  | 1, 0 => 0xffffa8a8ffffa8a8fffc0000fffc0000fafaaaaafafaaaaaffaaeeaaffaaeeaaaaaaafafaaaaafaffffff0f0fffff0f0ffff000fffff000f5050505050505050
  | 1, 1 => 0xff00ff00ff00cc00aaffaaaaaaffaaaaccffccccccffcccc0055555500555555f0fff0fff0fff0ff00f000f000f000f01111111111111111eeeeeeeeeeeeeeee
  | 1, 2 => 0x3333303033333030ffffffaaffffffaa33303330333033300000eeee0000eeeefefeeeeefefeeeeefff0fcf0fff0fcf00000555500005555ffffffffccffccff
  | 1, 3 => 0xafaaafaaafaaafaacc00cccccc00cccccccceeeecccceeeeaaaaaaaa0000aaaaff00ff0fff00ff0f0505555505055555ffff5555ffff55550000000033330000
  | 1, 4 => 0xababababababababfffaaaaafffaaaaaffffffff00550055f0000000f0000000cfcfcfcfcfcfcfcfffffaaa0ffffaaa00000f0f00000f0f0f0f0fffff0f0ffff
  | 1, 5 => 0xaa00aa00aa00aa0055005500550055ff00ff000000ff00fcfcececfcfcececfcfca8a8fcfca8a8000f000f000f000fff0fff0fff0fff0f0f000f000f000f00
  | 1, 6 => 0xf0f0a0a0f0f0a0aaa00aaaaaa00aaaacccfcccfcccfcccfffffffff00ff0000fcfcfcfcfcfcfcfc00f0f0f000f0f0f0fffafffafffafffaaaffaaffaaffaaff
  | 1, 7 => 0xffff0000fcfc0000000000ff000000ffffffffff00f000f0ff000f00ff000f0000aaaaaa00aaaaaaa0f0a0f0a0f0a0f0afafaaaaafafaaaa0000505000005050
  | 1, 8 => 0xffffffff003300330000ff000000ff000000a0a00000a0a0ffffffff000000ffffffafafffffafafff00ffaaff00ffaaefefefefefefefefffffffff0000ff00
  | 1, 9 => 0xaaafaaafaaafaaaf3322332233223322ffffffff000f000ffcccfcccfcccfccc0000fff00000fff0ff00ff00fc00fc00ff00ff33ff00ff33ffffffff00003333
  | 1, 10 => 0x330033005555505055555050faf0f0f0faf0f0f0ffffffff00000f0fffffffff0000aaaa00000f0f00000f0ffffff000fffff000f5f0f5f0f5f0f5f0
  | 1, 11 => 0xffffffffccccffffffff00ffffff00fff0f05050f0f050500000111100001111ff555555ff555555ffff5050ffff50508888aaaa8888aaaa000f0f0f000f0f0f
  | 1, 12 => 0xfcfc0000fcfc0000fefeaaaafefeaaaa5454545454545454faaaaaaafaaaaaaaffffececffffececcc888888cc888888ff00fc00ff00fc0000ff0fff00ff0fff
  | 1, 13 => 0xcccccfcfcccccfcf00ff00cc00ff00cc00ff00f000ff00f00fff0fff0fff0fffffffaa00ffffaa001010101010101010a0aaa0aaa0aaa0aa0a0a0a0a0a0a0a0a
  | 1, 14 => 0xff33ff00ff33fffffffafafffffafaccddccddccddccdd5550555055505550ffffffff00aa00aafafaeaeafafaeaeafc00fc00fc00fc00ccc0c0c0ccc0c0c0
  | 1, 15 => 0xfaf0faf0faf0faf0fefefefefefefefefaaafaaafaaafaaaa0a0aaaaa0a0aaaa0505050505050505aa000000aa000000aaaaffffaaaaffffffeeaaaaffeeaaaa
  | 2, 0 => 0xffa0ffa0ffa0ffa0ffffffffffccffcc5555000055550000fffffffffcfcfcfcffeeffeeffeeffeeccffccffccffccffccccffffccccffffffffffffffffcccc
  | 2, 1 => 0xfafaf0f0fafaf0f0fffffcfcfffffcfcf0a0f0a0f0a0f0a0fffffff0fffffff0fa00fa00fa00fa00fffcfffcfffcfffc03030303030303035500550055005500
  | 2, 2 => 0xffffffffeeeeeeee0033003300330033ffffffccffffffccffaaff00ffaaff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50240c0440180802074010200e064010040a0440180802004
  | 5, 0, 0 => 0x880400060ba8441e1f038194221e0084c3aa11048040c0450882402120328441e070e86d4220f0a8700ca1103818361750503c3406022864020c0c05d422090401808a110780418165088540e060a2844101309019422010301020a0f07034180b5
  | 5, 0, 1 => 0x882026061528641e010c0954220f1488c0ca0a078840c0b50883c100703284450070305d4140f0381836a1113824020650883c022612a844480c0302d422091181844a19078841c0b5088200e060a288002070305d406020083008a190081c0c175
  | 5, 0, 2 => 0x88040c0b1ba83c0207030b14220f040306ca11008186a1750883c02071a28441201030a9422080981866a0301004162550882026320328441201188114600f008305ea11078040c2e50c83c020c16a83c020c0c0b1422090401854a1104018082b5
  | 5, 0, 3 => 0x887826060da8447c010381941e011c01c0ca1907830301b51e80c04010628441e3b000194220f008306ca11048040c3350883c0e3c0da80c043b0602d4740f0081c0ca11008305e1750883c18260da8447213030114220f008746aa0f008e018185
  | 5, 0, 4 => 0x882402062028441e270081942209008103aa190f004260650883c02071328441e15038754320f0381836a11078000c1b50883c020620a8441e01038c5406020602c36a110a81c0c1750882026062028fc020c0305d4220f138200ca110404c081d5
  | 5, 0, 5 => 0x883c023c1aa8441e08038754220f259280ca4907804180b524008100c0328441e010611d42208038182ea110f0042646501004180505a8c01e010381942201060188aa110781c0c4450883c022f12a8441e06171114220f1c81c0ca430601816425
  | 5, 0, 6 => 0x883ca80c0328641e01030d5422530404c0ca52078840c0b50883ca20c17a8441e0c1786d41e0e1c03016a1107940180650883c02070ea8441e4f000194220f0081c9ca11078186a1b50883c0c0b26a8442606021094220f0081898a110081c0c175
  | 5, 0, 7 => 0x883c2a000328441e01038bd422012c81816a110781c0c4250883c02072c284412060206d4060200830aea190404c0c045089580207032844a601098194320f008305ea0a078040e0650c83c020c2aa864060f008014220f0a81c78a110785418265
  | 5, 0, 8 => 0x883c020c2ea8641e01028114220f008304ca110f02026065088244606022844b801030114320f0403030a11078ec0e0650100426060228641201030114220f2d81816a11078200e3c50883c100c1328641e1503819406480100418a1106018165a5
  | 5, 0, 9 => 0x883c02000328441e15030d54220f06018c2a11041800c045088040e1d0ba8443c09008194220f2881c0ca110f0042606508820265f0329781e01060bd4320f0401c0ca110781c0c1b50883c100003283c0401060614220f030b836a0301020180b5
  | 5, 0, 10 => 0x1004d40c05a8441269030114220f0a8305ea112a0300c17508820d0060228441e0c0319d4220f0081ccca110781c0c6551003c0207032844c80109819422090097c0ca0a048300c0b50780802070328441e010618d4320f0081c0ca11310200c045
  | 5, 0, 11 => 0x883c02061aa8441e08060bd4220809818d6a110f84c0c04508878020615a90c100c0302d4220f3781c0ca110793c0e065088200e130328441e08030d54220f0081cdca110084c0c6d50883c0e063628441e01039194220f1401c0ca110f84c0c6b5
  | 5, 0, 12 => 0x2483c180b0da84402071e05d4220900818d6a11008304c1750883c020c17a844e4080381943203078040ea0200830167150883c100c0b28441201038194221e1c84c0ca1107804e02f5
  | 6, 0, 0 => 0x89c8100c0315d8227b06018f41760883cf2080302d8220f3c0300c1b6000441013030114220f09818081b60c80c1e010615d8220f3b818081b60883c10070302d8220f140300c7660883c0207030d58ea0f008300c0b60883c34740302d82248078043a2560883c0206398118220f0d08c0c046
  | 6, 0, 1 => 0x8920120106019822820404c0c0b608a04020c0302d82203078040e0660883c0206400958221f0604c0c0b60883c1806059958220f0081c0c2560883c0c0b129118321e07804180660883cfe08060198220f3d8040e066089f80206059f58227c06018161760883c185f0306d8320f3c02018066
  | 6, 0, 2 => 0x89c89008060198220f0081c0c0b6078e018060586d8220f008700c0b6000441e15038194320f108200c0b608a1c1e0106019832032403c020c6088200c0b1285d8220f04030dc0b60883c42060586d82286008300c0b60c83c0285060198220f42004180660883c020c0320d82201030942e766
  | 6, 0, 3 => 0x883c100c032318220f45818168a60c83cf0010601982201060191217608920020c1e05d8221e078040e0660883c1888031118220f258040e0660500418060585d8220f140300c0b60883cf2010302d8221e0786802066000441201030114220c0315c361760c83c0213030118220f00818d6256
  | 6, 0, 4 => 0x883c0285038198220f490040c0b6089202a0c030518220f060c4161b60883c100c032458221e07804184660883c1006020958220f040300c2260880418180305d9200f06018161b60c83d1e0c0302d8220f0402c3a2560883c1806471118220f3f804180660883c020c4682d8220f06018166c6
  | 6, 0, 5 => 0x883c9e0c0302d8220c0302c841760892018060d85d8220f00830169560503c020c030118320f108040c0b60880418060ba518220f009c00c916088041806058418140f00830161d60883c02930601982208062200c17608a0812010302d8220f0615c3a1b60883c2a0c0315d822010601828916
  | 6, 0, 6 => 0x883c020c032318220f008300e3c60883c020c032698220f378300c0b6088681201030118228200a14260660c80418062b85d8220f0d004be0660503c340c0302d8220f008011006608a641e0c0306d81e0106018169860883c020c05a5d82296078040e06608824100c0302d8220f0f8300c576
  | 6, 0, 7 => 0x441e08038194220f4d8300c0b60883c3423440198220f0601808426078e018230302d8220842830260660883c3469030118a40f040300c0b60883c180b0e9098220f008300c9160883c02060209582248078303a1b60883c0212030958400106018ae1760883c42230302d8320307820180b6
  | 6, 0, 8 => 0x10120020c0305d8140f06018ae1b6088300c1b0b9d98221e008302606608804189d0305d8400106019381760883c18064006d8223b0601816176089e0100c0981982209008300c0b6088f41e010001983248008300c176088781e01098198220f0601c0c1b60883cf6063d095822480787c18066
  | 6, 0, 9 => 0x888410130302d8220106018661760883c02850301182201060f01617608820180605a858220f06018d61b60883c02a0030118223d008300c1760883c100c031cd8a40f008300c0b60883c02064f89582248040300c14608804189e0585d8060f01004180b60883c420e0302d8222806018ae176
  | 6, 0, 10 => 0x51201e0c0306d8320f06018164460883c02132f8198220f0081912256089201e011e0958140f00818162560883c020c000198220f031cc4a1b60c83c020c5182d8220f29820180660892002070305d822a207804180660883c0c571286d82221048200c0b6000441e01038194220f1d8300c046
  | 6, 0, 11 => 0x883c020c0329d8320806018161760883d4c010601982248078040e1d60883c0260030118220f042200c2560c83c026a0602d8224807820180665283c020c0302d83201060182e7660883cf615060198220f10a900c0b60883c0218030958320f008300c80608920500c0305d8320f008300e066
  | 6, 0, 12 => 0x883c18063d2b9822210084c0c0b61002018060585d802ad06018161760883c0c0b129098220f00ab00e0660883c02ab060198220f0081808aa6089201e061286d8224807804e00660883d520605aa1822723c020180660883c020c168198228200818162b60883c020c031cd84001060182e766
  | 6, 0, 13 => 0x780418062b8b18220f060480c1b60c83c0206398958220806018162b60c83c02062b8958220f0a8300c0b65a03c18060586d8220f29804180660882166130302d8220f0d0040e0660883cc401030118220f0401816b260888412010302d8220f588040c0460503c020c440198220f0601960af6
  | 6, 0, 14 => 0x8824020c1882d8040106018161760883c1888031098320f0d08c0c0b60883c3401031ad8220f00818087d6088a018060b9d98ea0106018161760883c3e0c0302d8220f009a00c0460883c42080315d82272108200c0b60883c188d059118220f109a40c0b60c83c100c030118220f008316a0b6
  | 6, 0, 15 => 0x8a581e15060198220900acc0c0b60883c020c032e18220106018801760883c3408030118900f008300c2c60883c0c040da298220f1d818162560883c020605ac982248078040cb760c9201e01030958220f140300cb660883c0207031e98224807804183460880418040e85d8220f040300c766
  | 6, 1, 0 => 0x883c18064486d8224807830781b6240e81e01060198220f008300cb9607804700c0315d8220f00818662560883c023c058958400f008300c046088040e060585d8223d078040c2560883c42010315d8400f00830161d607808020c03011822820084c0c6b6089201e21040198220f3c05418066
  | 6, 1, 1 => 0x883c0207030118221e07820180660790c020c0302d8220c0302c844460883c3401030118220f0d004240660883c0207058758320f00830167160883c020c030d58220f060600c1b60883c020605ae98220f0081c260660883c02770381982228040300c0b61803c020c03245822280601816176
  | 6, 1, 2 => 0x883c0213031ad8900f008e0180660cafc020c0302d822080601816be60883c500c030118320f04018162565e83c18060586d82201061b8161760883c100c1a02d8220f5e0300c0b60883c0207250198220f009c00c0b6089201e21008198220f14030161d60883c100c032ed8220f1087c0c0b6
  | 6, 1, 3 => 0x8820181305875822480a8300c1760883c1013030118220f041dc0c04608804161d1285d8227e040300c0b608b0818060b9d98220f00b040c25608a080213030119800f008300c0b6088f41e3b060198320f06018ae1b608a080213058758220f0421418066089207c010601981e0806018162c6
  | 6, 1, 4 => 0x89201e150607583248078300c1b60780802060589582272078040e0660883c020605add8220f060191c1b6088781e01060198220f04030be066088201813030118140f458300c0b608b0c1e01060198220f0d08c0c2260880418060ba45822480780418316088040c041285d822010601844176
  | 6, 1, 5 => 0x6383c020c0302d822280601816c660883c0213090198220f00818802560880418060bb158320300830161766203c020c0302d82248078040e3c61003c0206058958220f06018ae4460886812230302d8220f00a14180660883c020c0ea458224807804182660883c02040e8958320f0601816426
  | 6, 1, 6 => 0x883d920c0302d9900f008300c0b60004402070305d42264078041806608824020c030118220f06018661b60883c183c0586d82201500180817608824020c058758220f3c004180660883c1201030118223d078300c1b60882018062b85d8220f0a8300e06608b0818060585d81e38040300c0b6
  | 6, 1, 7 => 0x8920100c0305d80011078040e1d50883c4278040198220f108040c0b6089c8100c030118220f0d004620460883c100c2b875860480780418066089c8100c058758220f04030620b60c80c1e01060118220f14018162561003c020c4401982248078300c4460883c02070306d822480781c0c1b6
  | 6, 1, 8 => 0x4803c020c0302d8220f0083016ce6089201e01000198220f14031100666683c020c0302d8220809818162560883c34cc0302d8220f420ec180660880418063985d8220f0081d100660883c34230315d8220f009b8162560883c3e0c031ad822010601816cb608a641e08060198320f650300c0b6
  | 6, 1, 9 => 0x883c0207030518221f06018161760883c020612a458220f00818442560883c020c031b582248078540c25608a080213440198220f00830e61d60883c02d00315d8220c030103617608a081e01038198220f008300ccf608830161d0d85d8221506018161760c9201e01038198224807820181d6
  | 6, 1, 10 => 0x6980418060b9d98220f140313c0b6088201813440198220f040300c8060780818060586d8220f00830162660883c0207118198223d078040e06608804260605b498220f0a830161d608b44100c0302d82201440184a1760883c100c0381982248078684606608920020c0305d8220f109e002066
  | 6, 1, 11 => 0x883c3e0c030118220f06018801b60883c3e0c058758220c09818164260882402060589582228060196c1761003c18060586d8220f060103a1b60883d243b0302d8220f0081c780b60882018060b9d98220f0a8300c0460883c9e0c440198220f1181816aa60883c020c17a458220f0d0040c336
  | 6, 1, 12 => 0x883c1806059118220f04018e62560883c0e060586d81e010601816d760883c020c03359840010602c3a1760883c10062b8958227204018162560183c020c058b18220f00ab0180660c80418060205d8220f1c8300c0b60883c10d50302d9a80f008300c0b60c80c1e01058958220f040300c6b6
  | 6, 1, 13 => 0x6980418060585d8320f00a8c162560503c020c0315d8220900831100660883c100605b618220f06234161b60883c020c032018223d0793c18066050300c0b0d85d8221e0084c0c0b61803c020c0302d8220f00818082b62903c1806059098400106018081760883c020c038198221e078e418066
  | 6, 1, 14 => 0x883c186e0586d8220f0083078916088a0180b0e85d82248078200c256089201e15060f18227204031100660883c020c033718140f0602c3a1b60883db608060198221a00818081760883c020c2a8198228209818161b60880c1e010001982208060181617608b681e01060198220106019b2176
  | 6, 1, 15 => 0x883c3401020758144807804180660883c100c090198220f06018ae4260883c0213030cd8320f0081c0c0b6089c81806059098220f00831ba0660883c02063989583203078ec180b60883c02000302d8222806018081760883c020c178198224800818282560503c18060206d822060589436176
  | 6, 2, 0 => 0x8920ac01060198220f06018369161003c500c0302d8220f030104a1b60883c3401031018220f06018441b60c8f4060f008318220f058744a1b60883c2a060589582248078040c3566f83c020c0302d8220f0081816d8608b781806059119800106018161760183c02380602d8320f140300c0b6
  | 6, 2, 1 => 0x441e01060995680f008300c0b60883cd2010381982248078300c4260c8040c0b1285d8220f708300c0b60880418340585d8320f07020180b60883c3e06058958221e008300c176089201e01061618220f288300c9160883110060d85d832820084c0c0b6089e0100c0305d8220f0601816e06
  | 6, 2, 2 => 0x888410060585d8220f04390180660883c760c0315d822015001816a160883c2a0c440198220f3c020181d6100040c0b1285d82201428300c176000441e01038f14224807804182f60883c02d00302d8020c0302c2e2c608b8c1e01060198220906018161b60c82018130302d8220f04031c40b6
  | 6, 2, 3 => 0x883c0285060758220f040300c896089201e08060f182278008300c1760503c100c0302d8001907804181850c83c020c03245822010404c0c0460c83c0206020958220f0f831100660c9201e150601982201098180817608804ee060205d8220f0302c84b260c80c1e0c0586d8221e07804181d6
  | 6, 2, 4 => 0x883c0206022298220f00819722560883c4208030118140f0302c4a1b60883c020639ba18220f040303006608821ce0c0302d8320f07004180b60883c420805875800110781c0c1b50883c02e60601982299008300c9160883c020c0339581e0106018082c608804185f0305d8220f3e0300c0b6
  | 6, 2, 5 => 0x883c020c0327d8220f3c004181d60883cf00806389804010604c0c0b60c824020c0302d8223d078541806608bac100c0302d8220f0084c081d60883c02b3038198220f008184a766089201e3b060198220f008300cea6000443c01098194220f06019d21b6088a00c0b1285d84001062200c176
  | 6, 2, 6 => 0x883c0207032458220f008540e0660892018060a06d802380601816176089201e15038198000301004180b508a0802133702d8220f008140c0460883c0213031018220f00831de0b60883c180605bb98222100818161760883c02e4060198220f0601816ed60883c340605bb18220f0a830780b6
  | 6, 2, 7 => 0x880418310585d8320f008300a0b60883c42010301180019078040e065088a018880305d8220f00818163560883c4201058758140f062200c1b6000441e01000194220f04031e00b60882418230302d8320f040300c5760883c18063986d8225c008300c0b60c9c8100c0302d8220f5e01816256
  | 6, 2, 8 => 0x8a64020c0305d8320c0302c36176088781e01030958220f3c0300c7a60c9201e08060198220f440184a1b60883c1806059098220f3c0200c25608b0c1e010309597a0f008300c0b60883cf0010638981e011c0300c0460880418570e85d8220f040300c2a6089f81006058958220f0d08c620b6
  | 6, 2, 9 => 0x8920020c0e85d8220f00a140c2561003c020c0315d8220f548040c0460883c100c1901981e010302c4a2c6089200268060198400c0302c3617607808020c0315d8220f0601884bb60c83c020c031cd8222806278161760883c34f10302d8220f008d0162560883c020c1782d822480794418066
  | 6, 2, 10 => 0x883c020c7a82d8220f3c0040c2560883c02080381982208061800c0b6089201e08038198220f0081c0c1760883c020c033d18220f008300c8e60c83c18060206d8220f040300c3360883c100c1e02d8220809818160460c83c2a0c0302d9e60f06018161b6088f41e08060198220f00bc818066
  | 6, 2, 11 => 0x883c500c0315d8404807804180660883c18060d9d98220106019001761003c020c032718220f3c0300c426088201806059118900f010041806608824020c030898220f10821e00b60883c02070315d8220f0097c0c2560880418070305d8220c0302c88176089200207030518320f0f8300c0b6
  | 6, 2, 12 => 0x790c18060586d8220f008300e1d60883c34060206d8220f0602c3a4465a03c1806059118220f0601816f760883c2a070302d8220f1c8300c0460883c4208030a98220f10821100660883c020c19019822f6078040e066089201e010619982248078300c65608988100c0302d8220f0302d741b6
  | 6, 2, 13 => 0x88040c731285d822010315c4a1760883c5201060198224807804380660887802130301182208340300c0b60883c341f0302d82201060742e766078047006058958220f10818164260883c020c400758220f0601808446088240206058118220106018d617608a0802130315d82201060196c176
  | 6, 2, 14 => 0x8a083e130302d8220f10805100660883c0231058959be0106018161760c8a018060585d80011078040c3550880418067c9d982248078300c6c60882018060205d8220f7c004180660883c42017802d82248078a018066078201a0c0302d822080604c0c57608820180b0e85d82209348300c0b6
  | 6, 2, 15 => 0x1003c100c0302d81e01568300c0b60883c3e0c3702d8220f04030081d60c83c3401030118221e078300c1b60883ca20c0302d81e02040300c0b61003c020c031d98220f009cc3a2560883cf00c033e98221a1181816176100a018060585d8220f108040c2a608a089001098198220f0095c3a256
  | 6, 3, 0 => 0x8a981201060198220f0d08c161d60883d0a0c0306d8220f0a8300c9160883c100c031018220f0081808fb6078300c0b0d8b18001107804182f5089201e4f060198220f008318206608a641e01030958224804030260660c83c0c0b1286d8220f060d0161b60892002061285d8224807804186e6
  | 6, 3, 1 => 0x140f060181644608824020c0315d82248079bc180660880418067e05d82201060480c176
  | 7, 0, 0 => 0x88041806058502ee000883c020c031018220f040300c0b0bb800400f008300c0b6000441e01060103ac114100418060585dc220f008300c173b38441e010604d100670003c04010601816c1107804ee0c44019c22d107804180605b8441e1a06018161b70883c021f0601816e1107805fa0c0302dc2201062200c0b0bb8441e0106018081b7
  | 7, 0, 1 => 0x883c020c1182c3ae1107805fc0c0302dc140f008300c0b0db844060f008300c5770883c020c031cc4ae000883c500c0302d8320f0d004180605b8441e0106018ae2570883cf60106018aee000883c02070302d822820780418060238441e0c0302cf41b7089c81e010302c4ae114103c020c05875c22010608c0c0b0bb8441e080601816577
  | 7, 0, 2 => 0x883c18130302c36e11079dc18060586dc220f0081816250db844900f3d80418067800641e010601816e00088040c0b1285d8220f008300c7305b844e40f00831100670883c340c1181816e110780418740302dc001141004260605b044900f040300c0b70883c020c0302df6e1107805fe0c0302dc220f00830460602384450010601816177
  | 7, 0, 3 => 0xc83c02770601816e110780418880306dc220f3c004100c0338002201062200c1760883c02880302c4ae000883c020c0324580011078040c0412b000220f008300c22600044900f0a8300cc000883c020b0e8958220f0601816040db844064807804180670880419010302c2ee117b03c020c0302dc224807804180612b80022080604c0c0b6
  | 7, 0, 4 => 0x8a58900f008300ce1107868020c03089c220307820180605b844d20106018161770883c02230302c4ae000883c100c0315d8001139020180605b044e40f06018161b70883c100c0302c4ae110788402080302dc220f00818161412b8441e7b040300c0b700064060f0083016c0008824020c0302d82282078040c0b12b8641e010604c0c0b7
  | 7, 0, 5 => 0x883c34690601816e0008920020c030518001106018161b0bb0441e010608d10067088f41e01062200ce00089201e08060198220f3480418060238441e010601816d270883c34010302c08e110d024020c0302dc22eb07804180605b8441e56008300c0b708a081e01062200ce1107805ce0c0302dc00000883c02070328441e010601816c67
  | 7, 0, 6 => 0x441e1f0601816c1107805660c03011c220f064080c0b0db8443c0f008300c0b70883c020c5181816e110783110060586dc220f3c020180605b844fc0f0081816257000441e0c0301036c000883c180b0e86d8001107854180605b0441e010302c4aa870883cf601060d016e1100acc18060585dc001107804180639b064e40f008300c0b7
  | 7, 0, 7 => 0x8a581e010601816f040c83c020c0302dc220f0084c0c0b0238441e8b06018161b70883c18060585036e1107c0c020c0302dc220f008300c57403800400106018161760883c026a0601816e11078050a0c0302dc2282078300c0b0db8441e1a008300c5770c83c020c0302c36e1107805400c0302dc0019008300c0b0bb000220f00a200c256
  | 7, 0, 8 => 0x883cc4010601816e1107ac4020c0302dc328207804180605b8441e0106018af0570883c020c0302d54e000883c020c031d980011140300c0b0bb0441e010601816447000281e0c0302c36c112403c020c03819c224807868020c0338441e01061800c0b70883cd2010302c4ae000c83c020c030118220f3c004180605b8441e0c11818161b7
  | 7, 0, 9 => 0x883c18065802c36e114103c34010302dc220f00820180b0eb8441e010604c0c5770883c027706018aee1107804180b0e85dc220f008300c0b3eb8441e015981816257089201e0106018f4e1107804d00c0302dc320f00830460605b800220f0302c4a1b60880418060595c2ee1107aa4020605895c001107868020602304402080601816177
  | 7, 0, 10 => 0x89201e010604c0ce112403c027706019c0019078040c0b12b0441e010601816717830641e010601816e00088781e0106019822de078300c0b0db8441e1a0088c0c0b7000441e0c4401836c000883cf0080601982248008300c0b0bb8441e1a040300c0b70883c020c033e416e11078300c0b0da29c220f0082018060238441e010601808177
  | 7, 0, 11 => 0x880418060585d8ce000883c020c2f819822720780418062bb8441e010601c0c0b7000441e78008300cc11079a418060586dc220f83804180605b800220f0084c0c046000441e013b81808c11078201806059e9c2248078041806023800220f108200c0b6089201e010602c3ae000883c0285060198228207804186e05b8001e0106018162c6
  | 7, 0, 12 => 0x883c100c0302c84e11078040c0b2b895c22010601816250bb844e44807804180670003c02380601816c110782018130302dc220f041dc180605b844f60106018161770883c02080302c4ae11078040c0b1285dc001107884020605b04504010604c0c0b708a081e010981816e11008300c0b0b9d9c220f008300c0b4038441e7b008300c7a7
  | 7, 0, 13 => 0x883c0208062200ce1107804180602095c220f0083110060bb800220f00830ae1d60883cf6010601808e1107804180b0e895c220f00bf818880338441e7b00830161d70883c100c0302c08e110780418062b86dc220f008300c0b82b8441eb306018161b70880c020c0302c2ee110780418062bc21c0011008300c570bb0441e01031cc16257
  | 7, 0, 14 => 0x883c02850604c0ce1107804180605c25c221e078041806023844e40f040300c0b700044900f008303ac1107820180605be9c22820780418062bb84402a0060181617700045320f008300cc1107804180605909c220f04804180605b844900f008300c1b7000641e0c0302c36c0008920020c0305d82248078040c0b12b844060f008300c047
  | 7, 0, 15 => 0x89201e010601828e000882018060585d8220f06018161b0bb8002201060182e7660883c023b0601816e11411201e0106019c22820787c180605b800220f008300c8060883c34015981816e000883c020c0381980011078300c0b2230441e01660300c0b70883c020c11818aee1107805660c03101c22480780418880338441e1a00830620b7
  | 7, 1, 0 => 0x883c030b0601816e110782018880302dc0011078201806023000220f04030161d6000441e01031cc4ac110183c020605895c0011078040c5712b0441f0a008300c0b7089201e01060f016e1107804180605a85c220f3d8040c0b12b844900f00830460670883c18060595c36e111e9201e0106019c001107804180635b0441e0806018161b7
  | 7, 1, 1 => 0x8c301e010601816e11078041806058adc220f040300c0b0a38441e015984c0c0b71003c020c0302c2ee00089201e01030958228207820180605b8441e01062200c2570c83c02080601816e1107805460605895c220f3d80418880338641e0106018161770883c020c0302e10e000883c34230302d82248078300c0b0db844020c033e416177
  | 7, 1, 2 => 0x883c020c8681816e1107868020c05875c220f07020180605b8441e01458300c0b70883c020605895d0e111e80c1e0106019c220f3480418062bb8441e2806018161770c9201e010601816e000883cf60c031e98221a008300c0b0bb8441e010601816ae70883c020c8101816e110183c760c0302dc220f04030460605b800220f0083024066
  | 7, 1, 3 => 0x883c50010601816e000883c020c03225800112403c020c1e3000140f008300c0b60880c1e0c0302c36e000883c18062b86d82248078040e0605b844900f3480418067088041806059e82ee11078300c0b1286dc220f3d8300c0b0db8441e1a008300c047000441e080302c4ac1107c1c020c03011c223d07804180605b8441f030083110067
  | 7, 1, 4 => 0x8804100c0981816e1907804180605895c220f00832020605b844020c09818161770c83cf6010601816e000883c180605909822013b8300c0b0bb8441e010601816be700044900f0601836c1107838020c0302dc00110782018880330441e08062900c0b708c381e010601816e000883c020c0c0198220f0081816253eb8441e01598300c577
  | 7, 1, 5 => 0x89201e010601922e110780418a40302dc2248078042a0c0338441e010604c161d70883cd2080601816e1107804ee0c05875c220f00c3c180605b8441e010601816ec70883c020c0302d14e1107884100c0302dc227e07804180605b844020c0302c081770883c020c032c016e000c83c020c0315d8224807805660c0338441e010601816a87
  | 7, 1, 6 => 0x883c10b30601816e1139004100c0302dc00111e83c020c0330441e0106018ae177089c8020c0302c2ee11078f8020c0302dc220f10804180605b8441f10008300c0b70883c18060586c88e000883c760c0302d800192403c020c0330441e1a00818162570883c020c0281816e116f03c020c0302dc220f0083026060238441e013b8300c047
  | 7, 1, 7 => 0x89201e01040300ce000c83c100c0302d822480780418060bb8441ea9008300c0b70883c18060586d5ee113903c020c03011c227207804180b0eb8002248078040e0660883c02f10601816e11078040c0b3d095c220f0d0041888033844020c0302c2ea17000441e010601866c1107804180605c49c220f0082018062bb846220f008300c0b7
  | 7, 1, 8 => 0x11008300c040bb0441e010602c3a1b70883c020c0302d22e11078042a0c0302dc220f00818160412b844900f0a8300c0b700044020c058742ec117b1201e0106019c228207804180635bc4c320f008300c0b70883c02130302c4ae1107804ee0605895c22480780418062bb844020c0302c36177
  | 8, 0, 0 => 0x883c020c0302c08e110780418130302dc220f009dc180605b8441e0106018167a70883c34010601816e000883c100c0302d800112403c020c033044060f008300c0b7000441e0106018aec1107804180605895c220f3d804180605b844900f008300c0b70883c020c0302caee1107804100c0302dc220f008300c0b0bb800320f008300c0b6
  | 8, 0, 1 => 0x220f00acc180605b800220f06018161b60883cd2010601816e000883c020c4401980011078040c0b12b0441e010608c0c0b70883c020c0302c28e114103c020c0302dc220f00831100605b800220f008300c046000441e010602c3ac110780418060586dc0011008300c0b0bb044e40f008300c0b7
  | 9, 0, 0 => 0x220f008300c0b6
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
  | 0, 0 => 0xa028f0c0b0a3c398e000f35b800e038f0c0f0e00280a30202c28ffe638fffff6e3fc000000f000000ffc0ffc0ff000380e3c303c38
  | 0, 1 => 0xff0000ffff2003c398e3fff3db80000000000000003e0fbc303e3ecca5a9ccb2b5a7fffffc00fc03f000000ffc02000000003ff00800
  | 0, 2 => 0xffff0000dfffcff9f800f77be00a580ffc0b50330000332c8800000000f0c02003c398e302f3db8ffffff00000003fffffc00ff7ff
  | 0, 3 => 0xf800ffc0f803fe80a3fffec280f19c7ffc3291c03e0a3c303e28ff003f003f00fc03fffbff03ffeffffff003cd6e3cff9f8cdf77be
  | 0, 4 => 0xa028ffc0b0a03c0607ff0c841ff07c10f3f07040000ffff0083f00f800f0c0f8000296a33202d6800f83effc0f8fbfffffc00037ff
  | 0, 5 => 0xf0fe7e003cdef80280a30202c2800f83e3040d8f8000003ff0ca47ffffff0f3fdffc0280a33202c2800a5a8ffc0b5a003ffffff03fff
  | 0, 6 => 0xfff83e0f3fd8f8300607ff08841ff5fd70f3f4f5f0398a000c35a8ff5fd73f7f4f5c0280a3c302c2800e6380000d6e3fffffc0001296
  | 0, 7 => 0xffa5a9000095a7c00003fff0800ffe7b9fffff7e7c290a000f252800e600ffc0f603fe96a400f252800a000ffc0b00003ff000003580
  | 0, 8 => 0xf0fe3e003cdefbc280a000f2428cc5a56ccb26a5bfc000000fc000ff0000003f0003fffffc00ff7ff33a268c38db2a30290a302c2d28
  | 0, 9 => 0xe780ffc0f7000398a000035a80007fe0f0007fbfc7f1c3cfc3c700ffe8ffc0ffa0028003c302c00ffe638003fd6e3fe96a7fffed69
  | 0, 10 => 0x335a56334d4a5b300003ffc8800f0fe3e307cdef80296a7ff02d6900a028ffc0b0a3fffffc00ff7ff00ffd6ffc0ff5801695bff01a96
  | 0, 11 => 0xe038c080f0e3fffffc00f37be0f0000ffc32003300003ffc8800fff801f0fff807ffff0000ff7c00007c1f0c02707c390e000f3538
  | 0, 12 => 0xffa5a9003f95a7c398a000f35a8ff0029003f00a7ff80e3ffffc38f0ffff003cdffc03ff03ff03fc033a596cc8db55803e003c303e00
  | 0, 13 => 0xfd80ffc0fd03c380e000f3438005fd700004f5ffd69fc00fd2bfcca028ccb2b0a3c398e3c3f3db8f0fff8fffcffe3300003f3c8800
  | 0, 14 => 0xccfdbffcf2fdfc0296a40002569ffffff0000d8f803e0e3c303e38ffa7e9cfbfb7a7ffff03fffffc00019c70000091c03e9fbc303ebe
  | 0, 15 => 0xfce7b9fffef7e7fc1f07fffc9c1ff00000f3f000003fffbff03ffeccffe9fff2ffa40296033202d40ff07c1ffff27073296a7ffcad69
  | 1, 0 => 0xffa428ffffb4a3c00003fff0800cca5a9fcf2b5a7339ea7ffcbde9cca7e9ccb2b7a7ffe0fbffffe3eff0001ffff2004016058c101216
  | 1, 1 => 0xffc0ffc0f603fe96a732fed69ffe638003fd6e0cd69580035296fff83ff0fff8fc0000f8000003e0318463341081bf39ee732fbdf9
  | 1, 2 => 0xf1806ffc3281bffffa7fffffe90019c6ffc02918039ee400035f9fce7b9fcfef7e403f8fbff03fbe005a5600004a5bfffffc00ff5bf
  | 1, 3 => 0xcca7e9cfb2b7a40398e000035b8f0e7b9003cd7e73296a4000256900ffc1ffc0ff04cd69580c35296ff5a56ffff6a58000003ff0c800
  | 1, 4 => 0xcfa5e9cfb3b5a73296a7ffcad69ffffff000d0058000003c300800ffe7f90f3fd7e7fe96a3fffed6800f83e0000d8f803ffffc303fff
  | 1, 5 => 0xcc0029003200a4cc0058003401600ffc00000df03c398e3c3f3db8f0a428f0fcb4a3fc000400fc001ffffc1ffffff04001f003c001c0
  | 1, 6 => 0xff05810f3f05040296a73202d69ffe639003fd6e7fffffc00fc000f0fe3ef0fcfef803e0f8000363eccfffffff2fffffe96ff32fed7f
  | 1, 7 => 0xff0000f0fc20000000fc000003fffffff000000f8001f03ff009c0cca5a9003295a40280fb0202c3effa5a9cfbfb5a40160580001216
  | 1, 8 => 0xffffff0003001c03ff0000037c000a028000090a3fffffc000003fffa7e9ffffb7a403ffa7ff03fe9ffe7f9cfbff7e7fffffc00037c0
  | 1, 9 => 0xffa5a9ccbfb5a4306707ff08a41ffffff003f0007c3f8e3c3f3fb800fffe0000dff803ff03c303f8000ffc7ffc0ff1ffffffc0000247
  | 1, 10 => 0xffc02900cd6058cd3521600f83efcc0f8fbfffffc00001c1ffffff000095a4001f0400001c1fff800fffff80003e9fbcf03ebe
  | 1, 11 => 0xffffff003cdffffc00fffffc83f005816f0c068580061180000206335a56ffcd6a5bfd605bfffda16c0a5a9003095a7fc1f0400fc1c1
  | 1, 12 => 0xf00000f0fc2003f296a7f3fad69305a16304c4a5b3296a7f3cad69ffe638fffff6e30290a000c252800fe00ffc0fe03fc1ffc00fc1ff
  | 1, 13 => 0xf0e7f9003cd7e7fc00e000fc038ff003e003f00fbfc1ffc3cfc1ffffa580ffffb500006018c100206cca029c0b2b0a730160430c8141
  | 1, 14 => 0xff19ff003f09fffff6fffffff7ff3e63e003dd6f8016958cd01296ffffff003200a73396e7f3cbd7900fe00f0c0fe000380e00003438
  | 1, 15 => 0xfdbefcc0fdfbf3fefff3fbfffccfda9fcf2fda40296a70202d69330240030d02000000033200800ccffffccb2fffff296a7fffad69
  | 2, 0 => 0xffe8ffc0ffa3fffffffff3ff8330000334d0003ffffffc3f3fbefcfff9fffeffe7ff98fc00ff5bff0ffff003cdfffffffffffffdb8
  | 2, 1 => 0xccf83efcf2f8fbfff8fbfffffbe00f828f0c0f8a3fffffbffffffe00fd80fcc0fd03c3fffbfff3ffe0f01c10f030104016900cd01280
  | 2, 2 => 0xffffffccbef7e43c001c000c007fffff8ffffffe333ff03ffcbfc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f8bff0d7f9ffc318c154f31b055d034f0d7c0d112a2af024ae6bffd774ffffc6d3ff5dd3fcf31b0aaffc0ff28ff0157e2ffc35fe7f
  | 0, 1 => 0xffd774ffffc6d3eb5dc3fcf31b0aad740ff28c60157e2ffc35fe7fccadabccb2bdaffffffeab5c03fffd774ffffc6d2ab5d03fca3180
  | 0, 2 => 0x288b0000392fc718d155f71b4aaffc0ff28ff0332148332ca12055d034f0d7c0d3d3baef56fbffbffffffaa00000000a22c0000e4b
  | 0, 3 => 0xaaffc0ff28ff03fffffffffffff0f39cfaac3393d57e2ffc35fe7f55003f00d700fffffffffffffffffffffff3cc6c3cf59d1ddf71b4
  | 0, 4 => 0xfffffffffffffc3ce73eab0ce4faa07400f280602ab5d2ffca318b00f880f000f90332b6af32caf6bfffffffffffffffffffea800e4b
  | 0, 5 => 0xf0c630553cc6c156a2ff035ee7f51d0347055c0d0000000030ce4faa2fcb0f283f2f32b6af32caf6bfffffffffffffeabff2ffca3fcb
  | 0, 6 => 0xaa2fcb0f283f2c38e72eaa08e4baa07400f28060383188154e31a0bb57543f6d465113e2afc24be6bf0c630553cc6c3fffffea800000
  | 0, 7 => 0xffffffaa00392feb5dc3fcf31b0ffffffffffffffc318c154f31b0aad740ff28c603fffffffcf31b0aaffc0ff28ff02abff03fca3180
  | 0, 8 => 0xf0c630553cc6c3c318c154f31b0cc8520ccb284815400d0035c034ffd774aad700d154a2fc035ce7f66aaebc39abbaf12b2af12caf6b
  | 0, 9 => 0xaaffc0ff28ff03c318c154f31b0ff077f0fff06fea81d003ca0180fffffffffffffc03e203c003e40ffd774ffffc6d3fffffffffffff
  | 0, 10 => 0x335254334d4253bb5d83feeb1a0f1d634757dc6d2abff2ffca3fcbeeffebffbaffaffffffeab5ce7faaffc0ff28ff02ab5d03fca3180
  | 0, 11 => 0x54e8bbd096f9effffffffcf31b00f39cfaac3393fff5dd3ffff1b400f880f000f90154a2d0035ce7455d034f0d7c0d3c318c154f31b0
  | 0, 12 => 0x5528bf00d739ffc318c154f31b055003f00d700ffffffffffffffff0c630553cc6c3ffffd3ffffff499ad94cc65bd5157e2d3c35fe74
  | 0, 13 => 0xaaffc0ff28ff03c318c154f31b0000000000000015400fc035c03fccadabccb2bdafd758d3d7ff1b4fafff0ff3cffc37754d3f3df134
  | 0, 14 => 0xddfdbffcf7fdfc00a22c0000e4bffffffaa00392d43e2c3c053e70eeafebcfbabfafffffd3ffffff400288b0000392d57e2ffc35fe7f
  | 0, 15 => 0xfefffbffbeffefff5dd3ffff1b4aa07400f280602abff2ffca3fcbeeffebffbaffae22b6033082f40aad740ff28c603bbffaffeebfeb
  | 1, 0 => 0xffffffffffffffff5dd3ffff1b4ddfdbffcf7fdffbbffaffeebfebccadabccb2bdaffffffffffffffffd774ffffc6d0454050c115014
  | 1, 1 => 0xaaffc0ff28c60376b6ff33def7ff5c63455ffc6d0440050011401455f8bff0d7f9fd5400fc035c03f03104422410013f3beef76fbffb
  | 1, 2 => 0xf39cfaac3393ffffffffffffff0f39cfaac3393c00a22c0000e4bfdffbffdfffffffffffffffffff00000000000003ffffffffff1bf
  | 1, 3 => 0xeeafebcfbabfae83180154a3180f0eebb553cffef32b6ae2000e4baaffc0ff28ff008809000c20080ffd774ffffc6d0000000030c004
  | 1, 4 => 0xceadebceb2bdaffffffffffffffffffffaa450050034003c003000fac7705f3cc6c3fffffffffffff00288b0000392d57e2ffc35fe7f
  | 1, 5 => 0x44002b009200ac4400500114014aaffc0aa003903d7faffd7ffffff5febff5fffffc0000000000000aaffc0ff28ff02a81d003ca0180
  | 1, 6 => 0xaa07400f28060222b62f3082f4bf0c630553cc6c3fffffeab5c034f5febff5fffffd54a2fc035ce7fffffffffffffff76b6ff33def7f
  | 1, 7 => 0xffd774ffffc6d000002c000000bffffffaad700feab5d03fca31804428ab009239ad56a2ff035ee7feeafebcfbabfac0000000000000
  | 1, 8 => 0xffffffaac3003c00a2000000e4000288b0000392ffffffea80000bfffffffffffffeabff2ffca3fcbfeeffbdfbeffeffffffea800e40
  | 1, 9 => 0xccadabccb2bdac38e72eaa08e4bffffffaa000003c3fac3d4f3ff000288b0000392eabff03fca3fc0aaffcbff28ff2ffffffea800e4b
  | 1, 10 => 0x3900cd4950cd35094ddfdbffcf7fdfffffffea800000ffffffaa00392c0000000000000fffff4ffffffd1dfebffcf7feff
  | 1, 11 => 0xffffffff3cffefff5dffffff1bf55d034f0d7c0d00000000000000bbd754ff6dc653ff5dd3ffff1b4c0acab4430bdac0000000000000
  | 1, 12 => 0xf5d634f5ffc6d3f7fefff7fffff315214314d425333f6aff2cbf6bffffffffffffff83188154e31a0aaffc0ff28ff015400fc035c03f
  | 1, 13 => 0xf0c630553cc6c15400d0035c03455003f00d700fffc1dfc3ffc1bffffff4ffffffd0044010810400444a8abc092b9ae2014003080100
  | 1, 14 => 0x5528bf00d739ffffffffffffffff1c634557dc6d0cd4950cd35094ffffffaa9200af77f6fff3dff7fa0fe80f528ff03c318c154f31b0
  | 1, 15 => 0xddfdbffcf7fdfff7fefff7fffffccfdabfcb2fdad12a2af024ae6b220240030802022214033082100ccadabccb2bdaffbffeffefbffb
  | 2, 0 => 0xeeffebffbaffaffffffffcf3ff0335254334d4253ffffffffffffffefffbffbeffefd718fd57ff1bff0eebb553cffefffffffffff1b4
  | 2, 1 => 0xddfdbffcf7fdfffffffffffffff44f8abf092f9affffffffffffff88fd80fc20fd03fffffffffffff0a01400a000000894900cc21080
  | 2, 2 => 0xffffffffbeffec14003c030c00ffffff4ffffffd3bbff83feebfe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 276 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 276 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 276 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 276 then wireAt i else 0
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
  | 5 => 111
  | 6 => 705
  | 7 => 441
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc6d3cafb5fb37c24
  | 5, 0 => 0x7ea77b2f7d5340fa7a289f9f7802db007718523676de4f7776b04c70689a2ace685fcfef6638d13865ea2714651d8eb162d9530b61be943b5a499e0c543dab9d52cafa8d5237a80f5128acf551000d524b1e37b14a808ba04a3b31d749007baa48919fdf4883978f45ddf1fe43fe7619423966f83f9dd6533d26f4603d139e173ca2d2ad3b7567953987751b34d580623476161a33bdf8c92fe571c02fd44bc42c5948c42c18a074268fcc7224b558af213a39ef1ed6ea051e27d04d1d39a5071b6eb7cc1b01482f185ba29e164bf863146ab05013e2706c139bf4a90f20834d0df318350d596ae90b87949d080ebe8407fb6ba107117d2701ef79320002c47c
  | 5, 1 => 0xff80b406ff1c5d52f8325935f655cd5dee9f7d5fee606d0be97cad83e245c74edb1196f5d98f2dc7d90aa7fdd7dd3ce5d280751cd2672644d05048d4ce4c2f42cc3ddd88c8b315c4c60d7033c4ede4d0c3912d11bcd250e2bba4e5cabae04414bad0ff94b957f6e6b2d5ba3cb27f8d01b020ca81ac79120cac29ca8fa671365ba3795277a0ce9aa19c6a99cc97813b18961c7a2e936c76748bd5a786885a88c68814947a87cbed6c8740fb5c84b6cfc381bffafd803242b17fdbb79a
  | 6, 0 => 0x146dd678144e87421440907613be8000138fa7f9135a294c1317657212e6d71512d68f33121e890a1208b2ec10f7dc19108dfb001059f24d1034e08f100a47920ff03ee00fd089db0f9408920f3c13df0dc576640d7be6840d344b5d0ca4f57c0c76b2fc0c3f42350b8b68120abdab56097f425509013c7908fd31df08c0717608be569a084617540807ec2507b6503707793dee073b4383070b6e270709f9e606611230064fcace063edf0005f572fc0558271f0524aa2c04da8695047caf67043aed2d03f8974c0330b35302f1e7e502a69759023e5948019e8ae901766d8101680781014d1963011bcfd700d4b60800bbc01500a31e23004dba2d001ac488
  | 6, 1 => 0x2ac299d12abba3112a8d3b032a1cd322298caa252902738128a5043b287c19a728561fd3285367de2846b0ea281aa24227d9c0a327bf8f03278f668c270d561626b622e026a8ff6226a601992654a92b26354fb42629066925ad929c24e7ddb024c5bc9624c14856241a1c8a23c6143323a42b1a2366b767235e4f472327cbea2225bd2e21d8207721d6d25821c73131218bc2082139939a20ed2e921fbbd29e1f9748ee1f3289d01e377bea1e0c816c1d0e08481cb4d3181c40311a1c321cbe1bcba7ce1b4f49211a20168419f58fc019b9c868197635b718491f3e17931bff1766e7a217384bbd1736d9ea170095b5167d5873161fa33915bd53df149e9d9f
  | 6, 2 => 0x441e78e5441217be43c355d443a5743a433fa33f42d567a84281a7ff42551d85422d12f341dc336a41730c30409714be40566c6e405380cd4044fb023ed9fec53e51fe3b3d76aba23cc1d84a3cbe633f3c6ac8df3be02c023ad7d8023a7e15863987751b3961ef99390e7ca238ef97d038650d4238591bb5383ffab63839ba7d3769897236e6415536d1397b3640709b35d5c69d35887e0635636ed435389f9735242752334b79113314b5ff32998b1f317771013134e2c230d8d6f330d6f4ba307437452f8a205c2e9e1f372e92dd072e51f46b2e3e0f752dedd1902da362162d7eac952d4460b42c996e982c47cb192c32132d2bdf030a2b7ac2912b3412a1
  | 6, 3 => 0x5ac6b0145a802ec95a7bc2d35a1bbdf859ba99965967cb1f58dbfe4c58c20497589b9a1a5883ea50583c421356d50a2756cae1d25684c2e1560587a755bfcc36557784d654f4c9c453d6f88b53416f0752e68b1f52969bf851e678cd51a7fdc351516a1150fc577850e906c750e4827550e09ea750c083ea50884a3e4f5a6fd74ed591294e944b3c4e8ca5434e240b844ddb20e94d71a1d84ce69ba94bdfa5e34b8ed0cc4add3fb54a57dce949b1cb3f499b52454938518649215d7349134c5c4881c4db4856c3104817ca0d47a969a647a37985479899714762397846901bf0466fcd9d46638c1545d63c9845701e224516d08944dd5b5644c6471744233dba
  | 6, 4 => 0x71e57b5971a0c845715db15b715b5f9d70b28612706868856ff442ca6fec16c46fd76ce56f48dd226f3666af6eed94c26e9fd2286e804f296e792d746e4243826e3412e76e1a15ca6db1357f6d4702266caceac16c5e9d666c55d0e46c26b92e6ba2e3c56b3a220b6a5a9aa16a498d1169ff206b69904ec969867e2869627b6267112ea76708c68766ecd00a66a0408065727670656678ef648f1a2b6452eb0d637f2716633f9e42631f464862eafeb0627b547b61e3211861e23afd61b265a16161faa1611c9e3a61113cc25fc4a3aa5fc3552a5f3c4a0f5f16df6a5e6c8e4f5e656a0e5de319535dd99a7d5ccf6bd95cc5a1765c6222725c29e2115aef5e60
  | 6, 5 => 0x8b5be9dd8b561e308b34a47b8a65f51b89aec08a8913ce5088d605128823f90887c8f02587b1a13f8785c8f4876245c9862eae4f85ff94c58587a55484ca8634844d313283cb20bc82bd53878277192481d852c781aeace180a66c178094d00f7f8aa3427f4c7a877ef04ed37eed42a27e55dd977d76b7087d4c6e467d1a431b7cdb6d6e7c4862047be5a1f97b6d37b67b2812b17b0ea9c37b0a60e07aff326e7af336a67ae650037aca4c127aa4523e7a81f94f7a2be2bb7a27f30e79a3e8de7976ef16792e645b78f4340478b9448078a72794785978fd77171f05766ec35e74e20c6974a6c36f744fee3073f21cfd73a784447394cc8b7387c60573783fc0
  | 6, 6 => 0xa58cb23da56dac4ea5175be5a431f6aca3f59268a32156bba2553b63a1f6af66a18411bda1121991a10a1565a0fdb8f1a0dad7aea0adc2dda073a566a065672c9fe39e249fbfd4439f67cab99ee5ba439ed629319ea4f4469e9842f79e81638f9dccd3d09d58cf549ca60f549c9854c09c029e899b7ec7569b52b2589b3c76da9acff7469aa4f57b9a3c8602989f4104979436cb9708cd88964f216e9611883f95225003951b02e3947b455e94700eab946f1f6a93c13e9b92e5472992a9d173924e073f91d7069f919d96c1919d2cb591880d4b90bd7935908fe423906b263d8f8cf8c18f648a5d8e667ad38e666b998d7ea7078c917c328bee730b8bd5a786
  | 6, 7 => 0xbaaf0255ba0cc29ab9719e2ab96ffa0db957f6e6b95247afb93e8312b91fed18b906c6e1b8b8baf5b8793a14b86f78ebb83becbbb7c0a8dbb7b71e71b749d50ab62bf158b6187b80b5a64868b58dd0adb5759ab6b5681dccb533f09fb42fde76b3baafc2b35d6a39b3406476b332743ab2f03cb4b2dc0dc2b259c668b1d2b0c0b137f4a1b0bac0bab0a865c6b0a3b57ab03b1c5fb0314bbeb00b423fafedb434afe72ad6af5aa227aecd9d6cae865e5aae6d8daaae111fefadae2acaad44c3afabbf0712abac5084ab6b67d5ab4b0dbdaa5dbcceaa4c5157aa4ba25ea8758606a84c9b72a826a19ea7bee4c1a7aa426ea7741fd7a6ed644fa6768364a59a5c9e
  | 6, 8 => 0xd0d35e2ad0a41002cf89ee0ccf687586cf548207cf4a77fdcf0ecb8ece6a62a9ce5d270ecdbb6a21cd4d64d9cd4223a3cc7cf22ecbfdef38cbbe4f01caa7ab68ca285eb4ca2828fbc9dc4c4bc8bcf5c9c85246a6c82744dbc7933438c75d6f1fc75a0c71c731f1eac49a790ac45e967bc430c904c406c3f6c3df8c7fc3b8384fc3a99208c393d79fc36f2174c3409628c2c2898fc2b69af0c23a492fc1fd94bec19cda02c15e0acdc1438dfbc0eb8503c0c5fa01c0c17d85c09075edc085e4aec0679689c05d26d1bfa4fd38bf87f2bfbf1a8222bf0ddd28becb0a92be8d927ebe4ec97ebe3bf042bda35685bcede174bcb9290abc9eab44bc8aba45bb6563aa
  | 6, 9 => 0xe76e9669e76d4969e723bfc1e6be4116e6b1ae3ce5f3b30ee5c6cf04e588a7ffe54da7b3e542f83be4e004dee4db98e8e49c39aae4854eeee3b3e221e310200de30baba0e2fd77ace289fb3ce23f74c0e1d1ec39e07ba982e017b384dfd42396df56b2f6df3078b4df03824fdeb9fbbcde825745de7a6e86de3eef08de3d101addb39b1edd580b4fdc78a454dbfcf2f5daf62e49dad02734daaf4034da929287da4b3c2dda406a12da0a38ecd92bb0cad83420ded825bc9ed7d5d7bfd7cef90bd7c8ad1bd70860edd6b44116d5ba5b61d4a7d006d473ac8ad43a869fd41e6c0dd40676c0d4007ddcd3ca8f6fd1256833d11884fcd1101cdcd0f95577d0f113c9
  | 6, 10 => 0xfec35df7fe546796fe2c1ca4fe265f62fdba797dfd5cace3fceac4e6fc9a83c2fc697111fb8e9962fb62beecfb3db981facfb439fac83e9afa1b5c1bfa0d172cf9963cc4f8dff921f84bfb78f829fac8f78b280ef7658e50f6839348f643c4d3f63f4529f61649e1f60286fcf5d8d152f528b1c9f524d273f51fc91af4a36dcef49b75c0f46537faf444e1d1f4219b32f3d347f0f3ca7f98f353e2dff27dee33f1d0467af1a8011cf12be168f04cc583f038ea50f006eb1aefbc988fef8cabc4ef8bcdfbef6fa679ef15aa80eeffc9eaedccf9c1edc24080ed4873f7ed1e51c1ec7a86e0eb9e1ad9eb54f661e99a86a9e991f997e95836c5e89d53d9e83c81fb
  | 6, 11 => 0xfffc5d35
  | 7, 0 => 0x2358f6eb22f2b39022d42c941fe2a3551eb180c41e1b1b781dad523a1d8af6f41d1de2b21c567a591b9b06e31b3be7891b30b0d61acafc5219b15e6819728323196926bf194d07b418bc18ae18b98c20189246be17c5189417289902169873f51681b180167ebc1d159b56a61512820214c25be7147be17a140ddc3213cb5eb411f546a61147c85c1038dfc11020143c0f52f7e70eccb7400e49fc2e0db6ae630db3a33c0c28dbba0bacb27f0b8bbf6b0a5133e10a4a180909d73f8709d69a710858d4330801277907852a5a07540f08073b4383070068790626d8910544cdf60499b2c10396e73d0306fda902f5fddb02c7e1c601c0cf2f00f8abef002f4827
  | 7, 1 => 0x4303f2f4422b9d8a41ba41a041b46758417604ab4102d7c740fd5c89408d440640564819400015073eca17bc3da2639c3d99f5103d084ce73ca8ff913c847ce43c5cd0913be83f2a3bcc4b8e3b9517d93aefec363a9cdd1a39dbea5039ab2b1a3922a460386dc67537c1829f376a4f69375d2beb3661bf2536496b5d36309fd835db23933582615734d1c21a34bd92e3343b826d33d72bb933ac494931c32ec331bd3e1b31b30d7c30c2219f2ee1b4002db401b12d6782ad2cf45da32ce9fef52c9d909e2b5379482b3aadc32aa9504829a772d9292e66d928dc699928a5bcb42861581826c74c06265c550425029ba324c4815c2472ac89241a19e7240e55d5
  | 7, 2 => 0x68f8c50e68e6a6606874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e52664a2e4d64a040276482b4d963ff7f4763b2ef3862a89ff762125aeb6114172b608a602b60546a1f603fd0126001d5a75eec2d245ee65ec95bcd8fcd5b92ecf35b53dfd65ab5abb159bf3e1358bcfd2357c4634856713ef955fdc57d55e7a0d6557a73a054f23f9c54bb11625391b86c538ed0be526f455b52652dd551f4736e51646639511c8af0509cfade50429db5502df8bd4fd352fa4f85907a4e26b9014dc541154d2f3c8a4d1671054c50a0f34b36c4a04b0d46544a7e3c9548e4e5c048be36e948a30f4846e757da4541e8484514c0b444aae86243a4bde9
  | 7, 3 => 0x9408740b93ffe5d593d86ffd93b35b3e938a46819353153f92a47a849242763790dec3a28f0950aa8ef731fc8d8425078cac4f718b9a7c8c8b3625d88b1d15ca8b02f4388a7a9a9d88c8f86087b4a88f87052ecb868acfaf85db4289855ede98851f22be84013fe783490ab08130b34b80b185228077f719806485287f2d59fd7f087fb57db0481d7c7dc63b7c3a52057b2a9c047ac3e1087a98c06579db171877bcf31076b0ffbe76abcfae75a337077437449d739f2b397278be2071ce6c7e711403f870694de36f36b6b86f1f7e7a6ef5715c6ee55b736ecdfb846ea4acc46e13b8366d7ee3416cb455396bbf6b7e6afb3f0269fd983069904ec969415288
  | 7, 4 => 0xb2383e46b1838f47b158ad0fb14a7c74afe37ca7af99e6ccaf359018aeeee7d9ae96a897ae08364cac911da0ac584a90abd3209daba7945fab7128a0ab2fae5aaa7319c3aa6baa8baa454a00a9536d8da8d53ae9a8aceb64a7de7870a77db8c7a6ea9da8a6d91c97a68bd339a5dd0329a5cfa42ba3dc3944a3ac4ce7a1f4e361a07a6a93a039bc45a02c3f05a01373809fd23c049deb9d439dc0a26d9c26fc249bea8a5f9bca85189ba011c39b94a72a9b0132a199d4553f98fd6fd798e90a559839f57d9794217297941ecf966e67f09668f5c095f2f054956af0e495546bd09552255f94ffe11f94dbd1b494ab5faf9492ddb2947f4d45943d5a67941af691
  | 7, 5 => 0xd99d6794d916e5cfd8ec7b58d8d84504d8c496b1d848c9e2d80e38fad65b2656d62a8a16d4b5a9d7d44580a7d35f5289d358ca24d2c7c583d2a1a93cd2925225d175aa0ed111535ad0bc3a17cecbf8a6ce16f6e3cd95c2e0cd52d7cdcc3c097fcbbcb7cecb3cc489ca94fea2ca5b3b4dc8edb51ec8357a45c7abb727c629c73fc5825014c575c09bc4da6697c3d12e09c3827a75c3753fb4c2d474bfc2c42a54c2157f87c18ac36bc08ae272c060a091c026c9e4bef995f1bdd1e1d1bd66d24bbd15572dbc79815cbbfbc9c3bab4727aba8fd8e1ba2b822db9daa94fb8db3bf4b7794bf6b60aa1c8b5e0fc76b4ed1118b492f31bb413c523b37b151bb3624996
  | 7, 6 => 0xff731af6ff33d146febb539efddfc652fd533e5bfc4e4806fbadfa39fba0a51cfb236d54fac83e9afab21684fa02b812f9a8b337f8f9194ef8da05a4f8a2ddc1f29bf981f205a4eff168ee5bf07125e4f05ab396efb5a3deef6634edef2e9b0fee18b783ecdb2a90ec58a0dbec271b1aeb373cc0eaacf0ecea5d0618e9e3dfc4e9877a69e8a202a5e7baf5ffe78c552be7311744e6f9921ae68b8cd2e5f93c5de4bfa865e4386609e3e26d6de3412cc1e2e2b38ee1f09bdde173acfee0e498f6df9a4d5adf35f6a6de1a1845dc5b1b28db7c6105db2c04c2dab6ff36da067d68da02dafa
  | 8, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c0a94172c09075edbc1d1430b40748eea0e187956e42438269904ec962a89ff75d017f514e31041e46d9577144efaef6448b5842358f846f19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8ca90809800000000000c00a0a0a400005310520000000000010005002880192a4202600c8510c1301000a04010053548404c0000280244000000000001caa10401800000000000218a4202600001510c20062a908098062101038c0230649006001a521013008aa104018053148404c0290a22026019440406300000000000200144304806188410060188404063002c82c8098062101048c00a0a42026018850505300
  | 1 => 0x28084900000c9320800000001c202000000a10100000090800000001840400000802020000000005002828610000080048800008610040000018122000019205100001150388000000190202004300620000290809000001502880000a4a184000040441200c428a809800005043080000808a0400001400220086a908098041548404c0182a420260149521013006ca908098051548404c0212a4202600001400e200
  | 2 => 0x2c209000014c404800000101c400004500e20000218841000000a048800000000c200004300a200002128410000109200800008080c4000042406200000aa01100000d5048800008081c400000180a2000022a01100000c1300800008082440000000c110100212091000000201880000a010a400001548020000288809000004132480000a2a024000020006200002020510000002048800008a9004000000002101
  | 3 => 0x1824010000000420404008282440000304062000018a86100000162008000080a0040000105092000001c09100001014308000060824400000180e200001a842900001090288000086004400004350c200000008608080101314800008a192400000080a2000002c86100000410488000020a18400000590120000100051000014032480000628044000043012200002284290000014048800006481c4000025002200
  | 4 => 0x19286100000c1038800004a08240000511092000021040100000812008000020a1a40000404c92000028284100000410388000060882400003544120000000808828010d0288000064804400004140a2000001407100000c132080400608144000032480200002020110000115104800008481c400000000e1000029a809000010d200800008680c400004148020000082051000014c424800004001c4000043412200
  | 5 => 0x400800010c03880000a2182400004150c2000000028080000c1430800006a814400005150c2000019203100001014348000080a0a400003140e200001920910000101200800008098240000434022000020a011000000041440000a4a024000030402200001aa40100001094308000062814400004540a200002886490000101424800006290040000424022000000009080800c5048800008681c400004140e200
  | 6 => 0x42880000003144000000182200000010d100000006408000000400400000021220000001011000000084080000001044000000218200000000a100000000108000000204400000018020000000c9100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100
  | 5, 0 => 0x90813020812110a11061000060f0306060b0e0d0c0b0a090807050605040302
  | 5, 1 => 0x111d060c041c1b0d061a0a001906050306001806170c0600110b0e16150d1411
  | 5, 2 => 0x27260b0e250a09080d24131b2322061106040d02210d0a13062005041f03021e
  | 5, 3 => 0x6060c1e2b2a0a0e29040908020028
  | 6, 0 => 0x143f143e3b3b3d383c3b3a392d383736121e1235343331123231302f2e142d2c
  | 6, 1 => 0x3a394d4c144c1e4b122f371e4a2f062d39064948471246391e45444342414014
  | 6, 2 => 0x2f5d3d5c385b38315a591258401b145756554054382f1e2d53521e51504f4e2f
  | 6, 3 => 0x14396a3f1469686766652f3c5e3a643140315053631214625b2d6160385f475e
  | 6, 4 => 0x38721e2f716f703e6f1b6e314c1b382f356d304f382e06126c6b511e1e141439
  | 6, 5 => 0x7a5e2e384e1e1c1d797877764c751e4c422d1e481e1c1e522f714c7031744373
  | 6, 6 => 0x4e12833b14823c38581281803c7f7e68745e12387d387c712f7b3a121e683176
  | 6, 7 => 0x6b318a51621e6d893988871e3669382f3d34536f39861466763b5f144785845d
  | 6, 8 => 0x404c2f1d8f8e5e8d068c1e3d141e49393838381e388b3a627952447612643806
  | 6, 9 => 0x5a7a1e411b9612371d95942f4c579312882f9238313c912f90371e124012521c
  | 6, 10 => 0x6a1c2d9b6f401e9a683d67663d575e393a1b5012992d9897126f122f2d3d5b37
  | 6, 11 => 0x44551e9f422d3d711e70142f9e4c2d3836391d346d88374a312f12389d9c7637
  | 6, 12 => 0x745ea23d3a524f2e4038794d2f7776122f401e38524a3814a149314ca08c062f
  | 6, 13 => 0x3938621e60a52f5c39a35ba483a339624c825a3a1230123a381b814c57553c38
  | 6, 14 => 0x2f624d3577524c40316d302f2e386c39a68282646a3f38686766645e1e125038
  | 6, 15 => 0x4c6d123c2f12a836a7386443398f55341b38718c143e703540387e311b7e3014
  | 6, 16 => 0x412e4e1e319637791e3577141e3c123d763c123014aa592f1ea91e481b3a411e
  | 6, 17 => 0x1e9d5d374058adac839b9a821288582d81702f97745e1b391e120645141eab38
  | 6, 18 => 0x523c58426b14141e5169b2b1551e2d5eb01e69af431e5a6d5312144d5f477eae
  | 6, 19 => 0x69b88c4da3381e1eb78f31122f3a148c4a14b63d1bb5b4381e6a1e3e6b3cb362
  | 6, 20 => 0x121e5c2f52bc1e347a1e41bb961d371e122f1b12558c4738ba3d4cb91c144f39
  | 6, 21 => 0x1bbebd9d5e38373f3812449b9a883864127e5e2d38625160977737701243382f
  | 6, 22 => 0x6c
  | 7, 0 => 0x1ec639bf1214593c3bc5bfc4c3c21e598814c13d3bc0143859bf12383b591259
  | 7, 1 => 0x14c3c9c5c4c31ecb1ec5c3ca3b144014c34014bf3838c9bfc63b14c859c7c238
  | 7, 2 => 0x88bf383b141459c3c6c4c71ec88814143b3ac4c3c614c8ccc5c4c812884c884c
  | 7, 3 => 0xc34cc4ce38c51288cd3dc6bfccc4c6c8c3395912cacc1ec51e143140311414c6
  | 7, 4 => 0x1231141e128812c414381ec4bfcfc538bfc83c885914cbc839ca88143bc8c9ae
  | 7, 5 => 0x38bf141e3814c31e5938c51b3ac65938c5c6143b3b121e12c6143812c438383b
  | 7, 6 => 0x1bcfc03bc83888144c1b14c3c63d8812cbc3ce12141414c5143b3814c8c812c4
  | 7, 7 => 0xc41414c5c81ecd14c31ec63b143d3d881412c3c1ae143c14bfc4591438aec838
  | 7, 8 => 0x38c44cc8bfc3bfc559c3c8143b3838bf14121214bfae40c0c3123bc75939c239
  | 7, 9 => 0x39c48888123a3ac51ecdbf1259c414c63838383dccc8141e3bc5c888c0383bc1
  | 7, 10 => 0xc9c8c9c61eaec3c888c41214cdc6bfc514c659c31414c5c4cf883a3b141e31c5
  | 7, 11 => 0x1412c44cc51438aec6cec588c3cec6383c3c1ec040c83a12cdcb121eca38c414
  | 7, 12 => 0x141431bf144014881ec43b12c7c238c614c6121e1ec5c51414c8141e148838c1
  | 7, 13 => 0xbf1438cf14c01414cc883b38121bc81e1431c5bf1214ce3cc3
  | 8, 0 => 0x1214121212141212121212121412121214141212
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 204 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 204 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_784 : ∀ i, 784 ≤ i → i < 789 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 789 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 398 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 398 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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

def target (x : Fin 6 → Bool) : Bool := (18442275799331512352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126039__k10_aux

theorem PEqualNP.Outside.V_meta_126039__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442275799331512352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442275799331512352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126039__k10_aux.upper, PEqualNP.Outside.V_meta_126039__k10_aux.lower⟩
