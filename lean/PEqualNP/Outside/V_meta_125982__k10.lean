import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125982__k10_aux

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

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xff33ff3388008800ff33ff3388008800ff33ff3388008800ff33ff3388008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf030f03000000000f030f03000000000f030f03000000000f030f0300000000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff33ff33cc000000ff33ff33cc000000ff33ff33cc000000ff33ff33cc000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc0088000c0088000c0088000c0088000c0088000c0088000c0088000c008800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xf030f03880088000f030f03880088000f030f03880088000f030f0388008800
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff33ff33cc008800ff33ff33cc008800ff33ff33cc008800ff33ff33cc008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf030f030c0000000f030f030c0000000f030f030c0000000f030f030c000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf030f030c0088000f030f030c0088000f030f030c0088000f030f030c008800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (3, 11), (8, 40), (9, 11), (9, 41), (10, 11), (10, 42), (34, 32), (35, 33), (34, 42), (35, 43)]
def r1sG : List Nat := [0, 1, 3, 8, 9, 9, 10, 10, 34, 35, 34, 35]
def r2sG : List Nat := [32, 33, 11, 40, 11, 41, 11, 42, 32, 33, 42, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [38633820135456]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000f8fc4a36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfabcfccd4a76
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (8, 40), (10, 42), (34, 32), (36, 32), (34, 42), (44, 40), (46, 42)]
def r1sG : List Nat := [0, 8, 10, 34, 36, 34, 44, 46]
def r2sG : List Nat := [32, 40, 42, 32, 32, 42, 40, 42]
def mpG : Nat := 0xff
def pool6G : List Nat := [50775877230624]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8c6d0ac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe600a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

def isoMv_58 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (7, 15), (9, 11), (10, 11), (10, 26), (13, 15), (14, 15), (31, 15), (18, 26), (19, 27), (24, 26), (25, 27), (30, 26), (31, 27)]
def r1sG : List Nat := [3, 7, 9, 10, 10, 13, 14, 31, 18, 19, 24, 25, 30, 31]
def r2sG : List Nat := [11, 15, 11, 11, 26, 15, 15, 15, 26, 27, 26, 27, 26, 27]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [34218525264651]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xccc4bc34
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ccccccccffff0000f0f0f0f0cc00cc00aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3f33dbfe030e2c362aa7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffc400e2fffeaef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (3, 11), (7, 15), (8, 40), (9, 11), (9, 41), (10, 11), (10, 42), (13, 15), (14, 15), (47, 15), (34, 32), (36, 32), (35, 33), (37, 33), (34, 42), (35, 43), (44, 40), (45, 41), (46, 42), (47, 43)]
def r1sG : List Nat := [0, 1, 3, 7, 8, 9, 9, 10, 10, 13, 14, 47, 34, 36, 35, 37, 34, 35, 44, 45, 46, 47]
def r2sG : List Nat := [32, 33, 11, 15, 40, 11, 41, 11, 42, 15, 15, 15, 32, 32, 33, 33, 42, 43, 40, 41, 42, 43]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [51879700602912]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 29
  | 5 => 86
  | 6 => 27
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xebfb781bcb53f1e6ca206524c9f5ddd6bb8273d3a1df4980826897337c691a877b83300c7afb449a77834dc177208dd2700adf8069285bcf689d8ce7676681ce640ee1c46096eaeb3a78362a2f0c4b802edc5cc92b6465f01a29422719c68238191983a515a18ccc0e65b7f60cd9c80e0aedc11d
  | 5, 0 => 0xb999cc26b970fc94b51216cbb4b6b354ab6e0511aa5e4b1ca835d8cba7f60e38a3ae2370a2328642a088bb9f9c2082a89c0f89c898fa57c191de7b0e8dc9fe8e8d56c5b38a2428ec899c58c986ea4c83859250038338758a7c1ba1ea7bde9db27afb449a7868fb9f77834dc1744376e47167d63b712829596ce020e06b6f1a7c6b6a5fa7696667d5628966b05d0c34a75a6576415852aa0a5802747a577b06f95469d3ce496a51f5463cb7eb4617139e44bc3031432eb00542c4c11241ab16bd3ea6faaa3ae75c9b33f32efb30a1b3ac2fbfb5e12be83d99226161932156b495213471ea1e8492181e5c61d51c85056e19fcdcbd163871661318d4f80f49110e
  | 5, 1 => 0xff86bdfcfd7e11e2f2fb4bb4ec42ee19ec10465be7bb38bee14790c3e10fead8ddfd62dfdddd090add076d0fd975ad84cfe76057ce860804ce512dc7cb17515ecad4efefc6b73912c6197f3cc4efad0fc3e012bcbd1ea264
  | 6, 0 => 0xef3886a8e9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4a088bb9f983672418dc9fe8e8151f4be7f3856a27bde9db26bca2ef067219c70578aea25499cf9b33f42ac8c3c6da0a33c08d0233b576e7916f3d7c0058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccffff00008888f0f00000f0f0cccc00000000ffff00000000ff000000ff00cccc000088880f0f00000f0f
  | 0, 1 => 0xf0f00000a0a0cccc0000880000ff000055fff0f00000000088cc000088cc00ff000000ff00000000ffffff000000aa00
  | 0, 2 => 0xf0f00000ffff00000000aaaa00cc000000ccffff0000aa00ff0000000000cc0000008800ff330000ff33888800008888
  | 0, 3 => 0xfcfc0000fcfc550000005500aaaa0000aaaaff0000008800ee000000aa00cc000000cc00333300003333333300007777
  | 0, 4 => 0xeeee0000aaaaffff0000cccc000000005555aa000000aa00aaff0000aaff555500005555ffff0000aaaaff000000cc00
  | 0, 5 => 0xee000000ee00ffaa0000aaaa0f0f00000000fc000000fc00ffcc0000ccccffcc0000ffccbbbb0000bbbb444400004444
  | 0, 6 => 0xeeee0000eeeeffaa0000ffaaffff0000f0f0880000008800ffff0000ff00cccc0000cc00fff00000fff033ff000033ff
  | 0, 7 => 0xfafa0000fafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x51314740c51d240d115040c83c740c23c140c214e40c51cd40c830740c230140c504a40c52ca42051c9408504940c81c0418214440c20404
  | 4, 0, 1 => 0x18230740dc14740c56c740c505a40c815940c215840c814140971d640c541540c814740c214140c214b40c50524
  | 5, 0, 0 => 0x84214725430851c15843087014314775550c231d65451da74950e014775425c774950c769d014315d64a50c214441434451dd5085759254309f15050c2147794309d6405
  | 5, 0, 1 => 0x98214475431476a450c511a754344575950df15a75430851e550c51da8943085919584308c1d430851e350c8147754308589950c22051d610c51ca50c2141754330769d5
  | 5, 0, 2 => 0x8c1dd2543085419584308f1d43a8215050c2147a5430971dd514774a254308575950032051d02147256500308505030851e850c774029540c2147508774025430859c75
  | 5, 0, 3 => 0xc51e4294308c1e250851e425434c51e458432051d4308790050c51e229610c214150851e22543b051dd58430851d43ac215d50c51da414308788050cc1dd294314769d5
  | 5, 0, 4 => 0xcd314775610c215950c51dd29460c214750c21d0014214774950c21727543c451e450c569d6543a8569d50c2307914314777050c2169654316f1dd50ee0851d4308776d5
  | 5, 0, 5 => 0xc51dad14308c1d05843147694314740a50c51e329421474095
  | 6, 0, 0 => 0xc2e051dd600314769d50c21771dd60c2147749600308575958430851dd60f60851dd60c214769d60030851d050c214775969830851dd60ea0851dd60030851dd50030851e450030851e25d430851dd6
  | 6, 0, 1 => 0x308c1dd5cc30851dd600314774a500214774950c214711d600308774050c27c51dd60f10851dd60c214774a60c24c51dd60210c21475
  | 7, 0, 0 => 0x30851dd5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd7633ff80cf2b82335800ffe003c0ff0cd6030351f7
  | 0, 1 => 0xf2a823358000fd67fca8008d60303f00f001fffc0a60
  | 0, 2 => 0xf2bffc0026e0d4033ffa60f0200300800f2bfce2480c
  | 0, 3 => 0xfffe3140590ab29bbc0800e0298300d803289ccca7f3
  | 0, 4 => 0xef69bbffd8c00164680a60afe9bd53591ffe9bbc0d80
  | 0, 5 => 0xe03f83eca6e0d4003c0f80fd7633f5ffcbba9fd11580
  | 0, 6 => 0xef7fbbecffefff82200800ffffc335d80f2bfe0ff27f
  | 0, 7 => 0x3eee6e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc3eb3fffff00382330100ffc54ff0ffccc3eb3ff1f7
  | 0, 1 => 0x382330fac03c00c00000883ab00f003003ab3f0ffc
  | 0, 2 => 0x3ab000eac000003ffffffc054330facfffffe20eac
  | 0, 3 => 0xcc3eb150110ab3bbbf0ffcec3fb330fac33c14ccf053
  | 0, 4 => 0xef3fbbfffff000002a0eecabfbbd53111fffffff0ffc
  | 0, 5 => 0xec3fb3fcffeffc54f30facfc3ff3f0ffcbbfbfd10100
  | 0, 6 => 0xef3fbbfcffefffd6e20eacffffff30facfc3ff0cf053
  | 0, 7 => 0x2aceee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
  | 5 => 30
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa0b22b5ef3886a8ea2a252fe7e3654cda4abc94d4683e24cec1e1d5cc33711ead142de7a7e636ca823f9d0e7fec20777b86ccb678fd1a206e3dbf6c5ba028a84cf6d8ee499cf9b33b576e7937bfde2831b9e72c3029c4c72f9f757d246b0ba318d1728816f3d7c0137fdc2e0b71dc2908e81e62058fe465
  | 6, 0 => 0xec19ac9ce2354b11db303c9fd0d157b62c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xb695fb5
  | 6, 0 => 0xec
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 27 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 27 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 10, 11)] (by decide +kernel) (by decide +kernel) low_58

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 32), (8, 40), (10, 26), (10, 42), (16, 48), (18, 26), (24, 26), (24, 56), (30, 26), (34, 32), (36, 32), (34, 42), (44, 40), (46, 42), (50, 48), (52, 48), (50, 58), (60, 56), (62, 58)]
def r1sG : List Nat := [0, 8, 10, 10, 16, 18, 24, 24, 30, 34, 36, 34, 44, 46, 50, 52, 50, 60, 62]
def r2sG : List Nat := [32, 40, 26, 42, 48, 26, 26, 56, 26, 32, 32, 42, 40, 42, 48, 48, 58, 56, 58]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [68437051187232]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 2
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x797d74875f20d46c
  | 5, 0 => 0xb88e7d9fad0b77929e7b792b60e3fb451a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa00000154015401540156a802a802a802a804444444444440000aaaaaaaa0000000154015401540000028282828282828284444444444444444
  | 0, 1 => 0xaaaaaaab1001100110011000888888888888888d555555555550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3514432104
  | 5, 0, 0 => 0x7510b53710a5375195835105371065
  | 6, 0, 0 => 0x375105
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf83e0738c718e756b20ffc018c7035a8056b2c
  | 0, 1 => 0x3ff084314a69ffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e8318479cf75296cffd37ce7b800005296c
  | 0, 1 => 0x2c94a5b16b49fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdf9cb9ae12e7098a92b752492d509b385d3f3cd651aa8af18057e2215cffa9b0c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x98
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (3, 11), (7, 15), (8, 40), (9, 11), (9, 41), (10, 11), (10, 26), (10, 42), (13, 15), (14, 15), (31, 15), (47, 15), (16, 48), (17, 49), (18, 26), (19, 27), (24, 26), (24, 56), (25, 27), (25, 57), (30, 26), (31, 27), (34, 32), (36, 32), (35, 33), (37, 33), (34, 42), (35, 43), (44, 40), (45, 41), (46, 42), (47, 43), (50, 48), (52, 48), (51, 49), (53, 49), (50, 58), (51, 59), (60, 56), (61, 57), (62, 58), (63, 59)]
def r1sG : List Nat := [0, 1, 3, 7, 8, 9, 9, 10, 10, 10, 13, 14, 31, 47, 16, 17, 18, 19, 24, 24, 25, 25, 30, 31, 34, 36, 35, 37, 34, 35, 44, 45, 46, 47, 50, 52, 51, 53, 50, 51, 60, 61, 62, 63]
def r2sG : List Nat := [32, 33, 11, 15, 40, 11, 41, 11, 26, 42, 15, 15, 15, 15, 48, 49, 26, 27, 26, 56, 27, 57, 26, 27, 32, 32, 33, 33, 42, 43, 40, 41, 42, 43, 48, 48, 49, 49, 58, 59, 56, 57, 58, 59]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [69540874559520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 46
  | 5 => 203
  | 6 => 791
  | 7 => 376
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffc0f440faa9d687fa5b67f3eeb5f850eddc03bae73c0bffe4de9d3de2d17e90de10ea82d0ffe8f9cb9146bfc7e8c2a2c58f1a14ae2206b5ac204a5ea510caf4a193571f9a3bad8c9631f76e93cd304e91245d3f911fd25f8fe6aa168f86bb1e86e1630b83c822ad80b52cb87f893ba17bd47dc571649855696113c167022e3965059fc961b7cb65618857755de4608c58e9773b58d6e18845c3bae043664c1e38fa5ca5297ce5611b2f1bc918fb55ce0d7d7c5c087a7f58
  | 5, 0 => 0x5321fa1752a1e5284f4eeb0b4dac63854ce82d5a495aae4748b0e84347d10fa1457a831344efdf4644d13c5744ce233d43664c1e4094883b3fa002ba3f3c42203e9f94833d73a36c3d683a743c00849b3bdd316a3b033cd43ada8493385484e9377c4b01376b62a43705acfc3205d657316371cf2f06030d2ef8c0d32e1546352dd0c0a32d46c04e2b7ce4382b38239c28e8e2b32564037223b8d8b12359f919229708d51e7d74a21e47d2c41e31a8e51d7b9b801b4dcd3218160f3315d7c1b6150ffbbc13cd542612e25db21273a0bb125099361124a81f0fca8ee30f5b46820ca3b5de096a31f5092c6ae3087351dd07636018064fdf2f0248ce51011cdd3a
  | 5, 1 => 0xabbfc77aab23472da8b70c1fa80e11e4a78b1b08a5fe1aa2a5ba32e0a5926d35a49c0a4ba2ace5fda20dfe7ca183493d9f6858ca9f36a4059f2937f39ef854919cb00e2d9c7df56e99eeb7f397c0014d96f6173f95f3118592083b51908d8538903d682a8e81d3b689fd1af987bbfb6f87a9d9ff86b7153686900a5885bbdbc782fbf69082f3098a82c0470981e1a7fa7f03893e7edc135b7e0a38517d1dd8917cbf894e78ca970676c1385676a41e7b72d165627267307b725503076e9ffb116e988d156e1e1a426ce7583b6920afd867f4bec166228ee865cf95745f4f66ae5e3b7afd5b9e90425877d33155a1b87255646a00554f577d545c92b45395e6e4
  | 5, 2 => 0xf7913ec8f675fb78f56b7f5ef26ecbcff264bc37f08a5a96efe4877def527c95eeba9039ed29354cebe13b58ebc94ce9e7f06c4ae73c4d8ee6498d76e4de9d3de4c937d6e463135ce349c154e22d262ae0f46968e0bdb74fde55adb7de470b79da7b952cd9abfb27d95ae8fad94fa415d82ef7e3d3d93da2d2c58d4ad2ad4c8bcddc65d2cd2e0152ccb074bbcadc9288c9b0a171c8fbb6dfc5820f85c4dd69cfc488a93fc462bdd3c3b178b8c01f57e9bff5c5c1bfa9fa04be8bd16fbd7b71e2bcdd6acebc8524abbc59d8f5bb8bfe25ba346190b9d220f4b869e42eb6884cdbb5dd3c6bb4296753b3ec9eaeb3e18c76b3887991aedf047fada15156ac341266
  | 5, 3 => 0xfebcc664fea8af4cfd90d54dfc54c716fb37bd0efa5b67f3fa59ef5dfa492462f9dd8d02f91d334bf87666d4
  | 6, 0 => 0x10ea9867109c110e108dfb000fed50c30fe26f070fb57c4d0f7412130efe74480ea891aa0e4501d60e3d32890e3592780e00b5b80dee402b0db0d3410da2053a0d8687440d4691030d1f77070d1cfedb0d0d23d50cdf040e0cc42d5e0cbd9eca0c8323800c8310380c62a1b30b61c3970b3684c10b163f130ad22eaf0a3edfed0a1d2b910a0d2c4809d15fd4098255a8095e84ee09213d850915f23208b3373f088de296084975360816162107f0940f071ebcc607197a3a063a941006371c0905ff187405fb51a50502b60f0496977d0496165b04498ca60336944e0304758502a3026c0283df160184e6ce0104833000afb2ab0091daa4001492510012918d
  | 6, 1 => 0x246fd2e62424837a240a866f235fe5c221fbdc2d21f0559321d8d4a821d7edd521bc88db20c3fe2c20baac1320a7df2120a75a51206a0b29202745e31fd0eb6d1f859c011f4a28031d5b97f41d3ed48e1cb356241c970e8c1c7283ac1c0018a91bef46a61bdc203c1b59c8011b3bd5c31b1f42ab1a1ebdd119f7a8a219ecd0ff19d6da6819c730b1199b9aa81987414b195f86c518b7277f18917f9418160f331803cba217f524f717c5a2ad17b900e117aa5e9c1766aa841746a36f16d7da8b160d769415a3cf77154be6081497411e13e6aabe13b13c8e13a7d65e130f049012dc1a021273a0bb1251d1ed11ef4f8411d109c311ac0b4e11220af9111976c6
  | 6, 2 => 0x3bb02c833bae892e3b97b0ca3a6298873a4ffc3c39fc0d4a39aa4f6c39087472389f1170389bf4763898e15c3815a4563802ae273801359137c160c637a541bb3784d3363582312935389f973500b48434f7815934b7dd44347369b934493d973387c5c43370c690336ba6b93312c59232c3ca6c32a284ca3205d6573187f2b33140e9f631371e60309887f33018f5cb300b40763000b0312f06030d2edf4f5f2e9abc662e8a01fb2e1671db2d7eac952cb458b02c05dd8b2c03ea872bef8c1d2b8ffdba28a96de82888ff63281571372800d2b027e213f727bc39d02709954426f7b5b526cd53cb26c5dee726aab89b268222142611ef1a255630fd251e0758
  | 6, 3 => 0x51a88ed951539d884fc72dcf4f5a6fd74f0675824e8eef6e4e42782b4e3705ff4e2f66ed4e27cff54d6b1d644d09a7604ce69ba94c9323814c7d48184c270de14c2526b84bcfe8664b6031614b3060ba4afbdf7b4a993d914a70c6a14a5305234a4de9fd49a50a45496afadf489e311e482de42047edb25c47e57c074794b52f47610a6f4711782945fa17f045eb319d45d63c98459be4e1450622cc44e3171544d2c58c44ae779d448e9c834479c384440871a743b3b11742062ded42030925405097573ffbe7613fea2dc83f698a2e3f2a27e43f18214c3eedc8a83ebf5c103e3d99173e12c7723d9d81a73d9ac6f13d067e8e3c6778b43c2c038e3bd21702
  | 6, 4 => 0x67b43ff06785dc5d671555876707a41566e1e60e667b89e2666b8f83661afb9564ef0a7e64d792ef64a43ca363e4ce2663e3b7f263b37752631e225662fefad062d8cb5d62b44a58622c5a996186cf6060f9233c60a462ac604f49695fae7b465f71edf25f1f3ab55f16df6a5edaf67f5eab043a5ea41ea85df4b9f65d9c6f815d5aa9fa5c70547a5c5a3bc35c37300c5bef18b95bcddc7b5bb936b75b45a6f85b3cd45c5b2e4aac5b22e1b45ad8fd485ac9a1cb5aa8d6f95a520a135a28d60559e1e4e458a0de18589b9a1a588bb4f0573e46bf56cac6b85629f485560f2c29553bc600544fcdfd540cc15553ddd8b053b9ba095363b5f5532064855304457a
  | 6, 5 => 0x7b94d03d7ad161ea7a7ca15a7a2788177a145c4e79b120f1799e547f7959378278a8eb4a78a41d527854aa25777c2b72774aaa7a773ac1387736eea37678912576327a71761c9d4f7618c00975fc2eca75bd881975300ff774b13bf6747f652874391d8f7412a8d073cb755b71e3024d71a877d9718a2126717ceefc715db15b70fd72ea70e70f4f70dca15770259ab4700393376ff4f70f6fb5626e6e7d846d6e280cab6df384186d9722a26d815ee96d80c7d46c78282b6c5e9d666c1c3b6c6ba4adbc6b80cd876b38251d6ac9794f6ab54d1e6a5d63af6a36bc496a2c09ed6a0e41c86915d84d68d233916821124f68155dca68000ea367fcb91567d940b2
  | 6, 6 => 0x8f648a5d8f37bfdb8f1475508ebe64da8e8d954c8da3b4098d5a4cea8cb1b5888ca614038c5aa2518bd599ee8b6e36028af75b378af19b8f8ae435ad8ad5b1988ac8737d8ac53f3f8a8f738e8a58178c89cd35bd89457067885bd500883db46387846d87868e67f08652679d864973c8863a3153860c10c385d6dadd8588d3bd857ae7078577a5ad855a7882847892b5842ce61683db047683ac3a0d836fb0fb82ee16fb82787930822b0cab8214c8978192c874814c260881414c0580f5fc9980e86ade8095c4a27f6721617f54279a7f0d52947edae2da7eb41dca7e7658d47e2836837dffcae67da655b47d0a0dee7cd889d67cc86c177c1325617be78f45
  | 6, 7 => 0xa655fa48a5e581dda5ae1eb4a54674b0a52e65f8a4f7cd00a4bc745ba4a14780a402fa5ba3b3a64da376dba8a3622b25a2c78c72a2753f31a26b989ca2592026a24b2a17a22d274ca19e3635a19076c3a01f2f5e9fdf0d1f9fc91e429f1bbe409e7991e79e31fd9a9dd91c739d70937f9cff4ebc9cd00f1e9cbe307e9b2e8cc29aafff8f9a422ff29a201cbc999a3d4899883cb5990e05fe990056b9981c464697d3c95597680ef1974436e1971839ac95a7389d956d0eeb954e3b7095455bba94e71d7594b3c2b8947b07d59419aea4935d4c5392f9ae4292c42ceb92a80de091f8757191f62803917ba10e917016bd913d2d1891334623908d853890113c01
  | 6, 8 => 0xbb67b744bb3a4e15bad45c55bab9cb9cba674d1aba39020eba389caeb97a9880b8f3fceeb8e7ab40b83f4791b8287c85b80a3c48b7d09316b7beecdcb7958c7bb792a617b7211efcb712653eb6d65d3fb4f52e3eb3cb608db34bd9ffb326e086b312af53b25b0c10b244fabcb23775c6b1d7cf0ab16bb96ab148adb3b02a2632afedb434af1d9a68aedc9593aeb1faadae81d745ae809003ae7a07f8ae6c52a3ae651889ade4d713adac92cbad40cc1bad245454acc127e2aca9c63aac638bfaac637b96ac4072a9ab48556ba8f88700a89a1b07a8681c0fa82bb8c1a826a19ea7ed6ea1a7b7c239a7b0dceda757f10ea6b8a354a67e52b1a6768364a658c104
  | 6, 9 => 0xccc65f87cc334abecc1cd420cc1411e4cbe21467cb8faf96ca523637ca20c209c9e6c268c949a14ac89ff666c85246a6c8449151c7dce7d7c7cde28fc786c63dc783f4afc7752a6bc75463afc72edccec7230208c70a293ac6d58938c671b35fc6493954c5ee501dc5d23112c5c9a184c55adcc7c545c248c51c6a56c4f074e4c4a34fb4c426ed59c3f8feffc3dabcc6c3b3cea5c369c7e8c29c6e62c1ef852ac1c565cdc1359443c0c020cbc0678d3dc01d00d3bfc8a5bcbfc3819cbfc27170bfb4dfb5bf92bc18bf7aba95bf06a4a6be9372b2be753079be674599bdd26ba8bdca9c5bbdc2560ebd8092a1bd575833bd31a824bccc3fbdbc43d74abc2368c5
  | 6, 10 => 0xe164f719e116d294e112c699e0d07bbae0b0c46fdfc17743dfafae44df92b4b7deb61762de72d661de236814ddd250e6dd71a4dadd64a144dd580b4fdd28300cdc77eb1bdc471b8ddb14ea86db0fe5b7dac87343da8da349da3fcbebda3fbdddda38e2b9da383ba1d9a8cf76d96a2915d9368b2ad8ec8c0ad8ab21d0d7a2db09d65abd9dd64b301cd62b4150d5eebbd0d4d98ad4d4c2cab9d4ab712ad465a541d436cf52d3f55cadd3f3e417d3c59704d3b3924cd37781bcd3477cacd2c96b96d2c7f300d24d01efd24b90a5d23889ebd2355e25d11f6974cfb488accfa8f22ecf1305d3cf057418ce889795ce4f4ae3cdd98301cdb603e9cd9720e3ccd12704
  | 6, 11 => 0xf648c1fbf5e99f23f5b8745ff59bd365f585ad9ef56a632ef4e1cbdef4938c9ef44ca7acf3f7bc57f3a29c3ef2f600f9f267ed52f1b3eecdf193e4e2f16d2c8ef15d8e07f06ac93ef067f3cbf02ec572f012a667f0089112ef3db384ee50d3f0ed8ac93fec69267aec127ce9eab4c620ea87a4ccea03d09ee9a59627e989771ce96ce7c0e95e0499e92b2b22e8e3246ce7fc7670e7c4fbd7e741c2f6e72dd086e6f82d98e6d773fde5bd4c76e542f83be4f70d5ae4cbf354e47777d2e41f8e63e4161dc3e3fb0dd6e3f69acae3bc1014e38763b5e3676c3be3617914e30426afe2cf8d57e2a75042e298110fe243507fe23609b5e1ee373ce1d83598e16c1ff8
  | 6, 12 => 0xfedee8d1fe6faf54fe6ba077fe4fb680fe2e9116fda96cb5fd6e64c1fd5abb6efd33be10fd03f230fccebbc2fc961bd4fc89bda6fc0383f9fba0428cfad792e2f94426f2f8cc4074f73b4836f72b3982f715903af6b5bc52f68924aa
  | 7, 0 => 0x31c32ec331b30d7c3138d49f308358cd304644a52df05a092d6782ad2cfda1512cc710002c8c60822c6e01d62c4612372b61f5292b5379482a9b23e429517290290f7cbd27ed790926e602c326c5dee726b6092924f1d90e24c4815c244dff91241a19e721fbdc2d21f40ce021d8aa18212bd53220c3fe2c2039fdd71eb180c41c1160c61c02e4e51b9b06e319728323196939d214c25be71444561114352eb4141f8fdd140ddc3213a260fd1295c32810ea9867108cbea20e62c7b30db6ae630d31a8270c56f7340b8bbf6b0a6e47250a4a180909213d85080127790700687906533b140564122f054abf390499b2c10451cc9a01dd076b01c0cf2f002f4827
  | 7, 1 => 0x5390ad19538ed0be532064855310cae851726d4d51529dc4509f8ca3509cfade4fddd8694f2308104ef1c5a04def43ed4de98c734db2e7a14d2f3c8a4c9baf514c8d80f44c50a0f34c1021324b36c4a04b0d465449d837ae494aa4fa47e5621747b0d43a472d973446e757da46cd9c5046c1819446bd38664633febd452bb7f64488eff643cfd02243c21acd42a809fe4140373440c92568408d44063eca17bc3e22f7d83cb817103bcc4b8e3b8c25f93a842e223889bf72386dc675381d549c37c160c637a0f24137890e22376a4f693661bf25360a5d8635db239335d7bc1835895b043471866a33ac49493387c5c4333c7658332ee49d32c6a5cf31dfadd3
  | 7, 2 => 0x868acfaf861a5c8185b3ccb1853493fa84937bae83490ab081c95283816845138130b34b807372d07db3707d7db0481d7c2d3c277bd48b577b901b097a98c06579cd3ffc7975568d795af5387831aaa378101b43780e408477afb277773a3b4c75a33707740bdf8c7278be20711403f870f150467011161a6f36b6b86f014b916ee55b736cc11cc26bf88c416bbf6b7e6bb76e036a75398c69da4585690b0d3968b3dea4679e3ab86608c413652df3b56414f72b63d8096f62df6521628c80ec62615f4b61b3740a60c081b7608a602b5db7a25f5ce560465b3f00bf5b1760205a7232805a0f56b158bcfd23574464ab563a3637561e30b355bd5567555e780a
  | 7, 3 => 0xb1cb75bdb1914e94b1838f47b14a7c74b13c8e04b0b62913b0750ad5ae08364cacf2671baba7945fab7128a0ab2fae5aaabb0592a8fc3611a888922ba831e22ca77db8c7a690c6e1a64e8b36a4ef5610a4e7f955a392fab3a2753f31a240ba31a103dc80a0c6aa12a0c5688aa0506e97a039bc459f1d56679ef0436e9da1d2b89ce2885c9bca85189b8d905f9b5cbbda9a7f96a99a6daa2d99ba5c9b97e41072967edfc8966e67f0956af0e4956a5a7b95546bd09504611494acc9529492ddb29434b0fb92c42ceb92a935379242763791594c23902d5b0c8eda536f8c0b847c8b1d15ca8af19b8f8ae474e18ac1d3288a2db7a889e954c8895dd9a188c8f860
  | 7, 4 => 0xdb2c04c2dabcacbbda5beaf6da288db6d982c8fbd8dedc62d7fdd228d77ae2dbd6fd65ddd6dad02ad5a65f81d41e6794d35f5289d2c7c583d271ba71d23be8b1d175aa0ed16613eacfa211b3cdef810bcd52d7cdcad7f953c9d81675c98e47ffc972257ac8d430ccc82a4e78c7abb727c6ecb69bc6ddbaddc5ee501dc58557c3c52293c1c4cca2acc47d69b0c40cc707c3254894c2d474bfc28c98a4c2157f87c1959e42c18ac36bc08d2267c083ac48c060a091c026c9e4bf75efa6be620e8cbb67b744bb5f66ffbab4727aba11faf3b9653685b8b93da7b7794bf6b772dcf2b72db5ffb6270e0bb5e0fc76b57d0e0db4800872b3eb29e3b2d3f579b275c1e6
  | 7, 5 => 0xff123350ff047dfbfe7f2f72fe6ba077fd76da79fd1304b1fcd4c3e5fc4e4806fb32252bfae4aaddf911b28ef8d80eccf64eeb66f5fa2ad6f5a51193f303c3f4f2c5148df2628577f1b003edf08412d6f02ec572efb3e998ef2e9b0feeca28f2ee9b0dd6edfb11d3edf6a642ed5a8c58ece046c1ec01c0ebeac36ef1eaa4b7c1ea982129ea15debbe9a59627e9877a69e72b167be6fe5703e604fcffe5d6a3fde576f742e4386609e37d981fe2afe6ece2760958e25f6f8ae183f5d5e0c63e71df3cc41edefad26fdd44ebefdd3b2710dce9ce0ddc06615adb9c4d56db7c6105
  | 8, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172ba47a138b749d50ab40748eeb158ad0fa7eb8b52a0e187958f8b65ae77cbd18269742fbe62a89ff75d017f515a785beb55d9747246d9577144efaef63e51fe3b3d084ce73ba45360358f846f0566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffccccccccff00ff00ff00aa00f0f0f0f0f0f0f0f0cccccccccccc0000fffffffff0f0f0f0ff00ff00ff00ff00f0f0f0f0f0f00000cccccccccccc8888
  | 0, 1 => 0xf0f0f0f0f0fffffffffffff88008800cc00cc00cc000000ff00ff00ff008800fff0fff0fff0aa00ccccccccccccccccffffffff00000000cc00cc00cc008800
  | 0, 2 => 0xff00ff00ff00ff00000000ffffffffffffffff888888880f0f0f0f0f0f0f0fff00ff00ff000000cccccccccccc8800ee00ee00ee00aa00ffffffffcccc8888
  | 0, 3 => 0xfcfcfcfcfcfc8888fff0fff0fff0ff0033333333333333330000000077777777333333333333fffff0f0f0f0f0f05555cc00cc00cc00cc0000ff00ff00ff55ff
  | 0, 4 => 0xeeeeeeeeeeeeaaaa3333333333337777ffffffffffff0000ff33ff33cc00cc00aaaaaaaaaaaaaaaa0f0f0f0f0f0faaaafcfcfcfcfcfc0000fcfcfcfcfcfccccc
  | 0, 5 => 0xffffccccffff0000ffff0000ffff0000c3c3c3c3c3c3c3c3000000000000ffffcccccccccccccc00aa00aa00aa00aa00aaaaaaaa8888888833ff33ff33ff33ff
  | 0, 6 => 0xf0f0f0f0c0c0c0cffffffff44444444ffffffffffff88880000000000005555ffff00ffffff00ffcccc88cccccc88cccccccccc88888888fff0fff0fff00000
  | 0, 7 => 0xf0f0f0f0f0f0ffff000000000000aaaa3333333377777777ff00ff00cc00cc00ee00ee00ee00ee00ffffffffffffaa00ff00ff00ee00ee00ff00ff00aa00aa00
  | 0, 8 => 0xfc00fc00fc00fc000000000033333333888888888888888800ff00ff00ffffff3333333300000000ffffffffcc00cc00cc33cc33cc33cc33ffffffffffffaaaa
  | 0, 9 => 0xffccffccaa88aa88ffffffff0000aaaaf0fcf0fcf0fcf0fccccccccc00000000aaaaaaaaaaaa8888ff00ff00ff00cc00f0f0f0f00f0f0f0fcccc00cccccc00cc
  | 0, 10 => 0xffffffffcccc00cc8800880088008800cccccccccc00cc00ff33ff33ff33ff33ff00aa00ff00aa00eecceeccaa00aa00ffffff00ffff0000ff33ff3300000000
  | 0, 11 => 0xffffffffa8a8a8a8555555555555555500cc00cc00cc00cc33cc33cc33cc33ccfcfcfcfca8a8a8a8f0f0f0f0f0f0a0a088cc88cc88cc88ccaaaaaaaaaaaaaa00
  | 0, 12 => 0xffffffffaaaaaaaaff00cc00ff000000ffff00ccffff00ccbb33bb33bb33bb33ff00ff0000ff00ffffaaffaaffaaaaaacccccccc88008800f00ff00ff00ff00f
  | 0, 13 => 0xffffffff00cc00ccf0f0f0f0f3f3f3f3f0f0f0f0c0c0c0c0cccccccc33333333ffffffffaa00aa00ffccffccffcc0000aaaaaaaaaa00aa00cccccccccc88cc88
  | 0, 14 => 0xaaaaaaaaaa22aa22aa22aa22fcfcfcfccccccccceeeeeeeeaaaaaaaafcfcfcfcfcfcfcfcff00ee00ff00aa00ffff3333ffff3333cccc8888cccc8888
  | 0, 15 => 0xffffbbbbffffbbbbffff000fffff000fffff0f0fffff0000bbbbbbbbbbbbbbbbf0f0f0f000000000ffff3030ffff3030fffffffff000f000fffff0f0ffff0000
  | 1, 0 => 0xaaffaaffaaffaaffffff3300ffff3300ffccffccccccccccffff0033ffff0033ffccffccffccffccbbffbbffbbffbbffffffffaaffffaaaa8888888888008800
  | 1, 1 => 0xf0fff0fff0fff0ff00f000f000f000f00000000055555555f0f0f0f0f0f0f0004400440044004400aaa0aaa0aaa0aaa0aa88aa88aa88aa8888ff88ff88ff88ff
  | 1, 2 => 0xafafafafaaaaaaaaffff33ffffff33ffffff00ffffff0000fff0fff0fff0fff0aaeeaaeeaaeeaaeefcf0fcf0cc00cc00fcf0fcf0fcf0fcf000ff00ff55ff55ff
  | 1, 3 => 0xffffffffff00ff00ff00ff00000000005500550055005500ffffffff303030303333333333003300f0f0f0f0f000f000fff0fff0ff00ff00f0f0f0f0f0a0f0a0
  | 1, 4 => 0xf000f000f000f000f3f3f3f3f3f3f3f3ffffaaffffffaaff000000000f0f0f0f5555555555005500fe00fe00fe00fe00ffaaffaaffaaffaa4444444444444444
  | 1, 5 => 0xff00ff00000000ababababababababffffffffffff00ff000000000000cccc0c0c0c0c0c0c0c0cff33ff33ff00ff00ffccffccff00ff0088aa88aa88aa88aa
  | 1, 6 => 0xcccccc00cccc00000033003333333333c0c0c0c0c0c0c0c0f0f0f0f0f0fff0ffffffffff333333330f0f0f0f00000000a800a800a800a800ffffffff00ff00ff
  | 1, 7 => 0xffffffffaaffaaffffffffffffffff00fffffffffcfcfcfcff03ff03ff03ff035544554455445544aabbaabbaabbaabbffff00f0ffff00f0fff0fff0aaa0aaa0
  | 1, 8 => 0xffffffff00f000f00303030303030303ffffffff55005500ccccccccccffccffff88ff8888888888fcfcfcfcf0f0f0f0a8a8a8a8a8a8a8a8ffffffffffffcccc
  | 1, 9 => 0xaafaaafaaafaaafaf0f0f0f0e0e0e0e00000000055ff55ffccc0ccc0cc00cc00ffff1111ffff1111fffffffffffff0f0cc00cc00880088000000000000ff00ff
  | 1, 10 => 0xaa88aa8888888888ffff0303ffff0303f0f0f0f0c000c000ffffffffeeeeeeeebbaabbaabbaabbaaccffccffccffccff000033330000ffffbabababababababa
  | 1, 11 => 0x55005555555555ffffeeeeffffaaaaccfcccfcccfcccfcfafafafaaaaaaaaaff11ff11ff11ff11aaaaaaaa88008800000f000f00ff00ffffffffffffff3333
  | 1, 12 => 0xeeaaeeaaaaaaaaaaf030f030f030f030fcccfcccfcccfccceeeeeeeeeeee0000aaafaaafaaafaaafbbbbbbbbaaaaaaaafcfcfcfc000000005555555544444444
  | 1, 13 => 0xff003300ff003300f3f3f3f333333333ffccffcc00000000ffffffffffaaffaafffcfffcfffcfffcffff0000ffff00ff000f000f000f000fbb00bb00bb00bb00
  | 1, 14 => 0xcc00cc000000000000ee00ee00ee00eeccccccccccc0ccc0ffaaffaaffaa0000ffaaffaaaaaaaaaaaaaaaaaaaaffaaffee00ee00aa00aa00ffff0000ffff3333
  | 1, 15 => 0xaaaaaaaabbbbbbbb000000ff0000ffffffffffffbbbbbbbb330033003300330011ff11ff11ff11ffff30ff30ff30ff300000000044444444ff00ff00ff33ff33
  | 2, 0 => 0xcc88cc8888888888fafafafafafaaaaa03ff03ff03ff03ffffffcc00ffff000000ff00ff33ff33ffccc0ccc0ccc0ccc0a8a0a8a0a8a0a8a0ffff0055ffff0055
  | 2, 1 => 0x33003300330033aaffaaffaaaaaaaa00fc00fc00fc00fc3333333333ff33ffaa00aa0088008800eeeeeeeeeeeeeeee5454545454545454ff00ff0088008800
  | 2, 2 => 0xc000c000c000c000f0f0f0f0f0f0c0c000ff00ff00cc00cc55505550555055503030303030303030ffffffffc0c0c0c000000000550055000f0f0f0f0f000f00
  | 2, 3 => 0xf0fff0ff00ff00ffff33ff33333333330f0f0f0f0f0f0000ff00ff00fc00fc00ffff3333ffff0000fffffffffafafafaf0f0f0f0a0a0a0a00303030333333333
  | 2, 4 => 0xeeaaeeaaeeaaeeaacc88cc88cc88cc88fefefefefefefefefafafafafafafafaccccccccc0c0c0c01111111155555555000000000000ff00fc00fc00cc00cc00
  | 2, 5 => 0x1111111111111111fffffffffff0fff0fff0fff0f0f0f0f0fffafffafffafffa00000000ccccccccffeeffeeffeeffee00000000ff00ff000f000f000f000f00
  | 2, 6 => 0xff00ff00f000f00000000000f0f0f0f0ffc0ffc0ffc0ffc0ffffffffffccffcc0055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10040016401818020a40a8080814404804140840484c0a1240381422044048300a044080080200404818140f404818020a407014140d404830020a40482c020a40480400084038180a0440180802004
  | 4, 0, 1 => 0x481840014048083e01408008020a404878020040a8140819404804220a4048140808404818021d401014081c40a8080a1b40a8140817404808340a40480400194038080200404804141840480400174
  | 4, 0, 2 => 0xa8080204404818020040a8080a0440480802264048080212404808000f40480802004128900a23403818020a4080080a0440480814224030041416407014081940a80842054
  | 5, 0, 0 => 0x128180a0a0b2824041302801412330101464a09170146219504814081915281c0405020a9412300282854a09178080a005048b8042d11a8540405050b141213028ac46a0909814541d5048080a0414a8240a04118a1412051381032a07010144e045
  | 5, 0, 1 => 0x48b8780518a8245c051d8c5474090100414a25038180a0a5048b8720518a824260a15051412131c01414a0901014002c51280814231ba8240c010508d44a360101414a0903014140451285404010528d412020281144a150101414a090100414345
  | 5, 0, 2 => 0x481032230a281c04041185141202008108aa09028285444512824040513289412020284944a050c88c86a420281032235048b80a4111a894120200801412020089c14a25048080a00520024040a07a900120200829412021f8287ca0917014323d5
  | 5, 0, 3 => 0xa82404050229000602008294122e1201446a09010140200512854040502282404050212d4124a0281046a25048180a00517008920a11a8240a482285d480090300414a091701462285000240c010520245c47028c5404050208c8ca130282854165
  | 5, 0, 4 => 0x4814220a0228245c4f0286544a4e0101414a0902864461b5038080a230da89412050002144a15010143aa070281046175270080a0a16280c04050211540a040c88c2ca25018080a0050384c0a0a1528245c4d0c88d412052406446a151701498195
  | 5, 0, 5 => 0x2b81414230ba8385c052606544a150102828a0903014142c50481408192b28245c380295544a072a01446a09170c4321452002404010ea8246653028294122e0294832a25048300a0a5049440c050528b8a0050c88d412060981414a070281032235
  | 5, 0, 6 => 0x1282404000a290804050208d44a090116800a4004808400151701462190b28941206008294122e02864b2a25048180a0a504808020a00282426050516140e3c0281046a091081432235048b89a231428240a48118a140e021081446a09028281a2a5
  | 5, 0, 7 => 0x21014140d11a8245c600508d4120502064bca252f8080a0a5038080a042f289420020280142a020282808a0909814aa235128540a0a0ba82404042285140e020281052a2503814465d5048cc0a320ba8245c0511971474090981414a091716c0a195
  | 5, 0, 8 => 0x49949a0a11a8080a04228594122e02864c8a4004804141751718c0a0a11a824664d0508d41202029208aa25010140016504988040105289406060282944a150282832a0917014c219520008020a0b289412050502144a020282838a0903014020a5
  | 5, 0, 9 => 0x128240a000ca82404052286d44a070101400a4004804141952001c04010528941205050614122e1c014d0a6704814081950481408450ba8245c052c8a140e670101408a0909804142a504808020011a82404050001144a09028002ea0933014142a5
  | 5, 0, 10 => 0x3808da0411a900121e0082944a0e0282832a2e01014d8235128240a1105290826050508d406130282854a25048180a1d5049a80a1911a9ac121302829412010206446a07350080a23503808020411a8240a040c9154121302828d2a070101408455
  | 5, 0, 11 => 0x1814081911a95c04050508d42a2f0101414a09028281a565048bce4050528240405020c54127101014e0a091e014082351284004050529bc5c4d0508d46a090100414a09010840a455048b89a0a152894046e0508d480090100400a000480802004
  | 5, 0, 12 => 0x94120518865412020300414a25038080a31512854047302a894120605051400150101408815288080a0a5200240a040ca854041302829480070101408a2504818b40a5
  | 6, 0, 0 => 0x49e804051187584a030282846176048b878730288d84a790101414236049e00a0a1185d8122e02828545d6170080a1d0b1dd84a09310080a0a6048080a0a0688d84a07011b414236048b8a8053b0758122e3a81432236200940405050598122e029d014176049c404230e85185c023682846166
  | 6, 0, 1 => 0x2002404010508d8127d0102846146200240405050118de2e02828465d6049940a0a1185d8122e01014f81d60a8b804050505988025048141417617150a005118758122e23814145e6048b8da0a1185d8122f01014145e6018b8047b11875806020282808236048b80473028c581233028288a176
  | 6, 0, 2 => 0x48b90605118a184a0909814142a6048b8a80a1185184a0901014002361282478050508d8125101014145e6338245c39028298122e0282832826128240a3b0508d8122e02828bc2860480826050517981281288080a0a6128243c050508d8122e01014aa806049fce202028298127e0101414236
  | 6, 0, 3 => 0x48b804380282984a090f00414236170080a5e0e85984a0901014148a6048b80a740506585c0202829121661701414870b8598122e0282910176048cc04050521d84a0901014143161282404230e851812860101414236038245c05119758122e4281446176048b8040534875812840101414236
  | 6, 0, 4 => 0x48b80405052418123302828322361280c0a0a0c88d8d609170080a1d6049e00a0a0c88d8122e47828468e6048b80a230e97584a0901014148d6338245c020e85180009170146219512824048c0508d8122e02828328b6048080a27050118ce09170f00a0a6338245c051d82982a091701414176
  | 6, 0, 5 => 0x358245c9402829812334781414236048b80405320758122e41814322a6048b804050524d84a020282854166048b80a5e0e85d800250a8080a0a5200941205050658122e4901414236048b92205050a98122e0282912176048b8e647029158122e3682832236170080a551185988025038080a0a6
  | 6, 0, 6 => 0x12824049a0508d8122e0295446176048b93205118758122e4281432236038b80a4c1185d8ce0917009300a6049c40405051798122e3981446286048080a0a2f0b18122e1c81414236048b8040a4b851812960101414236048b814192b0518122e01014141c604a540a0a1185d8e2020288c3a166
  | 6, 0, 7 => 0x338245c47028298ce0917009340a6128240a0a118a18122e010153a1d6048b80405050c5812710288c3a176048080a0a020a98122e011143a1464e0b80405118758122e1e01414236128240a0a1505d8122e1e01414456048b8040511a6d82a0917014141961700814140b1dd84a092381414236
  | 6, 0, 8 => 0x382404050208d8ce0917014142863382404130282984a020288c3a166048b8e6050c8a98122e02864bc1d6048b94238028298122e0282832896171500a0a1185984a090101414a06048b804050523593e2e4f014aa236128240a040c88d8122e01028f81461281c04050208d84a090101414296
  | 6, 0, 9 => 0x49c40a19118758120202810461d6048b814230a17584a090288c3a176128240a0a0c8a984a0901004145e60010012020082944a0701014142a6048b80a550c88d8122e2a014541d6048b80a0a2c85d85c020517828166338b804050e8598122e5101414236038b80a4c0c88d81271011cc0a236
  | 6, 0, 10 => 0x48082605051158122e0517828176172514e0a118598122e53014322361701414192b0598ce09170143a17604a9466050505d84a020282846a46048b88e050508d88025048080a006048b88e05051158122f0101414456048b8786d0508d8122e0101414a36000941202028014d6091700814146
  | 6, 0, 11 => 0x170080a450e8598122e0286446ab6048b9540511875812023301414236048b952050c88d84a09011cc0a456378b80a0a1185d86a25048080a0a6048b80a0a5405d8122e428f00a23633824e202028298ce0901014142c600024040502115412510101414456048b80a0a118a18122e028288a286
  | 6, 0, 12 => 0x48b8040a4e85196609171500a236170080a0a3e05984a0902864461d61280814230a2c98122e0282904286048b88e05052c59602e0282846af61281c0405118758122e0101414ae6048b80405050f595a0901014142360480826010508d8122e0293032566048080a0a11ab193e2e4f014142a6
  | 6, 0, 13 => 0x38b878052608d81202028288a2c6048080a0a5b88d8062e3d82846176048b90619118518122e0101446b661280814230a05985c0239ad446166048b814192f051812330282854176048b804b40508d85c0202828d2166338245c050c8758122e029143a176048b8a8053e07585c050505c2c776
  | 6, 0, 14 => 0x48b804054387584a09010180a0a6358b804050505993e2e4f014461d612af404050508d8122e5e014142361701414232e8598122e0101414bb6048b80405052e98ce2e010282816604ae40a0a1185d8122e4a014541d6048b97002028298122e02828f8176048b91e05050a9812710101414456
  | 6, 0, 15 => 0x338245c0a0a05d85c05050642c776070245c050506585c05051782e1666002404050208d8123301014145e65f8245c020282984a0301014145e6048b8a8050c88d8120205010461465f02426050508d84a090508c28176048b8e6b51185d8120200828462c6048b80a0a3485d84a6704808020a6
  | 6, 1, 0 => 0x210b804052608d85c020511428166048b80405608758127f388080a1d6048b80a0a0c9f18062f0101414236048b90a020297984a420282832236018b8f60a0c88d8122e3986446146048cc0a230e85d93e2e4f01414696048b8046e0508d8d6091701414176048b80a19118758122e028648a1d6
  | 6, 1, 1 => 0x128080a0a119198122e01268aa236128241419118518122e398656a23604a180405118758122e02828326960194404050508d8122e01015882360180826050508d84a070102846146128240401051158122e2a08c3a146048b80a0a439758122e618080a0a6048b984050c88d85c02028293a166
  | 6, 1, 2 => 0x172780a0a11b218d6091701414196048b80a0a4e85d98e2e0282846176338245c0a0c8518122e0511428176048b8042a0e85185c830286446166038b80405260a58122e1e014142a6048b804b511b1998a09170080a0a61701414192f0598122e010e00a1d62002404130282984a0901028460f6
  | 6, 1, 3 => 0x48b80405053358122e01014aa5e61282404050512d8122e02829982361281414230b859812cb01014142361282494050508d8122e02930325e6038b80405261798122e01134142366502404010508d812020282890236048b92838028298122e0282832c960a8b804050513184a090101414346
  | 6, 1, 4 => 0x128240c050508d8ce2e028282e166048b80405680758060202828462c63382466020282984a03338080a0a6048b80a0a6785d8127101014bc1d6038245c02028c58122e010290e1460a8245c023981593e2e4f02846146338245c02670298040505010461661282404050516184a09011b414236
  | 6, 1, 5 => 0x48cc14230a05d8122e0101414826128541202028298842e4f014142360481414041185d8122e050648a146048b80405188758122e1e014461d6171cc0a19118598122e028ec461d66a0245c02028c58800901014142c6048b804050534d8ce0917008da0a6048b80ad211975812020282846d16
  | 6, 1, 6 => 0x128141419118598122e0282854286048b804050522d8120209814142a6048b80a0a49975812d60101414236171500a230e8598122e010143a8d617008f60a11a918122e6a82832236048b8047c0e8518122e23814142a6048b80a19119758122f01014142a6048b80a0a0ca758122e01015141d6
  | 6, 1, 7 => 0x48b80438050518ce2e02828321661701414450b85985c02028a83a1666c02404050508d812330101414456048b90a0202b5d84a030101414456048080a0a1186d87425048080a0a61282404052f07584a090101414896049c404a60288d84a09028290e176048b8a805051798125101014142a6
  | 6, 1, 8 => 0x48bc040511875812712a01414236172500a0a150598120505010322361282404052a88d84a030100414236048b804050e9dd8122e02b7446176038080a0a0208d8122e013700a1d6048b89e020282984a0702828461760499404050508d8122e6d81414236048b80a0a0cb698122e0282846d96
  | 6, 1, 9 => 0x48b80a23140758122e7081432236048082605118758122e4881414566128240405138298122e0101414e06338245c02029558122e0101414df6170080a0a438598122e0101414886048b80a2a0e85d812de178080a0a6200941202008298122e428080a456048b88e05118758122e01268461d6
  | 6, 1, 10 => 0x48b804050538d86c09170080a0a6128240405021158122e3991d6a2361701414192285982a2e012780a0a6048b80a1911b198122e01015401d6048b80405710758122e01014521d633824e202028758122e01014a40a6048b906050c9598127101014142a6049440405118758120202828542c6
  | 6, 1, 11 => 0x170080a0a60859812020281032236048b8040a118dd84a092a01414236048b8a8e60508d85c02029f03a166048b9ca050c88d812300101414236048b8040a1885184a070282832236048080ae40508d8122e1e02846146048b8e6050cb058122e028290e176048b8760a11851866050508c2e166
  | 6, 1, 12 => 0x48080a230e8b18122e39814325661299c120202875812ea0101414236338245c54028298122e5382846e96048b804052a88d8122e01014aa456200941206028298122e0101414e86048b80a19150758122e01028288d6048b80a4c0c9158122e02b9c141960009412060282940e2e0101498456
  | 6, 1, 13 => 0x48b80a0a2f1758122e0282832876760245c380282984a0901004142a6049c40405051f18122e012980a456048b9d6050c88d84a020288c3a436200240405008298122e02829821760480842050508d85c02050a828166048b80a7c0e85d85c021c01414166049c404052287584a0901028bc146
  | 6, 1, 14 => 0x4808260a1185180e2e011b498236338245c94538298122e01014145964f8245c38028298122e013b80a236200940602028298122e050a8281760481414190688d8122e2382846146048bc040a118518122e1c014141761282528a70508d8122e7681432236128240a0a0c95981233028290e176
  | 6, 1, 15 => 0x48b80405053c98122e0282926176048b804057882985c3c0282846166048b8040a500518122e02864f81d617014760a11859812f00101414236048b80a2314175812027781414236128240405228758122e01398461d604944040a118518122e2a01414236048b81423140518122e2a01414456
  | 6, 2, 0 => 0x48b80a0a11bd984a090101414696170080a0a0b23584a0901004461d6048b804057a88d812f40101414236048b9e6020287585c02028291416604a9466020282984a071e01414236128240405051f18122e0286446436048b80a0a0cb0585c02028286216617008461d0a0598122e0c88c28ab6
  | 6, 2, 1 => 0x48b906050c97984a0202828bc1667e8245c02028298122e2a01446fc6048b80a0a1885d8122e0116c0a0a6048b8461d0a05d8122e0506454146048b80a0a11bed8122e7d014461d6048b80405053e58122e7c01414236378b804050508d8122e1c014141961282404735a88d8842e02829ee236
  | 6, 2, 2 => 0x4c0004050508d84a0902828bc17604a580a0a0c88d8ce0917014145d6018b80a4c0c88d8122e2a01414766048b80a0a0ba3584a6b048080a0a6048b80405053fd812710102846146048080a0a11bf984a0902828465d60480814230a0b184a670480814146338245c0239ad58122e0282914176
  | 6, 2, 3 => 0x48b80405051f18122e01015a61d617150a0050508d8000909814142a504c100a0a0c88d8122e02828470361290804050508d8122e0282a042a617014142a0b859812020282846446048080a0a021798123301014142a61711c0a0a1185984a0301014142a617009340a118598122e0282833016
  | 6, 2, 4 => 0x48bc0a0a1185d8122e0101415076048b80a0a0ca2985c0202829401661282404200288d84a09014180a0a6048b8e6050c9798122e0282862196048b832230e85184a090116814236048b80a0a0b9dd85c020282852166048b80a0a11c158122e6e0141417617014142314059804130282846166
  | 6, 2, 5 => 0x49440a0a1185d8121302828461761282404200088d84a0901418020a6048b80a4c118a18122e0101414616048b80a0a0ca3584a0901014149d6048b804053a0758122e26828465d6048b804050542584a09010288a146048b805080282984a070101414296048b90a02028a98122e4d02846176
  | 6, 2, 6 => 0x48b878050542d84a094181432236048b80405850c584a0301014461d64f8b93c9a0508d8122e02829401764f82426050508d84a0902828325e61281d06020288d8122e02828465d6048b80a0a229758127801014461d6048b80a0a1485d84a0701014145e6048b9e602050518122e2a014bc1d6
  | 6, 2, 7 => 0x48cd28050508d8e2020282846166048b9b805050658ce091720c0a196048b80405051918d62e012780a0a6338245c02029a195a090282846176200941202028758122e011b4461d6048b804053b07585c05118742e166170141419150598122e0101414c966c0240405118758123301014461d6
  | 6, 2, 8 => 0x394404050508d82a09170080a1d60380826050508d93e2e4f014145e617008e605228598122e01014aa2a6048b80a4c0c8a985c5001014461d6048b9340a0c88d8122f0282832236038b80405260a9812712a014461d6038bc04050508d8122e0101462196048b922a70508d8122e0282832776
  | 6, 2, 9 => 0x48b80a0a0ca818120202828583e6048cc0a0a1197584a093981432236048b88e050530584a07011cc0a236048b80a0a0c8a58ce090101414046049c40a0a1185d800090281032235049440a0a0c88d8127101014541d60481414230b8b18121302828322361299c12050505d800070101408235
  | 6, 2, 10 => 0x12824a805118758122e2a398461d6048cc0a0a2f05d8122e41814324565f8245c050505d8ce09171cc0a196128080a0a228598122e0282a1c176048b8e6052285d8122e02828470d6048b8040511c318122e01014d0236049940a0a119758122e01015121d6048b80a870e85d85c050c88c3a166
  | 6, 2, 11 => 0x48b80a0a11c558ce09171500a1d6048b80405054518122e2a014142a6048b804a611c4d84a020082846166048b804057407584b120101414236048b80474050518ce091701462196048b80405054458122e39a9c32236048b8040a11c4184a090101414006048b80a1911c3d8122e0282854e96
  | 6, 2, 12 => 0x2009412022d029a34091700a320a6048b8040511c61812021f828462c6049c40a0a0c88d8122e4882a2e236048080a0a021158120505064462c6048b80a0a2b0a184a0901014562361299c12050506584a09028288a1761282405160508d84a0901014541d6038080a0a118b184a07338080a0a6
  | 6, 2, 13 => 0x4a580a0a118a18122e8e01414236048b804052a9a581202008280823604c6c04051187584a090082846176049c404053e07584a094a014142a6048b9e6050505d880250480814146048b928052a88d85c0a118502e166128240405050f9812620104c0a0a6048cc040a1185184a030102846146
  | 6, 2, 14 => 0x48b89a0a1185d8120505120461761281c0405051158122e2a014461d6048b8a805228758122e1e014142960a8245c020505184a0901028471d6048b80a310c88d8122e010148ac66048b90a021185184a090101414876038245c540288d8126a0101414236048b8e6050c88d8122e3981432456
  | 6, 2, 15 => 0x48b9e6050506584a070100414236210b80a4c0c88d8122e0521c28176048b878050517984a0901014f81d6048b8eb200288d85c0a0c88c28166048b8a805051f18122e8f81414236048b8e6198b88d8122e8f0080a23612824043f0508d8122e3a81446176128240a0a0c9158120277814461d6
  | 6, 3, 0 => 0x4f8b93c050511584a09010e00a0a6170080a4c119198122e41814328967e8245c02028758122e0101415226048b89819118519662e0101446436038b8044c118518122e9001414236048080a0a11c858ce0919814141761282404050530584a090082832236048b8045e0e8518122e418f00a236
  | 6, 3, 1 => 0x4a090102854146048b928a7118758122e0101414876198080a0a118598122e02864ac1d6048b80b230c88d8122e0115446146
  | 7, 0, 0 => 0x48b804050548c46e091720c040505225c122e0102898230a3a7c122e01014146978d0245c020282846e00048b804053e0758122e0101614230eba7c122e4a014142370002466050508c2ec09170093c05050a9c000917014141922b0245c020288c3a437048b928050508c2ee09170080a0a11a35d3e09170080a230ebacc122e01014461d7
  | 7, 0, 1 => 0x48ba48050508c2ee091700814230a05dc122e01014145e0b38245c020282a4c237048b804050508d90e09170093c0511875c122e010154e230eb81c122e1e01414237048b805250282846e2e014900a0a11859c122e4a014141911b800122e0102854146000245c021c01414c0917008ea050508dc122e0101432230eb8245c050508c2e5d7
  | 7, 0, 2 => 0x48b906020282854e2504a8404050508dd7c25048080a0a11b800122e01014148d6210245c020282846e091700a140a11851d6009170080a0a11b80c122e01014142a7048b80a0a1185d5ee00048b80405050c58000917008461d0a3094ce090101414237048b804050508df8e00048b878050508d8000917014760a11b27c122e0102846147
  | 7, 0, 3 => 0x38245c0202828bce09170093c0a11851c4a090101414b511b8245c910282832237000245c026e01414c67048b8040505051c122e0282898230bb8245c0202c9c14237048b90a020282846e67048b9420202829c002e01014142a0b301c122e0101414297048ba48050506446e0917008141911851c0025048080a0a2f309412020282846147
  | 7, 0, 4 => 0x245c050508c50c000480826050508d8122e011cc0a0a1538245c0202828bc1d7048b804050540846e25048080a0a0208dc5c020282846170b399c122e0101414b57048b9e6020282846e00048b80a0a1505d80609170080a230eb800122e2381414236000245c024d02846c00048bc04050508d80e091720c040511b8245c9401014148a7
  | 7, 0, 5 => 0x48b804a60282846e00048b80a230e85d800091701414191530245c020508c29287038245c023981446e09388080a0a11875d3e091701414230bb8b804058502846167048b804050515446e0917014144c0c88dc002e01014461d0b301c5c020282898237000245c020282940c9f170080a0a11859c122e418080a230eb80012510101414236
  | 7, 0, 6 => 0x48b9280202828bce09170080a7b11875e2409170080a0a11b8245c020282846ab7170080aa70508c2ce09172a404050508dc4a07048080a0a11b8245c05690284617700024e2020282846c00048080a0a118b18122e011cc0a230eb8245c05850284617700094ce090101414c09170080a0a22859c122e0101414870bb8b804050506446167
  | 7, 0, 7 => 0x338245c02028283ae09172780a0a1185dc00091701432230eb0245c0553828461776a19c122e0101414e091723c0a0a1185dc122e950080a0a11b80c122e01028461474f8245c050506446e09170080a740508dc4a090101414230eb8245c0202828472970399c122e0101414e00048b80473029158122e0282832230bb8245c020293032237
  | 7, 0, 8 => 0x48b80aa70506446e07170093c050508dc00091702846140bb350122e0101414237048b8a8020282846e07048b8040505115c002504808020a11b0245d2c0101414237000245cf30101414c09170080a0a11ba5c002e0102846140b31004a090101414237048b804050508e56e0917016140a0c88dc0025048080a0a22b0245c830102846147
  | 7, 0, 9 => 0x48b8040511875f8ec01282404050508dc122e4a0094e0a11b8245c02398296a237048b8040505064ace03170080a0a11859c122e013080a0a11b8245c050508c2e8e7338245c940101414e09170080a230ec4dc122e028290e230bb800122e011d40a2361282528020282846e0917008e60a11851c122e4f014141911b8245c02028288a1d7
  | 7, 0, 10 => 0x2466020282846c001280c04050508d8122e968080a0a11b8245c05050662e23700024f0020282846c67048b804058c829c122e4a0080a0a22b8245c830282846177048b8040505130bce00048b804053a029806091701414230bb9e4122e0101414237048b80b0a1d82846e00048b814191185185c830101414230b381c122e011b414237
  | 7, 0, 11 => 0x48b906050506446e09170080a0a2f05dc122e3981414230bb8245c02028285416700054122e0101414c67048b8040511875c060917014141911b800122e428080a236048b804050508cbae67048b8052402829d3e0917009340a11b8b804730282846167001004a090101414c250480a48050508dc000917008da0a11b0005c050508c2e166
  | 7, 0, 12 => 0x9412020282854c00048b804052a88d8122e010156a230eb8245c0253014461d7000245c052606446c00038b804052608d8122e028283223143800122e01014bc1d6048b80a7b0508c2ee00048b80a0a4385d8122e4c8080a0a11b8245c020288c3a1471282404130282846e00170141419118598122e508080a230eba7c122e01014145e7
  | 7, 0, 13 => 0x48b804e50282846e09170093c0505179c122e2a01414230eb81c122e01014142a7048b804730282982e0917014f60a0c88dc4a090101414231638245c020282846c67048b80405051f046e091720c04050c88dc122e0101414192f3800127101014461d6970245c020282846e09171cc0a0a0c88dc122e012440a0a11b8245c020288c3a167
  | 7, 0, 14 => 0x48b804050508e5ee25048080b0a0508dc122e5080814230a3a7cce09170080a0a7048b804730286446e001282404051187580009171500a0a11b19c122e0101414177048b80405050a83ae09170080a0a11a91c122e01014144c22b8953e090101414237338245c020508c28e091701414197b88ddd867048b8040505389412020282846177
  | 7, 0, 15 => 0x6509412020282846e67048b8040505065c122e0102846140b3ac0122e0282846177048b80405051142ee00048b928a70508d800091701414192b33b0122e01014142371282404050506446e091700814230a2c9c122e2a0080a230eb99c122e01016140a7038245c020288c3ae00048b8040a2f0518122e758080a0a11b800ce09170080a1d6
  | 7, 1, 0 => 0x245c0202828f8c09170080ad20508dc0609170080a0a2f399c5c0202828461670000c5c023d82846c9f170093c050508dd7a09170080a0a11b99c122e010154e0a7000245c02029143ac09172500405050a9c122e01028461455b8005c02028282c776048b80405051f03ae9f048b8040505115c4a09010154e0a11bacc122e0101414237
  | 7, 1, 1 => 0x19c122e0102828c09170091e050508dc062e01014144c11b89412020280414237048b8e6470282846e00170080a0a2f0598840917014141911b99c122e0282846177048cc04050508c2ee2e0101414230a059c122e01014141922b8004a090102846146000245c0239ad446c2e508080a0a11859c122e418080a0a2f38245c020282847307
  | 7, 1, 2 => 0x48b80a0a5a88c2ee67048b80a0a0c88dc0009172640a0a11b0245c0239814145e7048b8040a1187428e00048b80a0a2f05d8122e0101414232338245c050508c28177170080a0a5a88c2ce09170164e0a0c88dc122e5081414230bb81c122e0102846147048b8049e028288ae00358245c0202829800091701414232eb0245c9401014461d7
  | 7, 1, 3 => 0x245c830286446c2e0101414230b4adc00250101414230b3000122e02828325e6048b804050521c46e0917014141911851c122e0101414239438245ca102828322371282506020282846e03338245c0202829c0009170080a0a4eb000122e010288a146048b80a0a1185c2cf31048b804050508dc5c0202828461694b89406090101414237
  | 7, 1, 4 => 0x1282404730282846e09170080a7c11875c000901014140411b0245c050506446167048b928020508c28e00128240a0a1185d80e2e0101414230b38245c05050656a237048b804050513054e00338b80405050598122e014900a230eba7c122e01014aa237338245c021c01414e091700878050508dcce091720c04050538245c02028ec14237
  | 7, 1, 5 => 0x48b804052608c3ae67048b80405050c5c002e0101414450b30245c0239a9c14237048b804050508e1ee091700870050508dc5c0202828461699b80c5c024f01414237048b90602028288ae67048b8047302829c0009171cc0a1911b01c122e0282846177170080a0a118742ce00338245c050505d8122e990080a0a11b80c122e0101414457
  | 7, 1, 6 => 0x8d19c122e0101414e00048b92805050a98122e011cc0a0a22b81c122e02828322370019c122e0282832c00048b80a0a2285d80009170080a2a0eb0245c020282846287338245c02028291ae9f048b80405050a9c002504814141911b0004a070101414236000245c540288c3ac09170080a0a1505dc122e02828461d0bb8245c022381414237
  | 7, 1, 7 => 0x48b80405118742ee09170080a0a0c8a9c122e0282832230eb800122e01014148760027c5c9e0282846c09170080a0a1888dc122e014d00a0a11b8b928020282846167
  | 8, 0, 0 => 0x245c020282854c09170080a0a2608dc122e014900a0a11b8245c940101414237000245c02028288ac09170080a0a11875c0e09170080a0a11b800ce09170080a0a60009412020282846c09170080a0a11859c122e0101414b511b800122e01014145e6048b804050508c28e091728404050508dcce09170080a0a11b800122e0282832236
  | 8, 0, 1 => 0x122e01014f60a11b8245c023981414237000245c050508c2ec00170080a0a118598122e418080a0a11b80c122e0101414237000245c020508c28c09170093c050508dc122e010154e0a11b8245c020282832237048b804058502846e00048b804051187593e09170080a0a11b8245c020282846177
  | 9, 0, 0 => 0x122e0101414236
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
  | 0, 0 => 0xfffffc33b8cf03c0fc3460f2bcac03c08cd735c33000fffffc03c08f03c0fc3ff0f2bcac03000cd735c3300c
  | 0, 1 => 0xd4353fcffffffff803000c0300c03000f03c0fc3000f2bcafc3460cd735c33b8cfffff002000c0300c03000
  | 0, 2 => 0xfc3f03c00f00000ffdffffffff82300c0d4353fc3f7f03c0fc3000cd735c33000e0380f03460fffffc3300c
  | 0, 3 => 0xfffffc3300cf2bcafc3ff0328ca3cc473000007dcff3328ca3ccffff2bcac03b91c0300c03b800fc3f03cb9f
  | 0, 4 => 0xef7bdf3b46e328ca3ccff3ffffffff000f2bcac03b80ab2acb2b46e0d4353fc46efffffc33000fffffc33b8c
  | 0, 5 => 0xfff35fff000ffc00ffd000c0300fcf87b00000000fffcd735c33b80a0280b03460ab2ac82300c3fcff3fc47f
  | 0, 6 => 0xd435030384fffff412b80ffffffff00c00000000b91ffc3fffd00fcd635c3300ccd73582300cf2bcafc3000
  | 0, 7 => 0xf2bcac03fff0000000046e328ca7dcff3f03c0c03b80e0380f03fe0ffffffff460f03c0f03fe0f03c0b03460
  | 0, 8 => 0xf03c0c03f80000003cc4738922482300c0fc3f03cfff328ca000000fffffc03b80c2b0ac0fb83ffffffff46e
  | 0, 9 => 0xfd7f5b2346cfffff00246efffffc33c0ccd735002000ab2acb2b00cf03c0fc3b80f2bca3fe3f7cd435c3100c
  | 0, 10 => 0xfffffc3300c80200803000cd735c03b80f2bcafcfff3f0280fc3460ed7b5b03460fffc0fff000f2bca002000
  | 0, 11 => 0xfffff82340c54d534d4b910d43503000c3d4f53f047cfffff82340cf2bcac034088d63583300cab2acb2b460
  | 0, 12 => 0xfffffb2b46ef0300fc3000ffc35ffd00cb2acabcf473f03c003e00ffb3ecfeb46ecd735803000fd7f5c3fc07
  | 0, 13 => 0xfffff03200cf2bcafcfc7bf2bcac03808cd7353ce473fffffb03460fd7f5ff3000ab2acb03460cd735c23b8c
  | 0, 14 => 0xb2946ea2288b0b462fffffc33b8cef7bdb2b46efffffc33f8cf0380fc3460ffccaffd473cd624c3300c
  | 0, 15 => 0xffeeefff47fffc35ffd007ffc35ffd000bbaeebef47ff2bca002000ffccaffd400fffffc03c00fffcafff000
  | 1, 0 => 0xafebfb3f46fffcc0ffd470fd7f5c33b8cffc0affd003fd7f5ff3ffcbfeffbff47ffffecfff46e89224803000
  | 1, 1 => 0xfffffc3fc0f0280a000008000004d4b91f2bcac03c0040100400b80a2288b03468a92a4b2346c8fe3f83f00f
  | 1, 2 => 0xaf6bdb2b46effcffffd47fffc3fffd000f2bcafc3ff8af6bdb3b46ef2bcac03b80f2bcac03f880fc3f4fcb9f
  | 1, 3 => 0xffffffc3ff0f03c0002000501404c0b90fffff002400328ca3c0470f2bcac03c00f2bcafc3ff0f2bcac03c08
  | 1, 4 => 0xf03c0c03c00f2bcafcfc7bffebffff46f000003fc3f754d534c0b90f03c0f03fe0fb3ecfebffe44511410b80
  | 1, 5 => 0xfc3f000000ab2acbef47fffffffff00f00000000b8c0d435030384f2bcafc3ff0fd7f5fc3ff08b22c82b00e
  | 1, 6 => 0xcd700c330000280a3cc473c0300c03808f2bcac3fc0ffffff3ce4730d435000000a0280803400fffff03e00f
  | 1, 7 => 0xfffffb3f46fffffffffff0fffffc33f8cf03c0fcfff3545514d0b90abaaeb2f46fffc0affd008f2bcab03468
  | 1, 8 => 0xfffff002008000003cc073fffff4c2b90cd735c3fb8ff93e482300cfffffc03c08ab2ac82340cffffffffb8c
  | 1, 9 => 0xabaaeb2b46ef2bcac03c08000004fcb9fc0300c03b80ffc42ffd011ffffffffc08c03008030000000003c00f
  | 1, 10 => 0xa92a482300cffc00ffd073f2bcac03800ffffff3bfeebb2ecbeb47ecff3fc3fb8f000ca000fffbbaeeb2b46e
  | 1, 11 => 0x4c134d4b91fffbdfff46ecff3fc33b8cfbbeeb2b46ef0bc2fc7ff1ab2ac8030000d43503c00fffffffff473
  | 1, 12 => 0xeb3acb2b46ef2bcac03c00fd7f5c33f8cef7bdf3b000af6bdb3f46fbbaeeb2b46efffff00200054d53410b80
  | 1, 13 => 0xf00c0fc1470f2bca3ce473fd7f5002000ffffffebffefffffff3ffcffc00ffd00f0d43503c007b02c0bc3470
  | 1, 14 => 0xc03000020000f43d03800ecd735c03b88fb3ecfeb000fb3ecb2b46eab2acb3f46fe0380b03460ffc00ffd473
  | 1, 15 => 0xab2acbef47f0003f000ffffffffbef47f300c03c04701fc7f0fc01ff2bcafc3ff000000410b80f03c0fcfff3
  | 2, 0 => 0xc932482300cfbbeef2b46e0fc3f3fc07ffff00fff0000fc3f3fc47fc0300c03b88a2288803408ffc13ffd001
  | 2, 1 => 0x280a00c003afebfb2b46e0fc3f03000c328ca3fc47fa0280803000ef7bdf3bfee54d53410b80f03c0803000
  | 2, 2 => 0xc0300c03800f2bcac038080fc3f03000c509424c0b90328ca000400fffffc03808000004c0b900d4353c03f0
  | 2, 3 => 0xfffff03e00ff2bca3ce4730d4353fc000f03c0c03f80ffccaffd000ffffff2bc6ef2bca803408000003cc473
  | 2, 4 => 0xeb3acf2bfeec9324c23b8cffffff3bfeefbbeef2bc6ecd735c03808108424d4b9100000000ff0f03c0c03b80
  | 2, 5 => 0x108420c4011ffffffc3ff8f2bcac03c08fbbeefebffe00000c31b8cff7fdffbffe00000fc1ff0000003c03f0
  | 2, 6 => 0xf03c0c03c0000000c01c08f03c0fc3ff8fffffff3ffc04c13014001
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffc3f0ff3ffc00000003c08cc330d70300fffff28fe5bfc3f0ff3ffc00000000000cc330d73fac
  | 0, 1 => 0xffffffffffffffffbafeffcc330d70300fc3f0ff3ffcfc3f0ff3ffccc330d73facfffff28c253cc330d73fac
  | 0, 2 => 0x3c0f00c00300000d73dacfffffbafefffffffffc3f7fc3f0ff0350cc330d73facec3b0f73fecfffffffffff
  | 0, 3 => 0xcc330d73facfc3f0ff3ffc33ccf28c0530000045010033ccf28fcff00000000000cc330d73fac03c0f00c003
  | 0, 4 => 0xef3bcf7bfee33ccf28c053fffffffc353fffffffffffab2acb2bceefffffffffffcc330d70300cc330d73fac
  | 0, 5 => 0xfff30ffc300ffc00ffc10033ccf28fc5b00000003caccc330d73faca82a0b23cecab2acb2bcee33ccf28c053
  | 0, 6 => 0xfffffffc3f7fffff6dc353fffffffffff00000000000ffc0fffc103cc220d73daccc330923eacfc3f0ff0350
  | 0, 7 => 0x3cac00000003cac33ccf6dc153fc3f0ff3ffcec3b0f73fecffffffffffffc3f0ff3ffcfc3f0ba3efc
  | 0, 8 => 0xcc330d73fac0000000000088220923cac03c0f00fcaf33ccf28c053fffffffffffcff3fd7ffaffffffffffff
  | 0, 9 => 0xfc3f0ba3efcfffff28feff00000003c08cc330000200ab2acb2bceefc3f0ff3ffc00000d701a4cc000d70100
  | 0, 10 => 0xfffffffc35388220923caccc330d73facffffffffffffc2a0ff3decec3b0b23eecffff0ffc350fffff28c253
  | 0, 11 => 0xfffffbafeff54d534d431100000000000300c0280050cc330923eac00000003c0888220923cacab2acb2bcee
  | 0, 12 => 0xfffffbafefffc330ff0300ffc00ffc100bbeefbafcfffc3f0280250ff3fcffbffecc330923eac03c0f00fc0b
  | 0, 13 => 0xfffff28c25300000003c0800000003c08cc330000200fffffbafefffc3f0ff0350ab2acb2bceecc330d73fac
  | 0, 14 => 0x923cacab2acb2bceecc330d73facef3bcb2beeecc330d73facfc3b0ff3fecffccfffc153cc220d73dac
  | 0, 15 => 0xffeeffffdffffc0fffc103fffffffc353bbeefbafcff00000000000ffc00ffc100fffff28fe5bffc00ffc100
  | 1, 0 => 0xabeafb2fcefffcc0ffc150fc3f0ff3ffcffc0fffc103fc3f0ff3ffcbbeefbafcffffffcfffffe88220923cac
  | 1, 1 => 0x3c0f00fc0b000000000000000045010000000003c0844110450300a82a0b23ceca82a0b23cec8be2f92fcaf
  | 1, 2 => 0xfffffbafeffffccfffc153ffc0fffc103fc3f0ff3ffcab2acb2bceecc330d73faccc330d73fac03c0f45c103
  | 1, 3 => 0xffffffffffffc3f0280250541504d0310fffff28c25333ccf28c05300000003c08fc3f0ff3ffc00000003c08
  | 1, 4 => 0x3c0833ccf28fc5bffeaffffdef00000d701a454d534d4311ec3b0f73fecff3fcffbffe44110450300
  | 1, 5 => 0x3c0f00c003bbeefbafcfffffffffc35300000003caccc330d703a4ffffffffffffc3f0ff3ffc8b22c92bcae
  | 1, 6 => 0xcc330d7030003c0f00c00300000003c0800000003c08fffff28c253fffff28c25388220923cacfffff28c253
  | 1, 7 => 0xfffffbafefffffffffffffffffffffffffffffffffff541504d0310abeafb2fcefffc00ffc100fc3f0ba3efc
  | 1, 8 => 0xfffff28c25333ccf28c053fffff6dc353cc330d73facfc3f0ba3efccc330003e0888220923cacfffffffffff
  | 1, 9 => 0xab2acb2bcee00000003c0800000450100cc330d73facffc43ffc111fffffffff5bcc330923eac00000000000
  | 1, 10 => 0xa82a0b23cecffccfffc15300000003c08fffffffffffbb2ecbabcfecff3fd7ffaf000cf003cffab2acb2bcee
  | 1, 11 => 0xc03454101fffbcffffeecc330d73facab2acb2bceefcff3ff7ffdab2acb2bcee03c0f00c003fffffffc353
  | 1, 12 => 0xef3bcb2beee00000003c08cc330d73facef3bcf78342abeafb2fcefbbeefbafcffcc33000020054d534d4311
  | 1, 13 => 0xfc0c0ff015033ccf28c053fc3f0280250ffffffffffffc3f0ff3ffcffc00ffc10003c0f00c003b82e0ba3cfc
  | 1, 14 => 0xcc3300002000300c008002cc330d73facff3fcff8352ff3fcbabefeab2acb2bceeec3b0b23eecffc00ffc100
  | 1, 15 => 0xab2acb2bcee0000f003caffffffbafeff300c028005013c4f08c013fc3f0ff3ffc00000450100fc3f0ff3ffc
  | 2, 0 => 0xcc330923eacab2acb2bcee33ccf28c053fff30ffc30003c0f00c003cc330d73fac88220923cacffc03ffc101
  | 2, 1 => 0x3c0f00c003abeafb2fcef0000000000033ccf28c053a82a0b23cecef3bcf7bfee44110450300fc3f0ba3efc
  | 2, 2 => 0x3c0800000003c0803c0f00c003541504d031000000000000fffff28fe5b00000450100fffffffc3f7
  | 2, 3 => 0x3c0f00c003fffff28c253fffffffc353fc3f0ff3ffcffccfffc153fffffbafeff00000003c0833ccf28c053
  | 2, 4 => 0xef3bcf7bfeecc330d73facef3bcf7bfeeab2acb2bceecc330003e0810c434d411100000003caccc330d73fac
  | 2, 5 => 0x10c43084011ffffffffffffc3f0283e58ff3fcffbffe00000d73dacff3fcffbffe00000d73dacfc3f0ff03f4
  | 2, 6 => 0xfc3f0283e5800000003c08fc3f0ff3ffcfffffffffff00c03004001
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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
  | 4 => 8
  | 5 => 73
  | 6 => 758
  | 7 => 501
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe293dcb8b1d18cd0ac6c0083922cf8886485aa395349ddef4de451a233a549a7
  | 5, 0 => 0xdc41eb07d556716cd3f55cadd2c96b96c2231f98bd30793ebc740243bbc00fa4bab9cb9cb02fa81cac38ffd8a5fcf3ffa5326e03a29baa7fa01e6a2a9d78cc529d7143bf9bef1ee599c972b1980bb77295d4244b8c2ee6de85cc5966850817f87fb194b67dccaf776a4b9d2e6978b4025ddf01dc5cde740f5a4437d4591e6e51581de3815778e7c2575cc8b7546b1bc24cab34be4860f4e4470a774843f4bf0f41d3837a41be5c7c418c55e53bfa67683bf4f9a53802ae27323c529f2ca465422c3a97342b80f56a28219564276cbba426bd7aa824a0e0ae2409f6c721fb42d6207bae231fb304c0180c37bc16f012130eac97250ac8a2000823042805179da3
  | 5, 1 => 0xf34f773deb325293e4914c27e3fee2dae32cf9c3e140b053e05aaff6de394397dd94ebf7
  | 6, 0 => 0x146a442614668d021415241213e889c513812d7f1326ef111319d6ab130ac35712f06c8b12bf73eb12a8906c1223cd301182c6e911066f1f10ee9665107fafed1050454c0eae51f60e96301c0dfd4e3c0dbee7360d9065190d8888730cf32ada0ce919930c991db30c76b2fc0c5be1980bcd61570b7da8eb0b6c15940aa50bd80a8be7810a66127e0a5a9dcf0a0aa76c09887075097f425508eb11d1088b9c37087c2b59083137aa07fe25ca0740f978070b6e27066209e806533b14063e36ac05eabb970566de440524aa2c04ad5dac03bc6c1003a9e6a0039a695e03384e5d02d338cd02605cdd021284da01770a730135cd9e00e7a1030046fbbf0010041b
  | 6, 1 => 0x285a881627ecf9612792734426f8336326cb698826c8b86926057a5825aece2525a5a00525762ca0254dc783246603c7243678862416f1bf23a8da942352cdb522fc9bdb22d1c1e221f924cf21d6d25820d35b4c203f2ac82039fdd7201ddecc1fd044501f8294af1f7b83c01f76f96f1f266a7d1ee7f6871ed2190f1ea7e76f1e7df9bb1e2327cd1d76f69a1d72a80c1d1399921ceeaed11cd227741cc96ab41cabe4ef1c8f6a4e1c6a11961c512d171beefead1bc038c51bbefd001b4f49211ac9352a1a81704b19bb7f5619b01e5c1909f3b3190578e617db655f1777ff2c1772a8cc17445e59164cdf49161fa33915dbc2a7154ed0c3149e7b5a146dd678
  | 6, 2 => 0x3fa021c53eadeab63e9090503e51fe3b3e1f827f3de6e0fa3dcac1ef3d75a8ac3d2c4ded3cf9b8fc3cd4bdc43ccba3f23ca4f86c3c5d338d3c4fdf293c171c123bc2caa43a842e223a6bf1513a4c498939efa32739df606639ba304139179bfb383ffab6380a5a4737ff5c8b37c9a81037a9d0d637a0f24136d9930836aa6622368e4717366617b535c73d5b34fa509a34aaa1f834a173d83471866a3459aef9340c055d333c76583320574d32f45bef32a3621832a2966f31762d4030fa9789305063bd304644a52eceee1c2ecc18232da924992d73bc302cb1a93e2c1701f52bbaa5f92baf016a2b701cc32abc0c982aa184d629676491290561be2896304b
  | 6, 3 => 0x58c109aa58bb2f8057cc0cc3579565fd5778e7c25692b2ba561600d755ef5ac055d9747255a8a4e4559b0952557b785e54aaacd3549679a45424883753b79f14527c93565177195e50fcb6f250f1d49e5051ca7b504737d14fcc0b1b4f9413ad4f4a6fee4f3de38d4e26e7d94dfe7f194db2e7a14d1b56524cf01bbb4cd1cab54cbf4ec94bf58ccf4badc7f04b7d35174b7565ca4aea184a4ad4adef4a62c0054a45571649bb56c1482f817747b0d43a46bb5829463c379045eb8b7045c4616d4567b5584547719245166e0d44b0f148448677754421a80f43fe5e1943bdc425433fa33f42b541f641dfa26041c49e07418f7873417c5d42417ae7e740437f4a
  | 6, 4 => 0x6d4373b76cef22496c9f13a56c1d9fd06b0bb80b6aca056469cc734669c4a3f969904ec9697801f869742fbe696c525b693c5b7b6933682c691dd65a68f8286568ec777568baaf2668a6a9c368a4a5e5689eda7668949545680a94f067979ae5676ecbc267214385670d796266e4cb6d658ee2b3654da478652df3b56511d4aa6405870c62b5130262af288e6296635e6258019b61c65e3561b265a16142b9b060eb42a6605505355fced2ec5e953a605df2df545d9e8de65d091eae5cbdcf425c9ba2565bbb23a85b16ab835b13189c5af7e1f75a785beb5a7232805a665a415a2cc3f45a1bbdf859cbf0e059c79d8f599395ba595aae74594090be592a4abf
  | 6, 5 => 0x7f5292427f48b3307e6c2e5c7e59aef17da271cc7d9e80da7d75a7907ca1bd6f7c8d51b07c7680b57c421d837c2d3c277b901b097b73fbfe7b585cdd7b3592ae7b300d407b1c54007b0d0d717ae670257ac58f187a6b2f7f7a32935a79e743ee79cd3ffc798360047976ef1678cd1e447891b1e4788ff4d67871c1af7854385f7816dbbe77f3fc387734408b772dbff5772d50a876f1123b758d45dc758c4baf7550a86f7505a2ab74f651ad743e98ef740bdf8c73615797734458107321fd8c7318cf6c72d87a347250523572472a7e71fe05ed71c71b6c7197b2e170dc49b67086eda06fb0589f6ea418756e9676006db1e0fa6db16abc6d70ac7d6d51290c
  | 6, 6 => 0x9920f1de98e8341898d4127d9810daea97b07d6e9733230d960d6e4695d0f42095bdb7e295837eba95826379956a5a7b95225003945db53793e16aa7934f2dc49311a7b391f2461a903926a6903715b28f92ad8e8eaf4c9f8e4e62f08e26e5f78c83f89b8c5af7a98ba0673b8b92b1e68a7a9db88a6ce8638a41daa189d83eaa89a3748f88f21cc986fb326786e99f1086e2d361863595e38577d8858498e7e784937bae8490d644848fc1b58463ec63844c7c42844bb49683f38b6a839ce2a78341e6cc82804744827719248254c53b82415945823e560d82290e97820143b281f83cc481ef6bed81684513812efbb88115682e8038e4a0801b2c617f91f7df
  | 6, 7 => 0xae7d0295ae414461ae14d498acfe8aceacb66c0bac191658abee22e1abd8c14bab94a992ab065264aaf860f8aaebb425aae99dfdaaa346bbaa4d43a7aa05ad29a99125dda89118d0a879ffc0a7eb8b52a76b4f4da70aed3fa63ffba9a60b524da5ae5c2ea5714db0a51173f3a463c125a4333b0ba41a194fa413b9c7a3f6d802a389303ea37f1985a334fe9fa2926a59a242c999a1c633b6a1549df8a1247672a11d0016a0bf4597a08d943ca01e6a2a9fe39e249fbbdaa89f70f8d99f67cab99d8d38769d78cc529c8b5c7e9bde260c9bd4dce69babfd5e9ba4cf5f9ba41e079b52b2589af0fb9e9af07c7b9aa8ebcf99cb321b99926f04994e3942992c9f8b
  | 6, 8 => 0xc3cecc72c360b222c330613ac2c3d7d6c269577ec23ae89fc2009ff0c1438dfbc0d3b573c0b92ee2c08a1ed5c0448186c025b034c01d35b2bf831beebc9fcb20bc4585d5bc2c87b7bbf07120bbeb375cbbdc76a5badaa50dbab6ad22baaf0255ba0e19ccb9eb5792b9aeb3f6b9493787b949177ab88f0d97b87632c3b85d1f77b7e1ad33b7b15b21b75e26bbb749d50ab72db5ffb6bbe3b0b66b57ccb58cdd66b57d0e0db574c2ceb502db71b4c8bb29b472f479b41f5e4cb40a363cb387e3c3b36aadb2b357c168b2a00218b20bd093b1c9a275b160e5e2b09a0a08b0750ad5b03f79e6b02b4d6fb01fdab6b0167aacafbb196aaf5aa227af3e8a8faf250f46
  | 6, 9 => 0xd7fdf225d7bf8d9ad78489b0d74b6e11d6d828a2d5a65f81d4b4b8a8d47ff00ed43a869fd3dc1b95d2c232a8d2b65212d29ba4c5d280f59dd27d8efbd222218ed1b9ebe1d1b33b16d19c6925d094225ecfd82b8bcfb1c305cfa211b3cf85f2a8cf6ae6fbcf190985cef25eaecdaeeba2cd15e7facd0d9aa2cccc8a9ecc6412c7cc0a1f19cc03e04ccbf6981bcbb00db8cb86109bcb7a0fdfcb43f818cb3e4944cad5cd5cc9d8fa86c9aa4171c9519f0ac938dc2cc92893bac89d7b8fc86c96d2c81312a9c802f5cdc7e9128dc7e502ffc7dc65bac74f6e12c6fa342cc6ddbaddc6d23c35c6b0bde5c6aebb1ec6737248c5c0e359c576664ec444b524c406c3f6
  | 6, 10 => 0xef6fa907ef12d323ef11659ceedcafc2eea3ecabee5ee79bee58be30ee5322d1ee3274feee12c54ded78178fed7595abec55cda9eb03f5d0ea90c059ea45d64ae9e1f97be9c4d5cfe9c00022e9b828fce9b06a39e9200cc7e8f2e84ee6a9b7c9e5168659e4ec07f4e4e9102ee3e26edde3c6f487e37d981fe319d0ffe2e68f6fe2ba5319e2017376e1e260f1e1c1513be1b4a468e15edf30e0cb2df4e0af0ee9e03c95e6dfd4ed94df6071d3df56b2f6defe66f7def4a904de3480bcde30397bdd9d9cbfdcf9d80cda94c404da9252a3da3d7edcda3781fdd9fdeee2d9f663bfd9f451f2d96efa81d95b5a9cd929e33cd90b1697d88da717d83c1955d80419b9
  | 6, 11 => 0xffe175dfffbcfb6affbc9c1dff99db15ff712f8cff27b86bfefe4d18febbdd1afe14aee2fdd88395fd9fc07efd93ab53fd90beb6fd4da526fc9291c7fc47648bfc27dba3fc02cecffb15dce9fae4aaddfacfb439fa8e4e54f9fc3054f9236a9df9156a32f908bd5ff8dd333df88e5610f886c02cf845a1eef7eebc21f7c0730ef760f6a9f72e3071f71fd86bf61649e1f6045146f5dd3d9ff4fbad49f459523df3c26397f31118acf2d48a0af26433dbf1a56a3df1679e64f15207d9f146505df0cccd2af0af7393f0832c27f05f13c7f0027945efa703a7
  | 7, 0 => 0x1c91f0b51c8b4a7a1c7f660e1c75d1aa1c0b1db81b2750f31ae554351a28899f19e4b47719b15e681983ef5b196926bf193ae90618bc18ae18b98c20186b8f5c17c2485d17941e37178866951772225816ed244d16629d12161ad83315128202149e7b5a147be17a1435991e13ec0a3313b478a2122bc8a911f546a611c9fc59106602d20f88aeee0f741bf20ed96cbf0ecd7e060eccb7400e5b66e90e43a0310de1f81f0db3a33c0d359d660d16e72c0c11c00d0b5d6d290ae213d90a5133e10a3f153309d69a71088c92c20879d88b07852a5a0766c93f07540f0805b24c68058c8cb804e60c59046cf47e0346c6ec02fbbdeb021838510122554d00f26ece
  | 7, 1 => 0x3de6e0fa3d084ce73cf2573b3cec2ddc3cc117773c847ce43c5cd0913c05e1c63b9517d93b8834553a9cdd1a3a7a29c73913ae5c38d4e1af37c1649337b083fa375c328c36aa662235e35c663578c84e3573656434c6c10334bd92e333227d1a3284d74d315f0dca313507a630fa978930d47deb30a94148307681d7300da5172fdad6522fd3ed912ee8372e2ee5f83b2e10e0672dc35a212ccf19132c9d909e2bcffa712ad82ba32ad2a9b42aa95048292e66d928f2496d28ca102528a5bcb42818739c26c74c06265c55042563fe192472ac8923bebf2123a42b1a235a193a2331811322af2a83225227cd2232fccd20bd10b41f97a2cb1ed943511d0c6125
  | 7, 2 => 0x63ff7f4762a89ff761b0ce8d60124fe05fecffb25f8e85275f10dd595eec2d245ed2ab605e4e7aea5d3edab75d322de45bff01595be34c245a910ab55a24f22f595bb8d458871ddb57f3a3ab57b2449a574ecf1556c7b29456713ef9563d6c9d55ffc229557b785e54f6116554d9f8a654d8e41854bb116252b23514526f455b52652dd55164663950c1bb7d4f85907a4f1c75a54d37755d4cfebf194cae6cf64c11abda4b8b4c2a48be36e948a30f48479295b9475675db470ecdb246f3f1d646d957714667b1cb45d1eda14541e84844d38feb44aae86244333198422b9d8a417604ab40fe68b240fd5c89409f8ab43ff9d5ab3fd89f2f3f1911403ed6aa25
  | 7, 3 => 0x8622955485db428985a3bc0f857f3777851f22be84fccbd184d8e40084d2c17584689b4d84135e9584013fe783f9b4d583b31a7d8374ea79834aeb7f83199136824f20f6824ebd768128f3f380e1781880803b458077f719806485287f2d59fd7dd7bdf57d601b887d4e05b97c3a52057b63897079ff8fe978e4f5a276abcfae76a492f1768bc931764d3db573eac0f871e3fb2171cce6397128b497705ab05b6f4bd97f6f1f7e7a6f0e63416e7107e06c96dad26bee9c076afb3f026a801d6969904ec96941528867e36ec267d357256722ad0067108e526689a5d1664a2e4d6640f86d655e0be16525ac4a64bb1a6864a8dd9c644d15206438425e6430b85d
  | 7, 4 => 0xa5dd0329a4d2166aa42a80b8a4072725a3ac4ce7a32c9765a304b735a248f304a14d2a6ca1232981a06d9774a02c3f059e60f45a9deb9d439dd97e959cee05e09c26fc249c0a3ca09bea8a5f9b4c7f429b0e75849b0a60c19b0132a19a31aaa699d4553f99ca9ecb9972845b98f0318897941ecf96ccd29d9595db79952bd6ec950b535294ffe11f94ea2150938a468192f588a89244de8391c994b7919d2cb5911bcb6190dec3a290dbaaa2909436918fe4167e8fdd4beb8f70f8468f6f46a38f0950aa8ed4acb68ea9ee8a8d8425078d2aad3e8cc0460f8cac4f718c83f89b8c29f8e18b9a7c8c8b8c33598b3305c9878389bf8726336286fb32678682d83b
  | 7, 5 => 0xc66eb0c5c66c1ee5c5ca4838c5825014c575c09bc54d108ec3827a75c3753fb4c3101f35c169a7a0c11b76cfc09467eac088584ac00c52d3c001045bbff74d00bfb0bb14bf9c689bbebd2cbbbe769f18bc327097bc00f525ba2b822db90cbe98b8db3bf4b7f96484b7f0e2c8b7eab95db6e02c80b53fb63ab52d978cb523cd87b3bd8432b37b151bb351fb4fb2554b98b227ef9eb19e29acb158ad0fb144c6d7b1107f00b0b06ff8b01efd54afe37ca7afd73875af99e6ccaf359018af0a244eadf62d26adf473f8ad052152ac584a90ab5d1858aa793710aa7319c3a99d0106a9536d8da8aceb64a837e8f9a7de7870a6bb5e7fa68bd339a60dcd63a5ef21d7
  | 7, 6 => 0xea2a9a5cea079399e9e3dfc4e8f3ed30e8ce564ce8b21eaee7baf5ffe78c552be7311744e6527f1ce5f93c5de50d18f3e4e9dbd7e45de151e3c8fa22e27e82b9e23775cde1f09bdde0cb2df4e061e7bde0501feae010dfbadfb8f64bdf1b03fddee0cbf0de7c5035de53bb01de1a1845ddb2f137dd88a1d8dccedae9dc851221dc5b1b28db27b5cbdada05f9dac958abdab6ff36da5e734eda067d68d916e5cfd8b0cf2cd75bfcc7d6363344d5fbd361d5994774d358ca24d2b37aa2d16ce43cd11892ced111535ad0bc3a17cff609b7cf352890cedaf033ce54a77fce16f6e3cde6a237cd95c2e0cb78c448ca94fea2ca62e07fca373dc7c90dcec6c87c4895
  | 7, 7 => 0xff33d146ff1a6c23fee14d72febb539efe83ae67fe7afba7fdf4a2a0fdbbdf89fbd7e007fbadfa39fba0a51cfab21684faa3a2ccfa7850b9fa4e329afa359d84fa34bf9ef9392866f9294428f8a2ddc1f80adb2cf8037aa5f75ba0adf71c65bbf611f838f542c7dcf46969daf2c3d571f27fda76f1dccc71f08a2e90f071128bf05ab396f00c28baf0092431efbc226befb5a3deef9984d3ef7f27d4eee8ad45ee9658e8ee18b783edacebacec663512ec58a0dbec4ae460ec3c81d0eb7c0bb4eb406b8feae0405beaac3b0bea5d0618ea3d5493
  | 8, 0 => 0xf9554771c43bc065c02871debc1d1430b160e5e2b03b1c5fa42346309437159c9311a7b38ff96af68302b3d669904ec94e31041e49134c5c448b58423ef2c930242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210821004550c300c03188a8806000040504200000006208190054038c03088a98060194404c4300c22026218000104100803088081c600004100220000208621000014843480800a020a4018440412300002808690163101048c01aa2000c600580540e30000000000003254c404c0000a620a401844040a300c62020518041544404c01b0a0a086018c40508300c62028218041144404c0210a22026019541040300
  | 1 => 0x18a621000014c4048000062004400003100a2000000005081000150188000003014400000010d102002128410063101018c028aa2202600004100e2008aa0820180001143108010aa2202600004150420000208051003054c404c0034a220260000430c020000000000008010401880034a620260195430c030086a98809800010142080000821804000050504200c62026218010544404c0000a420a4014d53101300
  | 2 => 0x2c80900000d5018800002002440000058c4200001aa8410000000018400006a08240000214c4200001a842900001484348000000100204000080e2000018a0710000101038800004298040000454c0200000a80710000000008408008081440000000121020000000002800020488000062824400004041220000000000020008521080000a2202400000000e10000280869000000000000c00620244000000000002
  | 3 => 0x18005100000c1028800004281440000000411020010a20100000000000180000208200000010c100000000908000105300800008682440000310062000002809100000c4100800006488040000000061020021a86100000c40388000064980400000540e2000000c0710000101310800002001c4000030006200001820310000085018800000502440000350022000020264900000060488000020014400004340a200
  | 4 => 0x1926410000140214800006218040000304c42000022a62100000c5100800000010a20400150022000020a051000014d40480000a2a18400003000e20000182071000008503880000a0a1040000314022000018009100000c1048800004282440000404412000022a201000010d310800000020a20000414062000012a621000014542080000a0188400000280e2000001c09100000d404880000a0a18400004340e200
  | 5 => 0x18a03100001010188000082804400001540e2000028a8090000041028800006498840000314c0200002026090000101214800006481c400000080620000000828810010d1008000064824400000004c103000820310000140314800004280440000100062000020286900000c9028800008298840000150122000021a0110000105038800000021020000414122000000080880000c9018800008098a400005110d200
  | 6 => 0x434400000019220000000c0100000004288000000210400000010220000000c11000000020080000000084000000212200000000a1000000062080000003144000000190200000004110000192011000010d018800002098840000414402000018a05100001413108000086980400001040e2000020282900001403248000020824400000080a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x504040302010100
  | 5, 0 => 0x1e0b16181d1c1b1a170b1918171605151412131211100f0e0d0c0b0a09080706
  | 5, 1 => 0x310f13302f2e2b2d2c2b0c172a29002826271226251624230f1c2221201f1717
  | 5, 2 => 0x133635340f330f1232
  | 6, 0 => 0x3f474b213d4a490b48464742464544434241403f3e3d3c3a3b0b3a3937380937
  | 6, 1 => 0x5a484c593b580f5747565455544c535240500b474f51504d0b4f4e424d4c4a4a
  | 6, 2 => 0x40546441476665555e4252646163406261605f5e3b58475d5b5c5b4a1b42404b
  | 6, 3 => 0x556c486f4842466a486e596d6c424b6b3f553d3f3d3f55556a4b694b68166730
  | 6, 4 => 0x5d765d1b725d3b754e4b4740743a5873584b5272523d3a5a6a4b40714770424c
  | 6, 5 => 0x4b83824a6a446968406a810b6980687f7e403e4b477d7c7b651b5e7a79785e77
  | 6, 6 => 0x8b728a453989474209590b5a426c4788876f6c864b6f856f4c6d47386d3b3b84
  | 6, 7 => 0x453e4b3e0b42428f0b4b8e404b47428d0b42703a475f3a3c580b8c417c724747
  | 6, 8 => 0x989796384e40475c95424b55949357563b9247211b5f427f42834291444b7f90
  | 6, 9 => 0x9d9c4445584745390b3e5d414b6d47429b9a457c39095999095c915947624b47
  | 6, 10 => 0x91477b4b4b917a47a18f408f427a389d8f3b42a09f0b47139e300b5f3d425f6b
  | 6, 11 => 0x42705c8b1b40a574a44294a34b4757450b945640983a575644567038a23ea00b
  | 6, 12 => 0x470b404aa84b47a740a686629a4281620b7462981b6555405e424298420b4b5c
  | 6, 13 => 0x4c3772956c550b124b7baa5a477ba94c0b2c9f0b4086474740506b9d6b9d846a
  | 6, 14 => 0x47474eac8142653b81ab654546473c65243e553e1b4b47423b744b42743c4b57
  | 6, 15 => 0x855b8b86b0400b864238af689555420b0b84098f844240ae424f2147408340ad
  | 6, 16 => 0x3c42b5624e3c47b44c0b4b426c55401b417b4c5d400b47550b6db355b2b1095b
  | 6, 17 => 0x4b2183b88321b7834713424770b66142a06d4b422413243f0b47304147382447
  | 6, 18 => 0x4c425e77640b428b4038a5bc95580bbb950bba4b7f114b400b0bb94747550b4e
  | 6, 19 => 0x304b0b9d30404e4265b46cb43841c0bf41be6c414b5e4b474e7b5e400b0bbd8b
  | 6, 20 => 0x4b3b40c18f695aac40851bb473424299be6fa0424e9f4c8599a05d13a0574b13
  | 6, 21 => 0x4fc747be4d4242c6c5837a474a4e425e46c44294425ec37477c23a405e790b37
  | 6, 22 => 0xb5bc99d7c429f85c8479f7085833f4755540b38730b7047550bc0728f50bec0
  | 6, 23 => 0x625940cb4264ac4773ac614bca7342c0734e38994c4d
  | 7, 0 => 0x403bd178d040cd425a78cd4b40474040a35aa3cf4ca3cf38ce47cd4247cc4bcc
  | 7, 1 => 0x40d04440d0d4d04b4b474bd2d3474c0b4b77d34047d30ba34077ce40d2425a47
  | 7, 2 => 0xa3d3cfd040d140d1cf0bd0404b407c77a5d07742d64240cfd7d7d64b3b4455d5
  | 7, 3 => 0x44d04747448940420b40da38d94042d80b77770b40cf7742cece4b4038444055
  | 7, 4 => 0x4b40444040cf4244cf42774442405a4b77a5d0a54777775ad2d74277cfd740d3
  | 7, 5 => 0xd05a0bcf4b40a34bd70b0bd8cfa3d20b0b0bcfd8d9894042d84040d8d34bd442
  | 7, 6 => 0xd8a340405ab34b773842d5d64442a3420b4b40d24e5ad0404b5ad4d24b405a0b
  | 7, 7 => 0xd2440b4040d2d04b0b70d0a3d0d44742d4d0d0a33889794077a3d8a34740d24e
  | 7, 8 => 0xa342d2dad34e42d20bd2444ca3d3774040d0777742d65a405ad65540cf4b4089
  | 7, 9 => 0x448944d389d444a3d9a340cf784c7777774b4e4740cf774740cc790b425a42cf
  | 7, 10 => 0xd0cf42cf0b4b44d3a344d3400b4b7047cc5aa342425a40d05a774b5a4078cd3b
  | 7, 11 => 0x47cc4bd1d14b0b774240700b42d3cf4077d940d9a5d340d570d942424255cfa3
  | 7, 12 => 0x4bd044cf3b4b4040d7d5d59944474cd80b3b4ed70bd0d8d24077440b79ce4c42
  | 7, 13 => 0xcf55404240794b7942404044cf4bccd8d84e5a554044d140420ba5a55ada4b4b
  | 7, 14 => 0x4440d9384b3b4bd35a784242cdcfd840404242d8d270d240ce4089d2420b40a3
  | 7, 15 => 0xb5a7040d8475ad0da5a0bdad0d8da474bd344400b
  | 8, 0 => 0xb0b0b0b0b0b0b400b0b400b400b400b0b400b0b0b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 46 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 46 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 203 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 203 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_784 : ∀ i, 784 ≤ i → i < 791 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 791 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 376 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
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

def target (x : Fin 6 → Bool) : Bool := (1081724841259730944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125982__k10_aux

theorem PEqualNP.Outside.V_meta_125982__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081724841259730944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081724841259730944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125982__k10_aux.upper, PEqualNP.Outside.V_meta_125982__k10_aux.lower⟩
