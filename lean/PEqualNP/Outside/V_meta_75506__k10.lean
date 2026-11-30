import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75506__k10_aux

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
def goal_31 : Nat := 0xe8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8a8e8a8a8a8a8a8e8a8e8a8a8a8a8a8e8a8e8a8a8a8a8a8e8a8e8a8a8a8a8a8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaa8e8a8e8a8a8a8eaa8e8a8e8a8a8a8eaa8e8a8e8a8a8a8eaa8e8a8e8a8a8a8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 10, 12, 14, 14, 17, 17, 18, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 11, 13, 15, 30, 19, 21, 19, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [28695148233987, 27548358411013]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x429d6d17
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000061c718000000000000000000000000000000000000000000000000000000000019a6940000000000000000000000000000000000000000000000000000000000061863
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc0000000000000000000000000000000000000000000000000000000000007f07e000000000000000000000000000000000000000000000000000000000007f0400000000000000000000000000000000000000000000000000000000000075d75a00000000000000000000000000000000000000000000000000000000005baeb500000000000000000000000000000000000000000000000000000000002efbff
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

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (14, 46), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 10, 12, 14, 14, 14, 17, 17, 18, 20, 22, 22, 25, 25, 25, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def r2sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 11, 13, 15, 30, 46, 19, 21, 19, 21, 23, 30, 27, 29, 57, 27, 30, 29, 30, 35, 37, 35, 37, 39, 46, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [27737907397891, 45187588824633, 27720695754245, 54109006597379, 45329321689913, 27737136694073, 64004428465438, 45140847494403, 45338649821965, 66220225528622, 15651552428830, 27720729304579, 27720727532819, 15642694065710, 59606566516995, 15642962505246, 45329321690425]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 108
  | 6 => 466
  | 7 => 343
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcb3a92acc34da4508e4158685e9a94112f3b81272a2f07ff
  | 5, 0 => 0x554583db54a56f3651a0c9355148f45450e74e1350ca877f4fc9a1114f9910eb4889fdae4700504140bb09453e0f01bd3c8cd34b3c73b7773ab5e1e83972809938db2639377c4b0136a846183565a418347b4f2e3420ed1031eb331f30f534ee2ff05f102f4ca99d2d3686122c48105a291053202756de8122d9baa0222d819721183c78202215df1ebc77261d4bad201a8824591a077bf2174614421731e34616ed2a4516857985162cf7fa160e72c714048359136366fa11906098105548950e10eb440df457800d213aee0ca3b5de0c54c3de0b7e82be095df66107bd7fee078d66590547786b03a9ed5e0321fcf601e740e7019af63a00de221b0018fe40
  | 5, 1 => 0xfad0776dee3caa94e498c4b8de56981fda7e0b46d1687806cf9226dfced0351ccec72f81cd7131e7cba49ca0c8373744c26df06fb9bba499b8495ae6b5a82bdcb3343584b1996210aebe1664aaef7ce8a82065a9a66c137ba53fe729a13b9e4e980b6b268f4176b67d4f84c87d2d73be7b2dc2ed79f1cddd741931e2733989d070180f796fe4f7426e0d2c5f6ce531596a0153b26841aa9a6456e1066301fb9c62fc39075bb7208f5af8969459df37c5
  | 6, 0 => 0xea563de0e8e44ca0e499dbe0dfe87010ded5a4a0dbee7360d8687440d8147990d3c03aa0c76b2fc0b8dbacc0b760dc10b052fcd0aa50bd80a9b1ddc0a9320a80a3edfed0a18d2fd0a077844097f42550979a5d3095e84ee090bfa2608eb11d108e5298e08c07176083137aa07f0940f07d1a01707ad9e13071ebcc6070b6e2706e4120e06b6b959068dc3d406533b14063e10ec05ff18740573298d0567fa510524aa2c0496165b0478b5ba0462e1350438fa7d03fe10b503e8417903cc60dc03c61cd00390b6ab02f2e5b202d338cd02ba592d02a69759027b432e026aed28023e59480188baf80135cd9e0084b00c00412c3d001f23880010041b0004ac72
  | 6, 1 => 0x1ed2190f1ec054711ea7e76f1de8e6291dd9276e1d62fcac1d3ed48e1cf1c0e41cb356241ca505a11c0b1db81bf318101bdc203c1b8989a61b0c122d1af080381ae554351ac720e31a8a316f1a8824591a81704b1a44db8619f7a8a219f58fc019b7757919af0e9618b1b33e18917f94185ae1601841966d1783d36c1765f31f16f8c3a616e53d67167b58e81654102915ec0d8c15a29c4114f20446146dd6781442dc7a1411bdaa140ca09813e889c513ce865113b13c8e137eabf912ed65f812e6d71512c8c41612bab9a712a8bcce12a8906c126c23b3120d6b6211a2fa931182c6e910ee9665108dfb001049dbe50fbf8a010f39d9c30efc98350eccb740
  | 6, 2 => 0x31762d4030c2e3c5305bb5122fa11cfe2f8a205c2f3679eb2f24baa32f16dd022ef669be2e73ac012e2316352dffefc02df8a9bb2d4599c22cfd4cb22cdb62292c9221e72c5e54df2c05dd8b2b8ad2742ae33e892a7a04d92a72c5ea298caa25294cfc6728f826392858b903285367de27ebe1c02791efa126a6019926785010267565b7266a5768264570c0263e6c742620b92625eb7b9e25caacb325b9ef7025b515bc25773e402575f2e5254f9c3424ebf290242252ba23a8da9422fc9bdb22f25a8622de102d22cb4d0d21f924cf21f40ce021d6d258212acd6b20d3d93220cb8e5220c3fe2c20928fd8203f2ac82039fdd7201d075f2014b8841f118f3c
  | 6, 3 => 0x44d8eb5a4421a80f43cfd02243bdc42543a5743a4303f2f44298d5b3426d9733421efd3342149e6941a9cd0c41814761417c5d42417ae7e741794a5041730c30405380cd3fa021c53f4ca2aa3ec0ecb33ebf5c103eb259673e51fe3b3e26d9273de6e0fa3d4bbbf03cf948e23cc117773c771e663c6c0cd93c5d338d3bd37f5f3b3a508c3a7dbf433a75cc833a728eb63a241b1b39a6d15b395f96ae394fcac639368b3738650d423839ba7d37ff5c8b37c9a81037a5ab2f36e64155364134b43628707535e35c6635636ed434bd92e334b9efcf3459aef9344b14f1340c055d33f5467333bde23333b0f4e332b29c3232998b1f329818b032008a2931be3162
  | 6, 4 => 0x658d857564ef0a7e64d792ef6412729763e8e7d0628562b16261cfa961ae76a9617feb5d6130f73c5f8a69be5f16df6a5f0d19ab5ec6a52c5e71f8f65db3e79c5d9e8de65d03b9ec5cfc81f05bd98c4f5bb7c6685bb55b1659d5945d599395ba58dbfe4c58c20497584aebb957d2593e57cc0cc3578660e8577e2815563267f655a8a4e4557784d654f6b5bf540cc15551e96a1651a3b22951689a82514d96cf50c3a093502599394fd63c634f8a3cb44f852c6d4e8eef6e4d71a1d84d5d3cd44ce69ba94cb4fdcf4cad02654c6b4f764b3060ba4ad794c2494d6eaf4926b5104889fdae4881c4db4856c31047a969a6471e1d04466a84624624a7e945d63c98
  | 6, 5 => 0x8838fbc387928963861497468577d8858513e4eb84fccbd18498e7e7847b5ba083fd562083e1371582e54302827719248232a1da819b4b088182b75980f382ad80cbc4177f5d02fb7f5b88137e913ed77e7658d47de26d157da27d9b7cd889d67cc86c177c4862047ba061757afac6a87a2269da7a1a3cad79cd3ffc7976ef167891b1e47880181278734632776db15b772d50a8762c3e5d747d87ae7452eaad74391d8f734eb67d733dc7f372d87a34723fb1a171fe05ed71a8d4f0703bd372702759d96fcecbca6e7c52026d5d4dc16cd3af3b6c9f13a56c1c3b6c6b7905a66b2ac9b66a5146a368c0db83689eda7667a812d0676ecbc26700302366cebc78
  | 6, 6 => 0xcad7f953c8897092c6c983a8c484c5f5c3248b03c1438dfbc09e976cc060a091bebd2cbbbe018efebdca00a6bb2c83cfb763de43b749d50ab6187b80b612da9bb56a9d84b53b688ab3667e10b2295fe2b0b62913b03a9b5bafa67aadae7a07f8ad2c0b55aac31883aab60831aaa94f63aa4ba25ea79b69aca66c137ba5da4240a3a74f86a296fa28a24d3e86a1cf4a14a1508fd2a0fdb8f19f6861d19ea165819e6e1c509e2dbe589dccd3d09cef08719c7f1488990056b995225003942d0a49933689f892f9ae429237841890bd79358f9531948ea119658d7584e38c491a168c0b847c8af4dc708ad5b1988ad48a0d8a7a9db88a6dfa3d8a5ef65a888a4536
  | 6, 7 => 0xfc02cecffad0776df6b5bc52f61649e1e9827d08e3348c61e2a22ed1e032bb3fdf4068ffdea4ce9edc3ae06bd62fd79ad35eb637cfa8f22ecf9226dfce48758bcd0d9aa2cce47c04
  | 7, 0 => 0x159b56a615303b8814c25be7147ef837147be17a1444561114352eb4141f8fdd13ec0a3313c64d7e13b478a213a260fd129b112511f546a611c9fc5910eee49c108cbea2106602d20f88aeee0ed96cbf0eccb7400e62c7b30de1f81f0db6ae630db3a33c0d31a8270c23ba7d0c11c00d0b8bbf6b0b5d6d290a5133e10a4a18090a18d2fd09d69a7109c8d28f093db6800879d88b0801277907f908f707852a5a07540f0806e4120e06d33f7406c8af8106533b140626d891058c8cb80544cdf60499b2c1046cf47e0451cc9a0402104d03edab490306fda902fbbdeb02f5fddb02c7e1c60218385101dd076b01c0cf2f0185e19d00f8abef00f26ece002f4827
  | 7, 1 => 0x2dc35a212cf45da32ceb381e2cc710002c9d909e2b42fd002b3beed92ad82ba32ad2a9b42aa950482990644b29444417292e66d928f2496d28dc699928a5bcb4276f815f2572009524f1d90e24c4815c249d63ef242a74e0241a19e722f2b39022d42c94225227cd2232fccd21f40ce0216845b4212bd53220c3fe2c20bd10b42039fdd71f96edc61ed943511e1b1b781c7f660e1c1160c61c0b1db81c02e4e51b9b06e31b96e8611b30b0d61ae554351a52295d1a28899f1a1b5c1a19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be17c2485d1780280516ed244d169ad4dc168319a41658ec56
  | 7, 2 => 0x509f8ca34fc5f4ae4f85907a4f1c75a54d2f3c8a4cae6cf64ca3de694c8d80f44bba970049c137dd49a1a3af493d4cfb48be36e948a30f4847f7376147e56217477294e64716cec6470ecdb246e757da4667b1cb44efaef6448b58424488eff643cfd0224303f2f442a809fe41ba41a040fe68b2405648193fd89f2f3ef2c9303e51fe3b3de6e0fa3d99f5103d7b1e3a3d084ce73cc117773ca49d893c5cd0913ba453603a9cdd1a3a4179283a3b4fbd3a2919be3889bf72386dc6753849566835e35c6635db239335895b04352ef43834bd92e333c0c90033513a60332ee49d3284d74d315f0dca30b17a1b30a941483092a0e22ff00c9c2f1086872e762709
  | 7, 3 => 0x8863d05b87b4a88f861a5c8185b3ccb1857f37778513e4eb84fccbd184d2c17583b31a7d8302b3d6824f20f68130b34b8077f7197f82a65d7c3a52057b7c8fb07ac3e10879ff8fe979fc07f679cd3ffc78e4f5a278ba6f2e77cbd18276abcfae739f2b3971e3fb2171cfa26f71a8d4f06e4243826dad8e6a6d5d4dc16c96dad26bf88c416b58cb236afb3f026ad5427669904ec967e36ec2679e3ab8679b211f6722ad0067108e52664a2e4d6608c41364bb1a68644d15206438425e62df652162125aeb6013f4555fecffb25db7a25f5cfc81f05a0f56b157c4634856a6587655fdc57d555e780a53d9433553970991538ed0be52b235145164663950c1bb7d
  | 7, 4 => 0xc98e47ffc82a4e78c0a94172c060a091bebd2cbbbe620e8cbc1d1430bb5f66ffba2b822db9daa94fb8b93da7b7794bf6b749d50ab612da9bb60aa1c8b5bdd37bb3c7f7b0b158ad0fb0bd8805b0b62913b0b06ff8b03b1c5faf359018af0a244eadf473f8ad7136f2acd99b96aa7319c3a8f48ae1a8d53ae9a888922ba837e8f9a5ef21d7a5dd0329a4e7f955a4234630a32c9765a304b735a26835d39e86591b9e60f45a9de491ff9c31e4e49bca85189a31aaa699d4553f9941b91697e41072977c745d96019b3795feb81b956af0e495546bd094acc95292a935379244de839242763790dec3a28f8b65ae8d8425078c0b847c8b9a7c8c8ac1d328895dd9a1
  | 7, 5 => 0xfad0776df92dd199f61649e1f4b6683ef46969daeeca28f2ee18b783ec58a0dbec01c0ebe604fcffe5f93c5de2a22ed1dea4ce9edccedae9dc5b1b28da067d68d982c8fbd175aa0ed11892ced0bc3a17cdef810bcd0d9aa2cad7f953
  | 8, 0 => 0xf92dd199f61649e1c0a94172bc1d1430b749d50ab158ad0fb03b1c5fa42346308ff96af68f8b65ae8302b3d677cbd1826e42438269904ec94e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f000f0000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000c0c0c0c0c0c00000000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ff00cc00f0000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ea00ea00c000c000
  | 0, 2 => 0xff00cc00ff00cc00000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffa0a0a0ffa0a0a0000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ffa0ffa000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ffaaffaa0000000000000000000000000000000000000000000000000000000000ffffff00ffffff
  | 0, 3 => 0xecececececececec000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000000ff00ffffffffff
  | 0, 4 => 0x8888888888888888000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ff0fff0f00000000000000000000000000000000000000000000000000000000fa00fa00fa00fa00
  | 0, 5 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00cc0000000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000fa00fa0000000000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa
  | 0, 6 => 0x5a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ff00f000ff000000000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000ffff0000cc000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 0, 7 => 0xff00cc00cc00cc00000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cc88cc88cc88cc880000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000cccccccccccc00000000000000000000000000000000000000000000000000005555555555555555
  | 0, 8 => 0xff880000ff880000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000fffff0f0f0f00000000000000000000000000000000000000000000000000000f030f030f030f030000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ff330000ff330000
  | 0, 9 => 0xf5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000ff000000cc000000000000000000000000000000000000000000000000000000ff00a000ff00a000000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000ff88ff8800000000
  | 0, 10 => 0xfffffffff0f00000000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ff00ff00f000a000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8
  | 0, 11 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000faaafaaa0000000000000000000000000000000000000000000000000000000000ff00ff00ffffff
  | 0, 12 => 0xc000c000c000c000000000000000000000000000000000000000000000000000ff00ff0055000000000000000000000000000000000000000000000000000000ffff00000000ffff0000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000ea00c000ea00c0000000000000000000000000000000000000000000000000000055ffff0055ffff000000000000000000000000000000000000000000000000ff00ff00ff00aa0000000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 13 => 0xe8e8e8e8e8e8e8e8000000000000000000000000000000000000000000000000ff88ff8888888888000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c00000000000000000000000000000000000000000000000000ff00ff0fffffff000000000000000000000000000000000000000000000000ffffcccccccccccc0000000000000000000000000000000000000000000000000000ffff00ffffff00000000000000000000000000000000000000000000000055aa55aa55aa55aa
  | 0, 14 => 0xffa00000ffa00000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000fffff0f0cccc0000
  | 0, 15 => 0xcdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000fafaf0f0fafaf0f000000000000000000000000000000000000000000000000000005f5f00005f5f00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ff005500ff005500000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 1, 0 => 0xffff00ffffff00ff000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000fffff0f0ffff00000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000ffffffffa0a0a0a00000000000000000000000000000000000000000000000000000ffcc0000ffcc
  | 1, 1 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000ffffccccffff00000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000
  | 1, 2 => 0xaaaaaaaaa8a8a8a800000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffff00ccffff00cc000000000000000000000000000000000000000000000000fff0fff0fff0fff0
  | 1, 3 => 0xfffff0f0ffffa0a0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffcfc000000000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 1, 4 => 0xcfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000005ff05ff05ff05ff0000000000000000000000000000000000000000000000005500550055005500
  | 1, 5 => 0xffff00ffffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ffff8888ffff88880000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ff00ff00f000f000
  | 1, 6 => 0xcccccccc00000000000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff000000f0000000
  | 1, 7 => 0xffffffff11111111000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ffccffcccccccccc
  | 1, 8 => 0xf0000000f0000000000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000fff0ff00f0f000000000000000000000000000000000000000000000000000000fff0fff0fff0fff00000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000ff0cff0cff0cff0c
  | 1, 9 => 0xaaaaaaaa000000000000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffccffcc00000000
  | 1, 10 => 0x1313131313131313000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ff00ffaaff00ffaa000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a00000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa
  | 1, 11 => 0xffcccccc0000000000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ffffffff005500550000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ffff0c0cffff0c0c
  | 1, 12 => 0xeaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ff00ff008800880000000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 1, 13 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050
  | 1, 14 => 0xff000000ff000000000000000000000000000000000000000000000000cf00cf00cf00cf000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffff0000aaaa0000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f000000000000000000000000000000000000000000000000ffffffff00aa00aa
  | 1, 15 => 0xf0f0f0f00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff0fff0fff000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000000033330000ffff000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000ffff0000ffffaaaa000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc
  | 2, 0 => 0xccfcccfcccfcccfc00000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff000000ff
  | 2, 1 => 0xfcfc0000fcfc0000000000000000000000000000000000000000000000000000005f005f005f005f0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8000000000000000000000000000000000000000000000000ff550000ff550000000000000000000000000000000000000000000000000000ffffffff55550000
  | 2, 2 => 0xff80ff80ff80ff8000000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa00000000000000000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000000f000f000f000f
  | 2, 3 => 0xafafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffff000055550000000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000f300f300f300f300000000000000000000000000000000000000000000000000ffa0ffa0a0a0a0a00000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000088ff88ff88ff88ff
  | 2, 4 => 0xaaaaaa00aaaaaa000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ff33ff3300000000000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa
  | 2, 5 => 0xccccccccc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000fffff000fffff000
  | 2, 6 => 0xff00ff000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c000000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 2, 7 => 0x2222222222222222000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c00000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffffff00ff00ff000000000000000000000000000000000000000000000000003030303030303030
  | 2, 8 => 0xffeeffeeffeeffee000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffffaa00ffffaa0000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000000000cccc0000cccc
  | 2, 9 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000aa88aa88aa88aa880000000000000000000000000000000000000000000000000000ffff00000000
  | 2, 10 => 0x8080808080808080000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000fafafafaf0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x80f0103800a00050241a0c40002c0c050020281202040014000703014008040180802005
  | 5, 0, 0 => 0x2824061409d400260a0640a005000281e06128014000a0483c480050008c1e220280140021090180a0050002812200f801400090a0183c00500050241d028714001b090180a0050d0101e0200801800090c81400185000282e060b001400150a0180a0050004c240602801400110301400105
  | 5, 0, 1 => 0x100606000b14000a1d0180a0050203c04061c8018001409018702c5000982806028014000a0483c0a37505024043602801800351a0180a00500028243319001400310a0180a005000281206180314002f170180a005000245a06000b14002b018180a005000101e061500140012148180a005
  | 5, 0, 2 => 0x509a06028014000a04818980050012c940602801400090a01892005001208e06028014000a079188a275001101e06028014000916814003b5000282443000b140006211040a005001002806000b1400120301470185000687e06028014000a0483c7c0c50002428061e801400090a0f0003b5
  | 5, 0, 3 => 0x48b20602801400040301400585000502402008014000a1a0180a3850015c9406028014140907958020060203c0c050700180055079500a005000502406000b1400530a018002c500024a406028014000a049440a505000288e061e001400090a014004f5000509c0602801414090180802006
  | 5, 0, 4 => 0x242819028e1414090318c0a00600028b8061e00140014030140062500010c2060280140014090cc0a005000483205001814000a04818785f5000281e0602979400260a018002c5001742406028e14000a2e0640a0050200c0406028018140907808b6006000442406028e14000a0483c0a5a5
  | 5, 0, 5 => 0x240c05001ad4006a018180a005000500c05001a54000a048180a685000502400160ed4000a048081a0050200c0c0500801800090a06478005000100606028e1400090a0640a005000480c0016061400090a008ce00500024cc06028e140065078180a0050002812050019140014091140a005
  | 5, 0, 6 => 0x5024060280140014090640a0050002812191e1c94000a04880e21c5050241e0207001800060280020185000502406028e140070078180a00500028120f37801400093701864005000281206029b54000a0483c006c5
  | 6, 0, 0 => 0x50241e023f01400e00051e02406028018000a078180a003eb00014090e814387c600028127b0301470c00078500c00161cd8000a07818f44613b0001478030140073600024f20f0280076c00051e0ee06028018007507848e80500300014090e8800a1c6000285e0f1101400c0007850ec060280180075079d00a0039b000140f0301470106
  | 6, 0, 1 => 0x228120f0301400c00052241e05002218000a420480c05393000148703014007c6001d412030301400c00052181e06000b18000a428480c051c3000148403014e473600028120f03014a0c000520c0c05001f18000a048080c30003000140f030140082600204120f0e81438c000503c0c05002018000a0483c0c7f0030001e1409018002c6
  | 6, 0, 2 => 0x29260f0301400c00048500c05190018000f032488c050030001e06028e0e66060002812780300058c00052440c05001f1800900a0480c050030011e0f03014006060002894064701400c00050241e06468018000a078480401003000148c078180a3860002428060280116c0a4183c040602801c00750483ce800163000140f0100400736
  | 6, 0, 3 => 0x28120f1980400c0a4603c0c0500801d3a0a0483c04010038001220148180a0064e0241e020301400e00050480c050026d8000a04a680c004cb00014980781872006050241e02030152ee00050250806390b18000a048180a004b3000960907818002c60021c280602800f8c00078480c051c181800950a0480c0500300014940901864006
  | 6, 0, 4 => 0x8c1e0602800e6c00078480c0500061800354183c0c05003001440f0301400736000282406028e0f8c00050240c05002858000a090180a385030001e060280030736000280c051c1f0e6c000523c0c05001f18000907818702c30300014090a01878006000293e0f0301400c00048500c19028018008a04a780c05003000140907818f4276
  | 6, 0, 5 => 0x50bc120f0100400e00050253c063d09d8000a0483c0a0054b0001409540180a3860002908120300058c00050241e021f0018000a091440a000e3000140907a9c00a6600050240602800e4c000529424060280180023078480c050030001406230c00a006002881e120301400c000502548050028d80009078500c7a13b06814090780802007
  | 6, 0, 6 => 0x281e05000ece6c000503c0c00162c98001a04ac40c0500300000260a0180a00500028a60f0280076c00052a16006028018000a578180a003e3000460907818002c600288120f0300058c00050255c06028018000907818002c0c30001409030e0587c6000281e0602ab558c000483d5605000ed8001a0203c0a001db00014aa07818002c6
  | 6, 0, 7 => 0x284c0f0300058c005d8241e0602801800355d03c0cb7003000120f0301400b96050241e140100400e00050253c06190018000a04ae00c3200302812a80301402007000d412065b800f8c00050256c06028018000a078480a001db028120f5a8180a0070002812b40301400c00050241e450009d8140907808020056b80012b303014007c6
  | 6, 0, 8 => 0x24280602b0400c00050253419028018000a04b000c050030001412030146438600028120f000b076c00052680c32001cd800bf0483c0c050030001409078185400600050241d0301400c0005025620602801800235f03c0c05003000148f03014640060002812061801400c0004aa00c055b801800bd0483c0c055e30001409168180a006
  | 6, 0, 9 => 0x281e121981400c0005024f005000ed8000a420980c0539300012140301400c46000291e062881400c000d010060602801800090a0180a670030000009170180a0050015c120f0300058c000a0480c050007180009588500c05003000140f19814007360002428061801400c00050480c050030d8000a0483c0400613000149a0901864006
  | 6, 0, 10 => 0x28120f030019cc00050241e33000b18000a04b340c05003000141703014007360033012140301400c006583c0c05650018000a018480c050030001409078199200600028060602800e6c00050241e1e000ed8000a0a0480c051c300012c8078180a3860002428066381400c00050258c06028018000907850002c1db00012c5078180a006
  | 6, 0, 11 => 0x282402030c800c0005025aa06028018000a0480c0c00163001a814090180a006001701e140301400c000534c1e06000b1800030a0480c05003000140f0301400d260505024060280400ed10483c040602801c00d0078480c0567b028120f010187200700028127b0301400c00510240c051c1f1800d0078180acf39b0009698078180a006
  | 6, 0, 12 => 0x2812060681400c00078480c0500181800850a0480c050030001e0602800e660600029b00f0301400c002983c0c0500181800ba07818e805003001a009078199e2c600028129a030f000c000503c2445028018000a0483c0c006bb00012d60a0180a0060002812170300058c000503c8a05001cd8000a078188c051c30001409078640a386
  | 6, 0, 13 => 0x374120f0301400c000203c0c051c8018000a04a100c052fb000142003014007360002812780307c00c00050241e45000b18001a020180a003e300014090781800dc6000297c170301400c00052602e0665001800090a36c0c0500300014da09018002c6000281e340301400c0005024a2050017d800230483c0a001db001b209078180a006
  | 6, 0, 14 => 0x441e0602800e6c0005025c0050038580081078480c0500300014aa078cc0a0060028812060280186c0004b802806028018000a0483c0c051c3001020f030140073600028240602800f8c00050480c05002818000f090180a006f3000140602800f87360d0101e020301400e006f83c2406028018000a298180a003e30001e0602800e6de6
  | 6, 0, 15 => 0x5025cc020301400e00728500c05001cd8000a04818002c3e3001ca530a0180a00600028120f03015c8c000483c2806028e180014090180a003e3000120f718180a00600028120f031c470c00052100c05000418000a2e2100c05003000140910018002c600028120602b05c4c00050240c053922d80011078480c05003000280602800f8736
  | 6, 1, 0 => 0x28120200800f8c00420480c05001818000a0483dda050030001214760180a0060039412140300058c002e83c2406028018000a0483c0ceb003000140f3b018002c60000028120300058a00048500c00161f1800090a3a80c05003000140907ba40ae86050242802030c800e00050253c06028e18140907819ce0500380014094d0c8003b6
  | 6, 1, 1 => 0x28120f2181400c000503c0c7a139cd8000a0483c0a0078b000148703000587c6000502406028c800c00780241e06028018002f0a0480c0500300014be078180aef6000500c0519000e6c0a0483c04ca00801c000a04818600013b00014090b814003b60002812ee2881400c000521c1e06028e1800090a1280c050030003414090180a006
  | 6, 1, 2 => 0x284c0602800f8c00078192405001cd8000a0483c320500308c120f010180a007003cc080f0301400c00790241e060280180009420500c051c3000140602800f8b26001e4b80f0301400c00118240c05001f180084088480c050030001214030c8002c600028120f0119c00c00000480c0500061400090301400183e300014aa03014007c6
  | 6, 1, 3 => 0x50241e0602ab418e001a8241e065b8e18000a0483df005003000120f03248002c600028120602800b0c00050480c05003dd8000a04bd80a001db000120f0a0640a00600028120f0c8f000c00088981e060280180009298500c0500300014090780400f56050241e060283800e0005025e806028018000a048800a001db000121403144002c6
  | 6, 1, 4 => 0x5024080f0100400e00050240c05003f580009018180a0067b000140907818e200600028120f7e01400c000521c2406028018000a078180a007db00014097d0180a00600028123302800f8c00050241e1f22801800a2438180a003e3000140f000b076736003e41e0602800c0c00052c40c05001cd8008a5503c0c050030001206028c800186
  | 6, 1, 5 => 0x28b80f0300058c0004a102819028018000a049140a003e300014d5030140073600028120f8081400c00050253c061e001814090b8080c050038020009078180a006000241e7402801fec00050982806028018004b048b40c05003001a009030159e7c60502406020301400e0005240b851028018000a04a780c0500300014090301400fe6
  | 6, 1, 6 => 0x244c140301400c00840241e06028e18000a049840c05003028121403014ce00700028120683800f8c00050240c05004198000a0483c0a0082b0001491078180a0060002813040301400c00658242e0602801801030483c0c050030297c0907808020070002813020301400c00050241e1d388718000a4383c0c050030001409079e84e3b6
  | 6, 1, 7 => 0xd0101e060280400e00048500c05860018000a04bb00c053930001409481440a3860002508140301400c000503c0c051c1cd8000a2983c0c051c3000150b03014007c600028120f199e800c00050241e333d09d8000a8503c0c050030001e06000b0e66060002a120f0301470c000d0101e06028e18000a0483c0c2813b0001409078f80a1c6
  | 6, 1, 8 => 0x68d40f0301400c0005024a205004418000907acc0c71003000120f0a018702c600000ba120301400a000203c0606028018000a04b000a001db028120f0143c0200700028120f030e058c00050240c05004398008703014007c3030001e14090180a386000280c00161f0e6c000a0480406028018000a0483c6632003000140907818010d6
  | 6, 1, 9 => 0x281e1902800e6c00050246045028018000a048180a008c3000140f0301470b260002828120300058c00118241e06028e18000a04c5c0c050030001409030140116600029540f0301470c000203c0c05004558000a04a100c058a300013130a0180a006000241e060280224c00050262206190018000a0483c04011c3000140907808e2006
  | 6, 1, 10 => 0x2f828120301400c0005025cc06028018000a0483c66051c30001409420640a7260002812902881400c00050241e063d0318000a04c6c0c050030001409000b0767c600028120f0080018c0004c681e06028018000a0483c32001630002812030140038600028120f0e81632c230483c0c0500801c00000485032050028001426078180a386
  | 6, 1, 11 => 0x281206028e0f8c00050244006028e1801200a0480c050030001426078640a00600028120f02c7e3cc0003014007c399818000a8e83c0c051c30001409078080200600028128403014e4c0a0480c0c0500801c0009090180a000c300014090c814007260002812030301470c00050241e06000b18000a04c700c055030001e14090180a006
  | 6, 1, 12 => 0x28120f1c0b076c00050240c05001f18000a048640a003e30282812010180a0070002812030301400c00050264606028018000a910480c050030001409078cc0a006002890e0f0301400c000a0480c0500801800000200c0c05002800132107818002c60000028120301470a000a0480c05000ed8000a078180a005930010814090180a006
  | 6, 1, 13 => 0xa0483c0c279230000014090180a005
  | 7, 0, 0 => 0x28120f03000592970002a5009078180a00700028129003014007c700028120f250180a00700068140f090180a00700000ba09078180a00600028120f760180a00700028120f030140127700068140f0301400737000281e12031e80a00700028120f030140126700394140907818002c700028129a420180a007000019609078180a006000281e063d0140073700494140907818002c7
  | 7, 0, 1 => 0x1214030146400600068140907818002c700028120f03014012b700028aa09078180a007000281e12030146400700028120f031e8002c7000285e0f090180a007000241e0602800e4607000281e06028c800737000011409078180a006000285e0f030140073700028120f02804001c700000148703014007c600028120f030165400700029348f078180a00700028131c078180a007
  | 7, 0, 2 => 0x28120f980180a007000281284078180a38700028120602800e47c7000281e14090180a00700000140907818f427600028120f030c8002c7000285e0907818002c700028120602800f89b7000281e14030140073700028120f030165e00700029a60f03014001c700028120f03014012e700028120f02adc003b700028120f968180a007003401409078180a387004b01409078180a007
  | 7, 0, 3 => 0x28120f03014013470002a6609078180a00700028120f0a018002c7000285ebe078180a007000241e06470140060700028120f03144002c7000d41409588180a00700028120f990180a00700028120f030140131700288120f03014007c7000293009078180a387000281290030146400700028120f0307c001c700028120f030015a2c700028120f03014703b768028120f0301402008
  | 7, 0, 4 => 0x28121d100180a00700028120f0301402387000281290031440a00700028120f030147800700028120f030140137700028120f030140038700028120f030144e38700028120f03014e2007000241e060280038607000297c0f0301400ad700028120f034d80a00700000142f07a380a00600028120f030140135700028120f770180a0070012c1409078180a00700000120f032480a006
  | 7, 0, 5 => 0x1409030c00a006050241e02032380a008000281206028c800727000241e14030140038700028120647014007c700028121d03014007c700000140f09014003b600028120f02800767c700028120f03014706070002a7209078180a007000241e14030140073700000140f028007673605260120f030140200800028120f030163e00700029280f090180a00700028120f0301401387
  | 7, 0, 6 => 0x9f028120f030140200800028133d078180a00700028120f3d014003b7002881409078180a007050241e029e0180a008000297c09078180a00700028120602800f8c3700028120f030159e387000bc4609078180a0070002a7609078180a007001d4120f031d00a00700000140907800583b6000281e1d3b0180a00700028120f03014013a7000001409588180a00600028120602800387c7
  | 7, 0, 7 => 0x1d4140f090180a00700028120f030140140700028129e078180a0070002812b8078180a007001d4140f030140073700000140f0301400106000681498078180a00700000145c078180a006000285e0907814003b700028120f0301470bc7050241e060280400cf800330140f090180a00700028120f010180200700028120f03014013f7002f8120f0a0180a00700214120f0301400607
  | 7, 0, 8 => 0x1e120301400606000241e0602800f8607000281320078180a007000681409018180a007000001e0602800e660605214120f010180a00800028120f0301400b2700000148c078180a00600029340f090180a00700029340f0301400737000001485090180a006000290a0903014007c700028120f0301401417000295409078180a007000281284078640a007000281284090180a007
  | 7, 0, 9 => 0x1409078180a38600000141203014007c600214ba09078180a0070000014be078180aad600028120f03014003b700000140602800f873600028120f3d1140a007002f41409078180a387000281284078180a007005101409078180a00700340120f0a0180a00700026400f0a0180a00700028120f030140143700394120f030140060700028129a07818002c70002a8409078180a007
  | 7, 0, 10 => 0x28120f198180a0074e828120f010180a00800028120f03328002c700028120f01018002c7000281e12031d00a00700028120f030140200700028120f030140027700028120fa28180a00700000140903000587c600000120f0a0180a38600028120f0280076e17000241e1403014003b7000281e12010180a00700025080f0a0180a007000281e020301400737000293009078180a007
  | 7, 0, 11 => 0x281347078180a007050bc120f010180a00800028120f748180a38700028120f0301470e87000281206028c8007c7000285e0903014007c700028129e0301400277000281290078180a3870d028120f010180a00800028120f0301472007000241e140301402007000241e140301400277000241e06028015a60700068140903014007c700068120f0301400cf7000281206a3014007c7
  | 7, 0, 12 => 0x28120f0301401147000281e0602800707370002812e007814003b70002812da078180a007000001409078640a00600028120f030140110700028120f03014e4387050241e14010180a008000281e0602800e748700028129a07814003b7050241e020301400ad8000001414090180a00600028121403014007c70002a4409078180a00700028120f0e814001c7000281206028015a7c7
  | 7, 0, 13 => 0x281290079440a007050241e064701402008003cc1409078180a007000297c0f0301400737000001409078180a00600028120f0301400e2700028120f0300059387002f41409078180a00700028120f03000702c700028120407818002c700028120f030140149700028120602b04007c700028120f032380a38700028120f0e8180a38700028120f03000587370002812140301464007
  | 7, 0, 14 => 0x28120f748180a007000281284078180a727000281e0602800e6b27000001487078180a006000290a09078180a38700028120f030880a007000281290078180a00700028120f03000593f7000281e0602800e7407000297c0907818002c700028134a078180a0070000014094f0180a00600000120f0a0180a006000297c04078180a00700000140907818e2006000290e0903014007c7
  | 7, 0, 15 => 0x28120f28814001c7000241e14030140072700028120f03014707c700028120203014007c700028120f0301470a070000012840a0180a00600000140f030147073600028120f02c7c003b7000281e06028007673700028120f030140072700029080f030140073700028120f03014009b7005301409078180a00705214120f030140200800340140f0301400737000281e0602800e74b7
  | 7, 1, 0 => 0xd028120f0301402008000281e120301400cf70002a9e09078180a00700028120f0301464387005381409078180a00700028120fa68180a00700028120f03004002c700028120f030004e2c700028120fa2818002c7000681409078180a38700028120f0e8180a007000281e0602800e660700000140907818702c6000281e06028040073700028120f03000583b700028128407818002c7
  | 7, 1, 1 => 0x28120602800707c700028120403014007c700028120f0101864007000290a09078180a007000290826078180a00700028120602800f8737050241e14030140200800028120f01018f400700029a809078180a00700028120f018180a00700028120fa80180a00700028120f0a0180a38700028120f030f80a0070002812840301400727000d4120f031d00a00700028120f0301400f57
  | 7, 1, 2 => 0x52f8120f010180a00800028120f03014007c700028120f0301400a07000001409481440a006000297c0903014007c700000140f030140073600028120f028004e3b700028120f100180a0070002aa409078180a00700028120f0301401157000003404078180a00600028120f030140151705024080f010180a00800214120f0a0180a007000281311078180a00700028120f0301400c27
  | 7, 1, 3 => 0x28120602800767c700028128403014007c700028120f03014640070000014090780802006000001409420180a72600028120f03014008b7000681409078180a00700028120f035180a00700028120f031e80a277000281214090180a00700394120f0a0180a007002741409078180a00700000140907818002c6000001e14090180a006000241e1403014007c7050241e0602806a6008
  | 7, 1, 4 => 0x28120f030140156700028120faa8180a007000281354078180a00700028120f03014000c7000001409018180a006000001409078cc0a00600028120f0301400c4700028120f03014ce00700028131c078180a38700028120f030158200700028120602804007c7000001426078180a00600028120f03000e42c700028120f010180a38700000140f0301400b2600000140903014707c6
  | 7, 1, 5 => 0x14090180a00500028120f010180a00700000140903014007c605024080f030140200800028120602800f8e2700028120f6d8180a007000281204078180a387
  | 8, 0, 0 => 0x50241e0602800e4e0a04a401e0602801c0009078500c050030001409078180a006050241e06028019ee0a0483c0c0500801c1409078180a0013b8293009078180a00700028120f0301470c0a0483c0c05000edc14094203c0c050038297c09078180a007050241e060280070e0a048101e0602801c1409078480c05003828120f0301400737
  | 8, 0, 1 => 0x1409078080c05003800140903014007c6050241e06028c800e1a050241e0602801c000a0483c0c00163028120f03014007c7000281e0602800e6c0a428241e0602801c1409078191c05003828120f0e8180a007
  | 9, 0, 0 => 0x1409078180a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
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
  | 0, 0 => 0x3e0300180000000000000000000000000000000000000000000000000000000031c3071838f180000000000000000000000000000000000000000000000000000da0c68634e940000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003e03f81fc00000000000000000000000000000000000000000000000000000003de3c79e3cf9c0000000000000000000000000000000000000000000000000000180060030e10000000000000000000000000000000000000000000000000000001c3861c3063
  | 0, 1 => 0x3e03f81fc0fe0000000000000000000000000000000000000000000000000000018006003000000000000000000000000000000000000000000000000000000000003801c0e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00c018000000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000000000380000e00
  | 0, 2 => 0x3e00c01fc0e800000000000000000000000000000000000000000000000000000da00006340000000000000000000000000000000000000000000000000000003e00001fc00000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003e00001fc00000000000000000000000000000000000000000000000000000003e1ff8600000000000000000000000000000000000000000000000000000000001ffffe03ffff
  | 0, 3 => 0xda0c68634e940000000000000000000000000000000000000000000000000000c20c08604e8400000000000000000000000000000000000000000000000000031df3f79fbf7b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff860000000000000000000000000000000000000000000000000000000003fffffffff0000000000000000000000000000000000000000000000000000003003001800f0000000000000000000000000000000000000000000000000000001fc07fffffff
  | 0, 4 => 0x3e1c001fc30000000000000000000000000000000000000000000000000000000da339663416b000000000000000000000000000000000000000000000000000039c3e61f3e730000000000000000000000000000000000000000000000000003fff07000000000000000000000000000000000000000000000000000000000031c00018380000000000000000000000000000000000000000000000000000003e3ff8e00000000000000000000000000000000000000000000000000000000030033819c0f60
  | 0, 5 => 0x3fff071ffff180000000000000000000000000000000000000000000000000003e03f818000000000000000000000000000000000000000000000000000000003e03f80600000000000000000000000000000000000000000000000000000000325f3979cb16b0000000000000000000000000000000000000000000000000003ffc0018380000000000000000000000000000000000000000000000000000000da0c6863400000000000000000000000000000000000000000000000000000030033800000000000000000000000000000000000000000000000000000000000c1cf867c3ee3
  | 0, 6 => 0x31df3f79fbf7b00000000000000000000000000000000000000000000000000030030019c0f000000000000000000000000000000000000000000000000000003fffffe634e940000000000000000000000000000000000000000000000000003e03001fc000000000000000000000000000000000000000000000000000000031c3071838f180000000000000000000000000000000000000000000000000000c00c00600e800000000000000000000000000000000000000000000000000003ffc0006000000000000000000000000000000000000000000000000000000000c00f807c0ee0
  | 0, 7 => 0x3e00c00600e80000000000000000000000000000000000000000000000000000019c3e61f3e730000000000000000000000000000000000000000000000000000da0c68600e800000000000000000000000000000000000000000000000000000c00c00600e800000000000000000000000000000000000000000000000000000e3cf8e7c70e70000000000000000000000000000000000000000000000000003e0007ffc001f0000000000000000000000000000000000000000000000000000da0c686340000000000000000000000000000000000000000000000000000003fe3c79e3cf9c
  | 0, 8 => 0x3e00001fc00000000000000000000000000000000000000000000000000000000dbc0007f70000000000000000000000000000000000000000000000000000000180060030e100000000000000000000000000000000000000000000000000003fff0718380000000000000000000000000000000000000000000000000000003043011808f080000000000000000000000000000000000000000000000000000c00f800000000000000000000000000000000000000000000000000000000000c000007c00000000000000000000000000000000000000000000000000000003e5c001fcb000
  | 0, 9 => 0xffcffe7ff0ff0000000000000000000000000000000000000000000000000003e000006000000000000000000000000000000000000000000000000000000003e00001fc00000000000000000000000000000000000000000000000000000000c5cc1660be8b0000000000000000000000000000000000000000000000000003fffffe6340000000000000000000000000000000000000000000000000000003e03001fc0f000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000003e03f80000000
  | 0, 10 => 0x3ffffff8380000000000000000000000000000000000000000000000000000003de3c780000000000000000000000000000000000000000000000000000000003fff071838f1800000000000000000000000000000000000000000000000000031c30718380000000000000000000000000000000000000000000000000000003ffc001fc00000000000000000000000000000000000000000000000000000003e03f818000000000000000000000000000000000000000000000000000000003003001800f0000000000000000000000000000000000000000000000000000000003801c0060
  | 0, 11 => 0x3801c0060000000000000000000000000000000000000000000000000000001fc781c3f9c0000000000000000000000000000000000000000000000000003ffff800000000000000000000000000000000000000000000000000000000003fc0001ff8000000000000000000000000000000000000000000000000000000019c0601f3e100000000000000000000000000000000000000000000000000000e20c08604084000000000000000000000000000000000000000000000000000301f38600000000000000000000000000000000000000000000000000000000001fc07e03ffff
  | 0, 12 => 0xe000000000000000000000000000000000000000000000000000003e03f81e000000000000000000000000000000000000000000000000000000003ffc000000fff0000000000000000000000000000000000000000000000000000fc0ff07f80f800000000000000000000000000000000000000000000000000000000001c0e0000000000000000000000000000000000000000000000000000001e3ffe03cfff0000000000000000000000000000000000000000000000000003e03f81fc00600000000000000000000000000000000000000000000000000000000001ffffff
  | 0, 13 => 0x180060030e100000000000000000000000000000000000000000000000000003e03f8000000000000000000000000000000000000000000000000000000000001e03f81fc07c0000000000000000000000000000000000000000000000000003c63c19e0c18c00000000000000000000000000000000000000000000000000001fc07e7fffff0000000000000000000000000000000000000000000000000003ffcc68634e940000000000000000000000000000000000000000000000000000003ffe03ffff0000000000000000000000000000000000000000000000000003e1fc07e03f83
  | 0, 14 => 0x3e00001fc000000000000000000000000000000000000000000000000000000031dc0019fb0000000000000000000000000000000000000000000000000000003ffffff838f1800000000000000000000000000000000000000000000000000031c30700000000000000000000000000000000000000000000000000000000000003ffe000fff00000000000000000000000000000000000000000000000000000003801c00600000000000000000000000000000000000000000000000000000180060030e100000000000000000000000000000000000000000000000000003fff070634000
  | 0, 15 => 0xfa0c68634e9400000000000000000000000000000000000000000000000000031df0719fbf180000000000000000000000000000000000000000000000000000003ffe000fff00000000000000000000000000000000000000000000000000001fc07e03f01f0000000000000000000000000000000000000000000000000003e03c01fc0f800000000000000000000000000000000000000000000000000000dbcfee7f7ef70000000000000000000000000000000000000000000000000003fc3ff00000000000000000000000000000000000000000000000000000000003e03f81fc0fe0
  | 1, 0 => 0x3ffc07ffff01f0000000000000000000000000000000000000000000000000003fff011fff1080000000000000000000000000000000000000000000000000003ffff81ffffe00000000000000000000000000000000000000000000000000003e1ff87fc3fe30000000000000000000000000000000000000000000000000003fff071fff0000000000000000000000000000000000000000000000000000000003ffe000e940000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000003fe8000ff4
  | 1, 1 => 0x3fa0001ff400000000000000000000000000000000000000000000000000000031c00018380000000000000000000000000000000000000000000000000000000da0c00634e800000000000000000000000000000000000000000000000000003ffcc69fff00000000000000000000000000000000000000000000000000000001e007803c01c0000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003ffcf8ffff0e70000000000000000000000000000000000000000000000000000e3c0007c7000
  | 1, 2 => 0x1c38600000000000000000000000000000000000000000000000000000000001fc07e0380180000000000000000000000000000000000000000000000000003fc3ff1838f180000000000000000000000000000000000000000000000000003fa0c69ff4e940000000000000000000000000000000000000000000000000003ffc00ffff0070000000000000000000000000000000000000000000000000000dbcfee0000000000000000000000000000000000000000000000000000000003ffc069fff0140000000000000000000000000000000000000000000000000003fc3ff1ff8ff8
  | 1, 3 => 0x3fff071fff0000000000000000000000000000000000000000000000000000003e03f81fc0fe00000000000000000000000000000000000000000000000000003ffffffe3cf9c0000000000000000000000000000000000000000000000000003ffffffe3c00000000000000000000000000000000000000000000000000000001a00680340140000000000000000000000000000000000000000000000000003fa3fe9ff4ff400000000000000000000000000000000000000000000000000033ff3ff9ff17f0000000000000000000000000000000000000000000000000003ffcc69fffe94
  | 1, 4 => 0xfbcfee7f7ef70000000000000000000000000000000000000000000000000000c20c086040840000000000000000000000000000000000000000000000000003ffcc01fffe8000000000000000000000000000000000000000000000000000031ff07f83ff1f00000000000000000000000000000000000000000000000000001c00700380180000000000000000000000000000000000000000000000000003fffffe03f01f0000000000000000000000000000000000000000000000000000ffcc7e63f09f0000000000000000000000000000000000000000000000000003e03c01e00f80
  | 1, 5 => 0x3ffc07ffff0000000000000000000000000000000000000000000000000000003e03f81fc0fff000000000000000000000000000000000000000000000000000001c0001c30000000000000000000000000000000000000000000000000000000003c78000f9c0000000000000000000000000000000000000000000000000000fbcfee0000000000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000003e7ff9ffcf1ef0000000000000000000000000000000000000000000000000003e03f81800f00
  | 1, 6 => 0xda0c680000000000000000000000000000000000000000000000000000000003e03f80000e000000000000000000000000000000000000000000000000000003de0001e3c0000000000000000000000000000000000000000000000000000003e03f807c0ee000000000000000000000000000000000000000000000000000031df3f60000000000000000000000000000000000000000000000000000000000003f80000fe00000000000000000000000000000000000000000000000000003e03f80600e800000000000000000000000000000000000000000000000000003e00001800000
  | 1, 7 => 0x3ffffff8081080000000000000000000000000000000000000000000000000003ffc387fff0630000000000000000000000000000000000000000000000000003ffffffe3cf9c0000000000000000000000000000000000000000000000000003fe3c780000000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003ffc00063400000000000000000000000000000000000000000000000000000000000019fbf7b0000000000000000000000000000000000000000000000000003fa3fe8634e94
  | 1, 8 => 0x30000018000000000000000000000000000000000000000000000000000000003e03f8ffc0fe70000000000000000000000000000000000000000000000000003fc3f818380000000000000000000000000000000000000000000000000000000ffcffe7ff0ff00000000000000000000000000000000000000000000000000001fc07e0000000000000000000000000000000000000000000000000000000003e7ff9ffcf1ef00000000000000000000000000000000000000000000000000001fc3fe1ff07f0000000000000000000000000000000000000000000000000003e23f89fc4fe4
  | 1, 9 => 0x1c38600000000000000000000000000000000000000000000000000000000033ff3ff9ff17f0000000000000000000000000000000000000000000000000003c03f81fc0fe00000000000000000000000000000000000000000000000000003fffffffc00000000000000000000000000000000000000000000000000000003ffcc680000000000000000000000000000000000000000000000000000000000da00006340000000000000000000000000000000000000000000000000000000d80c60630e900000000000000000000000000000000000000000000000000003fa3fe8000000
  | 1, 10 => 0x325f3979cb16b0000000000000000000000000000000000000000000000000003e1ff81fc3fe00000000000000000000000000000000000000000000000000003e03f87fc0fe30000000000000000000000000000000000000000000000000003ffff81fff0000000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000000003f86000fe30000000000000000000000000000000000000000000000000003fffc780000000000000000000000000000000000000000000000000000000003fffffe1c3063
  | 1, 11 => 0x3fa0c680000000000000000000000000000000000000000000000000000000000000001fc0fe00000000000000000000000000000000000000000000000000003fffffe03c01c000000000000000000000000000000000000000000000000000305f3979cb16b0000000000000000000000000000000000000000000000000003c03c01e00f800000000000000000000000000000000000000000000000000003e5ff97fcbfeb0000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003ffcc09fff084
  | 1, 12 => 0x19c3e6030e100000000000000000000000000000000000000000000000000003e03c01fc0f800000000000000000000000000000000000000000000000000003fffffffc0fe0000000000000000000000000000000000000000000000000000001c0001c30000000000000000000000000000000000000000000000000000003e03f80000000000000000000000000000000000000000000000000000000000001c0060030030000000000000000000000000000000000000000000000000000e00f807c00e00000000000000000000000000000000000000000000000000003e3ff8ffc7fe7
  | 1, 13 => 0x1c0001c300000000000000000000000000000000000000000000000000000031c33f19f8f7800000000000000000000000000000000000000000000000000031e307983cf1c000000000000000000000000000000000000000000000000000301f3879c3f630000000000000000000000000000000000000000000000000000da0c68634e940000000000000000000000000000000000000000000000000003e00381fc00600000000000000000000000000000000000000000000000000003fe3c79e3cf9c00000000000000000000000000000000000000000000000000031c3071838f18
  | 1, 14 => 0x7e00001f0000000000000000000000000000000000000000000000000000e00f807c0ee0000000000000000000000000000000000000000000000000000021c3861c30630000000000000000000000000000000000000000000000000003e03001800f000000000000000000000000000000000000000000000000000003fffffffff0630000000000000000000000000000000000000000000000000003fffffe0000630000000000000000000000000000000000000000000000000000e3cf8e7c70e70000000000000000000000000000000000000000000000000003fffffe003003
  | 1, 15 => 0x7c70e700000000000000000000000000000000000000000000000000001fc07e03f00000000000000000000000000000000000000000000000000000001fc07e7ff0ff0000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000003396000fff0000000000000000000000000000000000000000000000000003003381800f000000000000000000000000000000000000000000000000000003ffc001fff06300000000000000000000000000000000000000000000000000031e307983cf1c
  | 2, 0 => 0xde0c7863ce9c0000000000000000000000000000000000000000000000000003e03f81fc0fe000000000000000000000000000000000000000000000000000031c3071838f180000000000000000000000000000000000000000000000000003e43f91fc8fe80000000000000000000000000000000000000000000000000003fffffe00016b0000000000000000000000000000000000000000000000000003e03f81fc0e8000000000000000000000000000000000000000000000000000031c3070030e100000000000000000000000000000000000000000000000000003fffffe00001f
  | 2, 1 => 0x3de0001e3c00000000000000000000000000000000000000000000000000000001fc07e03f01f000000000000000000000000000000000000000000000000000321f3879c31630000000000000000000000000000000000000000000000000000da0c68600e800000000000000000000000000000000000000000000000000003ffc007fff0030000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000003fe0001ffc0000000000000000000000000000000000000000000000000000003ffffffe3c000
  | 2, 2 => 0x3e03f81fc0fe000000000000000000000000000000000000000000000000000001dc07603b01b0000000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000003fffc7fe3ff9f0000000000000000000000000000000000000000000000000003e1c387fc30630000000000000000000000000000000000000000000000000000000001ffffe00000000000000000000000000000000000000000000000000003fe3ff9ffcffc000000000000000000000000000000000000000000000000000003c00e007007
  | 2, 3 => 0xe3cf8e7c70e7000000000000000000000000000000000000000000000000000001c3861c30630000000000000000000000000000000000000000000000000003ffc001e3c0000000000000000000000000000000000000000000000000000003fe3ff9ffcffc00000000000000000000000000000000000000000000000000032033819c0f600000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000001fc07e03f01f
  | 2, 4 => 0x1c3801c30600000000000000000000000000000000000000000000000000000000001e3cf9c0000000000000000000000000000000000000000000000000003ffffff9cb16b00000000000000000000000000000000000000000000000000032430118081080000000000000000000000000000000000000000000000000003e03f81fc0fe00000000000000000000000000000000000000000000000000003ffff87ffffe30000000000000000000000000000000000000000000000000003e5ff960000000000000000000000000000000000000000000000000000000003e1ff861c3063
  | 2, 5 => 0xda0c68030e1000000000000000000000000000000000000000000000000000000000001c306300000000000000000000000000000000000000000000000000031df3f61c30630000000000000000000000000000000000000000000000000003ffffff9fbf7b000000000000000000000000000000000000000000000000000001c3861c30000000000000000000000000000000000000000000000000000000da0c00634e80000000000000000000000000000000000000000000000000000325f3960000000000000000000000000000000000000000000000000000000003fff001ffff00
  | 2, 6 => 0x3f01f0000000000000000000000000000000000000000000000000003183061830f100000000000000000000000000000000000000000000000000000e20c086040840000000000000000000000000000000000000000000000000000da0c68634e940000000000000000000000000000000000000000000000000003ffc387fff0000000000000000000000000000000000000000000000000000003dfffffffffff000000000000000000000000000000000000000000000000000001c3860000000000000000000000000000000000000000000000000000000003de3c78634e94
  | 2, 7 => 0x1c3861c30630000000000000000000000000000000000000000000000000003fffffe030e100000000000000000000000000000000000000000000000000003fa3f81ff4fe00000000000000000000000000000000000000000000000000003de3c780000000000000000000000000000000000000000000000000000000003ffc061fffe1000000000000000000000000000000000000000000000000000032033819c01600000000000000000000000000000000000000000000000000003ffff81fc0fe00000000000000000000000000000000000000000000000000003043011808108
  | 2, 8 => 0x3fbffefff7ff70000000000000000000000000000000000000000000000000000dfcc7e63fe9f00000000000000000000000000000000000000000000000000033df3f79fbf7b0000000000000000000000000000000000000000000000000003ffffffffffe00000000000000000000000000000000000000000000000000000000f8e0000e70000000000000000000000000000000000000000000000000003ffc381fff0600000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000000c68000e94
  | 2, 9 => 0x3ffc3861c30630000000000000000000000000000000000000000000000000003ffffffff8ff80000000000000000000000000000000000000000000000000003dc3c71e38f980000000000000000000000000000000000000000000000000003fffffffffe9400000000000000000000000000000000000000000000000000000003860000630000000000000000000000000000000000000000000000000003e1ff87fc0fe000000000000000000000000000000000000000000000000000000003801c00600000000000000000000000000000000000000000000000000000003ffe000000
  | 2, 10 => 0x3e03f801c00600000000000000000000000000000000000000000000000000003f83fe1ff0ff000000000000000000000000000000000000000000000000000001800600000000000000000000000000000000000000000000000000000000003fff397fff16b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031df3f7838f18
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f13b41da0c0000000000000000000000000000000000000000000000000000039cb975cbaf5a0000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000003ffc2001000000000000000000000000000000000000000000000000000000003f13fc1fe0c000000000000000000000000000000000000000000000000000003defdffefffff0000000000000000000000000000000000000000000000000002982861430e1000000000000000000000000000000000000000000000000000016fd7bebdf3ff
  | 0, 1 => 0x3f13fc1fe0fe00000000000000000000000000000000000000000000000000002982861430c000000000000000000000000000000000000000000000000000003f13fc1fe0fe000000000000000000000000000000000000000000000000000014ed5beadf3ff0000000000000000000000000000000000000000000000000003f12ec1da0c000000000000000000000000000000000000000000000000000003fffffe1008000000000000000000000000000000000000000000000000000003ffc201fff4000000000000000000000000000000000000000000000000000003f13fc1520e00
  | 0, 2 => 0x3f12ec1fe0ea00000000000000000000000000000000000000000000000000002da44ab6756b50000000000000000000000000000000000000000000000000003fd9335ffa75a0000000000000000000000000000000000000000000000000003f13fc01008000000000000000000000000000000000000000000000000000003fdbff41008000000000000000000000000000000000000000000000000000003f10201fe04000000000000000000000000000000000000000000000000000003fffffe10080000000000000000000000000000000000000000000000000000000efdfe01fbff
  | 0, 3 => 0x3defdffefffff0000000000000000000000000000000000000000000000000002d26ccb665ea50000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000010c913489a35a0000000000000000000000000000000000000000000000000003fffffe1008000000000000000000000000000000000000000000000000000003fffffffffc0000000000000000000000000000000000000000000000000000039cb975cbaf5a00000000000000000000000000000000000000000000000000000ec03feff7ff
  | 0, 4 => 0x4a44aa2552b50000000000000000000000000000000000000000000000000003ffc201fff4000000000000000000000000000000000000000000000000000002da511567554a0000000000000000000000000000000000000000000000000002b92a61530e100000000000000000000000000000000000000000000000000003fffb7410080000000000000000000000000000000000000000000000000000039c9135cba75a0000000000000000000000000000000000000000000000000003f37fca1008000000000000000000000000000000000000000000000000000003f13fc1fe0fe0
  | 0, 5 => 0x3fffb75ffff5a0000000000000000000000000000000000000000000000000003f13fc1da0c000000000000000000000000000000000000000000000000000003f13fc1760c00000000000000000000000000000000000000000000000000000125931498a14a0000000000000000000000000000000000000000000000000003ffc201dba4000000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000003f13fc01008000000000000000000000000000000000000000000000000000003ffffffffffff
  | 0, 6 => 0x2f36ecb765ca50000000000000000000000000000000000000000000000000003f13b41fe0f400000000000000000000000000000000000000000000000000003ffffff775eb50000000000000000000000000000000000000000000000000003f13b41fe0c000000000000000000000000000000000000000000000000000003defdffefffff0000000000000000000000000000000000000000000000000002d02cc1660ea00000000000000000000000000000000000000000000000000003ffc2017604000000000000000000000000000000000000000000000000000003f13fc1fe0fe0
  | 0, 7 => 0x3f12ec1760ea00000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000002da6ceb675eb5000000000000000000000000000000000000000000000000000063468a3450a50000000000000000000000000000000000000000000000000003f1023ffe041f0000000000000000000000000000000000000000000000000002da6ceb675c000000000000000000000000000000000000000000000000000002902841420c00
  | 0, 8 => 0x3fb4201ff54000000000000000000000000000000000000000000000000000003ffc201fff40000000000000000000000000000000000000000000000000000039cb975cbaf5a0000000000000000000000000000000000000000000000000003fffb75dbac00000000000000000000000000000000000000000000000000000394b955caaf4a0000000000000000000000000000000000000000000000000003f13fc01008000000000000000000000000000000000000000000000000000003f10201fe04000000000000000000000000000000000000000000000000000003f58201fea400
  | 0, 9 => 0x63468a3450a50000000000000000000000000000000000000000000000000003f102017604000000000000000000000000000000000000000000000000000003f11301fe07400000000000000000000000000000000000000000000000000002d4acd566aeaa0000000000000000000000000000000000000000000000000003ffffff775c000000000000000000000000000000000000000000000000000003f13b41fe0f400000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000003fb7fea100800
  | 0, 10 => 0x3ffffffdbac000000000000000000000000000000000000000000000000000003defdfeadfbff0000000000000000000000000000000000000000000000000003fffb75dbaf5a00000000000000000000000000000000000000000000000000039cb975cbac000000000000000000000000000000000000000000000000000003ffc201fe04000000000000000000000000000000000000000000000000000003f13fc1da0f400000000000000000000000000000000000000000000000000003903941ca0f4000000000000000000000000000000000000000000000000000016fd7bebdf3ff
  | 0, 11 => 0x16d97b4bda3fa00000000000000000000000000000000000000000000000000016fea40bdf8000000000000000000000000000000000000000000000000000003ffffc01008000000000000000000000000000000000000000000000000000003fd8201ffa4000000000000000000000000000000000000000000000000000003ffea61fffe1000000000000000000000000000000000000000000000000000010c913489a35a0000000000000000000000000000000000000000000000000003fffffe10080000000000000000000000000000000000000000000000000000000ec03e01f3ff
  | 0, 12 => 0x2902841420e000000000000000000000000000000000000000000000000000003f13fc1520c000000000000000000000000000000000000000000000000000003ffc2001003ff00000000000000000000000000000000000000000000000000006d86b435a0ba0000000000000000000000000000000000000000000000000003f12a41fe0e000000000000000000000000000000000000000000000000000000003dfe000bff0000000000000000000000000000000000000000000000000003f13fc1fe0fe00000000000000000000000000000000000000000000000000000000001eff7ff
  | 0, 13 => 0x3defdffefffff0000000000000000000000000000000000000000000000000003fb7fea355ab50000000000000000000000000000000000000000000000000001611780bc03e0000000000000000000000000000000000000000000000000000146d59eacf1ef00000000000000000000000000000000000000000000000000000ec03e25f3ff0000000000000000000000000000000000000000000000000003ffeeeb775eb50000000000000000000000000000000000000000000000000000003dfe01fbff00000000000000000000000000000000000000000000000000029ee87f43fc1f
  | 0, 14 => 0x3fd8201ffa4000000000000000000000000000000000000000000000000000003ffc201fff4000000000000000000000000000000000000000000000000000003ffffffdbaf5a00000000000000000000000000000000000000000000000000039cb9740008000000000000000000000000000000000000000000000000000000003dfe000bff0000000000000000000000000000000000000000000000000001611780bc03e00000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000003fffb75775c00
  | 0, 15 => 0x2da6ceb675eb50000000000000000000000000000000000000000000000000003fffb75ffff5a0000000000000000000000000000000000000000000000000000002cca0008a500000000000000000000000000000000000000000000000000000ec03e01f01f0000000000000000000000000000000000000000000000000003f12a41fe0c000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fdbff41008000000000000000000000000000000000000000000000000000003fdbff5ffaffa
  | 1, 0 => 0x3ffc23ffff41f0000000000000000000000000000000000000000000000000003ffd315fff54a0000000000000000000000000000000000000000000000000003ffffc1ffffe00000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffb75fffc000000000000000000000000000000000000000000000000000000003dfe000ab50000000000000000000000000000000000000000000000000003fffffe99ab5a0000000000000000000000000000000000000000000000000000003dea000bf5
  | 1, 1 => 0x3fb4201ff540000000000000000000000000000000000000000000000000000039c8001cba4000000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000003ffeeebfffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe355ab50000000000000000000000000000000000000000000000000003ffc68bfff4a50000000000000000000000000000000000000000000000000000634200345000
  | 1, 2 => 0x16fd7bebdf3ff00000000000000000000000000000000000000000000000000000ec03e01a01a0000000000000000000000000000000000000000000000000003fdbff5dbaf5a0000000000000000000000000000000000000000000000000003fb6eebff5eb50000000000000000000000000000000000000000000000000003ffc20bfff4050000000000000000000000000000000000000000000000000003fffffe1008000000000000000000000000000000000000000000000000000003ffc22bfff4150000000000000000000000000000000000000000000000000003fdbff5ffaffa
  | 1, 3 => 0x3fffb75ffff5a0000000000000000000000000000000000000000000000000003fb7febff5ff50000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffffffc0000000000000000000000000000000000000000000000000000000a402a0150150000000000000000000000000000000000000000000000000003fb7febff5ff500000000000000000000000000000000000000000000000000012fd33e99f15f0000000000000000000000000000000000000000000000000003ffeeebfffeb5
  | 1, 4 => 0x2fb6eeb775eb5000000000000000000000000000000000000000000000000000042448a2450a50000000000000000000000000000000000000000000000000003ffeec1fffea000000000000000000000000000000000000000000000000000039ef97fcbff5f00000000000000000000000000000000000000000000000000000c803401a01a0000000000000000000000000000000000000000000000000003fffffe11f81f00000000000000000000000000000000000000000000000000000ec03e01f01f0000000000000000000000000000000000000000000000000002902841420c00
  | 1, 5 => 0x3ffc23ffff4000000000000000000000000000000000000000000000000000003f13fc1fe0fff00000000000000000000000000000000000000000000000000016fc200bdf00000000000000000000000000000000000000000000000000000000028400008000000000000000000000000000000000000000000000000000002fb6eea1008000000000000000000000000000000000000000000000000000003ffc6abfff6b5000000000000000000000000000000000000000000000000000063468a3450a50000000000000000000000000000000000000000000000000003f13fc1da0f40
  | 1, 6 => 0x2da6cea0008000000000000000000000000000000000000000000000000000003f13fc1520e000000000000000000000000000000000000000000000000000003ded5bfeff7ff0000000000000000000000000000000000000000000000000003f13fc1fe0fe00000000000000000000000000000000000000000000000000003fffffe1008000000000000000000000000000000000000000000000000000000003dc0000be00000000000000000000000000000000000000000000000000003f13fc1760ea00000000000000000000000000000000000000000000000000003f10201da0400
  | 1, 7 => 0x3fffffe1008000000000000000000000000000000000000000000000000000003ffd7bffff7ff0000000000000000000000000000000000000000000000000003ffffff520c0000000000000000000000000000000000000000000000000000029028400008000000000000000000000000000000000000000000000000000003fffffe110a100000000000000000000000000000000000000000000000000003ffc2017754000000000000000000000000000000000000000000000000000000000001eff7ff0000000000000000000000000000000000000000000000000003fb7feb775eb5
  | 1, 8 => 0x3900001ca04000000000000000000000000000000000000000000000000000003f13fcbfe0fe50000000000000000000000000000000000000000000000000003fdbfc1dbac0000000000000000000000000000000000000000000000000000006fc6be35f0bf00000000000000000000000000000000000000000000000000000ec03e000000000000000000000000000000000000000000000000000000000167d79ebcf1ef00000000000000000000000000000000000000000000000000016fd7bebdf3ff0000000000000000000000000000000000000000000000000003f37fcbfe5fe5
  | 1, 9 => 0x16fd7be100000000000000000000000000000000000000000000000000000000125931498a14a0000000000000000000000000000000000000000000000000003f13fc1fe0fe00000000000000000000000000000000000000000000000000003fffffffe0c000000000000000000000000000000000000000000000000000003ffeeea1008000000000000000000000000000000000000000000000000000002da40016754000000000000000000000000000000000000000000000000000002da6ceb675eb50000000000000000000000000000000000000000000000000003fb7fea100800
  | 1, 10 => 0x2102001000000000000000000000000000000000000000000000000000000003ffffc1ffffe00000000000000000000000000000000000000000000000000003f13ffffe0fff0000000000000000000000000000000000000000000000000003ffffc1fffc000000000000000000000000000000000000000000000000000003ffd335fff75a0000000000000000000000000000000000000000000000000000003dfe000bff0000000000000000000000000000000000000000000000000003fffffe1008000000000000000000000000000000000000000000000000000003fffffebdfbff
  | 1, 11 => 0x3fb6eea1008000000000000000000000000000000000000000000000000000000000001ee07e00000000000000000000000000000000000000000000000000003fffffe100800000000000000000000000000000000000000000000000000000125931498a14a0000000000000000000000000000000000000000000000000003d03dc1ee0fe00000000000000000000000000000000000000000000000000003f5bfd5feafea0000000000000000000000000000000000000000000000000003fffffe340aa00000000000000000000000000000000000000000000000000003ffc68bfff4a5
  | 1, 12 => 0x3ffffff530e100000000000000000000000000000000000000000000000000003f13fc1fe0fe00000000000000000000000000000000000000000000000000003fffffffe0fe000000000000000000000000000000000000000000000000000016fd7bebdf3ff0000000000000000000000000000000000000000000000000003f13fc0340aa000000000000000000000000000000000000000000000000000000ec03e01f01f00000000000000000000000000000000000000000000000000006106803400a00000000000000000000000000000000000000000000000000003f37fcbfe5fe5
  | 1, 13 => 0x16fc6aabdf2b50000000000000000000000000000000000000000000000000003fdbff5ffaffa00000000000000000000000000000000000000000000000000039cb975cbaf5a0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003da7debef5ff50000000000000000000000000000000000000000000000000003f11781fe07e000000000000000000000000000000000000000000000000000039cb975cbaf5a0000000000000000000000000000000000000000000000000002902841420c00
  | 1, 14 => 0x3e00001f0000000000000000000000000000000000000000000000000002f12ec1760ea000000000000000000000000000000000000000000000000000002102001000000000000000000000000000000000000000000000000000000003f13b41da0f400000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffe100bff00000000000000000000000000000000000000000000000000006b46aa3552b50000000000000000000000000000000000000000000000000003fffffe11f81f
  | 1, 15 => 0x2450a500000000000000000000000000000000000000000000000000000ec03e01f00000000000000000000000000000000000000000000000000000000ec03e25f0bf00000000000000000000000000000000000000000000000000039cb975cbaf5a00000000000000000000000000000000000000000000000000000011140003ff0000000000000000000000000000000000000000000000000003f13fc1da0f400000000000000000000000000000000000000000000000000003ffc201fff7ff00000000000000000000000000000000000000000000000000039ef97fcbff5f
  | 2, 0 => 0x2deecff67febf0000000000000000000000000000000000000000000000000003b13b41da0d40000000000000000000000000000000000000000000000000000394b955caad4a0000000000000000000000000000000000000000000000000003f13fc1fe0fe00000000000000000000000000000000000000000000000000003fffffe10094a0000000000000000000000000000000000000000000000000003f13fc1fe0ea000000000000000000000000000000000000000000000000000039cb975cbaf5a0000000000000000000000000000000000000000000000000003fffffe10081f
  | 2, 1 => 0x3dec001eff400000000000000000000000000000000000000000000000000000002400a005005000000000000000000000000000000000000000000000000000125931498a14a0000000000000000000000000000000000000000000000000002da6ceb660ea00000000000000000000000000000000000000000000000000003ffc23ffff41f0000000000000000000000000000000000000000000000000003ffd7bffff7ff0000000000000000000000000000000000000000000000000003f10201fe04000000000000000000000000000000000000000000000000000003ffffff520c00
  | 2, 2 => 0x3f93fe1ff0ff000000000000000000000000000000000000000000000000000000ec03e01f01f00000000000000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000000029ee87f43fc1f0000000000000000000000000000000000000000000000000003ffd7bffff7ff0000000000000000000000000000000000000000000000000000000001eff7e00000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000002400a005005
  | 2, 3 => 0x16fd7bebdf3ff000000000000000000000000000000000000000000000000000063468a3450a50000000000000000000000000000000000000000000000000003ffc2015204000000000000000000000000000000000000000000000000000003f13fc1fe0fe00000000000000000000000000000000000000000000000000003b13b41da0f400000000000000000000000000000000000000000000000000003fdbff499ab5a0000000000000000000000000000000000000000000000000002f36ecb765ca500000000000000000000000000000000000000000000000000004ec4be25f2bf
  | 2, 4 => 0x16fd780bdf3e000000000000000000000000000000000000000000000000000000000014204000000000000000000000000000000000000000000000000000003fffffe98a94a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003f5bfd41008000000000000000000000000000000000000000000000000000003fffffebdfbff
  | 2, 5 => 0x2da6ceb430e100000000000000000000000000000000000000000000000000000000000adf3ff0000000000000000000000000000000000000000000000000003fffffebdfbff0000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000016fd7bebdf0000000000000000000000000000000000000000000000000000002da6cc1675ea000000000000000000000000000000000000000000000000000012593141000000000000000000000000000000000000000000000000000000003fffb41ffff40
  | 2, 6 => 0x1f01f0000000000000000000000000000000000000000000000000003983961cb0f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002902841420c000000000000000000000000000000000000000000000000000003ffd7bffff4000000000000000000000000000000000000000000000000000003ffffffffffff00000000000000000000000000000000000000000000000000016fd7be3552b50000000000000000000000000000000000000000000000000003defdff675eb5
  | 2, 7 => 0x125931498a14a0000000000000000000000000000000000000000000000000003ffffff530e100000000000000000000000000000000000000000000000000003fb7fc1ff5fe00000000000000000000000000000000000000000000000000003defdfe0008000000000000000000000000000000000000000000000000000003ffea61fffe1000000000000000000000000000000000000000000000000000012113009801400000000000000000000000000000000000000000000000000003ffffc1fe0fe0000000000000000000000000000000000000000000000000000104911488a14a
  | 2, 8 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000002deecff67febf0000000000000000000000000000000000000000000000000003bdbb75dbaf5a0000000000000000000000000000000000000000000000000003ffffffffffe0000000000000000000000000000000000000000000000000000000048a0000a50000000000000000000000000000000000000000000000000003ffd781fff7e00000000000000000000000000000000000000000000000000003b5bb55daad4a0000000000000000000000000000000000000000000000000000002cea000ab5
  | 2, 9 => 0x3ffd7bebdf3ff0000000000000000000000000000000000000000000000000003ffffffffaffa0000000000000000000000000000000000000000000000000003dcbdf5efaffa0000000000000000000000000000000000000000000000000003fffffffffeb500000000000000000000000000000000000000000000000000000015be0003ff0000000000000000000000000000000000000000000000000003fffffffe0fe000000000000000000000000000000000000000000000000000016b57aabd53f50000000000000000000000000000000000000000000000000000003dfe000800
  | 2, 10 => 0x800200102100000000000000000000000000000000000000000000000000003f13fc0bc0be00000000000000000000000000000000000000000000000000003f93fe1ff0ff000000000000000000000000000000000000000000000000000029828600008000000000000000000000000000000000000000000000000000003ffd315fff54a00000000000000000000000000000000000000000000000000010011008803400000000000000000000000000000000000000000000000000003ffffffdbaf5a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 343 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 343 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 343 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 343 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 18
  | 6 => 91
  | 7 => 53
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd35eb63795e02aaa8f953194849cacc87a92909872da899c578660e84e00feac39b0af1225b9ef701688927f160e0d1c0fce16a20e1b94310adde11d097748b2086168130109bb66
  | 6, 0 => 0x66023419650679ec64dc58745e1792275bd527465a2cc3f4564bdcd3557be909540d75f753970991520d5c244d168c354c70991f4c3713e34bfbcd8a46f8474e4242c99840fb2d0a405b72513f313b653d7b1e3a3d32097739c18569371fff313663445d351c61e8344e166f332ee49d32dfd22e30b17a1b2da362162c25485b2b42fd002ad82ba3293a4a232629066922c6c562223769d32139939a1fbbaa661e8569621db48e521a3d0b5f19b9c8681780280517384bbd1658ec5615459a9611418fe40d7be6840ce919930c5be1980c39e7af073fa10a06a5dad80685ff1b0644bf33058d1e990467551603ea3e740306fda90253d81a01766d8100f8abef
  | 6, 1 => 0xe458c67cdcf7b9f8d11892cec6d23c35b8852f28b574c2ceb04cf30cb03b1c5facd99b96aa9730b5a7bee4c19ed62931975ed5789347c9398f1d7bc088d605127ef04ed37751c4e175d13e9271c71b6c6ff442ca6fbc78d96e4243826cd0204069904ec9684ea6b86624a083
  | 7, 0 => 0xddc8da88da5e734eca94fea2c08ae272a3dc3944a07a6a93911bcb618ff96af685a3bc0f6986998d61b0ce8d603fd0126001d5a758871ddb563d6c9d55e7a0d650d632f74e31041e4cfebf194b8b4c2a4b550f714433319842d860fb40fd5c893f1911403c05e1c63b9517d9375c328c3578c84e2cbbaac62870b3da2563fe1925029ba323bebf211e08fcca1dbf2e791c91f0b51957081117a485a0167ebc1d161ad833147387c8126595bb122bc8a90f52f7e70d16e72c0c0c577e0ae68dfb07f8bba505a02dba03490f6b0346c6ec0122554d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10c100000000010c100000000010c100000000010c100000000010c101000000010c101000000010c101000000010c100000000010c101000000010c100000000010c101000000010c100000000010c100000000010c100000000010c100000000010c100000000010c101000000010c101
  | 6, 0 => 0x10000000000001000000010c1000000000000000000000010c100000000000000100000000000010000000000001000000000000000000000000000000000000000000000010c100000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001
  | 6, 1 => 0x1000000000000100000000000010000000000000000000010c10000000000000010000000000000000000010c1000000000000000000000010c101000000010c101000000010c1010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000010c10000000000000000000000000001000000000000100000000000000000000000001000000010c101
  | 6, 2 => 0x10000000000000000000010c10100000000000000000000000000000000010c100000000010c1000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000010c10000000000000010000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x10000000000000000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001
  | 7, 1 => 0x100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 108 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 466 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 466 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 343 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 343 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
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

def target (x : Fin 6 → Bool) : Bool := (16909020613118044328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75506__k10_aux

theorem PEqualNP.Outside.V_meta_75506__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020613118044328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909020613118044328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75506__k10_aux.upper, PEqualNP.Outside.V_meta_75506__k10_aux.lower⟩
