import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126299__k10_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff0000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffffff00ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xff5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff5f005f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xc0c05f5f5f5f5f5fc0c05f5f5f5f5f5fc0c05f5f5f5f5f5fc0c05f5f5f5f5f5f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00005fff5f005fff00005fff5f005fff00005fff5f005fff00005fff5f005f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc000ffffff00ffffc000ffffff00ffffc000ffffff00ffffc000ffffff00ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffc0005fff5f005fffc0005fff5f005fffc0005fff5f005fffc0005fff5f005f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 0), (8, 24), (48, 16), (40, 32), (48, 32), (40, 56), (48, 56)]
def r1sG : List Nat := [8, 8, 48, 40, 48, 40, 48]
def r2sG : List Nat := [0, 24, 16, 32, 32, 56, 56]
def mpG : Nat := 0x7f
def pool6G : List Nat := [44152934891520]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f2a2b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e3362
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (9, 1), (5, 4), (12, 4), (8, 24), (9, 25), (12, 28), (13, 29), (21, 17), (21, 20), (21, 29)]
def r1sG : List Nat := [8, 5, 9, 5, 12, 8, 9, 12, 13, 21, 21, 21]
def r2sG : List Nat := [0, 1, 1, 4, 4, 24, 25, 28, 29, 17, 20, 29]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa8c5084c
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030308888888b3330000cc00cc020202020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9af4ee001f5f0a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd98b46fe09e0900
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

namespace S_55
def pairsG : List (Nat × Nat) := [(5, 1), (7, 3), (5, 4), (7, 6), (48, 16), (21, 17), (49, 17), (50, 18), (23, 19), (51, 19), (21, 20), (52, 20), (23, 22), (23, 55), (48, 32), (37, 33), (49, 33), (50, 34), (39, 35), (51, 35), (37, 36), (52, 36), (39, 38), (39, 55), (50, 54), (51, 55), (52, 54), (53, 55)]
def r1sG : List Nat := [5, 7, 5, 7, 48, 21, 49, 50, 23, 51, 21, 52, 23, 23, 48, 37, 49, 50, 39, 51, 37, 52, 39, 39, 50, 51, 52, 53]
def r2sG : List Nat := [1, 3, 4, 6, 16, 17, 17, 18, 19, 19, 20, 20, 22, 55, 32, 33, 33, 34, 35, 35, 36, 36, 38, 55, 54, 55, 54, 55]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcc5bfe034766139
  | 4, 0 => 0xf3b20506e6e3f37de575418f9e30426f9d33653c2579fb2e2410a9b11abda9cc10e614c708e2f8b20609f4f7
  | 5, 0 => 0xfc6186b5ef93752ca5e2e6eb9d33653c8c2a344e2cc02b60236d2b7b2352f7d611927a610eb976a6
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033f000f000f000f0aa00aa00aa00aac000c000c000c0a000a000a000a0ff000000000000f000a000a000a0cc00cc00cc00cc
  | 0, 1 => 0x55005500550055ff00ff00000000ff000000ff00000000ff00ff00ffff00aa00aa00aacc00cc000000000f000f000f000fcc000000000000
  | 0, 2 => 0xff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x441988203
  | 4, 0, 0 => 0x1180f4118034734834300ac4118054588c04119454100a94119054118a74118854
  | 5, 0, 0 => 0x1cd301eae698035734c02a80460151a2300aae699455734054ab8c02c15cd314eae698855
  | 6, 0, 0 => 0xe698055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc31cc75cf4bd2faddb76f0c4310a8d4b52ff2b4ad0cf4bd2f3ce338a
  | 0, 1 => 0x5224890fffcad0f2b7ff00d4b52ffffffff3ce028030b42d030a0280
  | 0, 2 => 0xd4800f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31cc75ff03c0ca8da363fc03008a802000f802000f802000fce338a
  | 0, 1 => 0x5725c9cfffe000f803ff007fdffff8da363fce200000fc3f3f802000
  | 0, 2 => 0x7fc00f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (9, 1), (5, 4), (12, 4), (8, 24), (9, 25), (12, 28), (13, 29), (48, 16), (21, 17), (49, 17), (21, 20), (52, 20), (21, 29), (40, 32), (48, 32), (37, 33), (41, 33), (49, 33), (37, 36), (44, 36), (52, 36), (40, 56), (41, 57), (44, 60), (45, 61), (48, 56), (49, 57), (52, 60), (53, 61)]
def r1sG : List Nat := [8, 5, 9, 5, 12, 8, 9, 12, 13, 48, 21, 49, 21, 52, 21, 40, 48, 37, 41, 49, 37, 44, 52, 40, 41, 44, 45, 48, 49, 52, 53]
def r2sG : List Nat := [0, 1, 1, 4, 4, 24, 25, 28, 29, 16, 17, 17, 20, 20, 29, 32, 32, 33, 33, 33, 36, 36, 36, 56, 57, 60, 61, 56, 57, 60, 61]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b32c16
  | 4, 0 => 0xdbb8176dd9e8b95ca457753f9246903e8eb4dc3a
  | 5, 0 => 0xc6921eaf7a5c6096788d028530ead9671269e6c3
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888033003300330033cccccccc00000003333000033330000cc80cc80cc80cc83333000033000000cc00cc00cc00cc02020202020202020
  | 0, 1 => 0xccc0ccc0ccc0ccc33333333330033000000cccc0000cccf030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0xa410451094218745406454314
  | 5, 0, 0 => 0x54104a4187551879554876554b175
  | 6, 0, 0 => 0x541875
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
  | 0, 0 => 0xaa3cba9de16df82bfffd50078497e008f6dabffe124a8003d240fac412550a
  | 0, 1 => 0xcfedebfffffeafd43db40ffe672759a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa1c9a8c01fef87ffffc0007f807fe0ff0083c1fe010783fc020f044004100
  | 0, 1 => 0xffe0e3f1ffff078003fc00fe6707198
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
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
  | 4 => 5
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd98a08a495e2d1e06aff788d574a9bb13392b8f3
  | 5, 0 => 0xf5eee4dae335c3d3782e51cd76e6845d653667d8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2008000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x104
  | 5, 0 => 0x222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (12, 4), (14, 6), (8, 24), (10, 26), (12, 28), (14, 30), (48, 16), (50, 18), (52, 20), (40, 32), (48, 32), (42, 34), (50, 34), (44, 36), (52, 36), (46, 38), (40, 56), (42, 58), (44, 60), (46, 62), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
def r1sG : List Nat := [8, 10, 12, 14, 8, 10, 12, 14, 48, 50, 52, 40, 48, 42, 50, 44, 52, 46, 40, 42, 44, 46, 48, 50, 50, 52, 52]
def r2sG : List Nat := [0, 2, 4, 6, 24, 26, 28, 30, 16, 18, 20, 32, 32, 34, 34, 36, 36, 38, 56, 58, 60, 62, 56, 54, 58, 54, 60]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7206b9db67b965ce
  | 4, 0 => 0xe82e4f5be5bd5543be07aded7a26ff07245484f81877df1507d00458
  | 5, 0 => 0xc46b2382b88e7d9f85d3f3cd6c8278805e1e4c771c67ee0b1a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab4141414141414142222222222222222555500005555000080808080aaaaaaab5554000154000002a802a802a802a804040404040404040
  | 0, 1 => 0x15511551155115512aa02aa02aa02aa00000555500005555aaaa000000000001555555540000000002a802a802a802ad555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x41332103
  | 4, 0, 0 => 0xa4d14a10c44b104a4094841044107421654
  | 5, 0, 0 => 0x841655416575a165c50a41044b1655a4e165a46595
  | 6, 0, 0 => 0xa41655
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
  | 0, 0 => 0x1ff8ce1330d531557c1570004401fff055c001f547f8220088
  | 0, 1 => 0x6fbabfc1f547f83ea8fff82ae01ffffc03e0ab807ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffface1331d531557fc07f05440fffff003c2be00782a20088
  | 0, 1 => 0x1ff98bebff007c003f80fff80001fffe00141ff87ffff8f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 4 => 5
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffa6a47f69fd633456da70553882c7d00e357590
  | 5, 0 => 0x9e7b792b5162753543894f77188d805d0c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (9, 1), (10, 2), (7, 3), (11, 3), (5, 4), (12, 4), (7, 6), (14, 6), (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (13, 29), (14, 30), (15, 31), (48, 16), (21, 17), (49, 17), (50, 18), (23, 19), (51, 19), (21, 20), (52, 20), (21, 29), (23, 22), (23, 31), (23, 55), (40, 32), (48, 32), (37, 33), (41, 33), (49, 33), (42, 34), (50, 34), (39, 35), (43, 35), (51, 35), (37, 36), (44, 36), (52, 36), (39, 38), (46, 38), (39, 55), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 56), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 54), (52, 60), (53, 55), (53, 61)]
def r1sG : List Nat := [8, 5, 9, 10, 7, 11, 5, 12, 7, 14, 8, 9, 10, 11, 12, 13, 14, 15, 48, 21, 49, 50, 23, 51, 21, 52, 21, 23, 23, 23, 40, 48, 37, 41, 49, 42, 50, 39, 43, 51, 37, 44, 52, 39, 46, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53]
def r2sG : List Nat := [0, 1, 1, 2, 3, 3, 4, 4, 6, 6, 24, 25, 26, 27, 28, 29, 30, 31, 16, 17, 17, 18, 19, 19, 20, 20, 29, 22, 31, 55, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 38, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 56, 57, 54, 58, 55, 59, 54, 60, 55, 61]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 178
  | 6 => 886
  | 7 => 466
  | 8 => 37
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde6467aaa032ed95
  | 4, 0 => 0xf971583ce7fcae4fddd785f7c4cc54bfbf65ae5fb971158eb873e922a402c1a39a03c1d18a0595238563c61b74744fe06f1440bd68924ed659357073472ade7d2cd5a47e2971ed7c28fa1d6922a5365e18f776da
  | 5, 0 => 0x623f1e8460cb80c55fb4f7fa5c0641125bf78cf65bd2eb035adda549550633e5538384be5237ea604f5334c24dc9dc314dad4c064d0c71ff4b80002a4acc91af48c5fe804732ae35472e3aed4613cc77457a831344f944f143e8526141d721363fc39ad53f4715593f34914c3929e07b378ad5923668653034284ba3334931653292b27f3252e6123181c7a82e9ea1332c91b8a32aaf4d0b28b769e8283a6a40237bf37b22f3d7d71f6e19ad1e3bab351dfdb0ca1dcdce3c19c96af01935ed7e192f58f217e1aa72161337371592150612fc2563114a7c761038837e0f7464680e27b1d90bd8c4a209c4cfb108e615d0084b53da0531abd004cba6f6047cc547
  | 5, 1 => 0xc699a5bcc2d2c62bba1e5058b8adf1a7b86f99d5b84a0dbdb7c4c3a2b6a5a0ccaa257c9ba9c8f6caa6210be2a5ea809da5712279a2ff1743a2f6fb60a205a516a18a8dc49c467eca9ab42f5a99d0230d973bf079967c8d99961a728f95a52cd593c90e1c931ab426919da057915b2dac8f4176b68ebb2d368cc3f5378be2c4788b2872c78b06725b89cec51f89157e71859ec8578161385280bd6f0d7f9995d379c09fc0798bdc047868313d77ddcc997273986c70efef1870722d86704c6c2f7005174b6f5970966dd313986c3a03826a1be4ca689a2ace6878e90d6812d7af6789226a65a2d58664e678cb643b9a85642b906a63d8de4c63ccbd78624d47bc
  | 5, 2 => 0xff6c489cfda168b5fd9985c7fd6d006efb58ad8ffaf0f8ddfa7964f2f994d82df971583cf901b91bf890bc42f8626b61f64742c3f598f5c6f459cae1f3bfb647f2f32c7cf1bb7367eaeebc49ead4e6a9e8c373b1e7a09fb8e66e9193e50cece6e3de8221e2fe76c6dd3807dcdcd125e5da5b8218d992c384d96da2a2d8a3d658d879ba12d7a7cbfbd76514f5d6a0d9e0d66b50bed6676a7fd48880c0d416b356d31e68d0d2d94a41d2139df5d1feb649cfd422c2ceddf3bdcc64bf58c8c4f363c6ea809dc6cda718
  | 6, 0 => 0x10737b16104952b1103245fd1008d51b0fbcb5210fa0db7e0f67e1840f47b66e0f349b870f00f3070ed71dbf0eae305b0e7d04180e5c2def0df4e02a0d5e83790d403b2c0ce3e45e0cd8b7280c95bc360c7b64530c31d84c0c3154750b1419d90b0dcc500a82b961099bd7f7097f4255097b23d30961bc49093090060923a497088b9c370846175407793dee074d7544074099ab073b438306e9915a06e984f906de02a206959212068b2e44064fcace063a013b0635ff2f05fe04c005c64e660546d8410532601b04d5329403ff13a503413e15027e3da6019d10e7019ba0cd01925d2d00ffd44100e71d0200d4b60800bbc01500774568005cc4350010041b
  | 6, 1 => 0x2144933e214225a9213414202127453220a75a5120898638206dd0c020179d6d20120eaf1f72ef9d1f1596051dfc4fb01d65fdf71d5f696b1bcba7ce1bb968751b59c8011ae554351a81704b19705f181923c09e18f0e8f318aa709518a2887018917f9417ce1ffd1783d36c170095b516fc533b16cb6dcc16432b4616133737157a8cef1555492d151036a014d68799146893f71427970b140f1f9013f3a5fb13c04fec13b1fbd813a474e1137b125a13678a1a134b7b4812e6d71512d3002612cb0a3212b7be2112b435d81279b51d125ff48c1257c25211e2304811c7d86511aacc6811a380921182c6e9116a643910f7781810ef39b0108dfb001089dc7e
  | 6, 2 => 0x3216e77831c8f456317c9ec0317940ed315ded4a31046c4930d6f4ba30c1c91c30362fee3009f7842fe8570e2fcb4fee2e8223a12e6800422e3e0f752dddf23f2d7eac952d7a8e132d7a0e552d4129642c7320b82c03c04f2bd255c32bc998c72bba6ef62bb595f62b4cdf842b3aadc32ae868082a88a46f2a6a88422a4f350e2a1cd3222a0c15eb29f5b39e29ea1d3828b9c5e428afa33d28563424281d34a2281b22012818b9f227fe7de527ddc81b27bf349027460f3826135ace2611b74125999f732591c76d258736912492409523e9320223c61433230fdbf722fbe34522e5baf622b2720922abdd7d223789d62208915721dc168d21d8207721680a19
  | 6, 3 => 0x495345634946b3ee48b115d74841b78d47a44d3947a37985479f3f22476d8aaf472212fe46f8474e465d31f045eb319d45c9f62a45b290b44526af724520e79744b15a2043d02961437fbfdf4364a1c542f3d74442ed723e428dfa8a424d1f39421a0a0b41b346d841a1873d41a0c99f4102e35a40f7739340d12eb84020a97c401eb5d23efb16aa3eba6e693d232ade3cba1b743bc9a6543b76d40c3b58b3da3b4c225a3abfe1d03a4b0d2c3a0f068b395f96ae37ec5dff3779d32e373bd8c336f0090f36e6415536c2c2f8364194093582312934cc972734bd92e33459aef93385f82633489dc6332a665132ceedf132c927a1329818b0328a393f322057b6
  | 6, 4 => 0x5bc465f75b45a6f85b3b43035b10ffe25acdebae5ac1f24f5a8a78315986b0215977f2ad5936445e58cfb94d58c2049758bcfd235896ffd4589284515884663f583b4ab5578794ff5729d0915708dc3d56cae1d256ca67325697767c5532c42f5504556a54f4c9c45433e3b35383453b534184d65325557752969bf852475807522c2f2951dd5c7f519b213d518ce16f50fc577850891df250884a3e5069a20a4fb9d9364f5a6fd74f0c24e24ed4e51a4ec6e29e4ec2c41c4e240b844e07d7784df51dde4de987784d945e0f4d8440ef4cf60ef94cea2c554c95158d4c80697b4c2af8504b976b174b08190f4af290644ae5e9754a81d6d94a64601949b1cb3f
  | 6, 5 => 0x6ff36b346ff228d76fb620936fb2288b6f3d53e76f3596386f2dc9df6ed9c95b6e804f296e75a4716dc602b76db1357f6da2f8dc6cc1acb76ba3b7796ba2e3c56b20171a6b174bdd6a74f2846a4ef8b06962f98c695d3f9f68c6df4d68c3f77f689eda76686baafe684231306840fa7b67cd5c8c6740f29767007b7966ecd00a665941746623651666011a2b6582c59d6512b9a965033ab064be2823645a29d46410cb8d6377836d6332a034631e29346309723662ef45bf62b9d8a961e6938761e23afd61a2aea66175c9e8608a315c605add0760554c08603fc11b6036518b6002fb7c5f0db5c25efeee205e5c21de5de6afa45dd99a7d5da720d15d3f85e3
  | 6, 6 => 0x825b8c1e81d852c781b71106819b4b08817776b08150ffa880da6c5c805187f78044847380004ef87f80bf6f7f488fe57ec15c8f7e24a0c47dbbec7d7d79c27e7d33fe487d1706457d0bbd367c91ee917c56d6f57ba061757b5f831c7b59935b7b4534457aca4c127aa4523e7a2be2bb79b8531a796125a878f4340478c1b50e7873463277e6af7977dda368771b7e3f76ad33d276494fe8762b996975c406ed75a67d707558943e7508c42d74f24ecd747c7ca87452eaad74391d8f736c6ac373449f4d733b1c337260638c723ff342722375c47203241171e57b5971deedd171c71b6c71c4cc3f71a9c5f071a64ce871020f3f70f57a3e706fc19e700ee913
  | 6, 7 => 0x943d66309419aea493ff390693f1ac0093c13e9b936babcd935f6e719330a6df932db16292c559d7929202fc9248e7019215f581920a199591a659369180cfe591111a2390f405b090c116f790acb6159012d4f18f648a5d8f3682d48f2a5d038edd0e6d8e8e3ec98df030338d7ea7078d458eea8c50b5c68bbd288d8b9e262d8b5be9dd8ac8737d8ac1d5438a7a9db88a35d061898a942888d089a888bd92638899f4ab884e9b20882c496a8770d7cd87113b918680830a8651b21b85f83db485edce3185ca16a585bc2eb185a96e108534d0798498e7e784959beb844d313284075be383f9f3438387d6b48341e6cc82d4c35882b5bd1a829ec21482771924
  | 6, 8 => 0xa5ba9e3da55069e8a538771fa508d569a4e8a56fa4ca2c92a4374f60a40b2af3a406231da3d677a9a3aa8a42a3625f11a2ed06e0a2dae39ea218a61ba2012ffda1d72d82a1ba73caa190e44aa172db3aa0fdb8f1a0c6eeada0768f439fa8567c9f67cab99efdaaf79ea6c2f29e6db1d39e2dbe589dfea5d09db3a9d39d7d5d449ca60f549c7f14889c72a3fe9c18e74f9c12821b9c029e899bf37fbb9bdd91c59b888dd49b6f6d719b6c00f29acff7469aac9e129a4a830899428cac99179fc898999b3d9881a2f8985f075a98075cab979205af97680ef1974ac49f965fcdcc964d97429611883f95fec79e956a23b695645720955f4903946f1f6a9466acaa
  | 6, 9 => 0xb800ff14b7c0a8dbb755732cb72d1ba2b6a1d94bb58dd0adb530b720b4fd6111b4f3272db4081b57b3b7b89fb30e4b06b2e091b7b257ffddb1e5eeacb1678315b13c9edfb12de8efb0ef1e04b09b9061b0621298b0502006b04fd04ab03b1c5fb0380c7aaf9d906daf3e270eaec5b68eae7a07f8ae6c4ac7ada8c966ad781546ad5eb34bad37729cace6fa5faca8fff4ac97f798ac472fcaac2bb3aaab556cbaab42051eaade6832aa9955a5aa92669daa511c5ba9f7a7f4a9cb115ca99d6bb8a8ca7341a87daad0a84c9b72a840ecfda826a19ea7c7f8c0a76b4f4da750f76aa73aa27aa73683f8a6d7c214a6a044a0a683c8d2a6768364a6666860a5c30355
  | 6, 10 => 0xcdbb6a21ccd15045cbebef7ccb975c33cb1f6282cb1a9116cac9b635cabb7e98ca89ae5eca33ecfcca285eb4c9a2d3f7c99e851bc994d17bc975cf1bc9608ab0c8b38556c85246a6c8357b33c825e867c8245fddc7b113c3c71ebc80c6fd89a6c603f258c6033fdbc5a95da4c58610aec552ba9fc3cfe6a2c393d79fc38116fec363a494c34137aac338e592c29dc0a1c2689bffc1f001dbc1bade27c1b27198c1b2349ac1b1a64ec18412e0c1438dfbc12724e6c0be033ec0b000c2c0481d0bc038b8c3bfb71b14bfa4fd38bf28a896bd661093bd1f10b9bc352359bbf4d41bbbc56270bb61a7a0bb1e1937bae5b377ba77465cb9720104b8ce435ab83b910e
  | 6, 11 => 0xe19b46afe13a07ffe112c699e0a73a57e064be65e0431105dfd7cdb5df235095debf9339de8b9291de50c2b5de3a34dcdd9db31bdd3e646cdd0a9b62dd006a01dc490a41dc3aed60dbfcf2f5db68c271dae9d0aadad0ea59daaa069cda2b4f54da167963d96efa81d90b1697d908dee4d854acfdd7d5d77dd7c8ad1bd752e334d73b93ffd7388db2d71c8b9dd7095abad6eadf25d6dffbf7d6bdd26dd5bb2f15d5ba5b61d5a7be24d58fe12cd55324bed44946e2d42ff5c3d404333bd3731a90d31fcf2ad2fc80cfd2df8177d2b65212d1ec19a0d1adc1ced198560fd18835b6d1256833d1235267d1135cccd0670528cefa6696ce870f6dce0e7390cdd4c751
  | 6, 12 => 0xf2954e0df2099ea7f1f0a03df17b22aff1173ec5f0e5f3f4f0aa7ab3f0a33ceef075def2f0666687efa703a7efa59278efa50aa1ef4126b7ef1eccc2ef0c7ce6ee58d852ee090b10ed54db4fed454e83ecb2ef96ec7303baec452a34ec17723aebdf6ba9ebcaee61ebc3691beba1713eeb2c0789eaddda93ead6fa12ea848cfaea801768e9d685d0e9bd6125e9a4e07de80e929ae7bd32ace7acdd39e78de740e6ae2921e6882431e5ee6b45e5e53abae5b1cf64e542f83be5243a57e50d3a86e4df89c8e4bd6d7ee4af6b02e47f1d8ce430e869e3d806a3e37a1297e37528b8e310200de30baba0e3031430e2ea272de2de9862e29627d2e261e16ae23ff47f
  | 6, 13 => 0xfffc5d35ffbd4d89ff66d6c4ff63888bff4b81f0fee65ea4fee319e4fe9be3d6fe95ac2cfe761a01fe55c591fe381f96fddb6aadfdc1c2cafd90beb6fd3c3ad2fd31c994fcb5304ffc9a83c2fc927bdafc6939e5fb3db981fb37f7f2fb0be4a2fad88e93fa3c0438f9e348d9f98f4b6cf918cd3ff9127ccbf8bbbf39f889db5af7f58802f7efc6c0f7ae6cc1f7a592b9f7a30fe6f721f635f6e2da10f643c4d3f60f4ddef5eb83e0f57993e5f570f4d8f5708424f524d273f4f17eb3f48641f7f41d9398f391c7f5f308600ef2eb8160f2d509fff2d0eb7d
  | 7, 0 => 0x1c9e7def1c7f660e1c1160c61b9b06e31b96e8611b2750f31ae5543519f5b22a196939d2186b8f5c17b154481780280517289902167ebc1d161ad83315f3584815dadce11512820214b7efae147be17a147387c8141724b9140ddc3213b478a2131d3b5412cd736511e7b6bb1147c85c1053e4241020143c0feca8e60fb8102d0ecd7e060e49fc2e0de1f81f0d7b98300bacb27f0b8161930b54aaed0b19a1d30b0770120a4a180909d69a71093db6800890a29b082f241e07cb403407793dee073b438306d9735906d33f74063f5ebf043b1bdf03be3f610396e73d0306fda902c7e1c6026f3bc201dd076b01c0cf2f00f97fa300f8abef00f26ece00851c91
  | 7, 1 => 0x41817bd4409f8ab43ff9b6cd3fd89f2f3fa6e4853f4d701e3f11611b3efea07a3eca17bc3dd633843da2639c3d99f5103cf2ea2c3cc117773c2d8a3e3bcc4b8e3ac228413aa632123a9cdd1a3a43de833a2919be3889bf72375c328c368987d235efa543358261573567276734f9221f34bd92e3340528fa33ac494932c6a5cf31dfadd331c32ec3315f0dca30c2219f30a331313070b0a93015b40f3002663c2eb8b4e82e590e9f2c9d909e2c8c60822c4d451b2bb595f62b3aadc32ad2a9b428a5bcb4273fec7026c74c062664b3212616df2123ca24ee22d42c9422b82bf621f40ce0200a811b1eb180c41e586d1a1e135a8d1dbf2e791db36f6a1d0c6125
  | 7, 2 => 0x6ad542766a75398c6986998d68e6a660660e5a6c65fe325e65be917465962e4f659019af65508c2c6438425e6430b85d618ad0a160c081b7608a602b603fd012603ddda4602cf47e6001d5a75fb55da95e8da9895d6720f55cb7917b5c31ff3d5b8b47325b1760205a0f56b1595bb8d458bcfd235710a65155fdc57d55a8d8d0555e780a542b0a2053fe5b6452b2351452143c33509f8ca3509cfade502df8bd4eb1e7524e240b844df64e9c4d1671054cae6cf64c8d80f44c82e3cc4c1adfbd4b550f7149af1127496c216e48a30f48480f820f479c68b646cd9c50467f515d45a5e8304541e8484514c0b445125af744f3589744aae86243cfd02241b46758
  | 7, 3 => 0x90dec3a2908dc01c900cc7b68ee513968ed4acb68e82677f8dbaa4a18d8425078c8fab938c7501948c0b847c8b607f798b414c0a8b1d15ca8ae474e18a7a9a9d895dd9a188c8f860888973eb8704d3d186f64709868841c1860042dd85b3ccb185a3bc0f859d96c684fccbd1847494ec84013fe783b31a7d83490ab0824f20f6821d710e8208b7c081a9d2f7813bcdaf8128f3f38077f7198052bc107e4db8a97dc3c7c37db0481d7c3a52057b2a9c047a98c0657a1335a87a05332c78e4f5a276bb42fd72970f857278be207260638c71e530e771e3fb2171631f676f36b6b86e85e98a6e52937b6d7ee3416d7b8cdc6c637d706c35c4216ba4e8a06afb3f02
  | 7, 4 => 0xadcd7c31ad7136f2acd99b96ac911da0abf80939aba7945faad05519a9ffad1da9bb98f1a99d0106a8fc3611a8fa3d0ba8aceb64a88cec01a888922ba7cc66c2a77550a7a737f872a6ea9da8a64e8b36a5dd0329a505125fa4f6a3a8a48e9f99a404d723a3ac4ce7a304b735a27129fca1eb8460a187a076a0c6aa12a08341eba039bc459fb89e4d9f439daf9e9b8e0a9e796cc19d861ad39cee05e09c33cacc9beb5a3c9b9526e99b0132a19af07919993e76f198a6ec68986d76a99668f5c096559c6b95feb81b95f2f05495ed985c95c87007955b050b95546bd09552255f94ea215094a14a1a9408740b938081be92a47a8491ffdd0791e23aae911bcb61
  | 7, 5 => 0xcb78c448cb3762b2cad7f953ca86cefdca58f0c3ca446c1ac9983151c98e47ffc911e78bc7abb727c796c13fc75b6fd1c66c1ee5c5eaeea0c58557c3c5825014c4782d84c3d7ebcbc3753fb4c2d474bfc2d0563dc2a56d3fc2157f87c2100adec18ac36bc181f24ec0a2a7aec09075edc0716189c02871dec026c9e4bfa4fd38bf75efa6bec4c482be769f18be620e8cbd54460fbcc7244bbc1d1430bbec788ebbb7e986bae78f97bab4727aba11faf3b9653685b8a0b45ab7f96484b78d5200b7794bf6b7254df1b55eea9fb467ab42b319f043b1d8d9dfb1838f47b1447d4bb0b06ff8b03b1c5fb0316723b01ce2bfafd73875aec62742ae46b11dae08364c
  | 7, 6 => 0xf0910b2df04782b3f02aadacf029071eef1c2e8fee18b783ee12c54ded876edbed6973f8ecfedf3fece046c1ec7f98bbec4ae460ec4713e2ec43e29bec1da970ebed4b1aeb406b8feade399aeace13c6eac36ef1eab31fb4eaac3b0bea57a2c0e9877a69e9208258e73324a9e6f9921ae68b8cd2e5f2c308e558f2b9e50fa160e46085a1e407de2ee3bfbaace34ae608e33f4fa2e2760958e03bb19fde53bb01de355179dd3b2710dcef9f1bdafd40e0da7c779cd8a4034ad7a32b09d71460e3d6a4388cd65b2656d6363344d5f72ec6d45c4130d43a869fd423db70d35f5289d2c7c583d278f308cff609b7cef2f817cedaf033cecbf8a6cdc8ba32cc3c097f
  | 7, 7 => 0xffcabaaeff7d1322ff0a3806fdf4a2a0fc4e4806fc327fb3fb236d54fae4e9d8fab21684fa4e329af9ef9b5ef80fa0d3f593f6c5f3b2e47ff36438f5f1dccc71f1419069f0ef3257
  | 8, 0 => 0xfe971ab2f92dd199f61649e1f582bca8ee12c54deab44034e5f2c308d43a869fc09075edc02871debc1d1430ba47a138b91fed18b749d50ab40748eeb03b1c5fa42346309990e4098ff96af68f8b65ae77cbd18269904ec9608d2adc5d017f515b40b6ca4df67c8446d957713f5575473ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e019570811167ebc1d0efe0b3a
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc0f0f5f5f0f5f5f5fffff0000ff000000ffc0ff80ff80ff80f0f0a0a0f0a0a0a0ffffff00ff00ff00ffc00000ffc00000a0a0a0a0a0a0a0a0
  | 0, 1 => 0xffff00000000000033333333333333330000ffff00ffffffc0c0c0c0c0c0c0c0c0c0f0f0c0f0f0f0aaaaaaaaaaaaaaaacccccccccc00cc00ff00ff00ff00ff00
  | 0, 2 => 0xc0c08080c0808080cccc0000cc000000cccccccc00000000cccc8888cc888888ffffa0a0ffa0a0a0f0f00000f0000000ffcc0000ffcc0000f0f0a0a0a0a0a0a0
  | 0, 3 => 0xccccccccffffffff5555555555555555fffff0f0fff0f0f0cccc0000cccc0000aaaaa0a0aaa0a0a0ffff0000ffff0000ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0
  | 0, 4 => 0xffa0ffa0ffa0ffa00000aaaa00aaaaaa0f0f0f0f0f0f0f0f3333333333003300f0f0f0f0a0a0a0a0aaaaaaaaa0a0a0a0f0a0f0a0f0a0f0a0ccccc0c0ccccc0c0
  | 0, 5 => 0xffff0000fffffff0ffa0ffa0ffa0ffffff0000000000ccccffffccccfffff0f0f0f0f0a0f0a0ffffaaaaffaaaaaaffffffff00000000ffccffccff00ff00
  | 0, 6 => 0x5f005f005f005f00ff00ff00ff00ffafafafafafafafaf3333000033000000c0c0ffffc0c0ffffccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0ffffffff0000ffff
  | 0, 7 => 0xf0f0f0f00f0f0f0ffff0fff0fff0fff0ffccff00ff00ff00ffffffffff00ff00cccccccc888888880f0f5f5f5f5f5f5f00000000fffffffffff0aaa0aaa0aaa0
  | 0, 8 => 0x30303030303030300000555500555555c8c8c8c8c8c8c8c8ccccccccc0c0c0c0f0f0f0a0f0a0f0a0ccccccccccffccffffff0000ffcc0000ffccffcc00000000
  | 0, 9 => 0xffffcccc00000000f0f0f0f0f000f0000033ffff0033ffffffffa0a0a0a0a0a0fff00000fff000000000fffffffffffff0f00000f0f00000ffffaaaa00000000
  | 0, 10 => 0x5050505050505050cccccccccccc0000cccc000000000000cfcfcfcfcfcfcfcfffffaaaaaaaaaaaaccccc0c0ccc0c0c0ffccffccffccffccffffffcc00000000
  | 0, 11 => 0xaaaaaaaaaaa0aaa03333000033330000f0c0f0c0f0c0f0c0ccccccccccc0ccc0ffccffccffcc0000aaaaa0a0aaaaa0a0ffff00000000ffffffcc0000ff000000
  | 0, 12 => 0xccccffff0000ffff0000000000ff00ff00000000ffff0000f0f0f0f000000000cccccccccc88cc88ccccffffccfffffff0f00f0ff0f00f0fc0c0c0c0f0f0f0f0
  | 0, 13 => 0xa8a8a8a8a8a8a8a8c0c0f0f0c0c0f0f0c0c0ccccc0c0ccccfafaaaaafaaaaaaacccccccccccccc00fffff0f000000000cccc8888cccc8888e0e0e0e0e0e0e0e0
  | 0, 14 => 0xaaaaa0a0a0a0a0a0ffffffccff00ff00ffffffffaaaaaaaa0033003300ff00fffffffffff0f0f0f0f0f0a0a0f0f0a0a0003f003f003f003f3333333300000000
  | 0, 15 => 0xffffffaaffaaffaaffccf0c0ffccf0c0aaaaafafaaaaafaffffff0f0ff00f000fffff0f0fffff0f0fffffffffff0fff0f0f0f0a0f0f0f0a0ffaaffaaffaaffaa
  | 1, 0 => 0x3333333333330000aaafaaafaaafaaaf000f000f000f000fffffaaaaffffaaaaffffffffffccffccff0fff0fff0fff0ffffffff0fffffff0aaaaaaaaafafafaf
  | 1, 1 => 0x33333030333330303330333033303330afafafafaaaaaaaaffffffffffff0000ffffffffff00ffff0033003300330033ffe0ffe0ffe0ffe00055005500550055
  | 1, 2 => 0xccccccccffffcccc000000ff00ff00ff3333333330303030f0e0f0e0f0e0f0e0ccccccffccccccff0000555555555555ccc8ccc8ccc8ccc8ffaa0000ffaa0000
  | 1, 3 => 0xf0f0fffff0f0ffffcfcf0000cfcf0000ffffccccffffccccff00ff00ffffffffffff0000fff00000ffccffccf0c0f0c0ffffffffffffff000f0f0f0f00000000
  | 1, 4 => 0xcccfcccfcccfcccffff0fff0ff00ff00fffcfffcfffcfffcfff0ff00fff0ff00fff0fff000000000cccccc00cc00cc000000000000ff0000ffaaffaaf0a0f0a0
  | 1, 5 => 0xff00ff00ffffff00ffffffaaff00ff00cccc0000ffff0000ffccff00ffccff000f0f00000f0f0000ffffffffccccccccffffffff0000f0f00000ffff00000000
  | 1, 6 => 0xffffffffffaaffaaffaaffaa00000000fff0aaa0fff0aaa0f0f0f5f5f0f0f5f5ffffffccffffffccafafaaaaafafaaaafff0fff0ffa0ffa0cccccccc0000cccc
  | 1, 7 => 0xccccffff00000000ccccfcfcccccfcfcffffffaa000000000f0f0a0a0f0f0a0afffffff0ff00ff00ccccccc0ccccccc0ffffccccff00cc00ffff0000ffaa0000
  | 1, 8 => 0xfafafafafafafafaffffffff00003333ccccffffccccccccffffffff000000ff000000000f0f0f0ffffafffafffafffa3333333322222222ff30ff30ff30ff30
  | 1, 9 => 0x333322223333222200000f0f00000f0f00330000003300005550555055505550ffff0000ffff00ff0f0f0f0f0a0a0a0a5555555550505050ffffccccffcccccc
  | 1, 10 => 0xccccccccccccffff000000000000ffff00000000ffffff005555505055555050f0f0f0f0f5f5f5f500000000fffff0f0ffffffff00000f0fcfcfcccccfcfcccc
  | 1, 11 => 0xeeeeeeeeeeeeeeeeffffaaaaff00aa00ccccccccdddddddd0000ffff0000ff00aaaaaaa0aaaaaaa0cccccc00cccccc00cfcfcfcfccccccccffffffff00005555
  | 1, 12 => 0xffffff00ffffff00fff0fff0aaa0aaa00000f0f00000f0f0ffccffccaa88aa8800000000ffffaaaaaaa8aaa8aaa8aaa8ffccffffffccffffffccaa88ffccaa88
  | 1, 13 => 0xccccddddccccdddd00000000ffffccccff000000ffff0000cccccfcfcccccfcfcfcfcfcf00000000003300ff003300ff3333330033333300cccccccccfcfcfcf
  | 1, 14 => 0xfffffff000000000ff50ff50ff50ff50fcfcfcfcfcfcfcfcff33ff00ff33ff00ccccccccfcfcfcfcffaaf0a0ffaaf0a0ffffffaaffffffaafff0ffa0fff0ffa0
  | 1, 15 => 0xff00ffffff00fffffffffffffafafafafffff0f0f0f0f0f00000000055555555cccccc88cccccc88a0a0aaaaa0a0aaaaffff0000aaaa0000ff33ff33ff00ff00
  | 2, 0 => 0x333300003333ffffffffffffaaaaaaaaffffaaaaffffffffffffeeeeeeeeffff0000f0f00000fffffffff0f00000ffeeffeeffeeffeefffffafafffffafa
  | 2, 1 => 0xf0f0f0f0fffff0f0ffff0000000000ff000000fffffffcfcfffffcfcffffeeeeffffeeeefffffffffffff0f0fffffffffcfcfcfcffffffffffffcccc
  | 2, 2 => 0x555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa0401980802003
  | 4, 0, 0 => 0x1004300a40400c0e0d40282006174028200616409814100c40282006154028200614409820240740784410104078041000402820060e404030000d402820060c402820160a40282006094028200e064
  | 4, 0, 1 => 0x2820060740402c140d402820061c402820181b40106832004
  | 5, 0, 0 => 0x282056070528a80a080389541018038281aa290d0a04e18502820300713281410070009540a080c0703ca05040281c25502820300a12281410230382940a080c01c44a1a07820420c502820302005281410180f82941e11040603ca1d040480e0a5
  | 5, 0, 1 => 0x282030150028a43408060dd45208060c45ea290d0400e3650282030071aa8a80a080181d40a080c02868a2a028203014514820660017a8a41032188bd43a050403014a300d0201800507820180017a8681e2e0401d45a1a0403000a0504060580a5
  | 5, 0, 2 => 0x2820304205281410180b001482400406014a080c030140d50d0207e070528681e3e1e829478050400c0ea1a078201831507820200717a82030090503540a080c0ec14a2a02820301550d03c10071d28681021060e54521a1c0200ea1a0782064315
  | 5, 0, 3 => 0x2820300303a8681032188e5434050400c0ea05040601447502820300723281410180607940a080c11414a0504060121e514830003617a8a40a080181d40a080c11014a2a0282030165028202a0a12a80834082181d4100c000bc72a1a0782086075
  | 5, 0, 4 => 0x7820300a26a868100c188e540005040300082a040600e0d52606810180aa83c9608038014521a0082000a290c820002f508820300a25282030070003546008060005ea05041240e00524068102303a8681e0c000d941018050381aa050405814255
  | 5, 0, 5 => 0xd03c700803a81410180e0014981a04060aaa0504060a80a50d03c20071b294c1e110406141007050941aa0f088203000502820305205281410180f0394340f0c82000a290d1441010507804101805294022080c02949e110406014a05041380e005
  | 5, 0, 6 => 0x282030072fa81410180517941e11040284aa2904174002f5028200e3512a81410070f09540a080c17014a0f2d820300a51e068101003a814101803969454050406038a1a060006c3952c820300705283cb0080c02940a080c01caea0504060ac0a5
  | 5, 0, 7 => 0x14814100c00284c0a080c01d4340f1382018a3c04030002f514820640017a8f00a080600140a080c0543ca080c058140d50d03c105d0028a44e08060bd40a080e0284aa1a0c8200039504060c40a06a8a4106103829434083000072a080c054140d5
  | 5, 0, 8 => 0xd0201800332814101806001454050406012a1a04030006550282006070528680a080600141e4b0401c62a05041900e00502820301405282030070689940a080c02400a1a07944101050282030160f28681e081900140a080c18c14a290d0b810075
  | 5, 0, 9 => 0x2820120a12a82030070f035452080801c5ea1a1382018395028203062052814106c0c01d40a080c1ac14a6a0d020180051501410180628a434081980140a080c1a414a020d0201800502820d00705280834190c02941e080c19c14a1a0417400395
  | 5, 0, 10 => 0x282030070da8141072038294041a040400ea2a02820300e504060380a06a8a43408001c5400050400c0e805040601470514820420c17a8141018039bd434081900072a29041b8002f502820300007281410540509545208368005ea050403014255
  | 5, 0, 11 => 0xa080901c00a3c0d02006075
  | 6, 0, 0 => 0xd03cf0080c0398521a1f020641e600068100c000e540a080c01c142f6148689207000d98521a3c020307061e0681072038298340f040600e7761494c1018038bd8340f28820142563b0681018038298ea290d020e40760d03c10071a8958521a04060581e6148681018051d18e6083201c142f6
  | 6, 0, 1 => 0x149041018038298d41a040600e5a61806810180382981018038285e666148687c082202981e080c01c142f6028203007051998521a3c020e40760d0203e0a128e58521a138200e2560d0602a0a1b0e581018038285e6563d068104e038298521a3c020f2076148a80a080c01d8340f04060145e6
  | 6, 0, 2 => 0x14868fc080c02983405040600e006000a4340c000d947808038284a2f61e068101810029878050401c1425614820306d050bd8521a040600e7d60d0141018050398a2080c0285e3963e06810180382981018038785e396010203007050bd8781a040603e0a61e1ec1049038298521a1402014256
  | 6, 0, 3 => 0x14a04960803829860080c0b0142f60d0203007001998781a0408c0e0a6148f81007188bd8340f04070142561486832080c0798521a040600e8060d0203007001958527f0d0203007614820306e050bd8521a3c020301f6149ecf0082481d834080c0281c6661e068101803889834080c0281c656
  | 6, 0, 4 => 0x148687c08228298521a0406014876148681032052158521a0401d0c856010681018038018781a0406014246149e01007128bd8521a3c02030206420141018038298340f1f020aa0a6148600e1e1b0bd9061a20020300a60d2081007050e5852080c0543c2f60d020301e070e58041a04060140e6
  | 6, 0, 5 => 0x1e0681007000958521a3c020460760d1e01018060e58521a28820303561e06810180e079804530d020300761486822080c0798521a1f02014476148687c08060798521a448200e0a61e068100a070958541a02820300760d1441018000e58521a0406018886350203007050bd8521a0406014716
  | 6, 0, 6 => 0x1486810074689585208038284a2f6148141007050958521a04028bc25604060380a178e58521a3c0201c256028203012038298527b258200e0a614868301e070d98523e040b0142f64603c1007050958901a0c01c14366458681018038298521a1f020620e61486810180f229800080c01c140d5
  | 6, 0, 7 => 0xd03c10180a8798521a04030148560d03c101803a49852180e0286c2f6148681018050918521a3c020309160d09c1018038e5834080c150143960d03c7c08038c58343e0405414396079e120080c01d8521a04060148f61e0681018160298781a040ac0e0a6350681018038018521a04060148e6
  | 6, 0, 8 => 0x14868101805255852530d0200e256298681e080801d8521a28821280a6181441018050bd834080c01cae3963a8141018038298342804060143961802030070f0bd8521a3c020302c614868f0081581d8340f3c0200e2560d020301c000e58521a04061260a60d03c30070f0d9800290d06410005
  | 6, 0, 9 => 0xd02030072d0e58521a0c07000366148203007440bd938080c01c142f60d0603e0a1b0e58529b1f0200e0a61486934080c02993205040600e0a6148683054050d981e90040600e0a60d0141007050958521a13820301561486810070026181e3e258200e0a60d0203097050e5834080c01c14966
  | 6, 0, 10 => 0xd0200e1e128e58041a0401c142561e01410180a8298521a04030002f64e814101803829852083201c002f6000141018038794521a0c01cae3663c0203007178e58521a04060580a60d0200e0a129998340f0401c14256148683056050d980a080c01c14256148f810070f0bd83408038284a656
  | 6, 0, 11 => 0x14868109f038018521a04278142560d03c301c050d98521a1f0203c0e6148203021038bd8521a040601c886240681072038298781a040600e356148687c0803a198000f08820300a5240687c0803829852080c030002f60d144100a128e5852080c19c142f60d0200e35128e5878080c054142f6
  | 6, 0, 12 => 0x1493034080c01d8d41a0401c142561e06810180a8018521a038d44a366148680e1e128d98521a5002030076040600e0a178e580a080c01c14396148203069050bd834080c028bc396149e010180a8bd8349c040600e0060d1e01018070e5852083401c142f618020301c050bd8521a0c01cb4366
  | 6, 0, 13 => 0x10681018510298521a040281c856040600e0a250bd834080e0284a396148203033050bd85205040602a0a60001410180e029434080c01c14a1614868300a2f0d98340f1f0200e1e60d03c101803a218523e04070142f64603c3007050d985208038290a2f61806810180602981e080c030142f6
  | 6, 0, 14 => 0x148687c080395d8521a1f020ac0a60d03cf0080c0558781a04060760a6148687c080e0018340f041a00e0a6148694a082e8298521a520200e0061e01410180b0298340f04060420760d0f8101f050e58521a518200e316148687c082a0298340f04060aa1e6148681007002158340f0406018006
  | 6, 0, 15 => 0x548203007050bd83405040602a0a614868f0080c0ed8340f0401c14856149001018050bd89e080c01c142f60d020300700129852530d0600e36614820302c0f0bd860080c01c14a86148681018538298e61a3201c1436614868f0084a01d8e61a530200e0a614868380a128d986078040600e2f6
  | 6, 1, 0 => 0x14868100712a218349c0401c142560d0f81007188e5852080c0001c2f61e068101821029852082a0284a2f60d0203015051998521a28820920060d0600e0a1b195834080c05414656148687c08039698521a0401c00ab614820180a128bd95405040600e0a60d03c7c080e02985a080c01c142f6
  | 6, 1, 1 => 0x14820300a380bd8781a040541425657068101803829852080c01cde2f61803c1018038298521a20020300062786810180380185205040602c0a60d1e01007128e583418038786c3960d02030ad050e58521a56020301e60d02030150f0e58041a040602a0a6180203007050bd8521a1f020b80a6
  | 6, 1, 2 => 0xe814101803829852080c2c0142f614868f0080a8958601a040600e006078203007000bd8521a0c0543c36614820e407050bd8601a04060140e6148687c080a8c581e080c0281c2f6148687c08051798781a04060880a60d2bc101803829800290d020ba005168681018038019180f1f0200e0a6
  | 6, 1, 3 => 0x14acc22080c0298521a04060840a60d03c100c050958521a04060007060d03c7a080c02985251040603c2f63d0694608038298521a1382092076148687c080397d8781a04060121e614868f0080c1118d41a0c01c143660d0200e0a128e58521a040600eb262983c1018038bd8521a588200e0a6
  | 6, 1, 4 => 0xd03c1018039bd8521a5a8200e0a6148203020050bd878080c01c140d61486810b403829852530d0f81007624068a2080c0298781a04060144761e0681018060798781a040608a0a60d060380a1b0e5852080c07c142f60d01410180b0298340f04060000e6458203007050bd8340f0415014256
  | 6, 1, 5 => 0x148687c085d0299721a040600e0a63f8681e080c01d8521a3c020304760d0f8100705195852081181c142f604060180a178e58521a3c020304561e020302c050bd878b8040600e0a60d03cf0080c155800290d09c100c55b8696c080c01d852080c01c442f60d0200e0a129298340f0406020076
  | 6, 1, 6 => 0x148681018038dd8340f28820301e6148200e00128bd852080c01c622f614820301c0f0bd8527804060582f63d068106403829852b83c0203007614820140e128bd8781a041240e0060d0f810070f0e58fe020d020300760d0203007440e58521a040603e0065d8681018038298340f041c80e0a6
  | 6, 1, 7 => 0x1482030bf050bd852080c2f8142f65e868f0080c01d8521a1f0202a1e61486810180aa21834080c0840e396148681007052f1852080c01c140d63d83c1049038298041a04060aa0a60d020301f0519585a1a0401c142560d020300c000e585218060286c2f61486880080509589e1a0401c14256
  | 6, 1, 8 => 0xd03c1018038898521a14020301e614820302c050bd8521a0406014c16180681007050958003c0d02018005078200e0a128bd8521a3201c0036614ae0101803829800290d02064005350687c08038298521a530200e0060d1e010180a8e5834080c07c3c3960d020d007050e58521a60020300a6
  | 6, 1, 9 => 0x14868d007050d98343e0407014396148689608038018523e040c8142f61e02030070f0bd87805040600e1e614868100a3809583408038290a39614868300c000d98340f0408c0e0a614868a2080c15d8789b040600e0a61e068104e038019881a040600e0a60d020c8070530d8521a6102042076
  | 6, 1, 10 => 0x148681015052158340f0c03014366028218e18038298a61a078200e2560d02030070503598c1a040600e0a614868a2080c169852080c314142f6148681018160018340f0401c002560d03c1018038c58f66a041240e0a60d03c10180e0798521a0c1a4143660d03c100a07095852084f81c002f6
  | 6, 1, 11 => 0x14868101f0509581e4b040600e0a61486802080c0299180f040600e1e624068f0080c01d8521904060142f6640141018038298521a13820301c6000141018048294521a1f0206400614868a2081a8958521a04060144d614868a2080f095860080c030142f61e06810180f03980a080c1240e0a6
  | 6, 1, 12 => 0x1e01410180e029878cb040600e0a61482030071a8bd8523e04030142f61486810070532985205040600e1e60d0600e0a1b12981018038005e39614868101803b258521a3c020420c61486810180f1798529b040600e0a63d0141018038298340f04060580a64603ca2080c02981018050385e396
  | 6, 1, 13 => 0xd0203000070e58521a040600e8660d020a80a128e585218050386c2f61486832080c00180a080c1380e0a61483c22080c02983408060284a3961486810180533585405040600e0a614820300a450bd8340f1f020640a6000141018060294521a1f0200ecc61e020301c050bd8521104060142f6
  | 6, 1, 14 => 0x148681018002298781a040600e57614868180a128d9852530d144101861e06810182b029834080c01cde3961e06810180e0018e61a28820c80a61486822080c0018521a1f02018006260681e080c01d89e1a0c01c143661e06810182a02985218038006c2f6148203015000bd8527804060382f6
  | 6, 1, 15 => 0x1481410180e029852cb040600e0a6180683007050d98521a04061a00a6078600e0a1b0bd8601a040602a0a6148683000070d983478040603e396078203015050bd8521a2a0284a36614868f0080c1518521a1f020d20a60d0141018038798521a0406014cf60d03c32080c029852082481c14ce6
  | 6, 2, 0 => 0xd14410180f0e58340f04060148a614820303b050bd8521a0c028e0366010681018038798521a0c01cde3661e0681018039698521a040b0142560d03c22080c0298340f040600e3560d03c7c08060298345104060146560d02030070f1998521a3c020305660d020e407050e5834080c01c3c656
  | 6, 2, 1 => 0xd03c3007000d9834080c01c14d5614868e407050d98521a040600ed460d03c10180a8018f6082481c143960d03cf0080c071860080c0281c2f65b8141018038298521a0434c0e0a61e06810071a8958340f0c0281c3661e06810070f0958781a04060b80a60d0203007053499a21a040600e0a6
  | 6, 2, 2 => 0x148687c0803b6d8340504060380a61486810184b829852080c368142f635068101803879834080c01c443961e0681018051798521a04364142560401c1425178e59b01a040600e0a61486810186b8298a61a078600e366078203007053598521a2c020300a6180203007000bd8343e0401c144a6
  | 6, 2, 3 => 0x1e06810180397d8521a0c82014256148f81007000bd834080c0701466614868b6080c0298000504060140e514868301f050d9834080c07014656149ec9207050d99180f3c020300761486810186e8298523e040281c2f61e020300705371834081181c14396000a434080801d4d41a28820300a6
  | 6, 2, 4 => 0x148683007110d9852080c110142f60d0200e00128e58521a70020300a60d0203007188e580a080c37c0e0a61481c14251b0bd8521a0c080143660d020301c0f0e58041a04060380a6148202a0a128bd80005040600e0056f06810180382983408050384a396278687c08038298521a3c020305e6
  | 6, 2, 5 => 0x14869c8080c0298002a0282030075180687c080382981e3e0401c142f61e14c34080c01d8521a1f020000e614868100a12a298521a0401c628560d02030070538d8521a1181c143660d060180a1b0e58521a1f0200ee261e068101c050958521a088201425614869c2080c02991805040600e0a6
  | 6, 2, 6 => 0x1482030070537181e5108820300a6148687c08051c185284480203007639868f0083201d8521a038004a366148687c08039bd852080c01c142f60d020302c050e58521a3c0203825614868301c0f0d98601a04061600a614868140e128d98529d08820300a63d8141018038298521a1f02038316
  | 6, 2, 7 => 0xd2701018038798340f038284a366298681e3e0401d8340f04054142560d1e01018039958340f1f0200e00614820300a238bd852080c0303c2f60d0f81032050e5852080c114142f60d03c7c0805039852080c174142f6078203055050bd834080c10814666000a43408108314782a0d02030076
  | 6, 2, 8 => 0x148687c08100298522a0d020300760d020300705195834190406014396148209207000bd8521a1f0203e0a60d0203060050e58781a040602a1e60d03c10182a8018521a04061d00a614868a20832001852e70d0201800614869cc0803829852084f81c14e56180200e0a128bd8521a0c0b014366
  | 6, 2, 9 => 0xd03c10182e8298521a0401d6425635068f0080c01d80a080c01c140d6148681018053a9852080c0b0002f6000141007050954521a28820d00a6148687c08038898521a4101c14856148681018053a583007050d85e396148687c0805239852ac04060142f6040602a0a178e590605040600e0a6
  | 6, 2, 10 => 0x148602a0a1b0bd83418050386c396148681018760298521a1f020381e6148684e083201d8521a04060388861486810184f0298002904030002f50d020300a450e58521a0401c3c8561486810eb050958340f04060144760d03c1018060798341104060143960d02030071a8e58343e0403014396
  | 6, 2, 11 => 0xd03c104903801834080c01c3c4a6148684e080c0318521a0c01c6a3661e0203009050bd8781a04060c60a61e0a43408060018780504060120a6148681018568298521a040600e9260d0600e001b0e58521a560203000618068101816029834080c054003960d1e010180e0e581e080c0b0142f6
  | 6, 2, 12 => 0x14a081007050bd83408768600e0a6460a4340806001852080c0781c2f61e020300c050bd852080c0c8142f6148683015000d98780504060180a6240203007050bd8521a1f020580a60d03d58080c0298521a3c02030636148687c0848829852530d020200761486810a7052158345104060144a6
  | 6, 2, 13 => 0x28068a2080c0298527804060182f6148694608038018781a041900e006149ec3408060018340f041541425627868a2080c0298521a20020301e6278681018038798521a0407014856149441018000bd834080c01c14ee614868a2082e8018340f040400e0a61e0681018048018e605040600e0a6
  | 6, 2, 14 => 0xa43408190c54601a040600e1e60782030070f0bd81e11040600e0a614868a2080c3898781a0406018006180600e0a1b0bd87c08038285e396180203015050bd852080c024142f6148141018048298340f0c05414366148681018778298349c0c01c14666168681018038798001a0782018005
  | 6, 2, 15 => 0x148f81015050bd8343e040281c39614868101803b318521a28820306f614869e4080c01d8521a040603c70614814101806029852f1480203007614869e008038298781a04060d20a614904a2080c0298521a0c0ec143661e0681068038298601a28820300a614820580a128bd81e5104060142f6
  | 6, 3, 0 => 0x14869e8080c0298521a56020142560d0202a0a128e58521a1f0200e35614820301c000bd8521a3c020306960d02030f3050e58340f410200e0a60d0f81007000e58340f040603c0e60001410180a8294521a3c020d0076040603e0a178e585227040600e2f6148689608038c5852080c150142f6
  | 6, 3, 1 => 0x148687c080a801834080c0241466614869ec080c01d8521a13820300e61e0681018358298521a04060ce0a6298681e51040618340f3c020300c602821ea18038298340504060120a61482030072b8bd8340f288203000614868a2083902983407050946c396148a01018050bd852080c158142f6
  | 6, 3, 2 => 0x148683044050d98521a14020300060d0141018060298527b28820920a6148682a0a128d98521a040603e1e61482030072d0bd80a080c1900e0a61806810180e0298521a1f0214e0a60d020301f000e581e080c070142f6658203007051999ee1a1f0200e0a6000a43408060c54521a1f02064316
  | 6, 3, 3 => 0xd03c10182a0298521a28820302260d03c7c080a829878080c01c002f61e014101803801834080c1741439614944100a128bd834080c0301466614b841018050bd85208038d44a2f6148200e1e128bd834080c030146561e020300a070bd8780504060140e61e06810090509583478040600e4a6
  | 6, 3, 4 => 0x4060580a178e58340f040600e576148681018198298781a04030142560d03c50080c029852080c028bc2f61802030b0050bd8901a0401c14256149e01018070bd8340f040603800614868a208118298603e0401c142f60d020300a238e58340f13820300760d020300c0f0e58041a04060180a6
  | 6, 3, 5 => 0x14868f008060958521a0c0288e36614868300c0f0d987841040600e0a6148683045050d98521a2882000256000681e080801d4521a1f020183160d03c3055050d98781a04060000e627868f0080c01d8781a04150142561e0a80a080c01d834080c25c146560001410180b0294521a1f020760a6
  | 6, 3, 6 => 0x14a11f2080c01d8521a04340142560d2b01018050e58601a3c020300761486810180017981e78040600e2f614a1034081181d8521a7c020300a6148141018050398521a3c020a82561e0681018051c18e6290d020180060d03c1018039698781a040600e6f64603c101803801834082481c00396
  | 6, 3, 7 => 0xd03c10070f0958521a3c02030fb614814101803801852080c01df42f614820380a128bd85218160286c2f6
  | 7, 0, 0 => 0x3c1018038285ec00148681018000398527b040600e0a17b800521a0415014256000a43408060284ac290d0f810180a829c78290d02030070038005a1a040600e0a6460a41018038285eeaa148687c0803829c521a040600e0a7e38f0521a04060140e7000a434400406014c0027868101803829852080c37c0e0a17b8a434c21f0200e0a7
  | 7, 0, 1 => 0x14b9c3408038284ae000d03c1018050398527b0d020300a0738a43478040600e2f7460a434080c01c00e00148681018051c18ea290d14410180538f034080c01c146671e0681e080c01c14efe14868101803829d18290d020300a0738a5fa1a040600e0a714a1034080c07014e3c0d0203007050bdc781a028203007053800601a040600e0a6
  | 7, 0, 2 => 0x1e21034080c01c14e7514a1034080c01dc529d0d144101805386810182481c1439714bfc1018038285ee0014868a2080c07983408638600e0a1cb8a53a1a040600e1e7460681e080c01c14e290d144101805095c00530d03c101803b0681e080c37c0e0a7148681e78040600ee000d03c101803801800290d020e4070530a4f61a040600e007
  | 7, 0, 3 => 0x14868a2080c02872e290d0609207050d9c521a638600e0a1b38a434080c01c3c3971480834080c01c14e2942068f0080c01dc00290401c142517b1d4521a04060380a714868101803828cce290d020300705195c00290d020301f053000527b041240e0a63d8681e080c01c14e290d0203007050bdc521a0282030070539cc521a04060180a7
  | 7, 0, 4 => 0x7386810180382872e3c3a868101803829d18290d0200e0a12b8a4350128820300a7000a43418060286cc00148681007000958f66a0d0203007053800521a04060381e6000a43408050384ac290d1e010180e029c78290d0200e0a12b800521a0408c0e0a60006810180602872c29040605807050bdcea290d020303b0538a6001a040600e0a7
  | 7, 0, 5 => 0x148687c080c01c62eaa14868101803879c5251040600e0a17bc08521a040600e0a71e27434080c01c14e00148687c0819029852e70d0203015053800781a040600e1e61e0681018038284ae290d1e120080c01dce629040600e0a17b9d4521a3c020300774c8f034080c01c14e00148681018160298001a078200e0a12b0a4f61a0401c14257
  | 7, 0, 6 => 0x3d0a4343e0401c14e001486832080c029932290d02030070538a43451040600e007148681018038299ce3c0d0203007050e5c521a4802030070538a4343e258200e0a714a743478040600ee7314868101803801c521a1f02092070538a4343e0431c0e0a7000203007050bc72c290d1e0101803895ce6290d020300a073aa8521a28820300a7
  | 7, 0, 7 => 0xa434080c02914c8c0d0203007050e5c78290d02030150538a410f50c01c142f7000f034080c07014c001486822080c029800290d02030071ab000521a1f020180a60d02030df0382872e290d1e01018038e5c001a040600e001cb39c5a1a040600e0a7398681e080c01c14e00148600e0a1b0bd80029040602a0a17b00034080c0281c396
  | 7, 0, 8 => 0x14868109f0c01c14e2978868f0080c01dc521a3c2d8101803ba30521a0c01c14367460a434080c05414e290d404f0080c01dc521a0c37c0e0a1b38a434080c030142f7000a43418038006cc2904060c807050bdd08480d0203007053800521a040602a006000a434780406038c7b0d0203007050e5c00290d060140e1b30681e51040600e0a7
  | 7, 0, 9 => 0x14868a208038284ae2942068101806029d54290d1e0101803b8a5e21a040600e0a7148698478040600ee290d404101803829ce6290d0200e0a12b8681e087a8600e0a71e2a834080c01c14e00180203007050bd8521a528f81007053800340f0c01c14366149ec3418038286ce290d0f8101803879c001a0782030150530a4f61a040602a0a7
  | 7, 0, 10 => 0x7e8681e080c01c14e00148681015050958520f040600e0a17b8a4343e0437c0e0a7000a4343e0401c00c29408687c0803829c00290d0f8100a0730a4343e04060380a71486948080c01c14e290d308101803829c521a040600e0a42b8a43503040600e0a70006810070509472c0000014101803829452080c01c142f543800523e0401c142f6
  | 7, 0, 11 => 0x14a101018038285ee730d0203007050e5c521a040600f050538a4340f040600e007148681018038005ee000d03c7c08038298521a2882030490538a4f61a1f0200e0a73a8a434080c03014e290d14410c70c029c521a04060140e17b8a434080c01c14ab7460a4343e0401c14e00148680e0a128d9a08290d02030070538c0521a040600e0a7
  | 7, 0, 12 => 0xa434082481c00c020d03c101803829ce6290d0600e0a1b380052080c0b0142f6398a434080c05414e2942068101805039c527b0d0203020053868a2080c01c14397000a434080c0288ec00148681018060798340f040600e0a17b8a434080c01c15077000a434080c17414c000d03c10182a8298521a3c020300c053c18521a040600e0a7
  | 7, 0, 13 => 0x14868a2400406014e00148683015050d98781a0406092070538f03408638600e0a7148681007050945ef0814868101803829c000014868100c0028a434a528820300a7149ec34082481c14e1a043d43007050e5cea29040600e0a17ba10340f040600e0a7000683007050d872c001486958080c0298001a040602a0a1cb0a5ce1a040600e1e7
  | 7, 0, 14 => 0x14868f0080c0281ce3c14868101803879c52e70d020301c0539e8781a040600e0a714868f0080c1240ee290d1e010c70c01dc002928820300a17b0a434f50c01c1436714869f2080c01c14e294e8203007050bdc0029040600e1e17b000781a04060120a6148681e08038284ae29040600e0a128bdcea290d020300a0738a4f0080c01c142f7
  | 7, 0, 15 => 0x460a434080c01c3ce0014868f0080c0318521a2882030df053800521a288203000614a103408038284ae294e868101803801c781a040609c070538a41018038285e3973a8681e080c01c14e0014869040803829800290d020301e0731cc521a1f0200e0a7000f034080c03014c290d060c807050d9c521a530203007053800901a040600e0a6
  | 7, 1, 0 => 0x681e510406014c2929868101803829d3a1a0782030070538a4f61a28820300a7148687ca30401c14e297386810186d029cf4290d0203007053800340f040600e1e6149ec34080c01c3ce0014820301c050bd8340f040600e0a12b800343e0401c143960d03cf0080c01c14e290427c3007050bdd18290d14410180538a4344b040600e0a7
  | 7, 1, 1 => 0x3a8a43408038284aeb71e068101803829c00290d02030072bb0a4343e043d40e0a7000a434280406014c001486810180e001834080c01c143932b80034080c07c14396000a43427040600ec001486810182a029834080c01c142f1cb800521a1f0202a0a6148687c080c0c814e7314868101803889c78290d020301c0538a434080c01c00397
  | 7, 1, 2 => 0x14a1034080c1a414e00149e01018038bd86029040600e0a17b8a434780401c14257148681e18038286ceb714868f0080c01dc001a07820301c0530a4f61a04060380a7148687c083201c14eaa148203007050bdc521a0c01c143617b8a434080c054142f7000f01018038285ec001e0141018038298521a040600e0a61ba30521a04060380a7
  | 7, 1, 3 => 0x460f034080c01c14e290d020300705359c008c0782030070532a8521a040600e0071e06810186f81c14e290d0200e0a12a61c003c0d0203007003000521a2882014256000a43408038d44ac294e868100705095c00290d0200e1e12b000781a04060140e64206810180382872e8314868a2080c029c521a5282030070538a4343e04060180a7
  | 7, 1, 4 => 0x848a434080c01c14e293d868f0080c01dc521a3c02030074438c034080c01c142f7460a43478040600ee3c3d868101803829c521a0401c14251cb8a4347804061be07714a103418038286ce00148203007050bd852080c01e0a0a17b8a5081a040602a0a7000a40a080c01c14c0014868101805179800290d1e010180732dc521a040600e0a7
  | 7, 1, 5 => 0x14868a2080c01c3ce290d03c7c0803829c523e040600e0a17b8a434080c01c14887000680a080c01c14c290d1e010181081dd18290d02030070538a4343e0401c142f7398a434510406014e001494c34080c01d8e6290d02030070f39d434080c01c14397001cc34083201c14c0014868101c05095852810d0203007053800340f3c02030076
  | 7, 1, 6 => 0x418f034080c01c14e000d1441018050e593a1a040600e0a1cb80034080c01c3c3960000834080c01c14c290d144101805229cea290d0600e0a1b38a5661a28820300a70d02030070509472e751486810180a829c001a040600e0a333000340f040600e0a614868a2110406014e293d868101803829c3478040600e0a1cb80034080c01c14656
  | 7, 1, 7 => 0x14a743418038286ce0014868f00803895800290d0600e1e1b30a5081a041c80e0a7398a434080c07014e001486810180a879852840d0f810070538a43418038284a367000a4343e0401c62caa14868100705095c521a3c02030150538a4343e040600e00714c2c34080c01c14e001e0681007050958521a1f020300a073c28521a040600e0a7
  | 7, 1, 8 => 0x148203049038285ee9d27868101803829c5208638600e0a17b8a434080c01c150d714868a2080c19014e0014868100705095852e70d020300c0538a43418038286c397418a434080c01c14e000d020301c050e58530c0d02030070538a43451043d4300a71486810070509556e1a078f8101803829c521a7f8203007053800d41a040600e0a6
  | 7, 1, 9 => 0x14a74343e0401c14e3c14868101806029c00290d0f810070f3000521a040600e8860006938080c01c14c290d0f8100705095c002904060180a17b0a61c1a040600e0a7398a434080c11014e3c14868101804829ce6290d1e0101803b9d4521a1f0200e0a7000a434180e0286cc290d020302c050bdc78730d02030070538a434080c0b00e0a7
  | 7, 1, 10 => 0xa434083401c14c290d02030070f0bdc781a043d430070538a5ce080c01c142f70d0203007050e61ee001486810181081d8521a0882030070539d4521a0408c0e0a7550a43418038286ce00148681018060018003c0d02030150530681e080c1240e0a70d03c10c70c01c14e7314868101803829c00290d020c8070030003478040600e396
  | 7, 1, 11 => 0x681e080c03014c3c0d020306403829c521a3c021ea1803b8a4f61a04060180a7148681e510406014e290d03c101803879c001a040600e0a1cb0a4345104060ba0a7148203007050bdcae530d03c101803829c521a040600e0a453800521a3c0203015614acc34080c01c14e290d0f81007050e5c521a28820300a17ba30521a04060180a7
  | 7, 1, 12 => 0x1486810180382a20e0014820300a070bd8343e040600e0a1cb8a4f61a040600e5a7738681e080c01c14e290d020301c050bdc7829040600e0a17b8f05205040600e0a714a1034510406014e000d0203007051298521a3c020306403b8a5ce1a040600e007000a4343e0407014c2973868101805039c00290d0200e0a42b230521a04060ac0a7
  | 7, 1, 13 => 0x29040600e0017b0a4343e0401c14857
  | 8, 0, 0 => 0xa434080c01c14c0014868f0080c01d954290d0203007053800781a040600e0a6000a434080c07014c290d0203007050e5c00290d14410180530a53a1a040600e0a7000a434080c01c3cc290d020300705095c521a3c02030070539d4521a040600e0a714a1034080c01c14e290d03c101803829c521a040600e0a17b800521a1f0200e0a6
  | 8, 0, 1 => 0x14868a2080c01c14e7314868101803829c00290d0200e0a12b000340f040600e0a6149ec34080c01c14e8c14868101803829c521a04061be07053800521a040600e006000a434080c0281cc3c14868101803829c0029040600e0a17b0a5ce1a040600e0a7000a434080c03014c290d020304903829c521a0431c30070538a4343e040600e0a7
  | 8, 0, 2 => 0xa434080c1900e0a71486810f50c01c14e00148683007050d9800290d020301505300034080c01c14396
  | 9, 0, 0 => 0x521a040600e0a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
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
  | 0, 0 => 0xf3338f838e333380fd7d2dec0b57eadffc0049482b40000003ffa6a7843ffbdf0282d213f4a8152ffffd6dec2b7fead0000000038400000c02829213d4a8152
  | 0, 1 => 0xffc0049482b40000f0ccc707c71cccc7003ffb6b7d4bffff0030382038430310003c3b213d4bc3d2ccaaa9e73ddaa9760f3338f800a33228003fd24a4003fead
  | 0, 2 => 0x202820384201100f00009000a000000f3338f800a000000f2228f038e22130ffe82db5bffe8152f0000400020000000f00009038e00000f0282d213f4a8152
  | 0, 3 => 0xf3338f83debffff33555618c2255689fffc3fb5bfffc3d20f00009038e00000cca829a53dda8152ffc00494bffc0000003ffa6a7843ffbdf03c3f213f4bc3d2
  | 0, 4 => 0xc03ffb6b7d4bffff002aa9633d4aa9760fc3c0dec0b43c2df0ccc707c214cc85f03c3f213f4a8152ccaaa9e73dda8152c03c3b213d4bc3d20f3038b038e30310
  | 0, 5 => 0x3ffb6b4003fffff03fff6b7f4bffffffffd6dec2b400000f3ffbfb78e3fffff03c3f213f4bc3d2ffeaadf7bffea976ffffffffc2b400000f3ffafa40a3fead
  | 0, 6 => 0x3fc0049482b40000ffc02db5bffc0152cfebe9fffdfebd7ff0c0040482140000003ffb6b7843ffff0033386838433338c02aa9633d4aa976ffffffffc2b7ffff
  | 0, 7 => 0xf03c3f2102003c2df03fff6b7f4bffff0f3fd2da40a3feadffffffffc2b7fead0f3338f838e221300fd7d2dec0b57ead000000003d4bfffff02aad633f4aa976
  | 0, 8 => 0xf00c07010708c0c200155208400156890c3238e038c323300f3338f838e30310f03c3f213f4bc3d20f3338f83deb337affc00494baf400000f3ffafa40a00000
  | 0, 9 => 0xfff33cfc82b40000f03c3f210203c280f0ffff6fc71fffffffe82db5bffe8152f00004003f480000003ffb6b7d4bfffff00004003f480000ffeaadf782b40000
  | 0, 10 => 0x30141600020142800f3338f838e000000f00009000a000000ff3f8fef8f73f3dffeaadf7bffea9760f3038b038e303100f3ffafa78e3ffbdfffffefec2b40000
  | 0, 11 => 0xccaaa9e73ddaa976f0c00404871c0000003c3a203843c3900f3338f838e333380f3ffafa78e00000cca829a53dda8152ffc0049482b7ffff0f00009000a00000
  | 0, 12 => 0xf3ffbfb40a3ffff000000003d480152000000003d480000f03c3f21020000000f3338f838e333380f3ffbfb7debfffff003c44a7f483c2d003038203d4bc3d2
  | 0, 13 => 0xcc2a29e13dcaa172003c3b213843c3d20033386838433338fcaaade73fdaa9760f3338f838e33228fffc3fb582b400000f2228f038e22130c03839213d4b8352
  | 0, 14 => 0xcca829a53dda8152fffffefec2b7feadfffffffffffea976f0c00505bf5c0152ffffffffffffc3d2f0282d213f4a8152ffc0059587bc0042f0ccc707c2140000
  | 0, 15 => 0xffffffffffffffff0f3c3ab038e3c390ccabe9ef7ddabd7ffffc3fb582b7c280fffc3fb5bfffc3d2fffffffffffffffff03c3f213f4bc3d2ccbffbef7ddbffff
  | 1, 0 => 0xf0ccc707c71c0000cfeaa9f7bdfea9760fc0009480b40000ffeaadf7bffea976fffffffffaf7ffbd0fffd2dec0b7feadffffffffffffffffccaaa9e73ddabd7f
  | 1, 1 => 0xf0cc0705871cc0c2f00cc7034708ccc7cfebe9fffdfea976fffffffffffc0000ffffffffc2b7fffff0c00505871c0042c03ffb6b7d4bffff3340041082240000
  | 1, 2 => 0xf3338f83deb3338000029213d480152f0ccc707c71cc0c2c03c3b213d4bc3d20f3339f938e3337a00155208400156890c3338e838c33338cc8000843dd80000
  | 1, 3 => 0xf03fff6b7f4bffff0fc00094b8f40000fff33cfcbfff3338003fd24a7d4bffffffc00494bffc00000f3ffafa78e3c390fffffffffffffead0fc3c0dec0b40000
  | 1, 4 => 0xff338fcb8f73338f03fff6b4203feadff3ffffb7febfffff03fd64a7f4bfeadf03fff6b420000000f3310d800a33228000000003d480000ccbffbef7ddbc3d2
  | 1, 5 => 0x3fd24a7d4bfeadffffffffc2b7fead0f0000903de800000f3fd2da78e3fead0fc0009480b40000fffffffffaf73338ffffffffc2b7c3d2003ffb6b40000000
  | 1, 6 => 0xffffffffffffffffccbffbef40900000f02aad633f4aa976f03d7f297f4bd7dbfffffefeffffffbdcfeaa9f7bdfea976f03fff6b7f4bffff0f3338f800a33338
  | 1, 7 => 0xf3ffbfb40a000000f3f3bf938e3f3faffffffffc2b400000fc280d680b42824ffffffffc2b7fead0f3338f838e33338fff33cfc82b73228ffc00494bffc0000
  | 1, 8 => 0xfcbebfe73fdbebf6ffffffffc2b4ccc70f3ffbfb78e33338ffffffffc2b401520000000000003c2dfcbfffef7fdbfffff0ccc707c71c8846f03fd74b470bfeef
  | 1, 9 => 0xf0c88507871c88460003c04a40003c2df0c00404871c00003015560842015689ffc00494bffc01520fc3c0dec0b4282433555618c2254280fff33cfcbaf73338
  | 1, 10 => 0xf3338f838e3ffff000000000003ffff000000003d4bfead3354161082254280f03c3f213f4bd7db000000003d4bc3d2ffffffffc2b43c2d0ff338fcb8f73338
  | 1, 11 => 0xcfbbb9ff3dfbbb7effeaadf782b6a8240f3338f838e377b9003ffb6b4003feadccaaa9e73ddaa9760f3310d838e332280ff3f8fef8f73338ffffffffc2b55689
  | 1, 12 => 0xffffd6defffffeadf03fff6b7f4aa976003c3b210003c3d20f3ffafa78e2a934000000003d4aa976cc2aa9e33dcaa9760f3ffbfb78e3ffff0f2aa8f238e2a934
  | 1, 13 => 0xf377af878e377b9000000003d4b3338000000003d4800000f33f8fa78e33f3d0ff3f8fec0b40000f0c02d25871c0152f0ccc606c71ccc850f3338f838e33f3d
  | 1, 14 => 0xffffffffc2b40000303fd64a4203feadff3f3ff93febf3faf0ffd64ec71ffead0f3338f83debf3faccbc3ba53ddbc3d2fffffffffffffffff03fff6b7f4bffff
  | 1, 15 => 0x3ffb6b4003ffffffffffffffffebf6fffc3fb5bfffc3d200000000000156890f3338f838e33338c02aa9633d4aa976ffc00494bffc0000f0ffd74fc217fead
  | 2, 0 => 0xcc3034000ccc7fffffffffffea976ccbffbef7ddbffffffffffffffffbb7effc00494bffc0000fffffffffffc0000cfbffbff7dfbfffffffebff7bfffebf6
  | 2, 1 => 0x3d4bc3d2fffc3fb5bffc00000000292100000152ffff3ffdbffff3fafffbbdffbfffbb7effffffffffffc3d2fffffffffffff3faffffffffffff3338
  | 2, 2 => 0x15520840015689
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f3338f838e333380ac3dfffcbfc3fffffffe0003403fc00ffffe0003403fc00f53c20003403c000ffffe0003403fc00ffffe0003c03fc00c428200034028000
  | 0, 1 => 0xffffe00020000000a0ccc707c71cccc700001fffcbfc03ff553038003803030055303f003b0303c0ccaaa0e734daa8365f3338f830033000aaffc0001403fc00
  | 0, 2 => 0x55302000300300005f332000300330005f3338f8200000005f3320e030c33030ffffe0003403fc00f53c20003403c000ffffe0003ce3fc00f53c200034028000
  | 0, 3 => 0x5f3338f83fffffff33555f18cb2557c9ffffff003f03ffc05f33200038e33000ccaaa0003402a800ffffe0003ffffc00fffff8003c03ff00f53c3f003f03c3c0
  | 0, 4 => 0xeeffe0003403fc00000000e700d800360ac3c0ffc0fc3c3fa0ccc707c400cc00f53c3f0034028000ccaaa0e734028000e43c20003403c0005f33380038e33300
  | 0, 5 => 0x1fffc00003ffffffe0003403fc00ffffe000200000005f333ffff8e333fff53c3f003403c000ffffe0e734dbfc36ffffffffe0000000fffff8f83403fc00
  | 0, 6 => 0x11001fffcbfc03ff55003fffebfc03ffceebe0fff4febc3fa0ccc0000400cc0055303ffff80303ff5f33380038033300ccaaa0003402a800ffffffffe00003ff
  | 0, 7 => 0xf53c3f0020fc3c3fffffff003f03ffc0ffffe0003403fc00fffffffff403fc005f3338f830c220300ac3dfffcbfd7fff000000001fffffffffffe0003402a800
  | 0, 8 => 0xa00c07000700c0c000001f18cb2403c95d3238e038c323305f3338f838030300f53c20003403c0005f3338f83bff33ffffffe0003ce3fc00fffff8f820000000
  | 0, 9 => 0xfffff8f820000000f53c3f003403c00000001fffc31c03ffffffe00034028000ffffe0003f03fc0000001fffdffffffff53c20003f03c000ffffe0e720000000
  | 0, 10 => 0x31141f000b0143c05f3338f838e330005f332000200000005ff3f8fff8ff3f3fffffe0e734daa8365f33380038033300fffff8f83ce3ff38fffff8f820000000
  | 0, 11 => 0xccaaa0e73402a800a0ccc000071ccc00f53c38003c03c3005f3338f838033300fffff8f83ce3fc00ccaaa00034daa800ffffe000200003ffffffe0003403fc00
  | 0, 12 => 0x5f333fffe00003ff000000000bfc03ff000000001ffffc00f53c3f00200000005f3338f830c330305f333ffffbff33fff53c20ffff03c03f553038003f03c3c0
  | 0, 13 => 0xcc2a20e034c2a03055303f00380303c0553038f838030338fdbea0e734dbe8365f3338f838e33000ffffff00200000005f3320e038e33030d53838003c038300
  | 0, 14 => 0xccaaa00034028000fffff8f83403fc00fffffffff4daa83600000707cbfc03ffffffffffff03c3c0f53c20003f03c000000007ffc3fc00ffa0ccc707c0000000
  | 0, 15 => 0xffffe0e734dbfc36fffff8003ce3ff00ccaaa0fff4daa83fffffff003403fc00ffffff003fffffc0ffffffffff03ffc0f53c20003f03c000eeffe0e734dbfc36
  | 1, 0 => 0xa0ccc707c71ccc00ccaaa0fff4fea83f000000ffc0fc003fffffe0e73ffffc36fffffffffce3ff38aaffc0ffd4fffc3fffffff003fffffc0ccaaa0e734febc3f
  | 1, 1 => 0xa0ccc700071cccc0a0ccc7000700ccc0ceebe0fff4daa836fffffffffffffc00fffffffff403ffff00000707c31c00c7fffff8003c03ff0011001f18cb2403c9
  | 1, 2 => 0x5f3338f83fffff3800001fffcbfc03ffa0ccc707c700c0c0f53c38003c03c3005f333ffff8e333ff00001f18cb2557c95f3338e038c33330eeffe00034dbfc00
  | 1, 3 => 0xf53c3fffff03c3ff5ff3e00038ff3c00fffff8f83fffff38aaffc0001fffffffffffe0003f03fc00fffff8f83c03c300fffffffffffffc000ac3c0ffc0000000
  | 1, 4 => 0x5f3338fff8ff333fffffff003403fc00fffffff83fe3fff8ffffe0003f03fc00ffffff00200000005f33200030033000000000000bfc0000eeffe0e73403c000
  | 1, 5 => 0xaaffc0001ffffc00ffffe0e73403fc005f3320003ffffc00ffffe0003ce3fc000ac3c00000fc3c00fffffffff8e33338ffffffffe00003c000001fffc0000000
  | 1, 6 => 0xfffffffff4dbfc36eeffe0e720000000ffffe0003f03fc00f53c3f18ff03c3c9fffff8f83fffff38ceebe0e734febc36ffffff003403fc005f3338f820000338
  | 1, 7 => 0x5f333fffe00000005f333ff838e333f8ffffe0e7200000000ac3c0e700fc3c36ffffff003403fc005f33380038e33300fffff8f83403fc00ffffe00034dbfc00
  | 1, 8 => 0xfdbebfe73fdbebf6ffffffffe00000c75f333ffff8e33338ffffffffe00003ff0000000000fc3c3fffffffe73fdbfff6a0ccc707c4188806aaffc7001703fcc0
  | 1, 9 => 0xa0ccc007071ccc06000000ffc000003f00000000031c000033555f000b0157c0ffffe0003fffffff0ac3c0ffc0d8283633555f18cb0143c0fffff8f83ce3ff38
  | 1, 10 => 0x5f3338f838e333ff00000000000003ff000000001ffffc0033555f000b2557c0f53c3f003f27d7c9000000001fffffc0ffffffffe000003f5ff3f8f838ff3f38
  | 1, 11 => 0xdfbbb8ff3cfbbb3effffe0e73403fc005f3338f83be777f900001fffc0000000ccaaa00034daa8005f33200038e330005ff3f8fff8e33338ffffffffe00003c9
  | 1, 12 => 0xffffe0003ffffc00ffffff003402a80000001f00000003c0fffff8f834c2a830000000001ffffc36ccaaa0e034c2a830fffffffffce3ffffffffe0e03ce3fc30
  | 1, 13 => 0x5f333ff8f8e333f9000000001fffff38aaffc0001ffffc005f3338fff8e3333f5ff3f8ffe000000000001fffc31c03ffa0ccc000071ccc005f3338f838ff3f3f
  | 1, 14 => 0xffffff0020000000bbffdf001f03ffc0ff3f3ff83fe3f3f8aaffc000171ffc005f3338f83fe3f3f8eeffe00034dbfc00ffffe0e73ffffc36ffffe0003f03fc00
  | 1, 15 => 0xaaffdfffd403ffffffffffffffdbebf6ffffff003f03c3c0000000000b2557c95f3320e038e33030c42820e734028036ffffe00034daa800aaffc707d403fc00
  | 2, 0 => 0x707c00000c7fffffffffffffc36ccaabffff4daabfffffffffffcfbbb3effffe0003f03c000ffffffffff03c000fffff8ff3cfbff3effffffe73ffffff6
  | 2, 1 => 0x1f03c3c0ffffff003ffffc0000001fffc00003fffffffff83ffffff8fffff8ff3fffff3effffffffffffffc0ffffffffffe3f3f8ffffffffffffff38
  | 2, 2 => 0x1f18c00003c9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 273 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 273 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 273 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 273 then wireAt i else 0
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
  | 4 => 26
  | 5 => 249
  | 6 => 1054
  | 7 => 595
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa590eb0e14cc213d99aa5ead11b4d9bcf367ebabf953a59b44dfea0aa5c0227a1d1784199bcd54a8f98fda387e6e17a85f75354835d018a6dd313986620f76f615be6f35e75a535509e80bc46ac8443419f7d503acb0a3b2df2b8aa248409be0ee861a10341d7f0
  | 5, 0 => 0x40e9645840d71bd13e6be9c43dc231b73bb777f23b76d40c3a9b1d3739bd6db438d3973d36ec9b3f35f0c29b33c4b7e333263fb83273b01f3249d7d43222c923315027aa310a39e03097f8253009f7842e0b13fa2c7ef8022bd255c32a45c3a92a359e8f2919627f291509f528b41a3728779c5a2826899a2706d397269b1c9f25b240e42420399a21680a191ff656891f237a4d1e7484dc1c7fffe91b45614d19cf1f5a1931de8518bfb06717bb193617adfcfa15598c03152e28af143947c0139736a91318721a11024bb20ed20e1a0ea111ec0d10134a0cca7f8b0bf100b40b5147dd0a627c8c0771e86904d6470d0433773d038da9d902b5f48501977c41
  | 5, 1 => 0x8723ba20871d2eb887113b91867ed3d685b2586484290afe82fc991a8052bc108045be6a7f79b54b7f5f1f687e0e17a47dae7fcc7c656b1e7ad2c02e79f5591c78395b00775cf52a7741608674e24c877345136b7020f12b6f890f486cc1a78c68cf05596896e4d2683711e0681d6c9767938d3063fbc8bb63cd953d63753440631e2934626f45d26231372d5e9adde95dad145d5da190b75ce60a6c5c6c4dfe5710a6515697595555effcdd55666ec25522ff2b54ce91355490396353e156015325557752fb3cb552a52f0d4e40d93f4e1f34154c0e01114a37e90348ea3c1c47ed92a84773e762476079b34754b30446d2538045cf8dc944d5bd7841e1b4c8
  | 5, 2 => 0xc386f300c32027f2c302f1efc1bade27bea363cabdc98953bc8ff29cbb8628babb80f3a8bb4635c4ba08c1feb8b7ba3ab85850dbb2fafd43b29feb2cb1f04b38b1e5eeacb0c1234baeee2830adee0531ade0f819ad37729cac485ee6a867e71fa6a044a0a60188baa5c330e8a4e77c38a4ca2c92a4be1b73a39656ada299324fa24881afa2477b80a218a61ba1ed6710a187f038a0b5caf69fd92efa9f2a128b9eee28779d1810699d10cc579c9b29839bc708a59ac9f35e9a7026c59a43f6ec978004a59772884695dcaa02940ae0b393528444934613118e03d95a8bf9c4498bec481b8b2f910689786e9b896bb1c48954acce888c81538870d0a1878d1203
  | 5, 3 => 0xffdf1451fe8f1eb5fe891f29fe4ac757fe22d807fc814a8ffc4d0ec8fb03d85cfafbee4ffa01bce9f918cd3ff8ed8e34f88ced8cf7a30fe6f4cf2e66f3cc6a8bf14e1c12efd22c5cefa4244ceec1a540ee9febf9ebd85db5ea597594e75c1f99e445f313e3031430e215f50ae0e4907de0a520e0e08aae6edfab508fdf8ca877df785551ddc9516ddd7efafadc876213db50f807da9ea949d9fff043d8f8e835d577b3f5d54b5e14d528dfa2d45f05e6d1401234cdf97242ccf85c3accace9bdc8ce6fc5c7fccf24c72926fec6666337c511062ac4f4d7a6c3c54ad2c39c08ddc389ad4e
  | 6, 0 => 0x10dcc769108d2ef0104494741020143c0f856abc0f39231c0efe0b3a0e93d32d0e7cf4210e49fc2e0e26c0ce0dc576640ca4f57c0c76b2fc0c3279100b8161930ae66c630aa0ed560a5bbb060a22b85e09edd5850958fe96094cec42092816c209173fe9090ca4c608f4d4d408c0717608a115d808610d06083052a9080a58d507ffcd3907b65037071ebcc6070b6e2706e97e4706e604fe06d75f9906b6b959069930c0067c5815063f5ebf05f3a13e05c78cba0573298d0567fa510524dd280524aa2c03c157d3031b0e220306fda903016c4b02d338cd02be9ad502adb0dc01e875c10176ad7b01766d8100f97fa300ea61a600aaa5e4007d1f410045c762
  | 6, 1 => 0x21d8bcf021d6d25820d3d93220b0106220067cd61f80f2191e135a8d1da40df11d699e501d61eefe1d23972c1d1ee7011d13bb341d030f481cb356241c9ff9f51c4478291bede05a1be92da41bde0d731b8989a61b6b0eae1b30be7f1ae326121acafc521ab3b4f419f58fc019c5486219ae272419575762190d0e0418fafcac18676f73185ae160184d71d4184b91ca17c7472217b15448178028051760c7b51746a36f1736d9ea16ec255516b85f72167b58e8166d087c1653145c162179a015c1806815bd53df155987f91517a7d61487069a14157e51139cc7c7134044b8133fe4e212863df51274662d1263126311fe555911e7b6bb11d139e110fa9004
  | 6, 2 => 0x322c2be6320bafca31f89ca731f0f7d531a30e25318cca7d30fdd81f30f9412f30f8d5e330af087b308b8d4b303ddc31301975582f97be8f2f89bd162f2b863b2e717f782e66f2e72e3c7dfb2e0d9b8e2d776fb92d6ecb4f2cfd4cb22cd5cccf2c569a132bdf030a2baf016a2ba34f602b6dff4e2b4606da2b360b8e2aff67d92abba3112a4073ab2a2da57229e2515d298caa252967649129489d9e2924aae8287155542810361327e4956727e1f9eb27df39e527bf8f0327bc39d0277674312770ac9c276d8cbc26ebfa1426aab89b25fc8474250389a1240dc1c623778ed622e4e37422db9783226fc5be2256efe0222118aa21f40ce021e938f621e14bf5
  | 6, 3 => 0x3f6a061b3f5575473f4d701e3f313b653f11611b3efea07a3ecd8cab3e51fe3b3e15c9fb3dded5823da378153da2639c3cc5e1b93cc117773ca896f23c5d338d3c5919dd3c2d8a3e3bcc4b8e3bc358dc3bb15ba63b7ce9693aece2273ad7d8023accac353aa632123aa1aa6a3a86be6b39a6d15b39347e823914951438cc0975387e57e7386ca5f53861a246385aff6637b2acd537565031371992e83703b23636db4df636a3c09836948cac3685a835364a4c3135fdbf9935fb7c8d35ae06d0359b177d35803823353a4a5935389f9734eea3f034bf0a783452d007340c055d33c91f5733bdf38a3342c8b83331e3d5332ff082331278fa330792e93270067e
  | 6, 4 => 0x4df67c844d28a2c64d1a4c954d1671054d12b9344d0678c84ce69ba94cd4c9504ca5b4e34c68bc5b4c51f1b64c450d694c1264334bfbcd8a4b3d20a54b3060ba4ad794c24aaf9a9a49da4127499b52454966e1a14952d696492e513d4780bd45475940d1473eb64246f55ce746e8148746d9fd7646c1b2c845d63c9845c9271445701e224557a4644516d08944e317154421a80f441e78e544134d1843e7293243db51b443bdc42543a5743a4383eba2434798fc433fa33f431cc06641f2423041e84bfb41d9382741b5c4534197cdb1417ae7e7415916ad41252ce240ff46db40af907040aa334b40a741a840726122404e511b401198aa3fed3e263fe037ec
  | 6, 5 => 0x5d9bc4b85d6cce635d5362385d44b9995cfb0e715be06a935b40b6ca5b2170b85aff25ce5a7232805a2e3ab259b84dd458814a3c587ee9ca582e775e57f9a6c757f0ab5557c8899757c693e357bd5dca578562665745f5a2573d6e155710a65156d8587356d50a27561a934755cefd0e55b5367755a8d8d05597e2a3557784d6555d578a5544f4e65536eee0547db45353d9453053caba2e53b46d8e53a4c05a538a35da52b6c51d52b0740e5270e9b85266c0a751e678cd50fcb6f250c083ea505de6e3503e118a502ac3385028f77f50042a014fdd30bb4fcce5404f9ecc0d4f5e8a284f5651554ecd1a174eb232304e67f97c4e59025a4e0d82644df6cd32
  | 6, 6 => 0x6ce509516c637d706c35c4216c195fe56c11f35b6bc39da96b7d7ea96aca05646a8497906a5a9aa169fdfe6a69db693d69904ec96945a83c6892a2e8683e12ae682bd9346821124f67fda5b66785dc5d678355e2670fc654670bc79767050afc6610641f65fe325e65ccde64654c290a6539ae46650679ec64ef0a7e64dc587464c53b4c636059836335b2836302cf9762d8cb5d62d28e7962c20280628562b16283139e628188b7623a281261f613e661d2dd3a6136b106612d715260c081b760b20f5b608d2adc602cf47e5ffd0eec5fc4a3aa5fae7b465fa13cfc5f7c47355f3c4a0f5ecb30f95e8da9895e8300af5e656a0e5e13e5715dd275755da62f27
  | 6, 7 => 0x7a666c3c7a1335a87a0bcd8c79a44cd9795717047910bfa0790593d379044e3e78b9448078684e62783a65af77e72bb377dfb8f977b0aade774cc6f477391acc772d50a876eb3c5676a58d93767b713376458ebf7603a2dd75aa75f775580d3b73c6f9cb73c3ec9873b91fc173b74bd97344af8173241c62730b44dc72d87a347273e699725c54937244ecfb71cb237671b080ba71a0c84571959c787183ab2f717818f8715db15b715da114714b6098711011bb70db2f4f70d8730870830b5e7056d65b7052687a7045b5c46fd0e1206fc54aba6fbb61236fb97c1b6f6d07b56f31bd816f11f65b6ee0c8586eb17b6c6e85e98a6de80b696d7bb37a6d784d46
  | 6, 8 => 0x8ca0e11a8c7501948c2fb4d08bc03b8d8b34a47b8aa7bbf78a7d5dd18a7a9a9d8a34afee8a008a5989694858895f192488d6051288b8a27988ad1ada88ad0c13888ecd0c88620e108813d62687b1a13f87a7d52e872a371f871a86e486eeafff860042dd85ffcf85859c5ef3857bf6278577d8858575342884fccbd184bfbd7584020eb283fc792c83a9cb6a8371dda782cc14a782b1ae21823e281d81b76d2481684513815b94908131286b812dcc9680d5b09b80bac3b080957b978041186a7ff6ec277fea340d7fdfd4d37ed4901d7e8f46b07e6b005c7e4ebb1d7e2569957dc78b817d9e80da7d76b7087d2fce9f7cfd1ef07b7170ff7b62a7bf7a98c065
  | 6, 9 => 0x9bdf16c59bb0151e9ba41e079b9526e99b5bb1f19b52b2589b1a9d6d9a8a097c99b8138199a9e0379990e40999357d9198e8607398d0b39298957cbb9886466e98847c899711bfce96eca7c59667ce2c96559c6b96250d37957648d49552255f951c56ce94e7b02b94d7dd4894a14a1a947b455e94537ae5938081be934f2dc4933784ad933339f8931980a793196c8d92f9ae4292c61ebb928c0e3291ed552c91d7069f91a39db891605521913fc9519029d4c29020dc259003d8178f8cf8c18f80f1fe8ef96b888ebd2de58ea119658e61df1d8e4e62f08e26e5f78e21c6ac8dc4f0078d9bc23d8d7f7abb8d6263cc8d52787e8cfd17308ceb19ce8ccae75c
  | 6, 10 => 0xaa57abf3aa4adaf9a9ffad1da9bb98f1a955b385a902b10ca8fc3611a8cc5a0fa8b460e8a89a1b07a874ba1aa85cec60a84e7599a836e608a8255610a8251c4ca7e07051a7c8618fa7420153a737f872a70aed3fa7045125a6d41488a6bbd83da6673c14a59a5c9ea544af35a524a2aba4f6a3a8a46db8ffa4093f73a3b4ef07a37295e4a3351181a3235a76a301dad3a292d4c7a246da7da214b22aa1eb8460a1bb9815a187a076a15b6acfa0fc8930a0cb39fca09d1fd1a01537359ff7191e9fd1787e9f4dbd529f4d72d69f439daf9ed904979ed70e099ed629319e796cc19e6c565d9e626cf09dda249a9dd4b7da9dcb64409c39de959c33cacc9beb5a3c
  | 6, 11 => 0xb9047620b8d3045eb8b8baf5b8a0b45ab8378215b79f83c1b78d5200b77f0126b76032c5b75d7ca4b749d50ab6201351b5a229e6b533f09fb4892d2eb4512222b45120b9b43a73b1b4123340b40b2758b40a363cb4065b3ab3ae4ebeb3ac866ab3821ee5b2a179deb2a00218b26a0bb8b258d772b2110892b1e781c5b1d2b0c0b1c834c8b1bc17edb1a7c4f6b19ad526b1627b89b0a2373ab033fd81afedb434afd73875afbc92cdafb9b57eaf9698f9af81c9c5af1ad1fbaec62742aec5bf2eaeb01bf6ae341a2eae2998faadcec977adcd0e94ad4908acacf5700aacd99b96ac90ac3dac671d8fac5d7629aba8a25fab28cf69aac84c51aab9a7a6aa9b79a9
  | 6, 12 => 0xc81b1a56c80c58dcc7a57d5dc72c2d2ac706b6e7c6e378b6c6c8aadec6a5e9eec60b0f82c5ee2296c5eaeea0c58686dfc572457ac474c93ec45d74e5c3d7ebcbc3bd0207c3372a83c2e3783fc2d474bfc2d0563dc1fd94bec135870ac1204b55c0eb8503c0c5fa01c0aefa8cc09075edc0784632bfc32779befa5640be857965be79d9b4be1587d9bd8d04efbd54460fbd263ec9bd015709bcf80b4bbcf6abc1bce7cab3bca3e7fabc886154bc7596d4bc5e719abc17a59abbf31bbfbbf07120bb85a379baec1205bae78f97bad4c7debac24f8cbaa52b5cbaa3596eba7b2fddb9cd3250b984e12ab9695cedb9653685b9580a9ab91fed18b91b911cb9100c86
  | 6, 13 => 0xd9302160d8fccb51d8f58235d8cc2427d897976bd83497bcd83420ded732ea92d70db546d6d828a2d636b048d59af1ded57022add4fef663d4fb4e09d4c450b3d46d64d2d45296d2d43a869fd3ca8f6fd2fe17bfd278f308d23889ebd228ce82d19acd7ed1847f7cd17953afd1793065d0708578d05378d5d00fdd70cf9b61e3cf4432efcf194d6fcf104267cef40486ceb6d8dcce978d00ce766a17ce0776eccdef7705cd7b9857cd4d64d9cd021b4ccc7d1510cc3c097fcc2cdf9dcbd36b36cb849b92cb593777cb3762b2cb2e7331cb1fb958cb0bb8d7cb03cefacab8acd7ca2828fbca011952c9ff4b44c9bf2074c96d8c19c8bad58ec8afae3fc82c5029
  | 6, 14 => 0xe73324a9e7001d28e6ef3845e6deae5ee6da59fae6d59ef9e65553bee55ed9aae514a0f6e50fa160e4db98e8e4bb2c8fe4ae5858e4a374ace458c67ce44b61dae3d77857e3b3e221e39af613e396a169e33f4fa2e2f1f86ae2e8daabe2627d23e253cb3ae22ed3e8e2031b5ce1dd0834e1abb9bde13f80ffe125a909e0d17bb7e0b6be53e03bb19fe013ee83dfec5b18dfbcf95bdf6e211fdf4a8428def7e78cdeceb9c2de3000bcde263384ddcb42eddd580b4fdd4d3d17dd22bc78dcda30d6dcc7d547dcb029fddc75ce8edc6387b5dc5e4febdc049fe3dbd1db6bdbc07111db010e31da929287da4fbf76da3c2bb5da2e87d5da0a38ecd9bc2e31d96a2915
  | 6, 15 => 0xf7751f32f760f6a9f6b5bc52f68924aaf65e2a99f64de476f63bfaf0f61649e1f5ff2455f5af96a0f5ad2c0ef582bca8f571d971f5629414f452d6a1f43ebc84f3d5fa1ff36d449cf353e2dff33a05b9f31d886ff31a1c8cf2a9e7a4f2842d76f1dfc445f183bd6ff120e095f0d596b7f0910b2defd0dab6ef8cabc4ef8bcdfbef19d77eeebdc1fbeea7e7deee89860dee67079bee2d6990ee12c54dedf20b3fecfd23f0ecc73ac1ec41d777ebd12c0feb9e1ad9eb24c538eb13a4a1eae824d7eac49d33eab31fb4ea90c059ea77d118ea611508e9f74c6fe9c4540fe9a9d030e965cbc5e93d8c93e93527ebe8f79ec9e83e6c7ce7efdface7e42d54e76d2b64
  | 6, 16 => 0xfff2cbf0ffcabaaeff5de919ff254370fe842064fe6faf54fe31b36bfe30dc64fdf4a2a0fdb86f11fd93ab53fd6e64c1fcc76a46fc7f329dfc7e62c2fc697111fc3c9ebffbe655c0fbd3205ffb541d03fafde7b7fad792e2facfb439fa9321d7fa03d9bcf903a508f8e97888f85b91f3f80fa0d3f7f65bb6
  | 7, 0 => 0x17c2485d17a9689617a485a017948f0e178b099616ed244d169873f5161a6e1f1605923f15359cfd14c25be714445611141f8fdd13ec0a3312895f39122bc8a911f546a611c9fc59116979de108cbea2106f5f36106602d21038dfc10f52f7e70efe0b3a0ef521b50eccb7400ea161b30db6ae630db3a33c0d359d660d31a8270c5bb0680c11c00d0b8bbf6b0b5d6d290b198ec00ae68dfb0ae213d90a5f088e0a5133e109d82e5009d73f8709c8d28f0954eda108610d060858d43308165c680801277907852a5a07540f08064069db0626d89105fae74d05a02dba0499b2c10451cc9a0402104d02f5fddb0122554d00e84b5e00ae733b003d46f1002f4827
  | 7, 1 => 0x3652515a363bc04335db2393358f846f3578c84e34d1c21a33513a60329731d931b30d7c313507a63105dd4830b17a1b30a941482fd35fd92effa8612ee5f83b2e97aff22d6782ad2d54bb612cf45da32bb186fd2ba13a5c2b5379482b3f852c2aa950482a2da572292e66d9287070472564f23a2563fe1925029ba324f1d90e242a74e0241a19e723f62a9c23a42b1a2358f6eb2232fccd219525c6216e7aa220bd10b42029837b1e08fcca1d8af6f41c59361b1c4478291c02e4e51bebd8d51b7dd38d1b3be7891acafc521ab4d5741a507ec01a28899f19b15e681983ef5b19728323196926bf195708111952415618bc18ae18b98c20189246be17c51894
  | 7, 2 => 0x4e26b9014df67c844def43ed4d90f8004d2885244cfebf194cd3f7294c86d5c94c50a0f34b8b4c2a4b36c4a04b0d465449c137dd499102a14969bbff49579d5148e4e5c048be36e948bd6fe847e5621747a51ae0479295b946f3f1d646e757da46d95771464f4406463a0f1745d1eda1452de031452bb7f644efaef6448b5842443331984389e25842a809fe417604ab4167ad0c40fd5c89408d4406400015073fe16c1f3f5575473f1911403ef2c9303e51fe3b3e22f7d83d7b1e3a3d4b1aee3d084ce73ca49d893c5cd0913c0f54cb3c05e1c63bec8b093be83f2a3ba453603b9517d93b8c25f93b88345539a4d20d386dc675376a4f6936a016f73661bf25
  | 7, 3 => 0x679e3ab86768e191673423ef6722ad0067108e526650e12d664a2e4d6640f86d6616fde36608c413655e0be164bb1a68644d152063ff7f4763d8096f62a89ff76257e37661d2dd3a61b0ce8d61279f2a608d2adc6013f4555fecffb25eec2d245e4f53365e4e7aea5d017f515bcd8fcd5b69e4945b40b6ca5ac80da45ab5abb15a910ab559bf3e1359a57c0a5975055f58c7da5456c6698056b41d9756713ef9563d6c9d563a3637560409b2559741d654bb1162545907f852fb4385527d3daf526f455b52652dd55252bd0d523d92dd51d26b8151b439c45164663951529dc450d632f750c1bb7d50556e955041da2f502e2e444f85907a4f1c75a54e31041e
  | 7, 4 => 0x89cc6f6c87263362871dd38d868acfaf861a5c8185e77d9d85db4289857f377785203f78851f22be84d2c17584135e95831991368302b3d6824ebd7680b18522804dee4d7f2d59fd7e31995e7dd7bdf57c10b6727b7c8fb07adb1b2479ff8fe979fc07f679e86cae78ba6f2e789d435777cbd182773a3b4c76d9ecb176abcfae76aaf65c76a6ae13767b7133764d3db575a3370774b31bd7745f98b173f1936973ba132f739f2b3970694de36f1f7e7a6f0d25076ef35e706ee55b736ec8ad956ea4acc46d5d4dc16d08e2276c96dad26c7692176bf88c416bee9c076bbf6b7e6aae48df69fc3c1a69a97cd669904ec9697c398369415288690b0d396874221a
  | 7, 5 => 0xa396f37fa3091510a0e18795a022680c9fd23c049ec303e29eadcef39e626cf09deb9d439de491ff9dd97e959ccdfc249c4ff64e9c26fc249c0a3ca09befd61a9bea8a5f9bca85189b8b7f669b8406529b4c7f429b2022439b0e75849a7f96a99a2c96739a00e6e399d4553f9990e4099839f57d97e4107297de63a8975031b796f519d9966e67f095d3ae3195bedaca956af0e494ffe11f94dbd1b49492ddb2947f4d459437159c935864a692c42ceb92953efd9291ef969242763790943691902d5b0c9021fca58ff96af68f8b65ae8f3934cb8f0950aa8d0214918cbedd858cac4f718c97eb368b9a7c8c8b3625d88b33f1af8b02f4388ac1d3288a898891
  | 7, 6 => 0xc08ae272c088584ac0701b3dc060a091bffa0036bfb0bb14bf8bfaeebed6e330bebd2cbbbe05b1b9bd87abe3bd15572dbd124211bb389c78ba47a138ba2b822db9a8c71bb91fed18b8db3bf4b8b93da7b83b37d1b7aa7e56b7a61d85b749d50ab5ec2866b5e0fc76b40748eeb401a675b3034916b259a973b258d772b2383e46b19e29acb158ad0fb14a7c74b0b62913afe37ca7af99e6ccaf359018af0a244eac584a90ab7128a0ab6f0361ab042501aaf0fd8baabb0592aa454a00a9536d8da8a1ee20a8845e94a8558922a7de7870a7d65a1ba77db8c7a6bea662a5ef21d7a59a5c9ea55b949ea54975f0a5312b42a4fa95a5a429100fa4234630a3bebdf8
  | 7, 7 => 0xdf1b03fdde7c5035ddb2f137dd93ff54dd44ebefdc64a835dc06615adbcf7b96db7c6105db2c04c2db27b5cbdb1575efdae1e332dabcacbbdab6ff36da5e734eda2371fdda067d68da02dafad8387e39d830d4bfd80e38fad7fdd228d7c3a15ed702273cd5caa58dd358ca24d2cbc550d2b37aa2d271ba71d175aa0ed111535ad0bc3a17cf1a6defce16f6e3cdef810bcd52d7cdcbdb705fcb5387c3cae5370fca94fea2ca323fe6c9d81675c9ad816cc972257ac90dcec6c8fabac6c87c4895c82a4e78c708d5a6c692210fc68acfd0c629c73fc5ca4838c4fc5645c43bc065c437aadcc406744ac3827a75c3101f35c169a7a0c11b76cfc0a94172c09467ea
  | 7, 8 => 0xfa02b812f9554771f92dd199f8ec2452f8037aa5f7e1aeb9f75ba0adf7096ae6f68b6510f61649e1f5ccb364f582bca8f542c7dcf4fa5cf0f46969daf43c55a5f39ec08ff07125e4f071128bf05ab396f0522384ef2e9b0fef2e4d3deeca28f2edacebaced69ac1eed1e51c1ed1325f4ecdb2a90ec663512ec01c0ebebf3dd49eb373cc0eb05af72eab44034ea5d6b67ea5d0618ea483678e9f914b3e9e3dfc4e8f3ed30e7c6b1e2e7baf5ffe78c552be7311744e72b167be6527f1ce5f93c5de50d18f3e4c331b8e45de151e4386609e399ff01e3412cc1e2fd486de2e2b38ee1f09bdde1edd638e1b11c47e183f5d5e159424fe1120fd1e006d2d7df890945
  | 7, 9 => 0xffb3f673ff731af6ff123350fee73185fee14d72febb539efe971ab2fdcf547afdbd35ccfd76da79fd1304b1fcd91e0cfcd4c3e5fc0ab35bfbadfa39fba0a51cfae9475ffaa3a2ccfa359d84
  | 8, 0 => 0xf9554771c708d5a6c68acfd0c43bc065c0a94172b158ad0fa0e187959437159c8302b3d662a89ff74e31041e44efaef6448b5842196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x212201010010c0188040020014404001010c20000218621008000001041000a621240000500852000012a201000004003880000860804000053109202001022010000144204800008610840200324402000002c861008010c4108040086080404000004010400212201000008420080400a22184020043002201a60808498062141430c0400000000074c10109302caa182018063109100c0a18421006038c42440300
  | 1 => 0x1080000001004080000218202000000a100000000508100000100400000020820200000061020000084881000002004040020212400001008520000080429010010d10080000a2102404001000e2020010a2010000080210804004288040400204402020008005100000000000100020024400002544020200280429010010c0288040020212404000208420100282861008004004880800241004020043080201
  | 2 => 0x40808000031040800002002040000085102000000908100040018800008601c4020000012101000000908000040018808000010a200000010410200000030808000002840400001082020000081102000000708080000120404000021820400000c01020000003080000000084080000102200000010c100000000000080000000000000001c20000000c4101000008488000000008404000001c2040000000002
  | 3 => 0xc41008000082080400004350c201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x860c003070c181000c18300020418502042030400080
  | 5, 0 => 0x1c205050214c982e00b15284c90a222880c183c7051a3058a1414488
  | 5, 1 => 0xc75219326caa3441509b406cd9f3c64d1b34444163a68e0b0a44d9a
  | 5, 2 => 0x5cb562b186d5161ea4528182852714911a63080f020a286123495085
  | 5, 3 => 0x62c089a0a251a230808912c813a624b87195eac71514494293664a0a
  | 5, 4 => 0xaac29a308cc8540784993cc19294c345af2a50a8e5c30ca00a6870b
  | 5, 5 => 0x6828d266660da91ea932610647ab14bc28a328c2a3407d3853c6920f
  | 5, 6 => 0x1c28d9d0a84d14306970e2838c9b1614488147448c3664bb144d462b
  | 5, 7 => 0x19302850c46504b01868d17328c28934282891e64499
  | 6, 0 => 0x54f5545290de8588142c3850a0bd80fdf3d78ec28574e95397015bb6
  | 6, 1 => 0x8d1c2cd54163cc2f225aa752a4c60af63460b223aa7a142c654f4285
  | 6, 2 => 0xb063bfa2a82c8551c2be0aa9f4875346440b22250553e3ba9eaa739
  | 6, 3 => 0x5516343b112bd60a2d7bea32de4880faab77cd95368c1550555529d2
  | 6, 4 => 0x751a0398ce153d6caa3d4552e3b955463b992fec8554f6385a32e24c
  | 6, 5 => 0x9052d55a216248554605118a82b79e298bda31a0bda3182999ea82b9
  | 6, 6 => 0xa6148aa0ada13aaf102d2894a885ab4e1d80a15b4a833e3d38031519
  | 6, 7 => 0x551a2050b563c08ca9b5b0b3dcbd1916bbd28f9f4aa71a3c97415d2a
  | 6, 8 => 0x54a82d79f35eb954f60450b6c2c355702d776d82c0737153e0aa828f
  | 6, 9 => 0x8d60fbd74d9e059ee9f05a0a9fd37b75ebc55460059f25ecf55365aa
  | 6, 10 => 0xaf62c890169850b546527d19c2ab0d82998c15b2a7af42c8a615ed3
  | 6, 11 => 0x1815e927b16385551df238ca952a40e2ad20ae5ebd0a14f05753db41
  | 6, 12 => 0x75382bbb0e9ecfaaaa9058c16ad2a3025cf0b5d55e9adee3e9b3a005
  | 6, 13 => 0x89464050b11f36541428c8161ebd8749b8596169beb0f66bd0af5faa
  | 6, 14 => 0x545aeaa6d6ec057c1550c88160940af6142b1542d5541552a8d51f49
  | 6, 15 => 0x791a4bb1975cba551e34a753dedf0b182c6913e2aa54e9cc7a81533b
  | 6, 16 => 0x55482d20a568948f5c2cd8e15b368d125aa754d552a5015059ee5558
  | 6, 17 => 0x7349cdc9416c4d8a15cbc8b0a3d829182bd3125f859f21eaa84160d8
  | 6, 18 => 0xa15d3da51ae397ef552a737d53dbca9b6032142857cd9c857a16405
  | 6, 19 => 0xb49505a4eea48af2e3479f01e857aaa2d87af1ccd8815c459a3ac5b
  | 6, 20 => 0xb0e6198d5584f78f5552870a15374a95407ad95460b1955854a9540
  | 6, 21 => 0xa16905933dc055519ec60a15c3d0aaa44f54a9e857301cd090aa1aa
  | 6, 22 => 0x545153d0aa94bf7a16205551a343b72ccbd81182aa90aae375432f40
  | 6, 23 => 0xb0aa04b5761e854f2635d7b61ebd7d724bd802632aaf1ad8d8d0db46
  | 6, 24 => 0xa1553d8b020d1a4e61050b402aa792d5586d1eaaa7b0952a7b026c2
  | 6, 25 => 0x155d551a541d3e74b69460a1555876aa85b7b6df618d31f2abe15d05
  | 6, 26 => 0xa1553d5416ed38d226d20aaa244a30e93c19182cc7aee30cba14285
  | 6, 27 => 0xa163bd8cf550c0b15505850a157ab1c2c6bb5e1517f3220554e9e5c
  | 6, 28 => 0xa3168a2741553e6ee5e8a782842a78a955fa2155050a142d80b342c6
  | 6, 29 => 0x871e9c6b0655488961544bd11546bd19d3db14ae620b3d54454165c0
  | 6, 30 => 0xafaf430b1d5050a6c2be8a15b2a8ed954688fd514554de55a47462a
  | 6, 31 => 0xb3c2c78caabc78f542c654a82aa93042aa7551cbd551dd2a91342aa
  | 6, 32 => 0x28417af42d30aaa2c40a15d287b015058746bcbb6a9ec59ca9539
  | 7, 0 => 0x8d025856f06046811a0408ef5ed58d6e2c68d1d5468f1e02a6d1e3c6
  | 7, 1 => 0xb223c89a15b368d1a9d30b002aa94163aa9301d2a8f76047793e7c6
  | 7, 2 => 0x811e8408c15e857775ebd7d029050b36346a015fc78d015478d6e040
  | 7, 3 => 0x8edec400b023cca54a3c78f0e33854f23c6751a5aa810235c8d5d505
  | 7, 4 => 0x551a9408caa3c56f1e046811a0390a160505526040551a05c8cfe1c6
  | 7, 5 => 0xb1a3c70aa82c655623588d1df2a756c2c7a2a82c65556305815e340
  | 7, 6 => 0x80aa4c7a11d5408f182aa0b0dcb95416347bd1a04754ee446bb02040
  | 7, 7 => 0x8d31b4a551a005ab1e985812c2c68f182bd8f042c79eaa32a7d1e340
  | 7, 8 => 0xb1a3407edc28581166aa0b1a3477b182c78f1d5465542e408e163c6
  | 7, 9 => 0x8e163c684dde408d002b855029400b01f578d063409f1c2cc8f1d54a
  | 7, 10 => 0x8f1a3c47eaa0aa75002c6550e35b8d1c2c08d023378c162c181182aa
  | 7, 11 => 0x731e3478156346b71d5478f602c8950a6c7851e0058d420468c164c0
  | 7, 12 => 0xb1e3c7812dc47551a247891a04599763c654142bb817554d8d723c0
  | 7, 13 => 0x80aaa460aa82dc811e3c68f020409101c478e164c66f2e3aa7d0e33a
  | 7, 14 => 0x9519f85971e3c68f19541af6c2aa8f1e0478c155407ca82aa80e2346
  | 7, 15 => 0x811c2c60b1e3d58f182c6835ddc6bb026c68d0238599182aab761e3b
  | 7, 16 => 0x9b0e355811ae408d1c2c5555e0408f1d5468ca954094163aaa31e305
  | 7, 17 => 0x811a3409f22051a31e3460aa9dbeb8e952a92f2847711e0478d0a3c7
  | 7, 18 => 0xaa0538ee202a98aa3c68d1e2468d18285
  | 8, 0 => 0x11a3c7811a3c681023408d02047
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 178 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 178 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 886 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 886 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 466 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 466 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 37 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 37 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18428730087506378847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126299__k10_aux

theorem PEqualNP.Outside.V_meta_126299__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428730087506378847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428730087506378847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126299__k10_aux.upper, PEqualNP.Outside.V_meta_126299__k10_aux.lower⟩
