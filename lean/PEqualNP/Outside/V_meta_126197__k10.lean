import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126197__k10_aux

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

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff00aa000000aa00ff00aa000000aa00ff00aa000000aa00ff00aa000000aa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff00f0000000f000ff00f0000000f000ff00f0000000f000ff00f0000000f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x72007200fa00fa0072007200fa00fa0072007200fa00fa0072007200fa00fa00
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x770022000000aa00770022000000aa00770022000000aa00770022000000aa00
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00fa000000fa00ff00fa000000fa00ff00fa000000fa00ff00fa000000fa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x770072000000fa00770072000000fa00770072000000fa00770072000000fa00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 9), (8, 9), (25, 9), (24, 56), (25, 57), (33, 41), (40, 41), (40, 56), (48, 56), (49, 57)]
def r1sG : List Nat := [1, 8, 25, 24, 25, 33, 40, 40, 48, 49]
def r2sG : List Nat := [9, 9, 9, 56, 57, 41, 41, 56, 56, 57]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [27595584899337]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000303000003030000c000c000c000c0202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831c37a35
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe398ffe77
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 9), (8, 12), (10, 11), (10, 14), (43, 11), (47, 15), (33, 41), (36, 44), (37, 45), (38, 46), (40, 41), (40, 44), (43, 41), (42, 46), (47, 45), (47, 46)]
def r1sG : List Nat := [1, 3, 4, 5, 6, 7, 8, 8, 10, 10, 43, 47, 33, 36, 37, 38, 40, 40, 43, 42, 47, 47]
def r2sG : List Nat := [9, 11, 12, 13, 14, 15, 9, 12, 11, 14, 11, 15, 41, 44, 45, 46, 41, 44, 41, 46, 45, 46]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [51879699089673]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6a542d7d
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000cccc0000ccccff000000ff00f0f00000f0f0cccc00000000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff003c8f32fc3f030e83cf2300345c2b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00288f32ffffffaeabca2000155d6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (8, 9), (25, 9), (10, 11), (27, 11), (43, 11), (24, 56), (25, 57), (26, 58), (33, 41), (40, 41), (40, 56), (43, 41), (42, 58), (48, 56), (49, 57), (50, 58), (59, 57), (59, 58)]
def r1sG : List Nat := [1, 3, 8, 25, 10, 27, 43, 24, 25, 26, 33, 40, 40, 43, 42, 48, 49, 50, 59, 59]
def r2sG : List Nat := [9, 11, 9, 9, 11, 11, 11, 56, 57, 58, 41, 41, 56, 41, 58, 56, 57, 58, 57, 58]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [65125579557129]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 30
  | 5 => 106
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf83b3045f415cc55e1a3a27fdf67fe4edc313309d6a53a37cef444dbced09d90c8d07088c4f17ad9bf680b4cbb6e4304b5b712c4a29b110d9ac0b67d83fe270b6ec0f7326b2af51468f4e7b355edc53b558b73395021b5bc49f720b544b958933cb841423a7c2d6e3a007f1a39430efb21a8fb7715fc0214
  | 5, 0 => 0x8069ad3d7c729c917bc6974c774fc68e74bf188e730a82926ecbae436ec0f7326e74fb2e6c283c9c6b3e2fe96a1c970c670c46a4641c84cb610104c4608556705fc7e6515fa284fe5e51666f5ccf1b7f5c47e8245ba1e76258f87f2157dd6d6856eb0cc355edc53b55c1b3dc531edaa0518fca97511efd44508e2ecf5005160349dda64349ce25c8482dd2cd462e04f244c40fa442ceb56b4260f15b400634443db588ca3cee81e53a86e47f32f551bc3221364631a80ded2f4793972eb3dbda2ce36e2422a642ff21c98ad11ec0079b1c2b91e01a8e1e56175753111466c7a70f63a6900dba9dd00921c386082879d505ecd5a403f690900387678202b60a5f
  | 5, 1 => 0xfe84211af845e756f0dd32ccf0a9b8b8eff65784ef5547deecb908c5eb76522fe80b1283e5ece2a2e4fac21be1f31a5ae1ae5990e13f0746e06545d6ddc13115dd2e7a91dc3fe1e6dc3bea1ad8fc914cd88f1b14cf7e460ec9cdb810c91fe863c45b489ac1458dd3bb78fa15b71e5a6cb6b45a4cb1259e0cb0e3cd33b0b5f857adf15047a828d88ca576a76fa39858959b397c4a9545ce889113e5438f5fb4df8bddb48987103efd
  | 6, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31dabd96f6cf7e460ebc5f363eb5f0be62a967b5099d544d89987c99cd9545ce889374a8b29113e54389a9dbc081e50c077d6da2187c729c9178f12a1a771306257407ca1a6ecbae436cb2dc485bafac8c56eb0cc34638bc0343cbfcf3104786800f0260ba0d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0000000f000000a000a000a000a00808080808080808f0f00000f0f0000f000f000a000a00c0c0c0c0c0c0c0ca0a0a0a00000000
  | 0, 1 => 0xa0a0a000a0a0a00a0a0a0a0a0a0a0a0000f0000000f000000f0f00000f0f800080008000800f0a00000f0a0000f000f0000000000c000c0000000000
  | 0, 2 => 0xf000a000f000a00c0c0c0c0000000000f000f0f0f0f0ff0a0f0a0000000000000000f0f0f0f30303030303030300f0f0f000f0f0f50f050f050f050f
  | 0, 3 => 0xc0f0c0f0c0f0c0f00f000f000f000ff0f0f0f0f000f00f000f000f000f00f0f000f0f0f000fc000c000c000c00a0a00000a0a0000a0a0a0a0a000a00
  | 0, 4 => 0xf0c00000f0c0000f0f0f0f000f000ff0f0c0c00000000f0f00000f000000505050505050505f0f000000000000a080a080a080a08c0c0c0c0f0f0f0f
  | 0, 5 => 0xf0c0f0c00000000f0f0f000f0f0f00a0f0a0f0a0f0a0ff0f0a0a0f0f0a0a20202020202020250005000500050000000000f000f00f0f0f0f0a0a0a0a
  | 0, 6 => 0xf0f0a0a00000000f0a0f0a0f0a0f0ad0d0d0d0d0d0d0df0f0f0f0f0f0000f0f00000a0a0000f0f0a0a0f0f0000303030300000000300030003000300
  | 0, 7 => 0xf0c0f0c0f0c0f0cf0f0c0c0f0f0c0cf0f0f0f0c0c0c0ce0e0e0e0e0e0e0ef0f0f0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c115140c905040c904541c605040c904f41c604540c914b41c604f424138d424114c41c614b40c914441ca04540c920541c614440c20404
  | 4, 0, 1 => 0xc968546c904e40c958541c6685424604541d705940c905841c35c441c658540c115540d404540c9152418115341c61524
  | 5, 0, 0 => 0x1dc04531470dc14451e4701394370968e51c372349470da39e50c904e794389c58e51c3701854372039351c37ce794370958e51dc19a39470d639e5743241395c24604e5
  | 5, 0, 1 => 0xdc04ea5680dc04051dc18e11470c9045570138c4d4718138551c37168d479dc04e51c37052d4770606350dc3844d660c139e51dc04e354770e48c50dc0634d650dc04e5
  | 5, 0, 2 => 0xdc24839470c204e51db04e79470ce11e51ec0dc114324138551c371a8d4771638c51c370115401c604540dc2418d470dc3ab51c306379470dc04f51c318115470dc06a5
  | 5, 0, 3 => 0x1f2701394770604e51c370ec5470dc3b050ef7013947b8604e50dc04e4d400c904541dc68e31470dc050570904e31470c1b5e51c139e3147b1c05950dc24e114729c04e5
  | 5, 0, 4 => 0xdc3924d470dc05850dc0454d470dcd635983701394770e10c51c3720397489c04e51dc06331470dc15251c37048d4370904e51c304e7947cdc04e5b8324139470dc7ce5
  | 5, 0, 5 => 0x1dc04e314370939250dc58e4d770dc04e51c371a15470ce49e50dc24115476dc04e570604e4d470c115e51c3d8115470dc06351c3716154770639251dc18115477013915
  | 5, 0, 6 => 0x1c604e794371a39350c139e4d470dcd4e51c35c1394770658e5e03701394370139551c3701b54351c04e5
  | 6, 0, 0 => 0x1c370138060070dc58e51ec0dc04e600770604e51c389c04e61c370604e61ee0dc04e600370139351c370904e60070dc39250070dc04551c370139361c37013856d070dc04e60070dc04e51c373904e6
  | 6, 0, 1 => 0x1c370139e61c3d9c04e67470dc04e600770138c51c370138c61c370139960070dc38450070dc06351c37013a361c3f1c04e61fb0dc04e6e870dc04e60070dc68e500370904e5a070dc04e60070c139e5
  | 7, 0, 0 => 0x70dc04e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc40c03a8c2168c2062f83a8c7968e6272d2440
  | 0, 1 => 0xd2168d256b0785407c57c2060d03a8c7840c6040
  | 0, 2 => 0xc23e8e6040387bfd7c40003bf19d8d3fc573de97
  | 0, 3 => 0xfe67338403ffffcc7bfcf87abc6270d0128d2568
  | 0, 4 => 0xe03a8ffc43fe040f83a82da94f8000c216ae63ff
  | 0, 5 => 0xe7840ffbfcfa56bfa7eb1050905a94003bcffd6b
  | 0, 6 => 0xfa440d7fffefaf6fffe8f8128fa7e819c000198c
  | 0, 7 => 0xe7bfefe3faffe72f677bff840
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff80fd38052d7f00072fd380fffffa427252d00
  | 0, 1 => 0x52d7f52d7f02c7f02c7f00072fd380fff80a4200
  | 0, 2 => 0xfffffa42000007ffff800007f5bd8d02c7fad280
  | 0, 3 => 0xa427200000fffffffffffd380a42725010052d7f
  | 0, 4 => 0xfd380fff80fd380fd380ad280fd38052d7fa427f
  | 0, 5 => 0xfff80fffff52d7ffffff52d0dad2800007ffffff
  | 0, 6 => 0xfff80fffffad2f2fff80fd380fff805bd805bd8d
  | 0, 7 => 0xffffffd3f2ffff2f6f7ffff80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 5 => 21
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5ccdcc1ec490353de970eb3dabd96f6d9847883d0fd7416c488fe9b9d149ed09d137cb0987c99cd959286bf81e50c07795292f676ae97095ffd09795bafac8c4602f55d38c9eb1633a9b2a9308138b10f0260ba
  | 6, 0 => 0xbc640ccdbb341e127a230fa4638b81de3d562263
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 106 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 106 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 9), (8, 12), (25, 9), (10, 11), (10, 14), (27, 11), (43, 11), (28, 12), (29, 13), (30, 14), (31, 15), (47, 15), (24, 56), (25, 57), (26, 58), (28, 60), (29, 61), (30, 62), (33, 41), (36, 44), (37, 45), (38, 46), (40, 41), (40, 44), (40, 56), (43, 41), (42, 46), (42, 58), (47, 45), (47, 46), (48, 56), (49, 57), (50, 58), (52, 60), (53, 61), (54, 62), (59, 57), (59, 58), (63, 61), (63, 62)]
def r1sG : List Nat := [1, 3, 4, 5, 6, 7, 8, 8, 25, 10, 10, 27, 43, 28, 29, 30, 31, 47, 24, 25, 26, 28, 29, 30, 33, 36, 37, 38, 40, 40, 40, 43, 42, 42, 47, 47, 48, 49, 50, 52, 53, 54, 59, 59, 63, 63]
def r2sG : List Nat := [9, 11, 12, 13, 14, 15, 9, 12, 9, 11, 14, 11, 11, 12, 13, 14, 15, 15, 56, 57, 58, 60, 61, 62, 41, 44, 45, 46, 41, 44, 56, 41, 46, 58, 45, 46, 56, 57, 58, 60, 61, 62, 57, 58, 61, 62]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [69540873046281]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 46
  | 5 => 281
  | 6 => 1267
  | 7 => 552
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff56406cf8835a52f7e27a99f7a09d90f56854bce9418ce5e5e304e1e39fed63de27f18fdbf0f630d4ef382cd41888e1d0384e39c97f8763bc379e0cb6c3a08cb249b25cadb051daabd21e7da131bf179d7634f69194d422901bcb7483954f3d7e6f41d16f97754e693a8f23637a0dd861ce83345369ec09524422864d6fdf59470754e545f40a8c4168d1f640e6ef143b723c212c83a0c42c019cb22adbd32f282f92d21356f099104b49a90c9e29c30b9954f002d5682c
  | 5, 0 => 0x3cf563a53b96b56c3b66174d3a5f1aaf3a026b5037ff67c8377c4b0136ceb6343549b02234ffb04634541b6d3285cf3631fee6bc31946bd52f1039352b1ef5c329ea2bc929adfcb9274fa7f927476f26241b5e1322ff1819214e7f8e20ccf9f820841832202215df1ff2bb021fd54c861fb006b91f43ea921b9e5d701b7966581b125f461adb9e201805a1b9167d2c2d15250afe14b9644e12ab12941290aea9118fdf6210f657c80f29411e0d75a59e0d496d2c0d213aee0c7aa53f0b9954f00b5b19dc0a9649090a2c1c7e094617cb08c3b0e5075668c6072b64cc0704195506db186e04fe33b104d4d96304cdc529044788fa0266d07d01980e10013e34a0
  | 5, 1 => 0x72cb091f72c80c816fdc2d6f6ef6f9436e3d98236d17cea06c06a9a16bfbf2c76b59b7406a3650f56a0153b269ad1ed068da20d16766630d65b9bac8659d9bbd65441f1164f7f0f6647506ff646d9f036436b26e62ce66a4623178055ebcffd05dc49c54595c1408592b3bd25818233557fb429a574d087554d868b6509447fe4f99479f4f6e7e7b4f2f3f664ee4701c4e737e1c4de961ec4d4abede4caca90f4c072b014ba9d3944a78b6374a750b264a6d97204a22bbb549f83b7d494f41a348fcf23248f11eee47a2f4bb4795c30b466ff98846196ab944a3d5ae438f6687436f32b04306acc742a850eb4263e0c0414ccc133fe4f78b3d0fbe1a3cf797bd
  | 5, 2 => 0xae505224ae0358b2adf4cba4adcebfa9abad5a76aaef778eaa497505aa3f913fa78c4163a35d6491a2d9fa35a2cf99e4a26f9a0ca10fe3eea0e33eb49f7368c79f4e6a9b9e406d659c2d01429b19e4fa9aa090eb99f41b7799bd0b2a99357c6297fe80f9961b01f29549abfd9446fee09378ee89915deed98fda7d088f8fd0868f4e14e88f4176b68f2a6f258ed81fb48ebf30178d9347b78d4627698c4b270a8bd5ee5a8b7fa6a18aff0e5989a2db8788c1ecaf8726ea918722431486d49b2086c8bcae862ff22b85c6f34b84fbae0983c17a2a832b440281a6a96f806a2224800ff5d87e84b9ad7e039cc77cc01cb377b49abe777950a874fa715b733315a8
  | 5, 3 => 0xeb3edb9fe6b07d74e4310599e2caf973e2920b27e22d262ae16c41a4e0ca4958dfcf48f9dec00147ddb055dddd89402fdd6575d2dd2c7684dcaa93a2dc541ec2daab0c80da411dc9da18ccb9d7fe8abcd7cbc465d7ab1421d77c86aad69790e9d656bd27d5c6f9fcd3aa7ccad31e2826d2ae72e6d129d0c6d1062237d0bd167ace834fa1cba49ca0ca074b1cc7c54140c6dbb81ec69f77bdc6337b07c33cd187c23753e9c1899f1ac09dcbb9bf482e1dbf15674cbe8c023bbbc633a1bae13de0ba346190b965d6a1b81913bbb7143ee8b6f81fddb5ab5f22b3edfc81b2f2fc22b22e64f1b226a251b1947ebdb1931577b1072e54b09da929af1a9527aed13268
  | 5, 4 => 0xff453e60ff3db266fee4d601fdbf0c7efd5cca75faac306af9d67bc5f913ad88f8d16fe7f7100b90f56f7b71f54d0751f50cd68ef4caf985f4273dcef3cff926f31e4cbdf2d91013f2823eddf16ef484f02ed80aeeabbcadece3bbeeec61d90cebcc7492
  | 6, 0 => 0xc5be1980c01601d0b8161930b7da8eb0b7960a60b68d72b0b36cbf50b052fcd0ac884410aa50bd80a592bc10a19799809b64c7909b03469097f4255095e84ee0953698608eb11d108c3b0e50843fd8f07c8b08607c7e41907c6c80b07b9042007348bfe0701843d06a21a96068dc3d4068b2e4406533b140644bf33063e36ac05ecc2ee05bfaddb0590e17a057bb1150573298d0567fa510558271f05429e0d05358600043e120c040969b903fe10b503cc60dc03bed4570330b353031d95300306fda902a6975902a4740d026f29ad0253055d0252249c0215f50401f8211e01766d8100fd20bf00f8abef00f7920200b4d15a00ae9518003143910004ac72
  | 6, 1 => 0x18b1b33e18917f94186580b11862f0f8185ae1601837dadf1821160817f8d4a717b900e117b154481782dbd41746a36f173fcca6170095b516e4096e167d2c2d166d087c165fcdf5162179a015b13aed15a93224152bb1b214b290cb14550ac913ce865113812d7f137eabf9137ce53a12f301e312e14d0512d7e57c12c8c41612b7be2112a8bcce12a8906c1226ee9e1215033311b9d10d11a2fa931182c6e911800c6c10ef39b010ee966510bf0909108dfb00105b092c1033564c10009c120fb68fff0fb57c4d0f7f57400f7412130f73cf570f3810920f323d150ea891aa0e62498b0e49ffdb0dc576640dac61fd0da2053a0d74f9e50d5babb30cc81e7a
  | 6, 2 => 0x24f266bc24c4f0552474c2ef23d9d68423adb933235fe5c222fc9bdb22f43aa022e80b9822e4e3742287efb0223be33721e938f621dc168d21d8bcf021d6d25821a855fe2163aa032144933e21090dae20f9416a20a75a51203d8d451fbbaa661fb6c0891f7df05c1f66c0511f6445561f5860f71f4a28031f3a37181f14d9b71ed2190f1e81c7a11e78db831e4d23601e44f6091e377bea1e3297741daac1bf1da213231d76f69a1d2f16471d278a4d1cb356241c6349011c512d171c0363ab1bfc7eae1b9f26291b30be7f1b0575741afe0d781af134ed1ac720e31a84de3e1a795ca61a485e3b1a385ea319f7a8a219c7415519b77579192bea8f192294b8
  | 6, 3 => 0x30ce4fc130c08bd630b6f38d3094ea7b30556e953022c3092ff4f1b92f92e6a22f79b7492f3c93172f3c64222f2fa5122f16dd022f14e7322ee471112ebec7ca2ea62dfa2e5afc922e2316352e07df032d4599c22d2193672d1319052cfd4cb22cf5eb502c90ca102c8fd8572c625e172bee14442bb13dc72b8adfd02b5375142b4606da2b1db08e2b096eb62ae868082a99a6222a8b74442a647d2629f7e70b2996a85b298071452956ec452944f1c329224b1f28b9c5e4289f8af2285367de283122c227ba451d2726b7e426e0140526aab89b267565b7266d010a2652e821264570c02629066926135ace25e7b16925d1f682258767b8256b4f0e254f9c34
  | 6, 4 => 0x3bd217023bc9a6543b8c1c7e3b8623143b7296e23b5567003b4c5dfc3b3a508c3ad30a813aa5591d3a5309ac3a3a1a0f3a11cbe439aa4f6c395f96ae39237b23390e31af38cc097538c11161388fedea3827a0bb381613553803efc037fdc8ef37f8b80c37c61102378976a4373283c9371fff3136fa909936ba470a36abc34b363e5dbd3634c25935ef79a035dcdb85356f55d435636ed434f920f034f7f40134abc1a93471866a3459aef9343da55133f8e2363385f8263383ee52336f124e333a7aef32fa5ae232dfd22e32d318b332b29c3232a33c3532a284ca32a1d489324f8518322135be31dcbd1031aadc23319a2cef3161e8d8315ba02a31543f25
  | 6, 5 => 0x4817ca0d47a7eb3a47a37985476239784741eb1446ee71c146dd76b746c1b2c8464e471d464ba709463c379046203efb461b7ae345f8d42b45ec42b745b7ad3445b258cc4547719245166e0d44ae779d448e9c834479c3844421a80f43bdc425439c615843611f16434fe5f1433fa33f42eaf4a042e2380a429c0f904298d5b3422d12f3422a1c6e4205487a41a273414197cdb14195ebea417c5d42417ae7e741794a5041730c3041700fdb41623a32415c153940df7ef740c495f5405b7251405380cd403108bc3f7e96913f53e8783f36085d3ebf5c103eb6d1df3e9d9ec33de6e0fa3d75a8ac3cf948e23cf58d303c6c0cd93c5d338d3c4fdf293bd37f5f
  | 6, 6 => 0x53ddd8b05391b86c538f4e0e536c478d5351f8ac53494de15302a98252ae20a1522c2f2951901126513c898e50c083ea50b6235b50a52fd5506fa71d4fd13fd14fc5ead74fb3e0ad4f5a6fd74ed591294ed4afe64ec6e29e4eb232304e8eef6e4e5bd89b4db9c2c54d56ba054d3c625a4d28be384cad02654c8acde64c7d48184c56edc04c2a17f44c2526b84b976b174b3060ba4b014a6c4af277eb4aee52bf4ae56a6b4ad794c24ac954934a8eb9b74a6e249c4a644d854a5305234a4de9fd4a48c1364a095cfe4a01e9b949dc9e1c49bfa0e849b1cb3f499b52454908cdaa48e063b148c9430848926a714881c4db487750b54855c5f8483bd711481eec2c
  | 6, 7 => 0x5ff2ebbb5fae7b465f81eb615f7a025d5f5bd3fa5f3c4a0f5f07bf1b5efdc23a5efd82955e656a0e5e5c21de5de14e8e5dcecf725da18c495d9e8de65d4dc1555d0dff6f5d0b00ad5c9ba2565c99f0b85c0a40625bde15035bb899945b9160315b45a6f85b0bd2ab5adf3b8c5ad137305a4c1c605a2cc3f45a28d6055a1f1dbf59d985c159b3e7c7599395ba59611b69592a4abf590008815893c352588bbe165883ea505857a7c75851059457f05d1757d1332b577e28155728446e56fa3da656ea9adc56ca673256ab69a8569d4e5956662e7d5611a443560c90d155ddc9fa559b09525597600d557784d6552c42cc54ebdac05498b593547db453540cc155
  | 6, 8 => 0x6fd3148d6faf6c706f43be516f0cb6a46f0c3ede6ee192206eb3e5f66e8e9c7b6e89a2ed6e7217746e6a04f06e3412e76d831f866d4c4df16d1ed6446d11c6576d074e006d0489126cc9c6c56c9f13a56c5e9d666c5d56036c3bcd976b5ddb4d6b2ac9b66b22f0566a9051446a06ec3369cad0a8699e398968fa6a0d68c0db8368631d3268576f0767cf8ff967979cc96749fe0e6679e7b56624260866023419657f9af2650679ec64f8b09164e0c09964dc587464b6d3886459d16f640dc4f6639767126365f1496327452262d8cb5d628562b1622c5a9961cd02576198cd606130f73c60d940e660b0d11d60a738d460548a28604db8a7602619b45ff8c299
  | 6, 9 => 0x7a0eec327a05332c79fe399979d5e14979cd3ffc7985459a796125a879291a6078fd629678fc834178da8eb978c7c25e78bbf85c78b9448078af8ae878ae46357875ef667844f76a7817c35077b816f476f1f9cd76c3c04676b254b97692210f760b20f275e51a8175d89c9275cd0a4575482a5075346f6c75319faa74e5467574c58f3474867f457477455b74606f707452eaad743e98ef73ecf2217363353273402b3873400fcb7318cf6c72fe32c272d87a3472c7289e72c5acef72a03180726e3c81725b35777256a216723ff342721a61b571ae64ff715da114715d0ad77148469c71356bf47132376270f57a3e70aac1a1709e2c81707c72476ff5f977
  | 6, 10 => 0x89aec08a89694858892b3fd58924911c891a900689004a4f88a7607c888a453688296a4e88257d9a882028dc880549f0879749d6877d6fae87640a338747535b86baac7986730696862eae4f85c39753859b21168587a55484fa11548498e7e7847b5ba0840c6ea5839ce2a7838f5622832df6f88325fe1982ee16fb8277192482457339822b0cab8207b73681ff0dc881aeace1819b4b088160873d811b1fa8808e89b88001c55c7ff4aa277e7f34b57e6b005c7df7b7d97d617fa17d60292a7d5d7c157d157b327cd2ba8a7cc0cbeb7ca4babe7c810c2f7c421d837bae904a7ba639fb7ba061757b34b5b57b1c54007abfd1c97a88c6c77a7efefe7a278817
  | 6, 11 => 0x94593e89943eff389419aea493f5e447934f2dc49347c93992d3b01e92c383ae92756f129245a8f3920a199591ecf4f5917a56a5915d578090bd793590a93b2e9003d8178fe4fa828faed5758fabef918fa390488f9ace6a8f8cf8c18f7590208f1d7bc08f037d7a8ef96b888ef524c58ea119658e5638628e4fc69d8e45e36b8e0cf51f8dc7fc798dc605568d7ea7078d71ad8a8ceb19ce8ce72b9c8cce6c708cb915e18ca085fe8c2cc9bd8c27700a8bad27208ba8dedb8ba0673b8b9b1af08b92dab68b5a79718b01a6878af19b8f8ade20558ad5b1988ad48a0d8a7a9db88a7a9a9d8a5e0e568a50f3f78a3aeb3f8a34afee8a2f0bc189fe279989e5caae
  | 6, 12 => 0xa44c59dfa4374f60a3dd3768a3cf737da3aa8a42a349b748a344be4ea31461a9a2b76de5a2a9a9faa298a4bda1d0719da1cf4a14a172db3aa14b3eada1388be3a0e2d985a0bf9eaaa087c086a06fa8c1a05481699fe63ebe9fb9dc6f9fb893189f2eb7e69efdaaf79ea6c2f29e92c9959e2dbe589e2a750b9e298c929d67f7269d04ab889cc4bb989cb6f8979c86972a9c7f14889c33cacc9b764a279b624f859b52b2589b2e8cc29af52d419ac708429ac1740e9a8a097c9a67dcd89a5a18ed9a5080a49a3c860299b00c5c9999d6bc9984d0dd994cff77990b3342985f075a98075cab977621a4975ed578974e7f5996e3c84d96df26d9959e72a594831296
  | 6, 13 => 0xb39e9083b3277b73b2d152beb2a00218b27f034db2560266b230d6c7b20d62d0b1ec5cfdb13c9edfb13b4212b09ed18cb071ef27afc57384af81c9c5af0d14e2aee82323aec12565aeb5e1d0ae033efaadc1a9cdada61f2ead81abe0ad7c7038ad37eccfacebaf49ace97308acc3885dacb91e98acb2d3abac878988ac614bdbabe15e49abd72b8dabc3a985ab94a992ab857edeab42051eab23f6dfaac02858aa9270aeaa34fef1aa25c833a9c62690a9b862a5a9697e88a9310235a8048ceea78b708ca6abc496a6826656a655fa48a64f8bf5a63d7091a61d02e8a60b524da5e62087a5e581dda5da4240a562daf3a521e4f1a4dbedc0a47ecfbfa46a87d1
  | 6, 14 => 0xc0802201c063f449c0344e46c01c1ecabfea19b4bfdf02a1bf604482bf5a587ebf30ed24be6c7cd3be25fc8cbdeda28cbdc827aebda4791fbd9da15ebd4686eebccd274fbca3e7fabc77d7dbbc47bcc0bb98f114bb3f33fabb21f33dbad7f76fbaa42b16ba8dda1bba16d929b9c84c05b9695cedb94fda33b903bce1b8f3fceeb8f08f96b8c289cab8a25620b8606fb5b8287c85b80ec8e7b80b99d5b7f58f37b7e69520b7ddf35eb7c8f818b7a8ead6b792a617b76201feb7356adfb7143ee8b7109976b703ac90b6d603d4b5e44f4fb5d5acd5b5bed3e0b5a70676b533f09fb4c9a2bbb4be85ccb4990a5db4892d2eb464d06fb42846ceb4227bd2b404d9d9
  | 6, 15 => 0xcd0d9aa2cd046d0ecc276f8bcbfdef38cbfd5241cbed3099cbdea38bcb2af0b1cb11b533caf82cfdcad08891cabed48aca82ac93ca2828fbca011952c9ea613bc9d94ed9c967dd20c95ce310c8f6618fc8d94f75c8d5d726c8b38556c8aeb230c85246a6c8334cecc82647c3c8121796c80c58dcc786c63dc731f1eac6f45050c6568818c5b9af93c5641599c55226abc52d6e65c4a941b9c43e4c16c3808bb1c370bc4ec36f2174c36b9981c35dd6fcc3404222c33cd187c3134c87c30b13b4c2c3d7d6c269577ec2582b12c254872dc1fd94bec1ed8304c1d5ca45c1c74be6c198ebddc194ec3cc18412e0c1558437c1438dfbc1159216c0bc8af3c0b000c2
  | 6, 16 => 0xda3fbdddd98f868ed96efa81d90b1697d908dee4d8bb3c4bd8ab21d0d88083c9d854acfdd83420ded8282992d7fdf225d7d682c4d7c8ad1bd729bbdbd6fd24bcd6f41fb4d6d828a2d64d8f7ad636b048d60d482fd5ca8787d5ba5b61d5a65f81d59bfc3bd55324bed528e6b1d4dea4e5d42af41fd41cdbe9d3dc1b95d3039ce2d2ca91f1d2c2591ed2c232a8d2b65212d24b31b6d23889ebd22ecbe5d222218ed1ddd35fd1bf8f5bd19c6925d1256833d0dcd409d029cc57d00fdd70d00c2ec4d001a5b8cfd6e79ecf963f1ecf89ee0ccf7c0201cf691524cef660d3cecbc980cec7813bce8f36dcce6a62a9cdcf7ad5cda5fffdcda1b7b8cd583c6dcd2decaf
  | 6, 17 => 0xe87281b5e8704d9de7ff0e2ee7f14a43e7731004e74e08bce64c55b1e6330409e5af1927e574e9d2e50d3a86e4db98e8e4c24b84e4894fa4e476582fe46df717e4572e43e40461e5e3dad969e36f6e60e356c357e34e74c9e33164c0e323f8fde2f30e96e2dfd90ae2de9862e1df179be1abb9bde19d8422e08152e8e07a9a3ee077ba9fe0431105e02bae26e017b384dfddf97bdf84264bdf737701df4a8428decb2cc1deca9696de3a34dcde29ad41ddbb9c91dd867f38dd580b4fdd562ac8dd0f55cddc75da22dc6ba1d7dc6a7283dc60b5b5dc3ae06bdc39be97dbea84f1db5d3488db14ea86dae1d3b3dadc5476daa5875dda94c404da8f0755da58543a
  | 6, 18 => 0xf5eff51ef5c11cbdf5b59c4cf59da5adf576b647f52ebca3f528b1c9f4ca2b9bf49b75c0f477dc2af46e1724f43ebc84f41d97e1f414bef3f3fd0e68f3484da1f310ad03f2aa2120f299d766f2962ebaf270b34bf1f685c2f1eae380f19ed707f18d1f49f15d8e07f0da3fd6f0da2e12f0d15a76f048a8b2f01ebfa6efd52407ef5df8fbef0000a9eec308bceebe1ab0eea6ee61ee3274feee297679ee05fc0deddecab8edc40abded92d7bbed5f3bfeed36cc35ece4c8f0ecd73c6bec8eacd4ec7a9a8eec7303baec35fd44ebce87afebbeff6deb9e1ad9eb413746eb34d81fea83ce23ea33cddee9a108b6e99b5273e91febd0e8edd046e8929b67e87b3f33
  | 6, 19 => 0xffdd78bdffc52bf2ff4be028feff5658fef43799fe6c20c9fe6ba077fe4fb680fe2c1ca4fdcaf8dffdb920e0fd90beb6fd32016cfd03f230fca9d92efc97140dfc66a6d9fc0f31f6fbd8e446fb9a2dc4fb964055fb143197fae96873fac83e9afa99b34efa946b89fa9321d7fa80a45efa7437dffa5f5a14fa57064cfa4f80c9f9ee6814f9a8b337f9963cc4f994a3d3f9644be4f95adadbf94bbe60f93d9c3bf938bf60f8f99c2bf8e37de9f8c5a8d6f8c1c8aff8ab1084f8428640f7dd3a88f67d1b63f63bfaf0f6045146
  | 7, 0 => 0x240e55d523bebf212359e13c212bd5321ede1f2a1e1b1b781e08fcca1db36f6a1daf03d91c567a591b9b06e31b96e8611b30b0d61a507ec01a2ecfee1a1b5c1a19fc6b3e196939d21844b0bd17b15448168319a415303b8814c25be713c64d7e13b478a212ccf87011f4d1ad10739a89106602d210009c120f88aeee0f52f7e70ed96cbf0eccb7400e410d2a0db6ae630db3a33c0c56f7340b8161930ad6bdf20a6e47250a5133e109d69a7108bba70d0879d88b07f8bba507852a5a07540f080733838c06533b1405a02dba058c8cb80564122f0499b2c10406a80e03edab490314d3520306fda902c7e1c60218385101dd076b01c0cf2f00f8abef00f26ece
  | 7, 1 => 0x3de6e0fa3d99f5103d7b1e3a3d5353c13d4b1aee3cc117773c2d8a3e3c05e1c63bfb60eb3bcc4b8e3aefec363a9cdd1a3a4179283a3b4fbd3889bf72386dc6753849566835e35c6635db239335895b0434bd92e334a3b43e3471866a33ddf93133641e9c33513a60333db17b3284d74d3255b50f31c32ec3317904b9315f0dca30b17a1b30a9414830472c373015b40f2ff00c9c2db401b12d6782ad2ceb381e2cc710002cbd25fd2c6e01d62c1c5b082b6f941f2b42fd002aa950482a8a9e5e296eb02d29444417290f7cbd28dc699928a5bcb42870b3da27f3768b27ded55726b6092926a1805b25b2886d257200952564f23a2563fe1924c4815c241a19e7
  | 7, 2 => 0x5ac80da45a910ab559bf3e135883ea5057e7fbff57c8fa5857b2449a5659ddf2563d6c9d55ffc22955fdc57d55e7a0d654d9f8a653c6b36c53a5b30e5391b86c538ed0be537f76e652fb438552e2f8d752b23514526f455b51b439c450c1bb7d509f8ca35072fcc44fdd6dec4def43ed4d2f3c8a4cfebf194c82e3cc4b8b4c2a4acbdc1e49d837ae493d4cfb48f3469d48be36e948a30f48480f820f47e5621747a4f907479295b94740c42c46cd9c50465969df463c5e064633febd461afaa9452bb7f64514c0b44456d8f14433319843cfd02243a4bde943a3d13f4389e2584303f2f4409f8ab4408d4406405648194027bccd3ff9b6cd3f1911403eca17bc
  | 7, 3 => 0x79ff8fe979fc07f679cd3ffc794a64cd78e4f5a278af8ae8773a3b4c76a6ae1376a492f1767595fd75cd0a45747725a774289a0073eac0f8739f2b3972c2fd6271e3fb2171cfa26f7134998b713325c870cd10a36f36b6b86ee55b736ed8c0f46e8f07bc6e8e367f6e85fdac6e7be1ef6e13b8366dee3cc76d7b8cdc6d686cfc6c96dad26c3774eb6bfb0bf96b4091ec6afb3f026ad5427667d73bec675a94b067108e526608c413655e0be1652bc2fb6518dbef6438425e6285b1696271ccbe61b3740a615096cd6139bdd8608a602b6013f4555fc170aa5faaa4325f8c4b285d1b0d9e5d12d4cb5c99f0b85c8776aa5c0ca04f5bfedc645bf5441b5bcd8fcd
  | 7, 4 => 0x9b500dff9b344a059b0132a199cced099972845b97941ecf966e67f096019b3795feb81b95b5e81f955b050b94dbd1b49492ddb292c42ceb91eda2fd90dec3a290943691902d5b0c8f46e2be8eabe4628ea9ee8a8d8425078cac4f718c9dbddd8c5bef5b8c0b847c8b3625d88b3305c98afce0bc8af19b8f8a7a9a9d895dd9a188c8f86087b4a88f878389bf86fb326786f6ea2286c3604986229554861a5c8185db4289859d96c6857f3777853493fa8533d5f584fccbd184689b4d843626438374ea7983490ab082b2157a824f20f68208b7c080d5b09b8077f7197dd7bdf57d937e807d601b887d4e05b97c3a52057b7c8fb07b42b56e7a98c0657a05332c
  | 7, 5 => 0xb3439a7eb2b00d45b14a7c74b0bd8805b0b06ff8b01ce2bfafd73875aeec9bcaae739e3fae1f5e05ae08364cadcd0e94ad7136f2acd99b96ac9d800bac584a90ab4015eaaabb0592aa793710a9e770fda9536d8da8d53ae9a8aceb64a811fe05a7e190d1a7de7870a77550a7a5ef21d7a5dd0329a5c3c151a5937c4ea54975f0a5312b42a51431d7a4d2166aa45e67e1a42a80b8a3c73aaaa3ac4ce7a396f37fa32c9765a312e913a304b735a27129fca1f4e361a1d1a5bba1d0719da06ff038a022680c9f2b42af9f2309dc9e626cf09e60f45a9e05792c9deb9d439de491ff9dde820e9dd97e959cee05e09c86972a9c33cacc9c26fc249bca85189b5cbbda
  | 7, 6 => 0xd2b37aa2d277c722d271ba71d27030e5d24ac501d15b5376d14ce07ad11892ced111535acfe49c9ccf46f35bcd0d9aa2cbfdef38cbbcb7cecb78c448caf82cfdcae5370fcad7f953cad34aefca446c1ac9d81675c9ad816cc90dcec6c8edb51ec8a647b4c87c4895c82a4e78c796c13fc77768a6c66c1ee5c55b362bc5112fcdc3753fb4c35ead5cc3101f35c2d474bfc238e3d9c2157f87c1959e42c181f24ec0cf08e9c088584ac026c9e4bff74d00bfb0bb14bf75efa6bef995f1bebd2cbbbe620e8cbdc06684bd15572dbbfbc9c3bb5f66ffba11faf3b8b93da7b6e02c80b612da9bb60aa1c8b56082dcb4ed1118b4d33273b43e9addb3f4240cb34cace1
  | 7, 7 => 0xee18b783ed92d7bbece046c1ecdb2a90ec663512ec4ae460ec284b1dec01c0ebebf3dd49ebb952bceb406b8feace13c6eaacf0ecea0c25f7e9877a69e9430aa7e8f3ed30e8b21eaee884d77ce78c552be75e7b1ce72b167be6527f1ce50d18f3e3e0a6aee3a3877ae34d1975e3412cc1e27e82b9e183f5d5e173acfee157c57de149ac2be0fd246ee0f4eb9be0501feae010dfbadfd75aebdea4ce9eddc8da88dd3b2710dc06615adbdd221adb2c04c2dabcacbbdab6ff36da39b1c2d982c8fbd87e9d01d787c9ded68458aed65b2656d5f72ec6d5caa58dd5a65f81d4d1d63dd4b5a9d7d41a74ead3ce8f10d3bf84bcd3ac0cbad35f5289d2cbc550d2c7c583
  | 7, 8 => 0xffb3f673ff1a6c23ff123350ff0cdf9eff0a3806fee73185fe6ba077fe073c2afdf4a2a0fd76da79fc2019cdfbd7e007fb7f4ed8fac83e9afab21684fa7850b9fa4e329afa34b161f9a8b337f9294428f8ec2452f8d1a3fdf8037aa5f7e1aeb9f6a51432f5a51193f528b1c9f4fa5cf0f46969daf2bcd50cf2937f2df2628577f1dccc71f1cc6d1af0ef3257efbc226befb3e998ef6634edef2e9b0fee9658e8
  | 8, 0 => 0xf9554771f61649e1f582bca8ee12c54deab44034c708d5a6c43bc065c0a94172bc1d1430ba47a138b749d50ab40748eeb160e5e2b158ad0fb03b1c5fa7eb8b52a4234630a0e18795992c8d558302b3d66e42438262a89ff75d017f51575aab964e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f26bd9f66242a74e0196926bf1957081117a485a0167ebc1d154a7685
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffa00fffffa00ff000000ff000000ffffffff00000000ff00fa00ff00fa00ffff0000ffff0000ff00ff0000000000888888888888888805ff05ff05ff05ff
  | 0, 1 => 0xffffffff00ff00ff88ff88ff88ff88ffffffaaaa000000000000ffff0000fffffafafafafafafafa0000ff000000ff00fa00fa00fa00fa007777777777777777
  | 0, 2 => 0xffaaffaa00000000ff880000ff880000880088000000000000ff05ff00ff05ff88ff88ff00ff00ffffaa0000ffaa0000fffa0000fffa000000ff00ffffffffff
  | 0, 3 => 0xff00ff00fa00fa00fafafafa0000000000ffffff00fffffffafa0000fafa0000fffffafa0000000000000000ffffffffff00fa0000000000fafafafafa00fa00
  | 0, 4 => 0xfffafffa00000000ff00fa00fa00fa00ff88ff8800000000ffff00ffffff00ff770077007700770088888888000000008800880088008800fafafa00fafafa00
  | 0, 5 => 0x3333333333333333fffff0f0fffff0f0aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0ccccccccccccccccaa00aa00aa00aa00ff00ff00ff00ff00ffffffffffff0000
  | 0, 6 => 0xfafffafffafffaff88cc88cc88cc88cc00ff00ff00ff00fffffffafafffffafa0505050505050505faf0faf0faf0faf000000000ff00ff00cc00cc0000000000
  | 0, 7 => 0xaaffaaffaaffaaffffffff0000000000ffffcccc00000000fffffaf0fffffaf0ffff888800000000ffffffffff00ff00cccc3333cccc3333ff00f000ff00f000
  | 0, 8 => 0xaa00aa0000000000ccccc8c8ccccc8c8ff0000ffff0000ffffff0505ffff0505cccccccc00000000fff0faf0fff0faf0fffffffffafafafaccffccff00ff00ff
  | 0, 9 => 0x33003300ff00ff00cc00cc00cc00cc00cccc8888cccc88888d8d8d8d8d8d8d8dcc33cc33cc33cc33cc00cc00ff00ff00ff00f000f000f00088888888ffffffff
  | 0, 10 => 0xff00ffff00ff00050f050f050f050f88aa88aa88aa88aa7272727272727272fa88fa88fa88fa88cc00c800cc00c800c800c800c800c800ffffff00ffffff00
  | 0, 11 => 0xf0f0fafaf0f0fafaaaaaaaa0aaaaaaa0aaaa5555aaaa5555ffccffcc00000000fffff0fffffff0ff5555555555555555ffff0000fafa0000ccffccffccffccff
  | 0, 12 => 0xffff00000000ffffffffaaaaffffaaaaaaaa0000aaaa0000777777770000000000ff0fff00ff0ffffac8fac8fac8fac8fffffafaffff00000500050005000500
  | 0, 13 => 0xfffffafafafafafaaaaaaa00aaaaaa00aaaaaaaa55555555aaaaaaaa00000000ffcc0000ffcc0000c8c8c8c8c8c8c8c8fffafafafffafafa88888888aaaaaaaa
  | 0, 14 => 0xffff0000ff000000ff00ff0000ff00fff0fff0fff0fff0ff0000fafa0000fafaffaaffaaffaaffaaffaafaaaffaafaaaffff000000000000ff88ff88ff88ff88
  | 0, 15 => 0xcccccccc33333333ffff0000ffff00ffffaaf0a0ffaaf0a000000000ffff0000fffafffafffafffa88888888cccccccc0000050500000505aa55aa55aa55aa55
  | 1, 0 => 0x2222222222222222ffffffcc0000000000000f0f00000f0ffafaf0f0fafaf0f055ff55ff55ff55ff0000ffff0000ff005500550055005500aaaaa0a0aaaaa0a0
  | 1, 1 => 0xffffaaaaffff0000cccccc00cccc0000ccccccccfffffffffff0f0f0fff0f0f00000ffcc0000ffccddddddddddddddddffaaaaaa000000003300330033003300
  | 1, 2 => 0xff00ff00ffffffffcc888888cc8888883333333300000000fffff8f8fffff8f8ffff00ccffff00ccfff0f0f0f0f0f0f0ffccff0000000000aaaaaaaaaa00aa00
  | 1, 3 => 0x3333333333330000aa88aa88aa88aa88fcfcf0f0fcfcf0f0ff00ff00cc00cc005555505055555050cccccccceeeeeeeeffff0033ffff00333300330000000000
  | 1, 4 => 0xff00aa00ff00aa00f0fff0fff0f0f0f0cccccccccc00cc0000000000ffccffccffffccccffff0000eeeeeeeeeeeeeeeef8f8f8f8f8f8f8f8cceecceecceeccee
  | 1, 5 => 0xddddddddccccccccffffffffcccccccc00005555ffffffffffffeeeeffffeeeeffff00ffffff0000fffffcfcfffffcfcccccc0c0ccccc0c00000555500005555
  | 1, 6 => 0xff000000ff00000f0f0f0f0f0fffccffccff00ff0000000f0000000f00ff00cc00ff00cc00cccc0000cccc0000ff00aa000000000033ff33ffffffffff
  | 1, 7 => 0xcccccc00cccccc00ccccccffccccccffcccccc0000000000ffccffccffccffcccc00cc00ffffffff333333333300330000550055ffffffffcc88cc8800000000
  | 1, 8 => 0xffffaa00ffff0000ffaaff0000000000ccccccccffffccccffffff00ffff0000fefefefefefefefeff00ff00ff000000fffff0f0f0f0f0f0cccccccccccc0000
  | 1, 9 => 0x33333333ffffffffdd00dd00dd00dd000000ffaa0000ffaaaaaaaaaafffffffff5f5f0f0f5f5f0f0fffffff0fffffff0ffffffffaaaaaaaacccc888800000000
  | 1, 10 => 0xaaaaaaaaccffccffcccccccc33ff33ff33ff33ff000000000000fffffffffff000000000ffffccccccccccccffaaff00ffaaff005555555555005500
  | 1, 11 => 0xffcccccc00000000ccccccccffccffccffffffff00550055ffffffff00cc00ccddccddccddccddccfafafafaf0f0f0f05555555500000000ffffaa00ffffaa00
  | 1, 12 => 0xffff8888ffff8888ffffccccffffcccc00aa00aa00aa00aa0055005500550055ff00000000000000cccccccc8888888800ff00ff00000000cc00cc00cccccccc
  | 1, 13 => 0xffffaaaaaaaaaaaaccccccccccccc0c0fffff0f000000000f0fff0f0f0fff0f0f0f0f0f0f0fff0fff3f3f0f0f3f3f0f0ffffffff00ff0000fa00f000fa00f000
  | 1, 14 => 0x5050f0f05050f0ff0f5f0f5f0f5f0f5cccccccc00cc00cc5544554455445544aabbaabbaabbaabbff000000ffff0000cdcdcdcdcdcdcdcdffffaa0000000000
  | 1, 15 => 0xcc88cc88cc88cc88ccccccccccffccffff00aa00ff0000005555550055555500ffccf0c0ffccf0c0fffffafaf0f0f0f0aa00aa00aaaaaaaaaaffaaffaaaaaaaa
  | 2, 0 => 0xaaffaaaaaaffaaaa00cc00cc00cc00ccffffffffff000000ffffff00ff00ff00000000ffffffffff0000000000ff00ffffccffccccccccccddddccccddddcccc
  | 2, 1 => 0xffffffff00330033ff00ff00ffffff00ffffffff000000ff3333333322222222ffffffff88888888ffaaffaaaaaaaaaaffcc0000ff000000ffccff00ffccff00
  | 2, 2 => 0xffff00aaffff00aaffffffffffffff00ffffcc0000000000aaaaafafaaaaafaf33ff33ff00000000ffffffff00003333fffffafafffff0f0ffffffaa00000000
  | 2, 3 => 0x3333222233332222ffff0000cccc0000000055550000ffffffaaaaaaff000000cccccccccc000000fffffcfc000000003322332233223322ccffccff00000000
  | 2, 4 => 0xffffffff00005555ccccccccccccffffdddddddd00000000ff00ff00aa00aa0000000000ffffff00f0faf0faf0faf0faaaaaaaffaaaaaaffccffccffffffffff
  | 2, 5 => 0xccccccccaaaaaaaaffffaaaa00000000ffffaaaaffaaaaaaffaaaaaaaaaaaaaaaaffaaffaaeeaaeeaaeeaaeeccccccccddddddddccffccccccffcccc
  | 2, 6 => 0xffaaffaaff00ff0000003333ffffffffffff0055ffff00550000000055555555ffff0000ffffffffccccccc0ccccccc0000f0f0f000f0f0f00ff000000ff0000
  | 2, 7 => 0xaaaa0000aaaafaf0faf0f0f0f0f0bbbbaaaabbbbaaaa050505050f0f0f0fff00cc00000000003333330033333300fffffffffffff0f0fa00fa00f000f000
  | 2, 8 => 0x333300003333f0f0f0f0fffff0f0ffffeeee00000000ccddccddccddccddffffffff00aa00aa0033003300330033ccccddddccccdddd00000000ffffcccc
  | 2, 9 => 0xffaaffaaffeeffee00000000fffff0f0ff00f0003232323232323232f0f0f0fff0f0f0ffcc88cc8888888888f0fcf0fcf0fcf0fcf0f3f0f3f0f3f0f3
  | 2, 10 => 0xffffcc00ffffcc00ffffffffcc00cc00ffccccccffccccccffffffffcccc00000000ffff0000000000330033fffffffff0f0f0f0fafafafa0000000033333333
  | 2, 11 => 0xffffffffffffcccc0000cccc0000ccccffffffffffffaaaaffffffffeeeeeeee5555000055550000ffffffaaffffffaaffeeffeeffeeffeeffffffffaaaa0000
  | 2, 12 => 0xffffffccffffffccffffffffffccffccffffffffffaaffaa3333000033330000ffffffffaa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2810020c40280c1613402848120140281802004028441201401824021040780c160e40680c08014010181201401024020c40102c020a4028181208401808080140281c0c0140280c080140180802004
  | 4, 0, 1 => 0x1808122240280c0821401808400140187c3c01403024021a402824021d402810380140d80c0801401810021a4018103201401808300140185c12014028581201401808121540280c02144028100c014
  | 4, 0, 2 => 0x2818122240280c120e414014080140280c08084028184001402890160e40189c120140280c082240280c4c014018941201412008160140280c1223401808120840380c04014
  | 5, 0, 0 => 0x185c520b00a8a00a38158a9406020582402a05018dc6c355028d0062900a80c5202008cd40a24160b41ca031480864015018a4160118a8142c29058054042c180b414a05018105a2f517008562d0528140c091680544802160ac54a1b018a416015
  | 5, 0, 1 => 0x185c122b16a90406290f00540a24058046aa02160ac5a0a50280c58401fa8f806290580547a031482c02a051e00c522151d80c520b00a890042c168bd474030102c02a34018a4040150280c562d0a2814522c1c8b540602058046aa000280c08014
  | 5, 0, 2 => 0x1808302b16a8d01a0314805400050302402805018240235501808122b23a80c0438158a940a03021185aa050182c1c35502818122d17a8148a2c158b54482c158b420a0501824563f502910062900a80c520900869406020490c5aa050190852015
  | 5, 0, 3 => 0x28a416010ea80c082b1686940602049385aa05018109a2d50280c64211aa8140629260cd40a031612c5aa03161285a1050280c582a07281406290c00540a03248ac54a031482c901a5018a464210d2814060405805406040c8ac5aa031480816215
  | 5, 0, 4 => 0x28a46401062814081c158b540a031494c02a290302c021a51482c020c0d2808582d0082940a03148dc02a0501810a42d5028e0562d0528140604218b540602049445aa05280181601501808582d27a814060b1b0d543603020ac5aa050180812015
  | 5, 0, 5 => 0x281816011aa814682900831448021610c5aa052c8a4160150282c023506281406381500540a060582402a05048ac5a1d50780c58581fa80c582b1695d40a0314884aca0514818023350280c16551aa81452061900540a031482ca8a0514804660c5
  | 5, 0, 6 => 0x1970520b00a814702b150314b624010ac5aa0301024565a5010b05a2f0528140604270b540a2e0181002a0503024862d501808402b16a83c062c168394061f0f0ac5aa24010b0563f5018a4040b112818122b168694042c158a814a051a0a40c015
  | 5, 0, 7 => 0x280c702b2f281406290488940a031482c46a24010b09c2d5028a40c0b10a814520b1083140a031c0a85ea0314808160850280c582d09a83c060b008d540a29160acbaa24010b0b02d50280c522000a81478031480540a03148b498a05018a498015
  | 5, 0, 8 => 0x280c520904281406293100540a06049445aa03010b0802d502984520b00a814062900981406271482c02a240102c562d50281c062900a8140c09270b540602048c05aa05018a46e36501894520b00a814525f0083140e03010ac5aa2c158b4200a5
  | 5, 0, 9 => 0x18a416680d299c522c158b540a03008cc6aa05018c8023551a06c062900a814060604805468031480434a03058046a1a50280c082b2d281448290580540a66020accaa0501898562d50280c520b32280c52011986940a03158a8c6a03148c8021a5
  | 5, 0, 10 => 0x280c52012b28140638159b941a031482c02a051481816225028d0521c00a814520b1103140629160acdaa0301024566c512008582b2d2814d6290580540a34018046aa05018a4160e501808126a16a80c4e09158b540a03348a402a030102456015
  | 5, 0, 11 => 0x1808562d00281406290592140a290582018a05018a4423350280ce42900a80c520b10869406711482c44a05018e0862a502818122b2d28a00a04158b540a033802402a031c0ac541a5010b0862d052814de031480540a06100ac5aa031480812015
  | 5, 0, 12 => 0x19d8582b16a81406290080140a07030ac5aa0501810562d50280c082b00a8900475158b540a34018a442a050182c42355018a4043210a8140629009d144802160c05aa05019cc1201517090042b16a81406290593140a290302c10a050187c16015
  | 5, 0, 13 => 0x280c52013ca814062c159e140a031c13854a2901018160150280c520400a8a4040b0083140a660181002a24010b0562d5010b09c2d052814ee290580540a03020acd8a03010245a015028d0060400a8a0e2290580540602020ac5aa0501810d42d5
  | 5, 0, 14 => 0x280c522219a8140672158a940602161285aa0d01810562d5018a416220d2814d2290300540406048ac5aa0503024d42d501024562d062814067d158a94040b158b414a2e1490c5a7c502818122b00a8140637008d540a033d82402a031482cf41a5
  | 5, 0, 15 => 0x10b0565a052814060416805400030102402805090a416015028a40c0900a80c522c3f8b540a290480418a051a00c522250280c16221aa814520b0082941e031482c02a7e010b0562d501808122d17a814222905805406290580420a0503024566c5
  | 5, 1, 0 => 0x280c122b40a8140604158a940a29030c842a28028d052015028d0062904281452321083140a03058206aa05018105680512008582d00a8142409158b540a06158b400a05120e0562d50280c520819a8142209158b540609158b420a031482c101a5
  | 5, 1, 1 => 0x500180816015018a4040b0aa8140806158b540a04158b418a05018e056835010b0562d412814482c2c0fd40a031c0a842a051480418745
  | 6, 0, 0 => 0x1f00c522c158b585202160b45e0c6000140629008cd40a03149d4b02d60280c582d440d580005018a464015018a4582d4386980a34018a45a2f64300c522c158b580a03058b45e3561e80c522c158b580a03148b40285602848522c1680580a03420ac5a356018a4040b1596980a29160acb41d6
  | 6, 0, 1 => 0x479c4522c158b580a24148b0862d6018a4042c470b580a2e018a51a2d6029400c2c1596980a73160ac540c601a30522b1686980a03148b00281602998062c008d581e03161385a3560280c522b1698d80a29160ac5a8b6148080c2c168bd80629010b1142d601a24522c158b580629010b0563f6
  | 6, 0, 2 => 0x18a4582b150418d629160ac5a1a6000146803148054069214808562d600014060b008d540a29030b0569061700c5202270b580a03149d49c2d6018a4582a1086980a8c14818562a6028a4582b4803180a73030b0562a6018b0862d1a86980a24160ac5a35601a44522c158b580a77148b056906
  | 6, 0, 3 => 0x1a5c582b168c580a29030b12c2d60280c522c16a5580629160ad061a61700c522d0086980a29160ac540a602a500629158b584802160ac5a3560296c0629158b585206160acb41a60780c522c158a980a03160b50e356018a4582d04069806711482c862d6148b0565a0606980a93160ac5a356
  | 6, 0, 4 => 0x280c522b1521580629160ad3c1a6018a53a2b168698062c158fc6a1a602848522c158a980a03160a842356018a5382c218b580a24148b0563f60280c522b16a6d80629162685a1a60680c522c268b580a2e01810562d602a64522c158b580a03148b05a9860280d182b168d580a03460a4862d6
  | 6, 0, 5 => 0x280c522c16a7d81e29160ac5a0c602818582b2d0d580629010b05a986028a40c2c2196980a03160b410356148b0562d0803180a2c159686a0c60280c6e2b1f8d580a291610cb40c6029ac582b168d58065c1482c562d6018a4585a1786980a6b148b0862d6018a4042c16a5580a03148b0b02d6
  | 6, 0, 6 => 0x680c522c218b580a8c148185a2f6519c4522c218b581e03058ac5a356028b80629159b980629161285a1a6018a4042c2c0b580a0314880562d6078a40c2c158b580a03160ad06356018a4042c5100580a2e018b402356018a404a11680580a3c018a4562d60280c58a0168d585206160ac5a106
  | 6, 0, 7 => 0x18a4582d1784180a03161685e356140145c291596980aaa018a5522d6028a4582b32aa180a29538b0566560280cea2d008d580a0314a98562d60280c582b4f0d580a03148b11a2d60280d3a2b168d580629162945a1a6018a4582b16a9181a03160ac5a3560280c58431f8d580002160ac5a0a5
  | 6, 0, 8 => 0x2081406290580580a29030b1145a6018a4582b16ab580a5b120a4562d60280c52091596980aac018a458016028a4582d1782980a50018e0562d6028a4588a2d03180a290302c9c2d61700c522b1506980aab160ac5a356018a4040b180b581e03148b05a2f6028a40c2b16a1580a29059385a0c6
  | 6, 0, 9 => 0x2848522c168bd80a03148ac5ab46028d00629230b580005018e0562a5028a5662c590b580629588b0562d6028a4582a0083180629010b05ab060280c522c5796980a29030b0568162800c042c1680580629010b05a1565700c5843168d580629010b11a2d6028a4582b4083180a24010b0562d6
  | 6, 0, 10 => 0x28b80629218a980a03148b1762d6019c4522c219698062c2c0b46a1a6028b94629158b580a03148b05aba602890522c2c0b580629160ac5ab96018a4702b1686980617148b1702d601808582b16add80a03148ac5ab66028a40c2c1500580a03162945a35601ad4042c218b580a03148b45e856
  | 6, 0, 11 => 0x6080c522b1686980629160b402316170a4562d0d1f180a66018a458216170a40c2b1686980a03148b1022f602af00c2c270b580a292f8ac5a0c602858522c1680580629163005a1a6170a4562d0606980a2e018ac54356029400c2c5f8b580a03148b17c2d61f00c522c5e8b580abc161385a0c6
  | 6, 0, 12 => 0x280c520b0083180a031c0ac5a3560280c5238218b580a033a8ac543561d00c042c528b580a2903284562d6000140629058854062c270b46a1a6029cc242c158a9806c6148b0562d6018a458c51686980ac4170a4562d60280c52c30580580a24148b09c2d6028b852c2158b580a29508ac5a0c6
  | 6, 0, 13 => 0x680c522c640b580a2e14818862d60280ce2290580580a03163005a356620b85202158b580a2e158b46a0c601808582d008d580a2e1490c5a0c61700c522d1786984803010b0562d60280c52060580580617148b05a016638a4042c158b58062c468b46a1a60280c520b008cd8065c148b0565a6
  | 6, 0, 14 => 0x280c522b1698180aca018e0562d6648a40c2c159b180a03148b07e0160780c582b2d0d5806271482c562d61d00c042c1680599229160acd80c602b04062b168d580629010b0566e60280d1829270b580ac1018a4862d62800c042c158a980a2e030ac5a3560281c0629158b5806290102c56016
  | 6, 0, 15 => 0x1700c52021596980a03149d4565a6028a4584e2d03187a03148b05a01602818ea2b168d580a6b148b09c2d614808582b1687580a03148b19c5a61d80c522c16805806290102cd42d602984520b158b580a75158b46a0c6028a4582b16b3580629058ad981a60280c52cb1596980a34018a416016
  | 6, 1, 0 => 0x698b80629158b580a031482c5a8866900c522c218b580a29190ac540c601b44042c158b587c03148b05a0160280c522c15b4180629158b4661a6018a4642b1686980a2e018a45a216028a40c2c2716980a0314988562d6028b8062d178d580a03161607e356018a4042c1816980a2e018a45acf6
  | 6, 1, 1 => 0x280cea2d178d581a03148b09c2d602890582d008d580a66018a416016028b8062916b558a002030b0562d6018a4040b159b180a2e148ac5ad46028a40c2c268b580a03160ac543563b8a4582b168698a002160ac5a0c6028a40c32158a980a29161345a0c6018a4582b150c591e29160ac5a1a6
  | 6, 1, 2 => 0x280c0c09158b585071148b0862d61a00c522b1686980629010b0862a60280c522c6d9698062901368562d60185c522c158a980a031482c56d9602b600629160858060b158b46a1a6028d00629268b5806290590c5a1a6018a4582b6635d80a241482c562d60280c522c6b0b580a03161387e356
  | 6, 1, 3 => 0x1d00c042c158a980a77148b0862d60280c522c200b580629163785a1a602a3c582b168d580a03348a4562d62800c042c168bd9ba03148b0562d602a5006291680580a03158b4663560280c642b168d58681b018a4562d60280c5243168cd9b803160ac5a356141c4582b168d580602160ac54356
  | 6, 1, 4 => 0xb8a4582b1683180a34018a4862d6028b80629710b587a03148b0562a60280c1643168d581e03160ac5ae160280c582d070d580a03380a41601602818582b168d580a29030b0542f614818582b168c580629163805a1a66f8a40c2c158b580a77160ac5a356028a4582a178318522c158b418316
  | 6, 1, 5 => 0x330a4042c1599580a29058acb40c6148080c2c218b580ae7018a416016730a458b21686980a6b1482c562d60280c582b1fb9580a03160ac54e460b8a40c2c158b58042c158b46a0c6028b80629270a987c03148b0562a61700cb829158b5852021610c5a0c6028d0062b168d598829718b0562d6
  | 6, 1, 6 => 0x28b80629180b587402030b0562d6028a4582b1f83180a24160ac543560280c52eb158b580629160ad201a61d008582b1683187477010b0562d60280c52ea168bd9d203160ac5a356028a40c0b1596980673160ac541a60280c52e8158b580629160b45e316018a458de168c580406160ac5a356
  | 6, 1, 7 => 0x7800c522c158b581a031482c562d61e8a4582b1683180617148b05a2f66481406290580580a03148e09c2d6028a40c2c450b59de03148b0566c6078b8062b168d580a2e018a5dc2d6028a40c2c158fd80a031482456016028d0521c158b585ced018a4862d60280dd82b168d580a29162285a0c6
  | 6, 1, 8 => 0x2800c582b1684180a0314824d42d614bc8582b1686980a03148b054956028b8524e1683187c29160ac5a0c602b9858b2168d580629010b05a2160280c522c578b587a29030b0562d6028b806295f8b580602160b45e3560280c52f1168cd8502e14808562d6018a4042c16b3d80a03058ac7e356
  | 6, 1, 9 => 0x18a4042c16b5580ac1018a49c2d60280c522c1f8bd806291610c5a7c61d00c042c168bd91229030b0562d60780cea2b168d58062901024562d6028b85206270b587c29030b0562d60280c522b1695980a03148b0b48860780c522c7a8b585c0314808602d60280c522c15bd180a03148b056f36
  | 6, 1, 10 => 0x280c5209159b180afa018a4562d6018b0565a1a869806730b8b0562a6018a4582b7c869806291610cb41a61e80c522c168bd80a24148b0565a60280c522c2c0a980a03148b056f860280ce6290580580a03148ac5af76460a40c2b1686980a0314bd8562d6029bc0629158b580a03160ad20356
  | 6, 1, 11 => 0x1d00c042c15a418065c148b0562d60280c522c00aa180a0314a9c58016028a40c2c16a5580005018a4162250280c522c15bf180a033e8a4562d6028a4582d4a8318522c158b4141a6028f00629158a987c03148b05a2f60299806291608980ae6018a416016018a4582d2406980a037d8a4562d6
  | 6, 1, 12 => 0x18a458431684180a031610cb4356028a458581683180a29030b144016018a4042c710b580a29032845a0160280c522c468a980629158b50a1a6090a4582b1686980a03460a4565a6028a458a20083180a8c030ac5a356028a5422d0083180a8c14818862d6730f4522c590b580a24160b45e356
  | 6, 1, 13 => 0x280c524e168cd80a03059605a356028b0562d1a8298062905a345a1a6029ac522c1596980a291610c5a0a6141c4522c270b580a031482c021a60780c582b168d580629010b09c2a6018a4588a2d06981e03148b0862d6028a40c2c2c0b58062c158b4203560280ce429158b580629059385a1a6
  | 6, 1, 14 => 0x280ce609158b580a12148b0862d60280c582b1f8a980629010b0602d6018a4582a0086980a2e018a5fe2d6028b806290096980a77148b09c2d60280c522c7f0b5806290102c5a016028a4582d0087580a03148b19c2d60280c3e0b158b587403160ac5a106018a4582b4086980a297e8b0562d6
  | 6, 1, 15 => 0x1c04522c218b5806bc161385a1a6028a40c2c468b580629010b17e2d6028d05c031480581a03148b0565a60280c522c8016980a03059385a356028b80629168898cc0d148b056656028a4588d1683180a03158b46a8560280c582d1b0d580a03148ac5a74602848582b168d580a031490c5a856
  | 6, 2, 0 => 0x28b8062916a2180a03148b1b62d6018a5422b1686980602160ac5b02602818582b16add80a03160ad02356148080c2c270b580a03148b0868160b848522c158b581e03148b0563f6018a40475158b585202161385a0c60280c588a2d0d580a50030b05a016018a5c62c180b580a34018a49c2d6
  | 6, 2, 1 => 0x1700c562d1a86980a03160b4aa3561700c52431686980a2e120a4562d60001406290582140a2e3300c520160280c522c1f8d980625148b0562d614818582d00869a0803010b0562d614014cc291600580a03148ac5a006018a4582b16c0d80a66018a458086148b05a010606980a03160a802356
  | 6, 2, 2 => 0x19d4562d1a86980a771482c562d60280cf6290580580a24030b0562d60280c585816c1980a2c168046a0c6028905275158b580a2e018a45a8760280d422b168d580a03148b114816028d00604158b5850711482c562d6018a4040b158a980a29160ac541d6828145c29158b581e24160ac5a356
  | 6, 2, 3 => 0x28b80643168d580a29030b0566e602808582b1682980a50030b0562a602c24522c218b580708010b0562d6570140629058058062916138b41a6028a4582b3703180a290302c560162e1ac522c158b581e03010b0562d602818582d008d580a29058ac020c6140151829158b580a03160ae0e356
  | 6, 2, 4 => 0x780c522c2c0b580a290302cd42d60280c5204158b580a03148b05b0c614808162b1683180a6601810562d6018a4584d16869a1605018a4160160280c58582d0d580a29059a85a0c601c28522c1591d8062916234b41a6018a4642b150699f40d018a4562d6028b806291508580a03148e0565a6
  | 6, 2, 5 => 0x28b8062915a0d80a03163d45a3560280cea43168d580a8c148189c2d68680c522c158b585206160ac541a6028b852061596980a031482c38016148080c0b158b585005170a45a016148b0562a0606980a2e018a45a0866480c582b360d580a2e148acb40c6018a4042c7f8b580629010b0025a6
  | 6, 2, 6 => 0x140145c29600b585c0d018a4562d6028a40c0b159b181e03148b09c2d6028a4162b360318500d148b0562d6018a4584e1684180a0316138b43568780c522c158b580629010b05a2260280c52091680580a03148b05a88601c38582b168698065c148b0569e602b0406291596980a2e018e0562a6
  | 6, 2, 7 => 0x28a5b42b16831806291610c5a1a60280c522b169e580a2e018a4b42f602890522c158b58a003010b0862d60280c584d168d5806290102c5a2f6028b8062915a7980a29160b45e1d6018a40484158b580a29161385a0a6028b8062b1f8d5a2003148b0562d60299806291600580a03190ac54356
  | 6, 2, 8 => 0x280c522b8a0b580a03149385a85602848522c270b580602160ac5a0a60280c6e2b168d580a033d824562d602818582b150d580a29030b0862a60280c522c16c4da2403148b0562d6028a40cda158b580a2c158a86a0c602c440629158b580a291610c540c6018a4042c16a2180629160a85e1a6
  | 6, 2, 9 => 0x18a4042c16a1d80a03160a85e3568a80c522c270b585005170a4562a6018b0562d1a8c585071148b0565a60280c522c27205806291610c5a316028b80629528b580629058acb41a60000c52020580544829010b0562d6029400c2c168bd95c2e018a4862d63300c52021600580a033a8ac7e356
  | 6, 2, 10 => 0x18085843168d59e003148b0562a60185c582b168d580a03164605a3560185c522c218b58068c14808562d60280c5237158fd80a77148b0565a602c5c582b168d5a2c03010b0562d614818582d1786980629162285a1a601970522c1680580a6914818562d6018a4582b1f8698522c168bc181a6
  | 6, 2, 11 => 0x14808582b2d03187403010b0862d60780c520b158b580a03148ac54566358a4042c158b580a34018a4565a602844520b158b580a03148b05b196028d0cc291599580629058ac5a1060780c582d008d580a03058acb43561700c524e1686985005148e0562d6018a4042c15085806711482c566c6
  | 6, 2, 12 => 0x280c588a168d580a29030b05acf6028a4582d1083180a03160ac7e356019c4522c218a98482c158b46a1a6148080c2c1596980a2c168bc6a0c60680c522c158b580a03148b0863f6028b80658168d580a29058ac5a0a6028a4582d6783194671148b0562d61700c528d1686980629010b05a086
  | 6, 2, 13 => 0x28a40c09158b580a29030b2362d60280c522c1688d87a03160ac5a35602aac522c158b587a03148b0862d6028a4122b1683180ad8018a458016140158229158b5a342e018a4562d6028b80629600b580a29030b05a216018a4042c15a0d85c03148085a01602818582d178d580a03149d45a016
  | 6, 2, 14 => 0x18a4582d4a86980629010b0569e6018a4049d158b58000301024562d501808582b1f8d580a2e019385a3561f00c582b168d580a29030b05ad56621c4522c158b580a29160ac5b1d61f00c522c218b580a033a9605a356388a5842c158b580b1c148b0562d6028a4582d6a83180a121482c562d6
  | 6, 2, 15 => 0x280c522c900b580a033a9385a356029f8522c158b580a03148245a2f6018a458a200869806b5010b0562d60280c520b15a0580629508b4021a6828151829158b580a241610c5a3560280c522c16c7d8065c148b0562a601c78522c218b585005170a45a2f6018a4042c2d0bd80a03148b0942d6
  | 6, 3, 0 => 0x28a4584e150318b829160ac5a0c60280e442b168d58cc0d018a458016028a40c2c710b58a003010b09c2d6018a4042c900b580a29163885a0c60280c582d4a8d580629010b14a2d601808582b168c580a5b018ac5a3560280c522c15c8581e03160ac5435601894522c1680580629161605a1a6
  | 6, 3, 1 => 0x28a4162d0083180629920b0566c6028b91e29158b580a03161605a356018a4582b16c8d80629162345a1a6028a40c2c270a98b829030b0562d60280c58a2008d580a24160ac7e356018a4042c180a980a03508b4023560001406290480540671148b05acf61700c5202158a980a03149d4562a6
  | 6, 3, 2 => 0x18a4584e168c581e03148b0565a6140146829158b580a03164a05a35607818582b168d580629010e0562d6018a4582b2d04180a29030b0602d6078b0562d1a831a4e03148b0562d60280c522c930b580a29160c05a0c6388a4582b16b5180a290302c5a0160280c522c9296980a8c14818565a6
  | 6, 3, 3 => 0x28a4562d061d180a03162345a356170a40406158b580a29031d4562d60280c522c948b580629162345a3161480858301683180629010b1802d6170a4042b1683180a293a8ac5a0c6028a40c2c5f8b580a03161385a356028a4582b2d02980a29162fc5a0c601970522c168bd80602161605a356
  | 6, 3, 4 => 0x296c482b168d580a03148b05a64601808584e168d580a03148b0572b6140b9da29158b581e03160b45e3560280c522b2d21580a6b148b0569e6018a458bb1686980a03160ae5435602848522c1596980617148b09c2d66080c5202158b580a03148b0b03f60280d4c2b168d585202030b0602d6
  | 6, 3, 5 => 0x2800c042c159b980a03161609c2d6028a4162b1503180629162345b2f6018a4582b9706980629160ac5b2d6018a4162b008698a0030102c562d60280c520b15b318062c168046a1a60280c522c270fd85c03148085a2f60280c5275168bd80a24148b05a0161d00c042c270b580a03960a458016
  | 6, 3, 6 => 0x19c4522c180b587c03148b09c2d6028b80629990b580a03148ac02336028b8062915a4180a03148ac5b31602890582b16cc180005018a464215018a4582d3406980a2e518a4862d6028a40c0b158a980a24161605a3560d80c520b158b587a03148b09c2d6028b80673158a980629160acdc1a6
  | 6, 3, 7 => 0x478a4042c158b580a03058ac02356018a4042b168cd80629160acd9346018a40432158b580629058ac5a3160280c522c1683980a24161385a3560280c526a168cd80a29160ac5a8260280c5249158b585c03148acb41a60280d1829168058522c158b43a1a6998a4582b169f180629059a85a1a6
  | 6, 3, 8 => 0x280c166a168d580a03148b1bc2d60185c520b158b580a29030b1fe2d60294006290580580a29030b0025a6018081609158b58a006160ac5a1a6018a4162b3606980a29163fc5a0c6028a458012d0318ee29010b0562d60280c582b370d580a03148b054886028d006291580580a6b148b05a016
  | 6, 3, 9 => 0x1a00c5202158b585c03148ac5a106028b8062b2d0d5806291610c541a602890522c158a980a2e018a4865a6028d00629350b580602058ac5a356018a5b42b1686980a29160b4440c6028b0562d0e8d580a03148acd833602cd4522c158b5806290102c862d6028a45843168758000501810562d5
  | 6, 3, 10 => 0x280c162b360d580a50030b0862d6028a4582d4403180a290302c5a2f60280c520b158fd80737010b0562d6028a4162d1783180a2e148ac5a0a61d00c040b158b580a03160fc023560680c522c1680581e2e018a4562d6018a4582b16cd980629160c05a106028a40c2c168898062c158a86a1a6
  | 6, 3, 11 => 0x299852061600580a031610c543561f00c520b158b580b11478a4562d60280db42b168d5806290102c564769cbb40629158b580a66148b0020c60280d1829158a981e03149d4562d61e80c520b158b580a0314ce0562d6028d00629159b185005148ac5a856028a40c2c16a2180a033a8acb4356
  | 6, 3, 12 => 0x29ac522c158a980c2c158b46a1a601c04522c180b58a003010b0565a6330a4582b32869800051482c020c5148185843168699cc29010b1642d6028b806294516980a2e018a48c2d60280c522c16ce987c03148b0566e6160ac5a350606980a031482de22d60280c520b048058522c218b4181a6
  | 6, 3, 13 => 0x2080c521e158b587405018a416016028a40c2c16a1d80a2e018a45401601af0b82c270b580629010b056906028a4582d4383180a24058ac5a356028b8062915a0580673010b0562a6010b0562d0602980a343300c520160280c58d6168d580024010b0562d50001452060580540a031482c02356
  | 6, 3, 14 => 0x28185843168d580a03148b24a2d6028a4582a1083180a2e01af09c2d6018a4582d1086981a03148b0562a6028b0862d1a83180a031482c5a956018b05a2f1a86980671148b05a226140b8522b1686980a03161005a356018a4582d6786980a24148b05a2f6018a6762c158b580a03210a4562d6
  | 6, 3, 15 => 0x28a4582b1682980a29030b05a086018a4582d6a86981e03148b0562d60280c522c9e8bd80a03148b05a486028a4582d0403180a44018a4562d60280c522b16cf180629160ac5a1060280c52381680580629048ac5a1a6028a40c2c150858a03e030b0562d602998582b328d580629160acb4316
  | 6, 4, 0 => 0x28a45801064fd91e0d148b0562d6140145c29218b580602160acb43560280c522c6da0580629014f8562d6018a4042c2196980a29030b056836028b852061680580a03460a45a2f60185c522c1596985005018a416016028a4582b4183180a2e148b4020c6460a40406158b580a031482cb02d6
  | 6, 4, 1 => 0x140c09158b540a03048ac5a35602818582b1f8d580a29161685e0c6068a40c2c158b587403010b0565a60280c5209218b580a6b148b05a2f6028a4582b4f03185202160ac5a0a6028b0563f1a83181a29160ac5a0c60280c582d108d585005170ac5a3560280c582d678d580ac1018a45a016
  | 6, 4, 2 => 0x780c58f5168d595c291610c5a0c68a80c522c158b580629163885a1a6018a4042b16a1582429010b0562d61e80c522c1596980a03148b05681602848522c7f8b580629160ac5b4061a0340629158b580a031482d1a2d60280c582d6a8d59922e018a4566c6028a40c2c2d0bd80a29030b0569e6
  | 6, 4, 3 => 0x280c582b7c0d580a03148e0562a6028a458a51683180a77148b14a2d6019c45843168d580a0314808160160280c583f178d580629010b1145a60280c522ca08b581a03148b05a2f6018a4584e1506995c29030b0862d6028b806292716987c03148b0565a6018a4040b270b580a29161385a1d6
  | 6, 4, 4 => 0x280c080b158b585071148b05a016029400c2c270b580629160c05a1a6028b8522b1503181e24148b0562d6018a4042c150058a003010b0602d6280b80602158b580a24160acb43560280c5858150d580629058b4021a6028b80629268b580a29030b14a2d6018a4588d1506980629010b056816
  | 6, 4, 5 => 0x148b09c2d0606980a03148b0b49560280c584e150d58065c160ac5a35601af0042c270b58065c148b0862d6029dc522c1680580629162fc5a1a602b040629158a98a003010b17e2d60280c58e2168d5a8603160ac5a3560280c522d008cd80a2e14818562a60280c584e16d098362e018a4562d6
  | 6, 4, 6 => 0x28185858168d585206162345a1a6028d006291680580a2e018a4542f6018a404a1158b580a03148b2882d6028b0b02d1a83180a03148acb49b61700c522b168c580a03058b402356148b11a2d0606980a291c0ac5a0c6141c4522c600b585206161385a1a6018a4ea2b1686980a0314860562d6
  | 6, 4, 7 => 0x280c0409158b580a29058ac5a1d61700c5202218b580a03149d4862d61700c2e29158b580a03162fc5a35601c28522c159b180a29030b1802d6148080c2c1680580629a30ac5a1a6028a458c016831a8a03148b0562d60280c522c2c16985202160b4020c60780c5843168d580a03160c05a356
  | 6, 4, 8 => 0x280c522b150cd80a03148b11a5a6028b80629158fd87403010b0602d6028b8522d1783180a29162c85b4761d0b80602158b585071148b0562a602bbc06291600580a2e018a4565e602818584e168d580629058ac541a6018085830168d580a03148e05a2f61700c042b168d580a2c270b46a0c6
  | 6, 4, 9 => 0x140145c29270b580a50030b0566e6170f40629158b580629010b09c5a6018a4582d3d06980a77148b0562a602b040629168bd80a0314d20562d6029400c0b158b580a66018a5420162800c042c158b581e03160ac7e35601808ea2b168d580a2e148185a2f6028b80629450b580a24160ac5ae16
  | 6, 4, 10 => 0x14818162b1686980a03160fc6c356028d00629158a980629163fc5a1a6018a458012d06980a03148249c2d61482c562d0606980a03058ac54356018a4042c268b580a03a48ac5a356018a40432158a980a03149d4563f61f0b80629158b580a34018a4568060280c5237158b580b2c1481858016
  | 6, 4, 11 => 0x28a40c2b168cd80629164805a106018a4582d1106980a29030c8562d6028a40c2b16cc580a0314d2c562d6018a4582b168c580a29158b4660c601b7c522c158b580a29190ac5a0c6148080c2c158a987c03148b17e2d6028b8482b168d58062c158b420316018a4042ca50b585202160ac540c6
  | 6, 4, 12 => 0x2d340629158b580a031c0ac5a2a6028a416431683180a2e018a45a9560280c522c8c0b580a0314824a22d6018a4162d1786980a031482c3c016028181609158b580a243a8ac5a356018a5082b1686980a8c148185a0160280c522c1693d80a031482c5b4c6018a4588d218b580abc358b09c2d6
  | 6, 4, 13 => 0x780c522c1680580629160ac5b4f602818162b168d580a34148ac5a0c601808582b168d580a03163fc5a356018a4582d0084185071148b05a2f6028a40c0b218b580a0316004b435602964520b158b580629010b0542f6018a4582d4406980a0b158b46a0c60185c522c158b58074e148b0562d6
  | 6, 4, 14 => 0x18a4582b16d4981e03161605a356018a6a22b1686980a03148b0563f6120a4582b1686980617148b1fe2d6028b806292c0b580a03160b444356029dc522c168bd8cc03148b0021a6018a4584316d4180a29160b4020a6028b806295100580a035e0a416016028d05206158b580a03148b45e336
  | 6, 4, 15 => 0x7603148b0562d60000c520b008694065c148b09c2d6
  | 7, 0, 0 => 0x28b80629158b4b4e0002890582b168d585005388a4582b16b815786b148b0562d70280c5202160ac54e05018a4582d17a55c0a031482c562d0d38a00a29030b0562d7000145c03149385ac001f00c522c158b585005148b0562d063814520616288562d70280c522c158b668e3a0280c522c168bdc003d018a4582b16b014522c510ac5a0c7
  | 7, 0, 1 => 0x28a40406160ac5ae000280c522c5100580005018a5422d00b014062c158b46b067028a4042c158b418e0501af0522c15a79c0005018a4582d4ab014682e018a4562d71d0140629160ad20ec90280c522c15969c5005018a4582d17bab80a03148b09c2d7028a40c2c159385ae0314808582b180b5c0629160ac5a2a0d3814522c159385a0c7
  | 7, 0, 2 => 0xc5202161385ac05018a4582b16c09c0a033d8a4162b16b8000a03148b11a2d6aa0140629160ac5ae054780c522c158b5c0a0314808582d17b83c0629160ac5a35702b980629160acb4e05173b40629158b5c0a2e3300c522b16b8a00a66148b0562d70280ce629160acb4e000280c522c2c0b580a03160ac5a2a1ab8140629160ac5b537
  | 7, 0, 3 => 0x29980629160ac02e05018a4582b16841d92051700c522b16b8140629160ac5a8870280c520b0e0ac5ae0314808582b16969c067114808582b16bb240a03148b1c42d70000c522c1680434c03148080c2c158b5c0a03148b0565a0d38160803148b0562d7018a4042c158b418e0501af0522c16805d5c05018a4162b16b816aa29030b0562d7
  | 7, 0, 4 => 0x28b80673148ac5af05028a40c2c158b5c0a035e0a4582b1539980629010b0562d72800c522c158b434e0314808582b16841c0a2e018a4562d42b8000a03148b0566e6ab0140629160ac5ae000280c520b1580580005018b05a011ab0140708148b0562d702a8c06291610c5ae03148b0564316869c1e05018a4582b16b814062c158b46ae17
  | 7, 0, 5 => 0x14a006160ac5ac052800c582b168d5c0005018a4162b363014a003148b0862d702b9c0629160ac5ae053300c522c159b1c0a03160ac862d1ab8140670148b0562d70280e0229160ac5ae05173980629158b5c0003148b0562a0d30000a2e018a4565a60000c5202058ac5ac00028a4582b1687580a03148b0565a6cb8000a031482cd42d6
  | 7, 0, 6 => 0x2b600629160ac5ae0014818582b1686980629160ac5a350d3814070a148b0562d7000a4582b1683034c051700c522b16869c0005018b0562a1ab0000a03148b0862a60001406296d0ac5ac05018a4582b16829c0b57018a4584e16b8157829030b0562d7028b80629158b402eae0280c522c15969c070114808582b16b8157829160ac5a0c7
  | 7, 0, 7 => 0x140c2c158b46ac501f00c522c158b5c0005330a4582b32b0000a29030b0862d60280c522c218b46ae00028b0562d1a83180005148b0862d0630140697148b0562d7028b80629158b4d8e00018a4582d17869ab005018a4582b16bc580a03148b0562d76480c5202160ac5ae03850a4042c158b5c7403148b0562d0d381406bc148b05a2f7
  | 7, 0, 8 => 0x18a4582b270b434e660680c522c158b5c0005018a4582d10b4cc0629160ac5a1a700014062c168bc6ace6018a4042c158b5c0028028b8522b16b0000a03148b05acf60000c5202160acb4c28018a4582b16869c7405018b0562d1ab80ce629010b0562d70280ce629163fc5ae3a0280c522c218b5d9205018a4582b36380c522c510ac5a1a7
  | 7, 0, 9 => 0x570145c03148ac5ae0501ad4522c158b5c0629010b0562d00b8140671148b05a017018a4582b1699434e280280c582b168d5c5005018a4584316b814062c2c0ac5a357000140629160b5aac03148b11a2b16869c0a0314818582d00b814062c510ac5a357029400602160ac5ae000280c5209158b580a03148b0563f1ab8140629160b4020c7
  | 7, 0, 10 => 0x280c042c158b46ae0501cb0522c158b5c0a0314808584316b80c5202160ac5a6c702d680629160ac5ae050185c522c158b5c0005018a458e216b014062c158b4ca3570280eb229160ac5ae051700c522b168bdc0a50018a4584e16b8140629160ac5a3170280c582b270b46ae03148b056cc16869c0003388a4584316b00c5202160ac5a1a7
  | 7, 0, 11 => 0x140629162fc5ac05018a4582b2d56dc0a3d018a4582b16b8001e03160ac5a356000140629160c05ac05018a45858168d5c0a03388a4582b1538000a031482c5a0161d0140602160ac5ae05018a40c2c158a9c0a29160ac5a0ca9b8140629160ac5ad970280c522c158a818e053300c522c16805c0005018a4584e153000065c148b0562d6
  | 7, 0, 12 => 0x5700c5202160ac5ae052800c520b158b5c0a29030b0562d2d3d700a03148b0562d7028a4582b1696818e3a0280c522c270b5e1605018a4582b16b815ce03148b05a017000145206161385ac05018a4584e168d5c000314808583016b0140670148b05a017000b80629010ac5ac000280c5275158b580005148b09c2d0630147c03148b0562d7
  | 7, 0, 13 => 0x2890062c158b46ae05018a41609158b5c0a6614818582b16b8140673148b05a017ae8140629160ac5ae05330a4582b16831c5005018a4584e16b80c5202160ac5a2f70280ce229160b45ee05018b0563f168d5c0a0314818582d17bb240a03148b05a017000140629058ac54c05018a4582d17831c0a66018a4582b153814a003148b0566e7
  | 7, 0, 14 => 0x29980629160b45ee0501cdc522c158b5c7405018a4162b16b8000a03148b05a226028b80629158b454e035e0a4582b16869c0a03148b05a2f4438146866018a4562d702b980629160b402e00028a40c0b158b580a031482c562d1ab8145c03148ac5a807000140629163fc5ac000280c522c0096980a03148b0562da3b8000a29058ac5a0c6
  | 7, 0, 15 => 0x280ce629160ac54e05148b0562d06029c0005120a4582b16b0a00a031482c562d7029400629160acb4e000299806291600580a035e0b0562d1ab81406bc148b0862d702b600629160ac54e05018a4582d00869c0005018a4582d4430000a031482c5a2f6000140629420ac5acc90280c522c158a9c0a29160ac5a0caf38140629010b09c2d7
  | 7, 1, 0 => 0x29cc5206160ac5aec90280c522c168bdc0005018a4582a10b014e629160ac5a0c700014062c218b46ac000280d1829158b5abe05018a4582b16b80c522c15ac85a1a7000140629160b50ecc9028a40c2c158b5c0ae6018a4582b153b240a29160ac5a0c7028a4582b168327ee000001406290580540003160ac5a350d300006291610c5a1a6
  | 7, 1, 1 => 0x1d0140629160acb4e0314808582b168a9c0b57018a4582b16b8000a03148b056836000145c03148b402c05730a40c2c158b5c000514818582b2d30140629160acb43570280c582b590b46ae05730a4582b16831c0a03148b0565a40b8140629160ac541a7000140629160b410c00028a4582b2d03180005358a4582b16b01406290102c562d7
  | 7, 1, 2 => 0x18a4582b16869aee005700c522c218b5a1605018a4582d00b8145c03148ac862d7028a40c2c158b434e05148b0562d06069c0ae6018a4582d17bab80a03148b05a017028a40c2c158b402e000280c522c2d0bd80a29160ac5a010638000a03148b0569e60001406294e8ac5ac000280c582b1f8d58000d018a4582b16b0140673148b05a2f7
  | 7, 1, 3 => 0x2cb05206160ac5ae000280c5238158b580629160ac5a0c0d38000629161385a1a602a8c0629160ac5ae05018a4582b16b85c0a035e0a4584e16b8145206160ac5a6c702bbc0629160ac5ae00028b80629158a980a50018a458bf16b814522c158b4d80c70280c522c168bc34e000280c522c528b580a501700c522b16b8a00a03148b0565a7
  | 7, 1, 4 => 0x280c52b3160ac5ae00028b85206158b580a2e018a4562d1ab8000a03148b1802d602b100629160ac5ae00028b8522b1683180629160ac5a5a0d38140629610b0562d70000c5202160b402c03388a4582b16869c0629160ac5a1a3e38000a03161605a3560000c522c468b434c0314818582b16869c0a0314808582b2d3ab80a03148b0562a7
  | 7, 1, 5 => 0x19c4522c158b4d8e00028b80629168bd95c0514818582b16b814062905878562d70280c0c2c158b46ae05018a4ea2b168d5d5c05148b0562d0638140629030b0862d7029cc2429160ac5aec4018a4042c158b5c0a03160ac5a3506381406291610c5a0c7b00140629160ac5ae3a028b80629158b5c0005018b09c2d1ab0000ac1018a4562d6
  | 7, 1, 6 => 0xc520b158b434cae0280c522c168bdc0a29030b0562d17b8a00a2e018a4562d7028a4582b168bc18e50018a4042c158b5ccc03148b0562d0d38145c0314a88562d70280d7829058ac5ae05018a4582d17d85c0a66018a4584d16b814062c158b4b43570280ce22c158b46ae05650b80629158b5c0629010b0564316b8140671148b0862d7
  | 7, 1, 7 => 0x14060b158b46ac000280c520b218b581e05018b0562d1ab8140629160ac5a81702998062c158b46ae053300c522c218b5c00053b8a4582b16b0000a8f148b0562d6028b80629159385ae000280c522b168cdac405018a4582b16b8000a03148c8562d60280c522c158b5a8e00141c4522c158b58000314808582b153014065c148b0562d7
  | 7, 1, 8 => 0x280c522c158b5c8e05550b80629158b5c0005730a458b216b0000629010b05a2f60280c522c2c0ac5aec9018a4582b16869c740314808582b16b8140629160ac5a957000a40406160ac5ac0314808582b168d5c0a0314808583016b8005202160ac5a0c6028b80629010ac5ae00028d00629158b580a2e018a456a916bce40a2e018a4562d7
  | 7, 1, 9 => 0x7300c522c158b434e05018a40c2c270b5c0a03148b11a2b16b8000629160acb41a60280c522c270b418ec90280c582b168d5c0a24148b0562d1abb240a03148b0862d71400c5202160ac5ae034b8a4582b16869c0673148b0562d0d38000a03148b05690602ccc0629160ac5ae0501af0522c15969c0629010b1442b16b8000a03398b0562a6
  | 7, 1, 10 => 0x2b9806291610c5ae000280c582b2d0d580a29030b0562d1538000a03148b0865a60280c522c158b6a0e05148b0562d15031c0629160ac5a010d380c5202160ac5a657000151829030ac5ac05018a4582b660b5c0a03398b0562d1ab8140673148b0862d7208140629058ac5ae055600c522c158b5c0629010b0564e16b8140671148b09c2d7
  | 7, 1, 11 => 0x18a4582b169b034e000280c520b270b580629160ac5a1a18bd580a03148b09c2d70280eaa29160ac5ae000280c522b16a1580a0314b0c162b16b8000a12148b0562d60280c582b168046ae053300c522c270b5c06290138c582b16b8000a29160ac5a0a60003c0629160ac5ac033985c522c158b5c0ae6018b0562d1ab8000629160ac5a106
  | 7, 1, 12 => 0x28b806bc148ac5ae000280c522c1500580a03388a4162b16bb987a03148b0562d70280c522c158b56ee0501ad4522c218b5c0005018a4582b40b01406290302c562d701af0b829160ac5ae05018a4162b168cdc0005018a4588a2d3014a003148b05a0170280c520b158b418e05018b0562d1a869c0a03148b0862d0d3d8c0a03148b0562d7
  | 7, 1, 13 => 0x648140629161385ae00028a40c2c1680580a03148b05a011abd800a03148b0562a7028900629160ac5ae00028a4582d0083180005018a5422b16b00c5202160ac5a4771d0140629162945ae05018a5382c158b5c002e018a4562d0d30000a035e0b09c2d6018a4582b1686a5ee05018b0562d360d5c0a34018a4162b16b8140629160ac7e2d7
  | 7, 1, 14 => 0x5701406291610c5ae0514818582b218b5c0005019d4562d1ab014522c1590c5a0c70280ce629161385ae03148b0562d17869c00c9018a4582b363014062c158b46b307000145c03158b46ac3a0280c522c16805c00051700c524316b0141a03148b0562d7029400629160ac54eae018a4582b16869e0a05018a4582b16b814cc031482c562d7
  | 7, 1, 15 => 0x280ce229160acb4e002800c042c158b580a03148b0562da138000a03148b09a2d60280c5206160acb4e05b200c522c158b5c0005018a4642b1530140629920b0562d7029405206160ac5ae280280c522c16805c0a03148b0565a063814a029160ac5a0c702b980629161385ae000280c522c2716995c05018b0562d1ab81406d1148b0562d7
  | 7, 2, 0 => 0x280c5202160b402e000280c522c150bd80003148b0562d18b0140629162345a1a70280c582b168d5caec90280c520b158b5c0a03148b09c2d0d38e80a03148b0562a7029400629160b45ee051700c5238158b5c5005018a458c016b8000a29030b0562a60280c522c158a86ae035e0a4042c158b5c0a03160ac5a2f1ab8000a29160ac540c6
  | 7, 2, 1 => 0x14522c168bc18c001d00c042c158b580ae6018a4162b16b8e80a29030b0562d7000140629058acb4c0001808582b168d587405148b0562d0638a00a03148b0562a71d014ee29160ac5ae00018a4042c218b5800030b8a4582b16b0145206160ac5a357029980629160acb4e05019cc520b158b5c0a29160ac5a3506380ce229160ac862d7
  | 7, 2, 2 => 0x2b480629160ac5ae00028a40c2c168bd80a03148b05a2f1ab8000a03148b1142d60280c522c158b550e05018a54e2c158b5c0005018a4582b1fb00c5202160ad642d7
  | 8, 0, 0 => 0x570140629160ac5ae00028b80629158b580a03148b0562d3638140629160ac5a1a70280c522c158b402e057300c522c158b5c0005018a4582b2d30140673148b0562d7648140629160ac5ae000280c520b158b580a66018a4582b16b8140629160ac5a5a70280ce229160ac5ae05018a40c2c158b5c0a03148b0562d0638000a03148b09c2d6
  | 8, 0, 1 => 0x280c522c158b4cae05018a4582b270b5c5005018a4582b16b814062916288562d7000140629160b45ec3a0280c522c158b5c000514818582b16b0140629160ac5a35700014522c158b418c000280c522c158a980a50018a4582b16b8140629160ac862d7000140629160b402c05018a4582b168a9c000314808582b16b0140629160ac5a2f7
  | 8, 0, 2 => 0xa03148b056b216b8000a03160ac5a3560001406291610c5ac00018a4582b1686980a035e0a4582b16b8140629010b0562d7
  | 9, 0, 0 => 0xa03148b0562d6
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
  | 0, 0 => 0xfff203ffe403c0000fde900fffffc084003c0c80fff900ffc003f7a403c0ff0021000f032000c60883f37f1406ff
  | 0, 1 => 0xfffffc0840ffffc8f03183ffff21408400000fff0216fffeb23fafe4fc00ff00216c0f03203afe4003f37ffce7dd
  | 0, 2 => 0xf4bfd4084003c0000fde900f032000840003f37f0006fffff23c0840ffd2000fde900fe8003f7a4003f00ffdefff
  | 0, 3 => 0xf03fc3afe403fac8f0210000ffffc085bfffa000e9e900fff23c08400000000fdeffff03200084003fac8febf900
  | 0, 4 => 0xfebffc084003c0c80ebf900f03fc0084003ff00ffde93f000dc3f39f03c0c80021000f032000c6003fac80ebf900
  | 0, 5 => 0x6c1ddb18737ffc0effe93cf4b2152d64af38c0ee3e03cf93e224e78cbc0c804b5900f03fc3ffff03ffffffff900
  | 0, 6 => 0xfff23fafe4ffe4c880318320fc03c0000ffffc8ffff93f014dc0501b03f8c8eebf93c000003f7bf03c0f80021000
  | 0, 7 => 0xfff23d2d64ffffff0021000fffe20084003ffc8efff93cfff200084003fffffffffc0f901de462337c0c00ffe900
  | 0, 8 => 0xf03200084003e4c88939832f0003ff7a4ffff370fdefc0f93e20084003f8c8efff93cffffffafe4fffff8f02103f
  | 0, 9 => 0x1c3f7bf03c0f80939e00f932024e608bc5ff0171ee2f6fe1e4e7837c0f80ffffc0f030038f8003c0c80ffffff
  | 0, 10 => 0xfc03ff7bf00073711406c3f4b2140c60ac3a00fe8e11df03203afe48bc0c80939800f032020e6003ffff0ffffc0
  | 0, 11 => 0xce323f8fc0ffd2c844b5928f48de9253f53e4ff8021000fff03fffa4fc2d37ab4a6d4ffc003a7a403fff8f939e3f
  | 0, 12 => 0xffc000001bffffc85fff92bf480012524003f37f0000000fcffc005bffe0c88ebf932fff23fffe400003701406c0
  | 0, 13 => 0xfff23fafe4ffd2c804b5900f4b216dadb53d2c85021000f90003f7a403e0c88839832feb23fffe4ffc0c804b592b
  | 0, 14 => 0xffc003f7a403c0ff002103fcff03f8f80fc00c8f02103ff4bfd7ffffafd2c85fff92bffc000000003c0ff0ffffe2
  | 0, 15 => 0xf93e21b9c737ff000fde93ff4b013ffa4a000000fde900febfffffffffc0c80939e32000dc0001b03edc8a4b5914
  | 1, 0 => 0x48015210427ffff8021000000fc4005b0ffac0eebe93c0fcdfed29bfc00fff0216c0000dc2d29b03d2c044b4928
  | 1, 1 => 0xfff217ffe403e4f80939800f93e23fffffff8c0effe93c003fe0085bcbedffab7bef6f4b214084000000706c61c0
  | 1, 2 => 0xf03fc3ffffffc0c8093982206c1dc000003ffc8efff93effc023f7a4cbf8c0ee3e03cf93fc0084003d2c854b5900
  | 1, 3 => 0x6c1ddb18403c0c804b5922ff303bcfa0f3c0ff0939e000b402ad28053e4f88dbdf3bffc01ff7a43400070000000
  | 1, 4 => 0xf03203ffe4033fc0fe3e03cf93e224e780000000fdeff2fffe23ffe403f6f8ddbdf3bfe323b8fe0fbf6f8d939e3b
  | 1, 5 => 0xfb7fea4e78cbfffff939e32000debf7bffffff8dffff3bffc03ff7a403fff8effff3ef930224e20c00037a0006d4
  | 1, 6 => 0x3c0000fc003f11c1fc3f93fe3ffff00003f00016c0f03e03fffc03e4000918800f032000840003f07ffdefff
  | 1, 7 => 0xf93e024e7803e4f8f939e3ff93e00084003e4ff8fffff2f03e03fffffc1b0776c61c00b402bf7bfffc0f80021000
  | 1, 8 => 0xfff203ffe403d2ff0021000f93e23fffccbffff0fff900ffbe3feffcffc0ff0fff900fff03b8f80f3e4f88939800
  | 1, 9 => 0x6c1dff7bfffc0ff0b7bec0003fd4085bafd2c85ffffffcf703bdf80f3ffffefffffcfffffd2d64afe4c80021000
  | 1, 10 => 0x12524affff8f939e320fc1fdb187fc000000006fffffff8084003fff88939e32f4bfc3ffff002d37ab4a6c0
  | 1, 11 => 0xf93e20084003e4f88fffff2fffffc084053fffff021032f93fe2defbcbfac8fe3f03c0b4de8000003ffc80fff900
  | 1, 12 => 0xfff203ffe48bfff88ffff320480140000ac2d00a000014f00000000003e4f880318220fc03c000003c0f80939e32
  | 1, 13 => 0xfff2152d64afe4f88939830fff0380800033fc0ee3e03cce303b8f80ff3bc0eefe13cfffffc084003c0c00ebe900
  | 1, 14 => 0x14fc4505b0f3dc0ee3e03cf93e200840c824378b4a6d0f6f21d2d64bfc0000fde900f97fe25e7bcbffc80021000
  | 1, 15 => 0xf03e024e788be4f88939e3ff03203ffe4002d370b4a6c0f93023ffa4c3ffc8fe3f03cf032012d64afffc8f4b592b
  | 2, 0 => 0xfff2152d64ac24008000032ffffffffe403ffff0ffffc000003ff7bffc0000000003ff93fe24e78cbedf88b7be32
  | 2, 1 => 0xfffffc084037c0ff0ffffc0fffffc0840fc1b077484109fffffc0c608bd2ff54b592bf90003f7a403e4ff0ffffc0
  | 2, 2 => 0xffc017f7a4affffffffffc0fffe00084003d2ff54b5feb0fc1fc000003fffff0210cdfff23fffe4f3ffff5021000
  | 2, 3 => 0x6c015b18427ff000918800000de8001bffd2c85fff900f93e224e6003fff8e0210000481d5b18727fff8f021000
  | 2, 4 => 0xfffffc085b53e4f88939efffb7fe8084003c0ff04b5900000003f7bf033ac0fe3e03ff4b23d2d64fffff8fffffff
  | 2, 5 => 0x24638cbd2c85fff92b000003f7a4afd2c85fff92bf4b2152d64fff6c8d4b593bf93e22defbdbfff88939e32
  | 2, 6 => 0xf4bfd7ffff0000077fdefffffc02bf7a45000000b4a6d4ffc003f7bfffe4f88939e3001cfc4005b0c3f000000000
  | 2, 7 => 0x32140840aff8c8ee3f03cf6f215bde4ac053701c0fc3f03e000840001b0706c61c0ffffffffe4f3c0c80e3f000
  | 2, 8 => 0x1dc00033738c0effe93cfffe34084003edf8a939e36fffffc0840ac1b00700000df93fea4e7bd800000fdef32
  | 2, 9 => 0x3f7bfaff6ffd021000fff03bffa4001a00768610dce303f8f80ffc0f80031822cf303b8f80fb3bc0fe3e03d
  | 2, 10 => 0xfffe03fffc03fffff939e00f93e23fffccbfffff939800003ffc0840001b007fdefffce303bafa4fc000006c61cd
  | 2, 11 => 0xfffffffffcc800f88021632ffffffffe4affffffdbdf3b0b4002d28003ffff5ffffebfdbff7ffffeffffff4b5900
  | 2, 12 => 0x3ffff8fffff2ffffffffffcbfffffffffeb06c001b18403fffff4b5900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffff240fc0000fffffff00003fffffffffffffc903f00003ffffffc00000000000c688885240140000
  | 0, 1 => 0xfffffff0000000000031a22ffdb57f0000000dbf03ffffdeb6ffaffffc00dbf03ffffdeb6ffafffffffffffce5dd
  | 0, 2 => 0xfffffff00003ff240fc000000000000000000000000000000000000003ff240fc0000ffc903f000000000003ffff
  | 0, 3 => 0xffffffffffff7adbfe800000036fc0fffff7a000e80000fffffff000000000003fffffffffff000037adbfebffff
  | 0, 4 => 0xfffffff00003ffffffffffffffffff00003ff240fc0000fffffff39774000000000000000000c688b7adbfebffff
  | 0, 5 => 0x56d3ddb18737fff6effe4bc5492552d6daf38d2ee3e4bca92c224e78c9524954b5b6bffffffffffffffffffc0000
  | 0, 6 => 0xdeb6ffaffffc00000031a22000000000003fffffffffff2149005000037adbfebffff0000000ffffea4b08900000
  | 0, 7 => 0x5492552d6dafffffffc0000ffed23f00003fffffffffffffc903f00003fffffffffffa91ade418737fff6effe4bc
  | 0, 8 => 0x549255200002a4b08939e32ffc903f00003ff240fc0000a92c22400003ffffffffffffffffffffffea4b08900000
  | 0, 9 => 0x56d3ddbffffea4b08939e32a908024c688885240171a22a92c224e78caa4b0893fffffffdbbff92f00000003ffff
  | 0, 10 => 0xffffc852401400000000000c688b7adbfe8e5dddeb6ffaffffea4b08939e328824220e78cbfffffffffff
  | 0, 11 => 0xce36ff8ffffd524954b5b6b54a4a9229253ffffffc0000fffdbbff92f2adb6ab4a494ffc903f00002a4b08939e32
  | 0, 12 => 0xffc903ffffffff6d5ff5b6b548001200003ffffffc0000000244006d0f7adbfebfffffffffff0000085240140000
  | 0, 13 => 0xfffffffffffd524954b5b6b54925522925152495480000ffc903f0000220908839e32fffffffffffc00000035b6b
  | 0, 14 => 0xffc903f00003ffffffc0000ce34bb8f92f000dbf03fffffffffffffffffffffffffffffc903f00003fffffffffff
  | 0, 15 => 0xa92c22418737ff240fc0000fffdbbff92f000000000000fffffffffffc00000039e32000000000001524954b5b6b
  | 1, 0 => 0x549255210527ffffffc0000000244006d0f7ad2eebe4bcab6daad2925000dbf03ffffab6daad29251524044b4028
  | 1, 1 => 0xffdb57f00002a4b08900000a92c224ffffffff6effe4bc0036fc0ffffeadb6ab7beb6ffdb57f000015b4f76c61cd
  | 1, 2 => 0xfffffffffffea4200931a2256d3ddb00003fff6efffebeffc903f00003fff6effe4bcfffffff00001524954b5b6b
  | 1, 3 => 0x56d3ddb00001524954b5b6bef3cbbcf92f3fffffff9e32ab6daad29252a4b0893df7bffc903f000015b4f76c0000
  | 1, 4 => 0xffdb57fd6daf38d2ee3e4bca92c224e78c80000003ffffffed23f00003f6f9ddbdf7bce34bb8ffafaa4b08939e32
  | 1, 5 => 0xab6daade78cbfffffff9e320024a80ffffffffddffdf7bffc903f00003fff6efffebea92c224e10c00092a00a494
  | 1, 6 => 0x91001b43fffffffffffc00091001b43ffed23fe78caa4200900000ffdb57f000015b4f76fffff
  | 1, 7 => 0xa92c224e78caa4b08939e32a92c22400003fffffffffffa92c224ffffd5b4f76c61cd0000000ffffea4b08900000
  | 1, 8 => 0xffdb57f00003ffffffc0000a92c224e78cbffffffc0000ffbeffefffffffffffc0000fffdbbff92f2a4b08900000
  | 1, 9 => 0x56d3ddbffffeadb6ab7beb60036fc0ffffd524954bffffef7dbbdf92f3ffffffffffffffffffd6daea4200900000
  | 1, 10 => 0xd6daea4b08939e3256d3ddb187340000003fffffffffff00003ffb48ff9e32fffffffffffeadb6ab4a494
  | 1, 11 => 0xffed23f00002a4b0893fffffffffff00003ffffffc0000ab6daadefadb7adbfebe4bcab6daad00003ff6d5ff5b6b
  | 1, 12 => 0xffc903fc688bffb48ff9e3200000000000000000000000ffc903f00002a4b08931a22000000000002a4b08939e32
  | 1, 13 => 0xffdb57fd6daea4b08938430fffdbbf0000338d2ee3e4bcce34bb8f92f37bd6eefe4bcfffffff000037ad2eebe4bc
  | 1, 14 => 0x214b44506d0f38d2ee3e4bca92c22400002adb6ab4a4945492552d6dafff240fc0000a96d225e78cbff6d5fc0000
  | 1, 15 => 0xa92c224e78caa4b08939e32ffdb57f00002adb6ab4a494fffdbbff92f3fffffffe4bc5492552d6dad524954b5b6b
  | 2, 0 => 0x5492552d6dac00000000000fffffff00003fffffffffff0000000ffffc00000000000fffffffe78caadb48b79e32
  | 2, 1 => 0xfffffff00003ffffffffffffffffff000015b4f76c4149fffffffc688bfffffff5b6bffc903f00003fffffffffff
  | 2, 2 => 0xffc903f00003fffffffffffffed23f00001524954b5b6b56d3ddb00003ffffffc61cdffffffff92f3ffffffc0000
  | 2, 3 => 0x56d355b10527ff240fc00000024a80fffffff6d5fc0000a92c22400003fff6efc000056d3ddb18736a4b08900000
  | 2, 4 => 0xfffffff29252a4b0893ffffab6daad00003fffffff5b6b0000000fffff38d2ee3e4bc5492552d6daea4b0893ffff
  | 2, 5 => 0xe78c9524954b5b6b0000000d6dafff6d5ff5b6b5492552d6dad524954b5b6ba92c224efadaa4b08939e32
  | 2, 6 => 0xfffffffffffc004b703ffffffc903f000000000000a494ffc903fffffea4b08939e32000244006d0c00000000000
  | 2, 7 => 0x12540d6daf7adbfebe4bc56d355bd6dac85240141b43ffed23f000015b4f76c61cdffffffff92f37adbfebe4bc
  | 2, 8 => 0x12dc01873738d2ee3e4bcffff77f00002a4b08939e32fffffff0000000000000000a92caa4efad800000039e32
  | 2, 9 => 0xfffffffffffc0000fffdbbff92f15a4b76861cdce34bb8f92f2a4b08931a22ce34bb8f92f338d2ee3e4bc
  | 2, 10 => 0xffed23fe78cbfffffff9e32ffed23fe78cbffffffc00000036fc0000000000003ffffce34bb8ffffc000000061cd
  | 2, 11 => 0xfffffffe78c800908039e32fffffffd6daffffffffdf7bab4902d00003fffffffffffffffffffffffffffffc0000
  | 2, 12 => 0x3ffffffffffffffffffffffffffffffffff56c101b00003fffffff5b6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 357 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 357 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 357 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 357 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 86
  | 6 => 836
  | 7 => 488
  | 8 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe4310599d279f3958f5b5135274fa7f9
  | 5, 0 => 0xcbd250cdc4977eb1c3134c87c1ed8304c04e61c4bde79c08bb07446cb81fb3deb7698c46b498e7dbb35efc73b126c3afad7c7038ad28f080a899c401a288911a9ac1740e982656729141ff588fabef918c569f1e896f74c2819b2cdb812764037ff4aa277b42b56e77e03f387660003d7501117e717b67c5717a457b70ee4751702dbfb9661dba79657b21a15f8816d45842b88853494de1512232704c3a9ff6485e26e8479d9f5045ebbfaa423dc1173812fde333415ddd2e8587312de7095d2d586eb52c32a5322a17548127e5f264266d010a1e4d23601af268dc152416281125ce7a10dedeb10acb9e640aa9e6ec07c8b08607b62111036d042402a4740d
  | 5, 1 => 0xffc52bf2fd93994afa8bbdadf4f45b83f3b0e6a1f09d1126eeb30dabee596d3ceaff76b1eaddbd7ee4c75004e29ace6fddea108bda58bd0fd5af1329d460a1b8d3df84d2d313061ad2ca91f1ce19afa8ce072c1acc1bb874
  | 6, 0 => 0x164a3680163ef4a415eebda815eaede915e9c523154a768515154c9c14a0bc1212eda04612e6087512b28f8c12a8c8fb11dbbe9811a399c0119e2f6a119abe881121a8c8110b03ac10f5bbce10d303ab10943a76108e1b8f0f39231c0eef30450ee18a610e86e90d0e410d2a0e2925fd0db0d3410d8687440d0994b80c7aa9730c76b2fc0bde0f070b84a1910b07ae160a5e03e80a5bbb060a5a9dcf091e2434090ca4c608c0717608b6a9ac088b9c370888b9e40825ce0e07fe25ca0730cf0006e534f106de02a206d693fc05a617bc04d249a4047724df044e6026042d56d103bda28002f9ec8602f971ff0184298e01680a8300deecc100b732f5001b07df
  | 6, 1 => 0x2b457b072b42fd002b4108d32b3667192b1b8d642abb494c2aa184d62a6e7f532a10172529c9f8452967649128ea4da228b5764b28a679fc289e4129280ab3f027ded55727bf8f0326bd9f6626a601992675e9362608ac4424ec187c24de34da2166bee920d3d93220bd1271209abc952090380e2014b8841fe2c1bc1f9748ee1f6fb7bf1eae35bc1e7bd6e81d62fcac1d1b97191d000b271cd281f61c66a8791c0b90161bed304a1bc489a91b9f738f1a81704b19df432c19cf54c619b9c8681996d3a01987414b1918886319169432190d59cd18f8cd0618759594184b91ca1806210c17f55e41179512581783d36c1747b7e1172573a816ef4e9b16a36f17
  | 6, 2 => 0x3aefc9ab3ae6eff43adf09a93ac0cf1d3a4ffc3c3a4d409939e1d15e39c1856939bf7c73388393b038132deb37fc8ae137ee6b1137ea033637d1891637b7d27837b69d173730adb336ed2d8536b7087836a8270e35a264d335823129351643e73506da8334eea3f034142b2f340c055d3408359e33e1110033d66160338dc01b3376f89932b55a233232698832139bb931be316231a7d8f931800e80317d6208313a78a130edd236305c30e9305a44fd3055d56c30472c373001770d2ff9064d2f89bd162e70adad2e6076652e4563712e44575a2e1f46762d7eac952cf97cf32cad2e5a2ca9ab712c9221e72c5e54df2be112cf2baf016a2baecc1d2b917ff3
  | 6, 3 => 0x5021feda50042a014ff17d884ef4c8634ecd1a174e559de44d5aaba94d4a6cce4d0123ee4cb0a50f4c9c49b34c70991f4c6f5f184c14b6be4be9badf4bd53fe04ba75c444aaf9a9a4a8192c149aef55f4938d51948ea497248605666483416914813697148012c6847f6dbed47d26dcd47be732b47a4f90747989971472b80d846f8474e463c5e0645f7656045f4d53a45e0f48345d63c98459171764428830443fe1c424389e25842d567a842a2d4d342885ed24261269242450787423c7d16423201b4421d8d7541a65af64182617a40af9e8b4091fa5a405097573fdf66173e78c6e63e51fe3b3e4e69c03d681c273bd1b3c63bc2caa43bc075493b7a7d2d
  | 6, 4 => 0x68319f296821124f6801bcbf67e0eae56785dc5d65da781065727670655fe0876518dbef64ef0a7e64dee9376452eb0d63005d2862d8b4e462ae72da624072f5621af78661c1bc8f61ae76a9617feb5d604f49695ff86f755fe36ac35fd2e99f5fbe902e5e1792275dbd09885c70ee4c5c70547a5bfedc645b8fbd8d5ac80da45aaea9d15aa6c3865a665a4159f5856759f16d3b59e1e4e459873650595d9704595d5d22594090be5924fb8b58db3b25583d0f915837cd8157e7fbff57856266577b13e3575aab9656d0d21d5659ddf2564bdcd3556a4e0b54feaba054b65dcd52b7de0e52552df251b439c45199ffc25147c85d50fcb6f250c6ab77506d52fe
  | 6, 5 => 0x7928b1497895560c781ab8fc76ded0397635727f762b99697603a2dd75d13e9275a3793875985b98745b069c736c3eab73241c6272eca4b472d4aa757259ef837244ecfb72411d3c7232f81a71c71b6c71c0393f71bf5b2571b8b9ee7197b2e17191772d7138cc5c713860cd70fd72ea709676ce6ff14a9a6fceca7b6f300be06ed9c95b6ec57b246e4243826e31edeb6e13b8366df9fabb6db1357f6d8d1ea66d55df3e6d175cc66cdc45a76cd020406c5be4026c19ec676bb174bc6ba2e3c56b1feae46b086ae36ad125e16a973c7d6a7754776a2477dd69f9c50469c4a3f969b7177469904ec9697ea8156915d84d68e5dae768a4a5e5689eda766892f23a
  | 6, 6 => 0x8b3305c98a9a86ad8a5ef65a89a3748f8956d822894da26988d6051288620e1088593baf8771bcb786fb326786f0e7aa86acf24a865c68f18600359084bdff6d84a6a314849badb084979a8f84689b4d845a15cb8446c8f884020eb283e1371583b6318783ae4b3c83a07057836e2af58362853b8308306482e10d7782b2157a828ebe06825b8c1e81e51ee1811da4dd80f5fc9980383f3b7f5fc0887f1e564e7ea7555c7e00b2787da310a37d937e807d85f3b37d71eebb7d249d9d7ced81b67c4c1ca37bea7d587bcb40327bb3936c7b42b56e7b27ed267b0d0d717aaad3e87a4f50137a42a7ca79e743ee79bc3e82798360047976ef16796090b479298690
  | 6, 7 => 0xa08d943c9ff24c6b9f67cab99f2b42af9f1bbe409e8831079e626cf09e12fb039dccd3d09da195429b9f2e369b5bb1f19b57be799b344a059aa3f8639a2df7a39983b6e3994604c7992c8d5599234a2d98f5ebb898f06b269859555f97ef9c3997e272d9971839ac96433888960f766f95fd2c5c95ed34d69516b0fa9508b3e094b51a7b94537ae5941a49f5936babcd932db16292d67fed92c42ceb92bbc7dd928f27af92890d2d920ca6d8920b3ccd9208d71991d7069f9174404490fbdfad90f7e00c90b351e99060858b905cc043900f764d8fac803a8f658bee8f653fac8f3ac7528eea19ba8df9a7c88ce6acb38c98c07c8be73fa38baa665b8b34a47b
  | 6, 8 => 0xb42407bfb3d14336b3a676ceb3667e10b2e9e77ab2d26230b2b55790b293ee3ab283d689b24f30ddb2295fe2b2003480b160e5e2b15ac357b14211ecb03b1c5fb0288482b0264eefb0041179afedb434afd73875afb86f67af8e6251af1ec88daf0110c7aeec9bcaaee36e06aeb1faadae7ab136ae7a07f8ae74a4d6ae341a2eae2cfb4bae129a99adb0ef89adae2acaac6ef4bfab84c9f8aadfb3faaab60831aa939139aa3f955aaa087b2da919cbd7a89118d0a8255610a8251c4ca7fd8b97a7eb8b52a76b4f4da7594ca9a7397694a6d7c214a6768364a63ffba9a4cd1909a403f334a3c4d88ca3a74f86a37fcfb9a3195689a16e2bf3a1065655a0ca3aca
  | 6, 9 => 0xc64e8e22c57f7335c572457ac5454d8dc484c5f5c463bb14c430c904c3d88b76c38f127ec3409628c32e2226c2f6ea39c2f3e102c29233d5c273569ec1f7f2dcc1e22041c19cda02c13a5561c1396b41c0c5fa01c09f0020c02aa9f7bff74d00bff60233bfdf6e4bbfc27170bf568c7bbf2ee437bf24e7bcbf04b412bee2ef9bbe7126d9be4feae4be3bf042bd87d73dbd60ebc6bc5e719abc47243bbc3a303bbc399a16bc171429bbf93119bbeebb09bb2d0de8bad36796bacf4455ba991f48ba5fe039ba246113b9f702dcb96b58c6b87316acb7beecdcb7569b65b749d50ab72d1ba2b7012f7eb69770f3b6187b80b6102e59b4576ebcb43e9addb437ec3c
  | 6, 10 => 0xdcaf1abadc0a71e8dc0153f3dbdd5d9edbd173efdb98436eda7f39dbda167963d9ba00c0d9a8cf76d96a2915d8ec8c0ad8cca263d8bdf00cd8b666fdd898749dd5ee270ad529df2dd4b4b8a8d40415aad3ce8f10d398fd13d2cd77d5d2ca9faed25ba817d25533f1d2303464d1cbcbf7d1a7ae52d148d45ad148aa12d11f6974d11892ced0973915d017c456cf58bf81cf48f710ce889795ce766a17ce12a4a5cd8cec1ecbb4849dcb5b9707cb37f232caf361d4ca76db32ca523962c9e34df9c9d31a40c9ccce99c978dbe5c96d8c19c9581d45c8a647b4c89d7b8fc7fb49cfc7c54574c78bdac5c7807e31c744288ec7230208c6ef8a39c6eed545c69f7bf1
  | 6, 11 => 0xed14e65eecdb2a90ecb2ef96ec284b1dec03878febdefaa8eb00a416ea4304a0ea0c083bea05905be9d1cc52e9ab07d6e9827d08e9556c88e93545f6e92b2b22e8eeefcfe8c2706fe884d77ce8408751e83db656e800842de7c68d21e71abdcee6deae5ee6b9fac2e64eaf5de647a59de59a4bdce587d79ce55ed9aae542f83be50c25f4e4af6b02e47777d2e458c67ce3e8dd2ae3e26edde3b93d05e359c2bee319d0ffe304e11ee302bc9ce2c313a7e271cd96e1bf927ae17ef874e107e54fe077421bdfa05005df1e4658def69e14ded432d1de90c0a1de88da56de81e920de6e0245de38e0b6de3480bcde2821c0dd9e38b0dd9dbfbfdd694d20dcbda979
  | 6, 12 => 0xfea818cefdc0da5dfdb6fa3dfd6e64c1fccebbc2fcae0856fca6220bfc3eb1b8fc02cecffbb606f8fba0428cfb8694d5fb7093b6fad792e2fad3ffe0faa86ed7fa7ff5d3fa4855caf997bd61f7b17ebff795456ef733b868f6c5192ef6b5bc52f65e2a99f61649e1f602324cf5dd3d9ff59f4fabf59bd365f582bca8f5629414f52566aef524d273f4e87bcaf3f60230f36d449cf34bcd0cf34726e2f3399a5df322257ff2985b36f2929a63f2215d5ff1e83823f1a56a3df1a39538f1109419f10b49cef0cccd2aefde0dcbefa703a7ef938b8cef4b19afef12d323eef4f959ee616c20ee596b47ee12c54dedf5561bedd56df6ed5c4d50ed4fbe9eed47d853
  | 6, 13 => 0xffae1c52ff4c4dd0ff0cdf9efef0c093
  | 7, 0 => 0x19728323196926bf194d07b418b98c20189246be186b8f5c18572f9f1804d3f117c2485d17722258169ad4dc167ebc1d161ad833159b56a6158f0194147be17a147387c814445611141f8fdd140ddc3213ec0a33131d3b541295c328126595bb11f546a611c9fc59118cffeb0ef521b50ecd7e060e62c7b30e5b66e90de1f81f0d95e17e0d83c2d00d359d660c11c00d0c0c577e0bd1405f0b8bbf6b0b5e54bb0ae68dfb0aab76dc0a4a180909c8d28f09773144093db6800801277907f908f7072164de06d33f740626d891056ee26d0544cdf604e60c590451cc9a044918ea03d6c52b03be3f6103490f6b0346c6ec02f5fddb0296fcee01b8a8df002f4827
  | 7, 1 => 0x3b9517d93b8c25f93b458d6a3b06123038b8130137b083fa37890e22376a4f69375c328c34d1c21a33ac4949333c7658331f83ef327eb8fa31b30d7c31740dfc3092a0e2301873802fd10e1f2f1086872ee9e7722ee5f83b2ebcdb922e33593e2e10e0672dc35a212cfda1512cf45da32c9d909e2b53794829bc3f2e28f2496d28f185fd28ca102527c93ad126c74c06264ce74e24f1d90e244dff912385f93e2358f6eb22f2b3902238380d21f40ce021da3c2020bd10b42029837b1fd5f0941f51e26a1eb180c41dbf2e791d0c61251c91f0b51c7f660e1c1160c61c0b1db81c02e4e51bf4df671bebd8d51b7dd38d1ae554351ac1d96419e4b47719b15e68
  | 7, 2 => 0x5e0ed8325dc93dfe5db7a25f5cfc81f05b1760205ab5abb15a24f22f58bcfd2358871ddb57c4634856d55ab6563a3637560409b255d3db1d555e780a54f6116554bb11625310cae8527d3daf51529dc4512e3a1050d632f75036a980502e2e444f85907a4f2308104f1c75a54cae6cf64c9baf514c8d80f44c86d5c94c50a0f34c2e2f414c1adfbd4b550f714b0d465449c137dd49a1a3af4905654b477294e6470ecdb24704685f46e757da46d957714667b1cb463a0f174541e84844aae8624488eff6425dbedd41ba41a0417604ab4125de8a40fe68b24066f10e40300473400015073ff13d583fd89f2f3e22f7d83df0e01a3cf2573b3c5cd0913bb392b2
  | 7, 3 => 0x816911028130b34b8128f3f37ff4ae5b7f2d59fd7e0ce9f17dd6920f7dcd42aa7db3707d7db0481d7c7dc63b7b6389707adb1b247ac3e1087a5ac633795af53878ba6f2e7774f1d5772f6e95770ed37276abcfae75a33707748bed827278be207244f78c71e530e76ff5e8216f1f7e7a6cb455396ca48b736bee9c076be2999a6a75398c69da458569904ec96986998d690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6722ad006650e12d664a2e4d6640f86d6601c8f464bb1a68644d152063ff7f47639e21dd62a89ff7626efe4162125aeb61279f2a60c081b7603fd012602edf6e602cf47e6001d5a75eec2d245e4f53365e4e7aea
  | 7, 4 => 0xa3bebdf8a103dc80a07a6a93a06d9774a039bc459ebdebb09ca6bdbc9c31e4e49c1846119c0a3ca09bea8a5f9b6fcb9a9b4c7f429b0e758499d4553f9914f27f98fd6fd798e90a55985000ef9839f57d96f519d9967edfc8956af0e495546bd0950e425494ea215094acc95294ab5faf943d5a67938d511f92a935379244de839242763791ffdd0791aceac491869cbe8f6f46a38f3934cb8f0950aa8ed4acb68d5948148cc0460f8c8c40a78b9a7c8c8b1d15ca8ac1d3288a898891881542e487263362868acfaf85cf5b4385b3ccb185a3bc0f8547b55085203f7884d8e400849badb084135e9584013fe783b31a7d834aeb7f8319913682e694cb824ebd76
  | 7, 5 => 0xc4da6697c4cca2acc3d35428c3827a75c18ac36bc169a7a0c165d7e1c09467eac08ae272bf9c689bbf95a982bf27a43abe769f18bb359065bab4727aba2b822db99fd817b8db3bf4b8687b24b7f96484b7794bf6b682980eb6270e0bb5c668b8b4d5fc31b29ef262b275c1e6b2061d32b1838f47b158ad0fb049ceefb0316723afe37ca7af359018af00eea8aef48215aee5b794ae745bf7adf473f8ac719787ab768fc9ab7128a0aaedf902aa7319c3aa6baa8baa51426ea99d0106a8fc3611a888922ba8845e94a83403ada77db8c7a768100ea6ea9da8a6bea662a6bb5e7fa64e8b36a58da0a1a58567cea55b949ea50f6f2da4e7f955a467d71ea3dc3944
  | 7, 6 => 0xe8a202a5e71fa43ee64eaf5de45de151e4386609e4107bb6e23f800ce23775cde1f09bdde1edd638df3cc41edee0faf3de7c5035ddb2f137dd44ebefdcf66048dc851221dc5b1b28dc07acb5db7c6105db4ac3addb1575efdae1e332da5e734eda2371fdda067d68d95733d7d916e5cfd8ec7b58d8b7c90dd80e38fad7ca020fd7c3a15ed75bfcc7d71460e3d6a4388cd696775cd6363344d5e9694bd358ca24d2925225d175aa0ed0e21cd5d0bc3a17d07dc621cff609b7ced40b9cce54a77fce16f6e3cdef810bcde6a237cdc8ba32cd52d7cdcb3cc489ca94fea2c98e47ffc972257ac8fabac6c7abb727c73f73a1c5ca4838c58557c3c5825014c5234e7b
  | 7, 7 => 0xff33d146ff047dfbfe83ae67fddfc652fd1304b1fc4e4806fbadfa39fba0a51cf9eb2bdaf8a2ddc1f6270e5cf5ccb364f3d7fef1f3caa704f303c3f4f29bf981f0a9d6b2f071128bf0457ffeefc4b06aefb5a3deeee8ad45ee9b0dd6edacebaced820230ed6973f8ed36436aec58a0dbebacd05deadf4d6eeac36ef1eaac3b0beaa4b7c1ea5d0618ea4304a0e9e3dfc4e9af7767e9a376e3e8ce564ce8c274a3
  | 8, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc68acfd0c02871de9437159c8ff96af68f8b65ae77cbd18269904ec95dbd098844efaef63d084ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84108401800010820080310608806000042040200000800910032080018c01928410060108410803008c1024018042140324c031060980600d820480300000a84010020016420c0190a019260108200063006aa1005180420c8200c02104001c600000004110140990401800000041040c00641004000000000002841280718000040028801900b1006000001002200841002018032054200c02102a100600c820040300
  | 1 => 0x128071000000a038800000b190400004100e2000000020080001082108000042014400000381220000288869000008121080000000000060042402200000aa09100000000000000042024400001540a20000082201000000000000502841006018840500300641084018061108200c0210a021260108058803000019020100000400388021284100600c932080300642084018032080048c01000b1906000020040200
  | 2 => 0x19082100000840388000000200200000181220000190011000000204880000649004000050109200001900910000081200800004001440000410802000018a621000010801880000a420240000324c82000021064100000800488000042908400004200e2000012a82100000c910080000a019240000154022000029884900000d5400800000001c200004350c2000021001100000400088000000000008000080e200
  | 3 => 0x2888410000144324800008a10840000058802000010840100001142148000000100200005110120000000640800010c410800004a88040000250022000002c42100000d4204800004281440000324062000010a821000009410080000030144000042508200002906090000016410800008a8144000005908200000040510000104008800000100c400003240e2000010a09100000c8028800004080440000304c0200
  | 4 => 0x2080510000114018800000a00c400003241220000212401000000a0488000082024400003540a2000022864900000c1100800008a18a4000025006200001900310000015028800000301c400004200a200002282010000108410800008a1024000042440200001028410000144204800004000c4000025012200002888490000000028400004001c400003250820000288609000008400880000641084000040500200
  | 5 => 0x10a64100000850388000042900400002040a200001028210000081048800008490840000214402000019201100001090288000084a084000042412200000006088000085420800004080c40000204c82000010207100000c9210800004a82440000204402000020a8210000085008800000000420000424062000028042900001143048000084990400004240e2000019205100000161008000064a084000035085200
  | 6 => 0x1882000000105100000006288000000214400000010220000000c0100000008688000000424400000008220000000121000000064880000000184000000202200000008410000000860800000041040000002102000021406200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3020100
  | 5, 0 => 0x17091608000815081414131211100c0f0e0d0c0b08090a030908080706050204
  | 5, 1 => 0x8282726010825240f23080808221121200c1f1e1d0c08071c1b071a19081817
  | 5, 2 => 0x1b290c16080c20080c072d0808082c2b2a29090c1e0c
  | 6, 0 => 0x8332e0c082e3238372e36351c0834303233322e08310c3009082f080c2e0808
  | 6, 1 => 0x134308422e3108410808400c1b2e3f2e3e3d3208323c3208082e3b3a082e3539
  | 6, 2 => 0x3d4b352e35084a084948080847062e3546080808352e2e0845082e441e082e2e
  | 6, 3 => 0x353508080826583b57355638080955540853325208325150082e4f4e4d08084c
  | 6, 4 => 0x6308086261605f08083e413c5e5d085c083f08320c5b5a4008082e2e27320859
  | 6, 5 => 0x706f08082e0a0835086e2e6d6c086b3f6a43082e69686708506608086564082e
  | 6, 6 => 0x35792e08784d0a082e2e084c35080c082077080876757408485a1e0873720871
  | 6, 7 => 0x5e2e087e321e08082e6908352e7d087c2708262e08080835352e357b7a2e0848
  | 6, 8 => 0x4d080908322e085b40853b0884402e830832083b3541088208082e0881807f35
  | 6, 9 => 0x356c08790832908f79088e8d088c328a42088b8a89410888083532328786082e
  | 6, 10 => 0x359a4c992e9897262e0896350808089520085a2e082e949348322e92082f911b
  | 6, 11 => 0xa1a008139f9e353508080c0808746732086635359d089c9b9684089806320832
  | 6, 12 => 0x8330808a865a792a60874080c2e082e850848083b7ca5305b08a4a3472fa240
  | 6, 13 => 0x80c2e58084c352e1b080887970808083a457935ab320a2eaa08a9350a08a908
  | 6, 14 => 0x80a2e0a0a2e2e323749081c820809080830330608082e2e6e09312eac2e9108
  | 6, 15 => 0x5735387755542e67083532505677353208a21b087aae0841084e085a393dad2e
  | 6, 16 => 0x82e0843084935b1354f084c6260355f4e3e2e083c5c08b04708af08463f441e
  | 6, 17 => 0x5808b20856082e0c087356355732533852080808350808086e082e2e086d086a
  | 6, 18 => 0x667b7a2e08782e08088f35080835082e35082e2e2eb4085c765a08082e50b326
  | 6, 19 => 0xc357e7272352e32080869852e7d38b708083f08081e69083235b608b5686735
  | 6, 20 => 0x35a7a24d4208082e08200808323e083c74a00808087735488141357f6c08085e
  | 6, 21 => 0x452e088f0874800a082e2e08088a2e4208270826080835080c91350c352e3508
  | 6, 22 => 0x899983509083596357708853b84ba83940808b92eb8082e7e822e0808080808
  | 6, 23 => 0x8d2e9f792e0843862e2e895ebc880808bb1c86359d2e35352e08a92e2e1e0a9a
  | 6, 24 => 0x95a6082e353593482e922e91847c6c08085ba240082ea0908e0838088d13bd08
  | 6, 25 => 0xc0a868708c0083208862e0808ab2e08982e08082e97bf652e9a08a7be92990a
  | 6, 26 => 0x9e080808
  | 7, 0 => 0xa9c345083577c2083545c508c4c3087735452e35087986353bc2c12e0808082e
  | 7, 1 => 0x2ea908c80835b30832087945352e3bc835c6c9c80835793508a93208c72e77c6
  | 7, 2 => 0x2e3bc7cb77c979c435082ec62e86c2082eca35b32e868677863bc2c2452e32a9
  | 7, 3 => 0x322ec4c83b0879083508c632cfa9c1772ececdcd35cc083b0877082e45c4c508
  | 7, 4 => 0x2ec245c82ec1083b2e35c6c8770845c8c65dc1083577c40835c4452e327908c4
  | 7, 5 => 0x8082e32cd3235c83508c62e3208ce793286c286d0353508a908a9862ea92ec6
  | 7, 6 => 0xc8c2323586a92e0808c60808c2083208a9a9d1c1c6c1083586352ec235323535
  | 7, 7 => 0x82e45c408c10808cac8c1792ea932c13208793b08083b86c4c20808083bc8c4
  | 7, 8 => 0xc645c4353b2e08b33b77084586c6c2c4322e3586352ec27745a9c34579c80877
  | 7, 9 => 0x35083508c52e085d7932082ea908085d08c1c72e352e08cac2a9c4c1c108c62e
  | 7, 10 => 0x323b2e3208c92ecbc62e2e3208c4cfa9ce2eca083b353208cd7786082ec44535
  | 7, 11 => 0xc1863b35c808a92e35773b3b45c1a92e2e5dccc7d0087908c4082e35c886cb35
  | 7, 12 => 0x32773545084508a97986c2082ecf357908a97935c6c13586c8c2d00832c6cb08
  | 7, 13 => 0x835a9322e3bc808c63208ce32c6c6cc323277080808453208083508c1080877
  | 7, 14 => 0x8083bc208d12e2ec4c82e3b2e2e2e79d14532323545c835c1088608c27779c4
  | 7, 15 => 0x2e0879c12ec82e32
  | 8, 0 => 0x3232323232323232323232323232
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_57 roots_57 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z5_272 : ∀ i, 272 ≤ i → i < 281 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 281 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1267 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1267 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264)))))))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 552 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 38 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 38 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (8574979034839054848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126197__k10_aux

theorem PEqualNP.Outside.V_meta_126197__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574979034839054848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574979034839054848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126197__k10_aux.upper, PEqualNP.Outside.V_meta_126197__k10_aux.lower⟩
