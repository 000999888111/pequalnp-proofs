import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125969__k10_aux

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
def goal_31 : Nat := 0x80b380ff80b380ff80b380ff80b380ff80b380ff80b380ff80b380ff80b380ff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x13001380ff80ff0013001380ff80ff0013001380ff80ff0013001380ff80ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x13131313b3b3ffff13131313b3b3ffff13131313b3b3ffff13131313b3b3ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x13001380b380ff0013001380b380ff0013001380b380ff0013001380b380ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (18, 2), (11, 3), (19, 3), (12, 4), (13, 5), (14, 6), (22, 6), (11, 15), (13, 15), (14, 15), (18, 16), (24, 16), (19, 17), (25, 17), (19, 23), (22, 20), (28, 20), (29, 21), (22, 23), (27, 31), (29, 31), (30, 31)]
def r1sG : List Nat := [8, 9, 10, 18, 11, 19, 12, 13, 14, 22, 11, 13, 14, 18, 24, 19, 25, 19, 22, 28, 29, 22, 27, 29, 30]
def r2sG : List Nat := [0, 1, 2, 2, 3, 3, 4, 5, 6, 6, 15, 15, 15, 16, 16, 17, 17, 23, 20, 20, 21, 23, 31, 31, 31]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x82764723
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0aaaaaaaaffff0000ff00ff00cccccccca0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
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
  | 0, 0 => 0x3783780d38cb2fff114765775ecd6e78900880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fc3f81f39cb2fff0007007003c43e79f21c80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (34, 2), (11, 3), (35, 3), (12, 4), (13, 5), (37, 5), (14, 6), (38, 6), (39, 7), (11, 15), (13, 15), (14, 15), (47, 15), (34, 32), (40, 32), (35, 33), (37, 33), (41, 33), (37, 36), (38, 36), (44, 36)]
def r1sG : List Nat := [8, 9, 10, 34, 11, 35, 12, 13, 37, 14, 38, 39, 11, 13, 14, 47, 34, 40, 35, 37, 41, 37, 38, 44]
def r2sG : List Nat := [0, 1, 2, 2, 3, 3, 4, 5, 5, 6, 6, 7, 15, 15, 15, 15, 32, 32, 33, 33, 33, 36, 36, 36]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 5
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2c071b57566661b70deb0c0328dda361347a0ee
  | 5, 0 => 0xddfd62dfd975ad84d2c071b57bde9db23b576e790feec94e058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00000000ffffcccc0000cccc5f5f00005f5fffff00000000ff000000ff00a0a00000a0a0333300003333
  | 0, 1 => 0xaaaa0000aaaaf0f00000f0f0555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3251435174251643254432104
  | 5, 0, 0 => 0x395a75295a65032514329a053295a5329515329585
  | 6, 0, 0 => 0x3295a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6d0d280072d745de3cd7567fff8d2892f2d728a980ba21c3
  | 0, 1 => 0x3cb9b2e8efc0c3464d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0fff00ffff00fe3cff067fff000000f00000f980ff01c3
  | 0, 1 => 0x1cf9b2e0ffc0e3064d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(18, 2), (34, 2), (19, 3), (35, 3), (37, 5), (22, 6), (38, 6), (39, 7), (18, 16), (19, 17), (19, 23), (22, 20), (53, 21), (22, 23), (55, 23), (34, 32), (35, 33), (37, 33), (37, 36), (38, 36), (50, 48), (51, 49), (53, 49), (53, 52), (54, 52)]
def r1sG : List Nat := [18, 34, 19, 35, 37, 22, 38, 39, 18, 19, 19, 22, 53, 22, 55, 34, 35, 37, 37, 38, 50, 51, 53, 53, 54]
def r2sG : List Nat := [2, 2, 3, 3, 5, 6, 6, 7, 16, 17, 23, 20, 21, 23, 23, 32, 33, 33, 36, 36, 48, 49, 49, 52, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x504fbfc3
  | 4, 0 => 0xfe73ccd7fa0ec2bfe84e454ad9157105d26bb8da7c9eb1d47993f4da4f95ca994034567a1141f46f
  | 5, 0 => 0xa5e2e6eb7c9eb1d47af1d1cd78d9ffb027b801ee236d2b7b2352f7d611927a610259a61c
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff0000ec00ec00ec00ecff000000ff0000cc00cc00cc00cc5f005f005f005fff00ff00000000cc00cc00cc0000a000a000a000a0
  | 0, 1 => 0xf000f000f000f00000000ff00ff0000ff000000ff33003300330033cc000000cc0000ff00a000ff00a0f000f000f000f0aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x540e4240d4250c424b042a4042540429184724042560425434
  | 5, 0, 0 => 0x2594850254042548057294855948e52548f52948d52598c5294b85
  | 6, 0, 0 => 0x259485
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffe0fe4b39efef9cd7b7fff436a73dfdec65090
  | 0, 1 => 0x18c387800bc941f01b4c61010983792fd9fed79cf1e0e7569c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff80001d3ffe0fe000064efffc5b7ffe000000c800007490
  | 0, 1 => 0x39c187801fffc1f01ffff9b100032007c1fe4318f9e063769c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (18, 2), (34, 2), (11, 3), (19, 3), (35, 3), (12, 4), (13, 5), (37, 5), (14, 6), (22, 6), (38, 6), (39, 7), (11, 15), (13, 15), (14, 15), (47, 15), (18, 16), (24, 16), (19, 17), (25, 17), (19, 23), (22, 20), (28, 20), (29, 21), (53, 21), (22, 23), (55, 23), (27, 31), (29, 31), (30, 31), (63, 31), (34, 32), (40, 32), (35, 33), (37, 33), (41, 33), (37, 36), (38, 36), (44, 36), (50, 48), (56, 48), (51, 49), (53, 49), (57, 49), (53, 52), (54, 52), (60, 52)]
def r1sG : List Nat := [8, 9, 10, 18, 34, 11, 19, 35, 12, 13, 37, 14, 22, 38, 39, 11, 13, 14, 47, 18, 24, 19, 25, 19, 22, 28, 29, 53, 22, 55, 27, 29, 30, 63, 34, 40, 35, 37, 41, 37, 38, 44, 50, 56, 51, 53, 57, 53, 54, 60]
def r2sG : List Nat := [0, 1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 6, 6, 6, 7, 15, 15, 15, 15, 16, 16, 17, 17, 23, 20, 20, 21, 21, 23, 23, 31, 31, 31, 31, 32, 32, 33, 33, 33, 36, 36, 36, 48, 48, 49, 49, 49, 52, 52, 52]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [69540872454144]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 5
  | 4 => 132
  | 5 => 704
  | 6 => 969
  | 7 => 396
  | 8 => 29
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xffe6bad2bd571b756f56b9f433cbc0710bb59c62
  | 4, 0 => 0x777bb18076dc62e276caaa5d72ee78dd72780a4d705dadc26fe1a6a26f304c346c65c09a6701a0b065975ec66524f2dd648ecc326468fe9c6375977763107a8a60b89cc05f34bff85dd399885c678bf659e41dad57f72dd95323fa804c7cc57f49b7eac84310eabd42cc45b43d00e5eb3cbdf11f3c2ade393ae5051e3a392d3738675bf137fe358636293ea3349de96633033c0732f91daf32e1808a30995a8430690ab12e778a9d270aa94525aa4aae2494cd40233199612070633d1f62dd211eac3a591bd814df1ba88aa6182e588c14726b2b144beef813e1b3d2114ae1f30d4f87ad065c6c4a0539b13e03ffd0dd02b686130285cbfa0258ef5a004bcba4
  | 4, 1 => 0xfc9af5dbfb5ed966fa71468ef2653a96ea44af45ea19d54ae925f4c0e73cfa60e2ebec6fe25d6eafe1436667defa18f6dddd35ecd9512304d52638d3d3cad98bd3aae6a1d2d1c0abcd9de555cb52d696c8eefe31c6a9724ec5508081c2f16a7bc1b5c1fec1335c78bce9d275b97d08cdb91365f9b785b28bb6464a9cb5279017b350e507aeed87c6ae5f0a06ada9c461aadac78ba9f51419a85948cea353dab7a32eb0dda2bb4eb8a1d7988b9f5982c29d62297e9cd2e3519beba5c09be1e8999af2d79b9995c36f9776733d9568be3495339d529445f98391205d1190a14a528e6119e98bb728948709001f863aab678589894b857ea42480bcc24877a1705c
  | 4, 2 => 0xffe612cbfe7c63fefe405967fe12a99b
  | 5, 0 => 0x15ebc9e9157451d6154e53f31531d1ad14eb761814a2a9c4149d7e47149d015f14709c26143a45a413f5e31f137e84751320d34112cb17dc12b2c35012977eb91251d5c110d6869110a8ec950f444cab0f0cdcc00ed7493e0e678e6c0e1a648b0d3ac92c0ca3b5de0ba3628f0b27875e0aafa9f00aacb05c0a38c9d709f59a7209bd39e509845c6b08d49ba408d301fd08b890d808b22d9a08aaceeb07eca57207e7751e0795b139078da05a076b73e80763601806e7de10067fa9eb0569bf760561815605090c63046d29db0466a96e0407ac8903b086d803752e2b0357fd43019db457019d4d8100ebcf6d00b50c4400aea90600a293a0007b2259003504b5
  | 5, 1 => 0x256fc2bd2540cd17251033f924ef55c4248e683e23b7568d2391639f23874d05236ba38d232bfaef22eddb9522db751e228e2395225e7237223b2dcf22346ee921ff0e7c217b7a91212e93832103137220d9c1f420abb5e82072e93c20332ae21f8c49a01f1410e41ec729031eac3a591e81715f1df825781deaa3ff1db322621c587e331c56f54c1c30c5581c2975b61c0f26d61bf4ae0c1bc3f3f31b8ddf0b1b83c8711b7c0af51b12dad61a46687a1a1faf291a1f4b421a077bf219f0bca419bbd43a1989f39d19243ac418b4df50188dc02f186f64a818098c0c17f8f66717c3df86172cd04e171d4e5016dacdd216ce2229162ef5eb162eaa2915f851f2
  | 5, 2 => 0x3a79771b3a66d7803a57df7b39f8910439d2e81b399f4c8f386b8e8438675bf1385d6c3a383c92f73792dc86376e43fa35c84d893524cfd534bfb6da34ac353234a4323534730dd433581ed53350b97133033c073295725132545ae731f50c70311929063101038e30cb2ec23049bbbc30090d572eaf47212e72ac412e552a712e43f7c12df5673c2def6f3b2dd8055c2db093242da783012d8a086c2d863f1c2d1fdbcb2cf2da582ced76dd2cba04a02c864f432c8639742bf88d5b2b8c47ec2b33711b2aef45dc2a8909ec2a72af622a6892c22a27e8332905d99c2858306a27a6fca82703004b26e6ae9126d7ad98269c1d472667335c2651a5dd25d5e1ae
  | 5, 3 => 0x51249e0250f3391e505906825009004e4f7dcf934ec1e6aa4def214d4da3be154d97b51a4d729ca34d3d61e94cc142354c92e8564c869f174c3745a84c0f7c7f4b3e8abc4ad44a9e4a4774b84a19f36a49f6b69b49a70430495aae474953012c48c69595488678694829eaec47e9029847e8f13347b5b29647a3d0e4479326f4475aebe046f5389446e928f546120b7245c847da457a831344e0455e44cedc7e44a4215a441747d14400b2be43c591f34357e4f1430bfe3d430b4169428fcf1442800fc8427cfbaf421ee94c41cbefb941b7dcea40ec40a140ae874a409518393f9d8be73f94c2c23f6cab2f3f67932f3ee872a73d3683273c9b4c793b65281f
  | 5, 4 => 0x64dc3a4d64a256856499f620634f29b762f612c162832dad627110ea620bf2da61ff618b61f76ab561edd3e46184a3c5617582d060d63455606ac4ac5fee897b5f6ac3515f3197515ed1f34a5e900cd25e8c8e4c5e7705d95e264cdc5e00db845d85984d5d30239f5cafc0a05c7867595c1c1d215bd28c225abc4f715a7991815a232f9e59df37c559bdd4f3598dbf87593423c258d0eb8c589fe322582885dc5794a1e75781542756c56b3e56b91dd3568c883e55fc191855cf748d5584b512556faa0d54a31af85491c4435421f4e15413011353c0e56553973631537b9bf8533e5d5a5312758d52eb240852de137352b81c8851f38b6651a583ea516aa2d2
  | 5, 5 => 0x7c675a8e7c5c1edf7c2c32827ba8f57c7b3fc55d79b42e5179334c577903e21177ff176777e16e74779455d776dc62e2769d99c1768e33bd763ab8d1761e870275c3def575a5b3ef758bf8957557ac87752d6d137507693e747785dc736b0fd8729771f57294582972735f8172336fd371e1223171d6ef84713c75bf7099b1226fbed65c6f304c346f2991246f05833a6ee5ca546e96357f6e37343d6e292e736da4ab686d90ef4f6d827b2e6d7627c26d580ef06cc9a9516bf0c16f6bd1c71b6b52ae4b6b25c46a6abea3156a9f1f226a6a84346a2fa90069e2fbf769c678e169705aa96938f12b68e52c2a68bd13336845dd8c67aa42e5671049ef65975ec6
  | 5, 6 => 0x99faea419989c322970b6887970151ed95f47b2e958216549558fd15951158f29493863293ecee2492d057f391130ce090b9d979901a8adb8f8967838ed4edb48e1855028d2631708c8f4ea58c7c9bda8ba492b28b631f878adbf1568a73cbb88a54d2ba89cdd93689a0bf758996f09888c32b7288a000c9886e742d87930a6c877a00a187445f7886ad2ee0867045bb86562b998648f9fa862a39d88624cc79861fb2138598013884f19dc78493a92a848deda784508b798265f60e82497372818ff52281647a5f814a84da8104c83680fca3a080f8a57180bfa6de806190b48059d6017fb4a1997fb194b67f5060197f04b4887ed586bf7e5c17377d678e7d
  | 5, 7 => 0xb0a8c054b030fa69b02a972bafab92c2af5f5396af141eadaec4cdd4ae8fba96ae71c54bae5f0a06add45e2aadd1e463ada80fbcad7295ecad409d79acd9eae7ac8b798bac6bb316ac51c9a0abb414ceab5a241caaed97bcaa5e850aa9f23941a9d54f6ba966ad2ba9561130a919b7dca8b8d958a8a7b11da8056602a70566fda676b7bca66ccf58a6596963a631d47ca5fdf115a42eed50a3075ddca27e4d0aa1cf2f59a1a8f74ba127d42aa102eb5ca0708bfda06cdf40a0141fb69f28d7fd9f076a3a9ee4b4c89ed905719ec452799e6775149e0bad119dae07689d87acf59d0eb8ca9caf2d2f9c369ad59b53af009b09d31c9ab117729a86ada69a7ac876
  | 5, 8 => 0xc832e5d4c7f6de58c79d31ffc744154fc6e7ec5ac63c5cdec5f07e89c5a8df29c5a12c92c3ef21b3c3dcd158c38bbcf5c387cc2cc35a729cc332d807c320d43ec31132c8c1ec93dbc1535d07c0fca8e8c0c17cb8c02397a7bfecf614bfbb2ef0bfa636fcbf7761b3be533763bdffd9fabdf1b5dbbdd0a6b8bdada8e6bd9a00a9bd148122bcc1da47bc9202b0bc027a1dbaf8a759baa37583ba756a53ba29dc3dba289e81ba0c3a34b8e3f995b824242db7cc0be0b78167a3b6ade34bb6a02709b6464a9cb63a6d14b5201092b50c591db48b38a4b41f09f5b35da8b0b2f522c5b271e5bfb26d80d6b208b5a0b205f352b16f5a49b1334cc6b108c5c7b0b49b36
  | 5, 9 => 0xe22d262ae1a67465e170fa95e03be0fbe028d83edf695e1ade1f0638dd27f36add2259a6dd2002a0dbbacb91daf7dd93d9ee9d87d9512304d9473d4dd8f676e8d894c265d81e28d5d81c5b6dd73b03fbd71e62efd6e6e531d638d27dd627fa6ed611fb59d585f7c2d5015005d46b43e9d45e971bd403a99fd3e3c019d20a11bad16a1c06d160249cd0c5a8a5d0c3da84d068a956d06844c5cf5c66fdcebe4e77ce5a3782ce39a24ccce82c4ecce37b8fccd5076eccba3710cc8f0d00cbf9ff18cbf2a647cbdafe84cb5f190ecb508843cb1246f2cb09cd30caffb696cafb590fca3f7026ca141650c9ec1c01c988276ac9692849c86c3b9cc83ecbb1c8373744
  | 5, 10 => 0xff0750acfed4222afeb96aebfe3dd4cffe16deb9fd1fac3afc3d305afb8b6aa4fb2c1c2dfb270541fa465579fa459318f9efa7dbf9dbaeb2f88e6a7ff82009a7f6dd7b3ef522438df51c27a6f463dd41f4431fa0f3e71488f3a9bf1ff28f4afdf1d6c210eface9d8ef88b59aef4d743eef197a0ceee4edd3eedbd7f4ee8b1173ee459f35ee301749ee266581ed448782ed445168ecaf1343ec748493ec4bcef3ec0fe8a4eb24b93ceabfe8bceaadd5b0ea465d2eea44af45e9f9c0cfe9b4bdb9e92234e4e8dfbaa6e879fcefe827c856e6a34de6e666e453e5973330e4c4eec8e4bad82ee4a6f1f0e490fe8fe470ffffe44c27f3e3c626dee3c5ca37e2621a93
  | 6, 0 => 0x9edd585099008e70989d4c5097f42550971028a094233ce094224cc093aa5880913ffd4090697bf08f4d4d408f28bea08eb11d108d301fd089d67a0089a821f088d9dd2082315cc0816162107f0940f0783c72e074bd4aa071ebcc60718dd8b070b6e2706d97359069ae85e06597ad205ff187405f49ab205ed3b3c05a8d0ad05920f8805747ce4053f10b70524aa2c04ab481c0496165b0462e13503fe10b503ce392c0353c8bc02f2e5b202d338cd02d1c31802c32240027b432e01eed61c01ea872101b78ded011256c70105986200ea61a600b2ffb800a68c7e0091daa400412c3d00345b2a002b11d9002afec6001492510012918d0010041b0000dea6
  | 6, 1 => 0x146a442614388e0814295ab413ee0e4913ad102513847d721360b8c4135f68a5132dcfd41319d6ab1317c8ac12b5c5d61251d1ed1227806211fdc6e011f61ac011f1bb451182c6e91115396210fafe6d10d6869110997721108dfb001088a6a4106d9edf104494741039231c101ba33710134a970ff03ee00fed50c30fd3d8060fbf8a010f6794bb0f47b66e0f39231c0eda4ba30eccb7400ebdff260eaf51100e9a082d0e91f98f0e3d32890dc364c40da7daca0da2053a0d8147990d5091710d2439580d1cfedb0ce7e7180bc473aa0bb683bb0b74629b0b6c15940b53cd650b1419d90ae213d90a9cf5a10a8d70a90a5a9dcf0a0d2c480a0aa76c0a077844
  | 6, 2 => 0x21259d1720eaf1c520d3ff2320d3d93220a99be12014b8841fbdd1e41f4b97791f2f9e7c1ed6eec61ec4c6df1ea7e76f1e9fa94f1e76c1d01e07fc231db9cfa71d9cefce1d87017f1d6c3e291ceeaed11cd227741ccc358d1cb356241c9cc1e11c7283ac1c515c761c4478291bef46a61b7f6aea1b7025821b59c8011ae9b1bc1acb91181a83d3b31a6e215019f0bca419ecd0ff19e0bb9919d3ba9919cfe2e019c546781996d3a019887dd61957576218f61e2018917f941820e5d11812af0117b274fd179655f2175f8857175478e91724d19b16debf7d169faaab167b58e8167017b516405c34163ccd4b15f851f2156ea4041563410d1555492d146dd678
  | 6, 3 => 0x2db5c9dd2da92fe12d8f74572d863f1c2d7eac952d6297c82d0c54cc2cf917a52c03c04f2bd5a6b22bc998c72baf016a2b8ffdba2b6cc0692b694f542b5a86c42b4d30492b4ac7fd2a9b23e42a91a8292a8dd8272a27e8332a1cd32229eb894529e7148e29d898ad29b69cf129ac57b02815713727d86ab927bf3490278afd6f276162bb26e3f72d26d7ad9826caaf1426a34426269a77362611c8a32608ac44258befc3251e075824e4cfdf249111762465af5724014d4923e8dbab23c6143323b7568d23a8da9423a5e9042382ef7e234d9b65233afb2c232b4fc622fb2702228e2395224dfe002212c39d21f40ce021f0559321643df9215eb521212acd6b
  | 6, 4 => 0x3b5cfef23b3d36753b05b1ff3ad7d8023a17e9ed39e91bce39a6d15b3997accc39740d1b39311d6238d4e1af384e102a376164aa374dcb1c3738d911370475bc364194093620755f35e4e01735b39da735951d453582312935679daf34c1f06a34715073346c981a344e46473429636f33c91f5733b70ba63379c8d0337044fd335d733b331278fa330d366e32d1f939329818b0322057b632008a2931f89ca731ef0dd931bed67a31be3162318c8f93315af5bb314335f231371e60310c91f9309a0fb530830fe4305acc433018f5cb300c7d012fdbef4d2f6d1de42f64e74f2f3679eb2eb90f682ea6c05d2e92c47c2e72ac412e3e0f752e346ced2def6f3b
  | 6, 5 => 0x4962bd1c494735504909a743485b373547b74cd347b0d43a47a969a6479a797b474c3832472d973446d5cc5c46c4671546a386bf46419bd845f82c9945eb319d45d2b56045c5d11345c4616d459483674573e363450622cc44e3171544a13ff044797a6644753e7a447199144400b2be43c3575843b0d75b43a5743a431434b1428f67d441d93827416c9d0640ea21b540d12eb84081161a3fda45403f6cab2f3f0375323eeab1903eadeab63ea34f7a3e53be0a3e51fe3b3e12c7723e063cb23da2639c3d55d82a3d3317003d2c4ded3cfc0e3e3cc5e1b93cc574fe3c9b4c793c71c0f03c2c038e3c199d173bcc4b8e3b7d4d643b7ce9693b7955c83b7773aa
  | 6, 6 => 0x55e15681557b178754ce893354c4c6c954a35018543d64e353b9ba0953b79f145382f4c9537b9bf853762d405350d2fe5336b8fd5311101452e450ce5282840152065b9751bd170951a583ea517e746b517abaf05137119350fcb6f250c6ac74506ed50b505226d05051ca7b5002eb154ff85d774f5a6fd74f0675824ec6057e4e6a9c174e6444ef4e62f7ce4e6012bf4e5cf9264e27cff54de485074dd216cc4d8440ef4d722d3e4d4a98574d2584044d0c06544d09a7604d02d0744ce69ba94cc142354cad02654c5dcf794c4164004c272b804be784514bd39a4a4bb0d9a64b7565ca4b3334694b071dc34ad4adef4a9c955e4a1b9b1e4a0d8070496a77fe
  | 6, 7 => 0x647cb2b56412729763dad59c635783f262ef45bf62e52c2962b810eb62b5130262a766fb6296635e6280d01862563a9961bc395e61b265a161999421615a986c6141625c61272a916127192c60aaaf326085cea6605adc25601d40715fee897b5fc3552a5fafa1015fa073fa5f71edf25f67b3fd5f4b94f25f4a5e6d5f16df6a5f066fd35ed1f34a5e48be9c5dd275755da62f275d45979a5d03b9ec5cea777a5ce062e55bf2b7455bbb23a85a85e43759b305e0593a9627592a4abf58dbb3e058d886be58bcfd2358aad32858a5d32858a5bb2858a0e856589fe32258917a76579cef665749be4457435b0657395fd5571c88625675670f5664901055f88ebf
  | 6, 8 => 0x74391d8f7392f558736e2778736157977344af817312884472ebd0e8725b04ba72336fd37222910b72187a7171f7fddf71deedd171a0c845715db15b71317ba970e6ad3670c59c557099b1227086eda0706fc19e701fb1a8700393376fbb61236f2dc9df6f27411a6f1dc43a6f0416a86eadd2066e96357f6e6b6c856e02eec26de80b696dcfec3c6d51290c6d44b0426c1c3b6c6c195fe56b2a73546b02da656af4ac576a62c5fb6a4ef8b069fdfe6a6910f8fd68f9245d689eda7668000ea36739cf206723bc866715558766e1e60e66d5dd13667b89e2665e12ef65ff6a2e65e88aa565c4c710656bfb3e654da478650af6a264ef0a7e64d0c16364a43ca3
  | 6, 9 => 0x8346a9f5832123f082f3bceb82be82ec82771924823e560d8223542381d04d8b8184058580e86ade80e4c2af80d7cbd1807c34a2804e71e880345c62801304837f7faf457efbcd847ed586bf7ec6183a7ea5e8797e0af09a7daf43527d73adbe7d68dca77d4b8dba7c8d51b07c3ddded7c3bf1b07c355bb07c3295c07c2c32827c1643d77b54b5b97b3d89847b39a18e7b3592ae7b3134157acc2fde7aa1eb687a14ed467a145c4e79e9b44779a44cd97976ef167958c7b07953c79d7906b68a79044e3e78db863e78a8eb4a787346327817a3a777c1bc0177560e98773f037d772e43e0772d50a876ef3313764d3db5758c4baf7558d0e87557ac877445fd0e
  | 6, 10 => 0x94b64bff94aff83a94330ef993ecee2493c9deda93336f8e931a22979309a0c392f2564a923300a791e3824791c2bf70917cdd99910e291b91085e7690d19ad7906b87f1901a8adb901545948fdbc1ba8f0206ee8eca208e8db48e2e8d529ee88cb0f9de8c851cd58c50b5c68bd599ee8bc8ed4a8b8cc3588b5be9dd8a7a9db88a6e24ee8a54d2ba8a41daa188fcfe5588a299c2886e742d8855bcaf8843ab33878882198751330d8745b3b18712469e86eeafff86e2d36186a510da868e67f0863a0471862a39d8850fef1484bdfbfd84ad754a8490d6448467423e8463ec6384508b79844d313284075be383db047683ae4b3c838237c8836dd0f9836895c3
  | 6, 11 => 0xad2df6ecaca9c63aab7de108aace9f0eaabd1be4aabce512aa4ba25eaa3717bba9bb98f1a9b12bd2a923f4fda8fc3611a8df9f60a8ca7341a826a19ea769d08ba75c1410a6e8a1eba6e386d1a5f55c36a5f038dea5b04aeda587d459a4a14780a46f285da41a194fa3f6d802a3964630a392fab3a38c982ea339d52aa2dee76ea1cf2f59a109793fa103f2b8a0c6eeada0828771a06cdf409fce969f9f9453929f6861d19f439daf9e7c15d89e0bad119da204879da146189c57cd8e9b7e44299b4077f59b3c76da9a52d0489a3acb99993799ed98f2c99298e9c7a598b5e8a7970b6887970151ed967891449604be9a956a5a7b95455bba95405fe194e71d75
  | 6, 12 => 0xc5d197d7c5c9a184c5159308c487a852c44a79dfc406c3f6c38a70d4c330613ac257dfd5c22752e1c17e84c2c1571cdfc1438dfbc1380841c11dc2fdc0c020cbc0bfbadcc03ca2c3c026ad98bfb4dfb5bf639e8bbee382e0bed01101be93b4f7be857965bdbf3de4bd9b6585bd70a599bd6d1549bcf80b4bbcb906cdbc4585d5bbaffc39bba1c445bb86ec40bb1b1563bb086687ba65fc23ba212a90b9aeb3f6b9ab0739b9899d8ab865a6e7b8172d6ab7d32b61b7a59d0db749d50ab6754715b5e5e606b3d8585bb3c4d59fb304e1f3b23a9c4fb124b886b099ee7cb0499080afcfa6cdaf2f98beaef7524caef11a9dae1351efadd5ff5eadd1e463ad7295ec
  | 6, 13 => 0xdc4f5ac1dc049fe3dbfedfe1da918500d89ea478d878ab36d8770f91d83670c3d81c5b6dd809e552d7bf8d9ad768ec16d766c752d6dd50e0d6d828a2d5f07316d5ce2eafd5b0ffa8d585f7c2d55ce5ddd540a216d4d49d54d47a566fd436cf52d3b3924cd3a21ec8d31a78e2d30cbc67d27d8efbd23de3bbd2367885d222218ed20a11bad1624c26d0b8c8bad0495270cfdf6416cf6ae6fbcec7859ece4e2d32ce4a8116cdf2ef4bcdecee82cc75f62ccc334abecbb00db8cb1fb958cafb590fcad5cd5ccaad8242caa3b957ca7174bfca46edc0ca3f7026c9e6e84dc9214791c85246a6c845cddcc83ecbb1c80875e5c7e50258c7ce7387c7cde28fc78d05fb
  | 6, 14 => 0xfd03f230fcb0d88dfc9bd1ccfc3d305afba0428cfb40d03efaf77125fae167e4facfb439fa03f8e0f9ea4aa3f9d9a0b3f9670037f8fa0855f75d2e31f6b5bc52f65e2a99f5b83848f5ae0ccaf5a21fe2f4f8f38af436058cf2019227f16f0a42f1456c91f10bf010f0987278f093cfd2f0792bf4efa703a7ef76fa76eec6dfedee39e296ed9cbf14ecf8f1beece8b098ecad513fec4e64bfeb5b8ac8eaadd5b0ea830cb6ea03d09ee9b4bdb9e882a736e7fc7670e6f1202ee5f85f09e519267de4b67aa7e45edaefe3d4dcb8e37d981fe2a75042e26fd240e246d14be17cf3aae173ee8be1350651e112c699e0823d48e03be0fbdee70722deccb333dd502244
  | 6, 15 => 0xffe175dfff90047dff7df0b5fe9763cafe55f63efdf90027fdaefc54fd4f0845fd044ed7
  | 7, 0 => 0x1658ec56159b56a615303b88147ef8371435991e141f8fdd140ddc3213ec0a3313b478a2134220d912a155e412895f39121b9e4011f61ac011c9fc591157a490108cbea210739a89106602d2100a04a90feca8e60fb8102d0f741bf20eec34c30ecd7e060eccb7400de1f81f0d31a8270cc27f900c23ba7d0c11c00d0bacb27f0b8bbf6b0b5d6d290aec4ce70ae213d90a5133e10a4a180909dedc1809d73f8709d69a7109c8d28f099993f308b257fc0801277906d9735906c8af81066458cd0626d89105b24c68058c8cb80544cdf60499b2c103ebfda903c134af0396e73d02f5fddb01dd076b01c0cf2f010c7f3d00f26ece00cbc9bb002f4827002afec6
  | 7, 1 => 0x301ce7762f1086872e826b6f2d9b2f782d6782ad2ceb381e2c9d909e2c8c60822c4612372b694f542b4d30492b3beed92ad2a9b42aa950482a9b23e42a53615b292e66d928a5bcb42818739c27ed790927018cbd26e602c326c74c0625b4a13724f1d90e24a17e792481a08223a42b1a22f2b39022af2a8322805bc722662b67225227cd2232fccd21f40ce021d8aa1820bd10b41f97a2cb1eda7fdc1ed037811eb180c41d0c61251c515c761c4478291c1160c61b9b06e31b28af1a1ae554351a507ec01a28899f19e4b47719b15e6819728323196939d2196926bf194d07b418daafeb18bc18ae18b98c2017c5189417c2485d17b274fd17941e3716ed244d
  | 7, 2 => 0x4c10213249d837ae49c137dd496a77fe494aa4fa48bd6fe848a30f4847f7376147c0936847b0d43a477294e6472d973446f3f1d646cd9c5045a5e8304541e84844aae862448b58424488eff643cfd02243c3575842ea7fa9417604ab40c92568409f8ab43fe16c1f3eca17bc3e51fe3b3e22f7d83da2639c3cc117773ca49d893c9b4c793c5cd0913be83f2a3bcc4b8e3b8c25f93b8834553a9cdd1a3a43de833a2919be39a4d20d38db834b38d4e1af3889bf72386dc675376a4f69370475bc36f7f7a036aa6622360a5d86358f846f3582615734f2dc2534bd92e333ac4949332ee49d32c6a5cf31c32ec3315f0dca3150d6fa310c91f930d47deb3092a0e2
  | 7, 3 => 0x7530df3e73ba132f7278be2072141cea71cfa26f71bc7d32705ab05b6fb38f086f36b6b86e0cb12c6d7b8cdc6cc11cc26cb455396bbf6b7e6afb3f026a75398c6a04d46d68f8c50e68866d4567d35725679e3ab8679b211f6722ad0067103ec565fc46bb6525ac4a644d152063dabd5763d8096f62ba882062a89ff760c081b7608a602b6013f4555fecffb25f67b3fd5ed2ab605dc45ac75db7a25f5d017f515b1760205a0f56b158bcfd23574464ab56713ef9563a363755d97472555e780a552c15ca54eaa83e54bb116252b2351451646639509f8ca3505226d050429db54f85907a4f2308104f1c75a54ef1c5a04e14e5134cae6cf64c8d80f44c50a0f3
  | 7, 4 => 0xa392fab3a2deec37a109793fa0506e97a039bc459fe338d39f439daf9e0bad119deb9d439dc0a26d9b0e75849ac920f599ba5c9b9972845b98a6ec689839f57d97e4107296fcf46696a554ae956a5a7b95546bd09492ddb29477c9879437159c9353153f9291ef969244de83924276379219ae3790943691906c6bd9902d5b0c8f8b65ae8ed4acb68e96f8e18e95d4808d8425078d6f44c18cac4f718c97eb368c29f8e18b992cb38b3625d88b1d15ca8ae51e37895dd9a187a35f9c872633628682d83b851f22be84508b79824f20f680803b458077f7197f2d59fd7bd48b577a98c0657a14ed4679e8d72b79d37fba78ba6f2e78101b43770282c0764d3db5
  | 7, 5 => 0xe78c552be72b167be37d981fe25f6f8ae1f09bdde183f5d5e17cf3aae0cb2df4dd88a1d8dd44ebefdcd821e8dae1e332dabcacbbda76303ada5beaf6d80e38fad6fd65ddd6363344d5f72ec6d4d49d54d4593d5cd35f5289d31a78e2d2c7c583d176183bd111535acb78c448ca86cefdca62e07fc9d81675c90dcec6c83ecbb1c8357a45c75b6fd1c6b0bde5c66c1ee5c5ca4838c40cc707c3753fb4c2621cf6c09a3c09c026c9e4bf2e60d7bdb86e86ba47a138b9653685b90cbe98b8db3bf4b749d50ab5e0fc76b275c1e6b03f79e6aef7524cadf473f8ad7136f2ab7128a0aabb0592aa46866fa9bb98f1a9536d8da8fc3611a690c6e1a5ef21d7a3ac4ce7
  | 7, 6 => 0xfdf4a2a0fbadfa39fab21684f1dccc71ef2e9b0fee9b0dd6ee12c54dece046c1ec58a0dbec4ae460eb7c0bb4e9877a69
  | 8, 0 => 0xf61649e1ee12c54deab44034bc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959437159c9311a7b38f8b65ae69904ec962a89ff75d017f5155d97472505226d04e31041e46d95771448b58423ef2c9303e51fe3b3ddfa6723ba45360358f846f2b694f54242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000cccccccc00000000ffccff00ffccff00ecececec000000008080808080808080ffffffff00000000ffccffccffccff00a0a0a0a080808080
  | 0, 1 => 0xaaaaaaaa00000000ffccffccccccccccffccffccffccff80ccccccccccccccccffccffccff00ff00cccccc00cccccc00a0a0a0a0a0a0a0a0cccccccc80808080
  | 0, 2 => 0xaaaaaaaa88888888f0f0f0f0f0f0f0f0eeeeeeee000000008888888888888888ffffffff5f5f00003333333333333333ff00ff00ff00ff00cccccccccccccc00
  | 0, 3 => 0xffecff00ffccff00ffccffccffccffcc333333ff333333fff0e0f0a0a0a0a0a0cccccccccc00cc00ffffffffccccccccffccff80ffccff805f5f5f5f5f5f5f5f
  | 0, 4 => 0xcccccccccccc0000a0a0a0a0a0a08080ffffffffcccc8080ffecffa0ffecffa0a080a000a080a000ececececa0a0a0a0cccc8080cccc8080ececececececa0a0
  | 0, 5 => 0x9393939393939393003300ff003300ff33333333333333ffcccccccccccc8080ffffffff5f5f5f00ff00ff00ffccff0000000000ffffffff0033007f0033007f
  | 0, 6 => 0xffffffff005f0000ffffffffa0a0a0a0cccc0000cccc0000ffffffffffccff00ffccff0000000000cccccccccccccc8000ff00ff00ff00ffffff0000ffff0000
  | 0, 7 => 0xececa0a0ececa0a000000000a0a0ffffa0a0a0eca0a0a0ecececececcccccccca0a0a0a0a0a00000ffff0000cccc0000a0a0a0a0a080a000ffccffc0ffccff00
  | 0, 8 => 0xcccccccc88888888ecececececec0000e0e0e0e0a0a0a0a0ffffff00cccccc00ffffff00ffffff006c6c6c6c6c6c6c6ca0a0a0a0a0a0a0ffffecffa0a0a0a0a0
  | 0, 9 => 0x5f5f5f5f5f5f5f00ececececececececffffffff4c4c0000ff4cff00ff4cff00ffffa0a0cccc80800033003300330033f0f0f0f000000000a0a0a0a05f5f5f5f
  | 0, 10 => 0xcccccc80cccccc80a0a0a0a0a0a0a000ffffffff5f5f5f5f5f5f5f5f5f5f0000ffccff80ffccff0000330033003300ffcccccccc33333333ecec0000ecec0000
  | 0, 11 => 0xffffccccffffcc00aaaaaaaaaaaaaaaaffecffeca0a0a0a0ffffa0a0000000003333333333337f7fffffffffcccccc00ffffecec00000000ffecffa0ffccff00
  | 0, 12 => 0xf0c0f000f0c0f0004c4c00004c4c0000ffff5f5fffff0000ffa0ffa0ff80ff80fcfc0000fcfc00007f7f00007f7f0000ffffffffffff0000ffff3333ffff3333
  | 0, 13 => 0xffa0ffa0ff00ff00ffffffffffffff00ffeeff00ffeeff00ffffffff11111111cccc8888cccc0000cccccccccccc8888b3b3b3b333333333fffcfff0fffcfff0
  | 0, 14 => 0x3030303fffffffffafafafafafafafafcfcfcfc00000000eeeeeeeeaaaaaaaaffffffffffffffa0c3c3c3c3c3c3c3c3ff80ff80ff80ff80575757575f5f5f5f
  | 0, 15 => 0xffecffecff00ff00ffa0ffa000000000ffffffccffff0000f0f0f0f0c0c0c0c0ffffa0a0ffffa0a0a0a0a000a0a0a0000000000000ff0000ffffb3b3ffffb3b3
  | 1, 0 => 0xffffffffffffffffa0a0a0a0ececa0a0ececffffa0a0ffffa0005a5a5a5a5a5a5a5affffccccffff00000000ffff0000ffff5f5f00005f5f0000
  | 1, 1 => 0xffffffa0ffffff0000005f5f00005f5fffffaaaaffffa0a0000000ff000000ffffffff33ffffff33ff80ff80ff00ff00ffff8080ffff8080ffffffffcccc0000
  | 1, 2 => 0xffff1313ffff1313000000000000ccccffcca080ffcca080ffffaaaaffff000000000000ffffa0a0ffffffff808080805555555555555555ffff0000ffffa0a0
  | 1, 3 => 0xeeeeaaaacccc0000a0a0a0a0ffffa0a0ffecffecccccccccf0e0f0a0f0e0f0a013131313ffffffff00000000ffff00000f0f0f0f0f0f0f0fa8a8a8a8a0a0a0a0
  | 1, 4 => 0xeeee0000eeeecc4ccc4ccc4ccc4cffffffa0ffffffa0ffffffaaffff0000c0c0c0c0c0c0c0c0ff88ff88ff88ff88ff00ff00ffffff00ccccccccccccc0c0
  | 1, 5 => 0xffffff80ffffff80b3b3b3b3b3b3b3b3202020202020202033337f7f33337f7fffff2020ffff20200000cccc0000ccccffa0ffa0ffa0ffa0a0a0a0a0a000a000
  | 1, 6 => 0xff00ff5fff00ff5fffff2222ffff2222eeeeeeeeeeeeeeeeaa88aa00aa88aa005050505050505050ffffffffffcc0000ffffffffffffccccffffffffff00ff00
  | 1, 7 => 0xa0a0a0ffa0a0a0fff0f0f0f00f0f0f0fecec0000cccc0000ffec0000ffec0000afafafafafafafafeeee0000eeee0000dfdfdfdf5f5f5f5fffff00005f5f0000
  | 1, 8 => 0xffffffff000000ffffff1111ffff1111f0f0f0f0f0f0f000cccc8080cccc0000aaaaaaaaaaaa8888eeee0000cccc0000ffffe0e0ffffa0a0fffffff0ffffff00
  | 1, 9 => 0xdfdf0000dfdf0000ff00ff00ff00ffffffffff0000000000ffc0ffc0ff00ff00fffffffff0f0f0f05f5f5f5f7f7f7f7f000033330000ffffffffaaaaffffaa00
  | 1, 10 => 0xfcfcfcfcfcfcfcfc00000f0f0000ffffa5a5a5a5a5a5a5a5aaaaaaaaaa88aa00a0a0a0a0b3b3b3b3fffffafaffff0000fffffffffcfc000013135f5f13135f5f
  | 1, 11 => 0xff5f0000ff5f0000333333333333fffffffff0f0ffff0000fcfcfcfcfcfc0000ffffffccffffffccffffaaaa00000000fffcfff0f0f0f0f0ffffececffff0000
  | 1, 12 => 0x5f5f0000ffffffffccccffffcccc0000ecec0000ecec00004c4c00004c4cffffffff0f0f0f0ffafafafa00000000ffffffffffff3333dddd0000dddd0000
  | 1, 13 => 0xffecff00ffecff00ffffa0a0ffff808000000000cccc0000ffffececffffa0a0ffffffffffff80801313131333333333ffffffffecec0000fff0fff000000000
  | 1, 14 => 0xffffcc80ffffcc80ff00ffccff00ffcc0000005f0000005f00000000ffffff00eeeeeeeeeeee00001313131313131313ffffa0a0ffff000000000000fcfcfcfc
  | 1, 15 => 0xdfdfdfdfdfdfdfdf4c4c4c4c4c4c4c4cffff3333ffff0000000000005f5f0000a080a080a080a080aaaaaaaaaaaa0000ffffff00ffccff00eeeeee00eeeeee00
  | 2, 0 => 0xaaaaaaaae0e0e0e0e0e0e0e0ffff0f0fffff0000aaaaaaaaa0a0a0a0fffffcfc00000000a0a08080a0a08080ffccffcc00000000eeeea0a0eeeea0a0
  | 2, 1 => 0xffffeeeeffff0000ffffffff13131313ecececa0ecececa07f7f7f7f7f7f7f7f5f5f5f005f5f5f00a0a0a0a0a0a0ffffffff0000ffff3333ffff8080ffff0000
  | 2, 2 => 0xff5fff00ff5fff00fffcfffc00000000ffcc0000ffcc0000ffff3030ffff3030000000005f5f5f5f00000000000000ff005f0000005f0000fefe0000fefe0000
  | 2, 3 => 0xffffffccffffff00ffee0000ffee0000ffff0000fcfc0000f5f5f5f5f5f5f5f5ffffc0c0ffff000000007f7f00007f7f000000cc000000cc00000000ecececec
  | 2, 4 => 0xffffccccffff80800000000000005f5fffffececffffececffaaffaaffaaffaa5f5f5f5f4c4c4c4cffecffec00000000ffffffff0000cccc7f007f007f007f00
  | 2, 5 => 0x3333ffffffff0000ecec0000ffffffffececa0a0fefefefe00000000ffffffff00005f5f131313135f5f5f5fffccffccff80ff80aaa0aaa0aaa0aaa0
  | 2, 6 => 0x33003300ff00ffffffa080ffffa080ffffcccc00000000ffccffccffcc0000a0a0a0a0a080a080a0a0a0a0b0b0b0b03c3c3c3c3c3c3c3cffecffecffecffec
  | 2, 7 => 0xececa0a0cccc00000000000033333333ffffffff3333333333333333000000005f5f5f5f00000000007f007f007f007fffffffa0ffff0000cc80cc80cc80cc80
  | 2, 8 => 0xececec00ececec00ffff0000ffcc0000ffffa0a0ececa0a00000ffff0000cccc0000ffcc0000ffccffeca0a0ffeca0a0005f005f00ff00ff00000000a0a0a0a0
  | 2, 9 => 0xfffffafafffffafa88888888000000003030303030303030fffff0f0fffff0f0f0f0a0a0f0f0a0a0cc88cc88cc88cc880000000000ff00ffffff0033ffff0033
  | 2, 10 => 0xaaaaafafaaaaafafa8a8a8a8a8a8a8a8f0f0f0f0f0c0f0c0a2a2a2a2a2a2a2a2ffffc0c0ffffc0c0ffffffffaaaaaaaafcfcfc00fcfcfc00aaa8aaa8aaa8aaa8
  | 2, 11 => 0xf0f0f000f0f0f000ffffffff88888888aaaaa0a0aaaaa0a0fffff0f0ffffa0a0aaaaaaaaafafafaff0f0f0a0f0f0f0a0ffffffaaffffffaafffff0f000000000
  | 2, 12 => 0x77777777777777770a0a0a0a0a0a0a0a1f1f1f1f1f1f1f1fffeeffaaffeeffaaf0f0f0f0a0a0a0a0cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0cfff0fff0fff0fff0
  | 2, 13 => 0xb0b0b0b0b0b0b0b0ffffffffececececfcfcfcfcf0f0f0f03f3f3f3f3f3f3f3f00000f0f00000f0fffffffff555555555555555500000000afafafafaaaaaaaa
  | 2, 14 => 0xffffffffc0c0c0c0f0a0f0a0f0a0f0a05555555577777777f8f8f8f8f8f8f8f8005f005f005f005ff0f0f0f0f0a0f0a0f3f3f3f3f3f3f3f30f0f0f0f00000000
  | 2, 15 => 0xffffaaaaffffaaaa555555555f5f5f5fababababababababffffffffffffaaaadddddddd5555555500000000ccccccccffaaffaa00000000ffeeffeeffeeffee
  | 3, 0 => 0xf0f5f0f5f0f5f0f5aaaaaaaaaaaaa0a0ffffffffeeeeeeeeffff5f5fffff5f5fff33ff33ff33ff33aaaaa8a8aaaaa8a8fffafffafffafffa000f000f000f000f
  | 3, 1 => 0xaeaeaeaeaeaeaeaeffaaffaaff00ff000000333300003333f0f0f0f0f3f3f3f3ffff5555ffff5555aaaaaaaaaaaaaa00aa88aa88aa88aa8800000000f0f0f0f0
  | 3, 2 => 0xfffcfffcfffcfffc0f0f0a0a0f0f0a0a030303030f0f0f0fffffaaa0ffffaaa0fffffffffffff0f055555f5f55555f5ff0f0f0f0f0f000000303030303030303
  | 3, 3 => 0xcccc8888cccc88888080808000000000aaaaaa00aaaaaa00fffffffffff0fff0ff5fff5fff5fff5ff0f0f0f0e0e0e0e0000000000f0f0f0fffffffffffa0ffa0
  | 3, 4 => 0xccccccccc0c0c0c055555555505050505555555544444444f4f4f4f4f4f4f4f4eeeeeeeeccccccccfafafafaf0f0f0f0aaaaaaaaaa00aa00f0f0f0f080808080
  | 3, 5 => 0xbbbbbbbbbbbbbbbb2222222222222222a8a8a8a8888888885454545454545454aaaa8888aaaa8888ffffffffffccffccffffeeeeffffeeee555f555f555f555f
  | 3, 6 => 0xc8c8c8c8c8c8c8c80505050505050505fefefefefefefefefffffffffafafafa5550555055505550ff0fff0fff0fff0ffcfcfcfcccccccccaaaaaaa0aaaaaaa0
  | 3, 7 => 0xddddddddddddddddf0c0f0c0f0c0f0c04444444444444444fafafafaaaaaaaaaff55ff55ff55ff550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40e033028200e60503000c0a0401980802003
  | 4, 0, 0 => 0x101418184010444421401044400340107c1809401078121d401014380c401014360940d0140c0940106418184028580c174028582a1440984412124088401e094010380a09401034180940102c14094
  | 4, 0, 1 => 0x101412124098443012401044442c4010c0222f401030122e401044122d4088b01229415844181840881042094150301229401064121240f028122940103012284010444e264128440c0940109018234
  | 4, 0, 2 => 0x101418394008581e1440c83012294010e0180941b844180941b044580740083012074088206a0741a0cc1809401044640940983012314010041203401078200940101418004010b012314088b01e094
  | 4, 0, 3 => 0x1014200940104420094098303031401044183d401014440c4010444e00401014780940283012294010143012401030302e4010041809401044583b40889c0e03408840120741d0440c00401044440a4
  | 4, 0, 4 => 0x10448c03401004181840285418094010148a0c401004121441b01418074011103c0940110c3c004010c02242401044184140281018094011000a0c4010447e08408830123e401024242e40881014094
  | 4, 0, 5 => 0x100412124011301809401044580940d008020940104420184010a818094258440c09401028124a40283030294010042c174009241809418044184840107c78094028588e0f4088b0120740102c20094
  | 4, 0, 6 => 0x2a84418544010148e0940114c18094010301252418044a2094010345809408810a0034088106a03401044184f4010149c034028242429408830303e40102c42094060245c29409844180942684418094
  | 4, 0, 7 => 0x15844180940884012294010141009401004200940984418184008301229426844181842d0083c094011301818401044581842c84442094011601809401078ae094010641809401078141840104420564
  | 4, 0, 8 => 0x2d0440c094088186a0042e0445809401044125b4
  | 5, 0, 0 => 0x30924180918a808224e050254041106024cca023284418185010c0c80c04a808226304849434300302462a010b030bc29501044440c1aa808220c049894c202088b012a11280301229530044121214a808be11060254b4020f058bca0218174220c5
  | 5, 0, 1 => 0x11bc183504a80860111e0614dc020882424a30088303029501140180918a808c009090c54046d0883012a6c180441809501044186b04a80860113502540430089a412a021807814095010442c270ba808d06706179422490609c12a1a1d0440c095
  | 5, 0, 2 => 0xd008222704a808600c0c0c5404053b03012a61089d41809509808220c04a9842209090a5404050b1d018a0206178122e539808220c04a808601139179404010b040bca11060281229500858185e07a8c0e20c048a54043008830e0a020f05814095
  | 5, 0, 3 => 0x1014f80c2f2964f611060254047b08830f4a020f044420950984418090c28086011160254041106024f2a110b040bc295010149c0c04a808606f06061404780882424a02029781212530808224e01a8087411060614601106024eea020881814095
  | 5, 0, 4 => 0x11ec220c0028081616051794b4110b018bca02088602481508810a00c04a8441818400a54dc0208830aca020889c12125010c0fe0c04a80822161602546c303f04418a610102424315011f4220c04a984220f0484942204060d412a023d84412125
  | 5, 0, 5 => 0x1234220c04a8083c0c04a31404111e02502a024584418095010c1140c04a8442c102f03d4040e02858bca89088301229544044180914a844180903a1d50c11060240ea02088310a09501210220c04a808861e04851404300883106a024104418095
  | 5, 0, 6 => 0x1014180604a808220c04a4d52430088300ea020b031222e501004220c04a8c02204060614040c0c20062a02180449c00548044180914a84c221606025404111103102a0001014181840110c3c0c0c2808220c0c1514048f0883012a0208830308e5
  | 5, 0, 7 => 0x103012314d28088605060254041e0517932a111f83012295010448a0c1aa808601106261404890602462a8801030123151b044183503a8092e110602540411060252ca88088301e09518044121214a8092a1106025404110604012a024a03012315
  | 5, 0, 8 => 0x10453e0c04a844189e048a5434050b018bca050883012295010c13a1104a984220c0481d404054e030bca3008830129b50110c3c160ba80860111e0014046f0602502a02180449c03508854183504a8080a1648849460110600052a021804444125
  | 5, 0, 9 => 0x10c022a60c2808606f0484940411060250ea025284418185010782c5e0ea80860111e00d404a40883012a860104418095010142c1b2f28087e0c048c5422751aa8cbca0221a881809501284220c04a80874110484942216238d41ea610104540095
  | 5, 0, 10 => 0x10c022ae56a808220c04ab1422040602502a02558441212500008180917206804430f0254220c1a86052a110602554295180442a0c0c28080a0c0481d404305483150a021d0441800501044180953a808320c10825404600883012a021803000315
  | 5, 0, 11 => 0x898c180914a8c02204048494040c1a86062a020602462aa50101418b404a8080a16062cd4041106060cca000101412124010c0de0c01a808861e04849564020883012a0208824248e558808222704aac0040506025434300881012a02579c418095
  | 5, 0, 12 => 0x12dc220c04a808c60c048c5404190b03012a025b04412125010448a0c40a984041106099404010617812a36088300e81537044180914a808601906025404110608412a0218078360950f058145e14a8e8227c031794c2020883012a0202ad418095
  | 5, 0, 13 => 0x309f8220c04a9b8220c07825404a508830f4a02088317e09501004182704a8c022be06179404115e83012a300881018035012f0220c04a8080a0c5da65404115d03012a110a830128150101418914ca80860115c831426020883030a025c04418095
  | 5, 0, 14 => 0xd10c220604a8c022150484940a0c2f02452a020883188095011ec2218092808860b06025404110b09d86a020283012185010c0224509280822c206025404c10891418a02600441809537008221004a8a82c0c2f0a546c300881c24a025284412125
  | 5, 0, 15 => 0x1320220c04a984aa110602540411270d406a023d844440c508830308114a8441827048a5404820883030a61060246229563808220c04a808f6111e025404c60883012a7b0883012295010458a102f28083c0c05025404110b1785aa111a82424295
  | 5, 1, 0 => 0x1338220c04a8086011060994dccd0883012a021833018095010d4121218ab2c0a4906179404010b03122a020285818095010c0220c65284c221606061404050602446a020883012c95010449c5001a80822102f025404050b17824a1106060529a5
  | 5, 1, 1 => 0x104418096b280860110635540411060b012a020285818d45010c0220c69a809a41106025404430883030a023d9bc1809568808220c04a808181818a054040c1382462a020883012d0518044301214a8083c1608179404116783012a021819018005
  | 5, 1, 2 => 0x104418096f2808601127021404dd0883012a021806024315088582aba0a280822dc519794c2110601c30a026d8441409530b68220c04a8142c0c488a5404303893806a36010447e0c5013640a0c2f2b60220406025404056ba8cbca02219c418095
  | 5, 1, 3 => 0x10442c1048a8086022060c54f6110203012a3a08830122951a0cc2c0c2f2808220c04b91404600883030a02180f01231530b8c220c04a80822471a82540411060610ea86010441818530845c40c04ab84041106025404117003012a026f84418095
  | 5, 1, 4 => 0x10e8180918a844121214a695d2020883012a61740441809501044180973a844920c04a1d4048b0882424a86089241809501398222104a8441212408a5468020283012a020883012e551a008220c04a809041104849596020283012a000100418094
  | 5, 1, 5 => 0x1804418097828000a0c048a5004ef0883012a430f0301229501044400c04a8080a0c2f2654220c04a3852a02770441809508830122976a80912112700d404112700d02a020283012035013b0220c04abac0411060254043008825d4a020f01418095
  | 5, 1, 6 => 0x104418097a2808701606179510110601812a021802c180950112c220c04a9ec221506025460111101018a02088304218501045e60c04a808601101bc94c2023883012a02788441809518044780404a8d8f6110601d40409090c502a610104418185
  | 5, 1, 7 => 0x1045f00c04a809ee1106025404600882424a020882424875430082209092809ec1106025460040602462a020883012f5501045740c0c2984220903849404300f04400a00010442009401110220c04a8097011060614040c048c51ca022184418005
  | 5, 1, 8 => 0x110c220c2b28082300060254043008bfdfca027e84418095370083c0c04a808220c04bf14f6110606052a02182a418fb51804418060028080a4906025404110b1a9f4a027c84418095011ec220c1da80802160617954a110602452a862e04418095
  | 5, 1, 9 => 0x10142c0c0c28080a0c05025405080883012a36180300e31530844180983a8080b0606179404303883012a02828441809518044ea0c822c0c6011060254c2550883030a023d8441902544044180903a808601106061434308084412a61088300e035
  | 5, 1, 10 => 0x30808220c0028082221048494047b088b012a612e0441809501044190a04a80a12110602541835048c452a0208830308c530808220909280822cf06061460150602462a02088206a095011ec181818a844ea630602540a160617852a021811418315
  | 5, 1, 11 => 0x1058bc12172984041106159404890883012a880104418095010461a0c04a8442c061a85d4600c0c0c452a36010445809501064220c04a809be1106061404dd0883030a02180449d0c5010142c102f2808221608179404110602616a023401418095
  | 5, 1, 12 => 0x1450220c04a8c0220c03c4d4040b060d412a023d8449c035010441809892808601104849404240283012a59180441809501090220c04a808220c04c45404118803012b0f088541809501240220c04ac38601106025404050602522a7b0882424295
  | 5, 1, 13 => 0x1208180918a808220c4f025404430886024a02788441818508830122949a808220909231404110d8d412a023d82424315010c0220c00280822270480d400020f028128028b844180950d0440c3504a808223f06025461160883012a028a84418185
  | 5, 1, 14 => 0x13742209092808861111031404058e030bca028d84418095180449c0314a868601103061404440f058bca0c048c4529a50110c223c04a808220c04c69404300583030a0208830131951b0c022040629b8220c0481d4180918a0452a300883013185
  | 5, 1, 15 => 0x1398220a04a808225006061404600886024a02388306a09501478220c04a8c01212188a54051d0883012ae10104412125010042c5e0a28000411160250048f3783012a02088306a185010441280092808220c04aa94043008830aca610892418185
  | 5, 2, 0 => 0x4c220c04a0c24411060254040b0b040bcb2101044180950110cde0c04a8c0fe0406025404302700c62a60088301229508830122943a808600c04c8150c110602452a92010c0224e50110c221004a80a3e1106025542110602452a050b054185e5
  | 5, 2, 1 => 0x1494222104a8080b2406025404160517894a02058301281501180180918a808220c050614040c048c50ea021804419235010c0e20c0c2a18040c048c5405150882424a610100418095088304e0903a808f619060254c20c0481c62a020285819045
  | 5, 2, 2 => 0x10c01609092808861e0480d560020884012a430881018095010c0220c952808612906025404f10882424a025287818095013b8220c002809b011060254c2020886024a0202858192850149c220c04a808224e1082540411060264ca1a0881812815
  | 5, 2, 3 => 0x10c2601101a8080a0c048a5404110b0b0bca0208830132f50d00802162f2808f011060254052e0883012a02028301214596808220c04a8441821048a5422161383c28a3008cb01809501044181885a808220c2b825460112701006b2b0104418095
  | 5, 2, 4 => 0x1030420918a808600106025404110308412a02088306a005010c0220c992809121106061510020883030a02088303081501044182704a808223c5e825404112802424ab0184041809530808221004a8686011030014047b0883012a0218044bd315
  | 5, 2, 5 => 0x218442a0c04a8d8040506025405340883012a16061785c295010c03ca901a808ca1106025404430891418a027e8441212518044180803a8d886110601d404110606134a02449c418095011c4180940a968041106025404010b17824a021804419335
  | 5, 2, 6 => 0x14e4220c04a808601e9c025404300888818a021803013375430d8220c03a80a6c11060254051f0583012a050b1782429530b34220c04a80860111e025405170883030a02088fc181850104414090929866a1106025404303882424a021804430125
  | 5, 2, 7 => 0x180442c512f2808221840049404110606154a02181bc1809501014660c04a9546011064ed434020283012a0218030133a521844181814a808601108025404430f02812a11060251829501014220c0c28000419060250f60c048c452a610881018095
  | 5, 2, 8 => 0x1044180976a80a841106025404110600102a0218030134150104412124d2984220c04d01404ab0883012a024484412125440082209092808233f060254041606178a4a11060250029543008220c1da8080a0c0484946011030267cb3d18044133c5
  | 5, 2, 9 => 0x10441809172808224606025404111f82424a250104418095011ec160c04a808860c049294040c04a0062a02a284418095010142c472f2808220c04d11404110602686a000101418094580c0fc0c04a8002611060610041106024a8a0208830128e5
  | 5, 2, 10 => 0x21844121214a809d811110314c2110606052a02a40441809501398222704a808234706025404050882424a020c858185e543008222c04ac54220c048a5404300880024a02a30441809537008220c0c28080a0c048b94347b0881812a028784418095
  | 5, 2, 11 => 0x1044783504a8095e1106025404f10602462a02088304e185011ece20c04a984040c0c0c54047b0883030a02088d43012501044121255280886112700d4220c048a5e8a02180454c0950104418090ea808222704851404111f83006a0202aa418095
  | 6, 0, 0 => 0x110c220c048a5804110b030129a6010c03c110485186c3008858180f6010c0220c5d825996021804418186010c0220c04d35804300b1d01831601530234b06179804300883294096010c0220c04d2580430088301291601180225e09265860113e030bc29665844920c2f205804430883146096
  | 6, 0, 1 => 0x372c0041106025804300f0441818630844185e0481d80430088581950630844920c51979804dd0b030bc316010442c0c2f511804110b030bd4360153c6011060258043008830134e6010442c0c2f239804303b030123160110cf61106025804300888818096010442cb55d0518043008938bc036
  | 6, 0, 2 => 0x30808221606411804050b030bc2e6010c0f80c2f0c5804820885818916010442c0c2f0b9804a55484418096658c022492f04980430088300618601045aea32f205804300885812126010c09c0c048c580002060d4123150145022162f04980411a8858185e60110c2c0c2f129804302f02424316
  | 6, 0, 3 => 0x10c0220c59a6580430088581954601180220c2f02582216062450229601045ae0c1a82580443088301e096010c0220c04aa1804110b0fc180960154c601106025804110617812876658c02249060258043038830120368a8442c0c2f0a580030088303029543008220c2f0258c3520104418096
  | 6, 0, 4 => 0x110c22160605d8c20208858d45e60101422162f04980558180441809643008f6110602580430088301009608858189114a6986c022184418096010c022160655d804300885819566010c02216060018041106028bc996010c02355061798050508830bc996010e8227c06179822160aae8185e6
  | 6, 0, 5 => 0x1570221606179886300883012296010c022160656d8043008d68185e601044920c1a82580430088596a146010142216060258c2029204418096010c03c110b05d8047b088301207630808225e09265805592184418096371840411060258054808858185e601398221613979804b608858185e6
  | 6, 0, 6 => 0x218442c0c048a58041606244628160110c235f06025860113a8581891600008600c0c0c54dc110b124185e6180442c91090a5886113a858185e6af0c022160603d8043008832ba99601046380c1aa45886110b1782429630808220c04a658043008b5d46096308082216064a1aa4110b0306a0f6
  | 6, 0, 7 => 0x10442c5e092a990c360104418096010c01806048c58043008b5c18186010c1441106025822160617852f460110c2216062ed996020883012816010442c0c2f075804110b09cbc14601294221606179960023d844180963080822c5061798056002858185e630809cc11060258043008c70185e6
  | 6, 0, 8 => 0x30808220c2f0258c2020883012146180442c0c0305d8043008830136760104418352f599804436684418096010442c0c1a8618043008830bd656180449c0406025804110b03012aa6180442c1506051800023d84412125010460c0c1a9798056402858185e6010c24811b18318043008d88bd616
  | 6, 0, 9 => 0x30808f611060258041106084bc09665808601104849800024104418095300442c5e090a58045f08858185e601224220c0480d86c02182a4220c601044180901a058049408830bc9960d008601e08825804300892418186011ec22b506025804300b2442431601078220c04a05834022184418096
  | 6, 0, 10 => 0x11ec220c108258047b08858195d600044180914a694041131858bc12601044185e4ca698c202088304e0960d0c02c062f0c580430089f01800601180221606245aa4021804418096010c0221606411804110b03122876000441809408a5404309804418096010c0220cb42659100208830bc996
  | 6, 0, 11 => 0x10442c0c359798043008830136b6010c02209018498043008858d45e6010c03c1605179ad430088581969608858920c13979960300883012296010c03c11048498054c3d8441809601044c616060258343a088580c5e630858920c2f0c599602180441956630808220c048ed804430883012126
  | 6, 0, 12 => 0x86011062614043008b5cbd6c6010c03ca906025800020602462815308d80411060258043008bfc18096010c01809038c580030089d418095000c02209090a543430088300c0963700822162f049804300897824996011802c5e090c5804300883012ad6370086011060258d83008858185e6
  | 6, 0, 13 => 0x308c0220c048a58047b08830121860000860112700d4043008dbcbc126580c0220c07825804116b83012816b70086011060258043008b14185e6180456a0c048a58c2020885818176010c0220c0d82586c30088301207608858180a2f0a58043008db41898637008221606025860110b03166296
  | 6, 0, 14 => 0x10c0220c048518043008dc4180963080822160624580002180242431501046da0c1a979800610883012075180442c0cae8a58c2110b0301229601014ec16061798040508830bc996010c0220c0c4ed80411060d412916308442c5e090a58f6110617812296010c0220c04dc1804600883012126
  | 6, 0, 15 => 0x10c02362060258043008b5c12126010c16a0c048c58008601044180951804418914c8a5804118e0312281621844185e4c8a580430088301373601044920c04a05804110b018145e6010c02c0c598c58043008dc8185e60d008221613979a98300883012296010c0220c2f0258c2020885818bb6
  | 6, 1, 0 => 0x10c016110602580430088304e096010442c35048498c2020b17824316308680411060258047b0617812316308442c5e078498c2021803012316011ec22162f0498c230088301e096010c02216065d5804050b030bc09600008c0110602546011062ed32296010c0237406025800020883012875
  | 6, 1, 1 => 0x110c3c162f051804300892412126010442c0c13825aee021804418096010460c0c2f205804300b032ba316010442cba06245804300883013616308082c0c048c58043008830123b6010c02376062458041106178128c601044185e4caa98c2110b0301e096010442c272f0498047b0885818096
  | 6, 1, 2 => 0x10c018bb4c8c586c02180449c0c6010c02274060258c2020883012126010782c0c2f2318043006245323160122c221606179910110b030bc296010c0231c48849804a5218441809601044185eb3205804300883030916010442c0c0c2058044308830bc1861804418090c0a58054c1803012316
  | 6, 1, 3 => 0x10c0225e09599804050b0300c5e601044185e04a0180430088583012601004221606179804dd08830bc096010c023062f04980430088315c0960156460110602580430bc84418096010c022160605d804110b2d46a146010c2f01106025804300883013026658086011064a186c021804418096
  | 6, 1, 4 => 0x180442c0c048a58043008830130c6010c0220c04d99804300885af60c6010c0220c04de98043008d7c18096440082c0c2f0c580061010441809518030bc09188a5804110b030bc966440442c0c2f03d860110b17824296010c018090c0c58043008c1818096010442c0c08179804118e0306a5e6
  | 6, 1, 5 => 0x133460110602580430c084418096010c0e211060258043008858440c6010c0220c04e01805351804418096088582a0c1a97980002088304209537008220c2f2658057f180441818601058185e18a698043008858197e6010c022161e025804300885818916010c02216065f5af8610104418096
  | 6, 1, 6 => 0xa9008220c1a825804110b0306b046010e822162f049804116b98c18096010c02204060258c211061793229618045aea32f0a5996023d84418096010c3061106025804110b031228c6010442c9f061798000208ae8180950d00860110602580a110b030bc296010c02216066098043008b5c19046
  | 6, 1, 7 => 0x11ec3c1106025804110b030bca76010c0de16060258044308858e80c601046da0c2f2058046008858185e6010c0231c062cd8043a0885818096c2808601106025804110b030bc87601044180948a0590c0208858185e6016106011060258051508830bc0960110d4416061799963024830bc316
  | 6, 1, 8 => 0x1ec220c048a54043008e1c185e630844185e07a65800020b030bc2e5011ec220c2f26580524088306a0960d008861e0b1798c20208830bc186010446a5e09265822160617954296011ec220c0480d80430089f0181760110c2276060258c202088581986630809521106025804300883012126
  | 6, 1, 9 => 0x10442ce006245804430893818096580080a16061798043008824254d6b5008601106025804110609cbc996010c0220948849860115a85418096010442c0909205804430897812126013c4220c2f025804110b0306b286010c0220cc48258c2020617932316010c0220c04e21804306ba8cbc316
  | 6, 1, 10 => 0xd0c022062f025af8021804418096000080a162f0494043008938120360110c3c162f049996300883012296a90c0220c07a65804431807818096010c0160c2f025800021804418095010c0227c062458044308858198a6010c0220c04a39860160624462296588082216139798043008db4bc126
  | 6, 1, 11 => 0x10c0221506025860110b0101809601044183504851800023d83012315010142cb5061798043008830138d6010c0238c06179822630b030bc296589840411060258000202858180950162c601106025804430f0581809601058185e18aa9804050b030bcb46010c0220c04d01804110b030128e6
  | 6, 1, 12 => 0x10c0220c04bed860110617932296010442c0c109798057f1804412126010c03c160d979804118e030bc8160000886110606140430c704418096180441809018a58041128030bc09601180225e048498043008bfc18186010441835048a58000208830128c5010c24811060618601e0883012296
  | 6, 1, 13 => 0x10042c0c13979800026e8441809549008601106025804300885819866010c0234b2f0498047b0892418096088582a0c2f2058043008858198f6010c023760605180443088300c0960118c2c0c2f0c58043008939465e601398601106061996021803012316014542216062458dc110b030bc296
  | 6, 1, 14 => 0x10c0e20c2f025804c008858185e6370082216081799600218078180961b008220c1a82580443088592212601294601106025800020883012805010c02216066498043008c70bc126010c01809018c583430088580c176010c0220c2f061804300883028186015302391061798043008a8cbd906
  | 6, 1, 15 => 0xd10c221603179860110b054bc126010c0221622831804300585818916010442c0c822058044305858185e61b0c022160601d8043a08830bc996012942216060258c202089d818096011ec601106061804110b0306a17601044180a2f0258043008b5d47566010c0220c0c0a5800300602462295
  | 6, 2, 0 => 0x5880860110602582216060d4122963080822160630d8c216061786229663808221606179804c608858185e630808224e060258f6110b030bc296180442c15060258041e0b030145e630808225e04849822161a97824296011ec22160606183430088580c916016502216064a1b260208e44185e6
  | 6, 2, 1 => 0x10c02363060258dccd08858185e6010586a5e090c583402088306a096010442c0c2f3259963008924190460000a2a110602546c0218044181860110c220c0481d804c808858185e6010442c0c94205804300885a0812601490220c04a058043008830bd95601044bc124ca05822160609cbc296
  | 6, 2, 2 => 0x11ecb811060258049408830bc09600184041106061404113185819566180460c0c2f0a58043092044121260105818272f0c580430cb845465e6010c0220c2f65980416060d412316010c02209092b5804110617830806013382216061798000202830bc9950110c3c0c2f2658047b0b030bc316
  | 6, 2, 3 => 0x18044920c2f665804430885818b3601398601104849804110b030bcd661b0c0224906025b300218044180960104418350484980002218441212500009e211060254048908830bc09644008220c2f025804110602428816010c0920c048c5860110b03030296010c0221694049804300883031666
  | 6, 2, 4 => 0x10c0237104849800610892418095010442c0c2f3798043083030bc316011ec220c04a4583402180441818618044180914c1d804db08858145e6308088611060258043008e68185e60006860110302540430089d818096010c0220cab2658044308ad41809600008600b06025404110602502296
  | 6, 2, 5 => 0xce00860110602580430088242429630b8c22160617980443a604418096010442c471a97980430cd84418096010c022160630d805841804418186010c0224e060259c20208858185e60110c221606575804300b03030316010c022b50a265805251804418096580c0220c03025804300882428126
  | 6, 2, 6 => 0x10442c0c0ba0580430088333e096000080216061794047b0885812126010c0220c04e418044308831769961b008220c04a05804300883147566010c0220c0c0498044308831229961d0442c0c2f0a58043008830139e6011ec6011048498057f08858199d600008225006025400023004412125
  | 6, 2, 7 => 0x110c220c048618048b08858bc126010c023a20602580482088581809608858bc12408a58220c1a979322961a0080a16061798043008833420961a0082216061798048208858bc126010c0223c060258043008e80185e630808220c04a1d9960202858185e60120860110602590c610104418096
  | 6, 2, 8 => 0x8858180914a6980002181c418095010780a160617986c021804412126180441809488a58043a0b030bc316010c0220c04bf9822162f048529a600008601106061422160602502296010c0221606699804300885819a56012502216062458043008e901891608858920c2f21d8043008e8c18096
  | 6, 2, 9 => 0xd008220c04a05800610104412125010306a5e4c8c5860110b030bcf06010c022d7d3979800050b030bc295580c0220c0481d8861e0b030bc296010c0220c04e658043008ab812126012a4220c1a8258c2b00104418096010c0220c82265822160617852ed600008220c0502540430088582e126
  | 6, 2, 10 => 0x308c0220c0481d8000208858205e5010441809092058044408858185e6010442c0c2f3d1910110b0300c5e66590c2249061798c20208ad418096010c01809488c580430088581898601058180918a05804110b3cc185e618044ea16060258c2020885818b36180442c09090a5804162f04862816
  | 6, 2, 11 => 0x11806011060258044308b5d465e6010c0220c04a1d800020883030805430086011060258c202a604418096010c2021106025860116b9d5465e6013d822160617980430c184412126308082216065758043054844181860d0086011048498041131830bc0960110c220c04a318dc0208b14185e6
  | 6, 2, 12 => 0x30808220c04861804300885819a86011ee4811060258dc020f058185e69e808601106025804050b124185e600008220c04a69460110ac18185e60000912110602540088010441809518046380c2f0a58c20208831769960118022162f0498c20208831229960d008601106001804110b17824876
  | 6, 2, 13 => 0x86011060014043008ad41809665808861106025860110b03208296010142c0c0517980002088fc1809501044ec0c1a8258c2110b030bd076010c0e21606179804300885818b36010c2380c2f0c5800021804412125010c0220c04cf1804e63d844180960110c220c049e9804303784418096
  | 6, 2, 14 => 0x136c86110602586124088301229618044ea0c2f265804112714018096000080a1106025404300883042096011ec220c048a58050908858185e6012a4220c04a0582c0c1a9786229601044c6160624580411270306a0963080822162f0498c211061781e096011ec220c04851860160a830bc316
  | 6, 2, 15 => 0x16a46011060258c20208b5d465e6010c15211048498c20208e4418096015642216066758059408858185e6010c02276060619cc300883012296010c0220c5da658043008938121460010c220c048a5404300883122996010c03c110480d804300b03208316180442c0c940a5804430883012036
  | 6, 3, 0 => 0x10c152110600d804303f04418096010142c0c2f2458f630088301229601398600c048c580411060186a096010c0220c04cf98048908858185e61804418090a0a580430cd84418186010c0220c0486186c023d84418096010c0224e06061860110b0308e0f600008220c1a861400020883012aa5
  | 6, 3, 1 => 0xd008f6110602580430088300c1861b0c0220c048a58006e0104418095011ec600c048c5800020f058145e5010c01809188a5834110b0186a5e6010442c3f06179b54021804418096010c0220c0c3f98040b0b0306a5e6010c018090a0c5804110b030bd126010c022162f0498c2110b0301e916
  | 6, 3, 2 => 0x10449c0c04a058044308c18185e60104418350481d804820b030bc31630808220c0480d804431804418186010c0220cd5825804110602430806010c02391060258c2020f04418096010c0220c9c0258aa021804418096010442c5e09231804113b03012816010c0220c04a31804110b06c6a5e6
  | 6, 3, 3 => 0x10c0220c04bc9804dd08858bc126013746011060258055c08d8c185e658008220c1a82580430089d8121261b008600c048c582c0c2f0c4529a6010442c0c2f46583402180449c09618044180914de98047b08830121260b030bc31408a580443088301409600184220c048a5404300885819ac6
  | 6, 3, 4 => 0x10c02216066b58044308858205e6010c0220c038618051f08858185e6508442c0c2f0a580002088304e0950139822160517980061010301231518058bc12188a583430088301229600008f611060254043008830127a6011ec220c04a398043008938121267080822162f04980002088d412125
  | 6, 3, 5 => 0x860110c0494c20200858185e60110c2216066c183402180301231630da8221606245804300885b5fae658008601106061804110601812816908082216061798043008b8818096180441809090a5804300883012006300442c0c2f0a5822160617852876010c0227c06025800020883030815
  | 6, 3, 6 => 0x10c0236d062458047b54844180960000860111e0254043008818121260102c2c0c2f2058003008830122950110c220c04a45804600b030bc31601058185e18a1d8043008830124a6010c0220c0480d804db180441809601044183548a65834021d04418096010c0224e0600d8051508858bc126
  | 6, 3, 7 => 0x10c016162f04980430d904418096010c0220c04c4d9600208858205e60110c60110484980411060d412186013c46011060258c20208c18185e600008601111031404a53d84418096010c023b1519798047b08d2c1809618044180914d018c20218044181860d0442c062f205804300602424316
  | 6, 3, 8 => 0x822090920540430088240e126010c0220c23825804110b0304e5e630808221608179804601804412126182a4220c048a58047b08858185e658008220c04a05804050b030bc296010c02216066cd804110b030bd2f600008606f06025404050b030bc1460000874110602540411060240e816
  | 6, 3, 9 => 0x11ec227606025804110b028bc1265800860a906025804300883014096000c02204060254041e8a84418096010c02209094f180000010141809400008861e060254053408858185e600008220c04a39560021804412126013f422162f049a7a0218044121262d0082216061798043000858185e6
  | 6, 3, 10 => 0x10c02216081798043008830133b6370088611060258041106024308160110c3c1605179822160617918296011ec224e060258aa02180441818601494f61106025b6802180441809630808601104849804430885819046010c02c0c2f4dd8041106245328160147c16160617980430088300e036
  | 6, 3, 11 => 0x180442c062f4f98043008824301260104418350480d800023d844181859e8c022162f4f18054cbf8441809601078220c1a8258043008ed41809618044ec0c048a5804437304418096000d860110601d400025284418095010146616061798045c18044180960d0080a16061798043008a4424996
  | 6, 3, 12 => 0x4110b178249a6011ec220c0302580430088336e096180449c0c048a580011060d4122954400822162f049804300883013b6601224601106025804050b030bc126
  | 7, 0, 0 => 0x10c0221606028bce61010442c0c2f245c041e8a8442c0c2f380861b908858185e7010c022162f04a78e00000080a160617940002218782c0c2f32c004300885818097010c022160617b3ae02180442c0c2f6e1d6002180442c5e093800043008db4185e6010442cb50617902e02730c0220c2f025e7a02180442c5e09380004300883012916
  | 7, 0, 1 => 0x10c0220c0317932e0218047741606179c0002bf8c0220c04b00004300885819566a900860110b03122fb4010c0221606179ea402218442c0c2f380860110b2d4180973080860110b17824e02180442c0c2f3e9c047b18044185e04b80860110617812297010c022165a97824e00010c02216048498043008831465e04b80860110617812147
  | 7, 0, 2 => 0x10c023b10b030bce61015fc221606179c0430920442c0c48b8086011061781e097000086011a5830bcc02a60c0221606025d96020885818352f39b8044308858185e70110c60110617932e00010c022165a8518054c180442c5e09380860110b0334e5e76580860116b830bce023d8442c0c2f025c043008858185e83b98404300885818097
  | 7, 0, 3 => 0xc022160a830bcc02180442c0c2f6edc0494180442c0c2f380a997f08858185e7010782216060d4bce02180476a1606179c60113b058185e14b80860110b030bc1770139860110b03122e0221b98221606179c0002218442c0c48b00860110b031769971b00860110617812e00010c0231c06179804300885818914cb80886110b030bc997
  | 7, 0, 4 => 0x10c03c110b17828e02180442c0c5d979c043008858185ea6b80860110b03146917010c0221606528bce02180442c0c2f525c043008858185e48b80860110b030289170110c22160617828e02180442c0cdb979c60110b030bc0914b80860110b03012187010c02216de030bce0030808220c2f025800110b0306a5e14b00860110b030bdb67
  | 7, 0, 5 => 0x154c60110b030bcecb180442c4906179c000218044bc124cb186a40208858185e7010c02c0c2f02462e000105818352f0c58340218044185e04b9b9600208858185e75800860110617932e02a78c0221606179c0152010c0220c04b00004300885819046010c0ec160617862e02180442c0c488a5c044308858185e14b80004110617932816
  | 7, 0, 6 => 0x10c022d70b28cbce43180442c0c2f0a5c04110b12418352f3984052408858185e70156486110b030bce6e30808221606179cc20218044185e4cb80004e61804418096010c022b50617932e00000088611060254043008830bc0909380004300885819286010c022160603d22e0208b5c2c0c1a979c044308858185e07b80004309204418096
  | 7, 0, 7 => 0x110d9a110b030bce0218490237606179c00023d8c0220c04b00004300883012296010c02c0c0317862e0218288221606179d960208858185e40bd480430920442c0c70d00860110b0302ee00010c0220c2f025800021804418090a318404e608858185e70153060110617932e02180442c0c48da5c0061010442c0c48b00886110b57c185e7
  | 7, 0, 8 => 0x110c22160617824e0008858185e14a698c2020885818272f3d48043008858185e76580860110b03012e00010c0220c07825800110b030bc8114b32c043008858bc1270000904110b030bcc1a010c03c110b179c3402180442c0c48b8083c110b030bc8170d00886110b030bce00011ec2216060258c20208858185e0a380860110b030bd677
  | 7, 0, 9 => 0xc2020883012b6a010c0221606245c043008858180901b80060110b178242960d0c0221606018bce0218490221606051cdc02180442c0c2f3808601e0885818097010c022160617ad6e0218580220c2f025c043054844185e04b80004300885818176580c022160617852e021807822162f049c04300885818910938006c021804418096
  | 7, 0, 10 => 0xa60c022160617852e02180442c0c2f051c043008dc42c0c2f380004300b178243160006804300883012c020885818352f245c058b180442c0c48b808c0110b030bc127308c022160617852eb0180442c0c2f03dc60110b2d4185e14b80004300885818916010c022160606cbce00180442c0c048a5800020b030bc3140b00860115ac18185e7
  | 7, 0, 11 => 0xbb80860110b030bce021802c221606179c04300885818272f3800043008830121263086804110b030bce0218045ae1606025cc20218058185e18b98460110b030bc0f7011ec60110b030bce00011802216061798043008dd02c0c2f380004110b030bc876010c02216b1030bce02180596a0c2f0c5c000218058180918b008221624830bc817
  | 7, 0, 12 => 0x10c0224e0617812e000104418352f025804300885a0c0c2f380ab23008858185e7010c022760617812e02185e0221606179c0000010c0220c04a8d8043008858185e7010c0231c0b03122e02180442c7406179c043008858189159b98404110b030bc127010c022160603c28e02a60c02c0c2f0c5c0430b00442c0c48b80860110b124bc127
  | 7, 0, 13 => 0xc280860110b030bce0208858185e48a05c0430d9044185e4cb800043008830bc18601045ae630b030bce00010c152110602580430c18442c0c2f3868043008858185e7010c302110b030bce02180442c0c2f601c003008830bc9914b5f0c20208858185e7010c022160617acce02180442c0c2f5e9c0061010442c0c2f3008601e08830bc997
  | 7, 0, 14 => 0x110c601e0b030bce02180442c0c04a45c044308858185e04b80004110b0306a916010c022162f04a9af6a010c0221606179c043008858bc910938c022165a854185e70110c60110617812e02920442c0c1a979c0430089d82c0c48b80886113b058185e7010c022d70617932e021804418062f025c043008858185e09380004300617932316
  | 7, 0, 15 => 0x110c221606018bce02bf8c0221606025d960218058185e18b80004110617812816010c31c110b030bce0218044185e0481dc04110b0306a5e14b80004110b030bc8c61807822160617852e020885818352f051c043008858185ec6bac4c20208858185e70162c60110b030bce0218045ae0c51979ef802180442c0c2f3b2c60110b030bc297
  | 7, 1, 0 => 0xd0082216060d4bcf52010c0221606025c0000010c0220c0c280a48110b030bc8173080822160617812eb1010c0221606179c04300885b7a0c48b98404113b058185e7000c02c0c2f0c452c00010c0224e0602596002180782c0c2f38000002088306a095010c02216a5830bce000137422160617980430548442c0c2f38000430089d818096
  | 7, 1, 1 => 0x10c022760b030bce02bf8c0220c2f265c0443088596a0c2f3800043005858185e6010442c0c2f20452e000110c221606025804e6180442c5e09380860110b03012997010442c0c1a97824e000110c22162f049804110b030bc1440b808601624830bc3170000886300883012c021849022162f049c000218044180604b00860110b58c185e7
  | 7, 1, 2 => 0x10c022160617b20e0000008220c04a054000218044180903b000046008858bc126ce00860110b030bce02180442c5e090a5c0443a60442c0c2f380860110b030bc097010c0221627030bceb0180442c0c03179c043008858bc140938086011b8858bc12700184221624830bcc3008858185e14c1dcc202218442c0c2f38003430088580c5e6
  | 7, 1, 3 => 0x18404110b17824c003080860110602580002180456a0c04b185600208858185e7a900860110617932e00010442c0c0517980002180442c0c59b00000021804412125180442c0c2f24452e02180442c0c07825c043008858185ed0b80160021804418096308082216061790ee02410c0221606179d9602180442c0c82380860110b0333e5e7
  | 7, 1, 4 => 0x860110b17824c0218044185e4cd85e7a02180442c0c2f3801100208858185e60000860110602430c02300c0221606179c043008858185e43b808618308858bc1270d00860110b17824e02218442c0c2f231c00021804418bb4cb008221606178248170000860110624532c61010442cb506179c04300b030bc9118b86804110b030bc817
  | 7, 1, 5 => 0x10c022160617830e0218580221606025c000208858185e55300b523008858185e7010c02216bb030bce61010442d9106179dcc3008858185e14b80086110b030bc2960136c86110b030bce30920442c0c2f0a5c0002028442c0c2f30082216060d4bc097010c022165a830bce00658c0224906179804113b05818352f38086011061781e997
  | 7, 1, 6 => 0x308083c110b030bce02089d82c0c2f205c043008858185e46380000300883012295001b804110b030bcc0218058185e188a5c000218044180901b6a8043008858185e700008601e0883012c0218058185e0a0c5c04e618058185e18b80afe3008d2c185e7010442c0c030d4bce02180442c0c2f4f9c60110b030bc1414b80000023d84418095
  | 7, 1, 7 => 0x10442c0c0317902e3008858185e090a5c00020885818272f3000c2020b030bc316010c022162f02424e1a180442c0c2f0a5c00023d8442c0c2f300004110b0d4bc126580082216060d4bce0218044ec162f049c0000010c0180918a80822160617812817180442c0c2f0a6f4e02218442c0c05179c006108858185e14b00860110b030bdab7
  | 7, 1, 8 => 0x822162f04902c02300c022162f049d600208858185e40b808863008858bc127010c02c0c2f04862e02180442c062f049c003008858185e14b00860110b030bc4a7010c022160617806e026d8c0221606179c34021d0442c0c2f386804300b030bc317
  | 8, 0, 0 => 0x860110b030bcc02180442c0c2f049c3402180442c0c2f3800c20208858185e60000004300883012a02180442c0c2f03dc043008858185e14b80860110b030bc1470139860110b030bce00010c022160624580002218442c0c2f3008612408858185e7a900860110b030bce00010c0220c2f0258057f180442c0c2f380860110b030bc917
  | 8, 0, 1 => 0x4300b030bc316000c022160617852c0218078221606179cc202180442c0c2f380860110b2d4185e70000860110b17824cb0010c0221606179c000208858185e40b008863008858185e7010c0221606018bce02180442c0c2f025c00020885818352f300860113b058185e7
  | 9, 0, 0 => 0x43008858185e6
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
  | 0, 0 => 0x28288a0111001151620046090d792fdffe6dbdb5b6280464900000880110003fffe28046490d7d7fdfffeffca0a228044400
  | 0, 1 => 0x3c3c8a01112035f5f71aef8fcd7d7fdfffeffd151771aef8fcd7d7f995faedd140371ae986c2828ab0151801151620046090
  | 0, 2 => 0x3c3c9a2931383a3a3bf077f007d7d8a0119240101260a4c0e0ffffdeff1d362eae88e5107039292f195e2c9d151771aef8fc
  | 0, 3 => 0xff92ffffe6dbf5f5ff7fffbffbaff239459e4fa2a2ac0546004545d801ba2d3ffff79aefcfcd792fdfff6dbf5f5d53fab9ff
  | 0, 4 => 0x4545dc6b1c360a0a2ac044400ffffde6b1d363feebffffdf6f0000a90140801b5b6ac0566904500dc6b14121b5b7fdad76d8
  | 0, 5 => 0x929288951040ca1b408006490baba239441c0d151771ac70d8ffffdeffbf7fe4a4bd7ff9b6f000075fee6dbca1b408002490
  | 0, 6 => 0xffff8e6b1d363fffeac0566904500dc6a04123ffffffffffffd792880100001151771aef8fc6d6d0e6a1d363fc03fff81048
  | 0, 7 => 0x6d28ff6b55920000084038b27286dab0159a41b5b779aefcfc2828ab0111003fc0379a810482828ab01518035f4bf7fffb6f
  | 0, 8 => 0x45459829383c1b5b7fdac74d86868ab0159803fe4b79ae986cff92ffffe6dbdb5b5ddabbefc2828ab0151803feeaac054600
  | 0, 9 => 0xd7d754feae7fdb5b7fdaffefcffffde6b1d3635e4bd7ff9b6fff28de6b15120a0a008000400e8e88a0119000a0a37bfedd6f
  | 0, 10 => 0x4500dc6bb61b0a0a2ac054600ffffdeffbf7ff5f5d53f830d8d792fdfff6dbca0a0080004004545a99558e4db403fda81048
  | 0, 11 => 0xff45ffffbe3f0f0f2ece5c6e2ffffab0159a43fca228044400baba2394e3c9fffff79aefcfcff6d8a0119243feebffffdf6f
  | 0, 12 => 0xc080edc1c6c01140151a81048ffd7fffe0c362eaebee57cf27ed00ffea04123fc01dff81048ffffffff1d363feebfff9174b
  | 0, 13 => 0xbabafb95f3c9fffffffffffffff92ffffe6dbffffe2a1465914504dc6b14321151771acf0f8babaab9551c0fffebffffff6f
  | 0, 14 => 0x121275fee6dbff3f3ffe7ffe2eded8a0119241f5f6ece5e6f2ffffffffffffd494b315678039292f995f2c9f4f4d53fab97f
  | 0, 15 => 0xfffffb95fbedeeaea28044400ffd7ffff1c363a3a339067c00ff28ffff55920a002ac0502000000046a04123feebfffd574b
  | 1, 0 => 0xe2c9ffffffffd76d8286dab01fbad3fca3fffd5648d4d454f8ae78bfd17fffc70d800ff0001fbedf5c0153f81048
  | 1, 1 => 0xffbafffff7dbc035c0002a9b7ff3cffff55b2001b400006490ffbaffffe7dbe4a4be657cb27ff00ffff14123ffff79ac74d8
  | 1, 2 => 0xff92fffe0452c000000028824d700fdff54923fcf3fffc54c8000075fe44923fffe28046490c3c344c68e477fc03fff91248
  | 1, 3 => 0x7d3cde6b15320a0a3fffd5648ffffde6bbf3f3a2a3bf075f00929275fee6dbc0001d7f810481717103e203fcb0b2ac054680
  | 1, 4 => 0x7d0001fbad9151751aeb8fcffbafffff7dbffefbfffc54c84040cc419e0025a5be6f7cbe79292f5ffe6dbd151771ae78d8
  | 1, 5 => 0xff92fffff6dbeeaeaae5547032828230041802ebfc8e53afb7ff28fffe4592001140006e8b4babafb95f3c9ca0a2ac054600
  | 1, 6 => 0x92d7f195eaedffce3fff9164a7d7dff7bffbf85042e4e58262c0c044c08e403fffffffc74d8ffffffffbf3f3ffffee57efb7
  | 1, 7 => 0x286dab0159a43a3a268fce46f6d00de6a04123fc03fff810483f3fbb3f71bfdf403fde81048d7d7dcffbe7fffc037bf81048
  | 1, 8 => 0xffff8a0119243fe0bfff81149e8e8efc1dfc01140371ac50483c3cbb3931381f40379a81048ff68ffff5d923ffebffffff6f
  | 1, 9 => 0xd700dcfe041224a4bc6578b27ff928a01000034b4be657eb27ffffefc1dfe435f5dd7fbbbff00ba0000e3c9ffcf3fffdd6ea
  | 1, 10 => 0xededffebffff0005c00038bb72b2bab0751874f0f2ece5c6e22828ab9551c0ffff3fffc74c8ffffffeb1d3624b5c0252a9b7
  | 1, 11 => 0xd700f5fe04122eae88e538f27ffe8ffff1d123b7b7ffac74d8ffd7fffffeffffcf228044480fffaefc1dfc03fdb7fffc74d8
  | 1, 12 => 0xd70000eaedffd17fffef8fc006d0001fbad001140002a8b4ffff9a3f393fff3f228046480ffffffff5df6f1c0373b81048
  | 1, 13 => 0xff92ffffe6dbffca3fffc54480000546a04123fdb7fffd76d8ffffffff1d3624a4886510303ffffff6b1d363ebea28046400
  | 1, 14 => 0xff00ffffb61b24b5fc657ebb700450000082400001d7fb9b6f7d7dff7b1d3624a4802500103ff28ffff151200001d7ab9b6c
  | 1, 15 => 0xd7d7dcffbe7fd151551aab8fcffbafffe05120000153f810480000a90150800f0f2ece444c0ff92ffffe6dbdf443fdef9a6e
  | 2, 0 => 0x313860989a1a3bd077e00ff17fffe04360f0f2ac054680ffed8a0119240a002ac044000d7d7880118241f4a3fded5648
  | 2, 1 => 0xff7dffff1d363fffe2a5465936d28ff6bf79b3fffddffbbfffd79254fea65bca0a2ac07cf27ff00fffe44d2ffc03fffc5048
  | 2, 2 => 0xd792f5ffe6dbffffe28046490d700fdfe04123fea3fff91748000054fea65bc0000000000004500046a04123f403ffe81048
  | 2, 3 => 0xffd7fffffeffffc03fff81048ff00ffea04123afafbf1f7f1dff40ffff1c12003fc0003afb700450000182400001d5ab9a6c
  | 2, 4 => 0xff45ffff1c360000000028927ff6dffffffbf2fafbeef7cfe7d7d7546aae3f3fffe28046490ffff8a01bb2d24a49c6538b27
  | 2, 5 => 0x2194e2c9ffc03fda81048ffffff6b5db63f7f628046490ffff8a01bb6de4a4953fa996fd7d7f995faedce0e2ec45c622
  | 2, 6 => 0x2828066a05123fc03fffd5248ff458a01182435f5ff7fc70d82828ab0151800a0a2ae054700adad33aa61ff3ffffffffffff
  | 2, 7 => 0x6d28de6b15120000086510303ffffab9559e4eeae808000400d7d7000008241b5b419a834d8ffbaffff1512000036006c824
  | 2, 8 => 0x6d00ff6be69b3fc03fff81048ff28ff6b5592003fc0006ecb400d70001faedffca3fffd56484545046a0c360000084010200
  | 2, 9 => 0xfffcfffffffa8101220044080a8a8238041c03ffa3ffff7f48e828efc155800101360a6c8e40000046a04123fca3fff81448
  | 2, 10 => 0x3c3fbb3971bdcb0b2eca5c6e0e8e8efc1dfc00e0e2ac454602ff40ffff9e123fffeece5e6f2ed80ffebe6db0f0f2ece5c6e2
  | 2, 11 => 0xe880efc1c6c03fffe68a4e4f03c28bb3951903ffa3fffd76483c3cbb3f71bbfa2a3bf075f00ffbefffff7fbfffa228046400
  | 2, 12 => 0xfbfb67d6cfc7c505040e080e2979710be207fffefbffffdfefe8e8ab01598015d5f71fef8ff0505102a203f3ebebff57ff27
  | 2, 13 => 0xa8a8ab8151c03fffffdaffefcededefc1dfe42fefccef987ff00170000202dfffff3b1e7d9dc3c3000008040fcfeece5c6f2
  | 2, 14 => 0xffffce419f242a2a3ae074f00c3c365d6cec7fb3b3ffa7ffe04545046a0c363a3a3ae076f00fafaefd5dfc0c5c5c00000090
  | 2, 15 => 0xff3cffff75bab0f0d53fab97f3e3ebb3d71b8ffffffffdf6fac7c7ccc79e674000151aa986cbebe8a0111203ffffffffffff
  | 3, 0 => 0xe9e9efc3dfc60f0f2ece546c0ffffff7bffbfbff5ffffab9ffbabaf395e3c9cf0b2ece5c6e0fefefffdfff9c141400a800d8
  | 3, 1 => 0x3d3dbb3b71bfafafbee57cfa700ba000041c0fa3a3bf577f03ffc3fffe8e574f0f2ece5c6e21414b93970b88000197031b00
  | 3, 2 => 0xffffffffffffc5c5040f880ea1212103e201bffce3fffdd66affffffffdff630f5d131ab9bfe8e8efc11d000484800500003
  | 3, 3 => 0x4504dc6b343a00002200440003c10bb396098bffffff57ffb7d7d7f5ffeefffa3a3bd077e000000103e201bfffffee57efb7
  | 3, 4 => 0x4545cc419e2430f0d13023910c3c344428e073a7a7bf0f7f1c7d7dde6bbf3f3f3f3bf077f803c3cbb1171a8ba3a228046400
  | 3, 5 => 0xbebebbbd71f8ce0e08c4106022c2c9a29313830705130a391c3c04bb3930383ffffffffffffff7dffffffbfb1f1d13ba39dd
  | 3, 6 => 0x4444dc69be3800c0c0018001dfdfdfffbffffbffffffe7fff2c2c244c48e4165e5fc6ff8bffededde6bbf3f0f0e2ece5c662
  | 3, 7 => 0xc7c7dcefbe7f70303b7077b00414144428e073f3f2ece5e6e2d3d3f5d7eecfc0001131a190d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc21e00000000000000000000fc21f0003fffc000000000000fc21e00000003f087c000
  | 0, 1 => 0x1c1c0000000000003f087f8fc0000fc21f00000003f087f8fc0000f001e00000003f08780000000ff21f18000003f087c000
  | 0, 2 => 0x1c1cfc21f03838383ff87ff001c1c0000000000003f087c0e0ffff00de00003fffc0f7807030000f001e00000003f0878000
  | 0, 3 => 0xfc21e00000003f087f8fcffff03de1fffc0003fc87c6000000f001e0003fffff087f8fc0000fc21f0003fffc037839ff
  | 0, 4 => 0xfc20000000003fc87c000fffffc21f00000003fc87c6000000fc21e00000003fc87c6000000fc21f00000003fc87c600
  | 0, 5 => 0xfffffcfff040ffffc0f787fffffff03de1fffc0003f087c000ffff00de000000003f08780000000ffffffffffffc0f783fff
  | 0, 6 => 0xffff00de00003fffffc87c6000000fc2000003fffff087800000000000000000003f087c000ffff0ffe1fffffc03fff80000
  | 0, 7 => 0xff21f18000003fc87ffff0000ff21ffbf00003f087f8fc0000ff2000003fc03f08000000000fc21e00000003f0878000
  | 0, 8 => 0xfc21f03800003fc8000000000ff21f1803fc03f0878000ff00ffffe000000000c003efc0000ff21ffffc0003fc87c600
  | 0, 9 => 0xffff00de000000003fc87fefcffff0000000000003c0078000ff00fc21f0003fffc0f780703e0e00000000000000037839ff
  | 0, 10 => 0xfc21f00000003fc878000ffff00de0e7fffffc037800000000fc21e0003fffc0f787fff000003de01c0c0003fc800000
  | 0, 11 => 0xff00ffffe00007073fce7c6e20000ff21f1803fc0000000000ffff03de0fffffffff0878000ff000000000000003f0878000
  | 0, 12 => 0xfc21e0000000000000000fffffffe000000003f087c000e000ffe000003fc000f780000fffffffe00003fffffff80703
  | 0, 13 => 0xf001e0003ffffffff80001c00ff39e0003fffc031801010000fc20000000003f087c0e0ffff03de01c0f8383ff87ff00
  | 0, 14 => 0x1f1fffffffffff3f3ffe7ffe2e0e00000000007073fce7c6e2fffffffff18007c7ff0fff8030000fc21f0003fffc037839ff
  | 0, 15 => 0xf001e0000000000000000ff00fffe000038383f087f800ff00fffff18000003fc87800000000ffe00003ffffffffc703
  | 1, 0 => 0x1fffffffffffffc6000000ff21ffbf3fc03ffff8000fcfc00d80e78bfc03fff8000000ff0001ffffffc0003780000
  | 1, 1 => 0xff00ffffe000003fc000039ffff1cfffff180003fc00007fffffffffffe1c0c0003c0078000ff00fffff0003fffff0800000
  | 1, 2 => 0xfffffffe0040c00000007f8fc0000fc21f0003fc73fff800000000fffff1803fffff087c000e3e300c60e477fc03ffffc600
  | 1, 3 => 0x1c1cfc20000000003ffffc6000000fc21fe3f00003fc87c600ffffffffffffc0003fff800001f1f001e003fc0003fc87c600
  | 1, 4 => 0x1c0001ffbf80003c007b8fcff00fffff1803fc73fff800000000fc21fe0000003f087c0e00000ffffe00000003f087f800
  | 1, 5 => 0xff00fffff0003ffffffffc7030000030001803fffc0f783fffff00fffe0180000000007f8fc0000ff21f18000003c0078000
  | 1, 6 => 0xfff001ee7fffc73fff806021c1cff39ffbf80003f0878000e0e000c00e403fffff0800000fffffffffe3f3ffffc0078000
  | 1, 7 => 0xffff21fffff8380007800ff0000fc20000000003fc8000001f1fff3ff1bfc7003fce00000ffff00de0e7fffc0003780000
  | 1, 8 => 0xffff00001ffffff8ffff80101e0e0ffe1e00000003f08000001c1cff39f03807003f0800000ff00fffff1803ff83ffff8000
  | 1, 9 => 0xff00fcfe000000003c007ffffff000000000000003c0078000ffffffe1ffc03fffc0f783fff00ff0001ffffffc73ffff8000
  | 1, 10 => 0xe0e0ffe1ffff0007c0007ffff0303ff27f18747073f08780000000fffff1c0ffff3fff80000ffffffe000003fffc037839ff
  | 1, 11 => 0xff00f0de00003fffc0f7fffffffe0fffe000038383ff800000ff00fffffe3f3fc7000000000e0e0ffe1ffc03fc03fff80000
  | 1, 12 => 0xff0001ffffffc03fffff8fc00000001ffbf00000000038fcffff001e003fff3f000000000fffffffe01c0f8c03f3980000
  | 1, 13 => 0xff21e0003fc03ffffc0000000fc2000003fc03ffffc600fffffffff0003fffc0f780703ffffff2000003838000000000
  | 1, 14 => 0xff00fffff00000003c007f8fc00ff00000e7fc0003ffff80001c1cff3800003fffc03780103ff00fffe000000003ff87fffc
  | 1, 15 => 0xfffffcfffe7fc0000000038fcfffffffe000000000037800000000fc21f00007073fce00000ff00fc21e00007003fce78000
  | 2, 0 => 0xff39f1b880003fc87fe00ff1ffffe000007073fc87c600ffe00000000000003fc87c00000000000000007003fce7c600
  | 2, 1 => 0xff1cfffe00003fffc037801030000ff21f1803fffc0f783fffff0000de000000003fc87ffffff00fffe01c0ffc03fff80000
  | 2, 2 => 0xff00f0dfe00038380000000000000fc2000003ff83fff80700000000de0e7fc000000007fffff0000de00003f003ffe00000
  | 2, 3 => 0xff00ffffe00007003fce00000ff00ffe0000038f8fff9fff1dff00fffe0000003fc00003fff000000001e3f00003fc87fefc
  | 2, 4 => 0xff00fffff00000000000039ffff00ffffffbf07073fce7c6e2ffff00000e3f0000000000000ffff0001fe3f0000000000000
  | 2, 5 => 0x3dfffffffc03fc800000ffffff21f1803f3f000000000ffff00000e7fffffc037839ff0000fc21f00000003fc87c600
  | 2, 6 => 0xffff0ffe1fffffc03ffffc000ff000000000000003f08000000000fc21f00000003ff87c700e0e003c001ff00003fc87fefc
  | 2, 7 => 0xfc200000000000f780703ffff03de01c0ffffc00000000ffff000000003fffc0f783fffff00fffe000000003f087c000
  | 2, 8 => 0xff21e0003fc03f0800000ff00ff21f180003fc0007f8fc00000001fe3f00003fc87c600ffff0ffe1fffc0003fc87c600
  | 2, 9 => 0xfffcfffffff88000000000000e0e003c001c03ff83ffffff00e000ffe1f18000003f087c0e000000ffe1fffffffffff80703
  | 2, 10 => 0x1c1fff39f1bfc0003fc87c6e0e0e0fc21fe0007073fce7c602ff00fffffe003fffffce7c6e2e000ffe1e00000003fc87c6e0
  | 2, 11 => 0xe000ffe1e0003fffff087c0e01c00ff39f1803ff83ffffc6001c1cff3ff1bff8003ff87c600ff1cfffff1b8bff8000000000
  | 2, 12 => 0xffff03de0fc7c7070006000e2ffff00de007fc7073fce7c6e2e0e0ff21f18007c7ff0fff8ff00000000003f38383ff87ff00
  | 2, 13 => 0xe0e0ffe1f1c03fffffc87fefce0e0ffe1ffc03fffc0f7807ff001f0000003fffffc0318391de3e30000000007c7ffce7c6e2
  | 2, 14 => 0xfffffc21fe0000003fc87c600e3e303de0fc7f8383ff87ffe0ffff00de0e7ff8383fc87c600ffffffffffc0c7c7c00000000
  | 2, 15 => 0xff1cfffff1b8b8f8c037839ff1f1fff3ff1b8fffffffffc6e2e3e300c60e4740003f087f8fc1c1c0000000007073fce7fefe
  | 3, 0 => 0xe3e3ffe7ffc747073fce7c600ffffff39ffbfbfffffff839fffffff3dfe1c0c7003fce7c6e0fcfcfff9fff887c7c007800ff
  | 3, 1 => 0x1c1cff39f1bf87073c007800000ff000001c0f8383ffffff03ffe3fffe0e4747073fce780000000fc21f03800003ff87ff00
  | 3, 2 => 0xe0e0ffe1ffff07c70007800e21f1f001e003fffc03ffffc600ffffffffffc038ffc031839ffe0e0ffe0000007c7c00780003
  | 3, 3 => 0xfc21f03800000000000001c00ff39e0003ffffff87ff00fffff0dfee7ff8383fc87fe000000001e003fffffffc87c600
  | 3, 4 => 0xfc21fe0038f8c03003900e3e300000e0738383ff87ff1c1c1cfc21fe3f3f3f3ff87ff001c1cf001e00038383f087c000
  | 3, 5 => 0xfffffffff1f8c70700c6006020000fc21f038383800300391c1c00ff39f0383fffff087f8fcff1cffffffbfbfffc037839ff
  | 3, 6 => 0xfc21fe3800c0c0018001dfcfcfff9ffffbffffffe7ffe2e0e000c00e4007c7fc07f80ffe0e0fc21fe3f07003fce7c600
  | 3, 7 => 0xe3e3fce7fe7f40003f087f800000000000e073f3f3fce7c6e2e3e3f0c7ee47400000318391d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 446 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 446 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 446 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 446 then wireAt i else 0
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
  | 4 => 5
  | 5 => 217
  | 6 => 484
  | 7 => 238
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeaadd5b0a127d42a115186820ac2ee9203625dfa
  | 5, 0 => 0x48265c8d47a1107b4670534d444c9ddd41c6c859408dc8e73d4072443acf4dfe39da81aa38826a0135a9f015342cf56b327633f631f238c130aaa0a1305d2a4c2ede6f812e778e9c2c264d052b9922972b90a0aa2ae380162ab623282a91a8292a8fae7b2a7a72642859a5b826daeaed2678c45624a17e792401168b22fb270220faa1b4202ec10820216eb51edf2ca31d6c3e291ca085f31bcb93a61b7f6aea1b435cde1a5ea0ed1a30ea551837172914bc6d04145c9532139a35e213780747133fd84a132b0bf212d8d9fc126a5c4410007c360dba0b6a0d83ad9a0a366fa90898aa5f0801c208077d585e0677820104203abd03ebfda903d0dccf0131cfb8
  | 5, 1 => 0x9989b5e598e9c7a596fcf4669573d2b494c9972d93ecee2492affae89256819991917fdb917ebd198ba3f5638a15d36389d404ce8836339f87f2b89e877b9eb886a510da865f9bcb84ef965f84eb2cc7824557247f8f85d87f1e1b957c3295c079d37fba78db863e76ef331375f997e273a884ba7353a525725b04ba6eb427f56d4403736bc9c1f2682a1d1a65407edf652cd86364be577f633858bc62e44841624575a361a0d230615a986c6024b1ae5fee897b5c9ed1f15c84cac65c6a37585c2557615a086e465630f669558f2f39557e00ee54c4c6c9546c3e2d50f1756e505226d04f01a1134e46f27b4ce5bee64c5022714b71b6cb499aa36449473ab8
  | 5, 2 => 0xe23f54aae1acfabee154f9dee0be085bdeccb333dd4afcb1dcd821e8dcc6294ddc76e807da843b9ed7d593ddd656d912d4d49d54d2c968ffd25ff2e0d081d829cd9786b4cc8506a4cbd85e60c9214791c85a74edc82c5499c799d846c78d05fbc5ac24cbc5a8f727c4f658c3c4658116c419e356c202106dc1cf1d6bc11dc2fdbfca2759bfa4bbdbbec687a3bdd13aedbd6a1222bb648d70bb585842bb1b1563ba65fc23ba11a25eb7b93c48b5e9fe74b4109e6ab344d77db03353ceaf5bb925ae713301ae370272ab25931ba923f4fda7d5ace1a5f038dea5072169a25874699ff1348e9e7333289db35e819c4769149c0078bc9bf5c8a69bf4b8ca9af11b5a
  | 5, 3 => 0xff84cb52ff6b6f4aff68c956fef544dcfee0ffd2feb967b0fe55f63efc9672bdf9ea4aa3f9da230bf9d9a0b3f7b06e6cf6b5e657f5ec4172f3c88c02f0411da8f011faaaecad513feb6f35b3ea7b078dea0dc7c0e633704ce525de3ae4b67aa7e2fb6227
  | 6, 0 => 0x1c3aa0551bd925a01b27cb321ae554351a6ff7b119f53fd919e4552118a99743185ae16018336cd5181f27cb17f4260017d0e5d917941e371783d36c17735222176b194f1658ec5615c6db6115b7684e14158421137d82cd13184b0412ddbdb212a155e4108d2ef0100729f70feca8e60f7702370f6d94390d0994b80ce919930ca4f57c0c76b2fc0c39e7af0c25d6200b263ab10aec4ce70adbf1ee0a1acef2097f45a1095022a3092196ab088b9c3707edad390740f97806b6b95905eb79380573298d0567fa5104e270cf04ad5dac04810680040dd7f503ebfda903b92f86034befb903413e1502df2a7202a211ff02605cdd010c7f3d0045c7620018e018
  | 6, 1 => 0x33c09720336f124e332ee49d32dd01323264c250324d2431321d6d113213b27031cf1e5b314bd999313ef8cd3031d7e82f800ef02ea73a1e2e826b6f2e546dc02ddba6402dd0a5b92dc0a9612d9b2f782cd85ddb2c6933eb2c1701f52bf0eb492bed8ffd2baecc1d2ba8843d2af5099f2abba31129676491295e1aff2897eda127e1f9eb27bf8f0327bc39d027a98b80274f1c0d26f8336326c64a95268f0ed92640d43825cf150225b7528e25b4a13725394cb824dbd02224a17e792436a8c323a80e4423a42b1a22ea3d4d22c7b9cd22662b672256efe022142c4e21d6d258218bc208213fea01213c01ce20d47d191f57be5a1e1e0a931d5e62b61c9cfb9a
  | 6, 2 => 0x51c091fa51971a7d5141f5704fcce5404f35fa214ee8180e4e46f27b4dd266594d6b1d644d0678c84c1fe3e84bb45bef4b3060ba4b0a9aa64afa1a654af29064499b5245498bcea34872a694481c977a47b5b69545d63c9845ae052b45a5e830451ff01f451052f14421a80f43cfd02243b89a5d43b2814c4366102c4197cdb1417ae7e7417783b840e6ca3640a279c0401d90db401912e63fa021c53e7ef5103e13e3863ddfa6723d4cb9023cff44a43cbf9d843c710c733c5f169c3c46c9e63a38c9ad396e01d0395f96ae381d549c381475cb371fff3136d5c28c36aa662235b5318635389f97350fd96034f2dc2534bd92e334b11bf4346da5d1341744c1
  | 6, 3 => 0x73ec8545736c3eab72141cea70ef8faf6f6f1e626f18789e6ecd57326eb29c216daa66266d4ca7b66cb894ad6c9d1a906c69dcbf6c5f6ecd6aca05646a2f9d6769db693d69d48a4a69c48bdd69904ec96872a5c3683fc90c6821124f67d3572567851a74670fc654658b513c658449736539ae4664a6682a649995fc6335b283630468a662d8cb5d628562b1623e67b761c4a0626164848661113cc260df387460c081b760bddffd605505355fae7b465f7c47355dfc13535dc45ac75d3edab75b04f0525a61034059cbf0e05803c4595697767c560db18655d9747255a7337a5589f6dc54eaa83e540d75f7538b28a7538a35da5358b2d952b0dcc752b0740e
  | 6, 4 => 0x93b43f22939b739d9345e4c79311a7b39219ae379134f1ca902d5b0c8f37bfdb8f3109f98ebd61c68ea050778e95d4808e60f47e8dac75af8d6f44c18ce6acb38c9edb308b992cb38ae51e3789c68f3c87f24fee87a35f9c86e4401386822b6c858ef5c184a66a06849b569c8463aabf83dd471b83afdde782ee7a5782e8d42b821a055681c30aa881684513805ffa4b8041186a7e7ea6d87e6b005c7db6f1e07d7e17737d303ff77c7680b57bba71227adefa297ab3aac97a98c0657a72ce587a4f292679d37fba792cb174791e54c878c1b50e78101b43780584f976c3c04676bb42fd765302887632d04d75a85f517575e861752ffb56752d390574005eee
  | 6, 5 => 0xbab64ab4b9653685b9642899b95247afb9339278b92f5c87b8bdfbc0b8869db1b7b15b21b77e121eb6f1867ab574c2ceb53ea0b5b533f09fb532e0c3b491d6f9b4667721b45db154b227ef9eb1277991b06f5973b03f79e6b03b1c5fb02a2632afecda51aeec267faeb1faadadcaadadaca8e553ac8c203fabee22e1ab94a992ab28cf69aab9a7a6a9d1f73ca8255610a76b1979a7563ff1a74a3051a672931ba5c56fe4a5ae5c2ea406231da3d72f34a2deec37a25874699fe338d39f7b15ae9ed629319e2dbe589e2954c09dc2f0869cff4ebc9c029e899ba41e079ac920f59a13d356981a8516980c547b977f600c96fcf46696a554ae95cbfc559570bdb9
  | 6, 6 => 0xe5a9098ce5168659e438b280e364c293e2c64f63e276357ee25f6f8ae1c91256e16a7c92e0cb2df4e0be085be0171f78dfaab5f4deee780bdec552acde3480bcdd580b4fdcd821e8dcc9e4eedb697e22db403866da5beaf6da3781fdd95dd188d9084f52d7dfbf60d74c0697d6a83a1bd5aa854cd46837c1d4593d5cd2c398f2d2b5b550d18febcdd176183bd16e1312d0ec7263d0d798dbcfb5c537cdfd7ed0cc82ff76cc604521cc18e9bfcbcef0fac9023741c802f5cdc7c9b92cc7752a6bc6b0bde5c6322939c5f9fa3cc5335673c474c93ec31cf32fc2c83961c2621cf6c23e390cc20c9bb4c1eddcc9c19bde00bfca2759bf2e60d7bbf45ca6bb969c62
  | 6, 7 => 0xff2d6763fe665da7fdf4a2a0fd409424fcdcb03afc5e61f4fc398a20fb8433eefb355fcffa9321d7fa308de2f9fc3054f9df135bf80adb2cf68924aaf61649e1f6045146f5249fbaf5010184f478866af4757b43f3c26397ef502352ee15e70fee12c54ded41d198ec6205c1ec0790f8eb9e1ad9eaaf8350ea4a55dfea089ef3e9c00022e989b9cde6d5aeade5d40b57
  | 7, 0 => 0x3a7a29c7385db809375c328c35db23933578c84e33227d1a31b30d7c313507a630b17a1b30a941482ee5f83b2cbbaac62b53794828b52a302563fe1925029ba3242a74e0241a19e72358f6eb212bd5321dbf2e791d4bffee1c91f0b51c8eac3c1c7f660e1c1d526b1c02e4e51983ef5b19570811189246be186b8f5c17a485a017802805169873f5167ebc1d161ad833161a6e1f14c25be7147be17a147387c81444561113cb5eb4131d3b54122bc8a911f546a61038dfc10ff3ab090e62c7b30db6ae630db3a33c0d359d660d16e72c07852a5a07540f0806d33f7405a02dba0451cc9a0402104d03edab490346c6ec02c7e1c60122554d00e84b5e0018e018
  | 7, 1 => 0x773a3b4c76bb42fd739f2b396f4bd97f6f1f7e7a6ee55b736c96dad26c4c1a4e6bf88c416bee9c076a801d6969c48bdd69904ec9690b0d3968e6a6606874221a67851a74673423ef67108e52660e5a6c655e0be16448c29f6438425e6430b85d63ff7f4761b0ce8d5eec2d245e4e7aea5d3edab75bcd8fcd5ab5abb15a910ab55a24f22f59bf3e13595bb8d457520b7f563d6c9d55fdc57d526f455b51529dc44ef3597f4e31041e4def43ed4dabcdca4cfebf194b8b4c2a4b5b950a48e4e5c047e56217479295b9470ecdb246d95771452bb7f64433319842a809fe417783b840fd5c89408d44064004728e3ef2c9303ddfa6723c05e1c63ba453603b9517d9
  | 7, 2 => 0xb40748eeb351fb4fb227ef9eb158ad0fb14a7c74b0bd8805b0b62913b03b1c5fafe37ca7af0a244eadcaadadacf2671bacd99b96ac840cc0ac584a90aa7319c3a7de7870a76b1979a6ea9da8a5dd0329a4234630a304b735a0e18795a022680c9de491ff9dd97e959da1d2b89cee05e09c26fc249b582d4f9b4c7f429b0132a198fd6fd7981a851696f519d9966e67f094f8991b93b0f6519311a7b391ffdd079134f1ca8ff96af68f70f8468d2aad3e8a2db7a88863d05b8856a097868acfaf8614c0f085db428985a804b8859d96c684689b4d84013fe7831991368302b3d6824ebd768128f3f37ec979357dd7bdf57dc3c7c37c42909f7b7c8fb079fc07f6
  | 7, 3 => 0xff123350fe665da7fd76da79fd409424f9fc3054f9554771f80adb2cf8037aa5f61649e1f29bf981f08a2e90eee8ad45eda65fbaec01c0ebebf3dd49eace13c6eab44034eaac3b0bea2a9a5cea15c0d4e8f3ed30e7311744e59e6d1ae50d18f3e0171f78dc5b1b28dc06615adb7c6105db2c04c2dada05f9d271ba71cda49f1aca65a18ac708d5a6c5e70d4cc3101f35c0a94172c09467eac088584abfb0bb14bf0397ddbd15572dbc1d1430bb969c62b8b93da7b6e02c80
  | 8, 0 => 0xf9554771c708d5a6c0a94172b158ad0f8ff96af68302b3d61957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1aa401008011420080000209004020032008200000aa40100800c52008040062100402001508020000200401008010d200800006a900400004040820000100091000010c20080000a221a400002000e2010022a4010080016200800000001020400410802010002c4010080104200800004000c40200450802010010007100000800188000000000002003240820000000400810008004880400621004018443480300
  | 1 => 0x212041008000804880000000142000015480200001aa04100000c12008040024810402000000e10100000010808000004840400000000000000006100000004008000000018404000001420200000021000000007080000000204040000024200000200e20100000000010000002040000001002020043480201001a8401000010520080000829004020042008201000a84010080000310400008a9004000031480200
  | 2 => 0x30480200001002010080101200800000400c40200020482000008240100000160208040040004400002048020000000868800000802880400409004020042008200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20200000
  | 5, 0 => 0xc0c8120444182203c18e163460b040448a06044880e041860214203
  | 5, 1 => 0x258982020c9972a589960218a90202458b021ca862234102284c88d
  | 5, 2 => 0x20685020c0c1832a0c98b160c4012a0c6832a5409926583982038987
  | 5, 3 => 0x1c08106162c1030654f0e0674703025411c163419b0434180122c306
  | 5, 4 => 0x16781a30634a96440c1a106185831658d131a04b09400cb03124c19f
  | 5, 5 => 0x29c4824a98981120858b0408496200c1164a24589480c1830c04183
  | 5, 6 => 0x3201c1060608d8d06540831c2d4090604d130638487
  | 6, 0 => 0x5cd02835ca59a90ac8a850cad8ab60bc1a252b82855ab14ab0aad529
  | 6, 1 => 0x720c1b156a81b86ed9a3566d98b366ad493160d5a360d4aae020c285
  | 6, 2 => 0x1ac5aab668948362f0aa976cd9833ccd48366919af54d41ab2ae9113
  | 6, 3 => 0x6ad5aa1c4d4b37ca85a904cd4830a254830a8992b26ada8354f54ae
  | 6, 4 => 0x60a44b37ed9e8566d55b352554b76ab9c3554ad4b652b5e836c4d48b
  | 6, 5 => 0x86a41aa52b548986a832268b84c270ba0b864f602a1c957b4563d5b6
  | 6, 6 => 0x5cb57a90a894c37a1d5ad5ccd98544a55a95c5828652a42b052cc18d
  | 6, 7 => 0x6ad49656cd5a944cd49066a59851aa59b56f0deb75eb99b364c4129
  | 6, 8 => 0x6609a8354d9a332ccd5b356ad6a906a428e5cad4ab5c541a2160d4b3
  | 6, 9 => 0x2ca408556cd59112a44ab42a553220d1990680d03856581165608193
  | 6, 10 => 0x57181b1663018366adc2952a513356d9a8e86d95b32ccd9c5520e205
  | 6, 11 => 0x2ad4ab26d59835619a8564b55ab52542b30e142b354cda3306a82ab
  | 6, 12 => 0x66a599a02a419068a47331015e430a2c10e932132d8e0d9815289985
  | 6, 13 => 0x98d99b3566e18e64c94a930183ab68cd58e44ad14b0a1c0ab06a61ca
  | 6, 14 => 0x507d78652c85855215ab544194b30e155876cad4b6645998a86a4286
  | 6, 15 => 0x4cd929
  | 7, 0 => 0xaa828554d1b0568a42ab64a9ab46abd7ab5abc2856ad61b50aad529
  | 7, 1 => 0x56ac2ad0aadebd6ad58ab7a895ab0ad42b50a155a97015eb50a142b5
  | 7, 2 => 0xaac2b56a155b50aada8556b42ae6aad92b5aadea956d42856aada85
  | 7, 3 => 0x6ab82c356d1ab36aad5b36ad57050aa992e68159056215a850aac2b7
  | 7, 4 => 0x6ecdab56a1428566155ab86a9ab552e1a850ac55b57ac5ab60a142af
  | 7, 5 => 0x6b0c2b56ad5a8556d59c30a895b564cc2b86ae15b56ada1b65ad5836
  | 7, 6 => 0x6a15a8544155ab0ad54b56ad5aa25a15ab556ada8556ada850a15aab
  | 7, 7 => 0x1a336aa42850abda8544ac2b5
  | 8, 0 => 0x56ad5a856a15a85
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 132 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 132 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 704 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336))))) (range_split (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416))) (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512)))) (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))) (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688))))))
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
private theorem z6_960 : ∀ i, 960 ≤ i → i < 969 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 960 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 969 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464))))) (range_split (range_split (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576))) (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)))) (range_split (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 396 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 396 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 29 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (5348108321128703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125969__k10_aux

theorem PEqualNP.Outside.V_meta_125969__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5348108321128703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5348108321128703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125969__k10_aux.upper, PEqualNP.Outside.V_meta_125969__k10_aux.lower⟩
