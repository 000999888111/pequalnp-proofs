import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125981__k10_aux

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
def goal_23 : Nat := 0xacaca0a0acaca0a0acaca0a0acaca0a0acaca0a0acaca0a0acaca0a0acaca0a0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa0f0a000a0f0a000a0f0a000a0f0a000a0f0a000a0f0a000a0f0a000a0f0a0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xc0cf0000c0cf0000c0cf0000c0cf0000c0cf0000c0cf0000c0cf0000c0cf000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfcfcf0f00c0c0000fcfcf0f00c0c0000fcfcf0f00c0c0000fcfcf0f00c0c0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f0f00000f00000f0f0f00000f00000f0f0f00000f00000f0f0f00000f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xcacf0a00cacf0a00cacf0a00cacf0a00cacf0a00cacf0a00cacf0a00cacf0a0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfcfcf0f0acaca0a0fcfcf0f0acaca0a0fcfcf0f0acaca0a0fcfcf0f0acaca0a0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0f0f000a0f0a000f0f0f000a0f0a000f0f0f000a0f0a000f0f0f000a0f0a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcfcf0f00c0cf0000cfcf0f00c0cf0000cfcf0f00c0cf0000cfcf0f00c0cf000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcfcf0f00cacf0a00cfcf0f00cacf0a00cfcf0f00cacf0a00cfcf0f00cacf0a0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 5), (2, 18), (3, 7), (3, 19), (4, 5), (6, 7), (16, 18), (17, 19), (17, 21), (22, 18), (20, 21), (22, 23)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 6, 16, 17, 17, 22, 20, 22]
def r2sG : List Nat := [5, 18, 7, 19, 5, 7, 18, 19, 21, 18, 21, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284115374597]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0f62b01
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000cc00ccf000f0cc0000aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a2ee30a0018d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcaaeed35acadbd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (4, 12), (8, 12), (9, 13), (28, 12), (29, 13), (17, 21), (20, 21), (29, 21)]
def r1sG : List Nat := [1, 4, 4, 8, 9, 28, 29, 17, 20, 29]
def r2sG : List Nat := [5, 5, 12, 12, 13, 12, 13, 21, 21, 21]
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
  | 0, 0 => 0xf8278d9ad1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe007cfffd3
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
def pairsG : List (Nat × Nat) := [(2, 18), (4, 12), (6, 14), (8, 12), (10, 14), (10, 26), (28, 12), (30, 14), (16, 18), (22, 18), (24, 26), (30, 26)]
def r1sG : List Nat := [2, 4, 6, 8, 10, 10, 28, 30, 16, 22, 24, 30]
def r2sG : List Nat := [18, 12, 14, 12, 14, 26, 12, 14, 18, 18, 26, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701958156]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeb31bddd
  | 4, 0 => 0xe17a4c91c84f0f7169d5859a5863723630321bdb
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a8a8a800015556a802a80505050508888000155540002828280044444444
  | 0, 1 => 0x11111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2540425484257445406425434
  | 5, 0, 0 => 0x25404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaf703fcf8ac6a80fc0ac0ab5
  | 0, 1 => 0x54a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0decfe0def21f210defb5
  | 0, 1 => 0x4a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 5), (2, 18), (3, 7), (3, 19), (4, 5), (4, 12), (6, 7), (6, 14), (8, 12), (9, 13), (10, 14), (10, 26), (11, 15), (11, 27), (28, 12), (29, 13), (30, 14), (31, 15), (16, 18), (17, 19), (17, 21), (22, 18), (20, 21), (29, 21), (22, 23), (31, 23), (24, 26), (25, 27), (30, 26), (31, 27)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 6, 6, 8, 9, 10, 10, 11, 11, 28, 29, 30, 31, 16, 17, 17, 22, 20, 29, 22, 31, 24, 25, 30, 31]
def r2sG : List Nat := [5, 18, 7, 19, 5, 12, 7, 14, 12, 13, 14, 26, 15, 27, 12, 13, 14, 15, 18, 19, 21, 18, 21, 21, 23, 23, 26, 27, 26, 27]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [34218524869893]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 8
  | 5 => 44
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8ad023ee75bee36becae12cb3ee9539ac958529a62934726ba382cd371d78b2
  | 5, 0 => 0xfdc6f0aefcf9f456fc66f20ff2eaa4bbeea19148e5db76aae52543f4e3d6c47dde2a5e55daff2ab7d783507dcd39c9f0c685a607bf55ea1aacc34811a7ae2369a3a4acb0a1e6fc1e94cea32384a75cd07f95d5887e6dd5ca7de578b179cb10dd761988346c05b0166ba382cd668df7d45e2e0e30584d6a3b49a89f2445f78a1b435fc70c3facc3b93fa539e5333f58b33333773127b9bfe12657fdb82515df971a7ec36013737d600c9385de07433e02
  | 6, 0 => 0xea902df2e39fa026e269044ab41bdfa3aacb8ff0aa9f924fa78f0814974979bd92b4184b723d966c67614a7962f72036599be9b2564c9356317ffe71258c480e090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcf0f0f0f000000f0f0f0fff00ff00fcfc0000f0f0f0f0aaaaaaaa00ff00ff
  | 0, 1 => 0xffff00000c0c0c0ccccccccc0000ffff0303fffffc00fc00f000f000ffaaffaa
  | 0, 2 => 0xcccc0000ff0fff0f3333000003030303ffcc000033333333fcfcfcfcccccffff
  | 0, 3 => 0xffccffccfff0fff000550055fffff0f0fcfcccccafafafaff0a0f0a000f000f0
  | 0, 4 => 0xffffccccffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10204b40ca08140c224142040c241071814103045410308140c20404
  | 5, 0, 0 => 0x3c205201440c234153c234161440865c153d608d054f1020555111081314f10205454c408d054408148c53d1282054f34114053c40c2054409004c53c4045394224d04c5
  | 5, 0, 1 => 0x1025c1315c10634153c9341154f11b08153c408d694f20434553c41c2054f0895c1508d040314f10240153d6341154f20409753d1081014f11704550040c2050f10264d5
  | 5, 0, 2 => 0x3d1089054f097040520408d314f204442510d045314f08905253c4441154444308153c435a154f20409253c408d754f1014855
  | 6, 0, 0 => 0x84f10234163c4086341600408d04c580f102341600f111081570f10234163c4442341600f102052500f089341500f20408d53c408d04c600f10d04553c408d045600f1025c153df10234163de1023416
  | 6, 0, 1 => 0xf08d0405
  | 7, 0, 0 => 0xf1023415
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
  | 0, 0 => 0xcf8f03c33e3c0003070fc3fe83ff00cf8f00033e3c0f0aa6ac83417c00ff
  | 0, 1 => 0xffff00000003c0ecc8cf3380003fff3070ffff283fc00ca0f0003e9bff0d
  | 0, 2 => 0xcc8c0003e9fff0f33730000c1c0301fe8f0000cdcc331cf8ff3fb3233fff
  | 0, 3 => 0xfe8fff3bfe3fff0059003cbfffc0f0cf8ff33ae9ebf0fca0f000016000f0
  | 0, 4 => 0xfffff33bfffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc3d00000f0b0a02bc03ffa0fff0a0283d3d7f5af6ac9743fc005f
  | 0, 1 => 0xfff0a02bc2c280afcbcf338003d7f5000f5fd7c03ffa0000f5e83fdbfffd
  | 0, 2 => 0xfcb0a02bc2fffaa034000000000000fcb0a0280d0c331fffffffff2fffff
  | 0, 3 => 0xfcbfffbbfd3fff50090000bffffffffffcf33bffeba5f0f4f5fd43d00055
  | 0, 4 => 0xfffcf33bfffffaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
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
  | 4 => 4
  | 5 => 39
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcbb43b879d5245e7616eca2b4cda0ae4
  | 5, 0 => 0xf2c4d105e05b7550dc94bc9bd523cb02d48ddcfbd33acc35d24e4f26d20dd439ce52c4fac12151beba88a8d8b9aca26ca9e72701a06ad9ad9acea3769190b72b8bd61a66887f5fa96c6f13c16808ddca5f84236f5d13b24652b9fb644f6731104aa0e6ac472e25f7433f097039c3c0163966289f32db405e2f7dd14f2c9fc7a7274b45cf1f16380d142c985d0fa1dedc0ab04b0908669b7e004cc024
  | 6, 0 => 0xd5d7a2ceceef2316c3e14ac6b98e8086b762f0af9dcd98c68fd54a877f5dffb97f26f0c7569c8b9034b0cb8f2c35619121a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8404008410100018404000a1010000000000c0101000384040041101000000080000001003104034041201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100
  | 5, 0 => 0x3777954764b7a7739832717336253432
  | 5, 1 => 0xb82783a
  | 6, 0 => 0x7732232327222223222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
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
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := (range_split z6_0 z6_16)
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 4, 5)] (by decide +kernel) (by decide +kernel) low_54

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (2, 18), (3, 7), (3, 19), (4, 5), (4, 12), (4, 36), (6, 7), (6, 14), (6, 38), (8, 12), (9, 13), (10, 14), (10, 26), (11, 15), (11, 27), (28, 12), (29, 13), (30, 14), (31, 15), (16, 18), (17, 19), (17, 21), (22, 18), (20, 21), (20, 52), (29, 21), (22, 23), (22, 54), (31, 23), (24, 26), (25, 27), (30, 26), (31, 27), (32, 36), (33, 37), (34, 38), (34, 50), (35, 39), (35, 51), (40, 44), (41, 45), (42, 46), (42, 58), (43, 47), (43, 59), (60, 44), (61, 45), (62, 46), (63, 47), (48, 50), (48, 52), (49, 51), (49, 53), (60, 52), (61, 53), (62, 54), (63, 55), (56, 58), (57, 59), (62, 58), (63, 59)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 4, 6, 6, 6, 8, 9, 10, 10, 11, 11, 28, 29, 30, 31, 16, 17, 17, 22, 20, 20, 29, 22, 22, 31, 24, 25, 30, 31, 32, 33, 34, 34, 35, 35, 40, 41, 42, 42, 43, 43, 60, 61, 62, 63, 48, 48, 49, 49, 60, 61, 62, 63, 56, 57, 62, 63]
def r2sG : List Nat := [5, 18, 7, 19, 5, 12, 36, 7, 14, 38, 12, 13, 14, 26, 15, 27, 12, 13, 14, 15, 18, 19, 21, 18, 21, 52, 21, 23, 54, 23, 26, 27, 26, 27, 36, 37, 38, 50, 39, 51, 44, 45, 46, 58, 47, 59, 44, 45, 46, 47, 50, 52, 51, 53, 52, 53, 54, 55, 58, 59, 58, 59]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872783109]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 139
  | 5 => 780
  | 6 => 833
  | 7 => 290
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc705e2075cbd9216
  | 4, 0 => 0x7838bf6a73f4019373aa38cb739cbfb671793e1f6bb674a06686ae3465a15baa5f96209c5daff67a5865b53c5722dd6f55c91520555d3afd551470e2531aada052f8823c52a2ebbd523cd2984c988dc94ae72caf49c0fece48e3540a487dd3b947ba80b94613fe3343ed9987438ebbc64344c22b43322e7d416cc7773dda80653b22c2593b20924137e50d3c34708a7e343c3a1b3185c14731646b6c30be7a752e18f1ac2d8bf90e2c9fc57929fd7976276b1d0227425e2726a2107725c58fb725962987244f11cb1f39066d1ae51be4186d18dc1746241914cb56b513a3d1f90f9931fc0d8e879407a2f26204329038031db2eb01957f7b010c3cca00735011
  | 4, 1 => 0xe5943cdde5891e6ce1beed87df16c6f8dd1c4164d9f783b4d99d2b15d94361b1d785fe8fd628a857d5171aa5d31c8945d1936eb0d14a6f98cfc12046cf9dc5ffcdf2c28fcd59bfc6cb317310cb03b3c5c85a2e50c8415ca7c561ce88c46b0854c3a3409fc27a7b35c20132cec188e892c0f68596bbcca68bb84390ddb7f35d18b742c59fb6ad9763b3280b8fb1b82a92b05dbf19af83a6ecaf46a56da9ad60d6a542b5eca4c530dca2c45aa39f1ac2549d00c7699c8607d19c5cf0ec9b2736f79ab62f6f9a1482ac9787488a9040615d8d9237e28c67ee86897bbc2f88455b9d8477a861840d71de83770b60831750b282e0cd2a7c97903c7aaa448f7984eea7
  | 4, 2 => 0xfe68d385fe680179fc581031fb7d3842f81a8ffdf712265cf2ef9373f141b7faf0998772ef86559beb1edd4a
  | 5, 0 => 0x13401bf91335253c1310cb4a128ffbb612540e58112cbb9b10e7abc7109be0041075b35d1072309a10000cb90fac68790f458be60e8ecf7b0e251ddb0e141f760d8e87940d518af50d213aee0cb8daef0ca3b5de0c83a1b70c2c87a70bac36d10b52c93c0b44a1ac0afad8e40aa2dfa50a81de8a09199a7e090ec16708fc4ef808698a960858994d0813a3d5076778fa071db0320714ea6d06f8577406cf064906848f1506774cd60638b831060cc97b04df4c6b049d7e26048326430446f7ad03f02cbd03c036e70305bbf90268951e02572ae3017ea798013851f6010c3cca00f0440600c8ce2e00c05574006fc0240058c04f0048c73800215160000ef787
  | 5, 1 => 0x26794168265ede5c2596ffe12575e14b24d9793224cf9e8b24582a8f240e61c723b88e9f239f8c06239563c9232083df231517c022d6328a229c18b62279928a226ed2e9225d938f223b785f21e07849218455272132453d210acf6520f78010202215df2013626b1fdb65ed1fb174da1ed87a071eb625ce1e3a62ef1e2b055e1d96af261d3fefb51d2718ed1d0fb2541ce83c7c1c8a164b1b61d6db1b3a61031b1c5e641b0690911aa6838d1a92307b1a69a40c19fa6cf719a6747c197efea41962c7031925c91218f259a818ccad4217e2de6d17d76cc91780e9451697d3d2168c7b5a16544491158cd26c1586c5a4156dbfe71525270d143d947e1437f2af
  | 5, 2 => 0x39eb35353998e103399456383991db05393b4b4d3928f49a37e50d3c37ce3b7737acf99e379fa548377c4b0136df5046368d2c463653789836121f9234719ada34708a7e340a9cc833a4268a337d2cef3344f626334461af32e238c732c36f0932ae5d3c328e39bb3277d71032593bae3224060831dcdbce319b9b6b316e060d314e1a893038b3522f2c8fb82f29a79f2e9aae5e2e87dd392e8148ca2e29a6d62d87fa132d3dd1cc2d165bf42d003c752cfbb9382cc2c5182c498d562b81c5a12b7f81102b6db0962b65292d2b54b4f62b1b29402ad739f429a24ae329676d942860aa82285dee2e281a54e0278bf5b3273824ab271aee2b26df7f4626a21077
  | 5, 3 => 0x51627d085159c0dc513b073050f4437f509ab980505d0c0c4fe5ae984fbe38c04e9e377e4d67a36e4d5b44524bbcd1494b9325d44b8b5ff34b7351704b378eeb4b1a586b4ab63d064a9a91894a86c7194a78aba84a21af7e4a0ac14e499d72894995435b4994076c493a72b5487dd3b9484416894812bf0b47f591ca46e7a240469b82f6463230dc457b4f4845053ac544ddc4ed44803795445bca6043a7845b42ba1cd441c438e4417bb017413ecd224131b2ca4121e6b33f9b02bc3f8cca4b3f866c973f7272683f5450fd3eeb75963ed918c73ec3ffbe3d20d83d3d1bca0c3cf59fa73ccc17823c4fc2d13c279e1b3bab64293b7737453a213fdc3a202b9a
  | 5, 4 => 0x6756a38e674fdc8866c7760265afaf4b658f2ecd658de3876516e870643695336401a7cb636c8e1f62c294d4628d67136263a09a616639f6613b354d60dc508c609f0d0a6056f63160339b245ff914ff5faace695f7e27e45f42b9375ef0ab5e5daff67a5d93c0785d50d2a45cfac6045ceca8035cb1a1e15c8536125c188d7d5c15f69c5bdf2c2e5bdeaacb5bcda5b75b7e6a505aad72095a9b29cd5a57814b5a1189d259a58dde595cc2aa590608f258faea8158780c7456986e82566d834a55f2bb69559e1dda5569f1ba5547b9c755067ac554beed0c54b2fadc54a495295469fcfd541d985753f6227f53dd9f4853b723745370e0b352556f5151937c02
  | 5, 5 => 0x7e31fe337dea53cf7da676b67d1356a97cf405397cf12b457c357ba17bef25ff7bed4d147beb14577ae8b68879f2b97179b814407947240778396bd377f66d9d7777b6fe76b8acaa769136d27667896c7643ac777579864d752c166075074b9074dfd5b87457eafa744b9e8773d227527380cfbb7313c26c7311f3bf728af6ed7259b69f720823dc71da9f9a71b329c2715aae9270341d146f8177646ef12f836e9e206d6e20c53e6daedaa76d8764cf6d2ef4086d2ad7866d13522d6d12ccf46d12a6076cf61bad6c13cbaf6b8ce6586b6570806b623a7f6afc37ed6aa97ca76a439c8c6a31326b6a0c0f7869cb5175699c1fbe68eac1cc68e645f567923078
  | 5, 6 => 0x9189b71c9173fa3f915a5308911f6fd590a9bf9a90a11dd5904681b1902493f08f8271a78f6fd6bf8ed101598e8095798e62c6758e5ff9d18e25cc448d926fd68ce5b0358c8ab01f8b81e4288a859dc38a11d8ba899023a48982b1dd89494c7488ec1fa388455b9d87a89f8387344e2187159e0e8701d51c868cd15386630ada85fb75b585ef4f9c85b1aced84b52f6184a6c08383f0e36d83bf95d78376e5188372f17e83215b5982fa906782f9cd0282e24efa8255e9a48245d938824574ee82283e6e811b867880a38358809602cb8055c4b7804645888030fd7a80134a537f7f3d8e7f7d59de7f6f83ba7f54522f7f39fa4c7ea442477e59740b7e56eb8b
  | 5, 7 => 0xa3738420a37213a3a301475ba2ff1743a2c31d39a258de4ba2316873a230841ea20cc0bca1a5e0f6a17e6997a1301571a0b2d384a045cf629fea7e979fc3923e9f9d8f899f900efc9f2ce9259ed834579eb4d49e9e6f62a89e47735e9e28acfa9e1420749decaa9c9dca57ac9da2e1d49d2c0a649cf20a649c64cb759c1f8bb39bf5d7dd9b22e7499ab42a3c9aa7f51d9a6e53049909983e98acac069892c671988b1002987e51339869220397f6c3be9770a613976cfcee975738ce974587169707d9a296912a52967da83796078e1c956a7e10952078159502c82894a1a67b94949dbf947e4a7b9407d0be93e05ae692527eef921bd5a691aace1e91919742
  | 5, 8 => 0xb9214a58b8ed5281b73ee37db71e12f0b6880d67b6667107b6623832b660978fb63f9347b61dcaaeb544c95fb51029cfb3a71ce3b380cd88b2f1ea03b2b929e9b29bec78b263e712b251072fb22dd136b22a4e73b191da16b106e97fb072268eb05c58bbb0550a0ab00f6e7daec17377ae58934bae2d90bfae061ae7addee788ad3922d4ad2eab19ad11acfcad00ec0bacdada11acd97633aca50006ac8f5176ac8a4fa7ac6b07b7ac39fc63abcc1e89ab23472daa18ca82a9db07fba9c451e4a9101163a8814aafa86c8d57a83ece1ca75fd45ca749daa0a6cd811ea6903945a5cb2946a5c38038a53b76f5a514011da50a9491a4f92e8ea4a2ed98a4956d0b
  | 5, 9 => 0xcdd18633cdaf8408cd6cccaaccf4b64fcc2fd551cbe5107bcb5a882ecb518e19cb4944e0ca335b5ac93ae135c9136b5dc89a29d9c7aa05e4c774a59ec74159b2c6f97072c6aa7803c67eb0dac671304dc64e9a6bc5b0563ec58e7b7cc54755d8c52f7fb1c51fe000c4e42eb3c4d64e50c4aed878c47f6fc9c434a18dc40e0d4ec40d2bb5c3f39638c3d710f4c381a438c20cb949c17ff193c168d63fc119a137c06435b5c02d021ebfe10a01bfb36a9fbf9f7eebbf60541dbf370b9ebe423424be26f556bdd19b1fbd70f0ddbd62c8dabd3bbfffbd02af5dbbf7d8a1bb5ed7a6bab5d58eba0ab3f4b9fd918bb9f84d56b9b9b230b96429f1b948c030b939071e
  | 5, 10 => 0xe260f4cee23ff8f7e1bccd43e18c75dde162e480e13b6ea8e08d5715e00c0530dfcf556bdf7e3c9fde6b4bd6de5aa416ddf7b796dd482a70dd4139b0dd256bfddd20b498dbd28695dbc40553dbb0d39bdba3530edb88bdcddb3be760db2df820daea6f2dda61a272d9b1928ad966c44ed957c321d93f4e76d8fd4c85d8b3c6f9d8aef49bd81b5689d7c19cc3d7a68723d752b663d74beb6bd702332dd6ee6d5bd6cf6186d63d6f76d629b8b3d4e03eded41f3f75d3cd7fb7d3a609dfd394f9a2d36d9d58d330a6efd303bde0d29380aed221dfacd20e153cd200db64d0facd6cd089aa7ad0500603cff37a82cec268a0ce7ae2f1ce536d19cdee8751cdeb5c65
  | 5, 11 => 0xfa361197f99744e6f9104814f8e8d23cf831df33f81ea9b5f812e170f7eb6b98f7d422e4f7aad942f7721bb8f7385a68f6eef004f6d19b68f692c63bf68ad008f5949494f58042d1f570bce4f52a1c19f4e6fd59f4ba0d1ff44f7043f4467388f43a5b7af3f2e4c2f3dc9ea6f38d8389f2d76eb0f27a4d31f252d759f2508e2ef1d0f073f19042d8f17dbefaf16bbec6efd22a50ef50f859ee9b1b43ee88fb5bee4ec425ed5869deed4d794aed250822ed00217aece28986ec32ef5aeb559062eb1edd4aeb16a477eaef2e9fea4b9a4ae9fc3462e94e7a1de8d79947e89fc019e88ecdfce7db0e71e7accc91e50816a7e3d6250ae36c7b66e343d829e2bab88f
  | 5, 12 => 0xffa021c6ff600fdaff3ed595fdae8274fd992303fd5b2944fd1f7260fb4b55abfaf01c03fabd0e69faa6ddaffa3a3968
  | 6, 0 => 0x128e1422125afc0a121d82f411b98cfd10ee9665107d26250f8177000f5bb64a0f3e595e0f095d8c0e9cec310e5c2def0e141f760da2053a0d15cadd0ce919930c95bc360c8113af0c7b64530c73f20d0c599dd70c4ac3220c234d4a0bc0a6370b7172cf0b4c435f0b1419d90a81de8a09ef744c09c7fe7409ab8a2f09849a650976e5a8095cee99093090060892442a0891588607ecc91907bf15ee07b9f92d076e93fe074d7544070b6e270706d67106b6b95906b076bc060731fc05f2a57605cb2f9e05a8dcae059d07da058166d60518d5060436bf0503fe10b503d45cdf03016c4b017f0d9c015caf91012c883700b05d4300714b730047a7050036e60e
  | 6, 1 => 0x25b0202125183f6c24e8c50c24e1345f24cdca6f24afc78324976fd8248dd90b23d65da323bbf78a23778ed6235018fe22e34e2622517f55223b785f21e938f621dc168d21d6d2582142aef32127453220ffcf5a20aaeee9208379111fbb18e01fa504bd1e6692691e44f6091e3f1c911e1e18491dfcbd871dfc4fb01dd547af1dbf11c41d699e501d65fdf71ceeaed11c8a164b1be2997d1bd4957b1bb8d3041b7a5ef31ae444e41a7038741a0c563819705f18194a6ef1186f694b18338f0c17edf37f169ff87915e542c115c7ab091586c5a41517a7d614f031fe14aa1a59149a449b146dd67814498cb9144443531418816513acb3b513a474e112f316f4
  | 6, 2 => 0x3504035a34d33b5133390d303330131b332ee04833076a7032b311a13278b82e325142563211e05c31d5af74315ded4a314ba007310afcac30c1c91c30ac81b430a4adf6307d381e30058b702fe6469b2f888ae62f4bad9f2f1fdeb42f1694d72ef18e1f2ed7f5742ea7d8e72e717f782e4fb54f2e2d1f6d2de88e9b2de055c82db8dff02d7c80092d25dada2cfe65022cce44502cc2c5182c9e42b02c9b4f402c5df4cb2bd21b3a2bb595f62bb0ccaf2b5d56462b4cdf842af9cdca2aa32fd12a8fdf052a68692d2a21580529475b41293d465f28f8263928aaf321287bac7f27bf8f0327a9d8372791efa12782625f2718e8f826c076d82620b92626057a58
  | 6, 3 => 0x475821f246e7a2404665616a45d63c984526af7244ff399a4423b0e043a3a23943a28a55439ccdab4381d8104312788942eb02b141be7c044190178c4174e88b40aa0d29404969473ffff36e3ff9db8b3fa021c53f56a8bf3f313b653ee021603e670dca3e468d553e12c7723d0974533ccc17823cb01a973c88a4bf3b9724333b4c225a3b2632333ae242e23a1c44183a0064ae39f8b5c239eb353539df606638fb84f338a984993899aedb386ca5f538682f7c382e8b0537f974b137aea6753787309d377eb68337794b32370843aa36fba92036a3c09836a0eda2367c4ac0365967f3364194093631f21b362530b035cd0c5335cbf6cb35803823354046c1
  | 6, 4 => 0x5d5ec7d35cce7c1d5ca706455ca0537b5c2df5455bbb23a85b46c3925ab5f3b25a8547db5a58d2335a315c5b5a2f1330596ec7da594a43c85883ec0b58821b8f572f7d5b56981a165589dbd1555d578a5547e2925536eee05536d22b552bfe4c5411745c5270e9b8522a1f4c51dab964519c3ede512cff1f50d6404150c22f58509ab980507e451b506d52fe505854f450449147501adf824fcbf9544fb993734f8cf60b4f233e2e4e0277744da279c24ce69ba94c7875a54c60c9e84c563c984b955b714b73b6ca4b4b00684b3709f54b225d2b4ae18c9b4ab25ae44a993d914a3f79d049c7879649bfa4aa499b5245496afadf48d7a411486bdc1747bb61ca
  | 6, 5 => 0x6f45fdfc6f35dbe16efc35346ec5b38a6ead8b4b6e18a9c46dc6f1d66cfc4f4d6bb18cfb6b9ebbe96b7f80dd6b2a5bd36a6c3fff6a471a206997250c68eac1cc68cec90868a75330689eda7668374551682bd934681784b567ed7c8967a30c796756a38e673e94dc673be8ed6714731566fc6b316606f81565ea353065ca7d0d657452cb656fe04e6539ae466475762d6410cb8d639a3f46635612ff6333f45662cea10562b5226c629b936b628562b16218be6a61afc2fd6183fb736175c9e86139b97e609f0d0a60545162601064355f16df6a5ef83f6a5ecd75065eb0206a5e90a95f5e714b3d5e69550a5e6933875e51b4955dc4456b5da6d2c15d9ccf93
  | 6, 6 => 0x846c5f5e84689b4d82f7a9aa82ef8ec482cdb6098285088f8270b57d81c4f1e181414c0580d0deaa80ab32447ef53c737ec947cd7e7658d47e6b005c7e2677fd7d6b576e7d384bf87d2e93f17c13839a7bca65627b956bdd7b275dfb7aef504c7aedba177a9784567a6e80b87a32935a7a2baed67a0f513679b194e7790b409d78cc620778c630c97854385f781c91ee7793e35d778aed7b76e1e5be7619034e7603a2dd75f2a47875d46c3575b57a5275590c0575300ff774a68d1f74975ff174036a57734d7fc0734930c97342ccd273096e58729df29a72767cc27260638c71248d0670ed466970c57e4870524fbd70480f98702c36286ff228d76fb76a9c
  | 6, 7 => 0x937a2238937271a3934c3598933339f8930664d692f9ae4292deeefe92c51dca92527eef918861b49180cfe5913d9de490a11dd5903c73309024f5a38fa2b5188f6a7ab58f16a9ad8ef522ae8ebe04488e8095798e50b7088e3d635e8e21c6ac8dfa50d48ddb70218d7584e38d7471df8d6442da8cd47ee08ccae75c8c36af918bece6c98bec22028ada8d0a8a7a9db88a58178c8a4d57eb8a3c18918a19fd6189fe476f89befd4b89a5386d8948acec8910ca3f88e9546788d605128865fe5d8813d62687d0155b87b9eaef87a89f838750160d87347efa86d1c0c286aa4aea8651b21b862a3c4385bc2eb1858aeef6857534288531d6418501c1bf84a6c083
  | 6, 8 => 0xa6eef904a63d73f1a603731da5d82961a599ddcaa5571864a5244874a516f48da508d569a4fa4f0ea4e15f91a4d4d7d9a4aa9c84a406231da361c72aa2a3ac87a1ffc4dea1f9a94ea1c9ba37a1774ae1a172db3aa1706007a101fefba09397d1a0768f43a01a83f59ff7191e9fc3923e9facc0799f758a069ef4ba729e6bbd689e4447909e31fd9a9dae07b69c8e6f7c9c8238ce9c7347989bcc10b49b6c00f29b5bb1f19b10d7009aa1f40b9a63f90299f34650997a206d992c9f8b98e860739733ae4e97082ca1967933609666623b965fcdcc965b048596161d9e95c698aa956320dd951c56ce94f4e0f694bd580994a14a1a942c2e599404b88193e3378b
  | 6, 9 => 0xbb7a71e9bb52fc11bb3a4e15ba73a2cbba604469ba1587deb9adf2b9b98ff5a0b9720104b9687fc8b96429f1b95cfd97b93845deb8f55430b8bcc249b8793e82b83b910eb67cbc80b5e0a977b4bd730bb4a0e10cb4245fe3b39b564bb371aad6b369e4f5b351d672b31613edb306cf33b2ec7750b2657a7eb23e04a6b2110892b2062f75b2003480b1d8fb2fb1a56a59b173c85db0d3e920b05c58bbb042f9c1b0229b8bb002faa2afe7f8a5afe3c35bafd416ccafa1a303aec62742aec5bf2eae7a07f8ae10b5dead7e5da4ac9502c6ac65d10fac3a4f62aa616b63aa511c5baa29a683aa0bf35ca9e09bcfa9a2bde6a95eacf0a91037cca76b4f4da750f76a
  | 6, 10 => 0xd20fb76dd1ea947ad14b3618d0c4caf7d0c29eb9d08f4173cf352890cf2e618acf1fae03ceea89aecd9a434ccd8e344dcd6db3cfccf56d72cc351870cc2cdf9dcc0569c5cba940c2cb4b1321c9d303cdc9c76304c98088c8c95682a4c8fbec6bc8d2f519c8cabc46c8bad58ec89abe50c8357b33c7e401e5c794af50c75cace6c7213e39c7179df1c621d4a3c58e7b7cc572457ac4d94b06c463bb14c3f47b9ec3d710f4c3bd2fcdc3ac2ab9c374f446c2f424b2c2518162c18412e0c14fe1d7c107be2ec0e59091c0d96f83c0d5493abf9a57a2bf131bf8be76f384be4c084cbdf2b090bd937b93bd263ec9bce7cab3bce4ffc7bc9d720ebc831a2bbbf7d8a1
  | 6, 11 => 0xe916609de8a4e805e87487cde83449b9e80e929ae7e1cf23e782e7bbe75bdee0e75b71e3e74e08bce682c749e55780afe54a0022e4d4b37ae4cfe7f4e3768a6fe3128638e30d7162e2e5fb8ae1d13e73e15f025ee1378c86e125a909e0e1281de08d5715e017f0d5dfd4f29fdfce73d2df156cd4df08d2d8de35ad86ddfcdf07ddf3689fdd580b4fdd1208e4dd0a9b62dcea930cdc3acf7cdbf14b20daf2476edaf078c1dac984fcda383ba1d9e6a8ded9475988d8219005d7fa1a2dd7e86b7ad7cbdf6ad6bc2133d5fa1001d5e9a46cd5190558d50d790ad4f1d72fd4f151f6d4f12b09d4e29275d46c6a25d2afac62d26871abd24a94bcd222218ed221dfac
  | 6, 12 => 0xff4f2b15ff4b81f0ff35bdd0ff240c18fee65ea4fe6faf54fde6131efda2d4b5fd7f86dffcfcb6c5fc802b7dfc59bd5cfc52335bfc20fa45fbf9846dfbe655c0fbbedfe8fb4e6d0ffa020ab5f9fa5aa8f9701c44f9683c1ef938d80af8e1fcb5f888449cf82506b3f80e7ab0f760f6a9f74e5bc1f6f4265ef6af865bf670ce34f6045146f570f4d8f5009693f4c43537f4693521f46868f0f4537a3bf42c0463f3acc230f2e988a2f26422c5f2466d2df230d1aff1f05dbcf127d176f1236de1f0a898d9f0251948efa50aa1ef872485ef12d323ee2584b0edd9b435edcdd49eed7ff308ec854585eb9e1ad9eb556a1aea245e3aea23f9f0ea14b536e9ee78a9
  | 6, 13 => 0xffbfb5b6
  | 7, 0 => 0x3c44c12e3a2919be3a0064ae386dc67536a016f73578c84e3387c5c431b188cf315f0dca313507a630b17a1b30a9414830a331312eb8b4e82c4d451b2bb595f62b5379482ad2a9b4292e66d9281ae5f42572009523d65da32358f6eb23318113225227cd21f40ce0218c77bb216e7aa2214704ca2142aef31dbf2e791c7f660e1c02e4e51ae554351acafc5219e4b47719b780311983ef5b184d71d417c67da717c2485d17802805147387c81444561112895f390fed4c800ecd7e060e1bf8f30de1f81f0db6ae630d7862cc0d359d660a82318909d82e50082f241e07f908f707540f0806d33f74058c8cb8046cf47e0460bdd00451cc9a031cba00024548b5
  | 7, 1 => 0x7260638c71631f676ee55b736d7b8cdc6c5c019d697c3983690b0d39679e3ab8655e0be16438425e6430b85d63ff7f4763d8096f61e08fb760c081b75fecffb25ed2ab605eac4ace5e4f53365c31ff3d5c0a89655b8b47325ac80da45a24f22f5a0f56b15901f2e358cabc7058871ddb5849ecdc560409b2555e780a545907f8534878ba523d92dd52143c3351f33a3851e678cd4f6b50084e128a734d2885244cae6cf64c3e803b4b550f71497a280d48bfad1f486bdc17485c975d479c68b646f3f1d646e757da4629b14a45db640945d1eda143cfd0224343aa7c42a809fe4125de8a400015073fd89f2f3fa6e4853f7f6ead3f11611b3e9aa6353cc11777
  | 7, 2 => 0xa6bea662a6251257a4e7f955a4aa9c84a48e9f99a46729c1a369e7a0a304b735a26b9307a1eb8460a1c9ba379fd7f9b39f57d0349ce2885c9b0d654a9ae5ef72992a250997e4107296f519d995d3ae3195c7139d95bedaca959764f2955b050b94acc95294a14a1a9479d442933bdb4891ffdd079176c26f914f4c97911bcb618e37c4df8cc74a0e8cac4f718c6c5e0d8b9a7c8c8ac1d3288a19fd61888973eb8861fe13878389bf85db428985b3ccb1859d96c684689b4d83b31a7d82d5bb32824ebd7681a9d2f78128f3f3804dee4d7dc3c7c37c22c8557a2a7ba479fc07f678684e62773a3b4c767b713375f2a478745f98b1743822d9739f2b39734ff7d1
  | 7, 3 => 0xe0aae709dec06ac0ddb2f137dd93ff54dd1129f4dc851221dc64a835db2c04c2db27b5cbda7c779cda5501c4d8a4034ad830d4bfd71460e3d714442ed6a4388cd5f72ec6d529c7e5d308e0d5d24ac501d175aa0ecff609b7cf352890cf1a6defcef2f817cedaf033cdff4cc3cdc8ba32cd52d7cdcb78c448c98e47ffc832d664c5eaeea0c58557c3c3254894c0a2a7aec060a091be769f18bd15572dba058fadb97ac3e0b8a0b45ab8793e82b836d9f6b7f96484b7aa7e56b5e0fc76b434c19ab373e073b1d8d9dfb19e29acb0b62913afc6009eaf99e6ccaec62742aea0371baaf0fd8baac987b3a9bb98f1a99d0106a9536d8da8fa3d0ba888922ba7de7870
  | 7, 4 => 0xff123350fdf4a2a0fc0ab35bfbe33d83fae4e9d8faca1af5fabd7400faa3a2ccf8abdb29f8037aa5f542c7dcf3caa704f1dccc71f183bd6fefae9a5def872485ef2e9b0fed6973f8ece046c1ec854585ec4ae460eb05af72eade399aeace13c6eaac3b0be9a376e3e7c6b1e2e6a7cccfe617f782e604fcffe5f081aae50d18f3e2760958e1edd638
  | 8, 0 => 0xf9554771f92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871deb749d50ab158ad0fb03b1c5fa42346308ff96af677cbd18262a89ff75b40b6ca4df67c844dcf06ac44efaef63ef2c9303d084ce717a485a0167ebc1d0b486ca201b1c9c7
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00f0ffff00f000f000f000a000a0ff000000ff550055f0f0f0f0f0f0f0f0cccc0000cccc0000ff0f0000ff0f0000f0f0f0f0f0a0f0a0cccccccccccccccc
  | 0, 1 => 0xfff0fff0fff0fff0fcfc0000fcfc0000f000f000f000f000ff000000ff0000000000000000550055ffffffffaaaaaaaaff00ff00ff00ff000303ffff0303ffff
  | 0, 2 => 0xffffffffffaaffaa3333ffff3333ffff03ff03ff03ff03fff0f0f0f0a0a0a0a0ff00fc00ff00fc00fcfcf0f0fcfcf0f0f0f00000f0f000000000000055555555
  | 0, 3 => 0xfffffffffaaafaaaffff0000ffff0000fcfcfcfcacacacacfcfc0000fcec000000ff00ff00aa00aaffffffffffafffaffffffcfcaaaaa8a800ff00ff00ff00ff
  | 0, 4 => 0xf3f3f0f0f3f3f0f0fffffffffeaafeaafccc0000fccc00000c0c0c0c0c0c0c0cf303f303f303f30300fc00fc00fc00fcf3f3f3f3f3f3f3f30f0f0f0f0f0f0f0f
  | 0, 5 => 0xfcfcf0f0a8a8a0a0fc0cfc0cfc0cfc0cffffffffffaaaaaaf00ff00ff00ff00ffcfcfcfcfca8fca8ffcc0000ffcc0000fc00fc00fc00fc00f0f00f0ff0f00f0f
  | 0, 6 => 0xf0fffff0f0ffffffffcfffcaaa8aaa8fc00f000fc00f000fcfcfcfca8a8a8a8fffcfffcffa8ffa8ff00ff00fe00fe00ffffffffafafafaffff0fff0ffa0ffa0
  | 0, 7 => 0x333ffff0333fffffafafafafaaafaaaffffffffeeaaeeaa0fff0fff0fff0fff00f000f000f000f0ff00cc00ff00cc00fffffffffeaaaaaaf3f3f3f3a3a3a3a3
  | 0, 8 => 0xcccc3333cccc3333c3c3c3c3c3c3c3c3ff03ff03ff03ff03ff00f000ff00f000fffff0f0aaaaa0a00000000054545454ff0fff0fff0fff0ffc000000fc000000
  | 0, 9 => 0xf0ff0f00f0ff0f0cc33cc33cc33cc33fffffffffca8fca8fffc0000fffc000003030f0f03030f0fff0000ffff0000ffccccc0c0ccccc0c0fff0fff0aaa0aaa0
  | 0, 10 => 0xfcfcfcfcfcfcfcfc0000ffff0000fffffffcff00fffcff000cfc0cfc0cfc0cfc0000000050505050ff00ff00fa00fa00fcfcfc00fcfcfc00ffffffffabababab
  | 0, 11 => 0xffaaffaaffaaffaaffffff00ffffff00fcfcccccfcfcccccffffffff00000000aaaaaaaaaaaaaaaaff0fff00ff0fff00fffff0f0fffff0f03333333333333333
  | 0, 12 => 0xff000000ff00ffff0303ffff0303eeaaeeaaeeaaeeaaf0f0f0f0f0f0a0a0ccccffffccccffffffffffffff00ff00ccccfcfcccccfcfccccccccccccccc00
  | 0, 13 => 0xf0f0f0f0f0a0a0a0ffffffffafafaaaa3333000033330000cc00cc00cc00cc00030303030303030300000000555055500000fcfc0000fcfcff00ffffff00ffff
  | 0, 14 => 0xfffffcfcfffffcfcffffccccffffcccc0000cccc0000ccccccccffccccccffccffff0000ffcc0000ffffffff03030303ccfcccfcccfcccfcfffffffffc000000
  | 0, 15 => 0xcc0ccc0ccc0ccc0cff0cff0cff0cff0c0000000005550555cccccccccccc8888fffffffffff0fff0ffffffffaeaeaeaec0c0c0c0c0c0c0c0fcfcfffffcfcffff
  | 1, 0 => 0xfffffffffefefefe0000000055555050ffaaaaaaffaaaaaaffccff00ffccff00cccccccccccccc88f0c0f0c0f0c0f0c0000f000f000f000f00000f0f00000f0f
  | 1, 1 => 0xacacacacacacacacffffffffffffaaaaffff0000ffaa0000ffccffccffccffccfca8fca8fca8fca8fcccfcccfcccfccc00ff00ff00fa00facccccc00cccccc00
  | 1, 2 => 0xf0f00000f0f00333033303330333ffff0000ffee0000fffffffffc00fc00fcfcfcfcfcecfcecffffffff0f0f0f0ffcccf000fcccf000fff0f0f0ffa0a0a0
  | 1, 3 => 0x3333330033333300f0f0f0f0f0e0f0e0fcf0fcf0eca0eca0ffffffffffeeffeecccccccccc88cc88f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0f0fffff0f0ffff
  | 1, 4 => 0xcccccfcfcccccfcf00ff00f000ff00f0fffcfffcfffcfffc8c8c8c8c8c8c8c8cfffffffffafafafa0033ffff0033ffffffff0f0fffff0f0ffcfcfcfcfcfcf8f8
  | 1, 5 => 0xffffffffaaaaafaffffffffff000f000000000000f5f0f5fcccccccc8c8c8c8c0c0c00000c0c0000ccccccccccccddddafafafafafafafaffffff0f0ffaaf0a0
  | 1, 6 => 0x333300003333ffafffafffafffaff333f333f333f333cccc0c0ccccc0c0c0000000000ff00ffff00ff00ff50ff50cccccccc0c0c0c0c0033003300330033
  | 1, 7 => 0xf0f00000f0f0000ffffffffafaaafaa33333333333322220000ffcc0000ffccfcfcfcfcfcfcececf3f30000f3f30000f000ff00f000ff00ffff0000fefe0000
  | 1, 8 => 0xcfcfcfcfcfcfcfcff0f0f0f0e0a0e0a0fff00000fff00000ffff0033ffff0033ffffffffaaafaaaf0f0f0f0f0f5f0f5f03033333030333330000000000555555
  | 1, 9 => 0xffff0000fafa00003333303033333030ffffffffeeeeeeeeffffffffbbaabbaa0000000000500050f0f0f0f0e0e0e0e000ff000000ff0000000f000f005f005f
  | 1, 10 => 0xf000f000f000f00f0f0f000f0f0f000fcfcfcccfcfcfcccfffffffffffafffaf0f0ffffa0a0aaaafffffffffefeaaaaff00ff0fff00ff0fccccccffccccccff
  | 1, 11 => 0xfcfcfcf0fcfcfcf00000000011551155ff00ff00ff05ff05ff00ff00aa00ff00ffccccccffccccccfcfcfcfcfcfca8a80303000003030000ccccccccdcdcdcdc
  | 1, 12 => 0xffffffff0c0c0c0c00000000111111113300330033003300ccccc000ccccc000ffffffffaaaaffaa000000ff000000ffffffffffffffffaaf0f0c0c0f0f0c0c0
  | 1, 13 => 0xabababababababab0000000000f000f0ffffcc00ffffcc00ffffffffcc00cc00ffffffff0f0f0000ffffffffeeeeaaaafaaafaaafaaafaaaaaaaafafaaaaafaf
  | 1, 14 => 0xfffffff0fffffff0ffffffffffffff00fffffffffafaaaaafffff000fffff000fffffffffffffafaafaaafaaafaaafaafcf0fcf0fcf0fcf0f0f0f0f0f000f000
  | 1, 15 => 0xffffffffffffeeeeffffffffaaaaffffffffffff000f000fffffffccffffffccfff0f0f0fff0f0f0ffc0ffc0ffc0ffc0fffafffafffafffaffeeffeeffeeffee
  | 2, 0 => 0x5050505aeaeaeaeaeaeaeaeffee0000ffee0000bbaabbaabbaabbaaffffc0c0ffffc0c03030303030303030ffffffff0000ff0000cc00cc00cc00cc
  | 2, 1 => 0xfff0ff00fff0ff000000000000005555ffff0000eeee0000ffffffffeaeaeaea
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa0401980802003
  | 4, 0, 0 => 0xf0243a044048700801403810001b404838080140d008080040c8241c04407010301040b83008164050380815404838081440504c1c04404848221040503c1c0d406010060b405024080840381000064
  | 4, 0, 1 => 0x50a852044050245000405024241140b8241c0440f0244e144130241c04404894081040a0441a0340f0240224405078460440503808224070101a1040f024420140b8301c044050241c2040f838080d4
  | 4, 0, 2 => 0x50c81c0440481028084070a408104188241c04404838080b40b808002040f014080040503808184180241c044048bc1c044050785c204168241c0440507858004048ac1c04404838081b40b82438044
  | 4, 0, 3 => 0x48382820405038083c405038083b40b8e808034050941a20405024400841c8241c0440f02470044050242437405038080d412810280d41b0241c0440b83006204050386a044048d008084198241c044
  | 4, 0, 4 => 0x218241c044070102818404838084240f0243a2040501010184051041c044048482811404838081040b838800440f8241c044050101a3f40d00800204048387c0441e8241c044048d01c2040b82408084
  | 4, 0, 5 => 0x188241c204048940814405038401841a038080d40b824241140f004003b407010280d4240241c04405024084740507812464050101a0840b8241c204051141c0441a038081840480422034051101c044
  | 4, 0, 6 => 0x7010301b40481010104268241c044050a408084050381a2040f104020040502438044050482218405130520440f0501a244048485e11405024224b40b838081840f084280d405128080040b83008494
  | 4, 0, 7 => 0xb8302404405030a204405024083f40b80808004280241c0441a0385204405048220d4050785c044070a4081440b838080d405024004f4128101a1040601002034050486a114050244a20405078084e4
  | 4, 0, 8 => 0x18030080340b83852044051548004413038520440507808544051041c204048384010404838085340503852204051481c0440b83008034
  | 5, 0, 0 => 0xf15c6829022828120e020614b84407010b6a0a0f168080050f010020d002878ae29020514b2090a04400a000502408084050a8120401a82854092b811414092c080aca17050241c04505010003c2b285c3c040680d42e1e2b8101aa0a0200076565
  | 5, 0, 1 => 0x50788204122988180e0216d4140902184aca0a0f010b03c50507808581da9403c092b81142e1e04810c0a0005094080d40b97c120e0229783c040006d43c092e81020a1e07824020052e1141c042da82428001015943c090205092a1e0481048105
  | 5, 0, 2 => 0x241c040a2028cc09020014b8090211cb6a0a03810003b52e07812462da988be09070114b80907010caa1e04850b020505078c80d0028780814000f143c040a00076a5c02034b60850502408632b28788200100414140e0203400a3d0481000565
  | 5, 0, 3 => 0x3707812040028781204368414140907010d8a0a2c8241c045050a408002b28283c0435861414090880c40a1e04810006a5050244a0400287c120400159400091a0380880a0495c08695048f808002b285c12042c1594146802000cea0a0f03400205
  | 5, 0, 4 => 0x507852042c285ce6090200141409070101aa0a20810005650495c1c040829c8120e0216d43e1e04810b0a0a0f010e21850517818042c2878123e0216141457070a408a6204838085b50f024081431a8781e0d000414e00907010b6a1e04810de005
  | 5, 0, 5 => 0x5078124910287852040a00143c040006016a1e0480c401050f024ae2008282854090200143c090200ca6a1e0495c085350b87812201229701c5b1006141409021d0aca0a0f15c522052f03008140028786004000614141e2901006a0a0f148ae045
  | 5, 0, 6 => 0x5024f0042b2828ee09070114141e0483808a0a01024080053b02408030828283c41018814141e2095c40a0a04810c67552e12808002da87808001d8194141e20810b0a1e1a0a4080051887808000c285c12040880d43c090084400a1a0f02400205
  | 5, 0, 7 => 0x205000182b28283c04069ad4141e3f00040a260f15c520450f0101a003ea87812573c8414141e000f040a0a0f000403b50f10408140028283c093e0814f61e0480400a170f1a0080053d07812001029403c0902001414042c060aca0a0f15c52795
  | 5, 0, 8 => 0xb82400202b28281204001a542e1e0481092a0a0f024ae825050781a0040a98804002d881414090880100a5c04844b64b50b878ae29022828120c0901142e590484400a0a22010005650502424042b290c1204001594141e20810fea00050241c204
  | 5, 0, 9 => 0x503852040029701c0d2d88143c300203400a0a0f080481850507888042c2829080c0200d4141e0498c40a430f024085850f01028580c28283c0f0680d4141e0795c1aa170f024088351e87812001028281204019594b8120896c30a5c260a4085b5
  | 5, 0, 10 => 0x5c120e0220c43c04068014120e0200020a0a2f030002050f0247c001028c43c09100914b8290216c10a0a02044061852e214120e02285c3c092c08143c440205000a1e02034000b50f02424040a285c3c04000ed4141e0995c08a170f024087c5
  | 5, 0, 11 => 0x5078125d0228283c04002254140902220aca0a0f15c0815543828120e02297024350896d4000a048482280a02034b05650f024080043297012252d8814b81e02138b6a620600cb62050f03c900d0028283c29000814900902000aca1f0f02400205
  | 5, 0, 12 => 0x2e078128f1028283c042486151c8d0481000a1e0200c301050f010001b1da878ae040c04143c4804810b0a0a460241c0452e024005b27a8283c410008142e1e04810c6a0a2c84400185020501a002b2970120e458114148a128101aa1e048d008035
  | 5, 0, 13 => 0x5078b0200c28281212070114141e021f030a1e04810020350f024ae0400a87812040a2214141e0688048a3104800405650f010280d2c28283c04388ed4b81208834b6a190f024ae045050241c290229703c2e0216d43c8c021b020a0a0008030565
  | 5, 0, 14 => 0x2187812001028c43c092c08142e1e2081000a174a824080050f05000200c2829080c020015280e14810b6a5c04810b63f505024080333a8283c09498115240907010b6a000503808184050781291022879200902001414040883406a0a0f024086d5
  | 5, 0, 15 => 0xb878180401a828b2110680142e1e0615c08a1e04810d61050507812571028283c043186143e1e0203406a1f0f15c080d505078520435a97018510216d42e0400060aca0a048380803505078080d4b28283c44000814141e0489c08a0a0f02424205
  | 5, 1, 0 => 0xf025140408285c3c094f00143c094e81000a0a048102c5650501c12040028281a00101594c43a0200cb6a0a0f0101a4950b87808580c2878080d0184143c570203420a9c0f024089b505078129a0028781804008014b81e20a6400a0a04a6000975
  | 5, 1, 1 => 0x528412031028283c09500114141e3f08048a0a0f034b02051307812570228283c04069f14c4090216c10a0400060365650f12012001028283c090227d4f41e0488048a170f024240450507812510229701c292d8814141e2b81044a0a0483008165
  | 5, 1, 2 => 0xf02408010028283c090229d43c09020502ca5c0f010b65450f0501a001028283c04002994141e528a408a5c20838b6205000281c0406a0283c094408142e590601000a0a20808002051887812a4102a8c140907011414090200144a0902050c6565
  | 5, 1, 3 => 0x50241c040028283c090202142e8d0481006a0a0f114086b505078080d31a9881c400216d4000a048940885c2a900085b52e0241ca9102828125d0200d4621e2081000a17020340056504810b05608287808580c06d5501e0481000a0a2c82422495
  | 5, 1, 4 => 0x50784a0406a90c3c04000614141e0481154a1e04810061b50f024ae040da85c3c09022214b80f07034b6a1e048485e045050a812042c28283c090212d414090603808a1734010005650b878080d2c297012042d8214140907010aca1e0a03400795
  | 5, 1, 5 => 0x5078080011282914040695943c300481006a1e18024ae0450b87800200c2878122f0200d4b81307010b6a1e04880481050507812ac1028a812040a00145a1e0481006a2d0f024ae04505078122055a8781257158114141e0901030a0a0f16800205
  | 5, 1, 6 => 0x2e038085b0aa8c43c090200d4621e0495c08a310f02408b150f024680e0228283c04362c14140931880aca1e04810060b50f024ae0405aabc3c090200155c0e02034b6a1e04838081450f024080056a8283c4110091414090204492a090204406105
  | 5, 1, 7 => 0x495c08142b29b83c09000814120400158a6a1e19824ae0450f228081406a8283c322b81143c571481020a5904844001050f12008000c2828a404001594120e0216d66a0a0f0486a0450f2c812040028283c090b081414550483808a0a0488408565
  | 5, 1, 8 => 0x21878080d0028786c092b811412571a010aca0a04974085650507812b4102878600c020014c4090716c40a9404838085b504830081401a8283c350200d4141e0222030a0900080ac1050f0240849082828120412159412040a00caca1e00080301b5
  | 5, 1, 9 => 0xf010003c082800140e1481103c04000ec20a1e04810b053505078120435a8683c4102001414090200d6ea0a20800405650f030080005a8781204001f542e090218caca0a0f148085850f02442040a29716c02020014141e5a8101aa0a0f048080d5
  | 5, 1, 10 => 0x5078120e10282804090008143c092e81028a0a0f104b020505078120438a87812040a0914621e0008030a0a26024ae0450f0245604002800120e020410141e2b8101aa0a15024002050b87812040b282970092b81142e1e0680040a1e0496040105
  | 5, 1, 11 => 0x5078827f10298812120896d414760483808a1e240101a00505024ae0404287812040002d4146604810d6a1e04810c61050503c1a002b2828120e02081414592204400a5c04838b62050f10428001029648609088014148c15010d8a0a04810da565
  | 5, 1, 12 => 0x5010c6182b28283c0f0696142e0c0200006a0a0f2281a2052e07846042da97818040004142e2a0481000a0a0f0101a8851887812045629701c042d889414590484406a0a2c824ae1151887812040028283c44021254861e0481092a0a022e400565
  | 5, 1, 13 => 0x507812211028283c040b06142e1e0483808a0a0f025760450f03c280d00298818042496d43c090a20800a0a048300620551878120100287812040a1b5414094509408a1e14810001050507812ba0228281203101594140907010f2a0a0495c40565
  | 5, 1, 14 => 0x495c680e022828125d07011414092b9e4aca0a5082400bf5188781a0010287882040004157c1e0480040a0a0f024241150507808031e28283c57020f14141e0200c76a0a0f15c083b50495c1c040a28283c09022f54123402000aca0a0481000bc5
  | 5, 1, 15 => 0xf02468042c2b0c3c09020014b82a14810b6a5c048a0005b5052e0120400287812140188143c092b85040a1e0481000c2531038085b0c287812001014d4141e0481182a0400060ac10505024240408a8781204003014141e2900040a5c04848225b5
  | 5, 2, 0 => 0x50a808000c287812930200543c090231800a1e021603010505314120401a8240801001594ec090205006a3d0f024ae04528078120435a82988090200142e090200caca170495c08565051301204002970120e0226543c092b8d040a0a0f024ba205
  | 5, 2, 1 => 0x5178180401a8788804000414145e0615c08a1e048f8080350f024240408287812571f01143c090200190a0a0f0258e2450f024ae343ca828120400021414040698caca5c0f0b8b62052e07858002da87812570a1e54141e048112ca170f02442045
  | 5, 2, 2 => 0xf050220d00285c3c092e81143c090200196a0a128101a0050f8101a002b28283c09368814141e6503400a170f024082452e038085b0c28283c04068594141e1481006a0a0f038081850f02408012c287c3c090200d43e1e0495c08a170f01000c95
  | 5, 2, 3 => 0x515c08182b28241c040a0014c40e02034b6a17050300803505078820401a828123a0200d4080d0015820a0a0f104ae04505024ae0e1028283c090233942e1e2080040a0a04838085850b83008002b28683c090200159a0a0483808acc0f02408585
  | 5, 2, 4 => 0x5024ae0e3ca8283c210206143c040696020a8e050241c0452e0386a042da828120401a5d4000a04838088091a038080050b87818042c2828bc0c022214141e04811a0a0a46010d85650533c120401a8283c04000ed4140401860aca1f0f0101a585
  | 5, 2, 5 => 0xf15c08140c28283c0e020354141e04810c6a1e02000305350b87812930228781257021094141e04810c2a0a0f024fe2050f024680010298804040016d414760480c40a0a0f3440800521878880400285c3c09021b543c090222020a0a150101a005
  | 5, 2, 6 => 0x50788a5702298818120216d43c571a01030a0a0f1740818505078820d002b481409070114b80e02034b6a0a0f110080350f00040180828283c442b81143c8c02050d8a430f024080352187812570228283c041206143c040a00c30a170495c1c045
  | 5, 2, 7 => 0x4810001b2b285cec090200d4621e2080040a0a04838080850b878129a002825a604001594141e0489408a0a04810d65650f02402001028281e090701142e1e0480c40a170f024ae20518878120412282812120880d4b8090916c6ea0a0483880045
  | 5, 2, 8 => 0x5078086d0c28781201001e54141e108101aaae04838085b50507882040028292a0902001414090700040a170f024ae7950507812d5022828128a0215945a0902000aca0a0481022165050101a032b2828ae0406959414090200c6ead40f02402005
  | 5, 2, 9 => 0xf024680435a828ae0e020614141e20801aea170f030002050516412001ba82408002b02d45a1e04810b0a1e04851ac00504810c65608287812040a1ad43e1e0680040a1e04810b01b51802408002b287890090200d43c480495c08a5c0496c40085
  | 5, 2, 10 => 0x5078ae200c29701c042d8f14141e049e008a1e2b8d0080d505078ba0406a9701c042d8ed43c094501028a1e18024085850f02408160828781a00100414141e0203448a1e020501a0352e0941a5b102878ae040a0354620902000aca1e0203400535
  | 5, 2, 11 => 0x50241c0408a878680400061414760200c30a0a03810001851887812031028c43c092b8814141e0484808a310f024085850b8241c040029881c290216d43c0902360a6a1e04810b00b505079186c1028283c031006143c090200084a0a0f0253c005
  | 5, 2, 12 => 0x5c180401a05c3c040186142e1e2b81030a0a04838086b505079220406a828122012159454090200020a0a0f0101a6d50536c120401a828b2092e845412040a160aca0a0f15cf21850507812da0228283c0902365414090904400a0a0f11408005
  | 5, 2, 13 => 0xf02400200da828cc092b81143c0902001bca0a508240803505079ba040028283c09101ad4341e2080040a1e048380810505234120401a82812043180d41457070101aa1e02004001852e2d80400102829b804001594141e070a408a5c02034b63f5
  | 5, 2, 14 => 0x70a3412040028283c092bb814b8042d82030a4d0f024ae0450f010001803298818042d8594141e04a2840a5c20838085b50f02428201228b43c09000814140e0200030a0a0f024aeca50507812df0228283c0d018814141e2b83440a0a2080808005
  | 5, 2, 15 => 0x48300803082828120424959412040195820a092b810ac1050502408e001a87860090008143c040186036a1e2b810301b504810281101a87914040684143c340203400a0a0f024f26b5051d8080d01a8283c09109ad4145714810aca0a2f0241c045
  | 5, 3, 0 => 0x5024087c2b28283c0406b914621e04ab040ae304810005650f0244204082828b2090896142e1e04810d6a1e04800400b505294120e022828120c021254140c02001c4a0a0f15c1a795
  | 6, 0, 0 => 0x2e078ae042d8f18b81e0200cb63b6050781204002dd8b81e2b810b63b62e17c12040880d8c41e34010005b62e02408002daf18b81e04884b62062e078085b0b0618b81e2f824402460f02418040a0018141e02000303b6570101a002d9598b8090600cb62062e02514250216d83c090205000566
  | 6, 0, 1 => 0x31078ae290216d8b81e04810b6c163116412110016d8bc1e04810001062e02424040896d9ce1e0496c4024657078080d2d9618141e0481000e662e024ba0e0216d812040016cacb362e024ae792d9598141e04810b0e562e28412002dafd800170f010001852e07812120896d8b81e0200cb63c6
  | 6, 0, 2 => 0x31024005b101598141e04810220363107812042496d8b81e04974b6206050781257020458b81e04ba4080362e0781257748118140902000ac7560507812041009182e6204810005662e0781204003a18000a04810c65650b87812040000d82e1e0495c080062e07812a952081814590f02408496
  | 6, 0, 3 => 0x7587812040016d82e620f024085860502408002b19d8b81e04810b69662e0a808002d861862920f024080062e0788204002a58141e46010001862e31412040196d9d40a0f02408036000283c090205943c090216cb0b36000283c0d000814b8c404810005b6518283c09000818b84c04810005b6
  | 6, 0, 4 => 0x2e07852040196d8b81e07010b6186051643c090880183c09020003010600188120e0216d4b85e06010065b62e17818570216d8000902000ac1057602408002d9598b81e04b1cb62462e02408002d8218141e0495c086b62e0101a632d9598001e02000301b531078125b2c0818c41e02000b63b6
  | 6, 0, 5 => 0x51d81204001598b81e5b024080063107812043196d8b80907010b658600028540902001400170f0101a005050240800101598001e04810b01054907808002d86182ea30f0240800605078120c000818b82502034005b62e078125b368818141e0480040566051641204088018b81e02034b6166
  | 6, 0, 6 => 0x2e07812046816d8b88c021b0b65662e07808002d8ed8b8040196c305662e15c085b0c1598145e0f02408036051783c092b81183c0902000b6ee6053b43c09020018b81e20810065b62e02474040196d8b81e2095c085b62e024ae0e2d8818141e02000061862e07812042db398141e2b81000186
  | 6, 0, 7 => 0x2e07842042d86183c0902000d8106050794a092b8118b8090200cb6976051d83c090216195c1e06800b62062c8781204000418141e460101a00600170120e0216d4140902000f25662e078120401aa58b81e0495c08a960507812042c0818b81e0495c08ef6000283c09070114b85e06011105b6
  | 6, 0, 8 => 0xb8283c090200d82e0a0f024ae046050253004001598b81e04810c25b6050798a09020018b81e049fcb62063b07812040a001938170f024080062e1d812032d88183c09023c0065b62e079a2040016d83c092b811e05b60b87812040015983c0902050002062e0a8080d0016d8b8092b838f25b6
  | 6, 0, 9 => 0x50781257020618145e0f024088862e07888040196d8b81e2215c085b60507812f1020018000a0481006565050781204008018000a0495c085652e078085b120618b81e070101a5b62e07812043196d8c41e20810005b6000283c8a0203543c090016c40b360f024080d000419d40a0f02408006
  | 6, 0, 10 => 0xb878be090200d82e1e2f824ae046050781204001ad9241e0496c402462e02424110196d82e620f024002062e0241c400216d8145e0f03008006518283c04000618b81e2295c085b60f0240814001e58c4040016c305662e078ba042d8618b81e20834005b600028120c0200d4141e0481006186
  | 6, 0, 11 => 0x5078128a020018b80907010b60862e07812250216d8b8090216cd656605078080d0000d8141e2b8101a0060f17c1204008018c41e06010065b63107818570216d8b80f04838085b67085c3c09020018b8090226400566000283c09108114b81e04801e4206310781204002a59241e02034005b6
  | 6, 0, 12 => 0x7812570205143e0a0f0101a006051643c44020018b2430f024080060007812040014d4c41e2f824080362e02408112d8598c41e2f824ae0462e0101a032d9598b81e002a4401862e15c080d2d9598b81e0495c086562e02408032d8dd9e60a0f0240800631078085b2c0618000a0f14808005
  | 6, 0, 13 => 0x2e078085b368618141e02000305662e07842040696d8c41e04848085b62e07882040016d8001e0495c68045000283c092e8114b80907000b62060b8283c0c020018001e04800401057607812002d8818b81e04811325862e07812d50216d8b80945010b6566000283c09020914001e0481028035
  | 6, 0, 14 => 0x50794a0902001924090016c405660507812042c1b58b85707010b61862e07882002db5d99a0a04810005662e16412002d8dd8141e04810009763116418040016d814f40f0101a0062e0781204003bd8141e0495c086c6000283c4100081414590f02408036051643c092b8118141e6782408006
  | 6, 0, 15 => 0x49078125b2c0818000a0f024086d5668283c09021618b81e461b0b62062e078065b100618b81e2b96c40186518283c04068018c40406800b65662e07812780216d9ea0a0f024080062e078ba040696d8141e048101a03605078125702035814760f024002062e078080d2d8918140902000b0566
  | 6, 1, 0 => 0x281257070114b81e06801522062e07812042db659ec170f024080062e02424110016d8c46802000b656631078080d2d9618b81e22810005b62e0241c040896d91c0a04810005660507812c7000818b8760200cb61862e01c08002d8618000a0f03c1a0052e07812120216d8141e04800f2206
  | 6, 1, 1 => 0x283c092b8814b81e02034b66d62e36c12040196d8141e02034005666a05c3c0902001814f70f02408006050781204000dd8b85904974225b60b9d83c090200183c8c04810001060507812001009182e1e04810002062e078ae792d8618c41e04811105b60f024081400161814770f024ae046
  | 6, 1, 2 => 0x2e078125b101ad8140f04810005660b8781204001e58b81e04a6400206168283c09020018b8090218c065b600028ec090200d4b857070101a5b62e0781c290216d8c41e0016c401862e0241c042d9ad8b81e488101a5b60502408110000d8b8092d88048566470283c09021618000a0f02406205
  | 6, 1, 3 => 0x2e07812577016d8b81e42824080362e0790a092b8118141e04810000b62e078128a2d8818b80e02000b618605078ae29020018b81e04b7c085b60007808000c0414b81e0680cb62062e078ae0d2d8818b84101010005b62e19812570216d8b8a104810065b62e0796c41000818000a0f024ae795
  | 6, 1, 4 => 0xb879f009020018001e048100200505078125d020458b80902380065b62e07812792d9ad95c0902000b65662e1d8080d0196d8b81e04884b66b60005c3c090200d4b85714810b65662e178120e0216d800170f024ae045188283c090200183c090200006106050781e090216183c092b81000106
  | 6, 1, 5 => 0x507812002c0818b81e0495d160462e16412112d9619241e0481000a963102408632d959814760f01000186668283c090008190e0a0f024ae0462e294120e0216d83c5f04810000b62e02418042496d8b80c02000b6e262e078ae0d3c96d8141e02000401860f03c12040a0018b80902124b6566
  | 6, 1, 6 => 0x2e0a812040196d8b82a0495c085b62e024b658101598b8040016c785663107812042d859814770f024080062e010005b1d9598c41e06800b620600028120e020014b81e02035c85b60507918090200d8141e46024ae046050781200102fd95c1e04810b658605078d009020018621e0481000206
  | 6, 1, 7 => 0x2e078085b2c0f18141e04810c60062e078085b2c0ed814090204400566001704a040696d4141e0481000e26470283c0900081800170f030080050b879f209020018b80907010b61860007c3c04068014141e0495c5204605079b609020018b81e2d010005b60507808003c8618005c04810b6085
  | 6, 1, 8 => 0x4a078ae290216d8000a0f230086c5052843c090200182e1e04810005864907812045896d8000a0f01006185000283c57020614b8090218cb65660bb343c09020018b80e02034005b6050781204319598141e04848080362e07882042d8918141e46824080062e02408612d9598001e0203400105
  | 6, 1, 9 => 0x51d83c04068018b8090880cb62062e0244a040016d8141e04811940063103008000196d8b8092b810b669605078080d000818c42a04810005b62e1a008002d99d8b81e06800b6206050781204089618141e0495c080362e0781204548918b86604810005b6050781204000ed8b80702000b63b6
  | 6, 1, 10 => 0x2e15c1c290216d9d61e04800b62060507808000c32583c09060100010631078120e0216d91c170f0240800618a483c09000818b80907010d85b60f02408002b0418141e07824002062e164120e0216d8b82902000b65662e0788200548818141e04811c00060f0240814088018b81e0216cd6186
  | 6, 1, 11 => 0x53f03c09020018b82a04810005b65707812002d8818145e0481000566050785409020018b809021d0b65662e078ae292d8818141e7d824080062e07852042d9618b809070101a5b62e10408002d95990e0a0f0240800605078080d001e58b81e021c4b61862e17818042d9618141e7d02408006
  | 6, 1, 12 => 0x2e0796c09000818000a0f0101a0352e07882042d9618000a0f15c080d50507808002c0619fa1e04810005b6518283c090200d9460a0f024ae0463102408032d9598c4092b810b65662e0240800549598140902000ac9762e07812492d88199a0a0f01000186050781204002c18000a0f024086b5
  | 6, 1, 13 => 0x2e078005b100ed8141e04848080063107812210216d8b8042d960305662e078ae293c96d8b8093c010b65662e1dc120e0216d8b81e04838085b6051783c09021618b80204810005b6000283c09450114002d0f024080052e07882032d8818b81e2095cb62062e02408632d9d582e1e0782408006
  | 6, 1, 14 => 0x2e11008002d9598b80909010b65663107808002db258b81e20810fe5b600170120e2d88147a0a0f024080062e078080d2d9ad8b81e0480d522062e0781257548818bc1e04810280062e078fc002d8818001e18024080050507882090200182e0a04810005662e0781204549618b81e0016c78206
  | 6, 1, 15 => 0x31078125d0216d9fe0a0f024080062e02408002d9a58b81e0495d045b6050781204019598b81e06800b6816050781257021598141e0484400206000c43c09020014c41e04810b62462e02422002da019fc0a0f024080060007812040002d4b80906048085b60502408000c15991c0a0f01000186
  | 6, 2, 0 => 0x507812042c0618b81e2d880481862e07888042d9618b88406010065b62e07812632d8818c41e20800b62060002812042c15943e0a0f024080060b87812040026d8b81e07834065b62e0781e570696d8c40c02000b65662e02408032d9598141e048300803605078120c2b81182e0a0f02408586
  | 6, 2, 1 => 0x57078ae040696d8b81e14800b620605230540902001814f40f0240800605078080d001618141e07810001863107818042d9618c41e04801522062e17818002d88183c0902050001862e01022032d86199a0a0f0101a006000240814001594b81e0995c085b62e03852040016d8c45f0481000566
  | 6, 2, 2 => 0x2e2284a040696d8141e42024080362e078125d0216d83c0902000401062e02408882d9598b81e2b810b61560007812040a16142e1e04810220063107812042d9b581459048300800631078be09021618005c04848225b52e0101a5b2c1598140902000d85660516412040015995c1e02034065b6
  | 6, 2, 3 => 0x51783c09000818000a0481022035051643c09021618141e02000310060507882040008181409020340056631024ae0e0216d82e1e04810020060f02408032dacd8b88c04838085b60f024ae042dacd91c0a0f0101a0062e07882002d8818b85908800b61863b0781204000418000a0f02440245
  | 6, 2, 4 => 0x2e078b658100618b80909038085b68082408002d959814680481000566050781204069618b81e0696c402460f0240814001b18c41e0480cb62063107812572d8819281e0495c085b62c87812040a0018b81e021c4b63b60f02408003c8418b809070a4085b62e000b6200c1598b81e02124b6186
  | 6, 2, 5 => 0x50781204004098b88406010005b6050781257070118141e078101a0062e02408032d99d82e0a0f02400206001701c042d86143c09020501a0062e07812910216d9380a0f02408006000283c57148114141e04811040062e010220d0196d8000a2c824220052e07812042d9b58c47604810065b6
  | 6, 2, 6 => 0x2e07808632d8618b81e14810b66b60502408630015982e5e0f02408006050780811000618141e04800401862e0241c040196d8b81e02034b69662e07888002d8818b81e0489c085b62e07812122d8818000a0480040565000283c09021254001e0481006105000781257020414c41e0495cf25b6
  | 6, 2, 7 => 0x51d83c090200d814760f024ae0462e078120482161815030f02408006470283c09021f18000a0f024b0205000283c04000f14141e04810062062e02530002da5d8141e0495c08206000283c04000ed5c20a0f024080062e164220d0016d8000a0f024087c53107818002d8818b81e0495cb6206
  | 6, 2, 8 => 0x2e0781204779ad8c40907010005b62e07812510216d8001704810005652e414be09020018b88504810005662e078ae042d8898b80906010b6166000781214000814141e42024080062e024085b0b1598c41e2f824002062e01c12040016d8b80d0016c405662e078080d2496d80000050241c044
  | 6, 2, 9 => 0x2e0794a290216d83c0902000b01062e0790a09021618005c070101a5b52e07812882d8818b84101000b62062e02408002da898b8a10480cb6206000283c090218d4b81e3f16c402462e0781a5b2c0818141e04800d8206051643c09000818003d0f024080052e07812042da7d8141e0495c08796
  | 6, 2, 10 => 0x31078ae042d8618000a0f0a4080052e024ba040196d8141e020441a0060007c3c09020014148c048100056605078120d000818620a0f0240020600028bc0c020014145e0f010001862e16412112496d8001e048f8080052e07812045396d800170f024085852e0781200830818b81e02000b6a66
  | 6, 2, 11 => 0x2e07812042d92d8b80906038085b6840283c09020018b80907010b65660b9643c09020018141e46024085862e0241c040016d8b81e04810b6086490781200548818141e048100107605078120e020018b81e22810b66b62e078080d3196d8005c04894085b50018818040196d4c41e0200cb6186
  | 6, 2, 12 => 0x6a0283c09020018141e450101a006518283c52020018141e84824080060b87812040002d8b81e0496c40ab62e07824042d8618b81e2d000b62062e0784a040696d8000a02000305650f23012040a00182e0a0f01000186050781204320018141e04810008062e0a812042d9618000a0f10408005
  | 6, 2, 13 => 0x52843c09000818b81e021b0b6b06668283c090200d8b8093196c40566668283c092b81183c0f0481000106000283c042c0614b81e2096c402462e02408112496d8141e0480040d762e07808002d8898b88a02034b65660502418040000d81409020000656605024ae04001599fc0a0481000566
  | 6, 2, 14 => 0x2e0790a090008183c0902050000360f024ae040a0018b81e090d4085b631078080d0196d8c41e2b8101a5b62e078125b0b0818000a0f11008005000283c09090114b85504838085b62e02442042d9598001e0205000185050781204638018141e0495c085863107812042d9ad8145e0f0101a006
  | 6, 2, 15 => 0x5182812040015982e1e46824080062e024ba042d9598b81e04ad0b62063107812043016d82e0a0f0101a006470283c090200d8b81e1a810065b6470283c092b8118b81e02220b61862e024085b1215983c092b8d00800605078125d02001800170f02400205051643c04000618141e04a6008006
  | 6, 3, 0 => 0x50781204003259460a0f0240858631024085b2c1598b81e2b8101a5b62e0a812002d8818141e04811ac0062e0796c41020018005c070a4085b5050791809000818b81e04810b66b62e02408032dadd8b8410016c405662e0796a040696d8b81e090101a5b600028080d001594141e04810010a6
  | 6, 3, 1 => 0x2e23054043616d8b8090216cda566000780814068014b81e04838b62062e00812002d88183c090204400106050781e090200d8141e07824ae0460507a1609020018000a0f024088852e078825b2c0818141e04810006d6050781204002058b81e04810e25b62e13012570216d8000a0f0101a585
  | 6, 3, 2 => 0x2e16412570896d82e1e4602408006051643c04068018b81e22010925b62e01172002d9598b81e209fcb62062e1d8120e0216d8000a0f000401852e024ae042d8218b86604810b66b6050788209000818b80f06800b65662e0241c042d881814092b838080062e16488110016d814090601000566
  | 6, 3, 3 => 0x2e07812ba0216d8b8090196c405662e0241c043c96d8b8092b96c405662e010c65b0c1598b81e07834b65862e079140d2d88183c0f240240800605078120c02161800310f024002052e078080d4416d8141e04810b0566050781204002fd8141e0480006206050781257000818b85904844065b6
  | 6, 3, 4 => 0x141e04810b1026
  | 7, 0, 0 => 0x2e1643c090216cb0e5c0f010005b0c401cb81e20810005b103970120406800b6567001703c092d88048c5c0f21012040196dcc41e04810005b2b3970b20906010005b72e02408003616cace5c2c82408002d959cb88c1502408002db971e81e04810005b72e078080d0016cb0e5c0f03c08002d861c008e050781204003000b81e2f8101a006
  | 7, 0, 1 => 0x2e07812002d88030e002e024005b101598005c0f02408492db1703c0902000b70272e078125707010b6e5c0f03c080d0016dc00ae0f02408002db000b81e2b8a4085b62e078120441000b6e002e16412110016d8b86804810005b2b39703c0902034b65872e0781204002a440e00050781e09020018b85e0f024005b103800b80902044065b6
  | 7, 0, 2 => 0x2e07812003616c40e5c2c87812002d881cb81e0495c08792db800141e04810220062e079080902000b6e0000170120e0216d4b8760f02408032db970ec1e0495c085b72e40c3c0902000b6e002e078125b2c0818005c0f010005b1e31703c090200cb62072e07812570216c40e002e07808002d8ed8b8090218c005b2b39703c0408800b6187
  | 7, 0, 3 => 0x28bc1e0481000c5c0f02408002da01c005c0f10408002db1703c8c04810b6587310781204001e4b6e5c0f0241c040016dc005c0f0a408002db1703c0408834005b72e23012040016cace5c0f0241a002d881c005c2f03008002db170bc1e02000b6187311d83c0902000b6e620f02408002d881dec620f02408002db800b81e04810c65b6
  | 7, 0, 4 => 0x2e078120463800b6e5c0f024ae042d961c0017050781204003170bc1e02034005b72e2843c090016c40e002e078085b2c0618001e04811e0002db1703c090016c40d772e02418040000cb6e5c0481000032d959cb8092b810005b2b3800c41e04810065b6001883c092b810b6c002e0781204002a58b81e450101a002db800b8040016c30566
  | 7, 0, 5 => 0x3c090205000a0031078be09020018b81e7c97c1204003800b80406800b6566001703c090219400c00000283c0902161400620f03008002db1703c092e810005b72e1643c040016c30e000b878be09020018b81e04a6008002db800141e0481000186001703c4402000b6c002e07812120216d800000502408002b29703cf82f82408007
  | 7, 0, 6 => 0x2e024ae0e02000b6e00050781204068018b80906010005b2b39703c0f04810065b72e0781e092b810b6e5c0f42c12040016dc005c0f02408882db1703c0902000b66d72e07812040016d02e002e078080d2d9618000a0f02408003631703c0902000b6c9700028b21e0481000c5c0f02408d60016dcb81e46024005b1039883c0902000b6587
  | 7, 0, 7 => 0x17012043196cacc5c2c87812042496dcb81e04810b65872b9703c0902000b6b7700000141e0480040a620f03c12040016dcb81e02000b6181db9703c090216cb10272e078120c0216cb0e5c0f024085b2c159cb81e04810005b5fb9703c090000cb62072e07812570016c40e5c2c878080d0016dc005c0f000b6200c31703c4104800b6207
  | 7, 0, 8 => 0x2e078120c0016c40e620f02408110016dcb81e04800b6202b3970b20902044005b72e1643c0908800b6e5c0f024ae042d9adc00000b878120400297012040016cac677001703c850481000c5c0f23008002d861c005c0f024085b0b3000b81e06800b62062e07812040880cb6e5c0f024ae040896dcb80902000b6563ab9703c090216c40247
  | 7, 0, 9 => 0x141e0200030a5c0f29412570216dcb8760f024085b2c39703c8c02034005b72e02408003c96cace5c0f024085b2c081c005c0f0241c042db170bc1e04810065b72e1783c092b810b6e5c7687812040016dcb81e02000065b0c39703c5702000b61872e1d812040016cace002e0a812040016d8b80902000b6202b3800141e4602408006
  | 7, 0, 10 => 0x1703c0910810b6c5c0f02408002d9adcb85e0f03008002db988bc1e04810005b700170120c0200cb6c5c0f02408032d861cb81e0495c085b0c3970bc1e04811105b72e07812f102000b6e002e02408032d9598005c0495c085b2b3000b81e450101a5b62e02530040016cace000507812040000d8000a0f024ae040031703cc504810005b7
  | 7, 0, 11 => 0x2e07812040016d2ee5c7a078080d0016dcb81e0495c086c2db800b81e20800b62062e1643c090200cb6e5c2c87812570216dc000005078080d0029703c040016c305670028c141e0481000c003102408002d9598005c0f024ba042db000b81e04810b62462e1643c4402000b6e5c0f02514040016dcb81e0203400032db9703c5702034005b7
  | 7, 0, 12 => 0x170125707010b6c622c87812040016dcb81e04b1c005b103800b81e07834005b6000283c090601000c5c0f02400792d881c005c0f024085b36b000141e04810005662e07812040680cb6e5c0f024ae040696dc005c0f02400a9103170ec1e04800b62072e02408002d960ace003107812042d9618b81e5282408002db9703c090216cb06d7
  | 7, 0, 13 => 0x1883c090016c40c5c0f03c12042d961cb81e2b8a408002db8003c0902000b6b36001703c092b9e4b6c5c0782408002d959c005c3b02408032db0015c1e02034005b62e02408110000cb6e002e07812032d8818005c0f024ae5b1031703c0406800b65672e3dc3c0902000b6e5c0f02408002d8ddcb81e04800b620123970ee1e0495c085b7
  | 7, 0, 14 => 0x2e07812040016dc4e00050781204000818b81e0495c52042db9703cdb04810005b72e07808003c96c30e5c3b87812040016dc005c0483808002db1703c8c04810065b72e07918092b810b6e5c0f024005b102fdc00000f02408000829703c6804810005b72e07812002d96040e5c3b07808002d861cb81e02000b6200c39703c092e810225b7
  | 7, 0, 15 => 0x2e1d83c0406800b6e5c0f0101a002d881cb81e04810225b2c39703c092b810065b7000283c0902000f2c5c0f02408002d8edcc41e4602408002db800b81e46010d85b62e2843c0902000b6e002e07808032d8618005c0f15c085b0c31703c090218cb65672e07812120200cb6e5c0f02408630016dc000a3b0781204003170120408800b6567
  | 7, 1, 0 => 0x2e07812040016d60e002e07812042d9ad8b8fc0f02408002db9883c0902000065b731078125702000b6e5c2f02408002d959cb81e1502408002db9703cfb04810005b7001883c040016c30c5c0f0101a003c96dc000005078120401a9703cfa04810005b700000141e0495c08a5c0f010005b0c325cb81e07824005b1039703c0902380005b7
  | 7, 1, 1 => 0x2e078120c0200cb6e5c0f02418570216dcb81e04810065b2b3800141e04810005862e07812570216cace5c0f02422002d881c00cd05078120400317012040016c305672e078820902000b6e5c0f02424040016dcb85e0f024085b2c3800b81e04a28085b6001703c040680cb6c002e078ae040696d8b81e02000b6580c397012040016cac977
  | 7, 1, 2 => 0xb81e04810b6580c3800b8090216cb0566
  | 8, 0, 0 => 0x2e07812040016c30e002e02408002d9598b85e0f02408002db9703c0902044005b72e0781e0902000b6e5c0f02408002d961c00620f02408002db000b81e04810065b6001703c092b810b6c5c0f02408003c96dcb8760f02408002db9703c0902000b62072e078120c02000b6e5c0f02408002d959c005c0f0101a002db000000a0f02408005
  | 8, 0, 1 => 0x1703c0902000065b72e078125702000b6e002e07808002d8618b81e4602408002db800b81e04800b62062e078120406800b6e5c0f02408003616dcb8590f02408002db800b81e04810b6586
  | 9, 0, 0 => 0xb81e04810005b6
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
  | 0, 0 => 0xffff000ffffc0fc0000000000000000ff0f000ffe7c0fcb3c3c0033f8f03f0cc0c000ce2300003fffc003e47f0000cf0f000c903c00033033cf3388cf38e
  | 0, 1 => 0xff0ffc0ffe3fffc33c3c0033f8f0000cf0f000c903c0003fc3c003e40f0000000000006e400fcbffffffea46ac80dff0ffc0f903ff000c3c3ffcc070ffff
  | 0, 2 => 0xffffffff91bff034cfcfffcc773ffff30f00ff36fc03fff3c3c002240a0000ff0ff00f903fc0033c3c0033f8f03f0cf0f000cfe3c000000000015b9537f2
  | 0, 3 => 0xfffffffe91bf2037fffc003ffff0000cf0ff3c8902bc03b3c3c0033c8f000000f003f001800037fffffffe47ffc0ffffff3ca91ab003003c00fc1bf003ff
  | 0, 4 => 0xffff000ffffc0fc3fffffffa46ff80dcf0f000cf23c00000003cf00000f00effff0c3f91fc300400000f01b8003feffff0c3ffffc3fc4c3c3ffcc070fc0f
  | 0, 5 => 0xcf0f0008902800033c3fcf3240ff00effffffff91bf20373ffc0ff247f000fcf0ff3cc903fc033fc3c003fc8f0000cf0ff00c903fc0033c3ffff3f8ffc0f
  | 0, 6 => 0x30f0fff301c3fffffc3fff2a40ac80ccf0f000c903c00033c3fcf2240ac00cff0fffcf903ff033fc3ff03a40ff800fffffffb91ebf03ffc3ff03e40ffc00
  | 0, 7 => 0x30f0fff30dc3ffffbf3f2cba46fc80dfffffffe91bbe034c3c3ffcdbf0ffff000000006e000fc3fc3fc03e40ff000fffffffe91bf2037fffc30ee47a0c01
  | 0, 8 => 0xcc0c0c3ce23031c7f3f030ff8fc0f81fffffc3f91fff007fc3c003e40f0000ffff000a91a8000000000011b8533f2ffffffff91fff03f3c3c003240f0000
  | 0, 9 => 0x30f0000301c00fc333f3c0f237cf071fffffffc903fc033fc3c003ff8f000030f0fff301c3f03ffc3c0ffe40f03ffcc0c000ce2300e03fc3ff02a40ac800
  | 0, 10 => 0xcf0ff3ccfe3fcff80003ffc0000ffffff0ffc0ffe3ff0000003cf01b80f3fe000000046e140fc3fc3ff03a40fc800cf0ff00cfe3fc003ffffffee47acc0d
  | 0, 11 => 0xffcfff2f91bff037fffff03fffffc00cf0ff3ccfe3fce3bffffffc00000000aacacb2a91ab2037fffff03e47ffc00ffff000ffffc0fc0cfcc30cc7730c71
  | 0, 12 => 0xfc000003f003fffc30fffff0c01eecefb2e91bbe0373c3c0033f8f0000cc0cfffce233fffffffffffe40ffc00cc0cf3cce233cffb3033cf3388cf000
  | 0, 13 => 0xcf0f000c903c0003ffffffee47ac80d33f300031dcc00033033c03200cf00030f00c3301c0300400000015b8537f00000f3c00003cffbfc3ffffe40fffff
  | 0, 14 => 0xfffff3cfffffcffbffffcf3fffff38e0000f3c00003ce3b3033ff3388cff8effff000ff23c0003ffffffcc0700c01cc0cf3ccee33cffbfffffff240f0000
  | 0, 15 => 0xcc0cf3cc8033c03bfc3fff3e40ffc0e000000016e40dfcb3033cf3388cc00cfffffffffe3fffc3ffffffea46af80fcc0c000ce2300e033c3ffff3f8fffff
  | 1, 0 => 0xfffffffeffbfeffc00000015b9503f0ffcfcb2f91bf2037fc3ff03fc8ffc00cc0cf3cce233c0333c3c0033c8f038000f003f001c0003c0003ffc0000fc0f
  | 1, 1 => 0x8a0af3c8902bc03bfffffffffffc80dffff000f91bc0003fc3fff3fc8fff8ecf0ff30c903fc0333c3fcf33c8ff38e00f003f06f800ff73033c03388cf000
  | 1, 2 => 0xfc0c3c030cc3700c71ffff000ff3bc0003fffffff240ff000cf0ff3ccf23fce3bffffffcc070fc0fcf0f000cf23c0003fc3c003e40f0000
  | 1, 3 => 0x33f30c031dcc30033c3c0033c8f0380cf0ff00c903bc003ffffffffcefff8fcc0cf3cc8033c0333c3c0033f8f0000cf0f000c903c00033c3ffff3f8fffff
  | 1, 4 => 0xcc0cfffce233fe3c03c00001bf003f0ff0fffcffe3ffffa2023cf22008f00efffffffeffbf2ff403c3ffc0370fffffffffffffffff03f3c3fcf33f8fc3fc
  | 1, 5 => 0xfffffffa91abf03ffffffff240f0000000000036fc3ffff3033cf22008f00e00000000000000033033cf3388cf7febafafffb91ebf03ffffc003e46f0000
  | 1, 6 => 0xc30000031c7fffffffe47ffc0fffff0c3f9dfc31c73033cf3388cf00e000000006fc00ffffc3ff03ff8ffff0cc0cf3c00003c03803c000c03700071
  | 1, 7 => 0x30f0000301c00003ffffffee46afc0d33f30c331dcc20040003ff00000ff8ecf0ff3ccfe3fce3bfffc003ffff0000cf0ffc0c903ff003fffc003bfef0000
  | 1, 8 => 0xfcfcffffe3f3fe3f3c3c003240e0000ff0f000ffe3c0003fffc00fffff0071fffffffa91eb203cc3c3ffcdbf0ffff30f00c3301c031c400000001b9037f2
  | 1, 9 => 0xffff000effbc0000cfcc000c7730070fffffffef3bbee3fffffffee46bcc0d000000006e000fc33c3c0033c8e038000f000006fc0000003c00fc1bf003ff
  | 1, 10 => 0x3000fc030003f0033c3c0033f8f0000cf0ff3ccfe3fce3bfffffffffeffffdcf0ffff8902b2037fffffffbfefc80dff0fffff903ff03f3033cff388cf3ff
  | 1, 11 => 0xcf0ff00cfe3fcfc000000005b9107f2ff0ffc0f907ff00bfc3ff02a40afc00ff0ff3cff23fce3b3c3fcf33f8fc00c30f0000301c000033033cf33b8df3fe
  | 1, 12 => 0xfffffff00003c03800000004311047033030c03100c30033030003388c0000fffffffa91abf03400000fc000003fffffffffffffff0373c3c0033f8f0380
  | 1, 13 => 0xbafacf3b91eb303400000001b8003f0fffff00fffffc003fffffff200cf000fffffff301c00003fffffffbceec80defcfcb2e91bf2036ab2bffea46afc0f
  | 1, 14 => 0xfffffc0fffffffc3ffffffffffffc00fffffffeffbf2037fffc003ffff0000ffffffffffff2ff6eb2bfcae46afc0dcf0ff00cfe3fcfc33c3c003240f0000
  | 1, 15 => 0xffffffffffffee3fffffffea46afffffffffff001c0003fffffff3ffffff8eff0f000ffe3c0fc3fc3ff03fc8fff80ffcfff2fffbffff7ff3fffbfcefff8f
  | 2, 0 => 0x10040d00aab2befaa46af80fffcf000ff3bc0002ef2f3cae46bcc0dffff000ffffc0e000c0c00007030070fffffff00003f00000000f01880038e
  | 2, 1 => 0xff0ffc0ffe3ff0000000000000037f2ffff000ef3b80003fffffffbceecb8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0a3ffffc28b7c3e8005c3f4002d5f000a00f024280083ebd75c3f4f5ff5fc50a28fe2c2802bc1428a3c0b0a00a0faf5d70fd3d7fd7f173cf3f8bcf38e
  | 0, 1 => 0xffaffd7ffd3fffd7ffc28a3fff0a00a000f5c00003d7483c002803c000a000000000000240000bffffffebf6acaddf00ffc0f003ff480003d75c000f5ff5
  | 0, 2 => 0xfffffffffdbffff40ebd75c074f5ff50ff003f0ffc00b7c3ebd75c3f4a4ad5f00ffc0f003ff483fffffffffffffff0fa00000fd000000000000140953522
  | 0, 3 => 0xfffffffafdbf7ff7ffc28a3fff0a00affffffffffebab7fffc28a3fff0a00a0ff003f0fd800b77ffffffffffffffffffffffafdab2b743fc00fc3ff002df
  | 0, 4 => 0xfaf5d70fd3d7fd7fffffffff6ffffdfc50a28fe2c2802bc1428a3c0b0a00a000f5c00003d74803fc00fc3ff002df0faf5d70fd3d7fd7c1428a3c0b0a00a
  | 0, 5 => 0xfffffffafdab2b77c17ffa3c0bffd2afffffffffdabab74017d7a000bf5d2afffffffffdbffff7f1428a3f8b0a00af00ffc0f003ff4803e800003f400000
  | 0, 6 => 0xf05fffff02ffffffffffffebf6acaddf00ffc0f003ff483ffffffebf6acaddfffffffffdbffff7c03ff03c00ffd20ffffffffffebab7ffebff5fff4ffff5
  | 0, 7 => 0x3af5d701d3d7fd6bfbf7debf6fdffdfffffffffdbbef77ffc28fffff0a2df0fa00170fd000b57c033c03c00cf100fffffffffdabab743ebd75c3f4a4ad5
  | 0, 8 => 0xfc53aebfe2ceb1ec3031450380c5384f00ffc0f003ff483c03ff03c00ffd20fffffffafdab2b74000000140953522f05ffe8f02fff4abc002803c000a000
  | 0, 9 => 0xf05fffff02ffffffceb3c0fc74cf151fffffffffdbffff7ffc28a3fff0a00a0000000000000003c00285fc000a2d5fc5cf3cfe2f3ce3bfebff5ebf4acad5
  | 0, 10 => 0xfffffffffffffffc003d75c000f5ff5fffffe8ffffff4abffc28fffff0a2df0000000000145483c03ff02800fdd20fffffe8ffffff4abffffffebf6acadd
  | 0, 11 => 0xfacfff2fb5bff6f7fffffa3fffffd2afffcf3cffff3ce3bffffffc12000240aacacb2ab5ab2277c17ffa3c0bffd2afffffffffffffffc0e8c30c07430c71
  | 0, 12 => 0xf5c00003d7483ffc28a3fff0a00afacefb2fb5bbe6743ebd75c3f4a4ad5fc5fffffe2fffffffffffffd20fff60fc5fffffe2fffffff173cf3f8bcf30a
  | 0, 13 => 0xfaf5d70fd292b57ffffffffffaeadf03a000001d000003c033c03c00cf1000000000000000000000000140053520000f5d70003d7fd7c03ff5fc00ffff5
  | 0, 14 => 0xfffffffffffffffffff3cf3fffcf38e000c514000314e13f17fff3f8bfffaefff0a28feac2802bffffffc12000240fffcf3fffff3cf7ffffffffd200a240
  | 0, 15 => 0xf05cf28f02f3c42bc17ffa3c0bffd2a000000050240800bf173cf3f8b8e28efffffffffd3fffd7ffffffffffaeadf0c0c5140e0314e13fffffffffffffff
  | 1, 0 => 0xfffffffffffffffc000000140953522facaeb2fb5aba277f17ffa3f8bffd2afc5cf3cfe2f3ce38303d750380f5fa40050028002c00028000000000000000
  | 1, 1 => 0xfadaebafb7eba27fffffffffffaeadffff0a28ffd828023f17fff3f8bfffaefacfff2fb5bff6f7f17fff3f8bfffae0ff003f0fd800b77f173ca3f8bcf10a
  | 1, 2 => 0xf5d70003d7fd40e8000c07400051fff0a28fffc2802bfffffffd20fff60fffffffffffffffffffffffd2b0a24afc5ffe8fe2fff4abfebff5fff4aead5
  | 1, 3 => 0x3a30c001d0c30803ebd75c3f4f5ff5ffaffd7ffd3bef57ffffffffffffffffc5cf3cfe0b3ce303ebd75c3f4f5ff50a8f5d20b53d76d43ebd75c3f4f5ff5
  | 1, 4 => 0xfc5cf3cfe2f3ce383fc00fc3ff002dfffffffffffffffffe1638e3e8b8e08efffffffafdbf7ff40ebd75c074f5ff5fff0a28fffc2802bfffffffffffffff
  | 1, 5 => 0xfffffffafdab2b77ffffffc120f5f600000000f02c2802bf173cf3f8b8e28ef050a28f02c2802bf173cf3f8bdf7aefadaebafb7eba27ffffffffff6ffffd
  | 1, 6 => 0x30c30000c31c7eb7ffebedfffdbf03af5c301d3d75c7f1428a3f8b0a00a00000000b7c0027fc03ff03c00ffd20fc5cf3cf42c288280e8000c07400051
  | 1, 7 => 0xf050a28f02c2802bfffffffff6aeadd03a30c301d082144003d750000f5fa4fffffffffffbef7c3e800003f400000000f5c00003d7483ffc28a3fff0a00a
  | 1, 8 => 0xfc5cf3cfe2f3ce383ebd75c3f4e5bd5ffa0a00ffd028003ffc28affff0a05bfffffffaffeb2b7fc1428a3c0b0a00a00030c30000c31c4000000000951522
  | 1, 9 => 0xfff0a28afd8200200e8c30c07430c71fffffffffffbef7fffffffebf6bcefd00000000000000003ebd75c3f4e5bd50ff00280ffc0002801400a000b0000a
  | 1, 10 => 0xf000a00f000280003ebd7003f4f5d20ffffffcffffffebbfffffffff6ffffd0faf5d70fd292b57ffffffffffaeadff00ffc0f003ff483f173cfff8bcf3df
  | 1, 11 => 0xfffffffffffffffc000000000910422f00ffc0f027ff48bc03ff02800fdd20fc5cf3cfe2f3ce3bffffffffffaeadf0000000000000003f173cf3f8bdf7ae
  | 1, 12 => 0xffffffff4ac2892800000000001042000030c00000c3083f173ca3f8bcf10afffffffafdbf7ff4000005c000002d5fffffffffffffffc3eb14503f4c5384
  | 1, 13 => 0xaacacb2ab5ab227400000002d400095fffcf28ffff3c42bfffffffd20cf340ffffffff4ac2892bffffffffffaeadfaacfdf2ab5bf76f6ab2b2caad6ac89d
  | 1, 14 => 0xfffffffffffffffffffffffffffff6afffffffafdab2b77fffffa3fffffd2affffffffffffffffeb2bacbed6ae89dffaffd7ffd3fffd43ebd75c120f5f60
  | 1, 15 => 0xfffffffffffbef7fffffffebf6fdffdfffffff04ac0092bffffff3ffffffaeffaffd7ffd3fffd7f03ff53f80fffa4ffefff7ffdbffff7fb7fffbfdffffbf
  | 2, 0 => 0x50240800beb6baebedfae89ffed0a28ff7c2802aab2f3caad6bccbdfffcf3cffff3ce380e8c30c07430c71fffffff0483d7d8031400f038b0028e
  | 2, 1 => 0xffaffc0ffd3ff480000000000051520fff0a28fffc2802bffffffebf6edbdd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 268 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 268 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 268 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 268 then wireAt i else 0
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
  | 5 => 319
  | 6 => 645
  | 7 => 294
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb9f9972f7f06e6af19ce388dd8f9a4dd4d24a74d04614aecee49f86cda6bcecc087745dbf3ffe06bbf7d8a1b1f6a7df9baa1509857a8cb6841dcaa5776856d06516e8706500f4684b6c8664457a8a8c3abbc4aa398f1ff62f0e5f6b1d13116206cf064901938f3f
  | 5, 0 => 0x33d419e23333e21e3226a49631970954314ba0072fd25a892cec998b2c764d172b5d56462b4353bd2b00cac52a0e0e63291ca36727ce1bfe27cc7fcc279ea59e25bfb8532598427b257bc7e8250827b1245da668244608c223deae8223d65da32394fc3d1d8aa94d1d6aae561be2997d17ba76ca1791420c162b338515cea80415ab8ce114be6ac513acb3b513030bfd12fc35c010ed3d4e10828961105c3cf2100b07a30f87b3020f3477de0e9cec310dc1c6470ca58f0a0b2c5dc80adbce370a8c03230a3c86dc09cfe72009a0a2540935a7370480186403f3e89703cd158c03889a0b0284bc32021dea4a01ceb54101b938fb018dc9bd010b65c100e861ab
  | 5, 1 => 0x564d5e1c56040306555323225520b968550fa56054449143539caf68534878ba531ef0fa531d3ab352d230a751da304c51ae1dcb5177e3f65069d83e50199e0f4f7a8e894f6b50084ef854744ed77c7a4d5ce3884c56deed4bc73d9b4b955b714ae6c9ac4a10f20049b647d149a8430e486db1d2485c975d471a9d404712551846d375ab46c7e5264657cc4b46172f8e45a326de4421f29f43e56f6e436f3abd42b50c374264e66041a1615f414ba6f641372968412da19e402e10f43e694ac33dac713e3cb0cf763c72dc2f3aba1fbb3aa6d8233997b99638c71efe389630c837f974b13787309d36fba9203595d76f354046c134decf3f3481f3a133ed375b
  | 5, 2 => 0x8599969d8542d72c853a42e584f196648371014282dae3cd81c38bf67f7ac8547dbbc6da7a2a7ba479734cfa78d23f6d778dcf387761cbeb76f2fb557398568972504b227068fb2a6f9aa96d6f7333956ead8b4b6cfc4f4d6c5c019d6b8fd9a46b7f80dd6a52dc296a41c82168a559a86861024166e0408c6690c7dc66341fa365b89be165ab7aed64099f3b61067820601697685fe06b785f95986d5f1baf2a5eda65cf5ec931395e90a95f5e75463c5e6933875e0817c75da7f2015d00153f5cce6e7c5ba7815a5b7b5e145a162ae859d2ceee597b688a5959d9fa591c380b590d0001581e293e581b5c8f57d02cc9579789b85713737b566f6961565db6e3
  | 5, 3 => 0xba6e89b3b9adf2b9b8f55430b7b37259b6d88ab4b688ae57b57f71c0b4b420c5b4878a98b2ec7750afe7f8a5ae3de986ae1673aeae0b4021adf7009fadb8f89ead90e4b0ac03c26eabd2b78caaedc510a858d427a7caa5b9a6b7af1da6614078a637bbf0a5a80242a52afb91a4d7930ba430dc4ba3d60823a369e7a0a2a3ac87a18875b1a16e6740a160ffd9a1568b96a15544549f55b03a9dc792ba9cdcce959c867fcf9b172c239abde5939a515cb798edefd998b2736296ece46d96787709930ce30590f671f88ff5b4ee8f6d88f78f1f99ae8f1310d98ea56fbb8e37c4df8d7471df8bcdef5989a5386d8948acec8941d37a8804582e8726b89d86d6f5b4
  | 5, 4 => 0xfd55dffefcfcb6c5f654e8b5f57a31b9f4c05930f372ef83f2e988a2f13472f5eff46dfceeb28ad4ec9c9280ec95cff5ebc6319dea5accf3e938a70fe6de666be617f782e5f081aae4d4b37ae0e1281de08dbb5fe07fef55dc03cc03dbff425fdb0d1809da2176f4d98dbd3ad906a990d8ee01f3d80b45e7d3bf108bd1df4948d1537f9dd12c09c5d0cb12b7cfa0ac74cdff4cc3cde11f2dccf56d72cba940c2cac1f238cac0cf3ec9d7bbcbc9c76304c8443e07c7e401e5c475f996c3d4efc9c331f483c2ccaf43c2518162c15055eec0d5493ac01f6439bec2f8acbea5d573bdf2b090bd2247f6bc9936adbc4ff9eebbca5592bb6c91f9baaf4972
  | 6, 0 => 0xe8bfec20dad318c0d8687440d7be6840d7a66490d58c03e0ca4f57c0c62c88b0bcd61570bb309740b7562550b486ca20b1f457d0b02a9570a82318909edd585099bd7f7094cec4208ffb71f08eb11d108ae8ac9087712f80868352708497536083052a9080a58d50808dcd107e2e2fd07d9ed9c07b277c407779c7706747eca063a013b0630c5f605f7eb6805dced0505a617bc0573298d0524aa2c04ee497a04eaefff04b855d004a8ba3f041a073f03e0e67c03addc1b038666430379bf6e0373d02203037ec202f5b125023e5948022fe1b9022b64c80203eef001d2e16201b1c9c7012c0b21011f664b00ea61a600cc74db00959d18007745680045c762
  | 6, 1 => 0x1d2d8b891cea6f001c9da3181c92a5c71bbefd001ba8fd461b1813861acafc521a498a211a206c3b19f58fc0199bdb5e196a740b1952415619522e491923c09e190d0e0418fc4ac618c510ff18917f941855e90c180559ee17e3400617c67da717be51cc1774e2f1176c3e8717478e2b16bcb16116a873c016953b89165469c11634b3ff15e9c523156f69b21554931b150de10515025db914ea550814d0907e14be6ac5146893f714411e1f13b13c8e133cdfbc13109d3512e6d71512dc1a0212773446127484dd122abc1511fe55591182c6e91149d8ca10a93701107ac06410704d8510449474103245fd0ff03ee00fa92abb0f4a4de70ec214200e9c73e5
  | 6, 2 => 0x2f89bd162f1e45d72e8fe2ee2e3e0f752dc3f7342dc3a2552da924992beed4222bd957dc2bc75e4a2bba6ef62bb374cb2bb1e2042b6bc2712ae871d02acab0352a63f1352a2da5722a0caffe2a0366ad29a817bc29535fb9292d130828c57f4a28a690a8283eb27b281d34a227e42c1d26f3597926c1e40b26b5050e26b4e9aa26ac83f526847d81264c30bb25db59c225382dc524fbaa94246fd2e6245a7037241a1c8a23eecc9523a8da942333ba66230c448e22d439e5228df528228dce742261e21c224d0eb52215391521fecac421ba7ac721b933852199873d218c77bb210d82f720aa9409209f7cb61eac4aad1dac9b8d1da98e921d815c911d7f1554
  | 6, 3 => 0x4615eef645701e22450f668644e3171544c1679b447ea66843a5743a4396e0ce4392a39e4343aa7c42db475a426dcc1241f8fe534197cdb141598a98405963f73f8b2cfe3f8979b43f52d6003f11611b3f1053e43e85827a3d9b459e3d48c2b03d30ea2b3d232ade3cfbb5063c4bfbb63bb6a0423b158b593a7015203a40868f3a34dc6539a7d1e339a7ba4139805c0b3953e939394c3f4b3929df2738a997b93843e30a3834da0837f656f7377f3176375ce3c336ec9d883690e87b364ca68836157e2535fdbf9935cb99523582312935389f9734b7dd44339944133387c5c433489dc633362b0e32c927a132248a3e322057b6321de2bd304dfaaf3022c309
  | 6, 4 => 0x5b27966f5ac80da45a75721d59cb03925941a5d45912f7f7589b9a1a57d2f2fe5733b15857258dfa570b361756d50a2756afee2b55c348e955b9fddf556f009854c5a58354b368f3547454f75406b76c53c061ca53b79f14538a35da5380e1fd5330f1a05325ee4351a88ed9518ce16f517e1e77512770e14fb9d9364f45eff94e7d24764e64a8444e1f29c44e0116c54df67c844dcf06ac4db51b1e4d8da5464d28a2c64cee62974c6a53a54c3e803b4bb01ac64b3d20a54ab453ea4a94ba174a5c32b84a428a1c49ea000549d17488497a280d492e3a0048bfad1f48bbeb90486c4061485e74574834cee6481377d147527a77472212fe46c26b4e4696a961
  | 6, 5 => 0x715db15b712d46227107bc097086eda0701f4d266fcebf566fc7ff896fa794de6f3ffe686eb916036e4d57c86d69a7736d0134a16cf1b3e06c5e9d666b7ebd4e6aca05646a6341346a4ef8b06a18b66369904ec968c6e6ad68ac31b3688969a46861f3cc67f5cfbb67cd5c8c67637e5566f11edd66dab19a665993a265f27bf664bc60f1647004a3645fd57064541f1d6424cf2c63b6134d634870ae6332d2266302cf9762e73ddf62bfc807625ac58761b265a1601697685fbde9075fbb53b05fae7b465f7708e05f734c1e5efeee205ed778485e4b423d5e3446a55e336db75dccb1805d82e8b85d72b6045d6eca4c5cee1daa5cea8a0c5c9ede325b40b6ca
  | 6, 6 => 0x8b347bb28b253ef28a008a5989f1e63689d91481886f6ee387777b9e8726b89d86eba3f086c7bf39862411bf85edce3185785a4184ffe6e484ec434984c9baf484ac15dc841558478277192481549c758133925c8131286b810c1c8480bac3b0801009e77f773bc27f3fb4bd7e81cf3f7e64b0247e3d3a4c7e09b8877dbad50b7d8a11e37bbb79ff7ba6c6d47b519ae07b020a837a2a7ba47a0bcd8c799aad6a797337927901513c78cf57d47859d64b78325ab878284dd577391acc769dcb33767b71337663230a76409e73760633f3758c4baf7550a86f74f055e774a92ba1747c9626743110e174099b0973e87535730ae2ca71bf5ad071ae6c2271959c78
  | 6, 7 => 0xac670bebabcda978ab3644beab0a5678aa939139aa4b3225a9bb98f1a97fe661a977c481a90c26a0a858d427a68442b1a6768364a60eee3fa5d0888ea5c52577a536a948a4d36ceca49f1336a39de7a7a2b12677a298a4bda2669114a1adee19a074b5ca9fd7f9b39f67cab99f4d72d69e61e4d99e48538f9d90ff929d00bb7c9c48f42b9c238b4b9c234dac9c029e8999fe8269992a250997c0603d97680ef197554c44974ac49f9708476996c57ec8963de8ea95422ca893cf753793c2201a933bdb4893322264929e6f7790fb286990d8e9959020dc258fc4b2748f9f384a8f04a80d8e3373fd8e2f34a98dd70a958d5a4cea8ce6acb38c8712ec8c6b3d8d
  | 6, 8 => 0xce833a23ce12a4a5cd9720e3ccdc6cc3cb72b55ecace097fc9d7bbcbc889aa48c7f4a191c6fa342cc6a7b63bc65a3726c5867703c52822b3c515d8a1c4f95e25c4bdbacec3bd0207c3773212c1f2d9eac17b1badc17757afc0ffcc39c0eb8503c0a8d512c02f5b6bbff9e191bf7d54e6be4dee63bd31a824bd2247f6bb7b346abb6687a2bafd75fcba058fadb9fbb71eb94d5030b91842b7b8ec8788b8b8baf5b79f83c1b749d50ab5c0392db53b688ab4a88827b3785329b3747b57b373e073b2c54eaeb2bbaaf8b232de3db21c07beb194ccd3b1026bc0b03b1c5fafb9b57eaf923fa6aeb1faadaea09d51aea0371bad81abe0aca4697bac9a31b2ac6f563b
  | 6, 9 => 0xf621bfc9f61649e1f5d91d5df40241faf3f5b0b6f2f22c7df183bd6ff0def936f0ce4995f082a9efefd59349ef6751fceecd73bfed32b949eced51e2eb3245e6eb066107eab968cfea86eae2e97418c2e8434d79e7b808aae76da064e69fb974e59a4bdce550b788e3783237e3583f9ee3342570e2ee05f0e0ead649e0cfc624e0b0c46fe0a94fffe0702095e006dd15dfabe95bdf4050eddf3048b0dec38df5de09f3fcdd8796e4dcaa6af4dc183378dbdf4d45d847802cd724fcabd6906cdfd67cd47fd56a5eced529c7e5d43a869fd2bf663fd2074d62d1f71012d1dcc22ad1436e4dd0e183dfd0ba0e07d0499ac6cf7c150dcf6a3cfccf4861c2ceef16e3
  | 6, 10 => 0xffdeb785fe56fc0bfc9bedc6faca1af5fa82da49
  | 7, 0 => 0x212bd53220bd10b4207806de200a811b1fe30b431f47ae601eb180c41dc5370d1d0c61251c1160c61a28899f19f5b22a19ce3c5219b15e6819524156175be9b2168319a4167ebc1d15dadce114c25be7147be17a141f8fdd13b478a212cc21d111f546a611c9fc59107ac064106f5f361053e4241038dfc10fb8102d0f88aeee0f52f7e70e62c7b30db3a33c0b8bbf6b0b19a1d30b198ec00ae68dfb0ae213d909d69a710954eda10890a29b088c92c208692cc30801277907cb40340766c93f06d97359064069db0626d8910499b2c10402104d0346c6ec03320e7802fbbdeb02f5fddb02cb099502c7e1c601c0cf2f00f26ece00e84b5e00a44afd002f4827
  | 7, 1 => 0x40fd5c89408d44063ede89a63ecd8cab3eb713ce3d084ce73bcc4b8e3b9517d93a9cdd1a39c37352376a4f693661bf25363bc04335ef337535db239335d7bc1835958136356e0b5e34bd92e333e1e4f433ac49493361156033513a60329731d9326fbc01325683a631dfadd331b30d7c3143838730c2219f3002663c2fdad6522ee5f83b2e7627092df05a092d6782ad2d54bb612cf45da32c9d909e2b3f852c2b180f542a82788c2955dcb128f2496d28f185fd28ca102528a5bcb426f479f926c74c0626b60929267c8539250869ae25029ba324f1d90e24c4815c24bad1af24915091241a19e723a42b1a2373bfe122d42c9422b82bf62290b61e21da3c20
  | 7, 2 => 0x6c96dad26c8deaf36c66751b6bf88c416bbf6b7e69904ec9694eed636941528868b3dea46874221a67e36ec26768e19167416bb96722ad00664a2e4d6608c41365f3de3e62a89ff762615f4b603fd0126013f4555eec2d245dece3b65dd532095db7a25f5bffbf115b17602059bf3e1358bcfd2355fdc57d55bf66c75541a42853fe5b6453e4bf655390ad19537f76e65310cae852bef5e252652dd551529dc450c1bb7d509f8ca3509cfade4e7e3e764d2f3c8a4c8d80f44c50a0f34c1021324b36c4a04b0d4654496c216e48a30f4847e562174788a66747732a21470ecdb246cd9c504541e848452bb7f644aae8624488eff64299a56e4167ad0c41403734
  | 7, 3 => 0xa837e8f9a6ea9da8a5ef21d7a59a5c9ea50f6f2da4fa95a5a42a80b8a3dc3944a3091510a039bc45a022680c9fb89e4d9ee8d9bc9ccd64a19c26fc249bea8a5f9bb803d99b0132a19a7f96a99a2c967399fe8269967edfc8966e67f095347faf94ffe11f94dbd1b492a935379244de839242763791869cbe8fcae3268dbaa4a18b3625d88a36b6498a0f40718695eaf1868acfaf85e77d9d84233be984135e9583490ab0824f20f6813bcdaf8130b34b812fe8bb8077f71980346e0e7e86f8c27e8110247e1339017dd7bdf57db0481d7c3a52057b3302f57a98c065794886ac793e9902789d43577875cd7f7547f2db74b31bd773f1936973ca1d916f36b6b8
  | 7, 4 => 0xff33d146fbadfa39fba0a51cf303c3f4f05ab396efe921f7eeca28f2ec7b5624ebf3dd49e399ff01e0637ff5e010dfbae006d2d7de7c5035dccedae9dc5b1b28dab6ff36da5e734ed7fdd228d747a248cc39a4bbc629c73fc4cca2acc2157f87c09467eabb5f66ffbb214498b95ca379b8db3bf4b83b37d1b40c0b47b259a973b158ad0fadf473f8aba7945fab7128a0a8a1ee20a87a7848
  | 8, 0 => 0xa5d0888e9437159c8f8b65ae8302b3d669904ec95d017f515a785beb4e31041e448b58423e51fe3b3ba45360358f846f242a74e0196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4208000000018400000008220000000000064aa1082182b6041028c080000000008000000a100caa1082182c6085028c14aa621806040000000000489a8209813050c410c1400000042001a35041302000008088446145320c14000001c20000000c41010000080880c6085320c15b02080c604000004810000000600800000000001c0062202402d8104123020021820900000d0104800000018820600404c4201
  | 1 => 0x12820901000840488080005024404004500a2020002c4890162514214c15aa8a10a60a0001812202002a24210100141320815a84a082604c53504130200122601010004124480800001002081a450853058aa284298280148304815828a10a60a004100e2020000000001b2514214c14000102440400350412020001c0910136141210c080000192200d810484302000280310146085038c1400a09084051435085305
  | 2 => 0x1826010100055008808000502440a0051109205001080710100091028808006418040400450c52050021284102800c0018808004298040400104062020008242901000c0038808002081c404003040a205001a842902800c9320808006481440a0000000001000000000100114214814000000c20400000000080002a0710100085210808008a80c40400300122020008209101000910188080048804404002440e202
  | 3 => 0x2a24010100055300808002a82440a00504c4205002188210280109018814006082440a000000a102002080910280006038814004282440a000080a202002884890100145320814004298240a00314c4205002080710280085038814004890a40400504c4202002120910280006028814000b19040a002500e2050001c091028000a038808000001420a00058842020018a0310100041100808004a80c4040000000005
  | 4 => 0x1826410280104028814004281440a0001812205002988490280095410814004a82440a000280e2050000c05101000c9320814008a00c40a00304852050018a0510100140324808000a81440a0021002202001908210280085320814006081c40a003540a2050002c42902800d510480800a2a1040a001500a205001920710280091320808006a004404004350c205001820310280085410814004a80c40a00520c5202
  | 5 => 0x18860101000c14108140042804404000080e2020010a071010001641081400a498240a003200a205001086010100041210808000b08240400058c1205002a2641010004100880800a018a40400314c42020010240101000c00288080020814404000000e105000004888100144434814000b18040400210062020021082102800c801881400629084040021484205000a80510100000320414006402440a0041504205
  | 6 => 0x8288280000320408000021a20a00000c5105000006208280000424414000010a20a0000040102000006488100000410414000021020a00000c1102000006088280000200408000018a20400000c010200000860828000010440800001882040000012105000000308280000008408000301c404005050c2050000007081000d5214814000002420400244c5202001828610280000210408006298040400104c5202
  | 7 => 0x6488280000204408000010820a0000085102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200000000020002050204000000020200000302000100000000
  | 5, 0 => 0x6170b16150b0d140f130d061206061107100f0b0e0b060d0c060b0a09080706
  | 5, 1 => 0xb1e0b0106091f1921140b200b1f1e1d071d0b0f1c1b111a1a140c1918110b0b
  | 5, 2 => 0xf0f140c0b1912260b0b0b0b190b2602100c25001119240f231d14010b221e0f
  | 5, 3 => 0xb12192b1802192c0f192b2a1a0e0b0c0229150b19140f28190a191819271e1a
  | 5, 4 => 0xb190b3517340e0b1f063302321f061418310d14300c192f062e06181e2d0618
  | 5, 5 => 0x2207140c0b000b1e0f3b180f3a0f1439200f071d0c19381f37361f1e14240c06
  | 5, 6 => 0x7191d18142d0f1406190b0b0f190c000c0b190d35111f3d141419190c0d3c08
  | 5, 7 => 0x190f1e131f0006060f3f071d0f1e190b1e0b0e17000f00190f3001070b3e23
  | 5, 8 => 0xd071d0b0027110c0b1416141900410b0b0c06060b400f080c1e140b140f2b0b
  | 5, 9 => 0x19450019000b0f060b06220f0b0b1d0b4443420b060f1b020c14020c11020d
  | 6, 0 => 0x2b4f1d36484e4b4c190b1e0b0f071d1125284c4d4c071d4a4b2b4a49480f4746
  | 6, 1 => 0xf14486060145f5e5d5c4a5b4c5a23492b4c59584f28573f5655545352515021
  | 6, 2 => 0xb484c6d146c4c144a33324c4c236b6a1469686766060b6564633b620c4c614a
  | 6, 3 => 0x7e067d484b487c487b4c7a790f78067776754b740b73613f7271704a6f0b6e14
  | 6, 4 => 0x2818890b4c7b4f888746486f6e86364c4c0c0f851814844c1983820f8114807f
  | 6, 5 => 0x92140b917290678f568e794c54288c0f0f4b192b0b8d8c8b3b0b2b8a2e0b2b5b
  | 6, 6 => 0x9c339b329a965e4c192b4a0c0b1f99482b9851979676624c9594831493605f0c
  | 6, 7 => 0xf604ca42ea34b4c0fa2a1284ca0140f484c1449199f50280f9e9d0b1f0f4c2b
  | 6, 8 => 0x28af360b5251aeadac2b0babaaa9a82ba714a62878454c1448481986a5478837
  | 6, 9 => 0x4a484c541448b24c145d5cb1289114142814484f574ab00b141498510b2b504a
  | 6, 10 => 0x210db30636457d19a3b7b62b624ab514708d4c6f6e066a0c6968b4b30b4c0c3b
  | 6, 11 => 0xbdbc8b28190f4f4c19144a4511844c114648bb4c4b4814071d7db4bab9b82b0d
  | 6, 12 => 0x480fad914aab190f1d670d4c0b0f190b484a8c7254580b9f0f8f8e14484a488d
  | 6, 13 => 0x140fc11ec01e0c14199f1401679b4c809a0b9cbfbe197119761c0b28071d4c23
  | 6, 14 => 0x4f199a57c54814ad0fc4aa4c14a60f0f2148a74cb6194cc388a1a3b54c4876c2
  | 6, 15 => 0x36182b144c18494c984c4a0f6a696068144c0c4b7f0c4c9a48235d5c0f06c698
  | 6, 16 => 0x1448370f193f144b2bbc144cc8142b284cbab8c24c4c666f6e487dc74c2bb614
  | 6, 17 => 0x6484c4c190d14144c4c484a4828061414780f0b0b0f1f48580f481f484c144c
  | 6, 18 => 0x480d140b18480f4c890b0f880d480b4c4b8149c9197b4c110b77754c7214140b
  | 6, 19 => 0x6660f144c0f4c141e1928141e14140b950c830b1c11140b480b79064c0f8c14
  | 6, 20 => 0x1e0c0bca0b
  | 7, 0 => 0x6048cc652babc74bcb4cd0cfceca2bccca4848cb4c60cdc24ba2cccbc778a2cb
  | 7, 1 => 0x4c78d9d0ce146514d17849d0ced878d7d6c7abcbd5ced4a2ca496519d3d2d178
  | 7, 2 => 0x49de65acab48ccd6d9ca484bd0cedddc65db4c486049acc278ac4bc7dad0ce48
  | 7, 3 => 0x60acd660d949cb60ddc2ca48abc2ace1d6d9ccd2cbd14cd0ceace065c2d5abdf
  | 7, 4 => 0xd3cfcbde4ccc654c78e2654c4ce0cbe148a2d3ac4ca2494878ccdbda48a2d6d9
  | 7, 5 => 0x4cd0ce4c484b7865e3484bd0ceca4b78c2ca4cccc760e2a248c2e06065cca2ab
  | 7, 6 => 0xc7d6d9ac48ab1449cac7ab48e1df4c4cc24cd6d9c7dfac65d9d0ce4cabd0cedc
  | 7, 7 => 0x48cc784b48d64c4b4c494cabcbd3cfcad9ccced014ca4c1460c748ca484ca22b
  | 7, 8 => 0x4ccc4c48dd4c484c4c4878604cc2d5484c78604cc24c494ce34c78486548d0ce
  | 7, 9 => 0x4848484860c2
  | 8, 0 => 0x604b4b4b4b60604b4b4b4b4b4b4b60
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 6 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 7 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 8 => checkCutEntry dom_61 roots_61 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_128 : ∀ i, 128 ≤ i → i < 139 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 139 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 780 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 768 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 780 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368))))) (range_split (range_split (range_split (range_split z5_384 (range_split z5_400 z5_416)) (range_split z5_432 (range_split z5_448 z5_464))) (range_split (range_split z5_480 (range_split z5_496 z5_512)) (range_split z5_528 (range_split z5_544 z5_560)))) (range_split (range_split (range_split z5_576 (range_split z5_592 z5_608)) (range_split z5_624 (range_split z5_640 z5_656))) (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))))))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 833 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 833 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 290 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 290 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (935887736381698208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [2]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125981__k10_aux

theorem PEqualNP.Outside.V_meta_125981__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935887736381698208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935887736381698208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125981__k10_aux.upper, PEqualNP.Outside.V_meta_125981__k10_aux.lower⟩
