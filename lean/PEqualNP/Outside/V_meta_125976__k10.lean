import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125976__k10_aux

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

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaaa0aaa0f0f0f0f0aaa0aaa0f0f0f0f0aaa0aaa0f0f0f0f0aaa0aaa0f0f0f0f0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa0aaa0f0f0f0f00aa0aaa0f0f0f0f00aa0aaa0f0f0f0f00aa0aaa0f0f0f0f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x2a0aaa0f0f0f0f002a0aaa0f0f0f0f002a0aaa0f0f0f0f002a0aaa0f0f0f0f0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (36, 4), (8, 12), (9, 13), (9, 41), (44, 12), (33, 37), (33, 41), (36, 37), (40, 41), (44, 45)]
def r1sG : List Nat := [0, 1, 36, 8, 9, 9, 44, 33, 33, 36, 40, 44]
def r2sG : List Nat := [4, 5, 4, 12, 13, 41, 12, 37, 41, 37, 41, 45]
def mpG : Nat := 0xfff
def pool6G : List Nat := [48568228643844]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4c78a441b2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0d78adffb2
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (36, 4), (8, 12), (9, 13), (9, 41), (44, 12), (16, 20), (17, 21), (52, 20), (24, 28), (25, 29), (25, 57), (60, 28), (61, 29), (33, 37), (33, 41), (36, 37), (40, 41), (44, 45), (61, 45), (49, 53), (49, 57), (52, 53), (61, 53), (56, 57), (61, 57)]
def r1sG : List Nat := [0, 1, 36, 8, 9, 9, 44, 16, 17, 52, 24, 25, 25, 60, 61, 33, 33, 36, 40, 44, 61, 49, 49, 52, 61, 56, 61]
def r2sG : List Nat := [4, 5, 4, 12, 13, 41, 12, 20, 21, 20, 28, 29, 57, 28, 29, 37, 41, 37, 41, 45, 45, 53, 57, 53, 53, 57, 57]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [67333225972740]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 8
  | 5 => 110
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9cece60eeff828cab863e2177ce2a5b5a048cb056665f8441a2a0842a11ad7b
  | 5, 0 => 0x782e51cd76b8825073f7ea0d6f6675296b9766d06b87f51f6b0b53716a00ee96681f6d3365a209206523efb06455fb33640dd245639ce92761c1332d5cc2323a534b1fb94e2f9c2149ca4845449fb9714441741443e2c35c433af873425759d441e7d99e41b065993a76f0b3367fbd94350542743412eb443159427d30ead9672f6d269a2f0e75e22de2902e2dc6a8722d138c2428938e01285a2086270d52a322a464bc2060cfbf1e5e90ba1c168bed1bde04401af66afe1a6a579f1698f794163a46dc149baa761492f24c143f5d1e120450361034f2250fd6416d0fac7ac70f6bc1ad0f6807b20e1f18990ddb57af0d5c65d2098a434003425ce70003e16b
  | 5, 1 => 0xfcde5778fc701dbdf74a8e9bf71871dff6b9c127f68c5e80f62dadc8f4bed769f432c40af1258005f0b6143aea520ecbe3c1d732e335c3d3e146ed82d6cd5221d1358e85d0a97b26cef6ce76c4ec6a0dbfc3cef0ba2280fcb8c06905b12a3107af7648c1af62e599aeea3562a3ec1b8b9aea4c879aa1fb479a15e7e89731bf229130054090a0db9c8ed0f6788d6b1da88caa87f38b84ec7a8b17ec85892b520484c4605584b3e716848fb5f98141b8e27b69c6d27addb373
  | 6, 0 => 0xfcde5778ed0bf776e8865fd0e3c1d732e335c3d3e054aec2d3b21256cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db479dde1a323d1d69c6afba4938a2981788d0285782e51cd7633680f6888f6dc653667d852aa1f2b390efd9136487f0130ead9672f8f293226460bbe1c168bed1acbddc71944d73e03425ce7
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000002222222222222222cc00cc0000000001111111100000000cccc0000cccc0003311331100000000c0c0c0c0c0c0c0c1111111111111111
  | 0, 1 => 0x88880000888800000000000333333338880888088808883333333300000000cc000c00cc000c0030303030303030388888888cccccccf330333000000000
  | 0, 2 => 0xcccc0000cccccccf311331133113311c0c00000c0c00003333111133331111cccc0000000000022002200220022008888888800000003300330033003300
  | 0, 3 => 0xcc00cc00cc00cf330333033303330c000c000c000c00000030300000303088000000880000033333333330033000000cccc0000cccf333030333330303
  | 0, 4 => 0xcc00ccccccccce2222222202020208888888888880002020202020202020c800c800c800c803300220033002200cc88cc88cc88cc8b300000000000000
  | 0, 5 => 0xcccc00000003333333322222222cc00cc0088008803300330033333333c8c8c8c800000002200220000000000c8c8c8c8c8c8c8cb300330030003000
  | 0, 6 => 0xcc00cc00cc00000333300333333003344444444cccccccf3333333303030300000888800008888000330000003300c0c0c0c000000002222222222002200
  | 0, 7 => 0xccccc0c0ccccc0c3333333333330000cccccc00cccccc03333222233332222008800880088008a22200000000000044cc44cc44cc44cc033003300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30b046430704d40c2046430b18a40c5049420704640c504440c20404
  | 5, 0, 0 => 0xd0051394c40119c53011926d4c4015515683141194c14119950c5046394c0d00495318401195740118e5303581194c1415465314401014c4c1192530340145500463ce5
  | 5, 0, 1 => 0x301192654304648e5303401954c0c14a45301546494c0e30465303881194c0e105250d0049394c16004653130467d4c0c1192530379d194c40704053101c6294c4014595
  | 5, 0, 2 => 0x307046494c0ed0465303b01194342b046530119f65430467ce5303046a94c78704653015467d4c0d0a6453101c1454c0e804653030469d4c1470465303401994c0c119f5
  | 5, 0, 3 => 0xd0046394c4011b35310046c94c0d004d531004f0143401c51531018f296e0d005153070467d5340118e50c5071194c0d00705310046bd6e0c504653034002943b0118e5
  | 5, 0, 4 => 0x303192294c0c11b85303dc1194cd8119f5314401194c61018a5303581015004664e53100513d5005518e5303401d54c14118f5d03431194c0d044a5303141014c0c518a5
  | 5, 0, 5 => 0x303051a9432100465313401014c4d018a53030517d4cd900465310051e94c0c1452530118f7d4c0c11b953030407d501c118e530318a7d4c0463d25303141454c0c14805
  | 5, 0, 6 => 0x303141194c5d00465303401114c40101950d0040394c40629950d018a394c4015405310546294c0c11bb5313401454c4c50465303401014c0d018a5
  | 6, 0, 0 => 0x30340118a600c401199500340118e500c401546533d0d0046600c0d0046500c4d0046533c0d004663034011a4600c0c119f53038500466303401746600c0c11925303401c466b8c0d0046600c0d00515
  | 6, 0, 1 => 0xc40118f530340119f600c0d0040500c0d018a530342904663034011926d0c0d0046668c0d0046630340118e633f0d0046630379004663034011916f8c0d004663034050466303401180600c4070465
  | 6, 0, 2 => 0xc0c50465
  | 7, 0, 0 => 0xc0d00465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe20f8015c764cb8e302028e2244fe0ff01e798912cd312228e26cd
  | 0, 1 => 0xae0b20000076ee882c187ffe244e28f87099676eeb8eeddf9e6244
  | 0, 2 => 0xfe0ff77e79fbf6c831007fe7fcdfe0c40144160c2b8e00071c7c78
  | 0, 3 => 0x1c7070fe79f9f28c302000a0044a20b001ffff9f007c03fff5ffbb
  | 0, 4 => 0x1c73f7f5c70002b8ec805104000a30f0e1c41f0c3befebd7106000
  | 0, 5 => 0x1f0089fffeddb8e3c3871c7dfbbf7c4894410002fdfdbb71c6040
  | 0, 6 => 0xe38f881fcffe1d471ffffffe244003006403001e2cd3122571d830
  | 0, 7 => 0xff4ff89fffff13fe3ffc7f1ffb20c302055c1000177d3e78e38204
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc80f801fff64cb2e88100000000fc0ff019744080dd77ef80026cd
  | 0, 1 => 0xfc0b200001bf7fffec997ff9020c8af8419144083fffffffff9020
  | 0, 2 => 0xfc0ffbf975fbf4d037c07e07fcdfc0200197560c3ffc81065d7c78
  | 0, 3 => 0x345070fffffffc0c362c01a805fc80b001ffff1e00fc03ffe57fa0
  | 0, 4 => 0x345dfbffff64cbffec901bac912cbaf8f1975f0c3fffebd6401000
  | 0, 5 => 0x3f0041fff64cb2eac1865d7ffffff20419744083ffffffe5d7c78
  | 0, 6 => 0xcbaf841f8bfe1c0037effffffff03f006407401e0dd40007ffd830
  | 0, 7 => 0xff5ffbfffffe83febffc7ffffb23450205f804000d153e79a28000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
  | 5 => 26
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdaaa728f1a752f6edb99719ed0bf776e98dc5dee822043fe0457f2cbfcd2f2f9c6afba49c44408688b8e01f788d02857633680f7430f06f653667d85db2ce3759e07bb956aa287852aa1f2b4294d34c41cda71225a9ce3521b7d9e11ef1044d05d65b6e0182928b
  | 6, 0 => 0xdda09adc8cff9f0a6921a5eb66c80b75433ec291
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
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 110 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 110 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (36, 4), (38, 6), (8, 12), (9, 13), (9, 41), (10, 14), (11, 15), (11, 43), (44, 12), (46, 14), (16, 20), (17, 21), (18, 22), (19, 23), (52, 20), (54, 22), (24, 28), (25, 29), (25, 57), (26, 30), (27, 31), (60, 28), (61, 29), (62, 30), (63, 31), (33, 37), (33, 41), (35, 39), (35, 43), (36, 37), (38, 39), (40, 41), (42, 43), (59, 43), (44, 45), (61, 45), (46, 47), (63, 47), (49, 53), (49, 57), (51, 55), (52, 53), (61, 53), (54, 55), (63, 55), (56, 57), (59, 57), (61, 57)]
def r1sG : List Nat := [0, 1, 2, 3, 36, 38, 8, 9, 9, 10, 11, 11, 44, 46, 16, 17, 18, 19, 52, 54, 24, 25, 25, 26, 27, 60, 61, 62, 63, 33, 33, 35, 35, 36, 38, 40, 42, 59, 44, 61, 46, 63, 49, 49, 51, 52, 61, 54, 63, 56, 59, 61]
def r2sG : List Nat := [4, 5, 6, 7, 4, 6, 12, 13, 41, 14, 15, 43, 12, 14, 20, 21, 22, 23, 20, 22, 28, 29, 57, 30, 31, 28, 29, 30, 31, 37, 41, 39, 43, 37, 39, 41, 43, 43, 45, 45, 47, 47, 53, 57, 55, 53, 53, 55, 55, 57, 57, 57]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [69540872717316]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 353
  | 6 => 1558
  | 7 => 648
  | 8 => 37
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa509a2d
  | 4, 0 => 0xfcffa541f11ac076e65b1e00d5f8d4aad5a35908d27b6461c53db5f8c4659820a5e372467e8618b7775611226208de524ef1e228283df5cf
  | 5, 0 => 0x2b3c837a2b256f512b0f73b22a147623285d82a127e848b727caaac527a87f25277dd06e2778799b26f84e4a26ea0bf726b17e2925d2b7372422555d23bd563a235d18722358249222c8440b22c26acd21f8d7ae20f5f358202215df1f594e041e953dbb1b13697f1b0690911adc96db1a077bf2173a327e16229472141b47bc13c77cc413030bfd12d76eab121cf4e010a839de0fbf39120dc323670d8a79d50c10a0f60b20e57b0aead7730ad84da70aac174f08610d4007d2572f0744975c0736645506f786ca0688d6060583e1e4056d88de050e48b5049b3355045e1861044879a2037477ca02e354b502d7e5de02675577024cbb17015064d80008eaa6
  | 5, 1 => 0x5965dfe356c80ef45504f1c354bc2aa252369ed851da304c5177e3f64ea844b74ceb36f44ba9d3944a8ef7d648e2c1c548b093fa4841f4ab483d89b247dedb3f45e2dea5457a8313451eb7e644e7b260438ead6e42fd232242b9966742ad2dc64278830c423cd7284235c14f3f73f4ae3ea880b13e57d6603df9f45f3dc7ae3d3dac713e3c9a348e3c6a12a93bc353bb3b70a3bb3b098d72394524d437f914a137e48fb437d76435379fe6b3379fa5483721684536e5abbd36d4b19c3618b5c33516872c34decf3f34b4d589344a93c034025f5d31be79943195c1b730b6b92830934c8f2f25dafe2eea41b32e75ce392dd1b7d82dabe22e2d6839982c2da56f
  | 5, 2 => 0x896463fd88f7a4fc88649d9e869a3a06851e082d845d7f4383283cc1831b7983815a1abe8057cb267fc9758b7f38107e7f0eaaec7ea548b57da7044e7d7f7f327d4f84c87d1a83997c93c1477c1216557bf956647ae13ed67a3d5bda7a2ad7cd79bb755379033b95778173c67697ede475e2ade873ab455f7398568972744e9d71d7e8596fb942cb6f2b91216e9469506e3b73b06df7e6f56d0961796cc0f2006afc37ed6a194cf46a0153b269a0243968dc95fc67f0c87066e71a6e66aef449661f39b865336447634244eb6322d807629b5f8b625fb8d36215c8606120708f611606975f25ff7a5eea4d4a59df37c559bc9ab259b03b10598608f8597b688a
  | 5, 3 => 0xb0d4905ab05a0901b0325f05afa4c3dbae7e8215ae0dcffaad63ce3dad250188ac53237eab49cc5aab23472daac98bbea9cbec2ea87ec1c0a7ab2eeba75b5848a5fd485da5e418eca4e8b61fa3a41373a3901ec5a2ff1743a1b71ce4a17ee972a14839cba0988df6a0949fb39f6317419e046c7b9dbadf939ce83dab9cc2f1e09b847cbc9b4de6319ace30c499bd0b2a98b58184980a224a97d192fa970ff3c89697ca7b9526eb4e947116e8941a69bc938a9b1793522f3091bb9588915d8a468fc691388f7651988f4176b68f3fa71c8efbe8478ecc8d338ecbe2bd8c4c15a28c48167b8c3caff18c1effbe8b8fec538b1b04ca8a8a2d808a1bad2d89eae0ce
  | 5, 4 => 0xe1002a85e0600beddf99fd19de3631aede087f7cddea39f4da0df7adda0d87e4d95b9ca0d90a2914d8a21ecbd836273cd8208b8cd81a917bd7eaf3bdd712ce5fd70cabedd68a8703d67efa43d64e1a06d52dc48cd4fc7b4ad394f9a2d2bcdf11d1fe520dd195fdd1cf960e23cde19d05cddf4321cce4909dcba49ca0cad33dcac9eec8adc71ac3abc44009ddc27062f5c24a24c1c167670ebfe702cbbf8c03f6bf6ab906bf0119f8bed3a23ebc492f3bbc09af50ba79aa03ba6cde61ba346190b9e5e58cb8a7dbbbb7bce953b77b007fb63084bab62ccd80b5c87e0eb5c1d9f7b5a82bdcb4a2b48bb46e43cfb2a95371b255014eb21b1ca9b1e260f8b1d88a94
  | 5, 5 => 0xfdeadd31fbd86f91f8e404cff89412bef6cee1b8f6957e6bf570bce4f39b7f9defc58bd3efbd6047ed6d3850ed5571d5ecb09758eb056c97e9babb43e8f7b8e5e7b9dbb3e7991e1de71cdeade662140ee64bec65e59d9387e58a8391e585b289e4f5b71be480e884e3e72a69e336ca4de31e82ade2965b50e234a7f8e1a41e4ce10ede75
  | 6, 0 => 0x8404645082a1dbb08255f8707eb9ad007e2e2fd07c7e41907b4a87a078e20d5076417640756736a073f5a080730cf00072c37f00700674a06de02a206b6b95906aa9b8306a21a9606974e47068dc3d4068782930672d33b0670b57b06533b14063e36ac0606f33405e9292305810d2f0573298d05687f410567fa510545f51c0527f7c605205a4f04f6bba004984fe004686df0045a056d03e8417903ca5e7d039ed4340390b6ab03282882031706ff0302d21d02e8500f02deb12302d338cd023e594802133a8401fc580c015eb1520135cd9e011f664b010598620084b00c0083300c007745680049d59b0047a70500339b2900331a620010041b0004ac72
  | 6, 1 => 0x13b98fff13b13c8e132bec1812f061ee12d7e57c12a8906c126c23b3125a48f8123c547f11ebda2011b98cfd11a3e2521182c6e9117a2f9310ac4a07104d09271044956e10110f640ffa424c0fdcc7e50f81b4e30f5c20e20f47b66e0f16e3860ef87a470ecf81ed0eb666580ea9e7200e9c73e50e8b768c0e49ffdb0e073a540de3923e0da43c580d8a173e0d3cf84d0d0699e50c9c30450c73f20d0c5d783d0c5be1980c578e490c1926260bb7c0d50b9cc7550b9560380b8dbacc0b099d750abd86950aa50bd80a41b7350a3edfed0a128a0009b7d12709ac66220992267b097f4255097a668a094f70e80927bf3308a714d308966c6f087712f8085a8d82
  | 6, 2 => 0x1e274edf1e1e18491de8e6291dd482a11dd0beeb1da213231d51a89a1d069c011cc85baf1c4478291c0363ab1bd496ba1bc5e1501b9f26291b5deaba1af080381accf7031a9a94301a81704b1a795ca61a44db861a2214491a044d3519f7a8a219af0e96198a28e3191a749218fc4ac618a1f777189592bc1883616418667dc9185ae160182d0d771815035d180bfcf817f4ab0f17da74f317b0df0417953864178f9dc81783d36c1772a8cc174b436a1703f31a16f887fc16a94061169ff8791675fec31654102915e7050e15410596153447dd152bb1b2151b48d314fe15a014f031fe14d15eb414b8b99f1496873b145b12dd141dba4413e23a6c13d4b942
  | 6, 3 => 0x2a72c5ea2a0b3b742a0193af29efee7929676491294cfc6729489d9e29475b41293a4a2328e9a92228c348fd28b9c5e428b5764b28a315f72858b9032830f2ff27e3863a275e0f7227472cfa2732ef8026d25a5c264c30bb2649b140264570c026135ace2604eab225eb7b9e25d4d52b25d1189a2594aa892531939825272f9b246ee1062439809d243138152422555d242252ba241a1c8a23d81b4e23a42b1a23943dc023197be922fc8937222598dd21dc168d21d7516921b9d61d214b43a0213ae1192109b4d621090dae2104769e20ffcf5a204b11e920476526203d8d452014b88420089c141fe205301ec41a3a1eaf36221e8136e51e7582b81e68e75a
  | 6, 4 => 0x3461b8743459aef93455dc9e340feda733bf6f8233b0f4e3336d7660335d54423330131b33242fbc3310a7bd32fc560232b9d01932a284ca3273cfa0325dd8163211e05c31fe90ef317763dc3171ad4b312a878a3123821830c1e13430bf5dbd30a0a8cf30817f0f304be3c82fd598a62fc4e16b2f92e6a22f60bc6b2f4894ad2f16dd022f08f2262f02434e2ee484172eb1aa0b2e9f17e82e80e4e22e4fb54f2e4122ab2e2ecac82e2316352dd5332e2d91cead2d7eac952d5fea742cfd4cb22cbe243b2c98e2302c5cfd452c5021102c4564202c25485b2ba6a7e72b7211a42b526e412b3d9c812b07add72aef28452ae49cee2ae33e892ad006ef2aa184d6
  | 6, 5 => 0x3dabd3393d4adaaa3d48c2b03d3e0b653cfbb5063cce29703c73d4ee3c6e7e1b3c5d338d3c1f93b93bf4154f3be010773bda3af93bc2caa43b9858393b8623143b06d6f93b061d533a728eb63a48ea8e3a3b06ec39efa32739ca4521398843e5396266cc395f96ae39545488394c3f4b39385a3239130e5638a997b938682f7c382e8b053827a0bb380ca03537f656f737e92e0f37d5c17437d32fe337b7d2783795ded7371fff3136e8399b36d4b19c36ba470a36aff7f1368f6238367f0fb336085f0f35fa329535ea67dd35e23bea35bd9f7035a91638359f19613595534135823129353f22c735389f973535b72a353034b834cee38234cc89d134aec5c5
  | 6, 6 => 0x48e3219348e063b148c295184899c9b0489016c7488ff928480f87684804324247d1181147a969a64798997147706dcb47402c4047222657472212fe46fbf37746f9f40346de68bf46dd76b7465d31f0464aa448462579f746244c3145eb319d45dc9cc345b7ad3445701e224547719244ff399a4487986f448280fb4479c3844423fe414421a80f43ffdde643c057a643bdc42543a4ce5743a4512943575f6f433fa33f42ed00d242c7bc5842b9966741d7788e419260b7417c5d42417ae7e7411f6ba840ff251b40aa990a405999613ff9db8b3fa021c53f6ce9373ebf5c103ea34f7a3e85fa973e78c6e63e6a3ca63e69ee7b3e471fb43de6e0fa3db999d5
  | 6, 7 => 0x544b4e0854119a0453ddd8b053c0c56c538bf7995369e3a4531158dd531098e052b7de0e529e8228522a1f4c52290bb25214eb31520d5c2451a7fdc351a3b2295190390e51901126515ad69751481af5510f3df750fcb6f250c9b9115002beac4fb3bf4e4f852c6d4f5a6fd74f45eff94f2cf1304f0fbf454f0c24e24ec90ea64e8eef6e4e7d24764e3657524d50cd9b4d4c66a74d2e5b284d24cf014d1a7d7a4d168c354cf4ead64ccd68b54cbb13d64c7d48184bf0c2b24bc0655b4b9521f04b4e53a04b4c98f64b457bd84b3259c04b1bed884afcadc34ab547644aa6aa1d4a91e6d84a026ac84a01e9b949d1748849b6b4b3496afadf494d6eaf4922f03c
  | 6, 8 => 0x5f45ed185f2086105f0f30355f07bf1b5ef79c135edbacd35ed778485ed318d35e817e555e71f8f65e69550a5e639d085e5c21de5e0bf7df5dfabc8d5debc6bd5dd275755dd0206d5dc250ec5d9e8de65d9b26d55d3ce17d5d2096625ce42dd15c79999b5c7487615c2df5455bfaccdf5bebd32c5b9b5a345b8caec25b45a6f85b4294515b141d745ad137305aaf62315a8bf5985a6c32fd5a2cc3f45a208d3a5a14bc66599d30ae5995c593599395ba5983b59c596ec7da596d1b5658dbfe4c5884b1ee58510594580f57e757d1332b57b91c9d5773bdf356afee2b56ab69a856264e7855cc53fd55aa0422559b095255852e0a553ccb0f5528539554ccfeb4
  | 6, 9 => 0x6a758cf26a614d376a4ef8b06a4a0e8869b71774693b83b468eac1cc687c5bf368576f07684733c46821124f67b8600567a812d06764fecf67579c2b6724a5556694b153664f687366353250661766a565c791b365c050c665a519ba656ee7d0650a986e6502367b64fa28cb64a0b75a648c0613647f5037646a747564150f4263e8e7d063d0cf8563bccf39639e49376365f149633dcddd633d6c0e6337652f632c349262f6a82762ef45bf62d8cb5d62cea10562a4bdd96286d49b628562b1626bd2a8624689f4622d70af61dd38bd61c463226159fa336135198861346dd260e59c3060d4322560d308816065046660548a28602bb2d35fb4db715f81eb61
  | 6, 10 => 0x7418e1d3736c3eab7366e7d8734eb67d72d87a3472b3d5a272a93d03729a1dc57205e8c471fe05ed71faf6d871e7969571bf5ad07148469c7131ba69711aed517107bc0970fd72ea70f57a3e70e128fc70c4460b70aef5c270a04b2570944d23708a4ad7703bd3726ff442ca6ff36b346ff228d76ff02cf26fcecbca6fa458616f43be516f384a306f2ea68b6f1509bd6f043d436f0092436eb780866ea9753c6e722d2e6e4d57c86e309df16e238cb66e08dd086df7e6f56ddaebb56d89a1566d6420f06d2744a46c9f13a56c76c0d66c55d0e46c195fe56c13cfa86b9ebbe96b7905a66b74c2336b349f566addd2ff6ad87c2c6ad076366aca05646ab50f93
  | 6, 11 => 0x7f826d0b7f5b88137eff15fa7e8081947e7658d47e3c1c8b7e378b7d7e09b8877de64f3c7dd29a7c7dd1079b7d901e307d68889c7ce8e7817beda2087be9f05d7bd2d9557bb3936c7b91a72f7b59935b7ad8427a7ad078527aaad3e87a747a087a6e80b87a4277477a3ed9297a3b1f9779eb1b2979cd3ffc79c0261579727004793f4342792de53279155614790b409d78fd831178f5adf978c74f9f788ff4d6784a37a47834c39577bb5590779a8f9a778aed7b776a2b5377188e51768b69a9768241247663230a7627114a760633f37604b2bf75e1562775b029e4757b3963755c77a175482a50752b5076750292777487a0df747a456a74391d8f742dcf25
  | 6, 12 => 0x896e52108962f7d0891ac664891087fb89082d8288dc7bf188b703e68888a2cb887eba77885da751883d2e4d88358fe587f329e787997d8387347efa86eeafff865995ea8651ea64861497468604fe9385c3975385a4a126857e5fd18577d8858575735184bd5b5584b611ad84b0bada849fcae68498e7e7848fc1b5847b5ba0845f7dc1843673db843161b584224d36841d8afa84075be3838f56228356cccd82f76d2b82f3bceb82d256fe82c208ea8285088f826b0889825b8c1e8232a1da82065f8281fa26cd81d42cf9819b4b088162bb06814ee48081453f0680d0deaa80c37e9880c0b7fd80a2987a8025b589800753487ffa371f7fefa5537f9e142e
  | 6, 13 => 0x9180cfe591674873915c787891185379910d262390ee690890e9d1f890dfc37790b3698990ad385e90a93b2e909b9caa9091b9119048e8fc8fdbcb6e8fd743568f9b43c08f8431c68f32e1cf8ebb69348eb179d38e8f081c8e8095798e6a85208e4e62f08e4888628e26e5f78de30e678d71ad8a8d4e100c8d3aedf48d27e7e18cf0f1608cee778f8ce1abea8cc8b6e88cb996418c8b4a718c1097598bfbf3508be23fa88bd739e18b92dab68b7565708b4987898b3bf51e8b157a418b0eafa08b09f9178b047cde8af32bff8ad5b1988ac8737d8a65f51b8a4f9bed8a4d0b698a3c18918a2a6e018a162b9b8a0a542789e597d589c7895789aa6e4a8972fedf
  | 6, 14 => 0x9d4162fa9d1ecbc39c82001a9c224ca49c1d1adf9c029e899bed46509bd4bf609bd2657b9bc3a4b09bab20199b8625909b80288b9b6995939b5bb1f19b3c76da9b37c99b9b27740c9a96b2f49a6410df9a0101cf99d275cd99b37ab199b22f40995be1e198d02c8598ca734f987df0ac9866ccb497f411f19794217297020a82967a7e3196647d90965fcdcc95ed34d695c5e0b695b3ea8095a3802495826379954e3cc594f4e0f694d62c7994b46ef49483129694593e899419aea49415f05894135e4593c45b1293b9e11e93a38a329398cd4293858452936d80d393454bb392f9ae4292f6b09392ed94c292c577789208474891ee7a5991d301e19189c5c7
  | 6, 15 => 0xa7c38a13a77d708ea76b4f4da7132ca2a70aed3fa6cff7bda655fa48a61023fba5da4240a5cc4276a5bd579da5522836a544a946a51dfaf1a4e102aba4bc95b8a4aeaf44a4acb5aba4374f60a43604e3a406231da3e292d5a3c1e73da3aa8a42a34fd1cea34690bea32908c7a303ad69a2fbe49ea269bed8a256f925a24016ada1cf4a14a1c0f288a19b5fe4a143034da11dae43a108dd72a0f6d77da0dbad07a0c6eeada08d943ca06fa8c1a066da69a03f4b37a038d1e2a011094a9f67cab99f5786d29f5732619f292a969f1d0ab49eec168c9ea6c2f29ea165819ea023f69e2dbe589e298c929e0361139dccd3d09da3ee689da3527e9d90ff929d6407ef
  | 6, 16 => 0xb2a00218b298e4fab2454cc9b236bfc1b1ff757db1e54ffab1c9a275b14c5285b13c9edfb1136b13b0e98602b0e7dfedb0b3b2e4b06d427ab05c58bbb059848eb04cf30cb0380c7ab0325f05b02a2632afc57384afb089f8af81c9c5af5aa227af272989af16b136aeb10d3faea5a039ae4f062dae1595dbadcd0863ad81abe0ad818e10ad37eccfacfe8aceace11060acc3885daca10b94ac41adb0ac3c988dabe61769abe085f6abd8c14bab857edeab534708aaf7ba4baacc27c4aa4ba25eaa439b41aa2a8ba3a984a69ba97bb3e2a9534a23a91037cca90f5829a8ca7341a8bbf721a8a6d92aa89118d0a858d427a842d15ca826a19ea8255610a8166bac
  | 6, 17 => 0xbdb34acbbd858378bd1b77e4bcfd6d44bcf80b4bbce4ffc7bcddfcc7bcb5f9c4bc2067d6bbf07120bbbbaae0bba480ecbb6ab01fbb61a7a0bb50a754bb37a523bb018637ba839583ba4375ecba3fb5e4b9e777f7b9b82daeb9b64bb4b960c546b92f8316b8fe78c3b8dd298cb8d9a225b8ba750fb8a2345fb892642bb8774493b83b910eb80fdac9b7c8f818b79d1d35b792a617b763de43b75e26bbb74a7e6fb73c469db703ac90b6ecff02b6b218f8b6632867b62a9865b6187b80b588955cb5574ab1b541d441b533f09fb502db71b4aca29eb477cf01b45f1edeb440ab0fb40a363cb366fa9bb353406fb334208fb324fe99b2ccda3fb2b1414cb2b0e413
  | 6, 18 => 0xc6fa342cc6e0e6b4c6cfad13c6be7919c6bcc5edc6b94f0ec6456ce1c614d73bc60c8152c5da4ec9c5b1af57c5a9e390c587eaadc55c48f3c4f17a8ac4d78a53c4c6d9cdc45391dcc44009ddc41bd9efc417532cc3e96d0ac3a85e1ec35df594c3404222c3248b03c31e08c5c2eec356c2c4051cc2ae2a8dc2a10f6bc28160c3c269577ec245606ac22e49bdc21b100ac202cb53c200d164c1fd94bec1964000c17b45e8c146f4f7c1438dfbc1089cd1c0d96f83c09e976cc0907384c0653bdcc050b0ecbff74d00bff3c3d8bfec80b1bfd0573fbfb9dd08bf711cd0bf5442abbf3fcb31bf1ce7f4beb94159be7a9bd8be6de1bebe62c5a4be414167be1dd4ce
  | 6, 19 => 0xd454066cd3af67b4d3af3599d32693c9d28d0d3ed24a4d09d23889ebd22be54ed1a3d7f4d15b7c90d0e7cdbad0b98d7fd095c4edd091d9d5d090656bd02ede41d0179874cff1591dcfeb0639cfd82b8bcf363de9cf16e621cefb96baced14b1ccebcd3a2ce8e225cce84e14cce7b075bce659eb7cdebb9a5cdcaa0f3cdb5173bcd9cbc7ccd7920afcd56adafcd154065cd0e4f52cd0d9aa2ccf56d72ccd7abf8cc78600fcb4823e5cb1a2b04cb0f3c3cca9136ffca469822ca4422daca1e949eca0bef32ca011952c967dd20c962a72fc91ee96ac89415b1c8897092c8822f84c83660eec8357b33c82744dbc7edd489c7d9c888c76e4c2ec7213e39c7206c88
  | 6, 20 => 0xdec9b938dec3813bdeb9fbbcdeadab92de7083bade6e1594de53d5edde3eef08de38ed9ade29ad41de08e810de028f63ddfa236fddef91dadddfa147dd9351dcdd41ec9edd10cae8dd0a9b62dceedaaedcd0951fdcb2a304dc91ce6bdc6cee84dc6325acdc5c1c30dc53e6e8dc51bba1dbdb0a01dbd173efdbb4ff75db493205db3264eddb14ea86daba50fadaa21f9fda07a48ed9cc0286d958b280d91bb4dfd9007a31d8cca263d854acfdd8198015d817af2dd8067903d7fd41dbd7ed9eaad7a271e3d756d0f9d70a00afd7097307d6f3b692d6985041d69761b5d6972773d63b1c39d5e9bc79d5c59650d5881eb6d51552b6d4eff3c8d4919ab1d47d3f94
  | 6, 21 => 0xe85bc3b8e8534609e849ff40e83f45bde82f92fee7791eabe6e2d17ae6cd3dcce6c44f8fe69d8a9ce68f2b45e678677fe609b0b4e60519a4e5f3166ee5eb8f4de5db4872e5c71458e5b6e456e5a181b4e57ab028e579ce2be542f83be4ec07f4e4c24b84e47777d2e472530ce46cfc39e4572e43e4529733e43cc951e40461e5e3f8c59de3f69acae3f47399e3de8e95e39e6809e37a1297e34e74c9e33164c0e32ccdb0e3259c4ce2de9862e2a22ed1e265ebcae25296f1e21a8aece1ccf1efe1b5925ce1173afce112c699e103b05ae0f6fde5e0ed1763e054a0c7e01ab8c1e017f0d5dfe7fdf1dfcebd35dfb141e9dfabe6b2df7efb9ddf64b88bded18057
  | 6, 22 => 0xf34bd92af32aa303f2d4e7fff2a9d621f2963213f27f4f9bf21714caf1f05dbcf1deac57f1dccd5ef1b3eecdf17dd723f127d176f0ea8f14f0d759fcf0cccd2af056ca9df0531147efd59349efb6498aefa703a7ef8bcdfbef6b2279ef038c64eef1cdc0eec41fbbeea08ed6ee530aebed83b0f8ed7ac553ed652011ecfed277ec9c2465ec9a86ffec8eacd4ec7303baec5cb949ec4cd721ec41d777ec2bbba2ec12929bec0423fcebb2e6e3ebb11d6beb6db66eeb6474eceb5839b4eafc481deac63a76eab4e664eaaf6d5eea91f2f7ea26feb8ea17139eea11f2cce9b06a39e9a94dd0e984acffe963620fe95479fde90f7b50e8d3d568e898bd50e8713f58
  | 6, 23 => 0xfc7d6663fc697111fbbedfe8fba33f05fb8ea6dafb0d4a40faf320d2facfb439fac0f34cfa8e2af3fa63ccabfa5536affa39429dfa1b5c1bf9adc6faf98eb72cf93fd65bf93d9c3bf914bcf6f908f181f8dd2ee9f8cfc7b4f8980d15f888449cf886c02cf84dac8cf837ea94f82506b3f7f56088f7d52481f7aac0bdf79c521ef777c7d7f760f6a9f74e5bc1f72aac78f6e2da10f69a08d6f6867473f65f960cf624251ef60ed256f604e2f5f5ea623af5c42351f5822215f57cf2daf538ef26f522c1a9f4e87bcaf4cbe6d3f4c43537f4b1393ef49b6d07f471a2adf4693521f4468a17f421cbc3f41c200af407a890f3eaf9e7f3cf9fa4f3c7c120f374b17c
  | 6, 24 => 0xfff9bc16ffe071e2ffc21017ffaeeb31ff99db15ff52eed6ff240c18ff0316fafee65ea4fe6d91adfe4fb680fe035558fdfbf995fdaefc54fd93ab53fd739f8efd728515fd5cace3fd514df1fcf2a271fca1a5e7fc91d61b
  | 7, 0 => 0x174feef716ed244d169ad4dc154fff4915303b88147be17a140ddc32129b112512374acd122bc8a911c9fc5911436a32108bef30106602d2100de95a10009c120f90e7c10f88aeee0f52f7e70ed96cbf0ecd7e060e6b1e3e0e5b66e90dd0f89d0db3a33c0d359d660c11c00d0b5d6d290a6e47250a5133e10a4a180909c8d28f09ab8b68093db68008a31ba208692cc30820a78307f908f707852a5a06d33f74068782930670b57b06533b1405a02dba0545f51c0544cdf6046cf47e045a056d0451cc9a0402104d03edab4903490f6b02fbbdeb02f5fddb02c7e1c6027537f60253480f020c3b2301dd076b0122554d012250d300339b29002e44560024e540
  | 7, 1 => 0x2ee5f83b2eb1aa0b2dc35a212db401b12c9d909e2bb595f62b42fd002b180f542ad82ba32ad2a9b42aa9504829f7564d2944441728a5bcb4275e0f7226c74c062538d78525029ba324c4815c24bad1af241a19e723d65da323bebf2123a42b1a22f2b39022e094e22290b61e226bc2442232fccd216845b4214704ca212e127120bd10b4200848ee1fe30b431f601c511ec41a3a1eb9c8591eb180c41e5873bd1dd482a11dbda0291d0c61251c7f660e1c4478291c1160c61c0b1db81c02e4e51b9b06e31b96e8611b9118e71ae554351a4d160f1a28899f1a01f53119ce3c5219c2d80519b780311983ef5b196939d218b98c20189246be17b1544817802805
  | 7, 2 => 0x45d1eda14541e848452de03144aae862443331984422c4e743a4ce57436b5e0542a809fe4298d5fc4236d88a419260b7417604ab40fd5c89409f8ab440971809408d44063f99636b3f1911403ee7f8093de6e0fa3d9899863d7b1e3a3cc117773c5cd0913c05e1c63b41294f3aefec363a9cdd1a3a9a71703a4179283a36cad53a2919be3913ae5c3889bf72384956683795ded73746e7ae36b623fe366d394b35e35c6635db239335895b04352ef43834d1c21a34bd92e333513a6032b9d019326fbc01326a887e322f8ea531dfadd331c1895d31b30d7c31740dfc31701ec5313507a630c2219f30bf5dbd30b17a1b30a94148300c253e2f75dc922f57be14
  | 7, 3 => 0x625e958d62125aeb6139bdd860c081b76013f4555fecffb25eec2d245e5337df5e0c87405cc71c915c0a89655bcd8fcd5b8b47325b1760205a910ab55a4742b45a0f56b1596d1b5658bcfd2357c8fa5857c463485758937d570afe9356713ef9563d6c9d560409b255fdc57d55e7a0d655498c0253970991538ed0be537f76e65310cae852c0d00a52b235145271400e526f455b52652dd55164663951529dc450c1bb7d509cfade5062e44250429db54f85907a4f1c75a54e7e3e764def43ed4cfebf194cd3f7294cae6cf64c8d80f44c42c72c4b8b4c2a4b0d46544a026ac848be36e948a30f48481a343c4806ac3d47c093684691d9b84667b1cb465969df
  | 7, 4 => 0x7c22c8557b7c8fb07b592f407b4d097e7ad078527ac3e1087a98c0657a5ac63379ff8fe979fc07f679cd3ffc795af538793e990278e4f5a278ba6f2e7875cd7f7799289e778709f0776a85b4770282c07670aa4e764d3db575d4877f74cad6bb74aebdfc743822d973ca1d917278be207260638c71e7969571cfa26f711403f86f7a8d556dad8e6a6ccb22516cb455396c96dad26c33a3606bfb0bf96bf88c416bee9c076afb3f026ad542766a9da52b6a75398c69415288690b0d3968f8c50e68c0f37f687c5bf367e36ec2679b211f6781ad7867416bb96671e4146640f86d6608c413652df3b5651a01eb64bb1a6864515ee4644d152063d0cf8562ec4049
  | 7, 5 => 0x98a6ec68988b180e984600d197b41da89794217297941ecf975220369679584796019b3795feb81b959f9dc5959764f295546bd094ea215094dbd1b49479d44293bf864e90dec3a290943691905c70fb9048e8fc8ed4acb68ea9ee8a8e6a85208d8425078cc74a0e8c8c40a78b1d15ca8ae474e18a713de38a19fd6188c8f860889ee77a8861fe138828e6b787d517c587263362868b667186229554861a5c81857f377785276cea84fccbd184d8e40084d2c17584135e9584013fe783f3378c83b31a7d8374ea7983199136825a76bf824f20f6824ebd7681555e53813e6f728128f3f380c37e9880b18522804dee4d7f129df97eff15fa7d601b887c3a5205
  | 7, 6 => 0xafd73875af5a155faf0a244eaee5b794ae08364cadacd301ad7136f2acd99b96aca10b94ac6105fdabff088baba7945fab478d89aac987b3aa7319c3a90f5829a8fc3611a8aceb64a87a7848a86f1acca7cbc393a6cff7bda6bea662a64e8b36a5ef21d7a5dd0329a5cfa42ba5c07eeda5bb71b5a5095950a46729c1a42a80b8a32c9765a304b735a1f4e361a1c9ba37a0cd3e61a0c6aa12a05bcc13a039bc459e60f45a9deb9d439de491ff9dd97e959dc0a26d9cee05e09c86972a9c82001a9c33cacc9c31e4e49c26fc249c0a3ca09bca85189bc89b659bb803d99b500dff9b4c7f429b384ec69b0e75849b0132a199d4553f9982f7c79914f27f98fd6fd7
  | 7, 7 => 0xca146f43c9b1feafc9ad816cc98e47ffc8a2587dc87c4895c8357a45c82a4e78c660988fc5f4e2d0c5ca4838c5a6a101c5825014c4cca2acc2d474bfc2157f87c1c9e5c1c1959e42c18ac36bc169a7a0c14eeb0cc11b76cfc088584ac0425ccac026c9e4bff74d00bfb0bb14bf9c689bbebd2cbbbe769f18be620e8cbdf4d4f6bd90d5bfbc9cf524bc282286bb9f4a6ebb8d2bc0bb70a784baf2a1aebaea72b3bae239e0bab4727aba11faf3b9daa94fb9c4a930b96d0978b9653685b8db3bf4b8b93da7b8b4dfccb8793e82b7f96484b6498d71b49043bcb4659c05b434c19ab373e073b1838f47b14a7c74b0bd8805b0b62913b0b06ff8b084e60eafe37ca7
  | 7, 8 => 0xe2d5d295e2a22ed1e2a072a0e27a972be2760958e173acfee08821eae010dfbadf81d1a5df3e7096df1b03fdde53bb01ddef91daddda770fddc41370ddba2f26ddaadc85dcf66048dccedae9dc851221dc51bba1dc07acb5db4ac3addb3264eddb27b5cbdae1e332dab6ff36da5a94e6da5501c4da067d68d982c8fbd916e5cfd90e7f38d7fdd228d7c5a81ed7c3a15ed7bf7eb3d75bfcc7d6363344d5fbd361d5f72ec6d3ce8f10d35f5289d358ca24d308e0d5d2b37aa2d2925225d271ba71d2517d30d15e3226d149dd79d11892ced0926277d0145ca1cedaf033ce8e225ccdc54d36cd0d9aa2cc85cd60cad7f953cad34aefcaae28b9ca37f440ca317aeb
  | 7, 9 => 0xfd95bff4fd8a6278fd76da79fcd4c3e5fcbe9363fc4e4806fbe33d83fbd7e007fb6d2ecffadbc699fabd7400fab21684faa3a2ccfa4e329afa359d84fa34bf9ef9db42bef9294428f8ec2452f85e47c0f8037aa5f79c521ef75ba0adf542c7dcf4fa5cf0f46969daf3c7c120f3181916f2feec90f267177bf183bd6ff071128bf06727cdf05ab396f0052a5bef7c4fd9ee296cd5ee18b783edbb678dedacebaceda65fbaed6973f8ed652011ec854585ec663512ec01c0ebebf3dd49eb5f51f7eb406b8feace13c6eac36ef1ea929339ea7e1bbfe9a376e3e9a11632e9430aa7e90f7b20e7f44a52e7baf5ffe7311744e6527f1ce50d18f3e4d4507ee3412cc1
  | 7, 10 => 0xff9fd6b2ff0cdf9eff0a3806fee73185fee14d72febb539efe3ef46efda7dea2
  | 8, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc7c050a8c708d5a6c68acfd0c43bc065c02871debc1d1430b40748eeb3136853b160e5e2b158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd1827319db9a5df820a74e31041e4dcf06ac46d957713e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0bc67278
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000fff0fff0f0f0f0f0fc000000fc000000fcfc0000fcfc0000aaaaaaaaaaaaaaaaff55ff5500000000fdfd5555fdfd5555f0f0f0f0f0f0f0f0
  | 0, 1 => 0xff000000ff000000ff00ff00ff00ff00fd555555fd555555ff00ff00000000005555555500000000ff00000000000000fcfcfcfc00000000aaa0aaa0aaa0aaa0
  | 0, 2 => 0xfff0fff000000000fc00000000000000ffff0000ffff0000ccccccccccccccccaa00aa0000000000a0a0a0a0f0f0f0f0ffff5555ffff5555dddddddddddddddd
  | 0, 3 => 0xf0f0f0ff0f0f0f0f0f0f0f000000000aaaa00aaaaaa00aaaa00aa00aa00aa00aaaaaaaa000000005555555555555555aaaaaaaaffffffffff55ff55ff55ff55
  | 0, 4 => 0xdddddddd00000000ffff00000000000055555555aaaaaaaa00000000ffffffff0f0f0f0f0f0f0f0f55555555ffffffffa8a8a8a8a8a8a8a80000ffff0000ffff
  | 0, 5 => 0xf000f000f000f000ff00ff00fc00fc00ff50ff5000000000ffff00ff0000000000ff00ffffffffff0303ffff0303fffffcfc000000000000fcfcfcfcfcfcfcfc
  | 0, 6 => 0xff00ff00ff00ff5a5a5a5a5a5a5a5affff555500000000faf0faf0faf0faf0aa000000aa000000a0a0a0a0a0a0a0a0fff0fff0fff0fff0fccc0000fccc0000
  | 0, 7 => 0xaaaa0000ffff0000fc00fc00fc00fc00aaa8aaa8aaa8aaa8fcfc0000cccc000003030303fffffffffe00fe00fe00fe00ff0000ffff0000ffa8a80000a8a80000
  | 0, 8 => 0x303ffff00000000fffffffff0f0f0f000ffffff00fffffffcfc00fcfcfc00fc555f555f555f555ffcfcfcfca8a8a8a8aaaa0000aaaa0000ffff0000ffffffff
  | 0, 9 => 0xff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaa8a8a8a8a8000000a8000000aaa0aaa0a0a0a0a0fca8fca8fca8fca85757575757575757fafafafafafafafa
  | 0, 10 => 0xfcfc5454fcfc5454ccffccff00000000f5f5f5f5f0f0f0f0aaa0aaa0aa00aa0088aa88aa88aa88aa55ff55ff55ff55fffcfc0000fcfcfcfc00aa00aaffffffff
  | 0, 11 => 0xffff5555ffff000000ff00ffff00ff00fafafafa00000000ecec0000ecec0000aaa0aaa000000000eccc0000eccc0000f0f0f0f00f0f0f0faaaaaaaaa0a0a0a0
  | 0, 12 => 0xaaaaaaaafafafafa00aa00aa00aa00aaff5500000000000000aaaaaa00aaaaaafccc0000cccc0000a5a5a5a5a5a5a5a5fcfc0000fffffffffaf0faf000000000
  | 0, 13 => 0xf000fffffffffaaaaaaaaaa00aa00ffaaffaaffaaffaafffcfffc00000000aa00aa00ff00ff00aaaa0000ffffffffaaaa5555aaaa5555ff00ff00f000f000
  | 0, 14 => 0xaaaaaaa0aaaaaaa0ff00ff0055005500ff550000ff550000fcff00fffcff00ff5555ffff00000000a8a8a8a8888888880ff00ff00ff00ff05555555555005500
  | 0, 15 => 0xaaaaaaaa55555555fefefefe0000000000ff00ff00000000fdfd0000fdfd0000a8a8a8a800000000ffff00000000ffffaaaaaaaaa8a80000aaaa000000000000
  | 1, 0 => 0xf00ff00ff00ff00ffcfcfcfcfc00fc00ff55ff5555555555ff000000ffffffffddddddddccccccccf0f00f0ff0f00f0fff00ff00ff000000fcfc0000ffff0000
  | 1, 1 => 0xffffffffff00ff0055aa55aa55aa55aafcff0000fcff000000ffffff00000000fc00fc0000000000fa00fa00fa00fa000202aaaa0202aaaaff555555ff555555
  | 1, 2 => 0x5500550055005500aa00aa00fffffffffffffff0000000000300ff000300ff00ff00ff00fc000000aa55aa55aa55aa55ecec0000cccc0000ff00ff0000ff00ff
  | 1, 3 => 0xff00aa00ff00aa00aaaaaaaaaaffaaffff00ff00aa00aa00aaaaaaaaaaaa0000a8a8000000000000ccccccccffffffff55ff55ff00000000fe00aa00fe00aa00
  | 1, 4 => 0xffffffff0f0f0f0faaaaaaaaffaaffaaa800a800a800a800aa00000000000000ffffffffa0a0a0a0ccccffffccccfffffcccfcccfcccfcccffff00ffffff0000
  | 1, 5 => 0xfcfcfcfcffffffffff00aa00ff000000fafa0000fafa0000ccffccffccffccffcdcdcdcdcdcdcdcdaaaaa0a0aaaaa0a0ffff0000aaaa0000ffa0ffa0ffa0ffa0
  | 1, 6 => 0xffff00000000ffff0f0fffff0f0f0f0f00000f0f0000ff00fff0ff00fff0ffff00ffffff00ffffff0000ff000000ffffff00ffffff00fcfffcfffcfffcff
  | 1, 7 => 0xdddd0000dddd0000fc00fc00cc00cc0000ff00aa00ff00aa0000aa000000aa000300030003000300afafafafafafafafddffddffddffddfffcfcfcfccccccccc
  | 1, 8 => 0xfcfcccccfcfccccc00000000ff00ff0000ff00ff00f000f0ffffffffffff000000ffffffffffffffffff000fffff000ffefefefefefefefeff50ff50ff50ff50
  | 1, 9 => 0xaaaaaaaaafafafaffff00000fff000005555ffff5555ffffffaaffaaaaaaaaaacccccccceeeeeeeeffff5555555555550000ff00000000000303030300000000
  | 1, 10 => 0xffff5500ffff550000ff55ff00ff55ffececececececececf0fff0fff0fff0ff00f000f000f000f0cceecceecceeccee05ff05ff05ff05ff0333033303330333
  | 1, 11 => 0x555500005555ffff5050ffff5050ffffaaaaffffaaaafff0fff0ff00ff0000000000f0f0f0f0cccceeeecccceeeeff000000aa000000cc00cc00ff00ff00
  | 1, 12 => 0xff00fa00ff00fa000000aaaaaaaaaaaaffaaaaaaffaaaaaa00000000fafafafaff00ff000f000f00ff000000ff00ff00ff000000f0000000ff00ff00ff00ffff
  | 1, 13 => 0xaaaaaaaa0a0a0a0aff55ff00ff55ff00ff55ff55ffffffffccccccffccccccfffa00fa0000000000fffff0f0fffff0f0f0f00000f0f00000ffffffff55555555
  | 1, 14 => 0xccccffff00000000ccccfcfcccccfcfcaf00af00af00af0088888888aaaaaaaaffff00ff00ff00ffffaa0000ffaa0000ccccccccffffccccfafa000000000000
  | 1, 15 => 0xaaaa0000aaaaaaaafff00000f0f0000055ff55ffffffffffaaff00ffaaff00ff0000ff000000ff00ffffff00ffff0000ffffffffff000000ffffaaaaffff0000
  | 2, 0 => 0xfff00000000000000303030303030303a0a0a0a000000000cc00ff00cc00ff00dd00dd00dd00dd000000ffaa0000ffaa5500ff005500ff000000aaaa0000aaaa
  | 2, 1 => 0xffff0000ffffff0000ff00ff55ff55ffff00ff00ff55ff55ec00ec00ec00ec00ccccffffcccccccc0000ffff0000aaaa1313131313131313a000a000a000a000
  | 2, 2 => 0xccccccccffccffccffff00aaffff00aafcfcfcccfcfcfcccddccddccddccddccf0f0f0f0a0a0a0a000000000aaaaaaaaccffccffccccccccccffccffffffffff
  | 2, 3 => 0xfcecfcecfcecfcecaaffaaffaaffaaff0055005500550055ff0fff0fff0fff0f0f000f000f000f00ffffffff00ff00ff555555555f5f5f5fccccffccccccffcc
  | 2, 4 => 0xfffffffffffff5f5f5f5f5f5f5f55050505050505050555500005555000000aa00aa00000000cccfcccfcccfcccffffffff0fffffff0ffff0000f0f00000
  | 2, 5 => 0x55555555ffaaffaaff00ff00f000f000000000000f0f0f0fffffffffff000000ffff0000ffff00f0ffff00f0ecccecccecccecccf0a0f0a0f0a0f0a0
  | 2, 6 => 0xffffffffaa00aa00fcfcfcfcfcfc0000ffffffff00aa00aaffffaa00ffffaa00ff00ff00ffaaffaacccc0000ffff0000a888a888a888a8885f5f5f5f5f5f5f5f
  | 2, 7 => 0xccccccccccffccffffff0303ffff0303ff005500ff005500ff00aa00aa00aa00fefeaaaafefeaaaafafafafaaaaaaaaaffff5555ffffffffaa00aa00aa000000
  | 2, 8 => 0xfafa0000fafaffff0000aa000000ddddccccddddccccccccccccfcfcfcfcfcfcfcfcfcccfcccaaaaaaaaaaaaa0a0ffff0000fffff0f0ffff00ffffffffff
  | 2, 9 => 0xfa00fa00aa00aa0000ff00ff00ffffff0000000000ff00fffffcfffcfffcfffcfcccfccccccccccc000000ff000000ffaaaaaaaa00aa00aaff000f00ff000f00
  | 2, 10 => 0xfffafffa0000000000ff00ff0fff0ffffafafafaf0f0f0f0aa00aa00aaaaaaaafffff0f000000000555555555555fffffa00fa00f000f000ffff0000ffffaaaa
  | 2, 11 => 0xffffffffaaaa0000aaaaaaaaa0a000000000fcfc0000fcfcff00ff00ffffff00000000000f0f0f0ffffffffffcfcfcfcfcfca8a8fcfca8a800ff00ff00ff0000
  | 2, 12 => 0x5555555550505050aaaaaaaaaaaaffffff00ff00ff00aa00ff00ff00f0000000ccfcccfcccfcccfcfa00aa00fa00aa00aaaaaaaaaaaaaa00ffff55ffffff55ff
  | 2, 13 => 0xff00ff00ff00f000ffffffff000f000fddddddddfffffffffaaafaaafaaafaaaaaff0000aaff00000000fff00000fff0ccff0000ccff0000ff00ff00fff0fff0
  | 2, 14 => 0xfffffffffcfc0000aaaaaa00aaaaaa00ffff0000ffff5555fa000000fa0000008888aaaa8888aaaaff05ff05ff05ff05aaafaaafaaafaaaffffffcfcfffffcfc
  | 2, 15 => 0xaa00aa00a000a00055ffffff55fffffffefe0000fefe0000aaa00000aaa00000ffaa0000aaaa0000ffff0000ffff00ff000f000f000f000f00000f0f00000f0f
  | 3, 0 => 0xdcdcdcdcdcdcdcdcf0f0f0f0ffffffffccccccccddddddddccffccccccffccccccccccccccccffff00fa00fa00fa00fa000000000000ffffff00ff00fa00fa00
  | 3, 1 => 0xffff0055ffff0055aaaaaaaaaaa0aaa0ecececec000000000000ffff0000ff0000000000ffff000000ff000000ff0000ffff0000fcfc0000aaaaaaaaffffaaaa
  | 3, 2 => 0xffff000055550000ffff0000ffff0f0faaaa0000a0a00000ff00aa0000000000cccccccccfcfcfcffffffffff000f000ff55ff55ff00ff00aaaaaaaaaa000000
  | 3, 3 => 0xafaf0000afaf0000cccccfcfcccccfcf0fff0fff0fff0fffffaa0000ff000000ffffffff050505050a0a0a0a0a0a0a0affff00000f0f0000fcfcfc00fcfcfc00
  | 3, 4 => 0xaaaaaaaaa000a0005555ffffffffffffffff0505ffff05050000ffff0000f0f003ff03ff03ff03ff00aa00aaaaaaaaaafdfdfdfdfdfdfdfdfcfcececfcfcecec
  | 3, 5 => 0xfaf00000faf00000ffff000000ff00000000aaaa000000000000ff00ff00ff005555555555ff55ffccccddddccccddddffaaffaa00000000fcfcfcfcfcfccccc
  | 3, 6 => 0x3030303333333330202020202020202fafa0000f0f00000ccddccddccddccdd5550555055505550ff00ff00ff0fff0ffffcff00fffcff00fcfcfcfcecececec
  | 3, 7 => 0xfffffafa00000000ececececccccccccff00ff00a000a000aaaa0000aa000000ff00ff00aa00000005050505ffffffffffffff0000000000f0f0f0f0f000f000
  | 3, 8 => 0x5050505050505050f0f0f0f00000000ffffaaaa0000000000000000fff0fff0ff00ff55ff00ff55ffffffffffaaffaaff0f0000ff0f0000fffc0000fffc0000
  | 3, 9 => 0xffffff00ff00ff00fffffffffafafafafffff0f0f0f0f0f0fffff000fffff000ff00f000ff00f00000ff00ff00aa00aa5555555555550000fcccfccc00000000
  | 3, 10 => 0xf0f0f000f0f0f000ffffffaaffffffaafafaaaaafafaaaaaffffa0a0ffffa0a0ffffffffffffff00fff0f0f0fff0f0f0fffffffff0f00000fffffafafffffafa
  | 3, 11 => 0xfffffffffffff0f00000f0f00000f0f0ffffaaaaaaaaaaaafffffffffff0fff0f0f0a0a0f0f0a0a0ffffffffffffaaaafff0ff00fff0ff00fffafffafffafffa
  | 3, 12 => 0xfffff0f0ffff0000ffaaff00ffaaff00f0f0f0f0f0f00000fafaf0f0fafaf0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x1010001a4060100019403860020040b81400034038182c0340a8502612408808001040303c12034038381a00406010000b403028120340381400084038180a0340101000034
  | 5, 0, 0 => 0x3898001c10a8541c000a095408000187048a070780038215038300a0001a8541c090d88d42a020005044a07000704220503860080001a85404000800d42a0e0a00c3ea1507050361250a808001409a83008000f00d40e000a07438a0e04810001b5
  | 5, 0, 1 => 0x3854001310a83808031189142a0c0009c06a0e048a4001b50a8b8120001a8545a000a00d44c0c0005016a2c00050062b50603c001405a81c1800018a9418000a02c40a1101000280350383852000d285c1e280000d42a0c0480034a15070004e225
  | 5, 0, 2 => 0x70f0001e0da81c08000e08542a0c0000c76a0702000062b503854740010a8540014058ad40e390005006a15060503212503800061c1c285418280006540e040188c6ea070785010235038541c141b28d418000a06940e340a0cc64a07188c05e035
  | 5, 0, 3 => 0x6000281920a81c60000187140e0e018e046a07000501045503854382111a81c1c440000d40e0f0005086a1506108000350a838120011283012000190542a021400034a1504800363752003000140ca83000140c8fd42e0f0005006a070a8f8003d5
  | 5, 0, 4 => 0x3838080005a81000031b89141e000a02048a0703028500350385494000e281c2a000e1254180a0005032a07060100623503838084819281c2a061f00d42a0c0a02c46a07070000647506028120001a85c1e000a06d48c0e1e07806a0e0200032245
  | 5, 0, 5 => 0x3838001a15285418090006d40e000a02066a071e000061c50a800281a28281c9e040000d49c0c0200006a0707014001a503838080026a8540c0e0480d40e000187098a07070c0062350100028410d28d41c000a08942a0c0005032a0705000284b5
  | 5, 0, 6 => 0x3800b4030e28541c590a00d42a090000c26a0e0000c702450a83812002c281c1c570006942a020005034a1506000ac0351a830001401a81c2a3e0002142a000e08448a07070a4001b50a830aa1405a81c1e000a15140e150014ca4a070714400035
  | 5, 0, 7 => 0x7980001401a81c08000e0694be0c0005016a0707170062350a808500001a85c1c040000d41c300000c48a1504800361350380006381ba854001401979418040000c48a15000503213507010ba0001a81c005c0187140e0e1e00c46a0707800285b5
  | 5, 0, 8 => 0x119400140d281c00140e19140e0e0206846a0705000280850383000031c280800140190541c3c0000c48a1106000280b503810000329281c18630000d40e1500070a6a070a838286250a830001005a854281c0909140e0e3080006a071800006375
  | 5, 0, 9 => 0xa850d6121228300014019a940e0c1800006a0e001700624503838ae0001a85404000a00d40e060601006a0707014001b5038c4082f01a81c7800018dd40e0e00050d2a0e020003c1b50a9a0120001a85418000a19d40e040000ccca150005006505
  | 5, 0, 10 => 0x3854280338a83808000d09144c0c0480006a15060002870507800280337a8301e090000d40e0e02000dca15070004e1b506024000310281cda040007142a020005036a0700170063750b83c00142da9181c040f00d4d80e0200006a0707000362a5
  | 5, 0, 11 => 0x1000281a10281c1e000a1dd42a760005016a023a800281a503810001a1ba8541c5d0008540e0f0005096a073a00006375038181e2801a89818000a06540e0c1e00006a1501000280b506000280339a8301e000a06540e1500070e4a0c0005032205
  | 5, 0, 12 => 0xa824000315a81c2a000e1ed4f40e0005006a0707010007950a83884000da85c1e140188d41c090006c82a06050782803503830005c01a89804000a06940e0c0b00006a0702000361c507024001b3c28081e000a06942a0e0006c76a07078d028325
  | 5, 0, 13 => 0xa830280309283900000189140e0c0200034a1507000287f506024080001a81c1c040d88d40e002e07064a0e3f010000350381000033ea81c1c001c06940e0f1400010a0714800061c50a800281915a81c1c7c0006940e000e0cc42a023280028035
  | 5, 0, 14 => 0xaa14001405a83108000a00d42a0e048009aa0717010000350a830008305a81c1c820a00d40e0e1800034a1506050322350384430000829381c040006d40e0e1480c46a1500158062b50b800280322a85418090188d40e810200006a070a80042525
  | 5, 0, 15 => 0x16030001401a85c0014018cd40e0f0005010a0c00050068c5038540c8b01a81c088a0000d42a020a06846a0707000068950a80800140e281d10000a07140e154385006a0c048a4000351a83800140da85418280002d40e0e0200032a150621800035
  | 5, 1, 0 => 0x3810001b1ba83000142082d51e0c0200006a260100028035038c40a0001a8542e3e0000d4040f0005006a0707004001a503854001447280800140188140e440000c6ea0746800063750383878000d281c00410e08541c040006c48a023a80028035
  | 5, 1, 1 => 0x3838001b1c281c00030e0a942a0c0005016a07148000637507144000312281c0a000187140e000e08470a4f02000062450383808001ea83014000a02d40e0e0017034a0707001221b5060f0001e01a81c1c040008941c290000c48a154800028035
  | 5, 1, 2 => 0x7000281b35281c1c040016140e0e1800036a1500050260b503854281c09285400140da5940e0e0188c54a15071f8002154a83c001401a81c08000e0c940e0c0200036a0707014062350383800034a281d26040000d40e150005124a070303808035
  | 5, 1, 3 => 0x3838020001a81c00140e949422020005034a17078002808507184000312281c1c040002142a02000512ea1503030120350303c3c1401a81c30040006942a020a00c46a1501000201a503830520001a81c08000184d42a6c1f00006a170500028035
  | 5, 1, 4 => 0xa83000270d281c1c3c0006d41c000a06ce6a071d0100003530000280319a81c2a00099ed40e0e0006d36a1506001341950a8b400140d28981c090006d42a000a06d32a074c0100003503a201c000828381e090006d40e040006c26a0e0480036205
  | 5, 1, 5 => 0x39a0080001a85c1e000a06942a090006c38a0707120b832503838e80001a81c0003150dd40e0e0017036a1506000289e50381400031ba83800031509140e150a1ac24a070200c3823503a74080001a81c2a8a0008540e0e0200138a0e0280006245
  | 5, 1, 6 => 0x74f81000035
  | 6, 0, 0 => 0xa85c1c140188d80e151400006136038981c280188d80e000a06c26a46230381e1e0a00d80e0e0200006246518541c000a06d80e152422828326038541c280016180e1507001441a6038381e280188d80e0e508c000036038541c000a08980ea000050067d6230383c140188180e0e0005034456
  | 6, 0, 1 => 0x38541caf0000d80e155700028036038395a000a06d80e1527800281960383800ac0190580e310780028036038541c005580d80e1500051541c603aa41c280000d80ea80780028036538541c140d88d80e150700028a660385430280006988c2607078280360385400030e29580e152405064376
  | 6, 0, 2 => 0xa83800140d82d80e0e00050dc20603ad000140188180e6d07800281c60383014000a00d80e140187066236038441c000a00d80eb3000500637603ac81c000a1b980e0c0005036786038181e000a00d80e154e800281a603ac41e000a06980e15072c000036039b400140e08182a4f0005006246
  | 6, 0, 3 => 0x3898da000a07180e0e242b428326038541c0001aed80e150a2e838236038541c280002180e0e07800286e60385400b90187180e4007001340360385418b80000d80e1500050163760380028030e2dd80e155600c4637603854281c0d08d91e1506000281b60a83934031189180eb60705006b56
  | 6, 0, 4 => 0x380028030e8dd81c0f000503424603830001401b0d80ec20700028036038541cc10008580e0c00050364160a86004000a00d80e15600002803607000281a1009180e2607000286e6038541c005f86980e15072f80003603854001401af580e1507000201b60383808000186d80e000a00c38bc6
  | 6, 0, 5 => 0x38c41e000a06d80eca07000280360a8003c140d87188c15070240003603830001401b2580e150700006c86038541cc70188d80e1507000067b60a93c001401b1984c0e000503424603838009a0190580e000a104383260385450000d84d80e5f07000280b603854001401b159882600050061c6
  | 6, 0, 6 => 0x385474280000d80e0c05000281b6038441c000a06d80eb300050363760383850000191580e1507000421a6038541c000a33d80ece070a0000360383800146686982a4f00050362460385598000a04d80e1557000281b60a83808000189180e000a00cf01360a83800cb0189180eb200050061c6
  | 6, 0, 7 => 0x3838280311add80e156a05006d360386000142086980e15070a0009c60385400d2018dd80e0f000503437603854001401b4580e0e00050661a60380028032084d82a0c0005032036038541c0001b4180e2802000061c603800281a1b88180e150a00ca42360383800142c10580e1507000200b6
  | 6, 0, 8 => 0x38541e000a02180e1534000281a6038541c000d9ed80e1507001b403603a75b2000a00d82a0e003600624603b5c1c000a06980e154e8a00003603ac41e280000d80e15368002813603838005c018c980e0c00288062060389800140d0dd82a0c000503224603854001401b5980e0e00354b8036
  | 6, 0, 9 => 0x3838001420b7d80e15070f8001a603800281b3c04d80e0e000508208603800281b0e08180ede0700028036038441c000a02d88c150f050061c603b753e000a10598826070500623603b701e000a00d80e150a00c466660a83800140db6d80e0e14000821a60385450030e08d80e150200006376
  | 6, 0, 10 => 0x389800140d87180e0e710002803603ac81c140188d80e0e0004034206039a1c2000a00d81c0f14000062460a8383c140d88d80ea0000500637603855c0000a00d80e1507001581b60383c00140d87181c280000c402460a97514000a00d80e0a00050061360385418480a0c980e154f800281a6
  | 6, 0, 11 => 0x385400143707180e0e14010062360a838001401b9180e1500050061360a80800140186980e1507001061a6038981c000806980e1506000280b60a830001e0a06980e15070002858603acc18000a00d84c0e140000624603800281b2084d80e0e07800201a603855c6140188d82a5d0005006376
  | 6, 0, 12 => 0x38541c004d06d80eea073a4281b60a80158031b89182a000a07034246038a000031b881800140187066246071755a000a00d80eb30700158036740541c000a02d82a0e002683224603855ce000a00d80e150c000281a603838001401b9980e15070002867603838500001b3580ee507800281c6
  | 6, 0, 13 => 0x3838281b1188180e15000500696603855dc000a0698001707800280350383c0014019f582a170005006376038985000018dd80e15070002808603855da000a08980e0e00051384160380028033e88180e0f1400006376038541c007600d80e0e140000633603b741c280010580e157580028036
  | 6, 0, 14 => 0x38553e280000d80e150005036136038981c140d88d80e0c00050342060385006410e08d82a0e6380006246038380014019a980e6d79000281c60a83800f10189181c5d78000280366209902000a00d80e2600050067d603854d0280000d80e0e0785036236038541c000a3bd80e9d0005006416
  | 6, 0, 15 => 0x3a041e000a00d80e2606000281a60a83850090006d80e0e180005e03603854da140e08d80e810005006206038541c007b80d80e1507001ec0360a8081c000a00d80ea907000281b60385400147a80d82a004d00c6e246038541c0001bd180ef30005006376038301e000a06980e880700028036
  | 6, 1, 0 => 0x380028030e40181c000a00dfe24603bf818000a00d80e1506010000360a83050000f00d80e26408002803603854001401bf580e000a3f0063760a80028032909180e000a00c38fb60a98000140187180efa07800280362301c2a140e0c99f215060002803603be01c000a1e180e1507050dc236
  | 6, 1, 1 => 0x3838001401c0980e0e00050f01a60383800032088580e152780134036038541c000a27180e0e003540620603be01c000a10580e1563800063760385430280000d80e4007000281a6270381e000a06d80e0e00050070160700028035b89182a0e0a068462460001c1c040006d49c0e0005036206
  | 6, 1, 2 => 0x38c41c040000d80e1500040381a6038981c006a80d80e0e07824000365385418000a00d82a000a00ccc2460383801040188180e154e800280360a830ba000a00d82a280000c382460383812000188189c2607000281b6038381e006a80d80e1507002061a6038d00014018cd80ef200050061c6
  | 6, 1, 3 => 0x3b381c000a06d9640e0005006246038381e0001c1980e0e000503220603838001401c2980e15070000709603854681401c2182f0707000280360383800038308180e2607024000360005418090000d40e1500050390560383800142086980e15070002870603854001401a65862170780028036
  | 6, 1, 4 => 0x38981c0001c1980e6800050064160001c1c290000d40e1500050070e6038561a000a00d80e150700218036038380014019cd80e000a00c6eb7603854281a118dd80e1507001441b60a8c45e140189180e0e07800281960385400140dbf589ca906000280360383800140d91580e150700216036
  | 6, 1, 5 => 0x383942000188180e1507002281a603a7c00140190581c2802000062460a83801130a06d80e0c078a000036038387c000190580e0e0a00c46fb61303800140189182a0e0005033126038981c000a065800150600028195038541c008880d80e0c14000062060385418008800d80f0f0700028036
  | 6, 1, 6 => 0x38981ca10000d80f16000500666603a2800140188180e154e800281b603ac41e000a06d80e15072e0001a60a85c18000a00d80e26060a0000360384400140e069988260005006376038381ea10000d82a17000bc2803603838280311c0180e0e05000281a60385462a11780d80e150745400036
  | 6, 1, 7 => 0x39001c280000d80e2645000280360383808000187180e1500050342b60a83850031189180e0e0000c423860a838001e0a089818000f0500641603ac80014018dd880000a00c3824603854281b0e08d82a000f05036376038541c008c00d80ef207050062360383d14000a00d82a0e0045c06246
  | 6, 1, 8 => 0x1303800140d8919462607000280360005006410e09180ed70700028036038a00800018dd80e158e050071b60703c00140d891a341500050067d6038541c000a46580e0e1400006786038541c100d08d80e1800050064160a830009a0189181c000a06c402460383c0014018dd82a000a00c567d6
  | 6, 1, 9 => 0x38541c000d88591e0c00050062060385418c70000d80e0e0005036cd647ac818000a00d80e154f800280360a83170000f00d80e1545000283260a9b400140e09188d20070782803606028001e0a00d8001501000281a5038541d1f0000d80e1534000280360385400148f19980e1500050391d6
  | 6, 1, 10 => 0x4789818000a00d80e0e0005044206038381e000800d80e15070024403603800281b1b88182a5d75800280360385400d50187188c150f05006376038441c140d08d80e0e00040062064a8541c000a00d91e0c0780028036038545003118dd80f2107800280362705400140d87182a0e00050dc246
  | 6, 1, 11 => 0x385401280a07180e1507001060360380028030e49d8800e0a00c462460383814280000d80e2607000200360383850000d9e180e0e07800282260385412000187180e150749829256038441c000a49180e0f000503637603854001401c8d80e0e00050363360383800a20d08180e150a00c467d6
  | 6, 1, 12 => 0x385400140e4c182a0c00050072f603830001401add80e15060503423603854d0000a06d80e1597000281360385400030e41980e15034b4280360a830001401cb180e150c00028036074ac00140189180e0e0212000036038981c000a08980f2a0005006376038541c009480d80e260005036376
  | 6, 1, 13 => 0x3acc1c000a06980e0e0200006326038541c0001cc580e1514000382160385502140188d80e154f800281b60705006411189180e0e0005036a462783c00140189180e15070f8001b60a8181c1e0a00d80e1514000062b6038540014370dd89e000a00c402460383850000d90580e1500050321c6
  | 6, 1, 14 => 0xa830001e0a06d81c000a00df62460383da8000a00d80f2000050061c603cd00014018cd89c1507050362360385400140dc8d80e0e14000063860385542000187180e151a0bc280360a800281a1b89180e0e04810000360385666000a00d9882606000280360a83801320189184c4f0005006246
  | 6, 1, 15 => 0x38541c090188d80f3907000280364785418000a1b989c1506000281a60385430000a06d80e1500051393860385400ac0199981c000a00e002469b8541c000a06d80e15073540623603838080001c1980e15074d800036038541c140184980eb206000280360a85c1c000a021a6a150700028036
  | 6, 2, 0 => 0xa838001e0a16182a0e0004034246038541c140c88d80e0e07801580360383a7a000a06980e159e000280360383a76040000d80e0e002b0062060a83850000c89182a000a06c382460383050040000d9e40e0005006246038549e000a06980e0e0a00c47276038500641118dd82a0c9d00028036
  | 6, 2, 1 => 0x385430000a02d80e000a00c6f006038541c008180d80e15060a006236038541c28240c982a0e0a06424246478540014018ad80e1507001060b60a8003c140184d80ead00050061c60383970000190580e000a00c6efb6038981c005600d80f3e070a000036039001c000a00d82ece0700028036
  | 6, 2, 2 => 0x38541c000a50980f41070002803603c801c140188d80ef2000500637603ce41c000a06d80e1500040061c6038301e000a06d80e000a00c822b603d0018000a00d80e0e4200028036038541ca10188d80e0c00050362060383800da0188188c1506078280360385468140e0c980e15070027e036
  | 6, 2, 3 => 0x3d1800140187180e0f0005038326038541c280002d80e15070028a1a6038541c00a200d80e1507010001a60a8a000031b89180e2606000281b6038541d430000d80e15450500623603ac41c040000d80e15000503822603838009a0188180eb3070a00003603800281c1908180e150721800036
  | 6, 2, 4 => 0x38541c000a52582a0e0a06c462460385418000a1b980e15070a0004d62003800140c89180e0e048a40003627cac00140189180e2607001340360700028191f89182a000a00cfa2460389800140e0c980e15a4000280360385400100d0dd80e0e00050074760883800140d09180e0e0780134036
  | 6, 2, 5 => 0x3854001401d3980e0e00050367860385400140c9ad82a000f05036136038541c008a00d89c15060a000036038280014018ad8000707014000350a838ba000a06980e4007000281b60383800142c08182a0c00050074d603d301c040000d80e183a800281a603854194b0000d80e0f00050074a6
  | 6, 2, 6 => 0x38601e000a06981c000a0648224603838001401a3180e0e5685006236038981c000a16180e15a7800280360383c00140184d80e1800050342060a83000140d09180e15278a00003603854188b0000d80e1100050061c60383c001401c6d80e000a00c262060a80028033589180e0e0780028586
  | 6, 2, 7 => 0x2000028031b89180e0e078a0001a60383800140408180e150a06c46376038541c100188d80e0e14000342060001c1c00018a940e1500050062b6038540003298dd80e260c000281a64785418140188d80e110005034376a803800140189180e2c07000280360389800140184d82a810005006246
  | 6, 2, 8 => 0x38540014098c980e26070002808603acc1e000a00d82a0e00354062460a85c1c000a06988c150707828586038981c280006980e0e020000637603856a2000a00d80e0e07800280860383800a201add80e1507050442360383028032088d80e0e0005006c9603854622f0a02180e0e2405082326
  | 6, 2, 9 => 0x3830001401bed80e0e00050820b60383c00140d84d81c000a00e4e246038c41e140188d80014019046e246038541cb80006d82a000a00ea8246a985418000a00d91e0707010000360385400ac0187182a0e048000624603800281b098818001501000280350383814000a06d80e150700029526
  | 6, 2, 10 => 0xa83800038309180eb30a00c463760a838009a0d09180e26000503613603830001401c0180e1107000201a6039009e000a00d80e15075640003603800281c1986980e1500050075860ad5c1c000a00d80e0e003dc062060383800f60188182a4f0a00c4624603854001401d5982a0eaa87828036
  | 6, 2, 11 => 0xa83000140d02d89c1507000282262703000140190580ef206000280362705400140d8dd9f20c07800280360a838505d0000d80e0e1e0003c0360385400140d8ad80e31670bc28036620981c000a27182a0e0005032246ad01c1c040000d80e15002b0343760383014140188d80e110705006236
  | 6, 2, 12 => 0x38381e000a271988070701000036038541200018dd82a0e50800062460385418000806980e1500268061c603ba9d2140187182a0e04800061b60383800144e08182b5c00050062460393c00140190580e15a8800281b60a83050000189180e1500354063760a8383c1401d6d80e0e0042c06b76
  | 6, 2, 13 => 0xa83800140c86d82a0eaa878281b603850061c1188180e150000e0c3760a83800140cb1980e150700038216af83000140190580e9d07800280360aa2800140189180e2607000289c6038541c000a579a400e000500624603838500001d7580e9d00050062060380028031bc9d80e150731c001a6
  | 6, 2, 14 => 0xa85c1c280000d80e1507000296160385400142906980e0e0042c062060380028031994980e1507000280b6038541cac0188d80e1500050b01c603ba81c040000d80e264e800280360383800da01c0180e0f0a00c382360385400140c8dd80eb307000280362703014000a00d80f600700028036
  | 6, 2, 15 => 0xa83818000a02d80e15b2800280362705418000a00d80e15b200028036038540163018dd80e3100050064560383800140187580e15508000637603856c4000a00d82a6800078280360383800140d2dd80ea900050061c60384418000a06980e1707800280360389828030e08d80e0e0028836206
  | 6, 3, 0 => 0x1c08000187140e150a07064236038540014040719882607000281a60385400140d19980e0e06010000360383800031088180e0e020005e036038549e000a00d80e1514000381a6038541c000a5998800c0005006246038a000030e0cd80e150605036236072b400140189180f200005006376
  | 6, 3, 1 => 0xaf85418000a00d80e15005a4063760ada000140189182a000a06c6e246038981c000188580e1507000296760a83800100189180eb307000281b60383a7a000a00d80e1507554283260717400140190580e15002b0067d60383801180188180e0e0780006216038541c9a0188d80e7507000281a6
  | 6, 3, 2 => 0x38541c00b688980e1507001a403603856d8000a07180e110700028416038540056018dd80ead4500028036038541c480008580e15188bc281a60a93c18000a00d80e000a5ac063760a838001411091818000a00c8224603838001401da980eb207000281a603839703c0000d80f160005006376
  | 6, 3, 3 => 0x385430140d08d80e6807800280360a93c00140c89180e15000502705603b380014018718620f000500624603856de000a00d89c1506000281b60385428030988d80e150c000281c6039a000140188180e0e14010001a603ab40014018dd82a0e000514c246b70541c000a00d80e1507050b0236
  | 6, 3, 4 => 0x602800140189180e15b90002803608838001401891966000a00c6e246038541c000a5c582a17078002803603a7c00140188180e1527800281b603dc01c040000d80e1506001aa036038387c000188180ea907050062360385400a20187180e1507001960360a8395e000189180e000a00c38456
  | 6, 3, 5 => 0x3855da000a00d80e26070f8000360385400144e07180e0c0005007276038540014110dd80e8aba0002803620038009a0189182e0e0005006416038541c0001dcd80e150602400036038540010018dd80e9f07800280360383c00140182180e0e078f80003603898d0000a00d80e151400006526
  | 6, 3, 6 => 0x385418000a06580e0f00050077660383800a201bed80e150600007066060003c140188180f7507000280360001c1c040188d42a0e2e80028036038541c140408d80e150005007386230541c1e0a06980e183a8002803603a801c000a00d80e0e1400006b76038541c280d08d80e264f80028036
  | 6, 3, 7 => 0x3839d21401de188c153407828036bb81c1c040000d98826070a0000362705400140184d80e005600c823760380028410e06980e1514000066660383800a201c0180e180005006206038541c006c00d81c004d00c82246038c40014018cd82a0c0005006246038541c147788d8180f0007828036
  | 6, 3, 8 => 0x780028030e09182a0e00050440b60385418a10000d80e1507010001b60a83850000f06d80e260c000280360385428f50188d80e1500440062b6038545e1401de580e11000500637600050061c1009180e6d000503833603854281b0988d80e155800006376038601e000a00d84c0c0007828036
  | 6, 3, 9 => 0x3855da000a06d80e15188f800036038541ca20188d80e0e0a00c464561300028030e09180e150035438326038380014045f180ece070500623603c8018000a00d80e15188a05e03603dec18000a00da6a1500050066660a83800ac0189180e15070022003603de81c000a00d80eb2070a000036
  | 6, 3, 10 => 0x380028032094982a0e24174283262705400140d84d8001507024001b50380028030e5f982a0c00050362460383afa280000d946150600028036038541c144e08d80e1506000284b60385400030e08594e1507000281b60380028030e33582a0e2e800281b60a85c1c000a00d80e150303050036
  | 6, 3, 11 => 0x385400145d07180e15c0000280360385400140e06989ca907000281b603bcc1c000a00d9d40e7485006246038441c000800d94e1506050062360a800281c1909180e1500050b17f603b7400142087180e1507001341960385404000a06980e154e8500623603ac41e140188d80e150700028436
  | 6, 3, 12 => 0x3838011801bed82a0c00050060b6038381e280006d81ce200050062460383800147e00d80e15070030603603854001401e0980e15075542905613038001401e0580e15070004e1a60383850000d88180e153680028526230541c280f00d80e0c56800280360a9b01c280000d80e0e0a10434236
  | 6, 3, 13 => 0x383800140d3ed80e000a00c38a46038547c000187180e1506000200360a85c1c000a06d80e000a00c826660389a78000a00d80e26070a0001b60a83800142c09181c0f0a00c46246038540184018dd80e280000c821c60383808000188588c070701000036070003c140d9e181c140188c40246
  | 6, 3, 14 => 0x38541c0001a9580e153b000281a603854009a018dd80e15070a0006e603ba9d214018dd9520e0005006246070003c140d90580e15070030a0360383800140d40182a1800050342460383c68000a00d82a0e00050ce24603854da280007180e1506000282260a80028030989184c0e0a00c46246
  | 6, 3, 15 => 0x385502000a27180e15004a4061c60385006231b88182a0e14000342460a83b0c1401b6d80e150005006526038541c000a27980e15002b03637603bc81c000a06980f2007000285860a838009a0d89180e000a06c38336038541c031088d80e3117850064160383828036688d82a000f050062b6
  | 6, 4, 0 => 0x38982803118dd80e0e0005006bc6038541c005c80d80e1500444067d6038541c00c386980e0e020f80003603838001401add80e1500050b03760a80028034b09180e1106000280360383c2803118dd8000e02000062450383828031988d82a0e000501024603b741c142088d80e0e0005006ff6
  | 6, 4, 1 => 0x270553a000a06d82a0e0000de8246038381eb80000d80e0e1400c8223603acc00ac018dd80e15000500666603e241c280000d80e15340500623603aa40014018dd82a000a06c262460383970000188182a0e0005310246038541cc70006d82a0e5c0003c1b60700028033509180e150712029306
  | 6, 4, 2 => 0x383c0014018ad82a0e00288062460001c1e000a02140e1500050103760700028032289182a0c0005006db620038001401e2d99c0e00050062460380028031588180e151400034376038981cb80000d80e150700006496038553e140188d80e15070f806236230383c140190580eb300050078a6
  | 6, 4, 3 => 0xa83800140dcbd80e0e0005036b76038540c2f0a00d80e150600158036038980014018ad82a0e00050372c6038541c000a15180e0e1400006fb603838001401e3180e1500050347d6038541c4a0000da6e1500050361c603855c6000a00d8802607000280360001c0800018dd40e150005036526
  | 6, 4, 4 => 0x3bc81c280000d82a9d00050062465883c00140189188c15072e03c0360385430140188d80e1500050262260383800143710580e150c000201a6038541c000a63982a4f0026806246038541c00c680d82a0e0005138246039b400142087180e0e14000070062003800140d09182a0c0f05006236
  | 6, 4, 5 => 0x385400a2018dd80e150700029906038002803228dd80e4000050061c603e3c1c000a00d80e1540800281a603b380014018dd80e3105000280360700028410d09180e15070022e0360a850061c1189180f600005006526620981c000a06d80e1500050366660385430000a25d80e1514000361c6
  | 6, 4, 6 => 0x87838001401891b2415060002803603d001c000a00d80e15188bc281b60385418004d00d81c0f000503224603ba818e90a00d80eb207000281b603d000014018ad80e15c8800281a60383808000f00d80e060500028036038541c550a06980e1566000281c60700028191009180e000a00cf01c6
  | 6, 4, 7 => 0x1c2a000e08540e0e00050b19560383028031188180e0e14010001b60383890141908180f2a070002803603acc00140199980e1507001aa1a60a83a74000a06d88c1507050072c60385728000a00d80e110c000281a61303800140c89180e150700326036038541c000a16d80e150005138376
  | 6, 4, 8 => 0x38541d4b0000d80e1507000286e60389818140188d80e155a00028036038981c480a0c980f960700028036038441c280006980e0e00050352760380028410d0dd82a0e0000c422460700028036689180e150600028586038c41e000a02180e1507024001a6038301e140188d80e0e0792028326
  | 6, 4, 9 => 0x780028031b89180e1542800281a62003850000189181c000a00c66246038541c280d88d80e000a06cf01c66e83800142089180ea906000280360383800140588180e1507000350660005006371009182a0e3f0a000036038541d980000d80f9707000281a6038545000019f5800070700006385
  | 6, 4, 10 => 0x385418280006980e2607000280b60005418000a02d44c000a00c6e246039001c140188d80f9c07000281b6cd8541c000a00d80e155c000061c6038540111018dd80e1507051759a603e641c140188d88c1507078281b6038541c8b0000d82a0c1402400036038381e000a02d80e0a00050061c6
  | 6, 4, 11 => 0x3854621401e7580e15408a000036270301e000a00d80e150100028036038002803668dd81c280000c82246038541ca10006982a6800050062460001c18040000d40e15060002808603800281b2087189c0c00050062060383850290000d80e15000bc280860383828033c08d80f340780028036
  | 6, 4, 12 => 0x385400142919980edd0005082376038541c001380d80e15003480666603838299f0188d80e4f07800280360385514000a06989c2606000280360383800102086980e15070033c0360aa7c00140189182a0e1f0000624603c801c000a06980e4f000500620603856983e0000d80e150000c42376
  | 6, 4, 13 => 0x38545c280000d80e0c000500645603838001401e9180e150700007a3603b3818000a00d80e0e0005006fb60001c1c300000d42a0e300002803603854001401e8980e1507684001a603c80d0000a00d80e15a405006236270541c280006d80e262780028036038541da00000d80e000a00c66376
  | 6, 4, 14 => 0xa80028190e09180e151f0000637603854ec000a00d80e15072e0062360383c280311c6d80e5f07000281a60383814140188d80e0e1400007276038a00003208dd80e0e00050070060a86000140189180e0e0a06cf02360383982040000d80e150600144036038d41c000a06980fa50700028036
  | 6, 4, 15 => 0xab7018000a00d82b3300050062460383808000186980e150a00c462b6038380003b988180e15076a0000364785418000a06980e0e0a06c82236038541c280006580e150700029a760385418000a27180e000a00c827d60a83001130a00d80e0e0005037a660380144030e08180e0e56800281a6
  | 6, 5, 0 => 0x3d8000140187180f20070a00003603a0400140190589c0e00050367860600028031009180e1572800281c60a83828030909180e0e0005036fb60703cba000a00d80e150705032126a98541c000a06d80e15d4800281c60717400140188180e0c00050821a6038541c00c380d80e152405038326
  | 6, 5, 1 => 0x38441c000a06980eb300050343762703800140d90580ef207000281b60a93c00140d09184c0c0005006246038541c00018ed80e3107800281a60385400140e02d80e150700029ab6038541c00d500d8180f00050062460383800140dc0180e15142280003603acc00140187184c0e2e80028036
  | 6, 5, 2 => 0x39001c000a06581c000a00c7e2460383944031188180e0e0005007ad60385418000188580e4f95800280360a83828191189180e0c0005006cd60383800140c8fd80e0e003540641603838001401eb180e1500050067d60a83850000d89180e150700006536270540014018ad80e0c05000281a6
  | 6, 5, 3 => 0x700028033c091ab41507024000360a8c42e2f0a00d80faf00050061c603b741c040000d82a1801000281a60385580000a06982e0e0005006206038541c420000da6a1500050063760383812000190580fae00050063760a838ba000a0c98800e000500624603be814000a00d80007070f000035
  | 6, 5, 4 => 0x4785418280000d84c170700028036038541c000a6cd82a0c00050067d60721000140189180e0e0000c830660385764000a00dabe0e000503641603ec41c040000d80e1500050066b6038300014018cd80edd06000284160383850ad0000d80e150c000200360b8381e000a00d80e15076c000036
  | 6, 5, 5 => 0x38541c550a00d80e150700007b76038541c0001ed980e1514000363760383b6a000a06d82a0e0051006246038541c00da00d80e005600c6e20603800281c0d08180f5007000280360700134031009180e15408002803603b281c000a069a820e00050062460383800140199180e0e0005032416
  | 6, 5, 6 => 0x385400140d9f580e0c0005006a4613038009a0189180e15060f800036038541c140588d82a0c006e0280360a85006231b89180ece0700028086038541c005606980eb30705006236038541c280008980e0c14000064160383c00ac018dd80e0f00050381a60385722000a00d81c0f0026806246
  | 6, 5, 7 => 0x3ee41e000a00d81c000a06cf02460385408000187182a000a064d624603a280014019058800e00050362460384430000a00d80e000a00cf03760385400b90194980e0f000500779603aa53a000a00d80e0e0005037ad60389800ac018dd80e2600050381a6039000014018dd80e0e5080006416
  | 6, 5, 8 => 0x383014280000d80f390700028226038441c280000d80eb3140000637603854001401d5180e1507002080360001c1c002e00d42a0e5c000062462705418140188d82a4f1400006246038541c28000f582a1707000285b603854001401dfd81c0a0005006246038c41e280000d80e0e1f01400036
  | 6, 5, 9 => 0x3b781c000a06982a5d00050061c603acc0014019f580e1507001341a6038577a000a00d80e0e00050ddbc603ba81ce90a06980e1540800281b603eec00140190581c000a06c82246af8541c000a06d82a0e0005007ba6038549e140188da6e15060002803603800281c198c980e150005038666
  | 6, 5, 10 => 0x3800281b3c0dd80e2600050065262701c1c040000d80e1507002da03603838281a11881b7e1507000280360a8380014019bd82a060607828036038540014a48dd80e15070037c0360383c00140194982a0e0602400036038550a000a00d80e000a00ca4206038541c000a06582a000a00c56246
  | 6, 5, 11 => 0x380028033308180e1507024001b60383850050000d80e280000c382060385400140986980e2607050342360a83818000a06580e1507002c60364783000140190580e000a00c26336038557000018dd80e1507001aa1b603f001c280000d80e0e00050f0226038280014018dd80e0e0785034236
  | 6, 5, 12 => 0x2013c00140189180e1597000281c6038540c0e1400d80e150701006236038541c486a8c980e0e00050822260383c00140199980fc1070500623603854d0000a16180ea907000281a60383800140dc9d80e000a06c82376038b00014018dd80e0f14000061c60385514000a00d80e0e0004006416
  | 6, 5, 13 => 0xe105418000a00d80e3117850062060383808000188d81c0f00078281b60700144031009180e1507000284b6038541da10000d80e1500050645260389800140199980e150700037066070003c140d88180e6d07010000360a85c00140187180e2614000061c60385722000a02d80e1507154280b6
  | 6, 5, 14 => 0x38541c00b686d80e1507000ac0360a838ba140188d80e35070002803613038001e0a06d80e15e1800280360001c1c040006940e0e14000062a6038c41e2f0a00d80e15070037c1b64783014000a00d80f3e070000706603c581c000a00d80e000a00c26a460385776000a00d82a0e0005036246
  | 6, 5, 15 => 0x38300014019e180e15070002877603ba81c287480d80e4006000280360385450000e0c980e1507284001b60a83028031189182a0e24050642460a838001401f1180e1507000067260a80134030e09180e5f070002803603898622f0a00d80e1554000281c62780028032089180e15060a0001b6
  | 6, 6, 0 => 0x383850031188180e150700029c960380144031b88182a000a0646e2465983800140189180e1507720000360a8081c000a06980e150705065c76538541c1401f1980e1500050392569b85400140184d80e15070d0283260385514000a06d80e8807000281a603c801c000a06d80fc50700028416
  | 6, 6, 1 => 0x38558e000187180e0e078002990603854001401f2980e15b40002803603b381c000a06982a0e0005016246
  | 7, 0, 0 => 0x385462000a00c6ee070a83b96000a00dd88070703c001401b8541c0c0007828037038541d6c0005006e070a838001401dd9d880707000280310381c2a000a00c3613703ac42a000a00c38e070a80028030e0cdc0e1507000280397b81c2a0e00050072c70385418009685006e00038541c000a0898000706000280320b4dc0e1500050061c7
  | 7, 0, 1 => 0x3ba84c0e0005006e07e68541c000a00dc0e1500050061c84381dba15070a000037038541c000f05036e07750381e000a00dc2a0e00050061c12381dd40e00050062070001c180a0005006c00038441c000a00d800075980028031bb3100e260700028037000549e000a00c48c070a8601c000a00dc0fcc0a838001401b8000e310780028036
  | 7, 0, 2 => 0x1c1e000a00c38c070a80028030e0ddc0e150700028035bb81c1c0c078002803703ac42a0e0a00c46e000380028030e08180e0e078005e1401b81c1c000a00c821a70383818000a00c40e07070005e1401881c0e1507000280389381c2a0e9d000280374781c2a0e00050dce4e038541c000a069f9c070a838001401b81c2a0e00050069c7
  | 7, 0, 3 => 0x1c2a000a07064c070a838001401f1dc0e15070d0001401b8000e1506000281b603be02a0e0005006e1507001d21401891c2a0e24000280312381c2a0e00354063274781c2a000a00c38e46038541c1e0a00dc0e1507000281a11b8000e2600050061c6038981c0c0005006e070a9b41c000a069c0e26070005e1401b8000e150700158036
  | 7, 0, 4 => 0x38541c000a06848e07e78541c000a00dc0e1503030001401b8000e0e0a00c462066201c2a000a00c38e070a83800145d00dc0e1518830001401b9380e15070a00003703854908a0005006e070a83850040000dc0e15188005e1401b81c2a0e00050074d70a8380014018c848e076e838001401905c00070a838009a01b0000eea073a428036
  | 7, 0, 5 => 0x38540014018c86ee070a83800140d881c0e1536838500001b8000ea907000280360001c2a180005034c077c0541c000a06dd1e070a838280311b81dd41500050061c70001c2a000a00c26c00038981c140188d80fd00a838001401b81c2a0074850063770001c2a0e00050b0c070a9200014018ddc00070703c280311b01c2a0e0a00c46377
  | 7, 0, 6 => 0x385418000a00c38e07a98541c000a00de34070a838001401b81c2a0017850061c7038540014018dcfae000001c1c040000d40e1507000280315b8000e150700028086038541c000a06c34e070a8981c000a06dc00070a83850000d301c2a000a00c821c7230541c000f05006e07071215a000a00dc0e15070a0000311b81c2a0e07800281b7
  | 7, 0, 7 => 0x38541c140190446e00038541c000a27188c070703c001401b81dba1507000281b72301c1c000a00c40e00038541c005100d8000707000280322b01c2a0e14000062470001d9c0e0005006c07750541c140188dc0e1507000281a05b9380e0e00050064177c81c1c0f0005006eb10a838001401891c00070a800281b09b3100e150705006237
  | 7, 0, 8 => 0x38541c280000c36e000385428030e08d80e1506001d21401b81c2a3107000280870385418480005006e070a83818140188dc0fd20703c001401b81c1c000a00c82237038541c2f0a00c46fd1038541c000a00dc00070aa74001401b0000eb1078002803603ac42a000a00c6ee0736838001401905c8c0713038001401bd7c0e0e0005006417
  | 7, 0, 9 => 0x38541c000a00ef0e0718b381c000a00dd1e1507000280312381e68150700028037000981c000a00c48c070a80028030e04dc0e4007000280312381c2a0c0005006327000381e000a00c48c150700028031b891c0e1566038001401bb100e154080028037038541c000a00e00e000700028031009180e150700028037db8000e0e00050821a6
  | 7, 0, 10 => 0x4781c2a000a00c6ee00038980014018dd89c070a83800140db81c1c000a00c367870001c1e000a00c6ec00038380014018cd800076e838001420b0000e000a00c6e2067401c2a0e0005034e070a93c1c000a00dc0e0e000500641123d7c0e150700028037e981c2a0e0005006e00038541c000188589c1507030001401b8000e0e0005006cd6
  | 7, 0, 11 => 0x3ad82a0e0a00c46e07070003c1401881c0e153683800140dbba82a0e0005006247200541c000a00c48e4603854001401871c00070aa7c001401b0000e15070f800036038541c140188e36e070700028030d905c0007070a0000320b0000e153400028036038442a0e0005034e070a838001401f19d881507000280312381df4150600028037
  | 7, 0, 12 => 0xa83800140c80c48e070a83baa000a00dc0eea0a80028031bb81c2a3107000281a70005400140187048c1507030001401891c2a0e000bc28031238000e150c000280360a83800140190448ec4038540014018ddc0e26070003c1401b8002a0c000782803603f502a0e0005006e070a83800140d88dc0e0e078003c1401b81d62150600028037
  | 7, 0, 13 => 0x3854002f0a00c6ee07e68981c000a00dc0fd60a838001401b8000e0c000500620603857520e0005006ea7038541c140188dc0e1507120280319381c2ad40005006377038540014019046ee46038541c140188dc0e1507000281b123a8c0e150700028037038541d260005034e070a83800140d495c0e1507284002f01b81c2a0e0005006c67
  | 7, 0, 14 => 0x38541c000a00ef2e00039001c000a00d8001507050062312301c2a0e002b006377038541c000a07034e00038541c280006d80e0e00050061c19b81c2a0e00050079a74781c2a0c0005006e070a83801d70a00dc0e0e0005006205bb81c2a0e00050060b70001c4c0c0005006c00038301e000a00d80e150600028031bb81c2ae50700028037
  | 7, 0, 15 => 0x3ba82a0c0005006e070a838001401949c0e0e0780028030d38000e150a00c463760383800140186840e070ac701c140188dc0e15070025a1401bb100e150600028037038549e000a00c48e070a8003c1401871c0e1518838500001b81f7215070002803703857b20e0005006e070af601c000a00dc0e1507000281a9238000e0e0005006786
  | 7, 1, 0 => 0x385418001785006e00038540014018ad80e15070002803333ba00e1507000280370001c1c000a06c82c070a838500001871c0e1506000280320b81c2a0e0005006db70385400148f00c6ee00038541cb80000d80fcf13038001401b81c2a0e003a4281a70001c1c0a0005006c070a83890000a069c000707000281b3c301c4c0e00050061a7
  | 7, 1, 1 => 0x2301e400e0005006e076e8981c000a00dc0e1506028001401b81c2215070002803703acc2a000a00c6ee0718838001401905c0edd0703c001401b81c2a31070bc28037038541d860005006fda038541c000a00dc0edd07000280310381c2a310780028037230541c000a00c48e070a8383c140188dc0e1500050063769b81c2a0e00050641a7
  | 7, 1, 2 => 0x385400140187034e070a898001401871c0e0e0005006410e381c2aa807000280370001c2a0c0a00c46c00038541c480a0c980e150780028030e381c2a3400050061c70385400140187040e070a83850007480dc0e15070a0900001b9180e1500050063770001c1c005100c40c000a83800140c89180e1597038001401be480e150700028037
  | 7, 1, 3 => 0x38541c280000e0ce0707000280310401c0e159703800140db81c2a0c00050061370001c2a0e0005016c070a83a4c000a00dc001500050063712301c2a0e000500725703854da0e0005038e07070002803103edc000759838001401b01c2a060700028037038541c280480006e07588541c000a069c0e1507003b61401b81c2a0e1400006327
  | 7, 1, 4 => 0x383800140188c40e07368381e000a00dc2a0e00078280312381dba1500050061c7039b41c000a00c40e070a8381e140188dc0e151883800140dbb100e1507000289c7038541c140188c40e00038549e000a00d80e1507000280355381dd40e003a4280372701c4c0e0005006e002705418000a00d89c070703c001401b9380e0e0005006207
  | 7, 1, 5 => 0x383800140190464e07588541c280000dc8c070a830001401b8000e2607000281a6038541c008985006e071303800140188dc00070703c00140d301c2a0e0005034377038541c000a0692ee07131b41c000a00dc000707000281a10301c1c0f0005006237038541c145d00c46e070a83828030d08dc0e1513038280311b81c1c480005006417
  | 7, 1, 6 => 0x2701c2a000a00c38ec4038541c000a069c2a0e00050062489381c4c0e00050062470005418000a00c48c076e8541c140188dc0e0e0780028031238002a0e2e800280360383800140188048e070ad301c280000dc0e1507000281b0e381c2a000f0500637703855b80e0005006e15070003c140186dc00070a838080001b23c0e1507000281a7
  | 7, 1, 7 => 0x2301c2a0e00050b0e0758838001401905d1e070a838500001b81c4c0e00050061b7000542e0e0005006c070a8380014019f5c000713038500001b01e681500050061c7038381e000a00c36e07ee8541c000a00dc00070703c500001b01c2a0e1400006377ee01c2a0e0005006e07750541c000a069c0e0e00050061b1038000e0e1400006206
  | 7, 1, 8 => 0x541c004d00c48c070a83aaa000a00dc2a0e07800280312381c2a0e006e028037038541c0c0005034e000380028030e0cdab4070a838500001b81dca0e0780028037038541c001785034e070a80028030e08dc0e150700028033738541c000a00c4024703854da000a00c38e070a83800e90a06dc0e150712000140db81c2a0e00050821a7
  | 7, 1, 9 => 0x39b5e40e0005006e070a80028031b881e6e070a838001401b8000e150731c000360385418000f05006e070a838001401d6dd88070a838500001b9380e15070500623703be82a0e0005006e150700028030d091c0e1507204001401b8544c0e0005006247038541c000a06c64e150700028031262dc00070a80158031bb0000e1500050381a6
  | 7, 1, 10 => 0x1c2a0e0a06846cdd0a838001401891c0e15070a0000320ba3c0e0e00050064172301c2a0e0a00c64e000385400140194980e15070002803ef381c2a6d0705006237038540014018686ee070a8980014018ddc2a310b838001401b81c1c000a00c82377038541d550005036e070a80028030e091c0eea0a838500001b81c2a0f0005006377
  | 7, 1, 11 => 0x1d640e0005006c000a838001e0a06d80e1507228001401b81c2a0e00040061a7e101c2a0e0005006e07588541c000a06dc0e15070002803c0b801882607000280360001c2a000a00cccc070a80028030d871c00070a8a000030e301c2a0e0a00c47c67038541c0c1400006e070a83850001780dc0e150700028038438000e0e0005006b76
  | 7, 1, 12 => 0x478541c0c0005006e070a830001401881c00070a838500311b01e42150700028037038441c000a00c34e0775038001401905c2a0e24174001401b81ee015070a0000370001c1c280200006c070a838280311891e34070a80028031bb81c2a0e00050069770001c2a311785006c076e8540014018ddd880707000280320b81c2a0e0005007057
  | 7, 1, 13 => 0x4781c2a0e0005036e00038981c000a06d800070005006410e301c2a0c00050061a7038544c0c0005006e0707030001401905c0e0e000bc280320b8000e0e07800281b6038541c000a06c6ee46038541c000a069c9c1507000280312381c2a0c07800280370001c1c000a06c40c070a83800140dc15c00460a8383c1401b01c2a0e0a00c36237
  | 7, 1, 14 => 0x3838180a0005006e07598380014018ddc2a0e0005006231239382a0e00050061b703898620e0005006e070a838280311e69c2a4f07000280312381c2a000a00c385270a9b41c000a00c48e00038541c000a1b980e400a838001401b81c620e07800280370001c2a6d0005038c0718838001401881c0e150700028038eb9180e153400028037
  | 7, 1, 15 => 0x38541c000a06cf0e07750541c000a06dc0e0e00050061c10381c2a000a00c463770001c1c140190446c070a83800140c80dc0e1507000280398381c2a6d000500637703b742a0c0005006e070a8300014018adc0e1507002501401bb100e1507000281b7ef81c2a0e0005006e070a839a8000a00dc001507000281a1231380e150005006377
  | 7, 2, 0 => 0x541c280000c48c0707780001401905c00070a800281b0e30000ef20700028036038541c0c0005036e070a838002f0a06dc0e150705006235ab8000e0e0005007006038541c000a06c82e0003838001401bed80e260700028030e38000e150005034376038381e000a00c38e070a83800140c891c0e15070a0000310b9180e15070a000037
  | 7, 2, 1 => 0x38981c480005006e070a838001401c6dc9c070a830001401b81c2a0e007842803703855980c0005006e070703c90000a00dc0e0e24000280310381c2a3100050061c7038541c000a00e94e00038541c000806980e1500050063712381c2a0e00078281a7038541c281f00006e150700028030d891c0e1507000281c1938541c000a00c48c67
  | 7, 2, 2 => 0x3f881c000a00c82e070a83bc0000a00dc0e15070002803ceb81c2a0e0005006d370001c2a000a00cfac070703c0014018c9c0e150700028031138000e1107000281a603ad82a0e0005006e0707000280319081c0e1500050061b1bb9180e0e00050064170001c2a280000c6ec070a8601c000a069c0e1507000291e01b81c2a0e0005006137
  | 7, 2, 3 => 0x38541c280007806e000385502000a00d80e1507000281b09b8001c000a00c8224603854620e0a00c46ef9038541c000a00dc00070a83000140d301d6615070002803703f744c0e0005006e070a83000140188dc0e1507120001419381fc6150700028037001001c000a00c48c070a9b418000a00dc00070a838281b11b01c4c0e0005006327
  | 7, 2, 4 => 0x38541c000a06840e0758838001401881c2a0e0005006246db8000e0e00050072760001c0014019046ec070af481c000a00dc00070a838120001b01c2be207000280370385418000a00c48e00038541c006a80d94e070a838001401b81c2a0e2e80028037001382a0e0005036c070a80028031be29c0e1507000281b11381f8a150700028037
  | 7, 2, 5 => 0x385418000a00c36e070a85c1c000a00dc00070a830500001b1180e1507000281b70385400e90a00c38e070a8981c000a069c0e152400028030e381c2a0e0a00c3823703ac44c0e0005006e0707000280310779c00070a83800140cb0000e150700007066038541c0f0005034e070a8393a000a00dc0eb10703c001401b9380ea90700028037
  | 7, 2, 6 => 0x385430000a00c34e070703c0014018ddc0edd0a83800140d381c2a0e608a000037038380014018dc40e000a83800140d89180e150700028032c381c2b1c0700028037038541c004d00c48e070a80028031b999c00070aa28001401b0000f20070002803603838001e0a00c82e070a80028030e0c9c00070a839420001b0541d860005006247
  | 7, 2, 7 => 0x38544c0e1400006e8f038981c000a00dc008f0a830001401b01c2a0e34000280372701c2a9d0005006e1518838001401891c0e150703c500001ba3c0e0e07800280370001c1cad0005006c07130380014018ddc0e15070a00003103a3c0e0e0005006207038541ce90a00c46e8f03ac81c000a00dc0e1507120280311b81c2a0e5c0003c037
  | 7, 2, 8 => 0x1c2a000a06c6ec00038541c000800d80e150700028036fb81c2a0e4f80028037038541c14018c846e070a838001401821c0edd0aa7c001401b81c2a0e14000061a7
  | 8, 0, 0 => 0x3854620e0005006e00038541c000a06d8000707000280320b01c2a0e00050061b70001c2a0e1400006c070a838001401891c00070a83800140d301c2a0e000500623703854da0e0005006e4e038541c000a00dc0edd0a838001401b81c2a0e00050061a7038544c0e0005006e070a8381e000a00dc0e150700028031038000e150600028036
  | 8, 0, 1 => 0x1c2a000a00c38c070a83818000a00dc0e15070005e1401b81c2a0e000500641703ba82a0e0005006ec4038541c000a00dd1e070a838001401b8000e2607000280360001c1c0f0005006c070a8380014018ddc000707000280310301d62150700028037038541c000a00c64e070a83800e90a00dc0e1507120001401b81c2a0e00050061c7
  | 8, 0, 2 => 0x1c2a0e00078280370001c2a000a00c6ec000a83800140189188c070a838001401b8000e150705006236
  | 9, 0, 0 => 0xe150700028036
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
  | 0, 0 => 0xffffffe0c3030fe3fe1e0c3030d42a01f800000df2a01f8f0000d5ea1f5628d8afe3fe1e0c3030ff3fe1f9f72759e3c61e0c3030
  | 0, 1 => 0xf42a01ff00000f43f81ff03fc0fe3fe1f9d7275f43f81e0030002a15e0a0c3030f42a01e000000df3f79e0c3030d42a015600d80
  | 0, 2 => 0xfe3fe1e0c3030d42a01e000000ffea01fffc00059335998b2e2cd42a0140000009428014000000ffffe1ffff2757b37f9b9f7e7d
  | 0, 3 => 0x61c39e00000009e3c61e0c3030d5ea1f562800ad42a015600d80d5ea1f40000002a15e0a9d7275d5ea1f5f3cfcffe3fe1ffd7ff5
  | 0, 4 => 0x7b37f9a0c3030ffea01e0c00002a15e0b6ebdba0000001f3cfcf61c39e1f3cfcf2a15e0bffffffd52a195020c080015fe0003fff
  | 0, 5 => 0x943c01e003000f43f81f803e00fe3fe1e0c3030ffea7fe0c00300bc07e1ffcfff20d5fe070ffffdf2a01e0c0000df3f79f8f3e3c
  | 0, 6 => 0xbc07e00fc03f4bd67eb6ebdbaffffe1e0c3030de3e61f6c3db0d42a0156000009428014000000fe3fe1ffc3ff0dd2a01f8b0000
  | 0, 7 => 0xd5ea015f3c000d43f01f803e00d52a195620d88df2a01f8f000020c0861f3cfcfd43f01fe03f80f42a7fff0003fd52a015020000
  | 0, 8 => 0x20d5fe0003030ffffffe0c30300bd5fe00fffffdf2a79f8f003c2bd5fea9ff27fdf3f79f0e3c38d5ea015628000ffea01fffcfcf
  | 0, 9 => 0xf43f81ff3ffcffffffff6ebdbad5ea1f5020c08d42a015000000d42a014000000d53f19f823e082ad5e6afdf3f7dffe7ff6ebdba
  | 0, 10 => 0xdf3f61f8f32345bf37f80c2030be3de1e0c3030d42a015600d8051e21f1028c0a2bd5fea9ff27fdf2a01f8f0e0c01c01e1f3cfcf
  | 0, 11 => 0xffffe1ffff0300bc07e1fc0ff0dffe7fe0c3030dd2a01d8b0000d42a014000000dd2a01d8b00009e3c61fffffffd5ea1f4000000
  | 0, 12 => 0xd5ea1f5628d8a01c01e002800afe2a01e0c000001c01e0028d8add2a01f8b0000b429814914245df2a01fffcfcfde3e61e0c3030
  | 0, 13 => 0x1c01e1f3cfcfd5ea1f5600d80f5ff9fff2bfcaff3ff9e0c3030d42a015f00fc0d5ea015f3cfcfd5ffe1562b275f43f81e003000
  | 0, 14 => 0xd5ea015628d80f43f81e903240fe2a01ffd4000dfea7ff8fc03f2a15fea0c3030d52a195020c086a03e01fc0ff02a15e0a9c3270
  | 0, 15 => 0xd5ea1f4914245dfff7fe0c30300bc07e00c0030ff2a01f9f4000d52a194000000ffea01e0c0fcfd5ea1f5020000d5ea014000000
  | 1, 0 => 0x95fc1fe03f00fdf3f79f8c3e30fe3fe1e9d7275f42a01ff3cfcf7b37f9b8f3e3c9e299fe0c0fcff43f81ff03000df2a01fffc000
  | 1, 1 => 0xffffffffc3ff021d59ea92b24adfea01f8fc0000bd5fe00c3030d43f01e003000d43e01f603d8000c01e0608d8afe3fe1ffd7275
  | 1, 2 => 0x201580a903240d42a015f3cfcfffffe1e0c30302015800703fc0f43f81f803000de2a6156d4db5dd2a01d8b0000f43f81e03f00f
  | 1, 3 => 0xf42a01ff00d80d5ea1f563cd8ff43f81f603d80d5ea1f5628000d52a0140000005933599fbefef2bd5fea0c3030d42a01fe00d80
  | 1, 4 => 0xfffffffffffffd5ea1f5f28fcad42a015000c00d42a014000000ffffffe0c30305937ff98b3fffdd3f59f8b3e2cffea7ffffc030
  | 1, 5 => 0xdf3f79ffffffff42a01ff00000dfea01f6e80005bf37f98fee3f7933d999b6e6dd5ea015628000ffea01f6e8000f43f81ff03fc0
  | 1, 6 => 0x15fe0003030ffeb9ffffcfcf61c2001f3c000f43fe1ff03ff0ffea7ffffc03fffea01ffc0000ffff81fffffc0dfff7ff8ffe3f
  | 1, 7 => 0x7b2201b9f4000d43f01f803e000bc01e00fc00a0000000000d8020008007001c0f5eb9f5f3cfcf7bf7ffb9ffe7fdf3f79f8f3e3c
  | 1, 8 => 0xdf3b59f8f2e2c0000001f00fc00bc07e00c0030ffffffffff0300bd5fe1ffffffffea1ffffc00fdfff7ffefbfbefe3fe1ffc3ff0
  | 1, 9 => 0xd5ea1f5f3cfcffe2a01ffc00002a15fea9d7ffff5ff9ff62bd8a5933599ebafaeffffe1e9d7275001580000300020c0860000000
  | 1, 10 => 0xffff81ffff2400bd5fe00ff27fdd3b59d8b2e2c9ffc7fe0ff03f0a006000c003059f35f98bae2e2bc1fe09fc27f22c0a6074c1d3
  | 1, 11 => 0x15e00003275fffe61ffff030ffea1ffffcd8afe3fe1ffc3ff0000000000000059335f98b2faef42a01f6000005033019f02fc0
  | 1, 12 => 0xf43e01ff03d8000001e1628d8af5ea1fff28d8a0000001628d8af43f81ff03fc0f42a01ff00fc0f42a01e000000f43f81ff03fcf
  | 1, 13 => 0xd5ea1f5628d8afe3f81ffd7fc0fe3fe1fffffff59337f98b2e3fd43e01e003000fffe61ffff0309e2801e0c0000ffffffe9d7275
  | 1, 14 => 0x5937ff808303059377998b3e3cf42b815f00fc05122191628d8affea7fe0fc03ff5ea01ff280005933599fbee2cdfea01e0c0000
  | 1, 15 => 0xd5ea015628d8afe2a01e0c00002bd5febffffffdfea7f56fc03f0015800003fc0ffff81ffff000ffffffffc3030ffea1ffffc000
  | 2, 0 => 0xfe2a01e0c000020c086070c1c394280140000005037819803fc0703781b903e4000159e0003fca201580a903fc000001e0000d8a
  | 2, 1 => 0xffea01fffcfc00bc07e09fc27ff43f81ff17fc5d43b01d802e005937ff98b3e3c0015fe0003dba22c4a6274d1d39428014000000
  | 2, 2 => 0x5933599fb2fecffea1ffffc00adf3f59f8f3e2c7937d9b9b3e6c9e3c61e0c30300000001628d8a5bf37f98f2e3c5bf37f9ffefff
  | 2, 3 => 0xdd3f59f8b3e2cdfea7f56fcdbf0a006000d4035f5ff9fff3ffcf6003801f00fc0ffffffe0ff03f2a15e0bffffff5937d998b3fec
  | 2, 4 => 0x15fe1f3ffffbe3de1e9d72750a1460a0c30302a0000a9d400001c01e000000059f35f98bee2fffffe1ffffff0ffea01e0c0000
  | 2, 5 => 0x914245f5ff9fff03fc0943c01e00300061c39e1f3cfcff42a01ff3c000ffea61fffc030dd3b59d8b2e2c943c01e003000
  | 2, 6 => 0xfffffff6c3db0df3f79f8f3030ffffffe0eb03affea01fffcd80f43f81ff2bfca5922019fbc000d52a195020c086bd7febffffff
  | 2, 7 => 0x59335998bee2fffea87fffc1c3f43f81ff03240f42a01f600d80dfea1ffef8d8adffe7ff6ebdbaffffe1fffffffd42a015600000
  | 2, 8 => 0x147e0003dbaffea01f6c00007b3359b9f6e2c59335998b2e2cdf3f79f8f3e3cd5ea1f5628000ffea01fffc000ffea7ffffcfff
  | 2, 9 => 0xd43e01f603d800bc07e00fcfff000000003c00fff3ff9fff3ffcdd3f59f8b3e2c00007e000003fd5ea1f402800af42b81ff00fc0
  | 2, 10 => 0xffffffe0c30300bc07e1ffcfffdffe7fe0c3030d42a015628d8afffe61e0c30302a15e0a9d7fffd43e01e003000ffea01fffcd8a
  | 2, 11 => 0xfffffff6eb030d5ea1f40000000015780003e3cf43f81ff3ffc00000001f3cfcffffffff8f3e3cdf2a19f8f0c080bc07e00fc030
  | 2, 12 => 0x2a15e0a0c3030d5ea1f5628fcff43f81ff03d80f43f81e0030005b337998f2e3cd42a01f600d80d5ea1f5628d80ffffffffff27f
  | 2, 13 => 0xf43f81ff03000ffffffe0ff03f7b37f9bffffffd5fe1ff62bd8adfea0156fc0000015e00003ff05be20198fc000f43f81ff03fc0
  | 2, 14 => 0xfffffff8f3030d5ea015628d80ffea01fffc245d42a01f60000051221f1020d8af43f81ff17fc5d5ea1f563cd8fffff79ffffe3c
  | 2, 15 => 0xd42a0140000002bd5fea9fffffdfea01fef8000d42a015600000f5ea01f628000ffea01fffc00f01c01e003c00f00019e0000fcf
  | 3, 0 => 0x5b3779b8f3e3c9e3c61fffffff59335999b6e6d5bf35998fee2c59335998b2fef0bc07e00e803a0000000000fcff43f81f603d80
  | 3, 1 => 0xffea61fffc035d5ea1f5600d80dd3b59c0820200015fe0003ff00000001f3c0000bc00000fc000ffea01f8f0000d5ea1f5f3cd8a
  | 3, 2 => 0xffea01e9d4000ffea01fffcfcfd5ea014000000f42a01e0000005933599fbefefffffffe0c3030fe3fe1ffc3ff0d5ea1f5600000
  | 3, 3 => 0xf5ea015f3c0005933df98b2fef6bc3fe1ffcffff5ea01ff00000ffffffe9d727541c21e1628d8affea01fffc000df3f01f8f3e00
  | 3, 4 => 0xd5ea1f40000002a15febffffffffeb81fffc2450015fe00030302bc0fe07fc1ff01c01e1628d8aff3ff9f9f7e7ddf3b59f8f2e2c
  | 3, 5 => 0xde2a01f6c0000ffea01e0fc00000001e00000000015801f03fc02a15e0a9ff27f5937f998b3e7df5ff9fe003000df3f79f8f3e3c
  | 3, 6 => 0x20c086070c1c300c0060608182dfea01e0c00005b337998f6e3d2a15e0a9c3270f43f81ff3ffcfff3f81fff3fc0df3f79f8f3e3c
  | 3, 7 => 0xfffe7fe0c3030dd3b59d8b2e2cf43f81e003000d5ea015600000f43f81f6030002001801f3cfcfffff81e0c30009e3c61e0c3030
  | 3, 8 => 0x200180091424561c39e0000000ffea1fe0c00000000001f00fc0f43fe1ff03ff5ffffffffebffaf5ea01ff3c000ff2a01fff0000
  | 3, 9 => 0xffff81ffc3fc0fffffff6ebdbafffe61e0c3030fffe01ffff000f43e01ff030000bc07e00e803a2a15e0a9d7030dd3f59e083020
  | 3, 10 => 0x9e3c01e0c3000ffff9ffffffcadfea1ff6e8d8affea01fffc000ffffffffffff0fe3e61ffc3030ffffffe0c3030fffe7fffffdba
  | 3, 11 => 0xffffffffff0300014600003030ffea1ff6e8d8affffffffc3ff09e2801e0c0000ffffffffffdbafe3f81ffc3fc0ffffffffebffa
  | 3, 12 => 0xfffe61ffff030f5ff81ff2bfc09e3c61e0c3030dffe61f6eb030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffe0400900fffffffffffff000001fb000001f4001fbfc000ffffff5628d8ae0bf9404009001f4001fbff2751f7c6bfbff6ff
  | 0, 1 => 0xe08001ff00000e0bf95ff03fc0000001fbd7275e0bf9404009000000000000000e0800004000001f7f7a0000800ffffff5628d8a
  | 0, 2 => 0xfffffe04009000000000000000ffc001fffc00019335998b2e2ce0bf9404009001f7c6bfbff6ffffc001ffff275193359b9f7e7d
  | 0, 3 => 0xe08395fffffff1f7c6a0000000ffc06b562800ae0bf955600d80fffffe0400900000000a9d7275fffffffffffffe0bf95ffd7ff5
  | 0, 4 => 0x1933580000800ffc0000400000000001522848a000001fbff6ffe083940400900000001fbff6ff1f7f7b5228c8a003ffe0003fff
  | 0, 5 => 0x3c01fb036c0e0bf95ff03fc0e0bf940400900ffc06a04000001f406bfbff6ffe0bffe0403fff1f400000000001f7f7bfbffeff
  | 0, 6 => 0x1f406a00fc03fe08394add7b75ffc0000400000fffffffffffffe0800156000001f7c6b522848afffffffffffff190001fbb0000
  | 0, 7 => 0xffc001fffc000003f11fb03ec0ffffff5628d8a1f400198b0000e08085ffff7ffe0bf95ff03fc0e0806bff0003f1f40015228000
  | 0, 8 => 0xe0bffe0400900fffffffffffff1f7ffe00fffff1f406bfbfc03f000000a9d72751f7f7b5228c8affc0015628000ffc001ffff6ff
  | 0, 9 => 0xe0bf95fffffffffffff5628d8affffff5628d8a0000015200000ffffff5628d8a1f7f7bfb2becae08084add7375fffffffffffff
  | 0, 10 => 0x1f4001fbff2751f737a00008001f7c6bfbff6ffffffff5600d801f737b1028c0a1f406aa9ff27f1f4001fbff6ff1f406bfbff6ff
  | 0, 11 => 0xffc001fffc0001f406bfb036c0fffffe04009001f4001dab8000fffffe0400900190001dab00001f7c6a0000000ffffff5628d8a
  | 0, 12 => 0xfffffffffffff1f406a002800ae0800004000001f7ffe0028d8a19000198b00001f7c6b522848a1f4001fbff6fffffffe0400900
  | 0, 13 => 0x1fbff6ffffffff5600d80ffffffff2bfcafffffe0400900e0bf95ff03fc0ffc001ffff6ffffc001562b275e0bf95ff03fc0
  | 0, 14 => 0xffffff5628d8ae0bf94ad03b40e08001ffd40001f406bfbfc03f003ffe00009001f7f7b1020c08ffc3fe04fc93f000000a903240
  | 0, 15 => 0xfffffeadd7b75fffffe04009001f406a00000001f4001fbfc0001f7f7a0000800ffc00004036ffffffff5628900ffc0000400000
  | 1, 0 => 0x3c01fb036c01f7f7bfb03ec0e0bf94add7b75e08001ffff6ff19335998b2e2c1f4395fbfc900e0bf95ff009001f4001fbfc000
  | 1, 1 => 0xffffffff03fc01f406aa92b24a1f4001fbfc0001f7ffe0000900003f100000800e0bf95ff03fc0e0bffe0400d8ae08001ffd7275
  | 1, 2 => 0xa903240e0bf95ffffffffffffe0400900e0bf940403fc0e0bf95ff00900e0bf9556d4db51f400198b0000e0bf9404fc93f
  | 1, 3 => 0xe0bf95ff00d80ffffff56fcdbfe0bf955600d80ffffff56289001f40000000000193359fbffeff1f406a0000000e0bf95ff00d80
  | 1, 4 => 0xfffffe0400900ffffffff2bfca003f115200c80e080000400000ffffff5628d8a193fff98b3fff193f59fbb3eecffc06bfffc000
  | 1, 5 => 0x1f7f7bfbffeffe0bf95ff00900ffc001fffc0001f737b98fee3f19335998b2e2cfffc6b562848affc0015628000ffffffff2bfca
  | 1, 6 => 0x3ffe0000900ffc395fffc900e080000400000e0bfffff03fffffc06bfffc03fffc001ff00000ffff95fffffc01f7f7bfbffeff
  | 1, 7 => 0x190001b9f4000003f119802e001f406a00fc00a003f940000d80e080840400100ffffff5628d8a1f737bb9ffe7f1f7f7b98b2e2c
  | 1, 8 => 0x1f7359fbfee2c000001fb036c01f406a00fc03ffffffffffc9001f7ffffbfffffffc001fffc000fffffffffffffe0bf95ffd7ff5
  | 1, 9 => 0xffffff5628d8affc001fffc000003ffea9d7fffffffff5628d8a193359dabaeaeffc000add7275003f940000900e080840400100
  | 1, 10 => 0xffc001ffff2401f406a00ff27f1f7f7bdabaeae1f7c6bfbff6ff1f406a00fc03f1f737b98bae2e1f406a00fc03fe6c0a6044c113
  | 1, 11 => 0x3275ffc001ffff275fffffffffcd8affffffff03fc0000001fbff6ff193fff98b2faee080015600000003311fb03ec0
  | 1, 12 => 0xe0bf95ff03fc0003fff5228d8affffffff28d8a000001fbff6ffe0bf940400900e08001ff036c0e08001ff00000e0bf95ff03fff
  | 1, 13 => 0xfffffe0400900e0bf95ffd7fc0e0bf95fffffff19337b98b2e3fe0bf940400900fffc6bffff6ff1f4001fbfc000fffffeadd7b75
  | 1, 14 => 0x193ffe0000900193f7b98b3effe0bf955600d801933595228c8affc06a04fc03fffc001ff28000193359fbfee2cffc0000400000
  | 1, 15 => 0xffc001562848affc001fffc0001f406bfbff6ffffc06b56fc03f003f940003fc0ffff95fffc900ffffffff00900fffffffffc900
  | 2, 0 => 0xffc0000400000e0808404001001f7c6a0000000003f959803fc0003311b903e40003ffe0003fca003f94a903fc0003ffe0000d8a
  | 2, 1 => 0xffc001ffff6c01f406aa9ff27fe0bf95ffd7ff5003f11da02e80193fff98b2f2c003ffe0000d8ae080842545151003c015200480
  | 2, 2 => 0x193359fbb3eecffc06bfffc00a1f7f59fbffeec193359b9b3e6c1f7c6b522848a000001522848a1f737b98b2e2c1f737bfbffeff
  | 2, 3 => 0x1f7f7bfbbbeeeffffff56fcdbf00000000d4035e0bf95ff03fc0e083940400900fffffe04fc93f000000a9d7275193fdd98b3fec
  | 2, 4 => 0x3ffffbfffff1f7c6bfbff6ff000000a9d7275000000a9d40001f406a000000019335998b2e2cfffffffffffffffc001fffc000
  | 2, 5 => 0xa9d7275ffffffff03fc0003c000000000e08395fffffffe08001fffc000ffc06bfffc03f193f59dab2eac1f7c6bfb2b6ca
  | 2, 6 => 0xffffff5600d801f7f7bfbfc800fffffe042890affff95fffcd80e0bf95ff2bfca190001fbfc000193f595220c88e08394add7b75
  | 2, 7 => 0x19335998fee3fffc085fffc100e08001ff03240e0bf955600d80fffffffffcd8affffff5628d8affc001ffff6ffe0bf955600900
  | 2, 8 => 0x3ffe0003fffffc0015600000193359b9f6e2c193359fbffeff1f7f7bfbb3eecffffff5628d8affc001ffff6ffffc06bffff6ff
  | 2, 9 => 0xe0bf955600d801f406a00ff6ff00000000fc03ffffffffffffff193f5998b2e2c00006a000003ffffffe042890ae08395ff00900
  | 2, 10 => 0xfffffe04009001f406a00fc03ffffffffffffffe0bf955628d8afffc6a0400000000000a9d76ffe0bf95ff03fc0ffc001fffc48a
  | 2, 11 => 0xffffff5628900ffffff5628900003f7a0003effe0bf95fffffc00000000000000fffffffffffff1f7f7bfbfcc8a1f406a00fc000
  | 2, 12 => 0xa9d7275ffffff562bfffe0bf95ff00d80e0bf95ff009001f737b98fee3fe0bf95ff00d80ffffff5628d80ffc06bffff27f
  | 2, 13 => 0xe0bf95ff03fc0fffffe0400900193359fbffeffffffffff2bfcaffc00156fc000003ffe0003fff1f400198fc000e0bf95fffffff
  | 2, 14 => 0xfffffffffc900ffff955628d80ffc001ffff275e08001ff00000193fff1020d8ae0bf95ff03fc0ffffff5628d8affff7bffffeff
  | 2, 15 => 0xe0bf955600d801f7ffea9fffffffc001fffc000ffc0015628000ffc0015628000ffc001fffc03f00000000000000003940000900
  | 3, 0 => 0x193359b9f7e7d1f7c6bfbff6ff193359b9f7e7d1f735998fee2c19335998b3eff1f406a00fc03f00000000036ffe0bf95ff03fc0
  | 3, 1 => 0xffc001fffc035ffffff5628d8a1f7f7a0000800003ffe0003fc0000001fbfc0001f400000fc000ffc001fffc000fffffffffcd8a
  | 3, 2 => 0xffc000add4000ffc001fffc000ffc0015628000e0bf94040090019335998b2e2cffffffff03fc0e0bf95ff03fc0ffffff5600900
  | 3, 3 => 0xffc00156280001933dd98b2f2cffc3fe04fc93fffc001ff00000fffffe0400900e083940400900ffc00004000001f7f11fbffec0
  | 3, 4 => 0xffffff5600d80003ffffbfffffffc001fffc000003ffe0003fffffc0ee04fc13f1f406b522848a1f7f7bfbffeff1f7f7bfbfeeae
  | 3, 5 => 0xffc001fffc000ffc00004fc000003ffe0000900003f95fb03fc0000000a9ff27f19335998b3e7dfffffe04009001f7f7bfbfee2c
  | 3, 6 => 0xe08084674d1d3e080840400100ffc001fffc00019335998f6e3d000000a9d7275e0bf95ff03fc0ffff95fffffc01f7f7bdabaeae
  | 3, 7 => 0xfffffe04009001f7f7b98b2e2ce0bf955600d80ffc0015600000e0bf955600900000001fbff6ffffff9404009001f7c6bfb036c0
  | 3, 8 => 0xe083940400900fffffe0400900000001fbff6ffe0bf95ff03ff5ffffffff2bfcae08001ff00000ffc001fffc000
  | 3, 9 => 0xffff95ff03fc0ffffffffffffffffc6bffff6fffffc01ffff6c0e0bc01ff036c01f406a002800a000000a9d4000193f580000800
  | 3, 10 => 0x1f7c01fbff6c0fffffffffffcafffffffffcd8afffc6bfffc48afffffffffffc0fffc6bffff6fffffffffffc900fffffffffffff
  | 3, 11 => 0xfffffffffffff003c6a00036ffffffff5628d8afffffffffffff1f7c6bfbfc48afffffffffcd8affff95fffffc0fffffffffffff
  | 3, 12 => 0xfffc6bfffc000ffff95ff2bfc01f7c6bfbfc000fffc6bffff6ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 484 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 484 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 484 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 484 then wireAt i else 0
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
  | 5 => 100
  | 6 => 1169
  | 7 => 478
  | 8 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb27c3758b05c58bbb014c33ca94ec9c2a8a63798a858d427a532e9029fc3923e9d9425819a7716959a6410df97b87a9e9665aebd95f3191194988cc090731ca88e809579849151d8848e37dd82065f827936ef1e76a547897255d4f371dbdb9e6ffa31996a75cfc968eac1cc671a3df06670f028643695336337652f616e05ac5bec86c153be93e9525e14b0503277bc4aa9f08e499d72894931ca394594facc3c24cce43bdbed623768dab0362fb51e35ea67dd3310a7bd2f6322e32ef0ed3b2d5fea742b3c8caf271fc42226235859252c5ed223d65da3232860a01b3adf571a05250419b20eb11827a3e016cb6fad11f9901e0e670ced0888831800b1ff7a
  | 5, 1 => 0xfe325af0fdebe546fa6b51b9f9ea54d4f8980d15f5d966a1f3dc4869ee73be23ed91669bed79f1dfe9e8dc0fe7b2dcc6e28ed958e129a58de0f98ed6dfce9d91de879263dbfc25b8d96fe4d4d1a50474d1994692cfdc7d19ceac0446c770b316c60c8152c3454d88c2c71f7bc0653bdcbe907fbebdb34acbbcefdbcbbcb8e321bbb16d36b3f0c1e3b2bfa26ab297b713
  | 6, 0 => 0xf856abc0f32ce300db0d3410d8bd0660d6051fc0d3112a60cb5ec770c7aa9730c76b2fc0c31198a0c2c2fd70c01601d0bedfa2d0bc672780bc43d2d0b8161930af183d90ad15a180acea3790a8231890a5bbb060a567b650a533d6909e1a8c7095cee99090ca4c608c0717608a3f8f4080a58d507d672280784074c077e2f71076e93fe0742adb1071ebcc606c2e631068b2e44064fd54806016a7005bfaddb0559819905274312047724df040900e903a7ac7f032a47f50263182d0253d81a0253055d023fab94023ab05c0223cde40208f23601d2e162012ab45b0115eb390103b3be00eeda3600e61c0500deecc100b4d15a00aaa5e400714b73000f7f4d
  | 6, 1 => 0x1c8cb0231c47a89d1c3b56db1bfede061bfc0c921b27fe051b10ad781b086a1c1af631ab1ac720e31a5cf2ff1a55c2c41a498a211a3d0b5f1a2ed1c51a1a5a4b19cf54c619b9c8681923c09e1918886318e348b818917f9418759594185f23ae17e6713517b1544817a585c41788ef5017744cf81746a36f171ffdd416d0b63916a36f17165bdebe16218a9015eebda815b5cecc159b67df154a768515258b781487069a143683af140bbe5a13c785a413bbcf4f138fa7f913694977133bd5341317d7c612baa500123e6d5d1216d5b712150333119abe88114b9c0610ef39b0108dfb001066afe41049dbe510246076100b86a010009c120f9371700f8af741
  | 6, 2 => 0x2b42fd002b096d5b2ae868082ad82ba32ad2ef212ab93db62a6115a22a0b41e229c9f845298caa25295232c628f8263928ebeb2e28e272592896b5cb28746df9282b988a280afc1227bb0944273890aa2709515426aab89b26a8db9a268aa00e2675e9362652e82125f88e7225ccaadc258767b8257759a024e1345f245a70372454892323ff912623d65da323868f512363ffac235f29b122e4e37422b457a222a0be4d224d0eb5223769d3222ad20a221ab0f52207657121ff226521e938f6217ea9052127453220d3d932202813f6201d67d41f601c511f4a28031f0363ba1ed2190f1ec9a2f71ebf29ce1da1be511d2df3421d015e9d1cf2d6481cc095d7
  | 6, 3 => 0x39d4ef2839ca404739c1856939afb9bd38cc097538beaacf38937973384c197a3837a20037fd374c378eaa333774553636d76dc93699b74536948cac365e5973365e441a3623c11f360cf40735ef79a035972cfb3501c60834fa509a34eea3f034e233a834d33b5134abc1a9348dc176344e166f342cb504342a77dd340c055d33f643f9338f3f813385f826337a65f933390d3032c2659c31dcbd1030b6f38d30a8f4e73061c7e8305bb51230341d6c2fcfd9b52fca82e22f89bd162f3c153e2f1fdeb42f06942a2f00e6712e6898832e41a82b2d3917e72d1319052ca9ab712c7da6542c6cd9f82c5df4cb2bb595f62bac739c2ba9181b2b7d99b12b7ac291
  | 6, 4 => 0x4a33b8c74a16118b4926b510488f6303486bdc17483c27d64836fd40482f8177481a90654782c321471c669146f8474e46ec2d8346dce092461c0ba245f7656045f4d53a45b7170f4557a4644555d85f452e8d434526af724516d08944ec3dd5444fe87743d6f19a43a28a5543a139384390f0a9436b5e05434e492e4324c1c342d567a84242c998421efd33420e1d6241eeb6c74181476140fb2d0a40dfa8be40d19f5740c8ed444098909f3f313b653f2d264d3e51fe3b3e075cca3ddbc1213dd349113d9899863d3209773d232ade3cf58d303ca896f23c8a4bc33c0310b83bd0fff03bc9a6543b4c833e3b1ea6523a9a71703a36cad53a24acdc39dddae2
  | 6, 5 => 0x56d4092956ca6732568ab0bf564dc450563aaf185536eee054c97fe554b718e254b65dcd5494c65c54869aee544108d4542a3bbc5428bcff540cc15554054b13534069a652ff7b5d52a90c1a528a1f7952552df25252c8a252138bae517c944b5152f44d5152275e512cff1f50c6bb655069a20a5055928a5054a73150042a014fb993734f4893dc4f2fdf824efc5add4ec6e29e4e6058c64e226b744e0538e94df67c844ded216a4de7ca974de065c24dcf06ac4da559464d70c12d4d59deb54d595cf34d0123ee4ce289ae4c70991f4c4fcddd4c4ad1124be9badf4be7db334be0b6b54ba75c444b4b00684b3060ba4b0b2c6f4aaf9a9a4a8192c14a3f79d0
  | 6, 6 => 0x6539ae466529ac53651f5e416509753864c85784648839d56459d16f64519a7564515ee4644e15dc6383c832636543b56309858a62b2a5c462acb986629b936b627b8a1462560ea56206c70a61ea19b361c51f9f6175c9e8617188d060956ca7605b9c49604db8a75fc4a3aa5f36a60d5efeee205efcf0735eb0206a5e74b1945e4de8975e336db75df820a75dcecf725d5e932a5d4a6e025d3c4b585d0b00ad5c7050cf5c24a47f5b9160315b3dc6955b15954e5b143d1b5adf3b8c5adc811e5ad6d8095ab36b705a80903b5a746a2f5a4742b4594a43c8590008815893c352588e546458814a3c587ee9ca5873d0ef585b335057856266572f7d5b56fa4dfe
  | 6, 7 => 0x7260638c7244ecfb71ebd12e71c71b6c71a2858c715db15b715da114712e9f4370674ce46f35a1f76f2484776ed9c95b6e949cb06e90e5866e8e9c7b6e6d050a6dee3cc76d831f866d56c3306d34d8126d19a2926d175cc66cd020406c7da07b6c7a8fc96c5d56036c4bfad26c3b45806bb174bc6b932fef6b8e08e26b77266a6b73a6846b5c6a0b6b48d6c06b4274146a88c30f6a7754776a258d336a2477dd69fdfe6a69e1ffb969d3096169c4a3f969b6814f69904ec96962f98c68b23368689eda7668571ce06844298068424358680b93866801bcbf67e24a426785dc5d67321d636724d2cc672300f566a49a6f6624a083659af7a6657f9af2657ed0ec
  | 6, 8 => 0x80db865f807da9b38073565a804f1181802ec92080240ebf7fdfd4d37fba2eff7f6ac6167f0a86f57ea096327e81cf3f7e78e3fe7e6b005c7d937e807d8a11e37d71eebb7d64dcd67d3ab3ae7d0405357cd2ba8a7c6b304c7bfa4f2d7bdf05b87a484a187a1a3cad7a05332c799ea954796125a879578df07953bfa778fc834178fafe3178c7c25e78c630c97891b1e477a2eac9779d450777488a4276eb3c5676e6da9276a597737692210f768f258d768501187670899e7603a2dd75d13e9275cd0a457538af80751795b374d370f674cc00e574af16b77499a92574867f45745c803973862d0f73659edc73410ce373241c627319db9a72d0b2db727bbfa9
  | 6, 9 => 0x9107394f905cc043904c734c9003d8178f7e12498f658bee8f653fac8f4be6f88f114e3f8f04a80d8e5c568d8e34bee78dd9f27b8dc7fc798d7585e48d6263cc8d52e9ac8c4db5618c4249a68c27700a8c2609088c20b2358be73fa38ba0673b8b9244918b521fc78b3625788b34a47b8b01a6878a7a9db88a4d57eb8a26d9968a19fd6189e3814089befd4b89a9b9968990c85b897e3b2c897085be89694858890959e288620e1088593baf88139041880be35d87f05116875f9cae8757e4f0872bfec98729b18286ec8ca985753428854f651884e5ca8e839ce2a7838ebffd836e2af58341e6cc8333481d82771924820d7e9a819681e58129060280e82dd5
  | 6, 10 => 0xa1426d28a10322dfa08e5041a02ac64f9fd7f9b39fb893189f81e8dc9f50a06e9f4d72d69ed240d29e92c9959e2ad6eb9de386719dcb64409d35d8119c86972a9c4db9bc9c33cacc9c2e079b9c13c9f99bc89b659b8355a09b37534e9aa1f40b9a5d8c1d99fc4d6d99d5025199b813819987438b9984d0dd9983b6e3992c8d55992a2509991f47cd985f075a98189a7f97bbf109971dec0497082ca196eeacae964cbaf59638437b96318c1595e5d8ea95c0327e951c56ce9508b3e0948c8109943fcb9193fc6a9c93ed9d7093c0431a936d0e1192ca3ece92c61ebb929e6f779279f0729263235a9245a8f392378418920ca6d891813d5e915e5498913862fb
  | 6, 11 => 0xaf3e270eaf0110c7aec62742ae9b5486ae7a07f8ae10b5dead70f268ad088638acb85538ac1067a1abedc2e5abe86c12abd72b8dab9e8382ab59fe6eab55f6c4ab528a30ab4f9e0faab68819aa939139aa6cb6deaa34fef1a9c6f080a9b00e08a9a37453a9697e88a9618684a9310235a89a1b07a87daad0a85cec60a836e608a8251c4ca800c8f5a7fd8b97a7ebf9c1a750f76aa73aa27aa727568ba726a197a6d7c214a6c4227aa6768364a64f3848a60ce8daa5e97c41a56d3073a52f2a43a45d7abba44b272ea37295e4a35679daa3425cd6a3235a76a3151070a3031243a298a4bda292d4c7a1d0719da1bb9815a183d521a172db3aa16b1589a1508fd2
  | 6, 12 => 0xbce92dbfbce8b866bcb1cb9cbca3e7fabc5e719abb8c8f42bb4b0f7dbab63f52baabb943baa417eaba5fe039ba2545fab9720104b906c6e1b903bce1b8f80f83b8af2b88b87316acb84f911cb7ddf35eb796d1c0b7715651b76bc0acb7356adfb6fcec5eb6e0674bb6ca9982b635e234b617fddeb5e44f4fb5bed3e0b5b00b34b53b33b9b52de4dab4be85ccb4990a5db4311fd4b4081b57b3507d51b3136853b2f45017b2a42e88b2a179deb296357eb241aa4fb22add37b20d62d0b20ae525b2050838b1e7666ab1a7c4f6b18a55c6b173c85db160e5e2b1001cd8b05fbd24b0521ca2b03b1c5fb0142d29afe43ba3afd73875af9698f9af58ea2faf4f6175
  | 6, 13 => 0xc962ee5dc8d94f75c8d25efbc8bad58ec8b38556c889fe93c85246a6c82afb8ac7fe9fe5c7c54574c7c050a8c79d9448c786c63dc7305ffec7085c8cc7084d04c6efaa1ec6e0c4e6c6a7b63bc69f7bf1c62938b4c5867703c57f7335c572457ac4ee4fa5c43fcc23c430c904c42a308fc406c3f6c3f47b9ec3884cb6c3409628c33a4fc1c30a16b3c29233d5c28d49b2c255bf95c22a412bc1d5ca45c19cda02c167802fc139cb42c10a2705c0eb8503c0c5fa01c0b7e95cc0b000c2c02776f6c002df19bff9e191bfe52788bfdf6e4bbfa11cd6bf9892a8bec45462beac3df8be7f3e2fbe7b7a98be5cf65dbe4dee63be06c3acbd87d73dbd012001bcfd91ee
  | 6, 14 => 0xd6fd24bcd692535fd66c3649d643563dd63d67c5d636b048d5f4d8a7d59bfc3bd58e9e06d50d790ad4860dc2d43a869fd3f91a1cd3dc1b95d3ce8f10d3ca8f6fd3c329acd39d16ebd318372ed2e04dfdd2d38b51d2b65212d2303464d228ce82d1ea947ad1cb4dccd1adc1ced148d45ad11892ced0dcd409d0c4caf7cfa6467bcf973c36cf6327a7cf5e52d6cf2e618acee4497acedfcf20ce7d04d9ce766a17cd84ce96ccb9c96cccb89c3bcc7d1510cc43ba15cc1e3ea6cbbfa518cb8d4fa0cb8bd14acb7a0fdfcb64d9f1cb1a440dcab8acd7cab2707aca89ae5eca7e41f6c9ff4b44c9d94ed9c98eaa5dc98b0765c9804007c97b04edc977c7e5c96d8c19
  | 6, 15 => 0xe566ea6fe55f8935e54da7b3e50d3a86e4af6b02e499c8e4e4947211e46df717e458c67ce406046de3a1f31de3500693e33b2d0be2dda865e1dd0834e1abb9bde19d8422e142fc6ee13bf9e1e077ba9fe05b0171e052679fdf897770df737701df4a8428df43e0fbdf166a4cdef653ebde73f7d5de63adedde3a34dcde24b03ade026f3ddddb2421dd0c408fdc798579dc75da22dc6ba1d7dc6a7283dc474675dc3d4a20dc240b61dc0a71e8dc027fd9dbdd5d9edb8fa3d3daf078c1dad02734da94c404da6bd1c7da14db38d96efa81d96a2915d90b1697d8ecb478d8bdf00cd8ab96b5d898749dd897976bd8577cddd835350bd82deedbd8078597d7cd50aa
  | 6, 16 => 0xee9ebcfdee85f18cee596b47ee58d852ee27f9cdee12c54dedf94925edf5561bed4c8873ecb2ef96ec3933b0ec09f45aebf6128debf5ef64ebdce7faebce87afebc46112eb5aa787eb538b27eb4cd3c1eb3eb19feaedb04eead6e336eab968cfea929339ea86b13fea77d118ea777e3eea5771e9ea3b865be9f74c6fe9ac22d7e9a11632e9a108b6e99a5150e98221a6e9735243e960e7bce95b133de952c142e94dfe65e93545f6e932f617e931a866e92b2b22e9017511e8c03328e87b3f33e87487cde83449b9e8197b1de800842de7e5867ae7a890cce74e08bce6deae5ee68cfca0e682c749e65553bee639b093e6330409e5f0f291e5b12125e593feb9
  | 6, 17 => 0xfd139ba0fcfe3153fca9d92efc926ecffbb61cb2fb6d2ecffa99b34efa9321d7fa7437dffa683c32fa5a91d5f9e348d9f9d59f51f9b62d04f89b0cc9f83e9709f837603df8031dedf7fceee8f7b078c3f795456ef794c018f6c8de6af6b5bc52f6ad0987f664b761f65e2a99f63bfaf0f61649e1f60b2a08f5bc9284f5b59c4cf5ad2c0ef5a997edf582bca8f570f4d8f4df2fc9f4897dfef46ec9d2f3f7157cf3ea5d73f3e3d454f3c0d3f9f3741b57f36d449cf322257ff3181916f2d14bf9f2a008caf2962ebaf270b34bf2469f4af216791ff1dfc445f1475439f0f42ecaf0939f61f043ccc3efc33d64ef938b8cef8cabc4ef5ef613ef4b19afeea6ee61
  | 6, 18 => 0xff949e93ff51314dff4b81f0ff3f291dff3a2dc7ff0cdf9eff0a572afef0c093feea0367fe6faf54fe2b67cafe2a60e8fe07fb92fdda0474fdb920e0fd90beb6fd6e64c1
  | 7, 0 => 0x1ed403561dbf2e791db36f6a1daf03d91c91f0b51bebd8d51b7dd38d1acafc521a1b5c1a19f5b22a19b15e6819728323196926bf194d07b418bc18ae1877a317186b8f5c167ebc1d161ad833159b56a6158f01941579d6e915359cfd14c25be7147387c814445611141f8fdd1418182c13b478a2131d3b54126595bb11f546a6108cbea20ef521b50e1bf8f30de1f81f0dbed9ef0db6ae630d31a8270c0c577e0b8bbf6b0ae68dfb0a8231890a2c5afc0a1781740a0dfbfc09d69a7109b248630890a29b0879d88b07540f080626d89104dec3a603d6c52b03cabac203be3f610346c6ec02ded44202b75e6a0218385101e93d3001c0cf2f00f26ece00ccee94
  | 7, 1 => 0x4704685f46f3f1d646d9577146cd9c50461afaa9452bb7f64456d8f143cfd0224317ab4442d860fb42b0eb23425e4e624125de8a40fe68b24027bccd400015073ff9b6cd3ff13d583fd89f2f3f05d6323eca17bc3e22f7d83d5353c13d4b1aee3d084ce73c2d8a3e3bcc4b8e3bb392b23ba500723b9517d93b62b1043b458d6a395780d438f32a20376a4f69375c328c3661bf25343759be33ac4949335a9b0e329731d93284d74d31c32ec3315f0dca3015b40f2ebcdb922e33593e2d6782ad2cf45da32cc710002b5379482b3f852c264ce74e261b7d8625b2886d2563fe1924f1d90e2385f93e22b82bf621f40ce0216e7aa22029837b200a811b1ed94351
  | 7, 2 => 0x63d8096f62df652161d2dd3a61b0ce8d61279f2a608a602b603fd012602cf47e6001d5a75fc170aa5ecd900f5eb8b6875e4f53365dc93dfe5d1b0d9e5d12d4cb5c7dc4e75c31ff3d5bf5441b5ac80da45ab5abb1597ff8b9595bb8d458871ddb57e7fbff5785495057800955575dd378571071d5563a363755d3db1d555e780a53d5065953c6b36c53b2be8752fb4385527d3daf51b439c45169512f50d632f7509f8ca3502e2e444fdd6dec4f1d7d8f4e793bc74e14e5134de5a5bd4d2f3c8a4d2885244c50a0f34c1adfbd4b550f714b36c4a049c137dd49370ffd4905654b48f3469d48e44213487c5601480f820f47e56217479295b94740c42c473d2e94
  | 7, 3 => 0x8b3625d88b02f4388ac1d3288a898891895dd9a1888973eb8875e2ba86c3604985db428985cf5b4385b3ccb185a3bc0f859d96c68518316384613cd483490ab08208b7c08130b34b8077f7197ff4ae5b7f2d59fd7dd7bdf57dcd42aa7dc3c7c37db0481d7abcb2997a05332c789d4357773a3b4c767595fd75a33707745f98b173f19369739f2b39737a7864734ff7d172c2fd627244f78c71e530e771e3fb2171631f67713325c86ff5e8216f36b6b86e13b8366dee3cc76d5d4dc16ca48b736c322cc86be2999a6b4091ec69904ec96986998d686021f667d73bec6768e1916722ad0067108e52668b0c22655e0be1652bc2fb6438425e6430b85d63ff7f47
  | 7, 4 => 0xa768100ea6ea9da8a68498dba6304a8da57cea9ba55b949ea54975f0a4d2166aa48e9f99a3dc3944a3bebdf8a3ac4ce7a396f37fa31fb0d5a2bb5a21a2b61a26a286dad0a27129fca1e8a030a1d0719da08341eba07a6a939fd7f9b39e626cf09d22cb0f9ce2885c9ca6bdbc9bea8a5f9ba59d729b8b6b209b63f5489a594c8199cced09993e76f1986d76a998440b229839f57d97b8e0579779960e96f519d995c7139d95bedaca956af0e4955b050b9549597394e23c7194a14a1a9492ddb2935864a69353153f92c42ceb91ffdd0791aceac491869cbe911bcb618f0950aa8e72c8808e0e71cc8d945f338cea63e38cc0460f8c5bef5b8c0b847c8b9a7c8c
  | 7, 5 => 0xca94fea2ca58f0c3ca446c1aca32ce43c972257ac90dcec6c8fabac6c832d664c7abb727c796c13fc69023d5c66c1ee5c629c73fc58557c3c5234e7bc5112fcdc4fc5645c3d35428c3d12e09c3753fb4c35ead5cc3101f35c238e3d9c181f24ec0d8a1d6c0d361dbc09467eac08ae272bf95a982bf75efa6bf27a43abb5f66ffbb318130b97ac3e0b8a0b45ab7aa7e56b7809a34b7794bf6b5e0fc76b56082dcb5111350b4f2b450b29ef262b19e29acb158ad0fb0316723b01ce2bfaf99e6ccaf359018aeaf7316ac2bb981ac267e63abb1a6e8ab6f0361aaf0fd8baa793710aa6baa8baa6b1466aa51426ea99d0106a9536d8da8a1ee20a888922ba77550a7
  | 7, 6 => 0xed95a377ecdb2a90ec58a0dbec4ae460ebb952bcebacd05dea64a11fea5d0618ea0c25f7e9ea8e86e9877a69e8c274a3e8b21eaee8a202a5e78c552be75e7b1ce72b167be725d2a5e703cb5fe6c17bf1e3a3877ae2fd486de2afa6dfe1f09bdde183f5d5e149ac2be128ecdfe0fd246ee0f4eb9bdfd75aebdf1c1212de7c5035de355179ddb2f137dd44ebefdd3b2710dd09d483dc5b1b28dabcacbbda7c779cda5e734eda2371fdd97c8480d95733d7d8a4034ad7ca020fd71460e3d6a4388cd3bf84bcd2cbc550d2c7c583d278f308d24ac501d175aa0ed111535ad0bc3a17cff609b7cfe49c9ccefd33afce16f6e3cdef810bcdc8ba32cd52d7cdcb78c448
  | 7, 7 => 0xffb3f673ff37a300ff33d146ff1a6c23ff123350ff118974ff0c4979fdf4a2a0fdcf547afdbd35ccfd1304b1fc0ab35bfba0a51cfae4e9d8fa1e1faef9eb2bdaf75c8f34f6a51432f6270e5cf43dcd05f3d7fef1f29bf981f2937f2df1dccc71f0ef3257f02ca033efc4b06aefb5a3deef2e9b0fedbd194f
  | 8, 0 => 0xf9554771f92dd199f582bca8eab44034c0a94172ba47a138b749d50aa0e18795992c8d5569904ec962a89ff75d017f514df67c8444efaef6448b58423ef2c930154a7685
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x508000041100800008a1004000043006200002188410000100200800006a102400005010520000190031000008531080000620044000051108200002106210000080100800006201440000314c42000020880100000c4018800006210040188354063006428042980000d441080000842084000000000000001888010000105310800006202440015420123008c12a0118042114008c0230429906000000000001
  | 1 => 0x12a091000000602880000409004000050108200002826410000114028800008402440000251002000020284100000d5008800000000c200004310020000180401000010d018800006420040000500852000002c801000014c404800008001c40000000c4100002000510000105410800008a00440000028122000022860100000d5028800006a82440000018122000020a8410000108400800004a8044000042006200
  | 2 => 0x180051000000e0488000040004400000080a2000000009080000850288000084824400003000620000228209000010140080000a420240000059082000021801100000d42008000080180400005010d2000029086900000c00488000064004400000080e2000000409100000c00088000040a104000042002200002286410000108104800006a20040000214122000018a6010000140424800008000c4000020006200
  | 3 => 0x1a8209000010d028800004a80c4000015480200002906090000100048800004002440000425082000020201100001484148000042990400001500e2000018a801000010c028800008a10a40000250412000028a841000010d04880000a620a40000514c8200001900510000145430800000501c400004240a2000002a0910000014038800008602440000304c02000019264100000940388000064024400000590c200
  | 4 => 0x182401000000603880000809804000040002200000004208000081008800002080440000430802000021a84100000c8200800004001c40000214842000029884900000001004000086a18400000500a2000021064100001080388000082804400003050c200001a88410000114038800000100c40000304c82000002a03100000c1038800000b100400005250c2000021060100000c90088000042a10400000000e100
  | 5 => 0x10a601000011401880000608144000031480200001028010000041400800006a90040000155002000022a051000010d008800002a98040000304122000020a8010000016300800008480440000325002000018a86100000c5320800004098040000104c02000018a0710000085008800000a81440000058c8200001aa03100000c1018800004aa0040000414c020000000010800011520080000649804000035085200
  | 6 => 0x218409000010c104800008410040000204c8200001902090000081038800002081c40000404802000020a8610000105320800008281c40000435002000018a05100000c9430800006aa10400003240e2000018a09100001094008000080a18400005050c2000020264100001010388000042a0040000250062000021a60100001414208000060a1040000454c82000022a6010000109300800006280c40000254c0200
  | 7 => 0x18a011000010502880000002082000021480200001920510000105048800008699040000355002000021a07100001080288000064824400004040a200002128610000109320800008481c400002040620000082031000001401880000808244000035006200002184290000085038800004001440000414062000008240100000c9018800006080440000414802000018a841000010101880000649004000045406200
  | 8 => 0x32440000001022000000101100000008288000000104400000010020000000c51000000086880000003004000000182200000010810000000428800000040040000001902000000109100000008608000115008800008480c40000325082000021a4010000081028800002081440000305002000010a031000008104880000208244000042480200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x580406020000018010580c08030502410000381806000201400040000c0000010040200
  | 5, 1 => 0x44020b0101400100182c1e0000000160307004080d000000601010000003020000003
  | 5, 2 => 0xa800040300000000002000000b06000000b0a0040600098000800000480000018000002
  | 5, 3 => 0xb02c0003
  | 6, 0 => 0x160ac54291405c4e260009448231108440000f8783a1c0000000000d86c34080c8602e00
  | 6, 1 => 0x2210c8425209007e3e1e800783b1d0e470081b8006c35040d00033000c81031180bc5c2d
  | 6, 2 => 0x4160ae560400010550c1508253290204451280209e4e26820004c2592892482387c8c45
  | 6, 3 => 0x4198724a32990000031988ae0030800c05f04000bc5d2a97010521096c0e5a279649440
  | 6, 4 => 0x399c85871381bcdc6d361ac0020350787063001a4106100000d01a0c82068670419c4430
  | 6, 5 => 0x1fcfc00040dc003a00020107d1b1f09a5d359eca47a3c9e000293b8a0ec75130e0e824
  | 6, 6 => 0x3a94d0c53002149a4c3ca109e4e17a0d042b00098702124204f0481f8247c80000948208
  | 6, 7 => 0x3b000001b488cd20602fa3c00214713d1a094622c6c2623a28f0891f8011000000950e56
  | 6, 8 => 0x4d0013220479c0009836a392e004b12d2a8f1280000241fa50ec390024c1e6749000ae18
  | 6, 9 => 0x41fcfe34041748a00199482000090c53a084e0b4547a288f8602204000001b0026ce221
  | 6, 10 => 0x1422e258840000040bd061a040203a1c15820a80041a8084510c05c00784f8f53c2c
  | 6, 11 => 0x2a1714a6752201140044960a08b1b0fc4c1c180fd16855185cea0013a893c51498000008
  | 6, 12 => 0x280989ca918a5834194a25526560003d504510078cca00029cc491000212200482986a38
  | 6, 13 => 0x80fc541210020bcb0002bca0371102010ae569288045562ac44002a98d5429142606a00
  | 6, 14 => 0x22acc0008268f48a080c09564172082098404f0d074340010866b1328d86e3100144c22d
  | 6, 15 => 0x40158a4005a8c16876269c8a20027a80964e519ac6e52171900021241a41a53210203a1c
  | 6, 16 => 0x5e1881ca004aecba085d074b8523017c00000400070b95c0e512b72c001307b5b1e8ae67
  | 6, 17 => 0x1700094c02910038705f9b472002a98c1008042f8101a0c940e27933078b6215e99c10a8
  | 6, 18 => 0x1609c00250010586781282048081d2c8fe36610206cc13286cc27a000011e5e47214105d
  | 6, 19 => 0x480f8ea5b000201076628909e4e4c311148939000909617a0c106b159490a644a9a40000
  | 6, 20 => 0x419d9454109447c333017c000004a5010c92c3208e0f22b1c1005458d84c572b318f63f
  | 6, 21 => 0x110d0668e0423ce031679b51c2d290a9301f6716c0008292599a114a9e466656632c7a08
  | 6, 22 => 0x9c2ed46992cfe254f1c0485810078663121348207a090f5a21b318203e7233b40368f
  | 6, 23 => 0x2e10010371f0b00058100685e830f80056d7170984200148a03a1c6b0988278043541018
  | 6, 24 => 0x28b6db44c003647065330641036458d84c474b1605445311847e3f09978ead8000c00000
  | 6, 25 => 0x260aa63710992c341e1400095001c462e112821c02d6f94c36a807b7940546eb709a1a
  | 6, 26 => 0x8048403112904c2e5168004408320e8bc4e720207200338d8aa4a0b82080082b821c698
  | 6, 27 => 0xe1e44a10348a4505f0c05cf26d131c49e003d938109e5902000e6240d010200f29cca3d
  | 6, 28 => 0x3d86860002f9207e563b0746ee81e9749ce739000a42e2b0200021041ac3a52040003864
  | 6, 29 => 0x542810a38773b4421929bb1d6240493546082f80070003a93000940019dd408003a4003f
  | 6, 30 => 0x1ca0d16554898c72f34815c107a2080020087914000f10424c34f04522410613c9c1de8b
  | 6, 31 => 0x20894e2f7120bd06f6000ac006532854f09130990365e35a511e937aa24100f25239e840
  | 6, 32 => 0x7e9ac0052418b4385204191f895210a8ea690029c00084885df6086ea79f4277cac800f8
  | 6, 33 => 0x3aa0c7afe04178ce563b0f86898040200078199b4e4003922c6c26000c410364b174a63f
  | 6, 34 => 0x81a60108045a14a8961b9ec12510002000950040896080940411000011c8a427f9ec1067
  | 6, 35 => 0x7c20c507090020c912e02121054b0883a58001c4f200041c1148900410105b1423c427a
  | 6, 36 => 0x10a47a78f47f5180146584a238cc40338ad2709
  | 7, 0 => 0x7ec5459140007c10001a8006b0b85802271288c350008880d6170f0443a1d0d86c31010b
  | 7, 1 => 0x87202305b040b22c0886c61460851a8c11150020000088bc5411100026e2c00518000112
  | 7, 2 => 0x8944946000442e2f128743546808d455fa1f044406a5b004383e5b1ac3d46351aa4a3315
  | 7, 3 => 0x868d4b61f4016c101f8842e171286c36328086249010b2d8221a1f1aa00b62c890022116
  | 7, 4 => 0x44462b104d82224008cc4a34008743a2a1f163f628000402216a385c561d130f96e1a08
  | 7, 5 => 0x1ac40100000460003500432170b004561a1f8843d0008004400000044561d15890221c35
  | 7, 6 => 0x8b2022a358826e2f118a022245b0428c103587452320800456271551c2e1d0d8c2000035
  | 7, 7 => 0x400206afd8cc6a170d0f8003e004000001180f82226355196e1c002dc38b6920f96d462c
  | 7, 8 => 0x2dc3e18000444216008687d471a89001005b8b24810008b80000a385c2e251086c354680
  | 7, 9 => 0x87802170e8828e170d8a000008086c562b0e8aa02241f8980010088aa6e1d0e86c422000
  | 7, 10 => 0x8a8b06a008845c6b10890022a350f80222351ac4a171589441370d51c39fa354044a1f11
  | 7, 11 => 0x45d470e2d96c6a001ac662b110443d470b85a4a1c5b8696d01188ac3810001628e2c1f
  | 7, 12 => 0x8b8b22d0c89020b61f0443800000000100008d16e185b8687c3f158a44620a3518006a1f
  | 7, 13 => 0x89020111a8980216a351c483e3586c4901192dc422510863f616922dc62210d0fa022400
  | 7, 14 => 0x21710044343f1587201470b0443410808843a2b104dc3a24082dc6a27108a0203f12
  | 8, 0 => 0x8040201008040201008040201008040201008
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z5_352 : ∀ i, 352 ≤ i → i < 353 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 352 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 353 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352)))))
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
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1558 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1552 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1558 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))))) (range_split (range_split (range_split (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split z6_1024 (range_split z6_1040 z6_1056))) (range_split (range_split z6_1072 (range_split z6_1088 z6_1104)) (range_split z6_1120 (range_split z6_1136 z6_1152))))) (range_split (range_split (range_split (range_split z6_1168 (range_split z6_1184 z6_1200)) (range_split z6_1216 (range_split z6_1232 z6_1248))) (range_split (range_split z6_1264 (range_split z6_1280 z6_1296)) (range_split z6_1312 (range_split z6_1328 z6_1344)))) (range_split (range_split (range_split z6_1360 (range_split z6_1376 z6_1392)) (range_split z6_1408 (range_split z6_1424 z6_1440))) (range_split (range_split z6_1456 (range_split z6_1472 z6_1488)) (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552)))))))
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
private theorem z7_640 : ∀ i, 640 ≤ i → i < 648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 648 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))))))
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

def target (x : Fin 6 → Bool) : Bool := (189338792563372272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125976__k10_aux

theorem PEqualNP.Outside.V_meta_125976__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (189338792563372272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (189338792563372272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125976__k10_aux.upper, PEqualNP.Outside.V_meta_125976__k10_aux.lower⟩
