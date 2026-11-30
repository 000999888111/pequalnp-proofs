import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77006__k10_aux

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

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcc0c0c0fcc0c0c0fcc0c0c0fcc0c0c0fcc0c0c0fcc0c0c0fcc0c0c0fcc0c0c0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xe8e8e8e8c8c8c8c8e8e8e8e8c8c8c8c8e8e8e8e8c8c8c8c8e8e8e8e8c8c8c8c8
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfcc8c8c8fcc8c8c8fcc8c8c8fcc8c8c8fcc8c8c8fcc8c8c8fcc8c8c8fcc8c8c8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeae8eae8c8c8c8c8eae8eae8c8c8c8c8eae8eae8c8c8c8c8eae8eae8c8c8c8c8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee88aa88cc888888ee88aa88cc888888ee88aa88cc888888ee88aa88cc888888
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfaa0aaa0f0000000faa0aaa0f0000000faa0aaa0f0000000faa0aaa0f0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfee8eae8fcc8c8c8fee8eae8fcc8c8c8fee8eae8fcc8c8c8fee8eae8fcc8c8c8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (10, 14), (10, 26), (12, 14), (12, 28), (18, 22), (18, 26), (20, 22), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [2, 4, 10, 10, 12, 12, 18, 18, 20, 20, 24, 24]
def r2sG : List Nat := [6, 6, 14, 26, 14, 28, 22, 26, 22, 28, 26, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [13237493701126]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe65a0c41
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000000000000000000000000000000000000000000000000000055005500000000000000000000000000000000000000000000000000000000005500000000000000000000000000000000000000000000000000000000000000505050500000000000000000000000000000000000000000000000000000000044444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c3c0000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000033200000000000000000000000000000000000000000000000000000000000000cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe80000000000000000000000000000000000000000000000000000000000000ebc0000000000000000000000000000000000000000000000000000000000000ea80000000000000000000000000000000000000000000000000000000000000b7700000000000000000000000000000000000000000000000000000000000005df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (2, 6), (4, 6), (5, 7), (5, 37), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [1, 2, 2, 4, 5, 5, 33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [3, 3, 6, 6, 7, 37, 35, 37, 35, 38, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37525735671299, 37405426254598]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000000000000000000000000000030600000000000000000000000000000000000000000000000000000000000000f1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe00000000000000000000000000000000000000000000000000000000000000ebc0000000000000000000000000000000000000000000000000000000000000b5f00000000000000000000000000000000000000000000000000000000000005f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 33, 41)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (9, 11), (9, 41), (10, 11), (10, 26), (17, 19), (18, 19), (18, 26), (24, 26), (25, 27), (25, 57), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [1, 2, 9, 9, 10, 10, 17, 18, 18, 24, 25, 25, 33, 33, 34, 40, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [3, 3, 11, 41, 11, 26, 19, 19, 26, 26, 27, 57, 35, 41, 35, 41, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [55083897788931, 54057298953001, 55083780342554]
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
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38e3c00000000000000000000000000000000000000000000000000000000003341b200000000000000000000000000000000000000000000000000000000000c3c4d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8080000000000000000000000000000000000000000000000000000000000fe0fe00000000000000000000000000000000000000000000000000000000000ebaf3c0000000000000000000000000000000000000000000000000000000000b757f700000000000000000000000000000000000000000000000000000000005dfcdf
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 37), (9, 41), (12, 28), (13, 29), (13, 45), (20, 28), (21, 29), (21, 53), (24, 28), (25, 29), (25, 57), (33, 37), (33, 41), (36, 37), (40, 41), (44, 45), (44, 60), (49, 53), (49, 57), (52, 53), (52, 60), (56, 57), (56, 60)]
def r1sG : List Nat := [5, 9, 12, 13, 13, 20, 21, 21, 24, 25, 25, 33, 33, 36, 40, 44, 44, 49, 49, 52, 52, 56, 56]
def r2sG : List Nat := [37, 41, 28, 29, 45, 28, 29, 53, 28, 29, 57, 37, 41, 37, 41, 45, 60, 53, 57, 53, 60, 57, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [27578809787676, 53932259089449, 53932326460453]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb5f27f30
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333330000000000000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222222200000000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (2, 6), (4, 6), (5, 7), (5, 37), (9, 11), (9, 41), (10, 11), (10, 14), (10, 26), (12, 14), (12, 28), (13, 15), (13, 29), (13, 45), (17, 19), (18, 19), (18, 22), (18, 26), (20, 22), (20, 28), (21, 23), (21, 29), (21, 53), (24, 26), (24, 28), (25, 27), (25, 29), (25, 57), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (52, 60), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [1, 2, 2, 4, 5, 5, 9, 9, 10, 10, 10, 12, 12, 13, 13, 13, 17, 18, 18, 18, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 52, 56, 56, 56]
def r2sG : List Nat := [3, 3, 6, 6, 7, 37, 11, 41, 11, 14, 26, 14, 28, 15, 29, 45, 19, 19, 22, 26, 22, 28, 23, 29, 53, 26, 28, 27, 29, 57, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 60, 51, 53, 57, 51, 54, 58, 53, 54, 60, 57, 58, 60]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [48559841614342, 53983798697001, 11051691549955, 53932326460453, 54057298953001, 61753779815962, 27544333723164, 55066651596307, 46236147450630, 61753259787034, 27578809787676, 37525870153219, 46287804766723, 53932259089449, 46236063829515, 54057199084803, 37405291449094, 46287083346970]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 13
  | 5 => 118
  | 6 => 591
  | 7 => 493
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xebc98597de583c2abf04b314bed4b553a3ebd07086fb1edb836fdae47a4f4f157929859275968baf4930099c46b24b9639b668ab
  | 5, 0 => 0x8d84b95880d89e917f099cf97cd13bd67bf956647ad8062f792c9760787064037852ed44759acc2375986ce57472a36271dbdb9e6fef7a946e6020246c96020c6c944aa36c6ae4ce6a0153b268cf076068c7bb0e64b510cf626629515fdc055b5d6e363c59df37c559202f934cc6921c4ab8876148b296e64796939045e07b9a45b32952457a831344f004f6443ec5ce438b9b64408a660f3e80f68f398edd5b398758f53941989a377c4b01327eb7fc2cb2c92227dee6a4273429d526b91d212655393724eb3cb82399b47a1db0c5521c8afbcf1bedc4631abc43ca19d5a4670d213aee0ca3b5de0a350b940986f2670905645d08008e8a07fee949030f7976
  | 5, 1 => 0xfae69c0ffa33a917f8e404cff7f9e125f483fbc8f0a06a9cf04b40beedc074e1ec9640d2e47ea990e43a2958e22d262ae035d8b9df129607df100f36db092f90d73e8279d7386064d61296e1d1fe520dcba49ca0ca2f719fc558e5aaba4dd0e4ba346190ba22cf19b77c6974b67e61afb464e1bcb434601db33f1839abbc1f77ab23472da72f7adda6338601a6191aeba39b5ce5a2ff1743a2973eb5a1c0fdc2a1562c659f8538589e046c7b9d6a80569b4c7e4498720da295611598955f3d3892891e7a91b2de17916354f78f4176b68ecc8d338dfe28c7
  | 6, 0 => 0x19a552161996d3a018a1db0a18917f9418667dc9185ae16018491f3e17e5a7ad1783d36c1772a8cc170095b5167d58731576ce4214cd083e1477de601324be7e12a8906c1213c7bd11fcb88511ed128311a58ee01182c6e910f7dc1910d6ef02108dfb001042be7e0f0a2ca10da2053a0cbf98d00c76b2fc0aa50bd80a3edfed097f4255095e84ee08eb11d108defe5008a714d3083137aa071ebcc6070b6e2706eb193b06974e4706776bb80609667005e9292305c54fb805a7632d0573298d045a056d0442719303fe10b50390b6ab033f33a9032dcf47031c975002f60f2802ef67e502d338cd023e594801d045a50135cd9e0104b42a0010041b0004ac72
  | 6, 1 => 0x3456a4b4340c055d334b7911329b14f2325dd816314fc4ae3134e2c230c5a1fa305bb5122fedf4002f16dd022e2316352df74cb82dc7d5cc2d7eac952cfd4cb22b66d5862ab6ddc22a8549b02a410c032967649128bcab8d2866bf56281ee37b27dee6a427d6add127bf8f0326b91d2126b622e0267565b726057a5825cfafe5254f9c342422555d242252ba241a1c8a22725c4621f40ce021390654212acd6b20cd33b81fa76a351f3289d01f263f661f1339b11ed2190f1e85a2da1df565bf1de8e6291ceeaed11cb356241c0b1db81b50172c1af080381ae554351adda0ab1ac720e31aa146f21a81704b1a305b931a2a4da919f7a8a219ccae5619af0e96
  | 6, 2 => 0x4b014a6c4af4a5534ae5bac34ab887614a81d6d94a7ca75049973a2e496afadf4945c64548ef7a5e4894832747e8ab4047ab732747623978463a036a45eb319d45d63c9845d333c344e317154487986f43e02b9843cfd02243a6d475439cf8a64323f83b41f9bbd44197cdb1417ae7e741794a504090fe9340561737405380cd404e605b3fd129013e29b7e93d3b09133d1eea083d08d0923c904c443c153f903bf920853bcc4b8e3bc2caa43bb15ba63b7296e23b3a508c3b1a262739f45ca439df606639aa4f6c39955ad538e67e7b3899aedb38591bb537b7d27836f8b52a36a672a035e35c663582312935389f973516c61634d6594234bd92e33459aef9
  | 6, 3 => 0x670627f3658297b76539ae46648f1a2b6452eb0d6412729762d8cb5d62ad9431613cdab7613240f66130f73c60c081b76014a9d060057b2b5ff88ac55fae7b465f16df6a5e29836f5dd029f45d4a6e025d03b9ec5cf2b5ff5c8e153c5c70c3ca5b0f4bc15adbe2135967cb1f592a4abf58e7bdd358dbfe4c58bcfd2357abf56d56b21c8456a52614569d4e59563267f6562b742b559b0952557f5c91557784d6540cc15553b79f145284621c52138bae51eea6ae5190112650fcb6f250b98cc04f5a6fd74eb4a9274e8eef6e4e7421054e4076434dbd4db74d8edfa44d4c66a74ce69ba94c3ac3c24c1308ac4c0b84464c0423914ba07d3a4b60c7774b3060ba
  | 6, 4 => 0x8577d88584fccbd1849fcae6849e60708498e7e7847b5ba08408a2fd83db0476839ce2a7829ee8b68277192481f06d1281d44e078103242c80c0d9d780a578c88094d00f7fcf8a267f7faf457f5d02fb7e8d0d417e6b005c7e3c1c8b7d4ccd357ce8e7817b725a9f7a98c0657a3b1f97797ec6d17976ef16796e7aac792e645b78fc834178d9184b7891b1e47742741f75693d5875300ff774391d8f72d87a34729330ea71de717c718e49e4716d67677111845170fd72ea70b28612703bd37270216466701c39856fabd25b6f043d436ee525036e7c52026c944aa36bc331326b2ac9b669dfc6f469c4a3f9689eda766821124f67b839066724a555671e1ce3
  | 6, 5 => 0x9efdaaf79edcba919e2dbe589c029e899b5bb1f19b5a8a139b52b2589aa875a299c50a8798e3b7e9989f4104986541a097ef9c3996fa210b95ed34d6958ffed795826379952250039419aea4936a0d26934c359892f9ae42927e36f2922d5e4591d7069f9199b1d99180cfe5915e549890fa7d8090d0378190c0e845909782709034289e8f67c94b8f037d7a8ec419f98e5638628e2286628e07e69c8daa93db8d4fa94f8cfcbcdf8c0b847c8bb0c2b18ba0673b8b4987898b34a47b8af48f548ad5b1988a8af92e8a7a9db88a65f51b89cec5d1893c789988dc7bf18880453c881ef7748804873d87347efa86f92df1868e67f0862eae4f8622955485aaad5c
  | 6, 6 => 0xb95543ebb8e21b6ab853a286b8031352b7bc51e7b792a617b763de43b71d2031b6b5bc1cb6b24ed4b69cbd02b62bf158b5ed3c51b58ff299b570c9f2b533f09fb3beb898b3864da9b312af53b2c3a900b22ac669b2225422b21a242ab17c46f1b13c9edfb0f45aa7afedb434afc57384af5aa227af451055ae8a636eae7a07f8ae4f062dadce3011ab42051eaaf89831aa3b8625a8fc3611a89118d0a8255610a7e540e9a76b4f4da7454648a6bf7766a6768364a5ea3175a5da4240a570f6d1a5053c33a4c467f2a3f6d802a37f1985a35a4b36a3363a9ba32908c7a303ad69a2dee76ea2b12677a1cf4a14a1508fd2a0fdd978a08d943c9f67cab99f04a3d1
  | 6, 7 => 0xd825bc9ed7fdf225d76bb5dbd761bad8d70860edd6d828a2d6666b99d656ca81d63b1c39d5e02e39d51552b6d4f3c4e7d4cc7bacd3dc1b95d37f8013d2b65212d24b31b6d222218ed1a51e2fd1256833d06626b0d03db7cacfa9f353cf7ef188cf363de9cd681feaccd88be3ccd45b73cb5c187fcad7f953ca54c8a2c9c1042bc97f135bc9515ec1c92eff1fc8c3d232c89b3aa8c85246a6c82744dbc80b3e80c7b01efac786c63dc74cba13c65e5153c5ed9b64c582ca07c55adcc7c4fbfa60c4f09b0fc406c3f6c3a85e1ec269577ec1438dfbbecb0a92be414167be1dd4cebd4e312dbcf80b4bbc9eab44bc8b9d4cbbf13299bb0d12b6ba93e4dbb9796c09
  | 6, 8 => 0xfb964055fb738f5efb6b201bfb645333fb1bc502fad792e2fac0f34cfa9321d7f9f5fb7ff914bcf6f8cfc7b4f8358f93f6f5f7dbf6cf8829f6b5bc52f556203ef524d273f4ee55e1f471a2adf3a3b7b6f393490df2d86238f27dee33f1248b3df0cccd2af0b9b9e0efb9afc6efa703a7ef12d323ee49d244ee41a7f5edff4ae2edf3b601ed5e15c5ed2e695fec9aa4e8ec41d777eb9e1ad9ea9f9574e69d8a9ce5f940f0e54da7b3e542f83be47777d2e1ecabf5e1d78511e1d1ec39e00e4f8bdf64b88bdeb9fbbcde7a6e86de4f6cbbde3eef08dd580b4fdc5fc220dc530cc6dc240b61dbbbbc27dba90716db14ea86d91bb4dfd8fc9c9fd8917f5ed83420de
  | 6, 9 => 0xff99db15ff844943ff1a6c23ff0d80a2fe6faf54fe4fb680fdf4a2a0fdaefc54fd977f69fd96f1d6fd90beb6fd03f230fca6220bfc02cecffbc4eaa3
  | 7, 0 => 0x241a19e7225227cd21f40ce020bd10b41eb180c41dad523a1d0c61251c1160c61c0b1db81c02e4e51bd38e271b6588df1b22957d1ae554351a1b5c1a19b15e68196939d21780280516ed244d169ad4dc168319a41658ec5615303b8814c25be7147be17a14445611141f8fdd140ddc3213b478a212766fe611f546a611c9fc59108cbea210739a89106602d20f90e7c10ed48efb0ecd7e060eccb7400de1f81f0db6ae630b8bbf6b0a4a180909d69a71093db6800801277907f908f706e4120e06d33f7406533b14058c8cb8052b8f990499b2c1045a056d0451cc9a043aed2d03edab4903a5f4b302fbbdeb02c7e1c60218385101c0cf2f0185e19d00f26ece
  | 7, 1 => 0x408d4406404e605b3fe16c1f3fd89f2f3ef2c9303ecde4943eca17bc3e51fe3b3de6e0fa3dad5fbf3d7b1e3a3d3b09133d32d0403cc117773c153f903bcc4b8e3ba453603ac6befb3a9cdd1a3a2919be3913ae5c38d4e1af3889bf72386dc675376a4f6935e35c6635db2393352ef43834bd92e333ac49493284d74d31c32ec331b30d7c31740dfc315f0dca30c2219f30b17a1b2ffd69612ff00c9c2f474c872ee5f83b2ee1b4002dc35a212d6782ad2cfda1512ceb381e2cc710002c9d909e2c4612372b5379482b42fd002ad82ba32ad2a9b42ac299d12aa4095a2a3604122944441728a5bcb42880e0ed280c081526c74c0626b6092924f1d90e242a74e0
  | 7, 2 => 0x63ff7f4763d8096f61b3740a6139bdd861356e3460c081b7608a602b6014a9d06013f4555ee65ec95ed2ab605e199a5c5d017f515b1760205ad310425a910ab55a0f56b158bcfd2356c7b29455fdc57d555e780a54f23f9c53970991537f76e652b235145264f3015223ea5a51f4736e509f8ca3509cfade4f1c75a54eb1e7524d2885244cd3f7294cae6cf64c8d80f44c8364a34c50a0f34c1021324c0b84464c034b734c02950f4b0d46544ae5bac349d837ae48a30f4847f7376147c09368477294e646e757da46cd9c504667b1cb4621c4694541e848452bb7f64514c0b444aae86243e02b9843cfd02243a4ce574323f83b42a809fe40fe68b2409f8ab4
  | 7, 3 => 0x84d8e40084689b4d84135e9584013fe783b31a7d8374ea7983490ab082843189824f20f6824ebd7681f06d128128f3f3809d616c8077f7197f087fb57dd7bdf57db0481d7d601b887c3a52057b7c8fb07a98c06579cd3ffc795af53878e4f5a277cbd1827742741f773a3b4c770282c076b0ffbe76abcfae768e6365764d3db5739f2b397278be2071e3fb2171cfa26f71cce63971a8d4f0711403f8711184516f36b6b86ee55b736ee525036d7b8cdc6d7263e76bfb0bf96afb3f026ad542766a9da52b6a75398c6a498d1169da458569904ec9690b0d39686021f6679e3ab86722ad0067108e5267103ec5655e0be164bb1a686482b4d9644d15206438425e
  | 7, 4 => 0xa4d2166aa3ac4ce7a37ea8d1a32c9765a258df4ea10a5eb9a0c6aa12a039bc459cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249bea8a5f9b500dff9b4c7f429b0132a19a31aaa69972845b9941b9169914f27f97e410729794217296019b37956af0e495546bd094ea215094dbd1b494acc9529492ddb293d86ffd9353153f93494f8990dec3a290c0e845902d5b0c8f8b65ae8f0950aa8ed4acb68ea9ee8a8e6a85208d8425078cc0460f8cac4f718c5bef5b8c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f86086c3604986229554861a5c8185b3ccb1859d96c6857f3777855ede98852f6aa28507f4ca84fccbd1
  | 7, 5 => 0xc3753fb4c2d474bfc2157f87c18ac36bc11b76cfc060a091c02871dec026c9e4bf9c689bbf75efa6bf1a8222bed51344bebd2cbbbe769f18be620e8cbdbc8780bd15572dbc1d1430bc0e880fbb25780fbab4727aba47a138b9653685b8db3bf4b7f96484b7794bf6b749d50ab65b2236b5e0fc76b5c668b8b4659c05b413c523b40748eeb401a675b34b2de9b24f2404b1838f47b160e5e2b1295a81b0b62913b0b06ff8b03b1c5fb0049811afd73875af359018aeec9bcaae96a897ae08364cad7136f2acd99b96abd3209daba7945faabb0592aa793710a99d0106a9536d8da8fc3611a8aceb64a888922ba7de7870a77db8c7a64e8b36a5ef21d7a5cfa42b
  | 7, 6 => 0xe604fcffe5f2c308e44ff14fe3963e6de2a22ed1e2760958e1f09bdde183f5d5e173acfee00e4f8bdea4ce9ede53bb01ddce86eeddb2f137dd8613dddd44ebefdcf66048dc07acb5db2c04c2dae1e332dabcacbbdab6ff36d99d6794d8fc9c9fd7b2eb4bd75bfcc7d64ef1c4d6363344d43a869fd37f8013d35f5289d2c7c583d271ba71d24ac501d175aa0ed11892ced111535ad0c9d227d0bc3a17d03a22d3cff609b7cf352890cedaf033ce16f6e3cdef810bcdef7705cd52d7cdcd0d9aa2cbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ac6cdec98e47ffc972257ac8e27018c82a4e78c7abb727c77e7691c66c1ee5c58557c3c5825014
  | 7, 7 => 0xffb3f673ff1a6c23ff123350ff0a3806fe3ef46efdf4a2a0fda9c5a0fd76da79fc4e4806fbd7e007fb34fe8ffab21684fa4e329afa359d84f9a8b337f92dd199f8f9194ef8ec2452f61649e1f56a71faf54e52eff46969daf3caa704f3498f0ef1dccc71ef2e9b0fee82c328ee12c54dedacebaced6973f8ece046c1ec663512ec4ae460eb406b8feac36ef1eab44034ea5d0618e9a376e3e9877a69e8dba282e8b21eaee8a202a5e78c552be72b167be6527f1c
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb160e5e2b158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff888888ff888888000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaa8aaa888888888
  | 0, 1 => 0x3333333333333333000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000eaeaeaeac8c8c8c8000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f80000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000aaaaaaaa8888888800000000000000000000000000000000000000000000000000ff55ff00ff77ff
  | 0, 2 => 0x88888888888888880000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000111111113333333300000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000eeeceeeccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ff00aa00ff008800
  | 0, 3 => 0xcccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fff0faf0fff0f0f0000000000000000000000000000000000000000000000000ff00aa00ff000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000fffcfffccccccccc
  | 0, 4 => 0xcc33cc33cc33cc33000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffff0000ff0000000000000000000000000000000000000000000000000000005555555577777777000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ffffaaaaffff8888
  | 0, 5 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c80000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 0, 6 => 0xaaaa5555aaaa5555000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ff00ff00ff000000
  | 0, 7 => 0xffc0c0c0ffc0c0c0000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000000f000fffffffff000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 0, 8 => 0xfff00000fff0000000000000000000000000000000000000000000000000000000ffffff00ffffff0000000000000000000000000000000000000000000000000000555500007777000000000000000000000000000000000000000000000000aaaaaaaa08080808000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000f0f00000f0f00000
  | 0, 9 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000ffaa0000ff8800000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffaaaaaaff888888000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0
  | 0, 10 => 0xff000a00ff000a00000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000aaa0aaa000000000000000000000000000000000000000000000000000000000aaaaffff8888ffff000000000000000000000000000000000000000000000000ff00ff0000ff00ff
  | 0, 11 => 0xa0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000000000ff55ff00ffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ff00ff00ff00cc00
  | 0, 12 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ff00fff0ff00fff0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea0000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa000000000000000000000000000000000000000000000000000003f3f00003f3f000000000000000000000000000000000000000000000000003f003f003f003f
  | 0, 13 => 0x55555555ffffffff000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff00ccffff00cc00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000ff00aa00ff00aa
  | 0, 14 => 0xaaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000fefefefecccccccc
  | 0, 15 => 0x55550000ffff000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000ffff00ffffff0000000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555
  | 1, 0 => 0xffffffff11111111000000000000000000000000000000000000000000000000ccccccccffffffff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000555555554444444400000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000fafafafa00000000
  | 1, 1 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffffffff0000cccc
  | 1, 2 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffaaaaaaaa
  | 1, 3 => 0xffaaffaa00000000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 1, 4 => 0xffaaaaaa00000000000000000000000000000000000000000000000000000000ffff00f0ffff00f0000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000eaeaeaea000000000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0
  | 1, 5 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000ffffeeeecccccccc0000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ff00ff0000000000
  | 1, 6 => 0xffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc000000000000000000000000000000000000000000000000000ff00ff00ff0000000000000000000000000000000000000000000000000000ffaaffaaff88ff880000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000303030303030303
  | 1, 7 => 0xfff00000fff0000000000000000000000000000000000000000000000000ff00ffccff00ffcc000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa880000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ffffffccffffffcc
  | 1, 8 => 0xffff0000ffff00ff0000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ffc00000ffc00000000000000000000000000000000000000000000000000000ffffffff000f000f
  | 1, 9 => 0xffffaaaa0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000ffffffff00005555000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000aaaaffff0000ffff0000000000000000000000000000000000000000000000001515151515151515
  | 1, 10 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000ffff0000ff00
  | 1, 11 => 0xf000f000f000f00000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000fff0f0f0fff0f0f00000000000000000000000000000000000000000000000002222222200000000000000000000000000000000000000000000000000000000fffffffffafafafa
  | 1, 12 => 0x3333ffff000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffffffff0c0c0c0c
  | 1, 13 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000111111111111111100000000000000000000000000000000000000000000000000000000ffaaffaa0000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ff880000ff88000000000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000ff00ff55ff00ff5500000000000000000000000000000000000000000000000000aa00aa00aa00aa
  | 1, 14 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fcfcfcfccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000fffff0f0f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 1, 15 => 0xffeeffeeffeeffee0000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffffffffff000000
  | 2, 0 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa
  | 2, 1 => 0xfffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000fffffffff000f000
  | 2, 2 => 0xfffffffffffff0f00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa0000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffffccccffff0000
  | 2, 3 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000fffffcfcfffffcfc0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee
  | 2, 4 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x70180a16407018161540702c0a1440180826124080041211408008120f4070181a0c40300c160540302c0a0a401004120840381804054018080a0440180802004
  | 5, 0, 0 => 0x900c02008254000e010142e145000380c021183d400060180802235000180401118294000e058043214500038442100849400200100412145000700c020f8494001c070183c125000380c0d0e8154001c0d004241150d868040109065800180180802125000380c02060054000e030142e115
  | 5, 0, 1 => 0x185a02008254000e030b002125000380c0d158654000e030082e155000180401048a94000e0300446115000a40c0200825400280d0080219500098340200849400000800802094000701c021384940000070181605400098200200825400060180802095000384a21008254000601004120a5
  | 5, 0, 2 => 0x380401048514000e030e002095000700c02008dd4000e030346c125000386a340084940026070183a335000380401118514000e1900802095000982002008494001c070180231500038600200825400200800802095000380c01048454000e0300432165000bc0c02008254002e0180802125
  | 5, 0, 3 => 0x707e06068494000e030d002095000f80c02008254003d01004121450000c0401090f1400250180802095000680405008494001a01048320f50003876021d0494001a0e808021950001806020483d40006010241e0a5000e406020903d40c03068080a126000880602008494000e030080a2b5
  | 5, 0, 4 => 0x386448008494000601004124650011c0c02008254000e0800802095000e4040109119400060100412455000380c0b010154000e030241e1150006802120c8454000e0300488115000180601048454001c018080243500018020908829400420300802125000e4060109045400410310002095
  | 5, 0, 5 => 0x180401288254000e010241e14500038a002008494000e27808020950300c1a02008258004e03008020950000c0401048514001c07018044d50000802090a0294004c0300802095000701c4b008494004a0180802095000ec0602028494000703008021950000c04010c8114001c0312402125
  | 5, 0, 6 => 0xf40c02008254003b01808020950007034020903d4001c2b804241150009806022b0494000e03008aa1250001806020285d4003501808020950001804050b8294002003008120f500038020908851400060182c021950001816010c829400540180802125000701c020094d400030100424525
  | 5, 0, 7 => 0x16c0c02008254000200848325a5000e4060200965400200300412115000182002008254000e2c00802095
  | 6, 0, 0 => 0x704a030100424c00070a00c02008658001c03008021231b00038620180802126000986a030100424c000e0180401091858003b0180802120cb0000c030100424096000701c0200848c0c000e0383a012f8518000e1c818021208b0000c0200848120a6001740c032e00424c00070180412079798005d031700212053000380601004b2466
  | 6, 0, 1 => 0x1804012c828d2c000e1a80401090518005b03008021234b0001c0601048120f6000701c0200848d0c000e018060d338498005d07018b81207b00038060699c240a6000700c030119002c000e1980401090298000e03008800104b0001c060e8080209600070ca030100424c000e0180464008298003d0300802120cb000384a0180802596
  | 6, 0, 2 => 0x7006020096428c000e0fc0c0200849800060180802192cb0004c3b0180802126000380c700100424c000e00802590a02980026070183a012fb0000c0200864b20a6000380c022c83cd2c002d8180401090658000e01004246f0a3000386e0300802126070181a020284832e000e038da023603d8000601808025934b000386b0300802126
  | 6, 0, 3 => 0x3876060101424c000e1e80c01090458000e030080a012cb000380e011641e146000701c4f01004b2c000e01804013c9e1800260701804013bb0001c0601064b20f6001d8ea060084822c000e1d0060200849800730700802120a30001c060903ce4116000981c0601004e2c0013038b00200849800261e81804010930001c060101402096
  | 6, 0, 4 => 0x380c020084904c000e0185a020903d800260700902120a300038060180424116000980c030100412c00072000401090518001c0300424110530000c0200848327f6000700c020903c54c00250380c02008258001c12018021208b000fc060100424196000980c020082414c000e1f40401090518000e3e0180401093000380e3d80802126
  | 6, 0, 5 => 0x700c0b0084814c00000e40602008494001c01808021244b0001c390100424146002200c020084814c000e0380c12078458002607018040907b0010e0e0300802126000980c0301004b2c001301804012c8298000e030090c1242b0001c06420080209600098b6060100424c000e0bc0c020903d8002607018040141b0001c0600848225e6
  | 6, 0, 6 => 0x2380c0301004b2c00000680401090654008f07018040104b0011c0601004b20a6000701c6d009b022c0e03234040109065c008c07018021208b0001c06068080a126000000c030100412a00070180401048518001c45819141208b000000601004120a5000981c06011641ec000e018060b008498001c030345a670930001c060084812116
  | 6, 0, 7 => 0x712c060084822c00480380c020c83d8000e4a8180401093000ec0e03008020960009472030100424c00470380c022c83d80094070d404010930001c060124c02096000701c30010481ec003b0709e02008498001c03008021249300120060180802196002441c060100412c00000380c020483d4000e03004b21134b001200601004320a6
  | 6, 0, 8 => 0x700c2d0084822c004e0380401090518000e0300802124db000389a0180802126002641c060084822c0007008240f390518001c03004241115300038981800802126001041c060100412c000300c0401091a58001c07004b2110a30001c251080424696000712e030100424c000701802192c8458000601004240a34b00048060100424696
  | 6, 0, 9 => 0x380c1d0100432c000700802120a1798002607018020908b0000c030100424196000180602008642ec00070180421008258000e1288402120cb0000c0200848320a60001804010c85c14c00070180412079a58001c17818021208b0004806010042419600070f4020084828c004f0380c02008498009d0300c04010930013a0601004240a6
  | 6, 0, 10 => 0x701c3b5204822c000701804012ca158000e03034ce1234b00038a30180802126000380c020280424c000e0380412078518002607018025908b0001c060119002696000380c02090641ec00070180464510058008b03009141234b000380e01004d8a160027c0c030100424c00500180401091a58000e03008020942b0013e0601004240a6
  | 6, 0, 11 => 0x29c0c030100424c000701804640086580026030080212053000000e03004121150009848060100424c000e1e8340200849800263d018040109300038a60100424146002501c060100412c0045818048a090658001c5000802120a3001400601004241960003804010902428c000727c0c020903d800a50300802120cb000ba0e2e00424146
  | 6, 0, 12 => 0x3804012c850d2c00548180602008498001c1e81804012cb0001c060100424ab6002381c060096422c00130380c0200aa9800a9030080212053000380e1800424116000701c0d3384828c00070181a6709065800280300c04010cb0004c06018080212600070760301004b2c000e038046400851800260709442010930011e0e54008240f6
  | 6, 0, 13 => 0x3804010c96428c00470180602008498001c0300c04930bb00038960100424146000715c060084822c00178180401091a58008e03008021205300038060124c2e0a6000707a020903c28c00030b40401091a58000e030d4040104b000382501808240f6000380c025680424c00030080212151a58009007018021908b001580e0300802126
  | 6, 0, 14 => 0x701c063384960c000300c04af008498000e030087401093000380301048d80f60001804af0084814c00178180401090658008e07018041207b000ba0e0300802096000185a020084832c000701804480082580026071b40401363000385b03008025960001804010906454c001c91c0c02008498000e03004241134b0004c0e03008ac126
  | 6, 0, 15 => 0x3876025204832c001303804012c8518001c20818801207b000e60e2780802126000393e060084822c000701804af0903d8000e54008021258b0004c290300802126000380c1d012bc02c00070ec0c02008258009f178180401093000380e0084822146000380c010906422c00130380401048518000e03004321708b0001c3b0129024696
  | 6, 1, 0 => 0x3964060100412c004703804012c8518000e03034040104b00038250180424116000981c060084822c00070c0040109065800000700802090a28004c2f0300802126000701c0b0084828c00130185a02008498001c0300c240f08b00038060903c220a60023c1ca80084822c00130180401090a98000e18008021234b0001c060687402196
  | 6, 1, 1 => 0x700c020903c8cc000e2e00602008498001c23818041207b000383b0180802126000701c060e8cc02c000e2dc0c02008498000e0317002125b3001200e01004321460007168030100424c0007018021908ad5800a907018021208b00038b401004240a6000380c02008490ac000e0f402120885180091070189001093000380e0100424b36
  | 6, 1, 2 => 0x380c022c83ce4c004e8380401090518001c030080209053001780e0300802596000981c060100576c000e12806020903d8001c1280802122330004c0e18008021260007072030100424c00070600c02008498000e01004241434b000380300848d8116002381c060084822c000e0380c930b8458001c0180802125d3001720e0300802126
  | 6, 1, 3 => 0x701c2510804b2c000e01804012c8298001c0300802125fb00038be01004240a600070480601004b2c000e2f404010905180026070c80401093000380e03008028360001806020903cd2c00130380c021984980006010481e0a34b0001c0200848321460003804010c85c28c00070195e01090458002610018040104b00038060180802096
  | 6, 1, 4 => 0xf4040109050d2c00030080a01090298001c010481e140530001c3901808021260001804120c83c14c003d0180405008498002501808021234b000f40601048320f600018061d0100432c000e2d1820200849800c00701804010930000c1d01004320a6000701c06010241ec000727c0401090518001c0300c04012cb000f4060e80802196
  | 6, 1, 5 => 0x9406020084832c00000380c0b008654001c0300802123fb0001c060e8080a01600070fc060100424c00070180602008258000e03074041907b0001c0661808021260000040060100412a00070180401048298001c07018045907b0000c0301014021260007006020903c28c000e00c0401093098001c4c018047907b0000c0301048320f6
  | 6, 1, 6 => 0x708e060084822c000e0380c0d339658001c638180401093001520e0100424146000700c02008498cc000e0384201093158008c0701804012cb0007a02008483214600071160601228b2c000701804050903d8001c031000212623000380e27808240f60003834020084832c000e2800c0200965800260700802120a30004c0e030e002126
  | 6, 1, 7 => 0x32c1c060100424c000007034020084940075030080212653000820620004246960007094030084822c00470380401090518001c0700926170a3001300e0300802096000980c03010481ec000300802c9090658002603008240f053000000e030080a175000701c06008482cc000e0ec5e02008498001c030042411233000380e0300802c86
  | 6, 1, 8 => 0x981c061a00424c00030080212390298001c030b404012cb000380e0300412116001040c400084832c00130f80c02008498001c01b3404010930001c0601005986960003804af0084828c004c8380c02009658001c03008025915300038a801808240f6000987a020084828c000300c0212089a58000600848220a34b0004c250180802126
  | 6, 1, 9 => 0x701c4f0084822c00070182419078458000e03008021267b0001c060e8043211600098060200848d8c000e0380c012c8458001c0180424110a3000389803004f21160001806010906422c000e00424110a0298001c0700802126730000c0109064220a6000380c1207844d2c000300c0401091c98001c1781804012cb000f4060084832116
  | 6, 1, 10 => 0x380cd10100432c00070180401048458001c070180401553000388b27808021260009882062000424c00071b40c020082580006018090c010930004c200300802126000700c0200849a0c00030090c01090298001c070ec04a42cb0000c02008488c6960011c0c0200848d2c00072d00401091a58000e03014021208b000380e0903c22146
  | 6, 1, 11 => 0x71ae030100424c000300c0401092158001c6b00802120530001c0601218240f6000180401090290ac000e3540c02008498001c070c004012cb0000c020084832466000980c030084822c00238180401090658000e5a00802120cb001a8d30300802126003481c0601004b2c00130180212088298008b07018040104b00094030100424696
  | 6, 1, 12 => 0x700c0200849b8c000e0380c1d2f83d800db070180401093000060200848286960000802120a028d2c0007018041207a158001c5400c021208b000380601874025f66d01806020084832e000e0183a012f8298002607018240f08b00094030100424196000380c020903db2c006c0380c02008658000e0300802aa42b00038d60180802126
  | 6, 1, 13 => 0x380c02008ac32c00130380c020088d8000601004246f0530001c0600848e41160000802120c85014c0007008240f0a1a58000e27808021234b0013a0e0300802596000380c0200865bcc000e0f40c020903d8007a0100424190a30001c060100432dd6000980c02008488cc001311c0c02008498001c0700802090a3000383b01808240f6
  | 6, 1, 14 => 0x1cc0c030100424c000e16c0c020903d800e007018021208b000e60601004240a60003804050084828c000701804123783d8000e01048320f0a30001c4f010042419600070060109045bec00070183a02009bd80c030680802120cb8001c1d01004321460009894030100424c000e03804012c8518000601808021237b00006020084832146
  | 6, 1, 15 => 0x99300601004f2c00130180602408498002601004241405300038252d80802126003881c060100412c00130180481090298001c7080c0401093000f41a01004241960001806800100424c00000380c020088d400064000802120530001c06430042411600039a6060100412c000e01806022c83d8002607018040104b0003806011641e0a6
  | 6, 2, 0 => 0xe40c030100424c00070947221008498002607008240f0a30004c0e2780802126000e40c020084814c000e03804a4092e98000e03009c601093000380e6b00424116000380c80010481ec0007018021208a1584c06018340401093800383d01004b2146000704a0301004b2c00130380c0200965800260180802120a3000e60e03008240f6
  | 6, 2, 1 => 0x3981c0601004b2c00070180436008498000e03004246f08b0001c01090642214600070820620004b2c000e018048a093958000e0100424720a300038030100424c560001834020084832c00070e40c020903d8000e00848221434b000383d03004241160007076030084822c00720380c02009658000e110180401093000000e0300802095
  | 6, 2, 2 => 0x1cc1c060084822c000e00c0456008498001c0180802127430000c03010481e726000801c060100412c000e00c04010901180006010481e72053000383b0100424466000700c030096422c000e11c7602008498000e0300802120ab000380600964220a600070b6060084822c00070940c0200825800265400c04010930001c060100424e76
  | 6, 2, 3 => 0x380c0200849dac000e00c041207bb1800260700424110a300038d6758080212600018060200848bcc00130380c81090458000e030080212753000ec7503008240f600018040109028bcc00070190001090458001c073a404010930001c060580802196003501c060100412c00070090c01090518001c07018b20f08b00038070300802126
  | 6, 2, 4 => 0xe11c0c02009658001c072d004012cb000380601808240f6000380c0200849e0c000e0384a210903d8003d03008021234b0003806010481e0a6000701c060097dbcc000700802120a2158000e033bc04010cb000382403008240f6000380c02408490ac000e1e80c020903d8001c07018041777300076030100424696
  | 7, 0, 0 => 0x70820601004240a700000383d010042414600070765b0300802127000701c060e80926017000701c06010481e7270000038250180802126000701c250100424147000004c0e0300802126001d838060180802127000384a060100424197000701c066880802127001d8380601004240a7000700c030124c021270023c380e03008240f7000701c3b3680802127000700c0249804240a7
  | 7, 0, 1 => 0x701c067980802127001d838980300802127000701c6d030080259700000380301004246c6000011c0e030080212600070940e030042411700000380e030092617600070820e03008240f7000701c020084828f27000701c0600a042411700360380e0300802127001d8380e03008240f700071e20e0300802127000701c060124c240f7000708206018080212700001520e0300802126
  | 7, 0, 2 => 0x701c060100424b170000038410310002126000701c060100424de7000701c06668080212700230380e0300802127000001c06012bc0212600070f40e0300802127000701c0654008240f7000380c022000424697000701c0601084240f7000701c067a00802127000380c1d010042469700071160e0300802597000981c250300802127000701c0601048f20f7000701c0601004b2117
  | 7, 0, 3 => 0x701c02008482889700071400e030080212700000380e030481e116000701c0200848be1470023c380e0300424117000981c0601004246c700071ec0e0300802127000701c1d01004241470000038060180424116000701c060084822147000380c022000424197000380c1d0100424197003504c0e030080212700000380600848220a600071ea060180802127000701c0601004ce597
  | 7, 0, 4 => 0x98380e0300802097000701c0600a90241170000038060100424466000003847030080212600070820e030042411700000380e5a00802126000981c060110002127000981c060e80802127003e038060180802127001281c060100424697000380c020280424197000380cf70100424197001d8380e030042411700264380e0300802127000701c06498042411700071300e0300802127
  | 7, 0, 5 => 0x701c06540042411700071b406018080212700070760601004240a7003e8380e030080212700000384a0180802126001281c060100424197000712c0e030080212700070828b0300802127000701c0600848f2117000981c0601004245f70017438060180802127000701c0200a0424147000701c06013e402127000701cd60300802127000701cd7030080212700174380601004240a7
  | 7, 0, 6 => 0x701c6d030080212700000f4060100424196003ec380e0300802127000701c060100424c47000704a47030080212700000380e03008020960023c1c060100424697000701c3b03008240f7000701c0601004b20f7000000c030100424696000380c020084828697001d8380e1800802127000000c02008481469600174380e03008240f7000707606018080212700098380e0300802597
  | 7, 0, 7 => 0x23c380e0100424147000001c060e808021960023c1c060100424197000700c0d01004240a700071160e030080212700098940e0300802127000380c02498042469700000380e03008025960000038030100424146000701c251d808021270000038980300802796000000c030100424196000380c02008483214700000380200848280a6000000c0200848320a6000001c06010481e696
  | 7, 0, 8 => 0x701c060580802127000701c0606808240f7000701c024980424147000700c030117002127000380c024980424197000700c022e004240a7000380c0200a902469700260e60e0300802127001041c060100424697000001c06010140212600000380e010481e14600000380e2780802126000001c0601048320f6000701c060084822df7000700c030680802127001d81c060100424697
  | 7, 0, 9 => 0x701c067e80802127000701c06778080212700070820e0100424147000701c250300802597000380c0200a9024197000701c0601170240f700274380e0300802127000004c060180802126000981c060100424147001041c060100424197000380c021080424697000004c0601004240a6000701ce10300802127001d8380e0100424147001d81c06010042419700071f80e0300802127
  | 7, 0, 10 => 0x701c060100424c57000001c060084822696001d84c0e0300802127000700c020084815017000701c3b0300424117000981c060124c021270000038a80180802126000701c28030080212700072000e0300802127000380c021080424197002444c0e0300802127000004c0e03008240f6000701cff030080212700174380e0300424117000701c0601004b2fe70023c4c0e0300802127
  | 7, 0, 11 => 0x701c0600a2824117000701c060680424117000981c065400802127000700c030100424597000981c06010840212700000380e008482214600388380e0300802127000001c060084832116000700c0200848b20a7000981c060100424797000700c0d1680802127000001c06010042472600098380e0300802127000701d03030080212700098820e0300802127000701c0601004b3027
  | 7, 0, 12 => 0x701c250180802127001741c060100424697000001c060121802126000701c06830080212700000380e0300802126000701c020084829057000701c060115802127000701c06010481f047000701c0601048b20f7000701c7503008240f7000380c0249abc02127000701c0601808240f7000701c060110002597000981c060100424857000701c060e80802597000701c06010481e0a7
  | 7, 0, 13 => 0x700c0200848150a700174380e010042414700071300e03008240f7000701d090300802127001741c06010042419700000380e6b0080212600420380e0300802127000001c0601004248560003876060100424697000701c06010481eec7000004c0e0300424116000701c060100424e57002504c0e030080212700071300601808021270041c380e030080212700071300601004240a7
  | 7, 0, 14 => 0x380c0d0100424697002403806018080212700240380601004240a7000700c0200848150c7000001c02008482869600000383d0300802126000701c65030080212700070940e0300802597000701c25030080212700000383b0180802126000701c3b0100424147000701c620300802127000981c061a80802127000701c06010481f0b7000387606010042419700000380e03074025f6
  | 7, 0, 15 => 0x700c03010042411700000385b0300802126000701c0600848b2117000701c750300424117000700c0200848220a700070da06018080212700240380e03008240f7000001c0601004246f600070da0601004240a7000701c060180424117000001c020084832146000701c0600848220a7001744c0e030080212700350380e0300802127000981c060112002127000380c0200a2824697
  | 7, 1, 0 => 0x701c022e00424147000701c740300802127000701c06010481e11700000e60e0300802126000701c6d03008240f70023c380e030080259700071160601808021270000038060180802596000701c0601004b2147000701c0d010042414700071160601004240a7000701c0601004b30d7000981c3b0300802127000380c0200a2824197000380c0d010042419700000380601004b20a6
  | 7, 1, 1 => 0x7116980300802127001d8380e0300802597000004c0e0100424146000004c0e0300902126000701c060e80802127000701c060124c0259700071300e0300424117000700c030100424697000001c064000802126000700c020084814697000700c0301004ce12700071160e03008240f7000700c03010042417700000380e03008b20f6000700c020099c240a7000700c02008482e0a7
  | 7, 1, 2 => 0x380c020084814697000701c06011900212700072200e0300802127000981c060117002127000701c060e80802197000701c060100424b07000001c390300802126000700c030100424197000701c0601005485970043c380e030080212700070820e0300802597000700c0200848320a7000701c068700802127000701c06010481e697000981c060680802127000701c06010cc02127
  | 7, 1, 3 => 0x983806018080212700098380601004240a7000380c03010042419700070da2f0300802127000380c0200848320a7001e81c060100424197000701c060100424b6700240380e0300424117000380c0200848d3117000701c064680802127000701c060101402127000701c067b80802127000380c030100424697000701c0601048320f70007050060180802127000701c060108402597
  | 7, 1, 4 => 0x701c060100424ca700000ec750300802126000001c06010481e726000701c06008482313700098380e03008240f7000700c0301004240f700071160e0300424117000700c02008481e0a700000380e03004b2116002601c060100424697000701c970300802127000701c06010481f127000701c060100424ee7000701c6d0300424117000701c0200848b2147000384a390300802127
  | 7, 1, 5 => 0x23c380e0300802127000981c750300802127000001c0601004245e6000981c060180802127000701c0600848226970000038060180802126000981c0601004240a700000380e128840212600071300e010042414700000380601004240a6002601c0601004241970000038240300802126000701c06008482e11700000387a0300802126000981c06010042409700450380e0300802127
  | 7, 1, 6 => 0x388b0300914126001d8380e03008021270000038a00300802126000001c06010042409600174380e0300802597000701c060124c0212700000ba0e0317002126000701c06008483211700071460e030080212700244380e030080212700000380e03008240f6000701c060687402127000701c060084823167000701c060145402127000380c1d4000802127000981c060100424597
  | 7, 1, 7 => 0x22c1c060100424697000001c0601004b269600240380e0100424147000380c020084822697000701c060084822b5700000380e03034ce12600070820e030080212700038da060100424697000704a060180802127000701c3b030080259700000380e03008c801600099300e030080212700000380e36808026c6000704a0601004240a7000701c060100424a1700001180e0300802126
  | 7, 1, 8 => 0x38da9f030080212700071160e010042414700000380e01004b21460022c1c060100424197000001c060100432596000701c0601004248570000038960300802126000701c020084822147000380c020099c24697000380c020084832117000701c6d010042414700098380e030042411700038da06010042419700072300e0300802127000701c2503008240f70045c380e0300802127
  | 7, 1, 9 => 0x380c0200848d31b7000701cf50300802127000701c020099c2414700000382f0300802126000701c02008482e147000380c020099c24197000701c0601048d80f700099200e030080212700072340e03008021270000038061680802126000701c060084823197000701c060100514597000701c06068080259700001320e0300802126000701c06008481e11700000380601004242a6
  | 7, 1, 10 => 0x701c068e80802127000700c0301004245f700000380e1d80948126000700c0200848be0a7000380c0200848d31c7000701c02008483214700099160e0300802127000004c0e0300802596000981c060100424117000700c030e80802127000981c6d0300802127000700c1d01004240a700000380e0300424116000004c0e0300802096000701c02008482869700250380e0300802127
  | 7, 1, 11 => 0x701cb4030080212700174380e03008021270007130060110002127000011c0e030080259600000380e1800802126000701c250300424117000701c0601048be0f7000981c060100424697003e0380e030080212700000000e030080209500000380e0302c02126000723c0e03008021270e0380c0d0100424198000701c0601100240f7000701c3b0180802127000701c060e808240f7
  | 7, 1, 12 => 0x700c020084815217000701c060100424ba7000701c06018080259700071700e0300802127000701c0601004b20a7000380c0200848d3207000701c3b0300802127000701c0601004b2dd7000701cda030080212700098380e0100424147000981c060100424197000700c030100502127000701c060147c02127000700c0200a04240a7000380c02008481e69700001200e0300802196
  | 7, 1, 13 => 0x701c060e80424117000001c9f0300802126000701c060680802127000981cd3030080212700071300e030080259700000380e0100424146000001c060100424196000001c060100432176000701c020084828e87000701c069100802127000013a0e030080212600070940e03008240f7000701c02008481e147000380c0200848320f7000001c060100424696000701c0600848d8117
  | 7, 1, 14 => 0x72460e030080212700000380601808240f6000701c06010481e147000701c06010042478700071300e2780802127000003806010481e0a60003a12060100424197000011e0e5400802126000384a0601004246970023c38060180802127003884c0e03008021270023c380601004240a70023c38240300802127
  | 8, 0, 0 => 0x130701c060100424e1c07018040109065c380e03008021234b8701c0601004ce1270e0380c02008482ee1c458380c0200849c001c0701804012cb0701c0601004241170e038da060100424e900e0380c0200849c38980701804010938701c0601004245970e038ea060100424e1c07018060200849c380e0300802120538004c0e0300802126
  | 8, 0, 1 => 0x3b0701c060100424e1c07018049300849c001c07018041207b23c380e0300802127000700c030100424c1c07018040109051c001c030080212053070940e03008021270e0380c0200a0424e1c0701804010917dc380e0300880010938701c060e808021270e0380c0200848d8e1c070940c0200849c001c0701804010930701c0601004240f7
  | 8, 0, 2 => 0x380e03008b8010938701c0601005141270e0380c0d0100424e000e0380401090518000e0300802120cb0001c0601004246960e03876060100424e5d0e0380c0200849c001c07018021208b0701c0654008021270e0380c021080424e1c070180401091e5c380e0300802a4093870820e0300802127
  | 9, 0, 0 => 0x380e0300802126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0xe000003e00000000000000000000000000000000000000000000000000000000e00fe03e00ffc00000000000000000000000000000000000000000000000000003f1c7c00e0706000000000000000000000000000000000000000000000000000000003800e0c000000000000000000000000000000000000000000000000000e000003e000000000000000000000000000000000000000000000000000000001c0e1801f0f838000000000000000000000000000000000000000000000000000381c6000e07060000000000000000000000000000000000000000000000000000000000000000
  | 0, 1 => 0xfc7e39fff1f8f900000000000000000000000000000000000000000000000000fff0003fff0000000000000000000000000000000000000000000000000000001f8fde01feff3e00000000000000000000000000000000000000000000000000007001c0000000000000000000000000000000000000000000000000000000001c0e1801f0f83800000000000000000000000000000000000000000000000000000fffc000ffff00000000000000000000000000000000000000000000000000007001c0000000000000000000000000000000000000000000000000000000001fffffc1ffffff
  | 0, 2 => 0xe3f1e7fe0f07c700000000000000000000000000000000000000000000000000fc0e383ff1f8f9000000000000000000000000000000000000000000000000001ff01fc1ff003f000000000000000000000000000000000000000000000000000381c6000e070600000000000000000000000000000000000000000000000000007001f9c1e0f100000000000000000000000000000000000000000000000000e3f1e7fe0f07c700000000000000000000000000000000000000000000000000e000003e000000
  | 0, 3 => 0x38e39c00ef8f900000000000000000000000000000000000000000000000000e07021fe0100c1000000000000000000000000000000000000000000000000001c7e19f9f1f8f900000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000fc0e183ff0f83800000000000000000000000000000000000000000000000000e000003e00000000000000000000000000000000000000000000000000000000007001c000000000000000000000000000000000000000000000000000000000ff8ffe000e0706
  | 0, 4 => 0x1c71d9c1f1073900000000000000000000000000000000000000000000000000ffffffc00e070600000000000000000000000000000000000000000000000000fc0ff83ff0fff800000000000000000000000000000000000000000000000000fff0003e00000000000000000000000000000000000000000000000000000000ff8ffe3fffffff00000000000000000000000000000000000000000000000000fc0ff80000070000000000000000000000000000000000000000000000000000000e000000f80000000000000000000000000000000000000000000000000000fff001ffff0000
  | 0, 5 => 0xe070003fc1000000000000000000000000000000000000000000000000000000ff8ffe00000000000000000000000000000000000000000000000000000000001f800001fe0000000000000000000000000000000000000000000000000000001c0e183e0f07c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe00000ffc000000000000000000000000000000000000000000000000000fff00001fe000000000000000000000000000000000000000000000000000000e07001ffc1e0f1
  | 0, 6 => 0x7ffe39c11f0e00000000000000000000000000000000000000000000000000007001c000000000000000000000000000000000000000000000000000000000e00fe000000700000000000000000000000000000000000000000000000000001c0e180000f800000000000000000000000000000000000000000000000000000381c601cee73600000000000000000000000000000000000000000000000000e00fe00000ff0000000000000000000000000000000000000000000000000000e381e607cee73600000000000000000000000000000000000000000000000000e00fe03e000000
  | 0, 7 => 0xe000003e00000000000000000000000000000000000000000000000000000000fff0003e0e000000000000000000000000000000000000000000000000000000fff01fffff003f0000000000000000000000000000000000000000000000000003f007ffffffff00000000000000000000000000000000000000000000000000e38fe63e0effc6000000000000000000000000000000000000000000000000000071c1c000070000000000000000000000000000000000000000000000000000fc0ff800000000000000000000000000000000000000000000000000000000001c0e1801f00000
  | 0, 8 => 0xfc00003ff00000000000000000000000000000000000000000000000000000001fffffc1ffffff00000000000000000000000000000000000000000000000000000ffe0000ffff00000000000000000000000000000000000000000000000000007001c00000000000000000000000000000000000000000000000000000000000000039c0e0f000000000000000000000000000000000000000000000000000fff0000000ffff00000000000000000000000000000000000000000000000000fffe183ffff838000000000000000000000000000000000000000000000000001c000001f00000
  | 0, 9 => 0xe000003e00e0c000000000000000000000000000000000000000000000000000e070003e00000000000000000000000000000000000000000000000000000000fc0e380630180800000000000000000000000000000000000000000000000000e07001fe0000000000000000000000000000000000000000000000000000000003fe07c00ff80700000000000000000000000000000000000000000000000000ffffe03fffffc0000000000000000000000000000000000000000000000000001c01e7c1f007c7000000000000000000000000000000000000000000000000001c0e1800000000
  | 0, 10 => 0xe000003e0000c0000000000000000000000000000000000000000000000000000381c6380ee7c6000000000000000000000000000000000000000000000000000381c63ff1f8f900000000000000000000000000000000000000000000000000fffff800000000000000000000000000000000000000000000000000000000001f801e383ee0ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffc000ffff00000000000000000000000000000000000000000000000000e00fe001ff003f
  | 0, 11 => 0x1c0e0300000000000000000000000000000000000000000000000000000000039c1e0f100000000000000000000000000000000000000000000000000ffffffc1f0f838000000000000000000000000000000000000000000000000001c0e180000000000000000000000000000000000000000000000000000000000e380003e0e0000000000000000000000000000000000000000000000000000001fffffc1ffffff00000000000000000000000000000000000000000000000000ff8ffe063e1f0e00000000000000000000000000000000000000000000000000e00fe03e000700
  | 0, 12 => 0xe00ff83e00fff800000000000000000000000000000000000000000000000000fc0ff801f0f83800000000000000000000000000000000000000000000000000007001f9c1e0f100000000000000000000000000000000000000000000000000000fe60000ffc600000000000000000000000000000000000000000000000000e00fe03fc0fff000000000000000000000000000000000000000000000000000000fffc000ffff000000000000000000000000000000000000000000000000001ff01fc1ff003f
  | 0, 13 => 0xff8ffe3fffffff00000000000000000000000000000000000000000000000000fff019ffff003900000000000000000000000000000000000000000000000000e07fe1ffc1fff1000000000000000000000000000000000000000000000000000000003800e0c000000000000000000000000000000000000000000000000000fff007ffff000700000000000000000000000000000000000000000000000000fff0063fff0006000000000000000000000000000000000000000000000000000000003fffffff000000000000000000000000000000000000000000000000001ff001c1ff0031
  | 0, 14 => 0x7001c1c0e03000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000fc0ff83e00ffc000000000000000000000000000000000000000000000000000fff001c000000000000000000000000000000000000000000000000000000000fc7e39c000000000000000000000000000000000000000000000000000000000007001f9c10000000000000000000000000000000000000000000000000000001fffdfc00e0706
  | 0, 15 => 0xffe0000ffff00000000000000000000000000000000000000000000000000e07001fe00000000000000000000000000000000000000000000000000000000fff01fffff000000000000000000000000000000000000000000000000000000e3ffe7c00e070600000000000000000000000000000000000000000000000000e00fe03e00ffff00000000000000000000000000000000000000000000000000fff001ffff00000000000000000000000000000000000000000000000000000000700039c1000000000000000000000000000000000000000000000000000000000ffe00001f0e
  | 1, 0 => 0xffffffc6301808000000000000000000000000000000000000000000000000000381c63fffffff000000000000000000000000000000000000000000000000000000003ff1f8f9000000000000000000000000000000000000000000000000001c7e19c1f0f83800000000000000000000000000000000000000000000000000ff8ffe000e07060000000000000000000000000000000000000000000000000000000039f1f8f9000000000000000000000000000000000000000000000000000381c600000000000000000000000000000000000000000000000000000000001c7e19c0000000
  | 1, 1 => 0xfffffffe00ffc000000000000000000000000000000000000000000000000000ffffffc63e1f0e00000000000000000000000000000000000000000000000000038fc6000eff0600000000000000000000000000000000000000000000000000ffffffc00e000000000000000000000000000000000000000000000000000000fff1c63fff070600000000000000000000000000000000000000000000000000038000000e0000000000000000000000000000000000000000000000000000001ff01fc000000000000000000000000000000000000000000000000000000000ffffffc0000706
  | 1, 2 => 0xff8ffe3ffefffe00000000000000000000000000000000000000000000000000fff0003fff000000000000000000000000000000000000000000000000000000e07fe1c000070000000000000000000000000000000000000000000000000000fffffffe0effc60000000000000000000000000000000000000000000000000003f1c7f9cfe7f700000000000000000000000000000000000000000000000000000fe1c000fff100000000000000000000000000000000000000000000000000ffffffc1feff3e00000000000000000000000000000000000000000000000000fffffff9c1e0f1
  | 1, 3 => 0xe07fe1c000000000000000000000000000000000000000000000000000000000ffffffc03e000e00000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000ffffffc00e0006000000000000000000000000000000000000000000000000000000003fffffff00000000000000000000000000000000000000000000000000e38fe60000000000000000000000000000000000000000000000000000000000ffffffc000070000000000000000000000000000000000000000000000000000fff001ffffe0f1
  | 1, 4 => 0xe07001c000000000000000000000000000000000000000000000000000000000fff0183fff003800000000000000000000000000000000000000000000000000e070003e000000000000000000000000000000000000000000000000000000000001c00000070000000000000000000000000000000000000000000000000000fffff83ffffff800000000000000000000000000000000000000000000000000007001c0000000000000000000000000000000000000000000000000000000001f801e003e000e00000000000000000000000000000000000000000000000000fff0003fff0000
  | 1, 5 => 0x3f1c7c000000000000000000000000000000000000000000000000000000000fff001ffff00c10000000000000000000000000000000000000000000000000003f001c00e000000000000000000000000000000000000000000000000000000fff1c7c00e0706000000000000000000000000000000000000000000000000000000003ffff8ff00000000000000000000000000000000000000000000000000007001fff1f8f900000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000e00fe000000000
  | 1, 6 => 0xfff021ffff00c1000000000000000000000000000000000000000000000000000000003e0f07c700000000000000000000000000000000000000000000000000007001f80100c100000000000000000000000000000000000000000000000000e00fe03e00ffc0000000000000000000000000000000000000000000000000001ff01fc1ff000000000000000000000000000000000000000000000000000000e07fe1fe00ffc00000000000000000000000000000000000000000000000000000000001ff003f00000000000000000000000000000000000000000000000000e07021fe0100c1
  | 1, 7 => 0xff80000fff800000000000000000000000000000000000000000000000000e00fe63e00ffc600000000000000000000000000000000000000000000000000fff001ffff003100000000000000000000000000000000000000000000000000ffffffc63e000000000000000000000000000000000000000000000000000000007001f800e0c0000000000000000000000000000000000000000000000000001c7019c1f1003900000000000000000000000000000000000000000000000000fff001c00e000000000000000000000000000000000000000000000000000000ffffe63fffffc6
  | 1, 8 => 0xfff0003fff003f00000000000000000000000000000000000000000000000000000fde0000ff3e0000000000000000000000000000000000000000000000000003f007c00f0007000000000000000000000000000000000000000000000000000001e7c00007c7000000000000000000000000000000000000000000000000001c7e19c00000000000000000000000000000000000000000000000000000000000000039c0e0f000000000000000000000000000000000000000000000000000e000003e00000000000000000000000000000000000000000000000000000000ffffffc00f0007
  | 1, 9 => 0x3fffe0f1000000000000000000000000000000000000000000000000001ff01fc1ff003f000000000000000000000000000000000000000000000000001c0e1839f0f8f800000000000000000000000000000000000000000000000000007001f9f1f8f900000000000000000000000000000000000000000000000000ffffffc0001f0e000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000007fffc000ffff00000000000000000000000000000000000000000000000000ff8ffe063e1f0e
  | 1, 10 => 0xe38fe6000e070600000000000000000000000000000000000000000000000000e00fe03e00ffc000000000000000000000000000000000000000000000000000fff01e3fff000e00000000000000000000000000000000000000000000000000ffffffffff070600000000000000000000000000000000000000000000000000fff000000e000000000000000000000000000000000000000000000000000000ffffffc6001f0000000000000000000000000000000000000000000000000000007e01f9c1f8f100000000000000000000000000000000000000000000000000000fffc000ffc0
  | 1, 11 => 0xe001e03e0007c000000000000000000000000000000000000000000000000000e381e6060e0706000000000000000000000000000000000000000000000000000381c6000e070600000000000000000000000000000000000000000000000000000fffc000ffff00000000000000000000000000000000000000000000000000ffffffc60e070600000000000000000000000000000000000000000000000000fc0e183ff0f83800000000000000000000000000000000000000000000000000007001c000000000000000000000000000000000000000000000000000000000fffffff9f1f8f9
  | 1, 12 => 0x3ff1ffff00000000000000000000000000000000000000000000000000ffffffc030180800000000000000000000000000000000000000000000000000000e39c000f8f900000000000000000000000000000000000000000000000000ffffffc00e0706000000000000000000000000000000000000000000000000000381c639cfe7f700000000000000000000000000000000000000000000000000fffffff9cfe7f700000000000000000000000000000000000000000000000000e38fe63e00ffc000000000000000000000000000000000000000000000000000ffffffc00e0706
  | 1, 13 => 0x1c7001f9f1e0f100000000000000000000000000000000000000000000000000fc0e3806301808000000000000000000000000000000000000000000000000000000003fc1fff100000000000000000000000000000000000000000000000000e00e203e00f8c000000000000000000000000000000000000000000000000000e000003e000000000000000000000000000000000000000000000000000000000000003ff0fff800000000000000000000000000000000000000000000000000e00ffe3e00ffce00000000000000000000000000000000000000000000000000007001c1c10031
  | 1, 14 => 0x1c7e19c1f0f83800000000000000000000000000000000000000000000000000fffe19fffff8f900000000000000000000000000000000000000000000000000e381c63e0e0706000000000000000000000000000000000000000000000000001fffdff9ffffff000000000000000000000000000000000000000000000000001f8fde000e070600000000000000000000000000000000000000000000000000038006000e000600000000000000000000000000000000000000000000000000fffe1801f0f8380000000000000000000000000000000000000000000000000000000039cfe7f7
  | 1, 15 => 0xe3ffe7ffcffff7000000000000000000000000000000000000000000000000001c0e1800301808000000000000000000000000000000000000000000000000001f81c601fe070600000000000000000000000000000000000000000000000000fff0003fffe03000000000000000000000000000000000000000000000000000ffffffffffffc000000000000000000000000000000000000000000000000000ffffffc1f00000000000000000000000000000000000000000000000000000000071c1f9c1e7f100000000000000000000000000000000000000000000000000fffffffe000000
  | 2, 0 => 0xffffffffffe0f1000000000000000000000000000000000000000000000000001f8fde01f0f838000000000000000000000000000000000000000000000000001c001801f00038000000000000000000000000000000000000000000000000001c0e1801f0f83800000000000000000000000000000000000000000000000000fc7ff9fff1fff900000000000000000000000000000000000000000000000000ff8000063e000000000000000000000000000000000000000000000000000000000fffc000000000000000000000000000000000000000000000000000000000ffffe1fffffff1
  | 2, 1 => 0xfffffffff0fff8000000000000000000000000000000000000000000000000001c0fd801f0ff3800000000000000000000000000000000000000000000000000e00fe006001f0000000000000000000000000000000000000000000000000000000001c000e0f100000000000000000000000000000000000000000000000000007001f9c1e0f1000000000000000000000000000000000000000000000000000001c60000070600000000000000000000000000000000000000000000000000e07fe1fe00ffc000000000000000000000000000000000000000000000000000ffffffc000f800
  | 2, 2 => 0xfffffffffff838000000000000000000000000000000000000000000000000000381c6000e07060000000000000000000000000000000000000000000000000003f001f9cfe0f100000000000000000000000000000000000000000000000000ffffffffc1fff100000000000000000000000000000000000000000000000000e3f1e7c000000000000000000000000000000000000000000000000000000000fc70003ff10000000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000000fff1c63fff0000
  | 2, 3 => 0x3f1c639cf070600000000000000000000000000000000000000000000000000fffe183fff0000000000000000000000000000000000000000000000000000001c7e1839f1f83800000000000000000000000000000000000000000000000000000000000e0706000000000000000000000000000000000000000000000000000000003e00ffc000000000000000000000000000000000000000000000000000ffffde3fffff3e00000000000000000000000000000000000000000000000000e3f0003e0f000000000000000000000000000000000000000000000000000000fff1c7ffffe7f7
  | 2, 4 => 0xfff1c6000e0706000000000000000000000000000000000000000000000000001f8e1801fef83800000000000000000000000000000000000000000000000000000e180000f8380000000000000000000000000000000000000000000000000000000001f0f838
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf2d9427eeb755300000000000000000000000000000000000000000000000000f24fe13ea8ffc0000000000000000000000000000000000000000000000000006ff7ffeb5fafff0000000000000000000000000000000000000000000000000020d26378c3e1d300000000000000000000000000000000000000000000000000f249003ea85400000000000000000000000000000000000000000000000000009d2e9c95f4fa3c000000000000000000000000000000000000000000000000004b95d64a5f2f5f0000000000000000000000000000000000000000000000000024f26be943a1f3
  | 0, 1 => 0xb46a29b5a0d0a000000000000000000000000000000000000000000000000000fff9003fff540000000000000000000000000000000000000000000000000000dfbfdedfffff7f000000000000000000000000000000000000000000000000002df6ffe957abff000000000000000000000000000000000000000000000000009dbededdf7fb7f000000000000000000000000000000000000000000000000000006ffc000abff0000000000000000000000000000000000000000000000000024f26be943a1f3000000000000000000000000000000000000000000000000000db49ec1570a3f
  | 0, 2 => 0x90424843215300000000000000000000000000000000000000000000000000624121220804800000000000000000000000000000000000000000000000000090080014a05000000000000000000000000000000000000000000000000000000db01ec157003f000000000000000000000000000000000000000000000000006ff7ffeb5fafff0000000000000000000000000000000000000000000000000024f26bf9c3e1f30000000000000000000000000000000000000000000000000062d1636a0b05c300000000000000000000000000000000000000000000000000f24b613ea8f5c0
  | 0, 3 => 0x4b93298a5f84a0000000000000000000000000000000000000000000000000002944b520542a9c00000000000000000000000000000000000000000000000000bdfefffdf7fbff00000000000000000000000000000000000000000000000000ffffffe10080a000000000000000000000000000000000000000000000000000ff6ffdbffcfebc00000000000000000000000000000000000000000000000000f24b613ea8d4800000000000000000000000000000000000000000000000000024f26be10080a000000000000000000000000000000000000000000000000000ffffffeb5fafff
  | 0, 4 => 0x4625c88b082f6000000000000000000000000000000000000000000000000000ffffffeb5fafff00000000000000000000000000000000000000000000000000ff6ffdbffcfffc00000000000000000000000000000000000000000000000000fff9003fa8540000000000000000000000000000000000000000000000000000db0d9416bc5e0c00000000000000000000000000000000000000000000000000ff6ffdab5caffc00000000000000000000000000000000000000000000000000900e8014a0fa0000000000000000000000000000000000000000000000000000fffb6bfffff5f3
  | 0, 5 => 0xf6f9003feb540000000000000000000000000000000000000000000000000000ffffffe10080a000000000000000000000000000000000000000000000000000dfb9001fff5400000000000000000000000000000000000000000000000000009d2e9c8b0b8563000000000000000000000000000000000000000000000000000994d648572b5f000000000000000000000000000000000000000000000000000006e10000abc000000000000000000000000000000000000000000000000000fff9003fff540000000000000000000000000000000000000000000000000000f6fb6bffebf5f3
  | 0, 6 => 0x24f49439c34a0c000000000000000000000000000000000000000000000000002df6ffe154aabc00000000000000000000000000000000000000000000000000f24fe12a08afc0000000000000000000000000000000000000000000000000009d2e9c95f4fa3c000000000000000000000000000000000000000000000000004fb7dedbdfef7f00000000000000000000000000000000000000000000000000f24fe13ea8ffc00000000000000000000000000000000000000000000000000046230893c8e43000000000000000000000000000000000000000000000000000f24fe13ea8d480
  | 0, 7 => 0xfb4d943efc7e1c00000000000000000000000000000000000000000000000000fff9003fff540000000000000000000000000000000000000000000000000000fff91effff543f000000000000000000000000000000000000000000000000000090025eff7f5f00000000000000000000000000000000000000000000000000fbdff77effffdf0000000000000000000000000000000000000000000000000066f7ebeb08afe000000000000000000000000000000000000000000000000000ff6ffda10080a0000000000000000000000000000000000000000000000000009d2e9c95f4fa3c
  | 0, 8 => 0xff69003ffc5400000000000000000000000000000000000000000000000000000db6ffc157abff0000000000000000000000000000000000000000000000000000049400000a0c0000000000000000000000000000000000000000000000000024f26be90381e30000000000000000000000000000000000000000000000000024f26bf9c3e1f300000000000000000000000000000000000000000000000000fff90021002b5f00000000000000000000000000000000000000000000000000ffff9cbffffe3c000000000000000000000000000000000000000000000000009d280015f45000
  | 0, 9 => 0xf24b613ea8f5c000000000000000000000000000000000000000000000000000f6f9003feb5400000000000000000000000000000000000000000000000000009098424c63315300000000000000000000000000000000000000000000000000f6fb6bffebf5f300000000000000000000000000000000000000000000000000909e8254a3fa0300000000000000000000000000000000000000000000000000ffffe13fffffc0000000000000000000000000000000000000000000000000009d286355f451c3000000000000000000000000000000000000000000000000009d2e9c8154aa3c
  | 0, 10 => 0xf249613ea855c0000000000000000000000000000000000000000000000000006bd7f77adfefdf000000000000000000000000000000000000000000000000004b95d654a0500000000000000000000000000000000000000000000000000000fffffda10080a0000000000000000000000000000000000000000000000000002942753894e1cc00000000000000000000000000000000000000000000000000246269a10080a00000000000000000000000000000000000000000000000000024f6ffe943abff00000000000000000000000000000000000000000000000000f24fe12057809f
  | 0, 11 => 0x4220891c0e0300000000000000000000000000000000000000000000000000000000018c3615300000000000000000000000000000000000000000000000000fffffff5f4fabc000000000000000000000000000000000000000000000000009d2e9c8100802000000000000000000000000000000000000000000000000000fbd9003eff5400000000000000000000000000000000000000000000000000000db49ec1572b7f00000000000000000000000000000000000000000000000000db0d94063c1e0c00000000000000000000000000000000000000000000000000f24fe13ea8ffc0
  | 0, 12 => 0x9049400542a1c00000000000000000000000000000000000000000000000000f24ffdbea8fffc00000000000000000000000000000000000000000000000000ff6ffdb5f4fabc000000000000000000000000000000000000000000000000002df6fff9d7ebff000000000000000000000000000000000000000000000000000006f74000abdf00000000000000000000000000000000000000000000000000f66fe9bfe8fff00000000000000000000000000000000000000000000000000000026bc00081e30000000000000000000000000000000000000000000000000004b00ac1030023
  | 0, 13 => 0xdb0d941eff7f5f00000000000000000000000000000000000000000000000000fff908bfff542000000000000000000000000000000000000000000000000000f6ffebffebfff3000000000000000000000000000000000000000000000000002042613880e1c000000000000000000000000000000000000000000000000000fff9027fff540300000000000000000000000000000000000000000000000000fff9167fff541f000000000000000000000000000000000000000000000000000000001eff7f5f000000000000000000000000000000000000000000000000000db00ac1570033
  | 0, 14 => 0x24f26bf9c3e1f300000000000000000000000000000000000000000000000000ffffffffffd4a000000000000000000000000000000000000000000000000000fff9002100000000000000000000000000000000000000000000000000000000ff6ffdbfa8ffe000000000000000000000000000000000000000000000000000fffb6be10080a000000000000000000000000000000000000000000000000000b46a29a10080a00000000000000000000000000000000000000000000000000024f26bf9c3e1f300000000000000000000000000000000000000000000000000ffffffeb5fafff
  | 0, 15 => 0x49400002b5f00000000000000000000000000000000000000000000000000f6fb6bffa8d4a000000000000000000000000000000000000000000000000000fff91effff542000000000000000000000000000000000000000000000000000ffffffeb5fafff00000000000000000000000000000000000000000000000000f24fe13ea8ffdf00000000000000000000000000000000000000000000000000fffb6bffffd4a00000000000000000000000000000000000000000000000000024f00039c340000000000000000000000000000000000000000000000000000000049400000a0c
  | 1, 0 => 0xffffffe52090a0000000000000000000000000000000000000000000000000004b95d65eff7f5f0000000000000000000000000000000000000000000000000000000014a0500000000000000000000000000000000000000000000000000000bdfefffdf7fbff00000000000000000000000000000000000000000000000000db0d94021c0e0c000000000000000000000000000000000000000000000000000000001cf77b5f000000000000000000000000000000000000000000000000004b95d64000000000000000000000000000000000000000000000000000000000bdfeffe10080a0
  | 1, 1 => 0xffffffffa8ffe000000000000000000000000000000000000000000000000000ffffffe73c9eac00000000000000000000000000000000000000000000000000db9fd65effff5f00000000000000000000000000000000000000000000000000ffffffeb5f84a000000000000000000000000000000000000000000000000000fffdd67fff7f5f000000000000000000000000000000000000000000000000004b91000a5f0400000000000000000000000000000000000000000000000000000db01ec100002000000000000000000000000000000000000000000000000000ffffffe100abff
  | 1, 2 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fff9427fff755300000000000000000000000000000000000000000000000000f6ffebeb4baff300000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000006ff7fffbdfefff000000000000000000000000000000000000000000000000000006ebc000abf300000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffffff9c3e1f3
  | 1, 3 => 0xf6ffebe10080a000000000000000000000000000000000000000000000000000ffffffe11480ac00000000000000000000000000000000000000000000000000ffffffe154aabc00000000000000000000000000000000000000000000000000ffffffe15780bf000000000000000000000000000000000000000000000000000000001eab554300000000000000000000000000000000000000000000000000fbdff76000808000000000000000000000000000000000000000000000000000ffffffeb08afe000000000000000000000000000000000000000000000000000fffb6bfffff5f3
  | 1, 4 => 0xf6fb6be10080a000000000000000000000000000000000000000000000000000fff91cbfff543c00000000000000000000000000000000000000000000000000f6f9003fa85400000000000000000000000000000000000000000000000000004205c00a082f4000000000000000000000000000000000000000000000000000fffffdbffffffc000000000000000000000000000000000000000000000000002df6ffe10080a0000000000000000000000000000000000000000000000000000900140014000c00000000000000000000000000000000000000000000000000fffd943fff7e1c
  | 1, 5 => 0x6ff7ffe10080a000000000000000000000000000000000000000000000000000fff9637fff55c3000000000000000000000000000000000000000000000000006ff36beb5f84a000000000000000000000000000000000000000000000000000ffffffeb5fafff0000000000000000000000000000000000000000000000000000000014f7501f0000000000000000000000000000000000000000000000000024f26bfde3f1f300000000000000000000000000000000000000000000000000ffffffe943a1f300000000000000000000000000000000000000000000000000f24fe120008080
  | 1, 6 => 0xfff9213fff5480000000000000000000000000000000000000000000000000000000000a0b05430000000000000000000000000000000000000000000000000020d063680301c300000000000000000000000000000000000000000000000000fb4ff53efcffdc000000000000000000000000000000000000000000000000000db01ec157002000000000000000000000000000000000000000000000000000f6ffebffebfff3000000000000000000000000000000000000000000000000000000000057001f0000000000000000000000000000000000000000000000000020402120000080
  | 1, 7 => 0x6fd8000abfc00000000000000000000000000000000000000000000000000f24ff77ea8ffdf00000000000000000000000000000000000000000000000000fff90affff543300000000000000000000000000000000000000000000000000ffffffe73c94a00000000000000000000000000000000000000000000000000024f26bf9c3e1f3000000000000000000000000000000000000000000000000000420088100002000000000000000000000000000000000000000000000000000fffb6beb5fa5f300000000000000000000000000000000000000000000000000fffff77fffffdf
  | 1, 8 => 0xfff9003fff541f000000000000000000000000000000000000000000000000000006dec000ab7f000000000000000000000000000000000000000000000000000090024003000300000000000000000000000000000000000000000000000000000063400001c300000000000000000000000000000000000000000000000000bdfeffe957abff00000000000000000000000000000000000000000000000000246269b9c0e1f000000000000000000000000000000000000000000000000000fb49003efc540000000000000000000000000000000000000000000000000000ffffffe10380a3
  | 1, 9 => 0x1eff7553000000000000000000000000000000000000000000000000000d201c8114002c00000000000000000000000000000000000000000000000000bd6efdbdf4fbfc0000000000000000000000000000000000000000000000000024f26bfdf7fbff00000000000000000000000000000000000000000000000000ffffffe1008aac0000000000000000000000000000000000000000000000000000000000002b5f0000000000000000000000000000000000000000000000000024f6ffe100abff00000000000000000000000000000000000000000000000000d2090006281400
  | 1, 10 => 0xfbdff76a5fafdf00000000000000000000000000000000000000000000000000f2dfe37eebffd300000000000000000000000000000000000000000000000000fff9143fff540c00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fff9002b5f040000000000000000000000000000000000000000000000000000ffffffe7289ea000000000000000000000000000000000000000000000000000b4feebfde3fbf3000000000000000000000000000000000000000000000000000006ffc000abe0
  | 1, 11 => 0x6241612a0805c00000000000000000000000000000000000000000000000000042010002080400000000000000000000000000000000000000000000000000004b0594021c0e0c000000000000000000000000000000000000000000000000000006bd80008aac00000000000000000000000000000000000000000000000000ffffffe30884a000000000000000000000000000000000000000000000000000ff6f9cbffcfe3c00000000000000000000000000000000000000000000000000246229a10080a000000000000000000000000000000000000000000000000000fffffffdf7fbff
  | 1, 12 => 0x14a07b5f00000000000000000000000000000000000000000000000000ffffffe5349aac00000000000000000000000000000000000000000000000000000229800080a000000000000000000000000000000000000000000000000000ffffffe31c8eac000000000000000000000000000000000000000000000000004b95d65adf6f5f00000000000000000000000000000000000000000000000000fffffffbdfefff00000000000000000000000000000000000000000000000000fbdff77ea8ffc000000000000000000000000000000000000000000000000000ffffffeb0b85e3
  | 1, 13 => 0xbdfa6bfdf7f1f30000000000000000000000000000000000000000000000000090080004201000000000000000000000000000000000000000000000000000000000001eeb7f5300000000000000000000000000000000000000000000000000b04a2134a0d08000000000000000000000000000000000000000000000000000f2d9003eeb5400000000000000000000000000000000000000000000000000000000001efc7f5c00000000000000000000000000000000000000000000000000f24ff53ea8ffcc0000000000000000000000000000000000000000000000000004b00ac1430033
  | 1, 14 => 0xbdfefff5f4fabc00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fbddd67eff7f5f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000dfbfdecb5faf7f000000000000000000000000000000000000000000000000000990164057001f00000000000000000000000000000000000000000000000000ffff9cb5f4fa3c000000000000000000000000000000000000000000000000000000001adf6f5f
  | 1, 15 => 0xffffffffffffff00000000000000000000000000000000000000000000000000990c9404341a0c00000000000000000000000000000000000000000000000000dfbdd65fff7f5f00000000000000000000000000000000000000000000000000fffb08bffff43000000000000000000000000000000000000000000000000000ffffffffffffe000000000000000000000000000000000000000000000000000fffffff5f4d0a00000000000000000000000000000000000000000000000000066f7ebfbcbeff300000000000000000000000000000000000000000000000000ffffffffa8d4a0
  | 2, 0 => 0xfffffffffff5f300000000000000000000000000000000000000000000000000dfbfded5f4fa3c000000000000000000000000000000000000000000000000000d201c8154003c00000000000000000000000000000000000000000000000000942a0895a0d02000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000db0900063c1400000000000000000000000000000000000000000000000000000006ffc00080a000000000000000000000000000000000000000000000000000ffffebfffffff3
  | 2, 1 => 0xfffffffffcfffc00000000000000000000000000000000000000000000000000df2fdc9ffcff7c00000000000000000000000000000000000000000000000000d20d8006281e000000000000000000000000000000000000000000000000000000026bc000a1f300000000000000000000000000000000000000000000000000246229b180c0a0000000000000000000000000000000000000000000000000000004d640002b5f00000000000000000000000000000000000000000000000000f6ffebffa8ffe000000000000000000000000000000000000000000000000000fffffff5a0faa0
  | 2, 2 => 0xfffffffffffebc000000000000000000000000000000000000000000000000004291424a0b0543000000000000000000000000000000000000000000000000006ff36bfbdfe5f300000000000000000000000000000000000000000000000000ffffffffebfff30000000000000000000000000000000000000000000000000062d1636000008000000000000000000000000000000000000000000000000000b4680035a05000000000000000000000000000000000000000000000000000000000001eff540000000000000000000000000000000000000000000000000000fffdd67fff5400
  | 2, 3 => 0x6ff5d67bdf6f5f00000000000000000000000000000000000000000000000000ffff9cbfffd42000000000000000000000000000000000000000000000000000bdfe9cbdf7fa3c000000000000000000000000000000000000000000000000000000000a5f2f5f000000000000000000000000000000000000000000000000000000001ea87f4000000000000000000000000000000000000000000000000000ffffdeffffff7f0000000000000000000000000000000000000000000000000062d1002a0b040000000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 4 => 0xfffdd66b5f2f5f00000000000000000000000000000000000000000000000000dfbf9c9ffffe3c0000000000000000000000000000000000000000000000000000069c8000aa3c0000000000000000000000000000000000000000000000000000000014f47a1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 292 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 292 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 292 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 292 then wireAt i else 0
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
  | 4 => 7
  | 5 => 50
  | 6 => 442
  | 7 => 366
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcdb1ad68c7f51fe6c00d8bb63941989a327eb7fc2f137748155abb53
  | 5, 0 => 0xff788d34f8815fb5ee73a27de9d3da16e00e4f8bdddd82e9ddc18ea1dd214f8cd95b9ca0d7c5c9edd5e02e39d4c4164cd4472155ca150a53bfc70665ba2417abb7d09d51ad2834c0a07dc7c79edcba919d48dae7986541a08f67c94b8d4fa94f8c5a64d588208d10860ee883846c8a40832187fd815c3f34739e6a036e5985e65e724b145965dfe351aa058439d325bb36dea153339357ef337f57cb2dc7d5cc2ab6ddc22a9abeb7256a9c8c2422555d235f31151c8188da171f6d510d79c1750a11b32f00de221b
  | 6, 0 => 0x20f0ba561fe205301fbbaa661e68e75a1db48e521d7550671ba8fd461b30be7f1a6143091a3d0b5f19b9c868185e1bcc178f9dc8178028051765f31f175f8857170d28fa16e53d671658ec56163ccd4b15ead3ea15c00e1e149a449b146dd67814498cb913e23a6c13b13c8e12ded9d71274662d11418fe410ee96650f90e7c10f886e6d0ed48efb0eccb7400e96301c0d8687440d0994b80ce919930cd408630c5be1980c5373540b760dc10ab5165e0a5a9dcf09c80e50088b9c37073439a606e4120e06b6b95906a5dad8068dc3d406533b1405ecc2ee058d1e990567fa510524aa2c05205a4f04675516043aed2d03ca4ac60330b353022760e601eda1a0
  | 6, 1 => 0x454771924421a80f43c40c8d43bdc42543a4ce57433fa33f4307d930424e8253417c5d424103154f40fb2d0a3fa021c53f8b2cfe3f313b653f0b3c833ebf5c103e51fe3b3de6e0fa3da13db43d86d6683d7b1e3a3cc117773c5d338d3b9858393b2a790d3ac6befb3ab9c1273aaa9ff039c18569395f96ae390d0b5438d4e1af380ca0353727423436d1397b33f54673336f124e32db49ce2f4894ad2ea6c05d2d6ecb4f2c5e54df2c25485b2c05dd8b2baecc1d2b86dbb52b42fd002ae33e892ad82ba32ac299d12a72c5ea2a4abc0b29c9f84529c4b9f8298caa25294cfc672858b90326b8bfe5264570c025eb7b9e253f8be523a8da9422fc9bdb21d6d258
  | 6, 2 => 0x6694b15365a519ba64f83f6464ef0a7e648c061364570b4263e8e7d0632c349263274522628d2c46628562b161e56e925f71edf25f3c4a0f5e656a0e5e199a5c5df3c6e45d9e8de65c321ee75bfa05395bbb23a85b0b3ef55a75721d5a2cc3f45a1f1dbf59c52086599395ba57bff5915745e0fb56b92673564bdcd35586900f556a710454f6b5bf549d984f5444f88953970991520d5c2451f4736e515ad697514d96cf50e48275506d52fe4ed591294ecd1a174e2ee3624d168c354ccd68b54c70991f4b8302974b225d2b4a974fec4a4282984a19e0d649ee7a49499b5245482f817747ed9aea47a969a6479899714741da7546f8474e466a846245701e22
  | 6, 3 => 0x89e9d6fb8972fedf8962f7d088d6051288d133a788b703e6880cdd5b84689b4d83e1371583ae4b3c836e2af58341e6cc83083064828431898268127e819b4b088192eb99803be9a37f5b88137e76a0da7e1c26677d9e80da7d39201b7d05f6f57b4daf147acc2fde7a92b2b77a2269da79cd3ffc794f6d0278b94480788ff4d6787c20127854385f76c3c046764d3db575d6a32675151b74744fee3073fbe2cc737c6a24736c3eab72b3d5a271fe05ed71c71b6c71a8d4f06ff442ca6fd348336fa458616ee8d5556ed9c95b6e37ac586cd020406c9f13a56c5e9d666c55d0e46a7ef1cf6a62d2c46a498d1169904ec969749347689495456866d1d3680a94f0
  | 6, 4 => 0xb749d50ab6187b80b574c2ceb3667e10b34b2de9b2a00218b25bf2acb160e5e2b0f756bdb0b62913b04cf30cb03b1c5fafd73875af81c9c5af58ea2faeec9bcaaeb1faadadd5ff5eadba091dad209d4facd99b96ac207a85ac0d8531abd3209dab94a992aa939139aa4ba25ea99125dda97755a4a95a76f5a8cc5a0fa70aed3fa62bfff7a406231da24d3e86a204a7329f2bfd249e6e1c509dccd3d09c6f54319b6b0af29b27740c9aa6da7197f220639794217296bc370a956cd1a794fb60b6942d0a4994135e45934f2dc491d301e1902d5b0c8fe727818fd743568fd508d38f8431c68f7e12498e6a85208e26e5f78ce6acb38b7565708a7a9a9d8a4f9bed
  | 6, 5 => 0xdb2c04c2d926a0b9d8198015d6985041d628a4f4d454066cd43a869fd3ca8f6fd23889ebd2303464d11892ced000bef7cfd6e79ecfd29977cf6ae6fbcf352890ce6a62a9cdef7705cd7920afcd4d4423cd0d9aa2ccd7abf8cb7a0fdfcb4b1321ca2c216cca011952c9ac6cdec955416bc8b74ff0c89d7b8fc89415b1c80f6476c802f5cdc7e07e8ac6fa342cc6d23c35c5d3a1b6c56d3835c4af04e0c463bb14c4374b3ac3248b03c2d474bfc1fd94bec060a091bf625b31bf1a8222bebd2cbbbdbc8780bd575833bd15572dbc0e880fbbf07120bb9554cdbb6dafb8bb3f33fabb25780fbb095904ba5fe039b9720104b9653685b95247afb7c8f818b75e26bb
  | 6, 6 => 0xffa3c156fd93ab53fd82f821fd76da79fd66d916fc7d7b9efba0428cfad3ffe0facfb439f9a8b337f9963cc4f980b498f886c02cf760f6a9f62b4b74f61649e1f6045146f5f4fc2af5ece40cf56a71faf54e52eff36d449cf34bcd0cf3498f0ef1d10e6ff17f3cebf12bd3c4ef8bcdfbef6b2279eea08ed6ee12c54dec6f887bec5ed828ebb11d6beb1a9bc8e95e0499e85bc3b8e82e5b6fe6163b73e5ea3eaae59a4bdce526679de4db98e8e458c67ce4529733e3e26edde3963e6de319d0ffe2fd77ace2d0e57ee2a22ed1e1559b8fe0b0c46fdf712cc2dea4ce9ede3480bcdcc9e4eedba5c180
  | 7, 0 => 0x24c4815c23bebf212358f6eb22f2b3902232fccd21da3c20212bd532201138cd1dbf2e791c91f0b51c7f660e1b9b06e31b96e8611a28899f19e4b4771983ef5b19728323196926bf19570811194d07b418bc18ae18b98c20189246be186b8f5c17c2485d17a485a0167ebc1d161ad833159b56a6147387c813ec0a33131d3b54126595bb122bc8a90f88aeee0f52f7e70edcd7070ed96cbf0e62c7b30e5b66e90db3a33c0d359d660d31a8270c11c00d0c0c577e0b5d6d290ae68dfb0a5133e109c8d28f0879d88b07852a5a07540f080626d8910621f9fe05a02dba0544cdf6046cf47e0402104d03490f6b0346c6ec02f5fddb01dd076b0122554d002f4827
  | 7, 1 => 0x50d632f750c1bb7d50429db55015e3964f85907a4f2308104e31041e4e14e5134def43ed4d8180284d2f3c8a4cfebf194ca3de694c6505a34b8b4c2a4b550f714b36c4a049c137dd48be36e947e56217479295b9470ecdb24704685f46f3f1d646d9577145d1eda144efaef6448b58424488eff644333198417604ab4125de8a40fd5c89400015073f1911403e22f7d83d084ce73c5cd0913c05e1c63bbd9fd83b9517d93b8c25f93aefec3638495668375c328c3661bf25358f846f35895b043578c84e34d1c21a33513a60313507a630a941483092a0e22cf45da32cbbaac62aa95048292e66d928f2496d264ce74e257200952563fe19250869ae25029ba3
  | 7, 2 => 0x80b18522804dee4d7f2d59fd7dc3c7c37ac3e1087a5ac63379ff8fe979fc07f678ba6f2e75d4877f75a337076f1f7e7a6cb455396c96dad26bf88c416bee9c076bbf6b7e6986998d6941528868f8c50e6874221a67e36ec2679b211f6724e6de664a2e4d6640f86d6608c41364f109006430b85d62a89ff762125aeb61b0ce8d61279f2a603fd0126001d5a75fecffb25faaa4325eec2d245e4f53365e4e7aea5db7a25f5bcd8fcd5b8b47325b53dfd65ab5abb15a24f22f59bf3e13595bb8d458871ddb57c463485731eb8a56713ef9563d6c9d563a3637560409b255e7a0d654bb1162538ed0be5310cae852e2f8d7526f455b52652dd55164663951529dc4
  | 7, 3 => 0xaf99e6ccaf0a244eadf473f8ac584a90ab7128a0aa7319c3aa6baa8ba86c13e6a837e8f9a6ea9da8a6bea662a5dd0329a54349f0a5312b42a4a77657a42a80b8a4234630a3dc3944a3bebdf8a304b735a1f4e361a0e18795a07a6a93a022680c9e60f45a9deb9d439de491ff9dd97e959c0a3ca09bca85189b0e75849a79e24f99d4553f98fd6fd79839f57d97941ecf976de83c96f519d9967edfc8966e67f095feb81b94ffe11f9437159c93ffe5d5938d511f92a935379244de839242763791ffdd0791869cbe911bcb61909436918ff96af68a713de3878389bf87263362868acfaf85db428985cf5b4385a3bc0f84d2c175831991368302b3d68130b34b
  | 7, 4 => 0xdf1b03fdde7c5035dccedae9dc851221dc5b1b28dc06615adb7c6105db4ac3addb27b5cbda5e734eda067d68d982c8fbd95733d7d916e5cfd80e38fad7fdd228d7ca020fd7c3a15ed71460e3d6a4388cd5f72ec6d358ca24d2b37aa2d0657b73cea8ef3bcdc8ba32cad34aefca94fea2c9ad816cc90dcec6c87c4895c8357a45c708d5a6c68acfd0c629c73fc5ca4838c4cca2acc43bc065c3827a75c3101f35c1959e42c169a7a0c0a94172c09467eac08ae272c088584abfb0bb14bead66f1bb5f66ffba2b822dba11faf3b9daa94fb99fd817b97ac3e0b8b93da7b7aa7e56b6e02c80b275c1e6b19e29acb158ad0fb14a7c74b0bd8805b0316723afe37ca7
  | 7, 5 => 0xff33d146fee73185fee14d72febb539efe971ab2fd533e5bfd1304b1fcd4c3e5fbadfa39fba0a51cfaa3a2ccf9554771f9294428f8037aa5f75ba0adf542c7dcf303c3f4f29bf981f071128bf05ab396efb5a3deeee8ad45eeca28f2ee9b0dd6ee18b783ec58a0dbec01c0ebebf3dd49ebacd05deace13c6eaac3b0be9e3dfc4e9430aa7e8f3ed30e7baf5ffe7311744e5f93c5de50d18f3e45de151e4386609e3412cc1e1edd638e1df1b87e010dfbadf9a4d5adf35f6a6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc810000000000c810000000000c810000000000c8100000000000000000000000c810000000000c8100
  | 5, 0 => 0x10010300000000c810000000000c81000000000100103000000000000000000000000000000000000000000000000000000000000c810000000001001030000000000000000000000000000000000c81000000000000002000000000000000000000c8100000000010010300000000000000000000100103000000010010300000000000000000000100103000000010c10100000000c81000000000000000000000010c101000000010c101000000000000000000000000000000000100103000000000000200000000c8100
  | 5, 1 => 0xc8100000000010010300000000c8100000000010c1010000000000000000000010010300000000000000000000100103000000010c101000000010c10100000000000000000000000000000000000000000000000c8100000000010c1010000000000000000000010c1010000000000000
  | 6, 0 => 0x300000000000050000000000003000000000000500000000000050000000000003000000000000100000000000030000000000003000000000000000000000000040000000000003000000000000500000000000000000000000003000000000000400000000000010000000000002000000000000200000000000010000000000005000000000000200000000000000000000000002000000000000500000000000030000000000002000000000000100000000000000000000000004
  | 6, 1 => 0x100000000000020000000000001000000000000200000000000010000000000002000000000000300000000000010000000000002000000000000500000000000050000000000000000000000000200000000000040000000000003000000010010300000000000000000000000003000000000000100000001001030000000000003000000000000200000000000020000000000004000000000000500000000000020000000000002000000000000300000000000020000000000003000000000000200000000c8100
  | 6, 2 => 0xc81000000000100103000000000000400000000000030000000000001000000000000000000000c8100000000000000000000000000030000000000003000000010c101000000000000200000000000010000000000000000000000000500000000000020000000000005000000000000300000000000020000000000001000000000000500000000000040000000000003000000000000200000000c81000000000000004000000000000200000000000020000000000005000000000000300000000000020000000000002
  | 6, 3 => 0x20000000000002000000010010300000000000020000000000002000000000000000000001001030000000000001000000000000200000000000030000000000005000000000000400000000000030000000000004000000000000000000000000020000000000000000000000000200000000000010000000000000000000000000500000000000020000000000002000000000000200000000000050000000000001000000000000000000000000000000000000005000000000000200000000000030000000000000
  | 6, 4 => 0x100103000000000000400000000000030000000000003000000010c10100000000d010100000000000030000000000002000000000000000000000000030000000000005000000000000000000000000040000000000000000000010c10100000000000010000000000005000000000000100000000000050000000000000000000000000200000000000030000000000001000000000000200000000000050000000000002000000000000000000000000000000000100103000000000000500000000000000000000000001
  | 6, 5 => 0xc8100000000010c101000000000000100000000000000000000000002000000000000300000000000020000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000030000000000004000000000000200000000000000000000000003000000000000200000000000030000000000002000000000000100000000000020000000000003000000000000200000000000030000000000000000000000000300000000000050000000000000
  | 6, 6 => 0x30000000000005000000000000100000000000040000000000003000000000000000000000000010000000000001000000000000000000000000010000000000002000000000000200000000000050000000000003000000000000100000001001030000000000001000000000000300000000000050000000000001000000000000500000000000020000000000002000000000000000000000000000000000100103000000000000100000000000030000000000004000000000000200000000000000000000000002
  | 6, 7 => 0x300000000000020000000000002000000000000500000000000000000000000002000000000000000000000000050000000000003000000000000000000000000050000000000005000000000000000000000000010000000000000000000000000000000000000030000000000000000000000000200000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000200000000000020000000000003000000000000100000000c8100
  | 6, 8 => 0x1000000000000200000000000020000000000000000000000000400000000000000000000000000000000000000000000000c81000000000000000000000000000000000000000010000000000001000000000000000000000000040000000100103000000000000300000000c8100000000000000000000000c810000000000000030000000000000000000010c101000000000000000000000000020000000000005000000000000100000000000000000000000003000000000000200000000000010000000000002
  | 6, 9 => 0x3000000000000000000000000050000000000000000000000000000000000000000000000000001000000000000500000000000000000000000004000000010c101000000000000500000000000050000000000001000000000000500000000000010000000000003000000000000000000000000020000000000001000000000000500000000000030000000000000000000000000300000000000010000000000005000000000000400000000000050000000000003000000000000000000000000040000000000001
  | 6, 10 => 0x50000000000001000000000000400000000000050000000000000000000000000300000000000000000000000005000000000000100000000000040000000000000000000000000000000000000030000000000003000000000000300000000000000000000000003000000000000000000000000030000000000003000000000000400000000000000000000100103000000000000100000000000000000000100103000000000000500000000000050000000000004000000000000100000000000020000000000002
  | 6, 11 => 0x30000000100103000000010c101000000000000200000000000000000000000001000000000000400000000000030000000000000000000000000500000000000050000000000000000000000000100000000000010000000000003000000000000500000000000000000000000003000000000000200000000000010000000000002000000000000100000000000050000000000005000000000000000000000000020000000000003000000000000000000000000010000000000005000000010c1010000000000000
  | 6, 12 => 0x1000000000000100000000c81000000000000001000000000000100000000000030000000000001000000000000000000000000020000000000002000000000000000000000000000000000000003000000000000300000000000020000000000001000000000000500000000c810000000000000000000000000000000000000000500000000000030000000000000000000000000200000001001030000000000003000000010c1010000000000003000000000000300000000000010000000000000
  | 6, 13 => 0x400000000000000000000000001000000010010300000000000030000000000003000000000000300000000000000000000000001000000000000100000000000000000000000002000000000000200000000000000000000000002000000000000200000000000010000000000004000000000000100000001001030000000000005000000000000500000000000030000000000005000000010c101
  | 7, 0 => 0x50000000000001000000000000200000000000010000000000000000000000000200000000000030000000000002000000000000200000000000020000000000003000000000000000000000000050000000000000000000000000500000000000000000000000000000000000000200000000000000000000000002000000000000300000000000030000000000001000000000000000000000000020000000000002000000000000100000000000030000000000000000000000000000000000000040000000000003
  | 7, 1 => 0x20000000000001000000000000500000000000000000000000004000000000000300000000000020000000000000000000000000500000000000030000000000002000000000000000000000000020000000000004000000000000400000000000040000000000003000000000000000000000000050000000000000000000000000300000000000000000000000000000000000000500000000000040000000000005000000000000500000000000050000000000003000000000000500000000000000000000000005
  | 7, 2 => 0x10000000000005000000000000100000000000030000000000004000000000000000000000000010000000000001000000000000400000000000030000000000000000000000000200000000000050000000000003000000000000000000000000000000000000005000000000000000000000000020000000000004000000000000200000000000030000000000003000000000000100000000000000000000000004000000000000000000000000050000000000002000000000000100000000000030000000000001
  | 7, 3 => 0x50000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000200000000000030000000000002000000000000100000000000030000000000001000000000000100000000000050000000000003000000000000300000000000000000000000002000000000000100000000000030000000000005000000000000400000000000010000000000004000000000000300000000000030000000000003000000000000100000000000000000000000005
  | 7, 4 => 0x50000000000005000000000000500000000000040000000000000000000000000400000000000050000000000005000000000000300000000000010000000000002000000000000300000000000040000000000005000000000000100000000000050000000000005000000000000000000000000030000000000000000000000000100000000000030000000000004000000000000100000000000040000000000002000000000000200000000000010000000000001000000000000400000000000000000000000002
  | 7, 5 => 0x4000000000000000000000000050000000000000000000000000400000000000020000000000002000000000000400000000000020000000000000000000000000100000000000000000000000002000000000000200000000000010000000000003000000000000500000000000040000000000000000000000000300000000000000000000000000000000000000100000000000000000000000004000000000000200000000000010000000000005000000000000300000000000000000000000005
  | 7, 6 => 0x300000000000010000000000003000000000000500000000000030000000000002000000000000000000000000010000000000004000000000000300000000000010000000000003000000000000300000000000030000000000005000000000000500000000000050000000000000000000000000400000000000010000000000002000000000000400000000000030000000000002000000000000500000000000050000000000004000000000000100000000000000000000000003
  | 7, 7 => 0x40000000000002000000000000300000000000010000000000003000000000000400000000000000000000000001000000000000300000000000050000000000004000000000000200000000000000000000000001000000000000300000000000020000000000002000000000000500000000000050000000000002000000000000000000000000030000000000005000000000000200000000000020000000000000000000000000200000000000010000000000004000000000000000000000000000000000000003
  | 7, 8 => 0x10000000000004000000000000300000000000040000000000002000000000000500000000000050000000000001000000000000200000000000000000000000003000000000000300000000000050000000000001000000000000100000000000000000000000002000000000000300000000000000000000000002000000000000300000000000050000000000002000000000000400000000000010000000000003000000000000400000000000020000000000002000000000000200000000000050000000000004
  | 7, 9 => 0x40000000000004000000000000400000000000040000000000003000000000000200000000000020000000000001000000000000400000000000030000000000000000000000000200000000000050000000000001000000000000000000000000020000000000005000000000000400000000000050000000000005000000000000200000000000000000000000001000000000000000000000000030000000000005000000000000200000000000050000000000002000000000000000000000000010000000000004
  | 7, 10 => 0x4000000000000300000000000030000000000001000000000000100000000000030000000000003000000000000200000000000030000000000000000000000000300000000000000000000000002000000000000500000000000020000000000005000000000000000000000000020000000000001000000000000400000000000010000000000000000000000000200000000000040000000000003000000000000100000000000040000000000003000000000000200000000000030000000000003
  | 7, 11 => 0x30000000000002000000000000400000000000000000000000004000000000000300000000000030000000000002000000000000300000000000030000000000004000000000000300000000000020000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 118 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 118 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 591 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 591 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 493 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 493 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18368189366624897224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77006__k10_aux

theorem PEqualNP.Outside.V_meta_77006__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366624897224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366624897224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77006__k10_aux.upper, PEqualNP.Outside.V_meta_77006__k10_aux.lower⟩
