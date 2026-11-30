import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77145__k10_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa8a8888888888080a8a8888888888080a8a8888888888080a8a8888888888080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa88888888880000aa88888888880000aa88888888880000aa88888888880000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaa0a000a000a000aaa0a000a000a000aaa0a000a000a000aaa0a000a000a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaaa8a888a888a080aaa8a888a888a080aaa8a888a888a080aaa8a888a888a080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (6, 7), (17, 19), (18, 19), (21, 23), (21, 53), (22, 23), (33, 35), (34, 35), (37, 39), (37, 53), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 17, 18, 21, 21, 22, 33, 34, 37, 37, 38, 49, 49, 50, 52, 54]
def r2sG : List Nat := [7, 19, 35, 7, 7, 19, 19, 23, 53, 23, 35, 35, 39, 53, 39, 51, 53, 51, 53, 55]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [3389554758407]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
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
  | 0, 0 => 0xffc0000000000000000000000000000000000000000000000000000000000000f83e000000000000000000000000000000000000000000000000000000000000c739800000000000000000000000000000000000000000000000000000000000a4a57000000000000000000000000000000000000000000000000000000000001b5af
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd0400000000000000000000000000000000000000000000000000000000000fa3e200000000000000000000000000000000000000000000000000000000000d739900000000000000000000000000000000000000000000000000000000000adeff00000000000000000000000000000000000000000000000000000000000fffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (11, 27), (11, 43), (17, 19), (18, 19), (25, 27), (25, 57), (26, 27), (33, 35), (34, 35), (41, 43), (41, 57), (42, 43), (49, 51), (49, 57), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [3, 3, 11, 11, 17, 18, 25, 25, 26, 33, 34, 41, 41, 42, 49, 49, 50, 56, 58]
def r2sG : List Nat := [19, 35, 27, 43, 19, 19, 27, 57, 27, 35, 35, 43, 57, 43, 51, 57, 51, 57, 59]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [27535726945043, 45127644549923]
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000639cc000000000000000000000000000000000000000000000000000000000005252f000000000000000000000000000000000000000000000000000000000000dadf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe8a000000000000000000000000000000000000000000000000000000000007d1f5000000000000000000000000000000000000000000000000000000000006b9cc0000000000000000000000000000000000000000000000000000000000056f7f000000000000000000000000000000000000000000000000000000000007ffff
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
def pairsG : List (Nat × Nat) := [(5, 13), (9, 13), (12, 13), (21, 29), (21, 53), (25, 29), (25, 57), (28, 29), (37, 45), (37, 53), (41, 45), (41, 57), (44, 45), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [5, 9, 12, 21, 21, 25, 25, 28, 37, 37, 41, 41, 44, 49, 49, 52, 56, 60]
def r2sG : List Nat := [13, 13, 13, 29, 53, 29, 57, 29, 45, 53, 45, 57, 45, 53, 57, 53, 57, 61]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [27578810840333]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x55a4174
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222222222222222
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
  | 0, 0 => 0x3ff00000000000000000000000000000000000000000000000000000000000003e0f8000000000000000000000000000000000000000000000000000000000003e0000000000000000000000000000000000000000000000000000000000000031ce6000000000000000000000000000000000000000000000000000000000002939d0000000000000000000000000000000000000000000000000000000000006f7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff50000000000000000000000000000000000000000000000000000000000003eaf8000000000000000000000000000000000000000000000000000000000003ea500000000000000000000000000000000000000000000000000000000000035def000000000000000000000000000000000000000000000000000000000002b7bf000000000000000000000000000000000000000000000000000000000003ffff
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(3, 7), (3, 19), (3, 35), (5, 7), (5, 13), (6, 7), (9, 13), (11, 15), (11, 27), (11, 43), (12, 13), (14, 15), (17, 19), (18, 19), (21, 23), (21, 29), (21, 53), (22, 23), (25, 27), (25, 29), (25, 57), (26, 27), (28, 29), (30, 31), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (41, 43), (41, 45), (41, 57), (42, 43), (44, 45), (46, 47), (49, 51), (49, 53), (49, 57), (50, 51), (52, 53), (54, 55), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 9, 11, 11, 11, 12, 14, 17, 18, 21, 21, 21, 22, 25, 25, 25, 26, 28, 30, 33, 34, 37, 37, 37, 38, 41, 41, 41, 42, 44, 46, 49, 49, 49, 50, 52, 54, 56, 58, 60, 62]
def r2sG : List Nat := [7, 19, 35, 7, 13, 7, 13, 15, 27, 43, 13, 15, 19, 19, 23, 29, 53, 23, 27, 29, 57, 27, 29, 31, 35, 35, 39, 45, 53, 39, 43, 45, 57, 43, 45, 47, 51, 53, 57, 51, 53, 55, 57, 59, 61, 63]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [27535726947099, 27578810840333, 40772311388981, 54052787653945, 23137409502471, 40729530664739, 53966687243573, 45170996884749, 23137814385415, 53983799741753, 40729865030919, 45127644549923, 54035169347381, 53966450919221, 23137613055763, 5545224114951, 23137814385421, 23137814389517]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 140
  | 6 => 894
  | 7 => 564
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xca27bd1a5b32416a527be8633ab6e145
  | 5, 0 => 0x4e8efcdb4e549e244e3e15b74befb9ba4a279e14493dd1a248daeafd4886f7a6457a8313437417cd40097daf3fc6ed363d83cae23a37c5773919a44439031d17377c4b013778e6a03698146a3539497034da33003420ed1032dec13332bd2c113044e4b02f02ac4f2efdcf612ec41dbe2dd9bdf52cb702e924c934d12187b16c20341df5202215df1f532a321e4da2201da3c65719cca907181f286b164c19aa13e10eb412c9c1b712a17552121ccbe41211faba11cb4562111e96f610ad388e102d9eaf0ff3f29e0fb199d70f7e1dbb0d213aee0ca3b5de0bc8888d0a25d7b30784ed8807093d2d06f786ca0492808800dc32520099371000305a6b002e5abe
  | 5, 1 => 0xc9a64365c5f81744c5c807cfc45034fcc37bd55bc35cd5c2c165e1b2bd2e0e50b52d6de9b5177571b434601db305921cb24f27a7afa4f9caadb94d48ac882e07ab23472da83128f8a310b8eba0fac542a0971ea79ea263019c875bbf9675aa1c952faf129426d28191c9a3268f467a4a8f4176b68d7cf8018c2ac1378b67045889709c9688cc35f6872f30f683cdaab58185046c7d06b4c27cb9402878f95c1f78cd948676085b09757be2b86a0153b269f88a6c69942f05678700ac65a44482656d337060a73650605d7fda5def06025daddb6e5d1a16f75bcac5cc59df37c558d990cc58b4d5965500829354b4591252735623524d9eec5094e168503297aa
  | 5, 2 => 0xf71c1030e5dd9dc5e498c4b8e3f3d252e14731fcdf832967de56981fde1e673bd0941bdfcba49ca0ca30bf49ca25afdb
  | 6, 0 => 0xa1979980a07784409e1a8c709b64c7909ad6c74097f4255096da1b10905867808a714d3082a1dbb081866c707f0940f0784074c073fa10a072c37f0071ebcc6070b6e2706a5dad8067c58150670b57b065f9305065dec9e061412d105ecc2ee05a8d0ad05810d2f057dcee20573298d0567fa510524aa2c04fcf8c6046755160462e13504547ac404338c7803e8417903d6c52b03b92f86036b6142035cac77033c60d90334891e0330b353032dcf4702ef67e502d338cd027b432e022760e60215f5040208f23601f6cdcd01add9cb0186cbf8017af1b601766d810104b42a00f8abef00e61c0500b4d15a0084b00c007bffad002afec6001859120010041b
  | 6, 1 => 0x18729be3185e1bcc185ae16017e5a7ad17c7f69e17953864178f9dc81783d36c1782dbd4174b436a170d28fa170095b516d703ed165bdebe1658ec5616541029165408be15eebda815dc9b7615b202f51579d6e91573746415459a96151b48d314daf7b014aea85414a1cfb514a0bc1213e889c513b094e9138d3a4f132bec1813184b0412ed949112c03ef81216d5b711f61ac011b9d10d11b98cfd1182c6e9117b2fc8117a2f93110df92610d6ef0210ad388e10ac4a07108dfb000f7f57400f0a2ca10ef87a470e6b1e3e0e1bc7b70ce919930cb543b20c76b2fc0c5be1980bef4b520bdb6b530bc8888d0b8dbacc0b099d750acea3790ac0be340a533d69
  | 6, 2 => 0x2791efa126d25a5c2675e936264570c02605b57125f6380d25c78a0025b2886d2549423a25272f9b2506b0862431381523d9aee42363ffac232068f422de102d22abcb44223769d321f40ce021d6d258212acd6b2104769e20f0ba5620e71c1d20a7f50a204765262014b8841fd121321fbbaa661fb502271f601c511f2a6baf1f17db421ed2190f1ec41a3a1ea7e76f1e9e8b601e90a2701e4d301b1df565bf1de8e6291db48e521daf03d91da213231d3fb73d1cb356241bec895f1ba6bd471b8989a61b45590c1b086a1c1af080381ae554351a795ca61a6ff7b11a3e89ee1a36b9c31a1a5a4b19b9c868196e8264196c82b718e348b818a1f77718917f94
  | 6, 3 => 0x36e1ee50360cf40735fa329535d2d8d735bd9f703582312935389f9734d6594234bd92e334715073344e4647344e166f3429636f340c055d33cfcb0433bf6f823385f8263381d57b335e311832dfd22e32b9d01932aa624932aa1aee329818b0326a887e32008a2931fe90ef31be316231a0354c319de3933123821830d6f4ba30ccc5d030341d6c2fecb8c12fc73d522fb9425d2f8a41a32f79b7492f4894ad2f364e4c2f16dd022ee471112d7eac952d6297c82d476d832d1f36ad2d1319052cfd4cb22c089df22b526e412b0f81f22b096d5b2a9c14372a6115a22a410c0329676491295aae0328ebeb2e2866bf56285c234b27c2728f27bf8f0327a719b8
  | 6, 4 => 0x44e7cc11448280fb445d32144421a80f43cfd02243c96d9d43a5743a43750cbd4323f83b42d567a8421efd334197cdb14192594c41814761417ae7e740aa990a4056463a405380cd3fd129013f88e7723f7d1b763f6c7f0b3f0463d23ef14cd93e78c6e63e6a3ca63e51fe3b3e075cca3d7b1e3a3d3209773d277efd3cc117773c904c443c71c0f03c629d9f3c2ecbf23c153f903bcc4b8e3bc2caa43b5cfef23b3a508c3b2a790d3aab21763a7dbf433a728eb63a477a8b3a36cad539f45ca439a6d15b396266cc3961e227395f96ae394fcac638f7e1f9387b2ec53837a200382e8b053827a0bb38256ec9380ca03537f5ab2737a5ab2f378bca19371fff31
  | 6, 5 => 0x51eea6ae51ed12b9516453ce50fcb6f2505c28da504385ab4fd63c634fcdfcf24f6f88a34f6d5fbe4efc5add4e6058c64e3657524e226b744de485074dd68a124d24cf014d0c06544ce69ba94cad02654c87034d4c539b284c3ac3c24c3713e34be0b6b54bd37a904b8302974b3060ba4b0b2c6f4ade5a0e4a974fec4a8192c14a4282984a1d4cf94a026ac849f6732149534563494735504926b51048ef7a5e48e063b148948327480245b747e9b06047e8ab4047a969a647a37985471c66914717e5ee470cd68046f8474e46ec2d8346d5cc5c46c7d16746c1b2c8466a8462461c0ba245f52ae245eb319d45dc9cc345d63c9845c4616d45b7ad34457c65e4
  | 6, 6 => 0x613a221f6130f73c60f0e55260c081b7605b9c49605add0760548a286014a9d05fbe902e5fafa1015fa8b2415f3c811c5f3c4a0f5f16df6a5e9c81a65e71f8f65e656a0e5e5b00a55df820a75dd275755da62f275d9e8de65d3ce17d5d03b9ec5cf2b5ff5c45d1c95c24a47f5bcac5cc5b2712555b058de05a68458d5a5b627f5a5143e25a22c19f59f58567599d30ae5914c83558a0e856580ca66157856266577b13e356c1f2db56b21c845697767c56803d4a563add0b55e78cd3557f5c91557784d655285395547c7bae544c135d54306802542a3bbc540d75f753cf85db53ac12f0539a73d9537e54ce5375ed70534069a6531098e052552df252065b97
  | 6, 7 => 0x712e9f43711aed5170aef5c270261c9f6ff442ca6faed91a6f2dc9df6f0092436ef6bf536eddc44e6ec539806eb29c216e7a0c1f6e1caac56df384186dee3cc76d19a2926cfcb91f6ce0cbaa6cd020406c7da07b6c5d56036c1c3b6c6ac73ba76a831c5a69d3096169b71774691215b868a8f848689eda766821124f67b86005670c881e670627f366e4cb6d66c490a26624a083661766a56610a6ce6606f81565cca1a3656ee7d065033ab064f83f6464ef0a7e64a0b75a648f1ab1648f1a2b646a74756459d16f64127297640ae2fd6361ed0f632c3492631e140762b51302628562b1627b8a1462560ea56206c70a61f5583661c51f9f6185b90f617feb5d
  | 6, 8 => 0x81df6e3a819b4b088162bb068103242c80962d468076a51f80240ebf7fefa5537fc97a917fa1e4517f95880b7f64b29a7f5d02fb7f5769d47f46c4c27f33d5ec7ee26c7b7e78e3fe7e5accbf7d937e807d901e307d5de0a07d2500c27cc86c177c345b077ba061757b91a72f7a2973c97a1a3cad7a028f3679eca1bb799ea954797d9be27976ef16796125a8792cbc267922d59579155614787346327848b12977c76e4b776a2b5376ec0367766e522376583ef0761caa9c760f11d27606c2ee75d13e92757bf8d075242e7474964ed57488ee3574391d8f733dc54a72eb043272d87a3472bb29d37291ed63723ff34272141cea71c71b6c716d6767715da114
  | 6, 9 => 0x92f6b09392f1935992ed94c29237841891c9a32691674873915c76ab913d25449129b39190d0378190ad385e905cc043900dafa98fb0e85c8f8431c68f6a7ab58f4be6f88f4683028f229b408f03f2898e8f081c8e7f09cc8e6a85208e26e5f78d7584e38cb0f9de8c98c07c8c9621f18c0b847c8c0521f78bf727028b92dab68b0e733b8b047cde8ae702cf8ae435ad8a7a9db88a4f9bed8a0a5427899951338990c85b897d3228896e521088d60512888a45368864a7b7885da751883d2e4d880cdd5b87f05116858ef5c18577d88584fccbd1849e60708490d64483e4fe5d839830e4838237c88336b26582fda65e82d256fe82771924821c79c081f06d12
  | 6, 10 => 0xac637b96ac3c988dabb4f5adabab4463ab07cb1faab60831aa9b5389a9534a23a8fc3611a82b7fa7a772ab95a76b4f4da7454648a70aed3fa6998e0ca66877f9a6128193a5e97c41a5da4240a5b8e928a4e102aba45397b6a42c5020a3e292d5a3aa8a42a3a74f86a35a4b36a2dee76ea2aec48fa296fa28a204a732a1d60908a1b5005aa1b05b76a113f32a9f67cab99ed629319ea165819e7c15d89e2dbe589d0b65789d05054d9c82001a9c72a3fe9c481b699bed46509b6995939b52b2589b1a9d6d9adb35989a1c14dc99b01d4d9960ca6998b5e8a798a0d9849866ccb4985d54bc97bbf10996fa210b96bc370a95a78f9b95225003933689f892f9ae42
  | 6, 11 => 0xc3a85e1ec3774e31c3409628c2652823c1f6045cc1438dfbc0e5e029c0c5fa01c0aefa8cbfcda32bbf4fdb04bed01101beb94159be93f34abe71444ebdec6969bd97b5dcbcf80b4bbc8b9d4cbba480ecbb8a5aaabb2c83cfba760891b9e3dbb7b9695cedb9358fbfb853a286b7ef4a6cb7654bacb6ffe075b63ed77ab6187b80b5a0c1abb574c2ceb4be85ccb4aca29eb4990a5db440ab0fb4081b57b38506eeb34b2de9b33383f1b28503beb266d3c2b2295fe2b224595eb1dd3b33b1ced957b03b1c5fafedb434afe6968bafb3d215af2f8ca2aed68172ae7a07f8add5d88fad2c0b55ad213a3ead209d4fad1dbec8acd99b96aca10b94ac99586fac943f9a
  | 6, 12 => 0xdd8e5cf5dd580b4fdcf7b9f8dcb9fd54dc75da22dc530cc6dc3d4a20dbc3805fdb3264eddaa409abd8bdf00cd898749dd80e30dcd8078597d7d7a8fdd78489b0d752d774d6e184d4d66c3649d5ce3723d59bfc3bd5899574d5791cf1d540a216d4deb343d4d9d53dd47d3f94d3ce8f10d1e97d12d11892ced0a5b7cbd0941bdfd093a9dad063bfc6d000bef7cf171212cccc8a9ecc5243b8cc43ba15cc1e3ea6cbeddbaecb8d4fa0cb5b9707cb5ada75cb063869cad7f953cace142ac9b85368c955416bc939fff1c8dac1edc89d7b8fc8897092c849b606c757fbbec729e631c6456ce1c614c0ffc60c8d03c576664ec4ee6ddbc484c5f5c45ac750c406c3f6
  | 6, 13 => 0xff844943ff2ee50eff0cdf9efef0c093fe6faf54fdaefc54fc02cecffad74509fa9f2120fa99b34efa97696efa9321d7fa8559f5fa7437dffa5a91d5f9e348d9f8c15160f794c018f75c8f34f6b5bc52f696936ef4fbad49f4897dfef419127bf376e41ef2ab5983f26836bff1d88a31f14add91f0d41a31f08aaa96efde0dcbee596b47eda378b1ed41d198ec9c2465ebedaf15eb9e1ad9ea3b865be9d243d8e9827d08e872445be83db656e7d59b1de78b88f8e6e2d17ae6b7ca32e5877c0ee4de2998e4ae5858e458c67ce3f2ae56e363d7d4e34e74c9e2e76c75e212fe62e09d1ac5e052679fdf7efb9ddf363f3dde53d5edde1e673b
  | 7, 0 => 0x122bc8a911f61ac011f546a611c9fc59108cbea2106602d2100a04a90feca8e60f52f7e70edcd7070ecd7e060eccb7400e6b1e3e0de1f81f0dd0f89d0dbed9ef0db6ae630db3a33c0d359d660cc27f900cbae5ae0c11c00d0c0c577e0b8bbf6b0b5d6d290ae68dfb0a5133e10a4a180909d69a7109c8d28f09ab8b68099993f3093db68008b257fc0801277907852a5a07540f0806d33f740670b57b066458cd05a02dba0544cdf604d4576d0499b2c1046cf47e0451cc9a04338c7803d6c52b03a5f4b302fbbdeb02f5fddb02e9db2402c7e1c60253480f01dd076b01c0cf2f0185e19d010c7f3d00f8abef00f26ece00cbc9bb002afec60024e540001d03d1
  | 7, 1 => 0x2506b08625029ba324f1d90e2481a082242a74e0241a19e723d9aee42358f6eb22f2b390226bc244225227cd21f40ce0216845b420bd10b42039fdd7201138cd1fd121321f601c511ec41a3a1e5873bd1dbf2e791db36f6a1daf03d91c7f660e1c1160c61c02e4e51bd38e271b9b06e31b96e8611b6588df1ae554351a507ec01a4d160f19c2d80519b15e68196939d2196926bf19570811194d07b418b98c20189246be1877a317184d71d41780280516ed244d169ad4dc168319a416811ae0167ebc1d1658ec56161ad833158f01941579d6e915303b8814c25be7147be17a147387c814445611141f8fdd1412925b140ddc3213ec0a3313b478a213b094e9
  | 7, 2 => 0x3bbd9fd83ba453603b41294f3a9cdd1a3a36cad53a2919be39a4d20d395780d438f32a2038db834b3889bf72386dc67538495668376a4f69375c328c35db239335895b043578c84e34bd92e3335a9b0e332ee49d32b9d019326a887e31b30d7c319de39331701ec5315f0dca30c2219f30bf5dbd30b17a1b30a94148300c253e2ffd69612ff00c9c2f71dd062f57be142f474c872f1086872ee5f83b2e33593e2d6782ad2cfda1512ceb381e2cc710002cbbaac62c9d909e2c2bbc8a2b694f542b5379482b3beed92ad2a9b42ac299d12aa9504829f7564d28f2496d28ca102528a5bcb42880e0ed280c081526c74c0626b6092925b2886d257200952563fe19
  | 7, 3 => 0x53c6b36c539a73d952b235145264f30151b439c45169512f5164663950d632f750c1bb7d509f8ca34f85907a4f2308104f1c75a54e31041e4cfebf194cae6cf64c8d80f44c8364a34c6505a34c50a0f34c02950f4b8b4c2a4b550f714a026ac84905654b48f3469d48e4421348be36e948a30f4847f7376147c09368477294e64740c42c46e757da46cd9c504621c469461afaa94514c0b444dbb4614433319843fdcee443cfd0224323f83b42d860fb42a809fe4298d5fc419260b740fd5c894027bccd3fe16c1f3fd89f2f3f1911403ef2c9303e51fe3b3dad5fbf3d7b1e3a3d32d0403cc117773ca49d893c8ae61d3c5cd0913c153f903c05e1c63bcc4b8e
  | 7, 4 => 0x6d7b8cdc6d5d4dc16ca48b736b4091ec6afb3f026ad542766a2f9d676a04d46d69da458569904ec96986998d690b0d3968f8c50e686021f667e36ec2679e3ab8679b211f6724e6de6722ad0067108e5267103ec5664a2e4d65fc46bb65e9720464f1090064bb1a68644d15206438425e63d8096f62ba882061b0ce8d60c081b7608a602b603fd0126014a9d06013f4556001d5a75f8c4b285f67b3fd5f0e1b925df820a75cfc81f05cc71c915c8776aa5b8b47325b1760205b058de05a24f22f5a18a3d95a0f56b159bf3e1358871ddb57c4634857854950575dd378571071d556713ef9563d6c9d55fdc57d55e7a0d655daf933556cf3eb555e780a552c15ca
  | 7, 5 => 0x85a3bc0f859d96c6857f37778533d5f5852f6aa28507f4ca84fccbd184613cd484135e9584013fe783b31a7d83199136828241fd825a76bf824f20f68201726981fea26d81f06d128128f3f380b185228077f71980292f757f2d59fd7df614bb7dd7bdf57dcd42aa7d937e807d2b63477c3a52057c20a1c37b7c8fb07ac3e10879fc07f6795af5387922d59578e4f5a277cbd1827799289e778709f0773a3b4c770ed372770282c076abcfae768e6365764d3db5761caa9c75a3370774cad6bb74aebdfc739f2b397331ad9a7239d8cd72141cea71e3fb2171cfa26f71cce63971a8d4f070f150466f1f7e7a6ee55b736e8f07bc6e6a20686e13b8366dee3cc7
  | 7, 6 => 0xa888922ba86c13e6a77db8c7a768100ea6cff7bda64e8b36a5ef21d7a5dd0329a4234630a3ac4ce7a37ea8d1a32c9765a31fb0d5a304b735a2bb5a21a145137ca07a6a939f57d0349e60f45a9d22cb0f9ce2885c9ca6bdbc9c82001a9c31e4e49bca85189b4c7f429b384ec69a7af97c9a31aaa69a1c14dc99d4553f992c8d5598a953c097e4107295feb81b956af0e495546bd094ea215094acc9529477c987935864a69353153f91ffdd07911bcb6190dec3a2902d5b0c8f8b65ae8f0950aa8ed4acb68e6a85208d8425078cea63e38cac4f718c6c5e0d8c0b847c8b9a7c8c8b3625d88ac1d32889995133895dd9a188e1d631861a5c81860a001b85b3ccb1
  | 7, 7 => 0xd3bf84bcd2c7c583d175aa0ed11892ced111535ad0bc3a17cef2f817cdef810bcd52d7cdcb78c448cad7f953ca86cefdc98e47ffc82a4e78c7c050a8c69023d5c58557c3c5825014c3d35428c3101f35c1cef2b6c11b76cfc0d8a1d6c08ae272c060a091c02871debf75efa6bf27a43abf0f5fd6bebd2cbbbe769f18be620e8cbc1d1430bc0e880fbb06d224ba47a138b9046fc8b7ef4a6cb7794bf6b749d50ab6498d71b5e0fc76b3a2f845b34b2de9b2c1d4feb29ef262b0b62913b0b06ff8b03b1c5faf359018aee5b794ad7136f2ad1dbec8acd99b96aca10b94ac8d40bfac584a90aba7945fab07cb1faa6baa8ba99d0106a9536d8da8fc3611a8f48ae1
  | 7, 8 => 0xffb3f673ff123350ff0cdf9efebb539efd7d53ebfcbe9363fa359d84f9db42bef92dd199f75c8f34f6270e5cf61649e1f46969daf3c7c120f267177bf183bd6ff14add91ef2e9b0fee18b783edbb678dedacebaceda378b1ece046c1ebed4b1aebb952bceac36ef1eab44034ea5d0618ea0c031de9e3dfc4e9d243d8e6b7ca32e604fcffe603756be5f93c5de2760958e1f09bdde0f4eb9bdf4ab4fcdf38964eddaadc85dda3d69add44ebefdb42274adb3264eddb30089cdb2c04c2da067d68d65b2656d5fbd361d43a869fd3ce8f10
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc7c050a8c68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab158ad0fb03b1c5fa4234630a0e18795992c8d559437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a74e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba453602f71dd062b694f54242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffccffccf0c0f0c0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000fcfcfcfcfcfcf0f0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0x8888888888888888000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005577557755775577000000000000000000000000000000000000000000000000ffffcccccccc0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000ffffcccccccccccc
  | 0, 2 => 0xfafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000000055555555aaaaaaaa0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 0, 3 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 0, 4 => 0xff88ff88ff88ff880000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000aaaaaaaaaa88aa880000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 0, 5 => 0xffff0000ffff000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a000000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 6 => 0xffaa0000ffaa000000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa88888888
  | 0, 7 => 0xf0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000fffcfffc00000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000cc33cc33cc33cc33
  | 0, 8 => 0xaaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ffccffccaa88aa88000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 0, 9 => 0xcccccccc888888880000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffccf0c0ffccf0c0000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000005555ffff5555ffff
  | 0, 10 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a000000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000fffff0c0fffff0c0000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000dddddddddddddddd
  | 0, 11 => 0xffffffffffff0000000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000f000f000f000f000
  | 0, 12 => 0x5555555555555555000000000000000000000000000000000000000000000000fffffffff0f0f0f00000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000fac8fac8fac8fac8000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000009999999999999999
  | 0, 13 => 0xeeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffffcc0000000000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafafafafafa
  | 0, 14 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffaaaaaa0000000000000000000000000000000000000000000000000000000000003f3f00003f3f000000000000000000000000000000000000000000000000003f003f003f003f
  | 0, 15 => 0xf5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffffffffcccc00000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd
  | 1, 0 => 0xeeeecccc0000000000000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000000033003300330033
  | 1, 1 => 0x333033303330333000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ff00ff00ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ff55ff55ff55ff5500000000000000000000000000000000000000000000000000ff00ff00f000f0000000000000000000000000000000000000000000000000fafa0000aaaa0000
  | 1, 2 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffff5500ffff5500000000000000000000000000000000000000000000000000ff44ff44ff44ff4400000000000000000000000000000000000000000000000003030f0f03030f0f000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 1, 3 => 0xcccc0000ffffffff000000000000000000000000000000000000000000000000ddddddddcccccccc0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000000000ffff5555ffff
  | 1, 4 => 0xffffffff11111111000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000000550055ffffffff000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000000000000fafafafa
  | 1, 5 => 0xf5f5f0f0f5f5f0f0000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffccff00ffccff000000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000ff55ff00ff55ff00000000000000000000000000000000000000000000000000fffff000fffff0000000000000000000000000000000000000000000000000000505ffff0505ffff
  | 1, 6 => 0xfafaf0f0fafaf0f00000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000ffddffddffddffdd000000000000000000000000000000000000000000000000fffcfffcfffcfffc0000000000000000000000000000000000000000000000002200220022002200000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ffff8888000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa
  | 1, 7 => 0xffffffffc0c0c0c00000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ff00ff00ff55ff55000000000000000000000000000000000000000000000000fff0fff0fff0fff0
  | 1, 8 => 0xffccffcceecceecc000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ffccfcccffccfccc000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000c0c0ffffc0c0ffff000000000000000000000000000000000000000000000000ff88ff88ff00ff00
  | 1, 9 => 0xffffffff0000f0f00000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a80000000000000000000000000000000000000000000000000055005500550055
  | 1, 10 => 0xaaaa000000000000000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeeeeeecccccccc0000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000eeccaa00eeccaa00
  | 1, 11 => 0xf0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ff00a000ff00a000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa0000000000000000000000000000000000000000000000000000000fff00000fff000000000000000000000000000000000000000000000000aaaaffff00000000
  | 1, 12 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa0000000000000000000000000000000000000000000000008888cccc8888cccc00000000000000000000000000000000000000000000000011111111ffffffff000000000000000000000000000000000000000000000000aa00aa00ff00ff00000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0
  | 1, 13 => 0xf0f0f0f0000000000000000000000000000000000000000000000003333333322222222000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000fffafffa000000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000000033330000ffff
  | 1, 14 => 0xf4f4f4f4f4f4f4f4000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000aaaa8080aaaa8080
  | 1, 15 => 0xf5f0f5f0f5f0f5f0000000000000000000000000000000000000000000000000a8a8a0a0a8a8a0a0000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000ccccffffccccffff0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ff00ffccff00ffcc
  | 2, 0 => 0xffff000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ff0cff0cff0cff0c
  | 2, 1 => 0xf0f0f0f0000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000ffff000088880000000000000000000000000000000000000000000000000000ccccccccdddddddd000000000000000000000000000000000000000000000000aa80aa80aa80aa80000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000fffffcfc0000000000000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 2, 2 => 0x3300ff003300ff0000000000000000000000000000000000000000000000001133113311331133000000000000000000000000000000000000000000000000f000fffff000ffff000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000f0f0f0f0ffffffff
  | 2, 3 => 0xeeee0000aaaa0000000000000000000000000000000000000000000000000000a0a0f0f0a0a0f0f000000000000000000000000000000000000000000000000000003333ffffffff000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000fffffffffffff0f00000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000ececececa0a0a0a0
  | 2, 4 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa00000000000000000000000000000000000000000000000088aa88aa88aa88aa000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000faaaf000faaaf000
  | 2, 5 => 0x333300003333000000000000000000000000000000000000000000000000fa00f000fa00f0000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000ccddccddccddccdd000000000000000000000000000000000000000000000000ff50ff50ff50ff50000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000ffff0000eeee000000000000000000000000000000000000000000000000000088ff88ff88ff88ff
  | 2, 6 => 0xffffffffaa00aa000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f100000000000000000000000000000000000000000000000000220022002200220000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000ffff5050ffff5050
  | 2, 7 => 0xfefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000ffffa0a0ffffa0a00000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000000055555555
  | 2, 8 => 0xffffffffcc00cc00000000000000000000000000000000000000000000000000fffff0f00000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffffff00ff00ff000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 2, 9 => 0xffffaa00ffffaa00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffccffcccccccccc
  | 2, 10 => 0xeeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000ffff0000ffffffff0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 2, 11 => 0x3030303030303030000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000ffffffaaffffffaa
  | 2, 12 => 0xfff00000fff00000000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000aaaaffffaaaaffff00000000000000000000000000000000000000000000000000f000f000f000f0
  | 2, 13 => 0xccccccccffffffff000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5008120040401c0200403014080040180802004
  | 5, 0, 0 => 0x7018421806283812200f03d41c060f8781ea0e0401c3a0050701c121c0028380c070d80140c07088301ea0e03068180f50302432110c281c2e160683140c07048342aa07068442014507040180f09a81812120883d40e11080301ea0e03034180b5
  | 5, 0, 1 => 0x181c020d0028385a090680140c07160ac1ea0708840182350303422180628380409080a941c070684052a0606860182850309c220c07a818221e0789940c250483448a0e030781e14507024201811a8380e160603d40c22048441ea0e048403c0f5
  | 5, 0, 2 => 0x701812380028386e090686141c06090301ea06048781e3650701c6a1007a8380e201a83d40e090680068a0e04834200b507018661e1528381a100c09941c320483430a0d088403c0c50301c62300628180e2e0603d41c1e0603c5ea06048b8240f5
  | 5, 0, 3 => 0x181c120d23a8380c091086140c460483422a4503824880052181c840d08280c0e09208014120d0806050a0e03900200c50301c7e0d0028187c3d0680140c3c0484430a06038441e14507018321806283804100603d40c251d83400a061d024720f5
  | 5, 0, 4 => 0x701812500c2818124f0887941c07080309ca06038cc222a503834200c1b283422100604d40c090684430a0e0301c1a4d50701c841007a8386e0926079406020492c00a0e251241a00503844180f17a8380c350686141c070603c90a090684420185
  | 5, 0, 5 => 0x701c1a5606281c920d0895540c090883ca8a0e1b8243c0f50714c043c002818124c0887940c091703430a060385c800c507018943c0028380c3c0c031410070492c00a0e038241a525030443c0c07a81c2e0d0803141c0704840a2a4303834200c5
  | 5, 0, 6 => 0x7018ba0d0028180e092e03d41c060496454a0e03024302a5070241a182428380c350f03d41211080781ea0206844200c5048403c0f14281812110f13941c060686018a0e030f41a5b52d01c120d00281812590883d41c062c15c1ea0604844300f5
  | 5, 0, 7 => 0x3088124f08a8380c620683141c060686028a060393c220c507018b20c07a8380c1f0686141c060c0301ea0e030301e54507018c20d0c281c840d0884141c0603824c0a0e031303c0c507018801e0628280e09068014be080102400a0e03908bc105
  | 5, 0, 8 => 0x7018243507a9980c020200141c060f9303ca0e03024306550181c1a640628380c180608d41c060d10018a0e03078180f50383422100628380c090698d40c09188c03ca0e03078184e5
  | 6, 0, 0 => 0x180e090019450c00071b8120d001b58000204834001117b0000c020480046286001b00c250483400c00071ac0c021e0018006a0301c120d0030000c070480046696001140c070483400c000701812110f03d8000e1b81c120007b0001c06340681a0c6000380c020480054c00070180e0d0619d8000e010241a00243000cc0716034002f6
  | 6, 0, 1 => 0x380e0906800f2c000701c840d000418000e03008120d33b0001c0603824f0006000380c070003c4cc00071dcec09068018000e031d41a000630001c74010241a106001cc0e090680020c000701c126f0803d800063901c120d0030001c070483400716000380c0906800e0c0007018d00d0604d8000e03824de2007b0000c0734034220c6
  | 6, 0, 2 => 0x380e3c198005ec000301c1283068018000e0301d044f0030001c81038241a006000380c090699d00c000701cfe0d000418000e29808120d003000fc03038241a006000380c000608c26c000701844090699d8000e031f41a000630001c773e0241a67600038f609068785ec00070180e090696d8000603800220c11b000f40704834002f6
  | 6, 0, 3 => 0x380c090019426c00038245c20068018000e04800201e11b0000c07048009c2860001c12870680020c00038241a67178a18000603824001132b0000c020480022236000380c09068010cc000701cd016068318000e010f012000830001c85038241a6760003908070493c00c003d00c0e09068018000e030343c67133000cc06038b000236
  | 6, 0, 4 => 0x18120d000d826c000701c120d2419d8000e04834001e17b0000c0d0007818286000391c070483400c004681c120d000418000e031ec121e11b0000c8c04834008b6000380c270003c4cc0007019140d00031800000301c220c07a8001c0604834008960017c0609068003cc00072040e090799d80007048b81a000830001c07440241a006
  | 6, 0, 5 => 0x1920090680050c0007018040d0c0318000e03a081a000830000e09000401e286000380c073f83400c000701812002704d8000e0301c120047b0001c090699c262f600018120d00078d2c00070181a002a099800060382400112730000e0906844ce2f6000001c09080781ea000701c120d158418000603824ce231430000c070e83400286
  | 6, 0, 6 => 0x380c073f83ccec004a0180e090883d8000e030f012004030001c060680030266000380c090007846c000303400110f03180006038250e0d0030001c93038241a676000380c9204834cec00070180461068018000e048481a000830001c0603834009160003812200903400c0007018043c048018000e0301c9e000630001c8a0483420676
  | 6, 0, 7 => 0x380c050483400c00398180e09068458000e038241a104b30000c0704844ce236000380c59068004cc0033018580d000798000e3a1f4120d083000be030383400266000380c1d0680026c00070181a001325580006038241a110c300086060483400136000180e1d0680022c000701c00101189980006038245c0d0030001c063a8241a676
  | 6, 0, 8 => 0x380c071a8001ec00072681299000798000e038241a004c30000c170483400136000380e0d000985ec000701c1250338bd80006480241a0008b0001c9704834001e60003810060102400c000702400100784d8000e3a01c120d2430000e0900044200f6000380c090680016c0007018440927801800060b868120d0030001c060499c46136
  | 6, 0, 9 => 0x380e200680018c00070dc0e090008d8000e03228120d33b001389b038246200600018040d0009850c00070187833000798000e0300046a11330000c07068004c696000180e090680140c000301c120d4f8018000603824000f1430001c06038253c676000380c070003d3ac004e01812310004d8007a030241a000f3000cc9b038241a006
  | 6, 0, 10 => 0x2a40e090680050c000701c120d002a18000e0301c00231330001c0204864002f60029c0c070483400c00030241a1e338a18000603a981a0052b0001c0601000180f6000380c093783430c000385c2c0906801800730301c120d5230001c0706800200c6000180e090680146c000701c1a100603d8000e4201c120d0030001ca20483400106
  | 6, 0, 11 => 0x380cab0483400c000703400100f0998000e0301c124f33b0001c7b1b8241a1e600038120d0004100c00030081a00088998000613824000f1430001c06048001e136000380c020680028c0007088120d000418000603824001107b0001c06550241a6760003804090680020c000701834090003d8000e01024400d0030001c060107c1a006
  | 6, 0, 12 => 0x2500e09068445ec00070195a0d00031800060483400541430001c060101012006000380e16048001ec0007018120d080618000e038241a48563000e60704834ce2f6000380c7b068784cc000701c1a11080318000e4081c126711b000f406038340026600018120d08878cec00070181a00062858000e4d01d32001330001c9b03824000f6
  | 6, 0, 13 => 0x380c090019566c00038240010118a18000e0301c98000630001c06038301e676000380c09590001ec00030241a000c0a1800b10301c120007b0001c3704834001e6000380c072000018c000701c120d002c18000e0301d5e0d33b0000c070699c4c286000380e7f0699c5ec663580c0e0906801c000613824001107b0015c061d024000f6
  | 6, 0, 14 => 0x380e092f0005ec00070184e0d000318000e032d4120d33b00010060382462006000380e0906840cec0007019683d06801800060483400112a30001c071a834002f6000380c0d000784cc000701c12200699d8000e03024a01e33b0001c060387c1a6760001812590680050c0007018120d00201800060483400951430008606039081a006
  | 6, 0, 15 => 0x18120d0004430c00072040e090003d8000e3a8241a000830001c06012e81a006000380cb90483400c00070181a671304d800065c1601a001430000c0706844ce2660001c120d000bc50c00070180e7f3388d8000e03834009d17b0001c075b9241a006000380c0706850cec004a0180e090888d8000e03008120f33b0001c070483400b66
  | 6, 1, 0 => 0x380c071a80046c0007204120d0f19d80007048342210063000be030483400136000380c07048017cc0003024b20d00045800060483400114ab0001c090004046136000380ebd048005ec00070180e095e19d800060480046a11430001c7d048340010600038040d000305ec0007018b00d0015d8000704800221011b0000c070483576696
  | 6, 1, 1 => 0x1970580680022c0003034000c098a18000e0330c120d0030001c06011a01a0c60001c120d000445ec000301c1200118a18000e1b81c1a001330001c0603800469d6003080c070483400c000701c120d608018000e030241a6750b00006070483496006000383409068005ec0003300120d000458000e038241a002430017e0704834002f6
  | 6, 1, 2 => 0x380cc70483400c006301c120d000bd8000604834001334b0001c0603908000f60001812000888d42c00070180e00061958000e03008000c11b0001c06568241a676000380c072819c4cc0007228120d000418000e0301c120d33b0001c09000781e2f600038e8070483420c00073140e09068018000e620241a000830001c0906800262f6
  | 6, 1, 3 => 0x380c7f06878cec004a018120d088798000603834000c1b30015c3a04834002f6000380c090008c26c000303400110604d8000e0301c120d64b0001c060102400656000180e090004446c00070180e092619d8000e0301c124033b001340704a6400286000380c073f8001ec000701834090008d8000e030241a1e643000120d000403c286
  | 6, 1, 4 => 0x180e091880060c00070180e0006139800cc038241a0065b0001c0604878180f6000380e0d0619c5ec0007025640d000bd800ca0301c120d08b0001c06138241a676000380e092780020c000301c122e0003d80066030b01a0009b0001c8103834ce266000380c020c8004cc000726c0e090008d8000e03824a00017b0001c020483420186
  | 6, 1, 5 => 0x1e80c090680026c00070186a0d000798000e03228120d0030001c0604b401a0060033c0e09068005ec000701c120d003398000e03858120011b001340704a6400116000380c0704a7800c000725c120d0004d800090680022100f30011a0603824000f60025c0e090680022c00070180e7f06b3580045038241a0017b0001c6b03924000f6
  | 6, 1, 6 => 0x1c1a000809850c00070180e0d0c0318000e030f0660009b0001c0603b501a0062fb4c06070483400e00218180e0d0003180006038f0660008b000f49b038241a006000380c07048ac1ec00070181a000f2758000603825a40068b0015c061d02400236000380c092f0003cc0007008120d338bd800063d8241a110f30001c070003c4c2f6
  | 6, 1, 7 => 0x180e096b03400c000701804093388d8000e0387c1a00083001280603834222660010c0c020483400c000301c2e0d000318000e03024240007b000cc0603b541a006000380caa0483400c000701c00100603d8000e4201c120007b0001c06450241e676000380c0704800a2c000701c120d082b18000e0301c186711b0001c0604ac800236
  | 6, 1, 8 => 0x380e093783c5ec000703400101304d800070680022101330000c020b8241a006000180e0906b6000c00072040e090008d8005f038241a006bb0001c070680020146000180e0906800b8c00030241a00088798000604834221e07b0001c0204800200f6000380c070495c1ec00038241a00560a18000e0301c126732b0013806038c4000c6
  | 6, 1, 9 => 0x38120d0004142c00070180eaf068018000e0301c124e33b0001c1604834001e6000380c021e0f400c000701cfe0d000bd800060181db60d0030001c060397800266000380c0704b681ec00070181219000618000604834226709b0001c0721034002f6000380e0906801b2c000726c120d000798000e0309c7809003000e60704834002f6
  | 6, 1, 10 => 0x1d086070483420c00070181a1e0619d8000e038241a000830001c06038241a476000380c072100046c00070dc120d0004d8000e03024a0000f30000e0917034002f6000dc0e090680022c0007019ba0d000318000e048003c2317b00000060483422185000380c0906b703cc00070180e000603d800070483400115630001c021e024002f6
  | 6, 1, 11 => 0x380c090003d00c00630dc0e09068018000e03b801a000830001c06068004c136000380c22048001ec00070180edf068018000e03024a06709b0000c070680022266000380c070e834cec00070180e7f0008d8000603824a01133b0001c066d834001e60010c0c0704834cec00070180e33003798000e032d4120d0030001c060d03400266
  | 6, 1, 12 => 0x18120d0038c50c0003824000f178a180006038245c0011b0001ca9010241a006000180e09088781ec000301c2e090699d8000e0309c000c07b0001c9b038340026600038f80906801c4c000701c124c000418000e03824200f33b0001c06000781e266000380c027082400c000701c1240000418000e0301cfe0d0630001c060387c98006
  | 6, 1, 13 => 0x2040e0906844cec00030081219000458000e048481a0017b0001c0704b9d32006000380ee60483420c000701c2c0d000998000e138241a000830011a060382400236000380e09003945ec0007228120d338bd8000e03a081a0017b0000c070483400e46002700c07048c4cec0007204120d000798000e0301c220c07b00086063e8241a006
  | 6, 1, 14 => 0x3908070480046c0007018126f0f03d8000e0303400180630001ce9038241a106000380c8a0499c46c0007024000f098bd8000e038241a007430001c065903400266000380c090008d66c000701c1200079218000e0301ca0001330001c06048343c2a6000380c0d00030a8c000701c0023130bd800ae030e81a001330001c8104834ce136
  | 6, 1, 15 => 0x380c75048001ec00072040e0d000998000e4081c125033b0001c063f834001e600019d8070483400c00070180421000318000e0301c1a0075b000120d0004026286000380c590680018c0007018040d33899800ea038241a00083000be0303834000c6000380c0d000312ac0007018840d000798000e03024240011b0001c06038241e676
  | 6, 2, 0 => 0x38dc7c0483400c0007018000c11a858000603834000c34b0000c0704844180f600018122e068003cc000301c580d003bd8000e031fc1a6709b0001ca9038241a676002500c090684426c002f80c04090680180006039fc1a1133b0001c060382400ee6000380e0d000305ec00073b40e09068018000e510241a0017b0000c070497800286
  | 6, 2, 1 => 0x180e0d000453ac00070180e6f078998000e03024bc0009b0000c020483400696000380c070003046c0007034001e130bd8000e030d41a0009b0001c0906801002f6000180e350680022c0007088120d000bd800070483400101b30001c0604bc41a006000241a000884026c0007008120d000bd8000e038241a007830001c06138241e676
  | 6, 2, 2 => 0x10c0e090680020c000701844090008d8000e0300878001330001c060382400656000390809068003cc000301d7a0900045800060103400110630001c067a0241a006000380c073f940cec00798180e09068018000e030241a5433b0001c06068013a136000380c073410018c000701c12f2068018000e0302400a132b0001c0645024000f6
  | 6, 2, 3 => 0x380c092c834cec002f80c0e090699d8000e030241a674ab0000c071703400266000380c7b0687818c0039a040e090699d8000e030003c231330000e160483400286000380c0906860cec0003068120d000458007a0301c1a000630001c070e83400106003d40c0704834cec0007018120011a018006603008580d0030000c3e010241a006
  | 6, 2, 4 => 0x180e090699cd2c000701c12002408d8000603b6c1a001430001c065c1601a676000380e090699c5ec00073e0120d000bd8000e4d8241a0009b001360704834001160003902073f834cec00070180ef70699d8000604800221e07b0001c9004834001060001c2e090680020c00038240023178a18000e033d8120d0030000c090680022136
  | 6, 2, 5 => 0x380c0706801fcc0007019fa09068018000603824a00008b0001c0609034002660003812001184c5ec00071f4120d000bd8000e4201c1a001330001c06068003c0c6000380efc0483400c00070181a1e0603d8000e032281a671330001c0704bec00fa6000380c0704801f2c0007018126711a858000e03228120d0f30001c7504834002f6
  | 6, 2, 6 => 0x380c750480046c00070187809000618000e03026040d0030001c06038001e1460003a02070483400c00070c8040906801800060385c120d003000cc06038b01a676000380d00068004cc00070181a0c3384d8000e0301c3e0007b0001c0603bfc1a676000380c070499c46c000301c1a110619d8000604ac81a0008b0001c060494000136
  | 6, 2, 7 => 0x3902090680026c00070dc0e0d0003180009068003c2f1430000c070b82480006000001c060686018a0033018ea2c068018000e030f012590030001c06010241b036000380c07378d41ec000725c0e090699d8000e450241a0017b0001c060003c4c13600018040906844cec000301c0011078998000e3e0241a006d30001cc404834002f6
  | 6, 2, 8 => 0x2500c074103422c00038241ad8000bd8000e030081a001330001c0601024a0676000380c070f0301ec000301c5c3506801a0c450301c120d0038001c09068003c486000380d050483400c000701914090008d8000e010dc120d0030000c0704834222a6000380c0728030cec00070180e3c1999d8005f0401c120d0030001c062c03401046
  | 6, 2, 9 => 0x380e090680214c000701c000c078bd8000e40808120d33b0000e0d000985e286004240c070483400c0007018120d004218000e031fc1a0009b0000607048340107600039020706830cec00070180419000318000e030241a1e33b0001c062103400136000380c0d0009900c00072040e09280018000e030881a001330001c06049bc1e136
  | 6, 2, 10 => 0x380e0d000505ec00070180e680603d8000e1b81c120d33b0001c02048001e2f6000380e0d001204cc00038340010060a18000e0309dc20900300108070483400286000380c0704c3000c000701c3e0d000bd8006b039241a0008b0000c091703400136000380e0906800acc00070182435068018000e031ec120d0c30001c0604834010b6
  | 6, 2, 11 => 0x380c090680226c0007018ea0d00099800734081c120d0030000e0d00044200c6000380c090680030c00070180e1f0008d800f50301c120d0030001c060382624676000380c070699c4cc004a0180e0d088318000e0301cfe500030001c0d00098262f6000380c090680222c000301e200d0043d8000e0301e1c090030001d0d038241a006
  | 6, 2, 12 => 0x380e09068005ec000701804090c99d8000e038262a0d00300004090680022106000380c028a02400c00072040e7f068018000e03000462609b0001c060102442006000380c071980054c00070180e000a08d8007e038241a006bb0001c06049641a0060017c06070483400c0007018120d002558000e03008fe0d33b0001c0906801422f6
  | 6, 2, 13 => 0x380c1a0680018c000701e3209068018000e03824980017b0001c064503400266000380e090799c5ec000701914092819d8000e03824800017b0001c0601034009d6000180e0906800d2c00070180f18068018000e030241a008bb0001c060102400de6000380c7b0f8343cc003d01c120d000418000e030241a008b30001c06010d41a006
  | 6, 2, 14 => 0x380c0d0007828c000701cd00d060bd800773e0241a0008b0001c81450241a676000380e098f83400c00070183e0d000798000e03834011e17b0001c9b03834000c6000180e09068023ac0007018001e0603d8000e138241a0017b0001c060680018136000380c025e82400c000701a3809068618011b0181c120d0030001c06450241b1a6
  | 6, 2, 15 => 0x4840c070483400c0e0300c043c04801c000e031ec124c0f30001c0603834ce9d6000380cb20680018c00048340013178a18000e0301ca0000630001c7403824bc106000380c071a834cec000701c000c118bd800ae030e81a000630001c0603835b80c60001c120d0012050c00038241a110819d8000e03c80120d0030001c9b010241a006
  | 6, 3, 0 => 0x1d00e090684420c06018084a0906801c000e032d4125033b0001c32038241a006000380c1a04834cec00072040e0d000318006a03008120d0030001c06451fc1a676000380c075e824cec0007018120d0048d8000e030081a0c33b0001c06049bc240f6000380c020494000c00070dc0e1f068018000e9101c120d33b0001c06039a018236
  | 6, 3, 1 => 0x380c0d002844cc000701804001349d8000e0301c12509330001c0704c941a10600039360704834cec00072040409068018000e0302498000f30001c06048781e676000380c090680248c00070181240000798000e0301c120d81b000cc06038101a006000380c0204834b6c0007018120d3384d80006038b01a0015b0001c06010001e266
  | 6, 3, 2 => 0x380c000f03046c0007018120007c458000e03024000f2a30001c06011081a006000386e070493000c0007018043c0003181c08030080e090038001c9004834002f6000380c0959034cec00070195a0d000998000e031a01a1e0630001c0603824a0676000380c09004a01ec00070dc0e09068018000e0301cde0c07b000000706844200c5
  | 6, 3, 3 => 0x180e092780022c00070181219002018000e03826540d0030001c0604964000f60017c0607048001ec00070184e0d000998000e03024000f4ab0001c06048003c65600039020704834cec000701812000c03d8000e0301c98001330001c060383cce266000380c095900100c00070180e40000998000e03008fe0d0030001d29038241a006
  | 6, 3, 4 => 0x380c073f834cec00070184482068018000e970241a000830001c06039081a6760017c0e09068025ac0e040180e3c04801c000e03024001e2730001c060382658006000180e090003cd2c0007018240d000318000e032281a0c33b0001c065c160000f6000380c8a0494000c0007018c409068018000e034ac120d33b000000e03078180f5
  | 6, 3, 5 => 0x380c070699018c00070180e00270998000e031ec121e07b0001c0603834009d60017c8a070483400c00074c00e090699d8000e03034001409b0001c0704a64012f6000380c090f19c46c00038241a00088418000e0307c1a0009b0001c06010f012676000380c07001944cc00070180400118998000e03000180f09b0001c81450241a006
  | 6, 3, 6 => 0x380c090008d2ac000701812400004d8000e03024001811b0001c060d02480006000380c09000781ec00070180e67118998000706800182f1430001c06048481a676000380c090015046c00070196a09280018000e03034000c4030001c0603ccc1a006000380c8a3f83400c0007018120d004c98000e030081a000630001c060383401316
  | 6, 3, 7 => 0xe03288120d33b0001c060383401366000380c070494000c00070180e092803d8000e032e0b00011b0001c060383419356000380c070483e68c000701812590008d8000204834002f1430001c060493000136000380c090686018c002f80c0e090008d80003038241a003230001c060483cce136
  | 7, 0, 0 => 0x1970070483400117000380c079c8241a007000380c070483400da7000380c0204834002670017c1c0704834002f700038ee0604834001e7000380c070483401387002b81c060382400237000380c023d8241a007000001c0603b6c1a006000008a06038241a006000380e0937834002f700039340603834000c7000001c060383418676004dc1c0604834001e7000001c0604ac81a006
  | 7, 0, 1 => 0x39a606038241a007000380c070680018287000380c07049bc00237000180e09068003c287000380e0906864002f700038d60704834002f7000001c81038241a006000380c0706800180f70017c1c03038241a007000380c8a038241a007000393406010241a007000380c0704800473a7000395206038241a007000380cb80483400137000001c06010241a676000001c06038001e266
  | 7, 0, 2 => 0x380c0906800273e7000380e3a04834002f7000380e092c034002f7001981c06038f01a007000380c020483400287000380c070483400697000380e7c0483400107000380c07068c400267000380c079e8241a007000380e0906800202f7002501c06038241a677004f01c06038241a0070017c1c060382400237000380c07048340064700038d603038241a0070003a760603834000c7
  | 7, 0, 3 => 0x1981c06038b01a007000001c06039fc1a006000380c070480020237000380c0704834ce267000380c07020241a007000380c7b038241a677000380c0706800220c7000001c06039081a006000380c070483400cb7000180e0906800221e700038ee060383400267000001c0603824de0f6000001c09068003c2f600038d6060382400237000380e0906800206770003806070483400107
  | 7, 0, 4 => 0x380c0704834002f7000000c07048b81a006000380d41038241a007001981c0603824000f7000001c06048003c23600038fc06038241a007000380c071d02400237000180e0924834002870003a800704834002f7000380c070496000237000380c079f8241a007000380c020483400117000180e680483400287000380c070483400307000393406038241a677000001c06010f012006
  | 7, 0, 5 => 0x17c1c0604834001e7000380c680d0241a007000380c070483466677000380c070483401437000380c070483400677000380c03038241a007000380c07048341e677000180e09068001828700038e8070483400107000380c0937834001e7000011a06038241a006000001c6b039241a006000380c070483401357000380c07a10241a007001e81c06038241a007000380d1c010241a007
  | 7, 0, 6 => 0x1c0706800200c6000001c84038241a006000001c06450241a67600038d60604834001e7000380e097d834002f7002501c06038249e007000000c07048001e286000380c092483400137000380c680483400137000380c07068004c137000180e092483400117000380c0704834ce2870003a8806038241a007000180e680483400117000001c07068004c2f6000380c0203824000f7
  | 7, 0, 7 => 0xc0704800220f60003a8c06038241a007000380c073783400267000380c07068001823700038e806038241a007000380c090680027457000001c0204834001060003934060382532007000380c070483422677000380c0906800201e7000392e06038241a007000001c060380046266000380e680b0241a007000380c090680018137000001c06048481a006000180e0906800220c7
  | 7, 0, 8 => 0x380c0706864002670017c1c9a038241a00700038d6060383400267000001c06510241a006000380c0704834cea47002501c070483400107000380c070483400657000380c071e024000f7001dc0c070483400287000180e096903400117000180ea604834001170017c1c0603834002670051c1c06038241a007000001c06048001e136000380cad038241a007000180e09068c400287
  | 7, 0, 9 => 0x1dc0c0704834001170003a9606038241a007000001c06010241a006005281c07048340010700038d69a038241a007000380c7b0387c1a007000380c070680020267000380c07048b0000f7000380c09068c400137000380c0704d241a007000380c27038241a007000380d48038241a007000180e09068c400117001981c0704834002f7000380c020483400187000001c0603834000c6
  | 7, 0, 10 => 0x380d4e038241a007000380c07a68241a007000000e09068005e2860003934070483400107000001c85038241a006000001c070483420676000001c06068003c266000380c071d03400267000001c060483400806000380e09068002026700038040704834002f7005301c06038241a007000001c06110241a006000001c773e0241a00600038ee06048340013700038f6070483400107
  | 7, 0, 11 => 0x180e090680022a57000380c7b038241a007000380e090680020287005481c06038241a007000001c070483400486000380c070483401517000380cb803834000c7000380e09068cc00107000380e0906800200f7000380d5003834000c7002b80c070483400287000380c0203824002370003a9e06038241a007000380c0704834ce237000380c37038241a007000180e090680026287
  | 7, 0, 12 => 0x380c7b0382498007002b80c070483400117000380e3c04834002f7002501c06038241a117000393406038241a007000001c06038241a676000380cb8010241a007000001c74038241a106000180e090680022137000001c0906800262f6000380c07378d41a00733038d606038241a008001cc1c06038241a677000000e0906800222f6000380c8c038241a007000000c070480046286
  | 7, 0, 13 => 0x380c073e024000f7000380c071e02400237000380c093783400137000180e093783400117000380c07048001e2f7001d08606038241a007000380c07068003c0c7005540c07048340028707018060704834000c8000001c060480046136000000c0704800222360003806070483532007000380c07068004d547000380e090680022107000001c063a8241a006000380c070483401537
  | 7, 0, 14 => 0x380cb8038241a677000180e090686400117000180e090680022d77000380c07048b000237001ac0c070483400117000180e3a0483400287000380c07ab0241a007000001c06450241a006000380c07048001e677000380c0303824000f7000380c0204834001e7000180e0906800202870017c1c0604834001370017c0c0704834001170003a7606038241a007000380c07708241a007
  | 7, 0, 15 => 0x38e80603824000f7000000c0906800221e60003ab006038241a007000180e092c03400117000001c06038249e006002701c070483400107000380c0734034000c7000380c0704834012d7000380c090680020137000380d1c038241a007000380c073f8241a677000380c0704d5c1a007000380c0704834cecd7000380c070483400117000180e0906aec0028700038d6060483400137
  | 7, 1, 0 => 0x380c0204834000c7000380c070483401047000388a06038241a007000380c070483401597000380c07048343c677000380c0906a64001e7000380c3c04834001e7000380e090680020237000380c0704834009d7002b81c061d0241a007000380e09068005ecb7000380c070483400a47000380c02049241a007000380c02340241a007000380c020383400267000380c0710834000c7
  | 7, 1, 1 => 0x5741c06038241a007003301c06038241a007000000c070680022266000380e0906800ce2f700038060704834002f70003a960603824000f7000001c060383400146000001c0601024000f6000001c070483400106000001c060387c1a006000380c0916034001e7000380c2703824000f7000380d5c038241a007000380d5b038241a007000001c0603800180f6000380c0704834015a7
  | 7, 1, 2 => 0x1cc1c06038241a007000180e090680022367000380c0704800ce237000380c030382400237000180e09378b81a007000380c07048340018700038ee0603834000c7000001c060483400a16000180e0906800235e7000380c07049241a677000380c07340241a677000380c0704800462f7000380c071e03400267000380c07068c4000c7000380c070b0241a007000001c06068004c136
  | 7, 1, 3 => 0x380c0704834012f7000001c060382480006000380c07048001e267000380c7b03824000f7005881c06038241a00700038e80704834002f7000001c06568241a00600038ee06010241a007000380c076d8241a007000001c06038241a006000380c0704836c2007000380c090680027607000380c070483418677000380c07049641a007000380c070483400957000380c0704800475f7
  | 7, 1, 4 => 0x380c09068003c2f7000380e09068005efa7000380c070680018137000380c02128241a007000001c0706800182f600038e8060382400237000380d63038241a007001980c070483400117000001c06138241a006000380c09378481a007000380c07048b81a007000380c070480046a1700039340603824000f7000380cb4010241a007000001c060382498006000001c06038241e676
  | 7, 1, 5 => 0x380e09068005f657000380d64038241a007000001c06038001823600038ee06038241a677000380cb8038241a007000380c09068003c677000380c0304834001e7000380c020483400137000380c0770824000f7000380d50038241a007000380c0704800466570001804070483400117000001c06039a01a0c6000001c0204834002f6000380c070483462677000380d4204834001e7
  | 7, 1, 6 => 0x17c1c06010241a007000000c090680022136000380c07068004c2f7000380c070483400557005981c06038241a007000380c02049bc1a007000380c07049401a6770017c1c0603834000c7000180e0906a6400287000380c0704800220f7000001c060382400656000001c060102400236002501c0704834002f7000380c0737834000c7000380e09068005eac7000380c073f8241a007
  | 7, 1, 7 => 0x380c84038241a00700039340704834002f7000380c0704834cf1a7000001c0603824004e6000180e0906a6400117000180e3c0483400117000001c0704834ce2f6000380e092483400107000380c0706800ce267000380c030383400267000380e09068004c2f7000180e091603400287000380c0706864000c700038e80604834001e700038f60704834002f700038d60603834000c7
  | 7, 1, 8 => 0x38e8060383400267000000c070b8241a006000380e09068005e287000380c021d0241a0070003934060382400237000380c02049601a007000001c0603824ce236000380e09068cc002f7000380e09068001e2f7000380c070480046267000001c06068003c0c6000380c7b0382400237000380c071d034000c7000380c0704834ce13700038d606010241a007000380c3c0483400137
  | 7, 1, 9 => 0x1b01c06010241a007000380c070483400de7000399406038241a007000380c070483432677005a01c06038241a00700038d606038241a677000380c078a0241a00700038ee6b038241a007000380c073402480007000380c07048841a007000380f5604834002f7000380d67038241a0070017c1c06038241a6770000138060382462006000380c07340241a007000380c07049bc1a677
  | 7, 1, 10 => 0x380c07048340048700038d606620241a0070003ad406038241a00700039340604834001e7000380c075e8241a007000380c0704b481a007000001c06048343c676000380c07530241a007000380c071d0241a677000380c07049601a677000380c09068003c267070180602038241a008000380c0704da41a007000001c060103400266000380c7b04834001e7000001c0603824000f6
  | 7, 1, 11 => 0x380cb4038241a007000180e090680022d17000380c070483401347000380cb803824000f7000001c060483400546000380c7b0383400267000380c0906800ce137000380c03048340013700038ee06038241a007002701c0704834002f7000180e7c048340011700038f637038241a007000380c09068cc001e7000380c0906800262f7000380c09068003c0f7000001c0613824000f6
  | 7, 1, 12 => 0x1c0704834002f6000380c07068001e267000380c070494000677000380c070483401077000001c06049641a00600000be03038241a006000001c060483400956000380c0203834000c7000380c25038241a007000380c07068004d537000001c060483400186000380c07049401a0070003934060383400267000380e0906800462f7000001c0603834ce2660701806071e0241a008
  | 7, 1, 13 => 0x17c1c06038241a007000001c97038241a006000380c071e034000c7000380c07049bc1a0070734c0c03038241a008000001c060680018136005ac1c06038241a007000001c0603824002360003902070483400677000380c07068004d277000001c060480046a16000000c070483400696000380c020483400807000380c07048003c0f7000001c065c1601a00600038e8060483400137
  | 7, 1, 14 => 0x380cb803824002370046c1c06038241a007000380c0704800180f7000380c0704db01a007000380c073f83400677000380c07068004c9d7000380c09068003c237000380c070483400d77000001c06038f06600600038d606038241a007000380c02038241a677000380c0734024000f7000380c021e0241a007000001c063d8241a1e600039700704834002f7000380c070483400c87
  | 7, 1, 15 => 0x38ee0603824000f7001b01c06038241a007000380c09068cc00137000001c37038241a006000380c09068001e137000380c07048003c237000380c02038f012007000380c071e0241a677000380c0706800462670003934060483400137000001c0604834ce13600038e806039081a007000380c09068004c137000380c7b0483400137000001c0604834001e6000380c092c834001e7
  | 7, 2, 0 => 0x380c070480018237000380c07048001e137000380c020483400677000380c03010241a00700038dc070483400107000380c02048f41a007000380c073402400237000380c070680018677000001c81038241a676000380c0303834000c7000001c060102432006000380c8a038241a677002688a06038241a007000380cb804834001e7000001c060383400266000001c0603824a0676
  | 7, 2, 1 => 0x380c07068003c267000001c0603834009d6000380c070483400807000001c06038d41a0060017c1c0603824000f7000180e0906800510f7000380c02038241a007000380c0704834cf26700038e806010241a007000380c07049bc000f7000000e090680022106000001c06039fc1a676000380ca2038241a00700038e80603834000c7000380c0704834002a7000380cb80383400267
  | 7, 2, 2 => 0x380c7b03834000c7002501c06110241a007000380c073403400267000380c8a0483400677000380c071e0241a007000001c06048003c0f6000380c0704960000f7000001c060483400136000380c090680026957000001c060d0241a006000380c09068003c0c7000001c0603af412006000001c0601034000c6000380c090680046137000380c03038241a677000380c6804834001e7
  | 7, 2, 3 => 0x381006038241a007000380c070480046137000001c0603824a0006000380c070483400577
  | 8, 0, 0 => 0x70180e090680046e000701c120d0004181c06038241a0008b8380c070483466007070180e09068001ee0e4d0180e0906801c000e0301c120d33b0380c07048340026707018f6070483400e00070180409068018000e0301c1a00063038e806038241a007070180e0906800cee0e0300c0e0906801c1c06039f0120d0038380c0704834002f7
  | 8, 0, 1 => 0x70180e090686400e0e358180e0906801cbe0e0301c120d0038380c07049bc1a007000380c070480046c0e0301c120d0004dc000e038241a0017b038ee06038241a007070180e09068c400e00070180e090003d81c06038241a000638380c07049241a007070180e680483400e0e0301c120d00079c1c065c01c120d0038001c06038241a006
  | 8, 0, 2 => 0x1c06038f0120d0038001c0604834001360701804070483400e00070180e0d000998000e030241a000f30380c07049601a007
  | 9, 0, 0 => 0x1c06038241a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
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
  | 0, 0 => 0x3c0fc0fc0fc000000000000000000000000000000000000000000000000000003ff000fff00000000000000000000000000000000000000000000000000000003e8fe2c20c2000000000000000000000000000000000000000000000000000003b8e3ea22ba700000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000000000000000003e8fe2fe2fe700000000000000000000000000000000000000000000000000003b8e3ee3ec3800000000000000000000000000000000000000000000000000000071dd1dd3df
  | 0, 1 => 0x38700000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000002a8a22a22ba7000000000000000000000000000000000000000000000000000000001c01c01800000000000000000000000000000000000000000000000000003ffe3fe3fc3800000000000000000000000000000000000000000000000000003ffa22a220000000000000000000000000000000000000000000000000000000330c3cc3cc3800000000000000000000000000000000000000000000000000003ffa22a22ba7
  | 0, 2 => 0x337dfd0000000000000000000000000000000000000000000000000000000000337000dfd00000000000000000000000000000000000000000000000000000003f8e221dd3df00000000000000000000000000000000000000000000000000003fffe3fe3fe7000000000000000000000000000000000000000000000000000003f03f03f03f0000000000000000000000000000000000000000000000000000280bc0bc0bc000000000000000000000000000000000000000000000000000000071dd00000000000000000000000000000000000000000000000000000000000070001dd000
  | 0, 3 => 0x300c1cc1cc1800000000000000000000000000000000000000000000000000000001c01c03c000000000000000000000000000000000000000000000000000003b8c3ce3ec3800000000000000000000000000000000000000000000000000002a85dda2245800000000000000000000000000000000000000000000000000002679e19e18600000000000000000000000000000000000000000000000000000300dc0dc0fc00000000000000000000000000000000000000000000000000000280a00a00b8000000000000000000000000000000000000000000000000000000001c01c03c7
  | 0, 4 => 0x3c0fc0fc0fc700000000000000000000000000000000000000000000000000000cf3c33c33c700000000000000000000000000000000000000000000000000003e8fe200000000000000000000000000000000000000000000000000000000000071dd1c03c700000000000000000000000000000000000000000000000000001575dd5dd45800000000000000000000000000000000000000000000000000003c0fc01c03c000000000000000000000000000000000000000000000000000002a8a3ea3ebbf00000000000000000000000000000000000000000000000000002af000bff000
  | 0, 5 => 0xfff000fff00000000000000000000000000000000000000000000000000002afbff00000000000000000000000000000000000000000000000000000000003c003ffc003f0000000000000000000000000000000000000000000000000000330c3c00000000000000000000000000000000000000000000000000000000000071dd01c018000000000000000000000000000000000000000000000000000000001c01c39f000000000000000000000000000000000000000000000000000000001c01c0180000000000000000000000000000000000000000000000000000000000ffffff
  | 0, 6 => 0x3c7000fdd00000000000000000000000000000000000000000000000000000003f8e22ffffff000000000000000000000000000000000000000000000000000022083c83c8380000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000000000022082082082000000000000000000000000000000000000000000000000000003ef000fff00000000000000000000000000000000000000000000000000000002a8a2200000000000000000000000000000000000000000000000000000000000071dd000387
  | 0, 7 => 0x330c3c3c33c700000000000000000000000000000000000000000000000000003f8ffe0000000000000000000000000000000000000000000000000000000000320c20c20c2000000000000000000000000000000000000000000000000000003b8e3ee3efbf0000000000000000000000000000000000000000000000000000330c3cc20c2000000000000000000000000000000000000000000000000000003c0fc000000000000000000000000000000000000000000000000000000000000071dd1c03c00000000000000000000000000000000000000000000000000000297a1da1db98
  | 0, 8 => 0x71dd1dd01800000000000000000000000000000000000000000000000000003e8fe21c03c700000000000000000000000000000000000000000000000000003ffa2200000000000000000000000000000000000000000000000000000000002a8820a2282000000000000000000000000000000000000000000000000000003ff1dd000000000000000000000000000000000000000000000000000000000033001cc3c01800000000000000000000000000000000000000000000000000002a8a22a228200000000000000000000000000000000000000000000000000000220820820ba7
  | 0, 9 => 0x2a8a2200038700000000000000000000000000000000000000000000000000003ffffffffc7800000000000000000000000000000000000000000000000000000c821e21e0180000000000000000000000000000000000000000000000000000280a00a00b8700000000000000000000000000000000000000000000000000002a8a22a2200000000000000000000000000000000000000000000000000000003e8c20fe2c200000000000000000000000000000000000000000000000000000330000c3c00000000000000000000000000000000000000000000000000000003f8fffe22fff
  | 0, 10 => 0x1dc1dc3d800000000000000000000000000000000000000000000000000000070001dd000000000000000000000000000000000000000000000000000000000701c1dd01800000000000000000000000000000000000000000000000000003ffe3fe3fc3f00000000000000000000000000000000000000000000000000003ffc20fffc200000000000000000000000000000000000000000000000000000007e221ddc20000000000000000000000000000000000000000000000000000000000000038700000000000000000000000000000000000000000000000000003f8e22e22fa7
  | 0, 11 => 0x3ffffffff00000000000000000000000000000000000000000000000000000002a8000a22387000000000000000000000000000000000000000000000000000030fc03c03c0700000000000000000000000000000000000000000000000000000071dd00000000000000000000000000000000000000000000000000000000000001dc1dc3df00000000000000000000000000000000000000000000000000003ff000000fff00000000000000000000000000000000000000000000000000002a8be2be2be70000000000000000000000000000000000000000000000000000300c00c00c00
  | 0, 12 => 0x3f8e22e22c2000000000000000000000000000000000000000000000000000003fffffc3cc3800000000000000000000000000000000000000000000000000000071dd1dd05800000000000000000000000000000000000000000000000000000071dd1dd00000000000000000000000000000000000000000000000000000000381e21e23e00000000000000000000000000000000000000000000000000000320de0de0fe70000000000000000000000000000000000000000000000000000320c3cc3cc380000000000000000000000000000000000000000000000000000150400400787
  | 0, 13 => 0x2afbffbffbff00000000000000000000000000000000000000000000000000003c7fc0fddfc000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000003ffffffe2fe700000000000000000000000000000000000000000000000000003ffc3cfffc3800000000000000000000000000000000000000000000000000003fffe200000000000000000000000000000000000000000000000000000000000000001dd3df0000000000000000000000000000000000000000000000000000337dfddfdfff
  | 0, 14 => 0x3fffc0ffffc000000000000000000000000000000000000000000000000000003e8000fe200000000000000000000000000000000000000000000000000000003c0fc0c00c0000000000000000000000000000000000000000000000000000003ff1ddfff3df00000000000000000000000000000000000000000000000000003fffffe22c2000000000000000000000000000000000000000000000000000003c71dd00000000000000000000000000000000000000000000000000000000000007df0007df000000000000000000000000000000000000000000000000000001f01f01f01f
  | 0, 15 => 0x3f8e3ee3ec3800000000000000000000000000000000000000000000000000003ff1ddfff00000000000000000000000000000000000000000000000000000003c01c0fc03c000000000000000000000000000000000000000000000000000003c0000fc000000000000000000000000000000000000000000000000000000003c7fddfddfdf00000000000000000000000000000000000000000000000000003fffffa220000000000000000000000000000000000000000000000000000000000fff000ba700000000000000000000000000000000000000000000000000002e8a22a22ba7
  | 1, 0 => 0x2afa22000000000000000000000000000000000000000000000000000000000003f01d03f01f00000000000000000000000000000000000000000000000000003ffa22fff00000000000000000000000000000000000000000000000000000003ff0001dd0000000000000000000000000000000000000000000000000000000287bdd0000000000000000000000000000000000000000000000000000000000330c3c01c01800000000000000000000000000000000000000000000000000003ffe22fffc20000000000000000000000000000000000000000000000000000001701d01d018
  | 1, 1 => 0x571dd1dd05800000000000000000000000000000000000000000000000000003f8000ffe00000000000000000000000000000000000000000000000000000003fffffc00c0000000000000000000000000000000000000000000000000000003c0fc0ffffff0000000000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000003f8fe2fe2fe0000000000000000000000000000000000000000000000000000003f03f03c03800000000000000000000000000000000000000000000000000003370001dd000
  | 1, 2 => 0x3ff820fff8200000000000000000000000000000000000000000000000000000000e22000c20000000000000000000000000000000000000000000000000000000701d01d01f00000000000000000000000000000000000000000000000000003fffff1dd3df00000000000000000000000000000000000000000000000000003ffe00fffc0000000000000000000000000000000000000000000000000000003e8fe2fe2fe000000000000000000000000000000000000000000000000000000473c31c13c700000000000000000000000000000000000000000000000000003e8fe2fc0fc0
  | 1, 3 => 0x2a8000ffffff00000000000000000000000000000000000000000000000000003f8e22a22ba700000000000000000000000000000000000000000000000000000071c11c13c700000000000000000000000000000000000000000000000000003fffffa22ba700000000000000000000000000000000000000000000000000003ff000a2200000000000000000000000000000000000000000000000000000003ffa22fffba700000000000000000000000000000000000000000000000000002a8000a220000000000000000000000000000000000000000000000000000000000fffe22fff
  | 1, 4 => 0x3fffff4004000000000000000000000000000000000000000000000000000000337dfdc3cc38000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000003f8e220000000000000000000000000000000000000000000000000000000000038022ffffff00000000000000000000000000000000000000000000000000003e0fe0fe0fe000000000000000000000000000000000000000000000000000001405c05c04400000000000000000000000000000000000000000000000000000000000dfdfff
  | 1, 5 => 0x3f8c3ce3ec3800000000000000000000000000000000000000000000000000003ffffffc0fc000000000000000000000000000000000000000000000000000003e8fc0fe2fc000000000000000000000000000000000000000000000000000000001dd0003df00000000000000000000000000000000000000000000000000003c0fc3fc0fc700000000000000000000000000000000000000000000000000003f8fc0fe2fc000000000000000000000000000000000000000000000000000003ffc00fffc0000000000000000000000000000000000000000000000000000000c8fff202fff
  | 1, 6 => 0x337c3cdfdc380000000000000000000000000000000000000000000000000000000fff0003df00000000000000000000000000000000000000000000000000003f8fe2fe2fe700000000000000000000000000000000000000000000000000003f8ffeffefff00000000000000000000000000000000000000000000000000000001c01c004000000000000000000000000000000000000000000000000000002bfa3fa3fbbf00000000000000000000000000000000000000000000000000003ff0000000000000000000000000000000000000000000000000000000000000000fdd000fdf
  | 1, 7 => 0x3fffff82082000000000000000000000000000000000000000000000000000001175dd5dd45800000000000000000000000000000000000000000000000000003a8e22e22fa700000000000000000000000000000000000000000000000000003e8e22e22fa700000000000000000000000000000000000000000000000000000071ddffffff0000000000000000000000000000000000000000000000000000330c20c3cc2000000000000000000000000000000000000000000000000000003c0fc0fe2fe000000000000000000000000000000000000000000000000000003f0ffcffcff8
  | 1, 8 => 0x3e8fe2be2be700000000000000000000000000000000000000000000000000003c7fdd00000000000000000000000000000000000000000000000000000000003ff000dfd00000000000000000000000000000000000000000000000000000003c0c00fc0c0000000000000000000000000000000000000000000000000000003e8e22fe2fa700000000000000000000000000000000000000000000000000003fffff0220200000000000000000000000000000000000000000000000000000220fff820fff00000000000000000000000000000000000000000000000000003c0fc0fc0fc0
  | 1, 9 => 0x3fffff000c380000000000000000000000000000000000000000000000000000000bff000bff0000000000000000000000000000000000000000000000000000330c20c20c2000000000000000000000000000000000000000000000000000003fffff000fff0000000000000000000000000000000000000000000000000000000fff00000000000000000000000000000000000000000000000000000000003ff1dd1dd3df000000000000000000000000000000000000000000000000000000701c1dd39f0000000000000000000000000000000000000000000000000000038022022020
  | 1, 10 => 0x700000000000000000000000000000000000000000000000000000000000002af1dda2200000000000000000000000000000000000000000000000000000003b8e3e0000000000000000000000000000000000000000000000000000000000338c3ec3ec3800000000000000000000000000000000000000000000000000003ffc3cc3cc3800000000000000000000000000000000000000000000000000002afbffa22ba7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a81c0be23c0
  | 1, 11 => 0x330e3ec3cc3800000000000000000000000000000000000000000000000000000471c11c104000000000000000000000000000000000000000000000000000003c0000fc000000000000000000000000000000000000000000000000000000000070001dd38700000000000000000000000000000000000000000000000000003b8e3ec3cc3800000000000000000000000000000000000000000000000000000071c01dd3c000000000000000000000000000000000000000000000000000000003ff0003ff0000000000000000000000000000000000000000000000000000007fff000000
  | 1, 12 => 0x2afa22bffba700000000000000000000000000000000000000000000000000003371dddfd3df0000000000000000000000000000000000000000000000000000000a22000ba70000000000000000000000000000000000000000000000000000150400ffffff00000000000000000000000000000000000000000000000000000001c0fc0fc0000000000000000000000000000000000000000000000000000000003f00003f0000000000000000000000000000000000000000000000000000330c3cc3cfbf0000000000000000000000000000000000000000000000000000330c3cc3cc38
  | 1, 13 => 0x3c33c700000000000000000000000000000000000000000000000000001575dd1dd05800000000000000000000000000000000000000000000000000003ff000fdd00000000000000000000000000000000000000000000000000000003f7ffd00000000000000000000000000000000000000000000000000000000000cf1c13c33c700000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000003c71ddfdd3df00000000000000000000000000000000000000000000000000000005dd000fff
  | 1, 14 => 0x3b8e3ee3ec3800000000000000000000000000000000000000000000000000003a8fe2fe2fe700000000000000000000000000000000000000000000000000003fffffe2200000000000000000000000000000000000000000000000000000003d0fc0fc0fc000000000000000000000000000000000000000000000000000003fffff00045800000000000000000000000000000000000000000000000000002278209fd82000000000000000000000000000000000000000000000000000002afa3fa3fbbf00000000000000000000000000000000000000000000000000000070001dd000
  | 1, 15 => 0x3f0e3ce3cc38000000000000000000000000000000000000000000000000000000001c01c01800000000000000000000000000000000000000000000000000003c8fc2fc2fc00000000000000000000000000000000000000000000000000000307000ddd00000000000000000000000000000000000000000000000000000002a8fffa22fff0000000000000000000000000000000000000000000000000000000a22000ba700000000000000000000000000000000000000000000000000001475dd5dd45800000000000000000000000000000000000000000000000000003c0fe2fc0fe7
  | 2, 0 => 0xfff00000000000000000000000000000000000000000000000000003ffe3ec3cc3800000000000000000000000000000000000000000000000000003e81c0fe23c7000000000000000000000000000000000000000000000000000000f00300300700000000000000000000000000000000000000000000000000000071c01dd3c700000000000000000000000000000000000000000000000000002209e09e0be000000000000000000000000000000000000000000000000000003ff000fffc2000000000000000000000000000000000000000000000000000003c8fc2fc2fc7
  | 2, 1 => 0xc3cc380000000000000000000000000000000000000000000000000000300c00c00f8700000000000000000000000000000000000000000000000000003ff00000000000000000000000000000000000000000000000000000000000002a8a22e22fa700000000000000000000000000000000000000000000000000000001c01c03c0000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000003ffe3e000000000000000000000000000000000000000000000000000000000003703d03d03f
  | 2, 2 => 0x1703f01d03f000000000000000000000000000000000000000000000000000015741d41d4180000000000000000000000000000000000000000000000000000300fffc00fff00000000000000000000000000000000000000000000000000003b0e3ce3cfb8000000000000000000000000000000000000000000000000000002f03f03f03f00000000000000000000000000000000000000000000000000003b8e22e22fa7000000000000000000000000000000000000000000000000000003f03f03f0380000000000000000000000000000000000000000000000000000330c3cffffff
  | 2, 3 => 0x2af0001dd0000000000000000000000000000000000000000000000000000000000c3c01cc3800000000000000000000000000000000000000000000000000000005ddffffff00000000000000000000000000000000000000000000000000003effffffffff00000000000000000000000000000000000000000000000000003ffffffffc3800000000000000000000000000000000000000000000000000003c0e00e00c0000000000000000000000000000000000000000000000000000003bf000fff00000000000000000000000000000000000000000000000000000002a8a3e01c018
  | 2, 4 => 0x8820220238700000000000000000000000000000000000000000000000000002a8a22a2282000000000000000000000000000000000000000000000000000002af1ddbff3df000000000000000000000000000000000000000000000000000000701d01d39f00000000000000000000000000000000000000000000000000000001c01c03c000000000000000000000000000000000000000000000000000003ffa22fff82000000000000000000000000000000000000000000000000000003fffff2020000000000000000000000000000000000000000000000000000000307c00dddc00
  | 2, 5 => 0x5dd0004580000000000000000000000000000000000000000000000000000300c00dc0c000000000000000000000000000000000000000000000000000000000fffffffff00000000000000000000000000000000000000000000000000002b8a22a22ba700000000000000000000000000000000000000000000000000003f0fe0fe0fe000000000000000000000000000000000000000000000000000002270009fd00000000000000000000000000000000000000000000000000000003ff000bff000000000000000000000000000000000000000000000000000000003f03f03f3bf
  | 2, 6 => 0x3fffff1c03c0000000000000000000000000000000000000000000000000000008f3c33c33c700000000000000000000000000000000000000000000000000000c820220200000000000000000000000000000000000000000000000000000001504004004000000000000000000000000000000000000000000000000000000370c3cc3cc38000000000000000000000000000000000000000000000000000000701d01d01800000000000000000000000000000000000000000000000000000c73c13c13c700000000000000000000000000000000000000000000000000003ffc20fffc20
  | 2, 7 => 0x3bffffffffff00000000000000000000000000000000000000000000000000000280220220270000000000000000000000000000000000000000000000000000337dfd1dd3df00000000000000000000000000000000000000000000000000003fffffdfdfff00000000000000000000000000000000000000000000000000003ff01cfff01800000000000000000000000000000000000000000000000000001575dd0000000000000000000000000000000000000000000000000000000000307ddddddfdf0000000000000000000000000000000000000000000000000000000000e22c20
  | 2, 8 => 0x3fffffa00b8000000000000000000000000000000000000000000000000000003ffc3c000000000000000000000000000000000000000000000000000000000003f03f00000000000000000000000000000000000000000000000000000000003fffc0fc0fc0000000000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000330dfcdfcff800000000000000000000000000000000000000000000000000003ff000fc000000000000000000000000000000000000000000000000000000003c0ffffc0fff
  | 2, 9 => 0x3ff1c0fff3c000000000000000000000000000000000000000000000000000003c7fdd1dd3df00000000000000000000000000000000000000000000000000003b8000e3e00000000000000000000000000000000000000000000000000000003fffffc3c00000000000000000000000000000000000000000000000000000003ff000fff38700000000000000000000000000000000000000000000000000003fffff1dd0000000000000000000000000000000000000000000000000000000287bddbddbdf00000000000000000000000000000000000000000000000000003e8fe2a22ba7
  | 2, 10 => 0x2afbff1dd3df0000000000000000000000000000000000000000000000000000330fffc3cfff00000000000000000000000000000000000000000000000000003ff000ffffff00000000000000000000000000000000000000000000000000000c03c03c03c000000000000000000000000000000000000000000000000000000cf3c300000000000000000000000000000000000000000000000000000000003fffffffffc000000000000000000000000000000000000000000000000000000003c30003c700000000000000000000000000000000000000000000000000003c0fdcfdcfd8
  | 2, 11 => 0x11041c41c41800000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000003fffffbffbff00000000000000000000000000000000000000000000000000003f0fc0ffcfc000000000000000000000000000000000000000000000000000003f7ffdffdfff00000000000000000000000000000000000000000000000000001570005dd000000000000000000000000000000000000000000000000000000003f00003f00000000000000000000000000000000000000000000000000000003fffddffffdf
  | 2, 12 => 0x3f0000ffc00000000000000000000000000000000000000000000000000000003ffffffffba70000000000000000000000000000000000000000000000000000000fc0000fc000000000000000000000000000000000000000000000000000003f0ffcc3cc3800000000000000000000000000000000000000000000000000003c7fddfc0fc000000000000000000000000000000000000000000000000000003ffffffff3df0000000000000000000000000000000000000000000000000000007fff1ddfff000000000000000000000000000000000000000000000000000003003c03c038
  | 2, 13 => 0x2a8a22ffffff00000000000000000000000000000000000000000000000000003fffffe3efbf00000000000000000000000000000000000000000000000000003fffc0fff00000000000000000000000000000000000000000000000000000002279fd9fdbff00000000000000000000000000000000000000000000000000003fffffffcff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c4fc8fc8fd000000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003edfefdacefd00000000000000000000000000000000000000000000000000003bbeffa77baf00000000000000000000000000000000000000000000000000003ff11011000000000000000000000000000000000000000000000000000000003edfeffeffff00000000000000000000000000000000000000000000000000003bbeffefffff00000000000000000000000000000000000000000000000000003fffffffffff
  | 0, 1 => 0x2a9a67a67baf00000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000002a9a67a67baf0000000000000000000000000000000000000000000000000000332cbccbccf9000000000000000000000000000000000000000000000000000001201001000000000000000000000000000000000000000000000000000000003ffb77b773060000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000003ffb77b77baf
  | 0, 2 => 0x3fffff11020400000000000000000000000000000000000000000000000000003ff110fff1020000000000000000000000000000000000000000000000000000000000eefdfb00000000000000000000000000000000000000000000000000000cd343343306000000000000000000000000000000000000000000000000000003b03703702f00000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000003ff110fff102
  | 0, 3 => 0x332cbccbccf900000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003bbcbceffdfb00000000000000000000000000000000000000000000000000002a9488a6755200000000000000000000000000000000000000000000000000002649249248a900000000000000000000000000000000000000000000000000003c4fc8fc8fd00000000000000000000000000000000000000000000000000000280a40a40b8000000000000000000000000000000000000000000000000000003edfeffeffff
  | 0, 4 => 0x3edfeffeffff00000000000000000000000000000000000000000000000000000cd34334330600000000000000000000000000000000000000000000000000003edfef10020400000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000015659859845000000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003bbeffefffff00000000000000000000000000000000000000000000000000003ff110fff102
  | 0, 5 => 0xeef000efd00000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000003c4127fc812d0000000000000000000000000000000000000000000000000000332cbc01000000000000000000000000000000000000000000000000000000003fffffdbcefd00000000000000000000000000000000000000000000000000003bbeffefffff00000000000000000000000000000000000000000000000000003bbeffcbcefd0000000000000000000000000000000000000000000000000000000000eefdfb
  | 0, 6 => 0x3ff110fff1020000000000000000000000000000000000000000000000000000000000eefdfb0000000000000000000000000000000000000000000000000000332cbccbccf90000000000000000000000000000000000000000000000000000000eefeef30600000000000000000000000000000000000000000000000000002208248248a900000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000002a9a6700020400000000000000000000000000000000000000000000000000003fffffb77baf
  | 0, 7 => 0x332cbc25310200000000000000000000000000000000000000000000000000003fffff1102040000000000000000000000000000000000000000000000000000320caccaccf900000000000000000000000000000000000000000000000000003bbeffefffff0000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000003c4fc810020000000000000000000000000000000000000000000000000000003ffffffd8fd40000000000000000000000000000000000000000000000000000292a50a50b80
  | 0, 8 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003edfeffeffff00000000000000000000000000000000000000000000000000003ffb7711020400000000000000000000000000000000000000000000000000002a9824a679ab00000000000000000000000000000000000000000000000000003fffff1102040000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000002a9a67a67baf
  | 0, 9 => 0x2a9a67a67baf00000000000000000000000000000000000000000000000000001565985984500000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000002a9a67a6730600000000000000000000000000000000000000000000000000003eddacfefdfb0000000000000000000000000000000000000000000000000000332010cbc0000000000000000000000000000000000000000000000000000000000eef000efd
  | 0, 10 => 0x3f6ffcffcff900000000000000000000000000000000000000000000000000003ffb77fff30600000000000000000000000000000000000000000000000000003ffdbcfffdfb000000000000000000000000000000000000000000000000000003b03703702f00000000000000000000000000000000000000000000000000003ffdbcfffdfb00000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003a9eefeeffff00000000000000000000000000000000000000000000000000002a9a67a67baf
  | 0, 11 => 0x3ffffffff30600000000000000000000000000000000000000000000000000002a9a67a67baf0000000000000000000000000000000000000000000000000000309c8bc8bcd600000000000000000000000000000000000000000000000000003fffffd98ed400000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ff110110cf900000000000000000000000000000000000000000000000000003edfeffeffff0000000000000000000000000000000000000000000000000000300c88c88cd0
  | 0, 12 => 0x3fffffdbcefd000000000000000000000000000000000000000000000000000015659859845000000000000000000000000000000000000000000000000000003ffffffff30600000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003edfeffeffff0000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000002a9a67a67baf
  | 0, 13 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffd8ffffd200000000000000000000000000000000000000000000000000003c4100fc810000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffdbcfffdfb00000000000000000000000000000000000000000000000000003fffff1102040000000000000000000000000000000000000000000000000000000000eefdfb00000000000000000000000000000000000000000000000000003fffffffffff
  | 0, 14 => 0x3fffd8ffffd200000000000000000000000000000000000000000000000000003ed100fef10200000000000000000000000000000000000000000000000000003c4fc8d88ed000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000000006cb000654000000000000000000000000000000000000000000000000000001b013013006
  | 0, 15 => 0x332cbccbccf900000000000000000000000000000000000000000000000000003ffffffff30600000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003c4100fc810000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffb773060000000000000000000000000000000000000000000000000000000eef000aad00000000000000000000000000000000000000000000000000002a9a67a67baf
  | 1, 0 => 0x3ffb77110204000000000000000000000000000000000000000000000000000003b03703702f00000000000000000000000000000000000000000000000000003ffb77fff30600000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003fffff1102040000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000003ff110fff1020000000000000000000000000000000000000000000000000000012010010000
  | 1, 1 => 0x5611011000000000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003fffffd98ed400000000000000000000000000000000000000000000000000003c4fc8fefffb0000000000000000000000000000000000000000000000000000000000ec8dd000000000000000000000000000000000000000000000000000003c4fc8fc8fd0000000000000000000000000000000000000000000000000000003b03703402d00000000000000000000000000000000000000000000000000003ff110fff102
  | 1, 2 => 0x3ff934fff9ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b03703702f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003c4fc8fc8fd0000000000000000000000000000000000000000000000000000004434310020400000000000000000000000000000000000000000000000000003edfeffc8fd4
  | 1, 3 => 0x2a9000eefdfb00000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000000cd34334330600000000000000000000000000000000000000000000000000003fffffb77baf00000000000000000000000000000000000000000000000000003ff110b7710200000000000000000000000000000000000000000000000000003ffb77fffbaf00000000000000000000000000000000000000000000000000002a9000a671020000000000000000000000000000000000000000000000000000000eef000efd
  | 1, 4 => 0x3fffff11020400000000000000000000000000000000000000000000000000003fffffdbcefd0000000000000000000000000000000000000000000000000000332cbc01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eefdfb00000000000000000000000000000000000000000000000000003e4fecfecff900000000000000000000000000000000000000000000000000001445885884500000000000000000000000000000000000000000000000000000000000eefdfb
  | 1, 5 => 0x332cbccbccf900000000000000000000000000000000000000000000000000003ffffffd8fd400000000000000000000000000000000000000000000000000003edfc8feffd20000000000000000000000000000000000000000000000000000000eef000efd00000000000000000000000000000000000000000000000000003c4fcbfc8fd400000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003ffd98fffdd20000000000000000000000000000000000000000000000000000000eef000efd
  | 1, 6 => 0x3ffdbcfffdfb0000000000000000000000000000000000000000000000000000000eef000efd00000000000000000000000000000000000000000000000000003edfeffeffff00000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000014458858845000000000000000000000000000000000000000000000000000002bba77a77baf00000000000000000000000000000000000000000000000000003ffb771102040000000000000000000000000000000000000000000000000000000eef000efd
  | 1, 7 => 0x3fffff934aad000000000000000000000000000000000000000000000000000015659859845000000000000000000000000000000000000000000000000000003a9eefeeffff00000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003f6ffcffcff9
  | 1, 8 => 0x3edfeffeffff00000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003c4d88fc8dd000000000000000000000000000000000000000000000000000003edfeffeffff00000000000000000000000000000000000000000000000000003fffff1102040000000000000000000000000000000000000000000000000000220eef824efd00000000000000000000000000000000000000000000000000003edfeffc8fd4
  | 1, 9 => 0x3fffff110efd0000000000000000000000000000000000000000000000000000000eef000efd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffff110efd0000000000000000000000000000000000000000000000000000000eef00020400000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 1, 10 => 0x3ff11011000000000000000000000000000000000000000000000000000000003fffffb7730600000000000000000000000000000000000000000000000000003bbeff0102040000000000000000000000000000000000000000000000000000332cbccbccf900000000000000000000000000000000000000000000000000003ffdbcdbccf900000000000000000000000000000000000000000000000000003fffffb77baf00000000000000000000000000000000000000000000000000002a9a6700020400000000000000000000000000000000000000000000000000003edfc8feffd2
  | 1, 11 => 0x332cbccbccf9000000000000000000000000000000000000000000000000000004410010000000000000000000000000000000000000000000000000000000003c4d88fc8dd000000000000000000000000000000000000000000000000000003ffb77fffbaf00000000000000000000000000000000000000000000000000003bbeffcbcefd00000000000000000000000000000000000000000000000000003fffd8ffffd2000000000000000000000000000000000000000000000000000000026700022d00000000000000000000000000000000000000000000000000003fffff110204
  | 1, 12 => 0x3ffb77fffbaf00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002a9a67a67baf0000000000000000000000000000000000000000000000000000000000eefdfb00000000000000000000000000000000000000000000000000003c4fc8fc8fd0000000000000000000000000000000000000000000000000000000002700002d00000000000000000000000000000000000000000000000000003bbeffefffff00000000000000000000000000000000000000000000000000003bbcbceffdfb
  | 1, 13 => 0x243102000000000000000000000000000000000000000000000000000015659859845000000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000000cd34334330600000000000000000000000000000000000000000000000000003fffffb7730600000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000000488000cf9
  | 1, 14 => 0x332cbccbccf900000000000000000000000000000000000000000000000000003edfeffeffff00000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003fffff11065400000000000000000000000000000000000000000000000000003ff934fff9ab00000000000000000000000000000000000000000000000000002bba77a77baf00000000000000000000000000000000000000000000000000003ff934fff9ab
  | 1, 15 => 0x332cbccbccf900000000000000000000000000000000000000000000000000003bbcbceffdfb00000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000002a9eefa67fff0000000000000000000000000000000000000000000000000000000a67000aad000000000000000000000000000000000000000000000000000015659859845000000000000000000000000000000000000000000000000000003c4feffc8ffd
  | 2, 0 => 0xcf900000000000000000000000000000000000000000000000000003fffffdbcefd00000000000000000000000000000000000000000000000000003edfeffeffff000000000000000000000000000000000000000000000000000000900300300600000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003e4fecfecff900000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003cdfcbfcbfd6
  | 2, 1 => 0xcaccf900000000000000000000000000000000000000000000000000003a9eefeeffff00000000000000000000000000000000000000000000000000003ff110b7710200000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000003e4fecfecff900000000000000000000000000000000000000000000000000003ff110b7710200000000000000000000000000000000000000000000000000003fffff110204000000000000000000000000000000000000000000000000000003b03703702f
  | 2, 2 => 0x1203701002d00000000000000000000000000000000000000000000000000000120100100000000000000000000000000000000000000000000000000000000300eefc88efd00000000000000000000000000000000000000000000000000003b2efcefcff9000000000000000000000000000000000000000000000000000003b03703702f00000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000000120100100000000000000000000000000000000000000000000000000000000332cbceffdfb
  | 2, 3 => 0x3ff110fff1020000000000000000000000000000000000000000000000000000332cbccbccf90000000000000000000000000000000000000000000000000000000488eefdfb00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003bbeffcbcefd
  | 2, 4 => 0x89243243306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002bba77a77baf00000000000000000000000000000000000000000000000000003edfeffc8fd400000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003fffff11020400000000000000000000000000000000000000000000000000003ffd98fffdd2
  | 2, 5 => 0x48800045000000000000000000000000000000000000000000000000000003c4d88fc8dd00000000000000000000000000000000000000000000000000000000eefeeffff00000000000000000000000000000000000000000000000000002a9a67a67baf00000000000000000000000000000000000000000000000000003c4fc8fc8fd000000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000003ff110fff10200000000000000000000000000000000000000000000000000002bba77a77baf
  | 2, 6 => 0x3ffffffd8fd400000000000000000000000000000000000000000000000000000cd343343306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000332cbccbccf9000000000000000000000000000000000000000000000000000001201001000000000000000000000000000000000000000000000000000000000cd34334330600000000000000000000000000000000000000000000000000003ff110fff102
  | 2, 7 => 0x3fffffffffff000000000000000000000000000000000000000000000000000002902702702f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffdbcfffdfb000000000000000000000000000000000000000000000000000015659811000000000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000000000000000
  | 2, 8 => 0x3fffffb50b8400000000000000000000000000000000000000000000000000003ffdbc110000000000000000000000000000000000000000000000000000000003b03701000400000000000000000000000000000000000000000000000000003fffd8fd8fd0000000000000000000000000000000000000000000000000000000000002702b00000000000000000000000000000000000000000000000000003f6ffcffcff900000000000000000000000000000000000000000000000000003ff110fd810000000000000000000000000000000000000000000000000000003c4feffc8ffd
  | 2, 9 => 0x3fffd8ffffd200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003bb010eff10200000000000000000000000000000000000000000000000000003fffffdbc20400000000000000000000000000000000000000000000000000003ffb77fffbaf00000000000000000000000000000000000000000000000000003ffffffff30600000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003edfefb67baf
  | 2, 10 => 0x3fffffffffff0000000000000000000000000000000000000000000000000000332effcbcefd00000000000000000000000000000000000000000000000000003ff110fffdfb00000000000000000000000000000000000000000000000000000c434034030000000000000000000000000000000000000000000000000000000cd34310020400000000000000000000000000000000000000000000000000003fffffffffd6000000000000000000000000000000000000000000000000000000024300020400000000000000000000000000000000000000000000000000003f6ffcffcff9
  | 2, 11 => 0x11249849845000000000000000000000000000000000000000000000000000003c4fc810020000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003f6fd8ffcfd000000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000156110598000000000000000000000000000000000000000000000000000000003b01003700200000000000000000000000000000000000000000000000000003fffffffffff
  | 2, 12 => 0x3f6110ffc10000000000000000000000000000000000000000000000000000003ffffffffbaf0000000000000000000000000000000000000000000000000000000ec8000ed000000000000000000000000000000000000000000000000000003f6ffcdbcef900000000000000000000000000000000000000000000000000003ffffffd8fd400000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000032034034029
  | 2, 13 => 0x2a9a67eeffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffd8fff30200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffcffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 365 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 365 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 365 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 365 then wireAt i else 0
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
  | 5 => 1
  | 6 => 229
  | 7 => 150
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x44fcc829
  | 6, 0 => 0x2f71dd062cdb62292c9221e72c05dd8b2ba8843d2b694f542ac299d12aaf4fd82a7a04d9298caa252802113427a98b8026b8bfe523b5113223a8da9422e5cd9a228dce7420d3d93220a99be12039fdd71fe205301f21d40d1d62fcac1d2df3421d0f04c81cc996191bdc203c1a194b96184d71d41795c8011780280516e53d67167b58e8146dd67813e23a6c13b13c8e12ded9d7126c23b311418fe40feca8e60f84eaa20f39231c0f0151b40ed226160eccb7400ea563de0e86e90d0d8687440d8147990bddc42c0b760dc10a5a9dcf0a4b7ec00a38672e09c80e50094cec4208d38c9608c0717606b6b95901eed61c01eda1a0018fecda010c7f3d001d03d1
  | 6, 1 => 0x6b7905a66ab1987a6a2f9d6769d48a4a69904ec9697ea8156974934767c9927666cfa9b565e9720465c050c665b987f06443fb2d62cb23296002554b5f734c1e5f67b3fd5f0e1b925f0bb3465ec6a52c5cfc81f05c2df5455a85e4375a5ed85d5a2cc3f458d7e68458814a3c5773bdf356d85873560ee9495214eb3151b439c4510f3df750e4827550de6ef950042a014fb3bf4e4f852c6d4ecd1a174eccc47a4ec6057e4c6f5f184b156432486c4061447cdcfa419ab8da419260b7417c5d42409f53bf3fa021c53f313b653ebf5c103d3317003bae988238a997b93628707533f546733395cf30336d7660333edbfe332ee49d30bf5dbd30b17a1b30a8bdc9
  | 6, 2 => 0xb532e0c3b3a2f845b35cbdfab2a179deb0b62913b0167aacafecda51aeb1faadae651889aa4ba25ea6cff7bda24d3e86a145137c9dccd3d09bb71da19a6cd13e99cbdbf399a10e5a9985f441992c8d559585b090956cd1a794e7b02b949e730693d5244493b9e11e933339f892d67fed90fb2869902d5b0c8d4c5c1c8ce6acb389e9d6fb88b703e687e448f086422ece861497468533d5f584dc3cd9839e15bd81f0164c8192eb998182b75980f382ad7f5b88137e09b8877de7889a7d775f757d58b3167d2fce9f7d2b6347787c2012772d50a8767d73b3764d3db5762c3e5d71a8d4f071317ba96fcecbca6e13b8366d5d4dc16d55df3e6cd3af3b6c5e9d66
  | 6, 3 => 0xfad3ffe0f61649e1f3c7c120f30425ecf183bd6ff0ffaaaeeeb6c0aeec9b9a5cebf6128debed4b1aeafc481de9bd95f2e526679de0b0c46fde3480bcdb2c04c2d5e22a4fd58a9b5ad4ae457dd43a869fd1793065cf6ae6fbca0bef32c7c050a8c6fa342cc4d78a53c430c904c3248b03c060a091bf625b31bebd2cbbbc0e880fb8a2345fb7e923a8b749d50ab60e55c3b53b688a
  | 7, 0 => 0x5310cae851d26b8151529dc44e7e3e764de5a5bd4d8180284d2f3c8a4ca3de694b36c4a049c137dd47e56217470ecdb246f3f1d645d1eda144efaef6448b58424488eff63d084ce73b9517d93b8c25f93661bf2533513a60313507a63092a0e22cf45da3292e66d928f185fd288a2e342538d78524c4815c24bad1af23bebf212238380d2232fccd21da3c20212bd5321f51e26a1ed943511c91f0b51c8eac3c1bf4df671ac1d9641a28899f19e4b4771983ef5b1972832318bc18ae17c2485d17a485a0159b56a60f88aeee0e62c7b30d31a8270ad13d330a6ce67f08a31ba206c8af810626d8910621f9fe0402104d0346c6ec020c3b230122554d002f4827
  | 7, 1 => 0xc68acfd0c5e70d4cc5ca4838c4cca2acc0a94172c09467eac0425ccabb5f66ffba2b822db8b93da7b19e29acb158ad0fb0bd8805af99e6ccaf0a244eae31a166adf473f8ab7128a0aa7319c3a837e8f9a3dc3944a0e18795a022680c9de491ff9839f57d976de83c967edfc8966e67f09437159c92a935379244de83924276378ff96af68a0e7ad08863d05b868acfaf84d2c1758302b3d68130b34b7a5ac63379ff8fe978ba6f2e7547f2db748bed826c96dad26c4c1a4e6bf88c416bbf6b7e6941528868c0f37f66c315d26640f86d6608c41362a89ff762125aeb602edf6e5fecffb25f01c3325eec2d245db7a25f5ab5abb1560409b254bb1162538ed0be
  | 7, 2 => 0xfee14d72f542c7dcf303c3f4f0457ffeefb5a3deeeca28f2ec58a0dbec01c0ebe4386609e1edd638df1b03fddccedae9dc851221dc5b1b28db7c6105db27b5cbda5e734ed982c8fbd7fdd228d7c3a15eca94fea2c8357a45
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10c100
  | 6, 0 => 0x10000000000001000000000000200000000000020000000000000000000000000200000000000000000000000001000000000000200000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000200000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000002
  | 6, 1 => 0x20000000000002000000000000100000000000000000000000002000000010c10000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000002000000000000000000000000000000000000002000000000000200000000000000000000000000000000000000000000000000020000000000002000000000000200000000000000000000000001000000000000000000000000010000000000000
  | 6, 2 => 0x20000000000000000000000000000000000000000000000000002000000000000200000000000010000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000200000000000020000000000002000000000000100000000000010000000000002000000000000100000000000020000000000001000000000000200000000000000000000000001000000000000200000000000000000000000000000000000000200000000000020000000000000
  | 6, 3 => 0x20000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000002000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000000000000000000002000000000000100000000000010000000000001000000000000000000000000020000000000002000000000000000000000000020000000000001000000000000000000000000010000000000000
  | 6, 4 => 0x2000000000000200000000000000000000000002000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000020000000000002000000000000100000000000000000000000002000000000000100000000000000000000000000000000000000100000000000020000000000001000000000000000000000000000000000000001000000000000200000000000000000000000000000000000000000000000000010000000000002
  | 6, 5 => 0x100000000000000000000000001000000000000200000000000010000000000000000000000000200000000000010000000000002000000000000200000000000000000000000002000000000000000000000000020000000000000000000000000200000000000000000000000000000000000000000000000000010000000000001000000000000100000000000010000000000002000000000000100000000000000000000000002000000000000000000000000000000000000000
  | 6, 6 => 0x100000000000000000000000001000000000000200000000000010000000000002000000000000000000000000000000000000000000000000000200000000000020000000000000000000000000100000000000010000000000000000000000000200000000000020000000000001000000000000200000000000000000000000001000000000000000000000000000000000000002000000000000000000000000020000000000000000000000000000000000000000000000000002
  | 6, 7 => 0x2000000000000200000000000010000000000001
  | 7, 0 => 0x1000000000000000000000000020000000000000000000000000200000000000000000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000002000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000200000000000010000000000000000000000000000000000000020000000000000000000000000200000000000010000000000000
  | 7, 1 => 0x20000000000001000000000000200000000000010000000000002000000000000000000000000020000000000000000000000000000000000000000000000000002000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000020000000000001000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000200000000000020000000000002
  | 7, 2 => 0x10000000000001000000000000100000000000000000000000001000000000000200000000000000000000000001000000000000200000000000010000000000001000000000000000000000000020000000000001000000000000200000000000000000000000001000000000000200000000000000000000000001000000000000200000000000000000000000002000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000100000000000010000000000002
  | 7, 3 => 0x10000000000000000000000000100000000000020000000000000000000000000000000000000020000000000002000000000000000000000000020000000000001000000000000200000000000020000000000001000000000000200000000000010000000000000000000000000000000000000010000000000000000000000000200000000000000000000000002000000000000200000000000000000000000000000000000000000000000000020000000000001000000000000000000000000000000000000000
  | 7, 4 => 0x1000000000000100000000000000000000000000000000000000000000000000020000000000000000000000000200000000000000000000000001000000000000100000000000010000000000001000000000000000000000000020000000000001000000000000000000000000020000000000002000000000000100000000000020000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 140 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 140 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 894 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 894 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 564 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 564 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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

def target (x : Fin 6 → Bool) : Bool := (12297264087431684224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [0, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_77145__k10_aux

theorem PEqualNP.Outside.V_meta_77145__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297264087431684224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297264087431684224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77145__k10_aux.upper, PEqualNP.Outside.V_meta_77145__k10_aux.lower⟩
