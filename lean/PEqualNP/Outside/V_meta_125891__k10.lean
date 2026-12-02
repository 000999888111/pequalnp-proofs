import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125891__k10_aux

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

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc33ff33ff33ff00cc33ff33ff33ff00cc33ff33ff33ff00cc33ff33ff33ff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0ccf3ff33ff33fff0ccf3ff33ff33fff0ccf3ff33ff33fff0ccf3ff33ff33ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0ccf3ffb3ffb3fff0ccf3ffb3ffb3fff0ccf3ffb3ffb3fff0ccf3ffb3ffb3ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_58
def pairsG : List (Nat × Nat) := [(10, 2), (10, 8), (48, 16), (26, 18), (26, 24), (56, 24), (48, 32), (42, 34), (42, 40), (56, 40), (48, 50), (58, 50)]
def r1sG : List Nat := [10, 10, 48, 26, 26, 56, 48, 42, 42, 56, 48, 58]
def r2sG : List Nat := [2, 8, 16, 18, 24, 24, 32, 34, 40, 40, 50, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [64021755724290]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd59b0905930e3ef36afaed4d6a280ab860dc70ba2ed5d437209909ff
  | 4, 0 => 0xd2fd553f8a9a258e87ff54455f4bd11c45728a33209909ff1d5f388d0d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000800080001400140014001400028282828282d05040400000000a0a08080808080941400000000000280028002800280404040404040404
  | 0, 1 => 0x505040405050404a0a00000a0a000141414140000000000028280000282901010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2183207320631053410331032103
  | 4, 0, 0 => 0xab104ac104ab184b2104ab07402103ab064a1094
  | 5, 0, 0 => 0xab104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x99b44419bfe4fffe64bbb99b
  | 0, 1 => 0xfffe7cfe4183664
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccd3ffc80c89c00332c89
  | 0, 1 => 0xcbdc3cfc03c3376
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(10, 2), (14, 6), (10, 8), (14, 12), (14, 46), (48, 16), (26, 18), (52, 20), (30, 22), (26, 24), (56, 24), (30, 28), (30, 62), (48, 32), (42, 34), (52, 36), (42, 40), (56, 40), (42, 46), (48, 50), (58, 50), (52, 54), (52, 60), (56, 60), (58, 62)]
def r1sG : List Nat := [10, 14, 10, 14, 14, 48, 26, 52, 30, 26, 56, 30, 30, 48, 42, 52, 42, 56, 42, 48, 58, 52, 52, 56, 58]
def r2sG : List Nat := [2, 6, 8, 12, 46, 16, 18, 20, 22, 24, 24, 28, 62, 32, 34, 36, 40, 40, 46, 50, 50, 54, 60, 60, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 7
  | 5 => 47
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcbaeb876bcde28af5fcadbce5d7990ba5244d2e338a04d152afbc68e
  | 5, 0 => 0xfddc0404fd04ad03f4275665f39b2412e276f2b0da2bf89fcf61b1a7c6330426c492eaf1c018f42bc00b1552bcda4e93ba6b48c4b498a206b26930b2ac1fffb2a98e952ea540dc19a0d445b493787a54915cd8778d6e134d8a42ac83857d86338115d2167b57183c6af18b0562865e7d55fe2e2e510f466e4c93db9b4baf2d784a70dfc0473ad308439e009f41682c4a3bdb189135f97a1831c95a622c14d1472bbef35b2afbc68e24da804717b655ee1753189b11abeee7083179fb
  | 6, 0 => 0xfd6d7d12f438b0ceef945754d1229a47c872f5e8b88e7d9fb0c2758fa4e5cfaca21300479e7b792b9c08994085d3f3cd8159b5297fc98cc67d2307bf616ad6cd4a8681084a759e842e36920a20b8053b1a3d9d9101faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa008800aa00880155551000000000000000888aaaaaaaa8055005500550055aaaa88880000000154015401540154028282828282828284444444444444444
  | 0, 1 => 0xaaaa0000000000000001555400015556aaaa2222aaaa2225555555500000000000022220000222355551111111111122222222000000001111111111111111
  | 0, 2 => 0xaa00aa00000000015554000155555556aaaaaaaa22222220000555500000000aaaa0000aaaa000141554155415541540002aaaaaaaaaaa8000000055555555
  | 0, 3 => 0xaaaa0000888800011111100111111002aaaaaaaaa802a80444444444400440022220000222200014141414155555556aaaa2002aaaa2005555550000000000
  | 0, 4 => 0xaaaaaa00aaaaaa0154000001540000022220000222200005555444455550000aa88aa88aa88aa891001100110011002aaaaaaaaaaa80004444555544445555
  | 0, 5 => 0x2a802a80220022005555000055000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28204940c204840c70404182040408100540c100440c20404
  | 5, 0, 0 => 0x302040515308121050d3081014c4d200453131c1014c3c1004531309201420403905302040454d0810105003081010f0810095302048394c0c2040530d081214c08100b5
  | 5, 0, 1 => 0x313048114c081800531f081014c4c205e5301004395d4d7040530d040114c4c205c53020486d4c28204054c2680414c6420405613081014f097040531608101554c20495
  | 5, 0, 2 => 0xc4e90405582040414ca0204053020406d4c9e604053c2040414c4c268054c1004414c342065530f081214c90204053138c1894d0c2040530d1c101613c20405
  | 6, 0, 0 => 0x74c4c20406313081010631308100e600c4c2048530d4c2040600c08100e53130a6040600c342040584c4c20406313081004631308100863133c2040600c3c20405313097040600c4c1004554c4c20406
  | 6, 0, 1 => 0x3130810256313081022631308100963274c204063138c204060130810105
  | 7, 0, 0 => 0xc4c20405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcbafaffff92800036be68a0a0fff25065d7d7cc13335155b5f
  | 0, 1 => 0xfd5250015007fffffffffe4a00000007fffffe2a8000eaa4a0
  | 0, 2 => 0xcba2007eafffffffffe054000fd5ff01a2e6e80ab6be001b5f
  | 0, 3 => 0xfd5ff04556d7fffffff155b5f7552501826f7fffffffffe4a0
  | 0, 4 => 0xffffffe487d02203681ffffe0cbafafc556d7fffffc1155b5f
  | 0, 5 => 0x32ebebffabfe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe20f087f04040075fde38e1e3fe280871c7873c933353c5153
  | 0, 1 => 0xfc080001f807ff8bfe7fff01001d0067f1454e78a020c3aeac
  | 0, 2 => 0xe388087e07fbfffe2a607e010fc0ff07f3e7ec0fdffe000fef
  | 0, 3 => 0xfc08a04f04543fffc393c50106007507927ffff83fe1ff1010
  | 0, 4 => 0xff8ffe7007802702281fc5ff0ffafafc104043ffffe13ff15f
  | 0, 5 => 0x38e2021f81e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 4 => 12
  | 5 => 32
  | 6 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc78e24a8af7faf7794a79765707c8d6264fe69592b41d3dd21cb206820455a9f1b7b8c931279537e0f33664206b9d3e7
  | 5, 0 => 0xf5fbaaeaf424b3c6f416a3faf161b087ec84f775e48dcfadcac8f024b6cffbabadd811b0a2550ba3944c8af893c50d3c7b1d87de7a398684751320d7674719b66735fba7619201265b879a1f5520dbb93b0dd74539dc59d02fb840662e67c4c02380261b226651e71d9d4d561c5beae00f8731a20c99170a09f49f6300ec874e
  | 6, 0 => 0xf9219bcde96adfeae8572463b9f5ec8ea92b75245f32b75e3ee011902957f7c71a38d81412ad22850c99170a02274ca801e2ab1b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc1100000802000003840000010800000a100001022000001840000640800000000064004401083048020264100320c42006400c400c9320800246410034081200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1cc520c4008000
  | 5, 0 => 0x521104212a73dcd6356b4316e6a5094b12b52128
  | 6, 0 => 0x8421084210842108
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(10, 2), (11, 3), (14, 6), (10, 8), (11, 9), (11, 15), (14, 12), (14, 15), (14, 46), (48, 16), (49, 17), (26, 18), (27, 19), (52, 20), (53, 21), (30, 22), (26, 24), (56, 24), (27, 25), (57, 25), (27, 31), (30, 28), (30, 31), (30, 62), (48, 32), (49, 33), (42, 34), (43, 35), (52, 36), (53, 37), (42, 40), (56, 40), (43, 41), (57, 41), (42, 46), (43, 47), (48, 50), (49, 51), (58, 50), (59, 51), (52, 54), (52, 60), (53, 55), (53, 61), (56, 60), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [10, 11, 14, 10, 11, 11, 14, 14, 14, 48, 49, 26, 27, 52, 53, 30, 26, 56, 27, 57, 27, 30, 30, 30, 48, 49, 42, 43, 52, 53, 42, 56, 43, 57, 42, 43, 48, 49, 58, 59, 52, 52, 53, 53, 56, 57, 58, 59]
def r2sG : List Nat := [2, 3, 6, 8, 9, 15, 12, 15, 46, 16, 17, 18, 19, 20, 21, 22, 24, 24, 25, 25, 31, 28, 31, 62, 32, 33, 34, 35, 36, 37, 40, 40, 41, 41, 46, 47, 50, 51, 50, 51, 54, 60, 55, 61, 60, 61, 62, 63]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 96
  | 5 => 475
  | 6 => 987
  | 7 => 443
  | 8 => 29
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb14c2b91aff8f3aeaf4d8211ab6b70a8a961008fa6e0b576a64d283da59981f5a3d7a648a3bb46d4a213161293570978901e4a5989af5b39838509647c9c1ba379b3f7da78f53ed577f1047b747ce63e746601fe6f989ac16b7cf6e269582c826814409f65077f1c64eed1fd648ef8a26384bae26283008f623f6d6d5ffb3cce5edaa1a85d31aa1e5c2cbe955ac35f1a579d81be56f2082051dea5264eb476a24e004ba34db6870849bae58946582b304412a315423c4b5d41e341c731abb27230aab2053028ee382e5ff5772cd6b2fc28065f9425358ad71e8d48091a5aba5e19a56a19127a08b8100b047c0e3d4d55063d15aa057b39ed027ea55900ebfd16
  | 4, 1 => 0xfec0e819fd923a1efd4ee55bf9aeed63f8f7adc2f802f1faf75ce2e0f01fe0dcefb5b813eb317b5fea37e57fe8fc4a63e65b29fbe6499d6fdf3410fbdca23fdddbfff8f7da3c8220cec24675ccb8185dcc4b55b0c85c223dc6aec516c6000892c5aa8abcc3b31c34c21f883fb9367d23b860bedeb63e96ebb48c5aacb3495b15
  | 5, 0 => 0x1f656c351f4e7d161e5b00d21df3733e1d80c5ef1d742cff1cb251421b977ea01b67c2081b4bce7f1b43b02a1b2339731aa358201a7d03091a5aba5e19b5bcae19b2328319a994e4194a5938193c29681823146b1813140017b0d50917354bbc168283d816720d4415f7ff6e157d415b152c5a4c14e10ae014d3d0bd1485fcb0123cb4e01146d4a40f9e962c0f3a094f0e72384f0e6e88b00ddffe0d0d78a3af0d70654f0d5395f20d213aee0cdfda6a0c50c22a0baf210c0a626fe80a317d0509ea46b4096046630786123b0756f83106eccf6806e51e5206c9fdfa06a05b7a05746a63055f44070398a168026892b4020065cd01ba56ac0019a580000d39f6
  | 5, 1 => 0x469e92a644f4747b4430f707440dca5143fa82de4265163f420f55cf40c1ac4d406537a43f5b74a53efeff913ee61a573da370ec3c6ca22c3c0868233b9601c33a45faed39264ab338ea6b8637ca9029377d550c377c4b01377c2c883749d82e37466a4636e295c336cac87035facf8c3568bc3534790371331e112332dec1333191d1b3318ba8482f905ddf2e5a090d2dd0c0a32dafd5542d161d2a2ce9551e2ba5693b2b62e9e42af7dd5e2ab8566b29f85b2229b1200d28e8e2b327de2e5e27d50151276efc84273b07492711a17426c766d226c35ffd25be8c7225b6d8002594836d257464aa2496b0902407c6a123477be422ba8d2c227aa822202215df
  | 5, 2 => 0x6b7cf6e26b4f04c86a71de1269de50d9683ffde967e1f5cb66d9650166ad6a6e653bec8e653762f8650381b364bd7d3e64ac832c646133c06436aa7b63be4887636c630f62b57e566141ae9760f1fcde6071e9d4606973655e53aa085db1ea675d8f42855d34af915c79d9265acac92e5ac4a4785aa95ff159222d8858f521b158d1e53057f27d3a57ea9c4f57afd66c557540725449b6325325bd2f532099955318ca4851e8bb94517fc3f750d4a0684f60a60e4f0191334db687e34db687084d3ead264d0bc2944d0abda34ba9d3944b7811394b2555544b19ff3d4ac27a1e4a81b6f24a378e7949c87c65496184f548e2c9c74760058d475277ee46ca985f
  | 5, 3 => 0x884dd5a5868a91638663126685f168f985970d368584166a845910e982c04df682b40e3782ade4cc82a5aaf0822c9e2381b7523d80ccf06f80aefa1c809e5a1c80668a4d80507c0c7fc9d4127f89f2217f4b57f47edc135b7ecf69777e74c6217e1e46c87db6bb4f7d9388a27d78eb7a7d629b697d1401f97bf1e77a7bc62a427bb021ed79d1597379ba17e4797684c27929630c78f53ed57875b37f7732542376e0c8f676428e48754bf34b75057d2a74f48d8a74af26a274add2997468c173746601fe74324a97742c386173214c82722360977009efbc6ffbdde06f3fa8506e90c3636e62dd1a6e291f756e1e1a426d2391ec6c7522b86c666f5d6c5157a3
  | 5, 4 => 0xab472742aafb3adaa9bfd9cba7fed1d9a7a06cd2a745883da67d192ca592d91fa5309cf4a4cd0969a4086165a22c226aa215e907a1160802a0df4370a054c9489fc23c079f991cf99f3e5eab9f3d17699f36a4059e691a319e55071f9dcdaabc9d7daf489d72f3719c4791d89c3c09899b2cda7a9955f30598e84027976d7d4d96c64cfa966aa61a95c94f5b95979eff951f925d95027bd593bbb0829397172b91e53f1f917652d990dbb6c49099169d902c562a90262cbf8f4176b68ee1c6f08e5bdcf58e2d1ae58d8c96848d2399cc8d1b24518d06ffbb8c82fcba8beccb0c8b9d19538b96efe88b16bea58b01e51d8adca4228a6322ac89882e42895afc75
  | 5, 5 => 0xcc4a849ecbe79928cb84faa9ca296c04ca2173a6c88342e6c87b5f07c78081e4c7300b03c7177d2cc6b27d03c6849966c63fcf74c60fcdf5c5aefedec5820f85c4438906c3f58a25c3e8ea53c3d23d99c3cfd346c3c2c4a4c12362bac0da275bc0c8ed2fc0b8b20ec083c714be90faabbe728b4fbe17cccbbdcff505bdc375fdbda94855bd843f92bcf92e91bcd0994abc1658f7bbf9f1febb0ebd9dba5f5006ba346190ba075d75b9bedf10b8996f3db7a087a7b6787c8bb66f3e1eb5d8f1bcb521bd67b4e56ccdb4dcfa8fb446df8cb3fa26c6b31dc4edb31b1ee2b2febf6eb28d027bb281ed33b1357f7db04f437eaf905d6dad048ba0acb4d871ac31d569
  | 5, 6 => 0xed5e460ded52a33aed46450ced30cfe3ec8c74acec0c4cffeb59a5d1ea8f5e65e86e9272e8040e2fe7faf1fbe67aa6ace66025f2e659f004e6193e0ee6046594e3ed2a84e32e57f7e26a664ae22d262ae21202d3e1a5a5b5e12a33bbe0ec3950e0e8e2ebe0193f7ddfabb847df38de93dec51d3fde05bf0fdde5dc6bdd371fe7dcb7f376dc9b4d31dbfdb384db382d8bdafc397cdab42792daa9a1bcda7de461d9e9e026d9569f94d885d1bed812f56bd7b4b4fed7a5986dd7592a20d727d046d717c333d4ee0356d1c096a0d1bbd0f9d06d9478d0487335cf729ec8cedfef7acedad7f2ce757344cd92483ecd2c9422ccd7950ecc9c3270cc8b7ce7cc4c9a38
  | 5, 7 => 0xfddf54affd80b4c4fd7d4050fc8fead4fc25da64fbc5a368faf0dfcefad68e00fa74f3f9fa6af001fa30e054f955b1a6f93444cbf928735ff91551f5f899a342f86b5637f7fe5399f6475129f5d3da8cf58d1609f4b95fe9f3d59211f3c21ed4f337104cf14e620af134a04f
  | 6, 0 => 0x14f0b8eb14c746c714887efa147b46871411bdaa13b98fff13b7068612e6d71512dc1a0212b863931277a8dc1227f72311ac0b4e1147afa410fdcf4610886d160f7412130f47b66e0eb67df00ea5ad4b0df503da0d8687440d8147990d1429d60cc42d5e0c5be1980bf0773e0bcd61570b1419d90ad7e80c0a46b7790a0aa76c095e84ee091c9dda08a115d80894cfa8088b9c3708161621073fa10a0737ed1e0722c68f05a617bc05a60b08057ee34d055f44070517532604ead0ce0474e4320462e135041a8e8b030b5f7c0306fda9021284da01e3079401a71fcd01925d2d01766d810156fab7011ac71f00f8abef0091daa4001e0ded0012918d000f7f4d
  | 6, 1 => 0x26aab89b2668afb32611ef1a25f651cd25a5a0052591c76d2562c49424de34da24af1e4c24a77ca4246fd2e6245a43332416f1bf239b0118226f94e221e938f621dc168d21d6d2582199873d213fea0120c3fe2c20a75a5120975db82090380e208a4d3e204bcc6a1f4a28031ea7e76f1e90bd9f1e240a131e135cbe1df2cd391de501eb1d6fa1c81d3ed48e1d0f04c81cb356241c8ae8e11c22bae51bd8fd9c1af299a61a956a721a81704b19f58fc019e0bb9919876c8d197f4432195f86c51947ffca18a3befd17f8d4a71783d36c1782664d1750bcd51746a36f1717807016c7ae45168b6bb7162896ec160d76941604c24615e9c523158108c2156ca4c0
  | 6, 2 => 0x384c197a37fc8ae1379ef89d3795ded7378eaa33372290a036b95cf436b2751e367f0fb3363e5dbd35f870da35c793713595534134fa509a34b7dd4434b61a103459aef934416e6a33fdcbfc33e1110033c61e2a3376f899332ee49d32dfd22e32c3ca6c32998b1f3282e5d4327ac77f325d39c63207f10631fe05c63191d1b330edd23630d8b3db3081708d3061c7e82ff9064d2f2fa5122f0e90052e631e682e1a16992e1671db2da924992d91cead2d1675162cd85ddb2cb458b02bee1b852bc299962ba9181b2b8ad2742a8691ed2a7a04d92a528f012a066a4029c07ba328ea4da2288ef86628883796287debf927bf8f03275b9f5c273b074926fc51cc
  | 6, 3 => 0x47eeba0147edb25c47a37985476d8aaf47610a6f474d1f4446f9f40346f8474e46f6bd9d45ec42b745d63c9845c4616d45b8baec45b3e40645701e2245166e0d4515a4e944e6eca944ac34cf44a222b7448e9c834471ff67446a5644444d347f444b58244421a80f43bdc4254354ac794316b28d431499bb42dc8090422ef4b34197cdb14135249640d19f57403e66993fea2dc83f6a061b3f619e103f0c18a63ebf5c103eabcb533ea613d93e12c7723dfe7e273daa75603d9d81a73d5836b73c5d338d3c5995c43be9d4073bcdc7e53b7a7d2d3b5ae4283b3eddf63aefc9ab3a7dbf433a4ffc3c3a3b55f839cae74639aa4f6c395f96ae3936b2b938650d42
  | 6, 4 => 0x5961df4958c393c658c2049758a6577c58a4fd8f586d653b57a3b225579565fd564e55e9561d31ac55eb47d255aaf24a558acbc4553ccb0f54f1735f547db45353b9ba09539bec875325bd2f52a4570f52242f6251a88ed9517c944b515e5ab5511d417650c083ea4fcc0b1b4f8a3cb44f780cbc4f01a77e4ef4c8634eb232304e9eed3f4e592bae4e42782b4e19ad184db9c2c54d99e14d4d99d6154ce6e9864c9fd38a4c9d4a8d4c8a17334c2526b84bfbcd8a4bc4983a4bb01ac64b3060ba4b2eb9e64ad794c24acb11904a993d914a7bc5794a5528784a4de9fd4a4adf6b49b1cb3f49a50a45499b52454978a40448c943084899c9b0482de420482b9a46
  | 6, 5 => 0x6c95b5226c5e9d666c1c3b6c6ba2e3c56b80cd876b7ef5b76b77266a6a758cf26a4717b66a0e41c869cee5f469627b626915d84d68b273ac68a6a9c3689eda7668389a4b6821124f67f2786367eabf8b676ecbc26640a16065c7f1e1650bbeb5650679ec64fd7be464dc587464d792ef64c866f2644441576441d4f8638ea0ae62d8cb5d62b5130262af288e628562b16280cd086242053b61f9917361b8ce4760ff93ba601819025fcd32255fae7b465f54b1dc5ea41ea85e8b8a475e25d62b5e01afb45cfa007d5c70547a5c551e135bfedc645b45a6f85b319a335b15954e5ac80da45a6db1f15a2cc3f459e1e4e459cbf0e059919be15970660a596d1b56
  | 6, 6 => 0x7da655b47d60292a7d0adf4e7cd889d67cbf8fe27c8d51b07c6481b27c62ebb87c4862047bdfce387ba061757b94d03d7af261497a927d627a32935a7a2269da79e743ee79c9f0f479bc3e827983600478fc03517863c8f57840182e77fe14d977fafd5d779a8f9a77188e51761cdd9b7603a2dd74c4e5b1747f65287452eaad73cb755b73a019677225d85271e224f471b8b9ee70e70f4f70d0c1257095482a7048f87170259ab47009efbc6fbfb8a06fb5626e6f3fa8506f357d336f1509bd6f14e0f76ef970426ed9c95b6ecb546a6ec57b246e7d846d6e63c8cd6db1357f6d9722a26d8a7b206d80c7d46d70ac7d6d3049b76d11c6576d074e006cc1611d
  | 6, 7 => 0x8ca614038c848aed8c577a938bea21d78bba63a28b9d19538b6e36028b09a2dc8ad26c8e8ac8737d8ab2318f8a7a9db88a5863d78a2f0bc189ec122c89e9d6fb88ed1fa588d6051287b92c1987846d8786f0e7aa86acf24a86001fd485cac9ba85c7dab885bc6885858606e28552b201854f65188490d644845a15cb83f29f3c83f14b3383ac3a0d839d86b2836fb0fb8341e6cc82ee16fb82b40e378287a33382861c1d8277192481ef6bed81a8f56781414c0581316cf4812212278115682e80f5fc9980e86ade80674d89800973108001996d7fa747bf7f9e142e7f77153e7f1e564e7e6b005c7e5f54e57e43cc007e160f877dd684707dd43bfd7dc6060b
  | 6, 8 => 0x9bc675549b5bb1f19b27dcd09ad4709f9ab50c319aa8ebcf9a5a373f9a416bba9a201cbc99f7654b997056b599428cac99179fc898ee6992989e750f9828303497d5717196e3c84d96a1f9f0967b3c0f961b2c75960d6e4695e4b99095ce09fd95abdd7695a7389d958dbf9b956d0eeb954fe4409516b0fa94ca9ff79419aea493cd5d5f93c2f0c093bde8369372412d92fd419792db9ffa92c42ceb9223dc8591f62803917016bd911ab6d69112e78990facad790f0a439902c562a8fe2d8d58faccad48f93f4a68f8cf8c18f1d7bc08f1475508ee1c6f08ea119658e263cb98dfd2ab28db83ebb8da3b4098d9d11748d7ea7078d52e9ac8ce6acb38cc45e20
  | 6, 9 => 0xa89a1b07a82bb8c1a8251c4ca81d779ca7b0e629a76b4f4da726a197a67e52b1a6768364a655fa48a5e581dda5c841a5a5c26085a5ae1eb4a5a53dcea581f5eea54674b0a4a14780a47ecfbfa44b272ea403f334a3f54c0aa37486c5a3622b25a332494ca2a9a9faa2a6a06da25b5101a24dd5faa24016ada238fc72a22d274ca20703daa1cd0666a1b865c8a19076c3a172db3aa1554f4fa11d0016a1065655a0bf4597a0b9cb73a08b6128a01f2f5e9f9b7a2d9f67cab99ed629319ea04a449e2dbe589e224b6e9dd91c739dc1a8b89d9a29bb9d70937f9d3c12e89d14d1f69cd00f1e9cce248b9cbb2dbf9c8fa0169c7f14889c5e9ceb9c199fbe9bcf074c
  | 6, 10 => 0xb9695cedb966479fb92f5c87b8b3256ab80a3c48b7beecdcb7b15b21b5df1b27b5dad976b53b688ab533f09fb4892d2eb4576ebcb34bd9ffb312af53b2eeaacbb2601f3fb223c772b19cb481b17259a4b143343bb14211ecb13c9edfb0c14ec9b08d0a5ab06d427aafd73875af947203af81c9c5af3e8a8faf144a56aedc9593aeb1faadaea494a2ae899376ae81d745ae809003ae7a07f8adfd644fadc5e519adac92cbad81abe0ad40cc1bad245454acc127e2acb66c0bac56a9b2ac451088ac39932aabf217cbabec4f53ab9536cbab94a992aaf2c7d7aaeb2637aa939139aa44cd58aa439b41a9eb18a0a9b862a5a90f5829a8f08eeaa8ad6a2ea8a740c3
  | 6, 11 => 0xca33ecfcca2828fbc9e6e84dc9910d29c95d344bc949a14ac9463299c91d39e1c8d081e0c86c96d2c85246a6c803b5f7c802f5cdc7dce7d7c7dbd7ccc7c3bb1ac7975790c7230208c722e265c6d99631c6ba65efc61d4f36c5b2b6b8c572457ac56dc787c51c6a56c5133493c51047c4c4653601c41bd9efc417532cc3372a83c2c2898fc2a3297ac23ae89fc1c565cdc18412e0c1707d4bc1438dfbc0eb8503c0d49071c0b8b20ebfcadd86bfc27170bfb9dd08bfb4dfb5bf92bc18bed78427bea9175dbe8a4766be7c9f92bdd10cd9bdc3f153bd8ef916bd31a824bd2416a1bd2332f1bce99221bca67a91bb3a4e15bb018637bab6ad22ba39020eba1b0adc
  | 6, 12 => 0xdc474675db8dfd38db7af8fbdb7aa05bdb2b11c2db23ff99daf9dbf9dad26621dac87343dac1be6eda3fbdddda383ba1d9b07496d9a8cf76d96efa81d96ce49ed926f7bbd90cbf9dd90b1697d8ab21d0d881560bd81d7e6fd7cba9b5d7bade69d6d828a2d6c3fa7ed69581d4d64d8f7ad607a477d5c81200d583480ed55324bed5480398d474b519d4354b19d3278d2ed3063d3ed2303464d21c4c99d20644fdd19c6925d1472574d1085540cfdf5c60cfc73faecfa8f22ecf58bf81ced79efcce20d3cace12a4a5cdb603e9cda65573cd56adafcd15e7facca51854cc9c3270cc58d4bccc1411e4cc0081edcbfd5241cb1db70dcb0c06b0ca9741c3ca523637
  | 6, 13 => 0xea929339ea7ba625ea72c138e9b79b0ee95e0499e94fb50ee9414483e8f7adf5e8f2e84ee884d77ce86e9272e80e0d30e7a85914e74e08bce729dcf6e6f82d98e6deae5ee68c17a1e5f3166ee59a4bdce542f83be52c0656e4e004dee4c95f93e463ab77e45b8031e458c67ce4002638e3c6f487e3819bf3e32aba35e2f54fc9e27d6a77e1989ce6e164f719e1588afbe15509c4e1173afce08bcb3fe08152e8dfafae44dfa534abdf57953cdf4a8428df4942a5df10d925df102543def4a904debf4df8deb79939deb61762de6e0245de4ee689de3480bcde236814de028f63ddf9c6beddef91daddebe2fadd71a4dadd580b4fdd46e54adc95ac6fdc4f2460
  | 6, 14 => 0xf8d39dbaf89763e0f88e5610f8779b9ff8614b10f82d930ef82350a5f81ffa40f80adb2cf733b868f6c8de6af66ff5e8f65e2a99f617e1c3f59f4fabf59bd365f55cb6a8f55337a9f52ebca3f52566aef51cd0e4f4f9a953f46fc605f43ebc84f4034e52f3ef0acbf3b28264f37b9e55f35b8100f307fddef2b8bcdef2985b36f271d091f2215d5ff1e0b911f1cdfedaf1b4fbb6f1a39538f15d8e07f1582cd2f1557b6df14d2f46f0ebcf8df0da2e12f0939f61f0871fbcf02fb1eaef4487f2eedcafc2ee5ee79bee58be30ee0895d9ee05fc0ded41d198ec3795ebebeeac91eb9e1ad9eb673cadeb412c1eeafea8e1eae24b08eac79783eabf3c1eeaaef5b2
  | 6, 15 => 0xfffd01a2ff4c35b5ff320950fee3c44cfeb2cf4ffe30dc64fda28674fd90beb6fd6e64c1fd56bc3dfd4df844fd3b7ce9fd03f230fcbccfe5fcae0856fc9d81b0fc961bd4fc89bda6fc4846d1fbb606f8fba0428cfb64a7ddfad792e2fa9321d7fa107638f9491a28f911121e
  | 7, 0 => 0x21da3c20213fea01212bd53220c3fe2c207787b81eb180c41e08fcca1dbf2e791dbda0291c02e4e51b96e8611ae55435196939d2186b8f5c168319a4161ad83314c25be7147387c814352eb41418182c134220d9131d3b5410ea9867108bef30104829731000623e0f52f7e70f4142b50f407a3c0ecd7e060e62c7b30de1f81f0db6ae630db3a33c0d83c2d00d31a8270bd1405f0b8bbf6b0aab76dc0a3f15330a2c5afc0a17817409d69a7109ab8b68093db68009213d85088c92c20766c93f07540f080737ed1e06d33f740626d89105a02dba0499b2c1046aa9210451cc9a0402104d0346c6ec0306fda902c7e1c601c0cf2f00f8abef00ccee94002f4827
  | 7, 1 => 0x419ad8b2409f8ab4408d4406400015073fd89f2f3f99636b3f14e4603e22f7d83d99f5103cc117773c05e1c63bcc4b8e3b8c25f93b0612303a9cdd1a3a2919be3889bf72386dc67537c164933795ded736b623fe3661bf253627b04f35db23933578c84e34bd92e3343759be33ac49493387c5c433513a60332ee49d331f83ef31b30d7c315f0dca30b17a1b30a94148301873802fdad6522fc81c1b2f75dc922f474c872d6782ad2cf45da32cc710002c9d909e2b5379482b3beed928a5bcb427c93ad126c74c0626c5dee726b609292668afb3257200952563fe1925029ba324c4815c241a19e723bebf212358f6eb2326239722d42c9421fbdc2d21f40ce0
  | 7, 2 => 0x61279f2a60c081b7603fd0126001d5a75e4f53365e4e7aea5db7a25f5d319ff65bfedc645be34c245bcd8fcd5b69bf095ac80da45a7232805a24f22f5a0f56b159d31add59bf3e13596d1b56595bb8d458bcfd2358871ddb56d55ab6563d6c9d563a363755fdc57d555e780a55119db153fedf875390ad19538ed0be52c0d00a51726d4d51529dc4512e3a1050d632f74ea516aa4e828a574def43ed4de98c734d2f3c8a4cae6cf64c9baf514b8b4c2a4b550f714b34e35149d837ae49c137dd49370ffd48a30f4847e56217479295b9470ecdb246e757da4633febd452bb7f644aae8624488eff64433319843cfd022435961484341449642d860fb42b0eb23
  | 7, 3 => 0x94acc9529492ddb29477c98792c42ceb9242763791ffdd0791c994b7919e0efb91869cbe911bcb61905c70fb902d5b0c8d8425078cac4f718af19b8f8875e2ba878389bf86c36049868acfaf85db428985b3ccb1859d96c684013fe7824ebd768130b34b8128f3f38077f7197dd7bdf57db3707d7db0481d7a98c06579fc07f6795af5387858dcaa773a3b4c768bc931740bdf8c739f2b397278be2070d0c125701786986f7a8d556f36b6b86f300be06f014b916ee55b736d7b8cdc6c96dad26bee9c076aae48df6a801d696a75398c69da458568b3dea46874221a684cac4267108e52655e0be16535248a651a01eb6438425e63ff7f4762df652161b3740a
  | 7, 4 => 0xb37b151bb275c1e6b1914e94b1838f47b178830fb14a7c74b1107f00b049ceefafd73875adf473f8ad7136f2ad052152acd99b96ac584a90ac2bb981ab768fc9ab7128a0ab5d1858aabb0592a99d0106a9536d8da90f5829a888922ba83403ada831e22ca7de7870a7402312a6ea9da8a68498dba5dd0329a58567cea50f6f2da4ef5610a467d71ea42a80b8a3fb7575a3c73aaaa3ac4ce7a304b735a240ba31a1232981a0c6aa12a022680c9ef0436e9e60f45a9de491ff9dd97e959cee05e09c26fc249b0132a19ab50c319a594c819972845b997056b5985000ef97e4107297941ecf96f519d9966e67f0955b050b95546bd0950e4254950b535294ffe11f
  | 7, 5 => 0xe23f800ce183f5d5e173acfee010dfbadefad26fdee0faf3ddef91dadd3b2710dce9ce0ddc9a6785dc06615adb9c4d56db2c04c2dabcacbbd71460e3d6dad02ad65b2656d5f72ec6d35f5289d2c7c583d271ba71d24ac501d1c77aa0cff609b7cdc8ba32cd52d7cdccdbe431cc3c097fcc2059facb78c448ca94fea2c9d81675c9973694c8de18bcc7abb727c629c73fc58557c3c5825014c52293c1c4cca2acc3753fb4c3254894c3101f35c14eeb0cc09467eac088584abfb0bb14be769f18bd15572dbb67b744bb5f66ffbb359065bae78f97ba427f45b8b93da7b7f96484b7f0e2c8b7eab95db7c55d0cb7794bf6b6e02c80b5f8321ab4d5fc31b4800872
  | 7, 6 => 0xffb3f673ff33d146ff123350fe6ba077fdf4a2a0fd8a6278fd76da79fcd4c3e5fc4e4806fbadfa39fb32252bfadbc699fab21684fa4e329af9939903f80adb2cf8037aa5f7e1aeb9f522fa4ff3e15271f3caa704f37b9e55f3181916f303c3f4f2c5148df1dccc71f071128bf05ab396ef96d1c2ef2e9b0feee8ad45eeca28f2ee9b0dd6edfb11d3eda65fbaed820230ecf9a39fece046c1ec4ae460ebf3dd49eb7c0bb4eace13c6eaac3b0bea929339ea64a11fea4304a0ea3d5493ea15debbe9a376e3e9877a69e8f3ed30e884d77ce83eea99e78c552be72b167be6fe5703e6eaac2be50d18f3e4e004de
  | 8, 0 => 0xf9554771f92dd199f61649e1ee12c54deab44034e5f2c308d8af2972d43a869fc708d5a6c0a94172c02871debc1d1430b749d50ab40748eeb3136853b158ad0fb03b1c5fa4234630a0e1879577cbd18262a89ff75dbd09885d017f515a785beb46d957713ef2c9301957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000cccc0000ffffccccccccccccff00ff00ff00ff00cccccccc88888888ffffcccc00000000f0f0f0f0a0a0a0a0cccccccccccccccc00ff00ff00ff00ff
  | 0, 1 => 0xff00ff00cc00cc00ff00ff00ee00ee00f0f0f0f0f0f0f0f0ffffcccc88888888f0f0f0f0a0f0a0f0ffff0000000000003333333333333333ccccffffffffffff
  | 0, 2 => 0xf0fff0ffa0aaa0aaf000f000f000f000ffffcc00cc00cc000000333333333333f0a0e0a0a0a0a0a000003333fffffffff0fff0ffa0ffa0ffcccccc00cccccc00
  | 0, 3 => 0xf0f0e0a0a0a0a0a0ffccccccccccccccf0a0f0a0a0a0a0a00000ffffffffffffffff0000cc000000ffffcc0000000000ff00cc00cc00cc00ff00ff00aa00aa00
  | 0, 4 => 0xf0f0e0e0a0a0a0a03333333377777777f0f0c0c0808080800000ffff3333ffff3333000000000000ffccffccaa88aa88cc00cc00cc00cc00cccccccccc00cc00
  | 0, 5 => 0xcccccc00cc00cc00cccccccc00000000ffccffccffccffcccccccccccc88cc88ff00cc00ff00cc00f0e0f0e0a0a0a0a0ffffcc8888888888f0f0f0f0b0b0b0b0
  | 0, 6 => 0x333377777777f0f0c0c0c0c0c0c0ffffcc0088008800ffffff00ff00ff00ff00000000000000f0f0f0a0a0a0a0a0cccc0000000000000f0f0f0f0f0f0f0f
  | 0, 7 => 0xffff0000ffff0000ffffffffaaaaaaaabbbb8888bbbb8888ffeeffeeaaaaaaaaffffffff00000000ffffccccffffccccaaaaaaaaaaaaaaaacccc0000cccc0000
  | 0, 8 => 0xffffccccffff00000000000055555555ffffff00ffffff00ff000000ff000000ffffccccaaaa8888ffffc0c00000000000ff00ff55ff55ffffffffffcccccccc
  | 0, 9 => 0xf0f0c000f0f0c000ffffeeeeaaaaaaaa0000ffff0000ffff00000000ffffffff00001111555555550000ffff0000aaaaf0f0f0f0f0a0f0a0cccc3333cccc3333
  | 0, 10 => 0xff00ff33ff00ff33f0f0f3f3f0f0f3f3ffffff0000000000f000c000f000c000ffffffcc00000000fc00fc00fc00fc00f0f0f0f0f000f000ffffffff88cc88cc
  | 0, 11 => 0xffffaaaaaaaaaaaa00ff33ff00ff33ff3333000033330000ffff00005555555533333333ffffffffffffffaaaaaaaaaaffffcc00aaaa8800f0fff0fff0fff0ff
  | 0, 12 => 0xf0f0c0c0f0f0c0c0f0f0f0f0c0c0c0c0ffffff00aaaaaa00ffff0000ff000000ff00ff0000000000ff0000ffff0000ffffaaeeaaaaaaaaaaf0f0f000f0f0f000
  | 0, 13 => 0xffff0000ffffffff0000ffffffff0000ffaaffaaaaaaaaaaaaffaaffaaffaaffffffffffeeeeeeeeaaaabbbbaaaabbbbffffffff0000fffff0f0f0f0f0f0c0c0
  | 0, 14 => 0xffffffffaaffaafff0f0f000f000f000bbbbbbbbbbbbbbbbfff0fff0aaa0aaa0333333330000000033333333cccccccccc33cc33cc33cc33ffffffffffffaaaa
  | 0, 15 => 0xeeeeeeeeaaaaaaaaf0f0f0c0f000f0000000000033333333f0f0f0f0f5f5f5f5ffff0000aaaa00000000ffffaaaaaaaaccccccccffffffffccccffffccccffff
  | 1, 0 => 0xffff0000ffff55550f0f0f0f0a0a0a0af0f0c0c0a0a08080f0f0f0f0e0e0e0e00f000f000f000f003333cccc3333cccc00ff00ffff00ff00ffff0000ffaa0000
  | 1, 1 => 0xffff00000000f000f333f000f333ffffffffff00ff00ffff0000aaaaaaaaffffffffffaaffaaffffccccffff8888f000f000a000a0000055005555555555
  | 1, 2 => 0xf0c0f0c0f0c0f0c0ffff00000000ffffffccffcc00000000ffffccc000000000aaaaffffaaaaaaaaffffffffffff0000ffffcccceeeeccccfffffc0000000000
  | 1, 3 => 0x33cc33cc33cc33cc000000004444444400000000ffff0000ffffffffcccc0000ee00ee00aa00aa00ffffffccff00ff00ff00cc0000000000ccccffff8888aaaa
  | 1, 4 => 0xffff0000ffff00ffffffffcc00cc00000033ffffffffffcccc888888888888ffffccccff00cc00f0f0f0c0f0f0f0c0ffffffffbbbbbbbbfcfcfcfca8a8a8a8
  | 1, 5 => 0xffffeeaaaaaaaaaaff00ff0000ff00ffcc00cc0088008800ffccffccccccccccffff0000eeee0000cc88cc8888888888f0f0f0f0f0f0a0a0ff00ff00ff00cc00
  | 1, 6 => 0xcccccccc333333330000333300003333fffafffaaaaaaaaafefefefeaaaaaaaaffffff00aa00aa00000000005500550000003333555577770f0f0c0c0f0f0c0c
  | 1, 7 => 0x3300330033003300ffffcc00ffffcc00ff00ee00aa00aa0000ff00cc00ff00cc0000ffff5555ffff1111111155555555ff00fc00ff00fc00eeaaeeaaaaaaaaaa
  | 1, 8 => 0xff00ff00aaaaafafaaaaafafffff00ccffff00ccbbbbaaaabbbbaaaaffff0000ffcc00000000ffff0000ccccffffffccffffffccfffffcfcfffffcfc
  | 1, 9 => 0x555555555555fffff0f000000000aaaaaaaaafafafaffffffcfc0000000033ff33ff33ff33ffcccccccccccc0000ffffccccf0f0c0c0ff00ff00ffffffff
  | 1, 10 => 0xf0fff0fff0f0f0f0fffffffff0f0f0f0f000f000c000c000ffccff00ffccff00ffffffff00ff00fff3f3f3f300000000ffff00003333000000ff00ffffffffff
  | 1, 11 => 0xffffccccffffffffccccccffccccccff3333333333003300ffffcc00ffff0000ff00f000ff00f000ffffccccffffcc00aaeeaaeeaaeeaaeeffffffff00003333
  | 1, 12 => 0xffff0000ffffff00fffffcfcf0f0f0f0ffff0000fafa000088cc88cc88cc88ccffffccccffccccccccccffff0000fffffcfcfcfcfcfcfcfcffffccccfcfccccc
  | 1, 13 => 0xffff0000f0f0000000ff00ff00000000ababababababababffccffccff00ff00bbbbbbbbaaaaaaaaffffffff00cc00ccfffff0f0aaaaa0a0ff00aa00aa00aa00
  | 1, 14 => 0xaabbaabbaabbaabbf000f0f0f000f0f000000000ccccccccf0fff0f0f0fff0f0fffffff000000000f0f0f0f0f0fff0ff00000000ffffccccf3f30000f3f30000
  | 1, 15 => 0xffff0000ffffccccf0f0f0f0f3f3f3f3ffff000000ff0000fffffafaaaaaaaaaaaffaaffaaaaaaaabbbb0000bbbb000000000f0fffffffffff03ff03ff03ff03
  | 2, 0 => 0xf0f0f000f0f0f00000000fffffffffff0fcf0fcf0fcf0fc0000000000ff00ff000000ff000000ffccccccccccffccfffff0fff0fff0fff0000033ff000033ff
  | 2, 1 => 0xfffffc00fffffc000000ffff00ffffffccccffff00000000bbaabbaabbaabbaaaaffaaaaaaffaaaaccffccffccffccff00cc00cc00cc00cc000033330000ffff
  | 2, 2 => 0xff33ff330000000033ff000033ff0000ccccffffccccccccff00ffffff00ffff0000ff000000ff00ffffffff000000ffeeeeaaaaaaaaaaaabbffbbffbbffbbff
  | 2, 3 => 0xff00ff00ff000000ffff3333ffff3333aaafaaafaaafaaafffaaaaaaaaaaaaaaccccc0c0ccccc0c00000cccc0000ccccfcfcfcfc00000000ffff0000fff00000
  | 2, 4 => 0xaaaaaaffaaaaaaffff33ff33ff33ff33ff330000ff330000f000f000f0f0f0f0ffff0000ffff00ffbb00bb00bb00bb00ffffff00ffff00000f0f0f0f0c0c0c0c
  | 2, 5 => 0xffffffff33333333fffff0f0fffff0f0ffffccc0ffffccc0000000000000ffff00000000ffffff00ffffccccffffc0c000000000fffff0f0ffffffff00000f0f
  | 2, 6 => 0xff000000ff0000ff00ff00ff33ff3300ffffff00ffffffccccccccccc0ccc00f0c0f0c0f0c0f0caaaaaaaaaaffaaffffff0000ffff3333f030f030f030f030
  | 2, 7 => 0xccccccc0ccccccc0ffff0000ffff0f0f03ff03ff03ff03ff00ff00ff33ff33ffaaaaaaaabbbbbbbbffffffffffffcccc0000ffff0000ff00ffff00ffffff00ff
  | 2, 8 => 0x3333333333ff33ffffffffffff000000333333ff333333ff0000ffff0000f0f0afaaafaaafaaafaaffff0000fcfc0000ffccccccffcccccc3333330033333300
  | 2, 9 => 0xff00ff00fc00fc003333ffff3333ffff00ff00ff00cc00ccfff0fff0000000000f0f0f0f0f000f000033003300330033ffcc0000ffcc000000fc00fc00fc00fc
  | 2, 10 => 0xf0f0f0fff0f0f0ffcc00cc00000000000000333300000000cc00ffffcc00ffff0000ffff0f0ffffff0f3f0f3f0f3f0f3fffffffffafafafafffff0f0f0f0f0f0
  | 2, 11 => 0xf3f3f3f3f3f3f3f3ffffffffffffff0000000f0f00000f0fccc0ccc0ccc0ccc0fcfc0000fcfc0000ccccccccc0c0c0c0cccccccccccccc0033330000ffff0000
  | 2, 12 => 0xfffffffffff0fff0fcf0fcf0fcf0fcf0fff00000fff00000fff0fff0f0f0f0f0f0f0f0f0fffffffffcfcfcfcf0f0f0f0000f000f000f000ff0f0fffff0f0ffff
  | 2, 13 => 0xfff0f0f0fff0f0f0ffffffffffccffccfffffffffffff0f0fffffff0fffffff0fffffffffcfcfcfcfffcfffcfffcfffc000000000f0f0f0f0303030303030303
  | 2, 14 => 0xcc000000cc000000ff00ff00f000f000fcfcf0f0fcfcf0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2834081440383c0401401814260140280802124050142201405014041040503c1a0440301404014050381a04406014040140502c0200405008120040280810014038080200403014040440180802004
  | 4, 0, 1 => 0x50881a2140501404204038143a0140d0143e014018143a014050780a024060142c01402874021c40d81404014030141a0440d0140401403064040140a8601a014050142e014030142c0440a81404014
  | 4, 0, 2 => 0x30641a04403814040140501450014018144e0940181404014050601a20402808021c4030141a26403014040940a8141a044050143a094060144a0140383c1a044028080224402808022340506404014
  | 4, 0, 3 => 0x5014042f40280812234050ac04014060141a094030880a0d4030080200403014042e4050b40421405014042c40507402004018ac4e014050641a0440501454014060641a0140501416014148141a014
  | 4, 0, 4 => 0x1a0cc0401403034080040505c02004030144e01405014640140601402304038140409403014043140501450094050601a2f4018140409402808121c40301408304050601a2c405044020040189c02004
  | 4, 0, 5 => 0x301404384030143a01402808021440283402374060146c01401004001c40505808214030b40a024018ac040140503c040140603402004030146c044050144e01405038040140289c021241a8141a014
  | 5, 0, 0 => 0x2010c0a0d00a8e8140501005484050680472a3e030b40a0d51f00c560d00a8280a1600811414050680482a3b1f85808215200fc0a1602280c0a011c8c147c0a0282460a3e0503c1a0151d8141a3d04a8287805068054763a0280812a1a0b00442395
  | 5, 0, 1 => 0x50641a2e1ca8280a0200931434052780472a3e06804001c52700c0a0d04a814040126931406050680496a0c050141a0151d81404012528f8140524805476050692072a3b2381404015018b41a211ca8280a1600919476452200802a031585802395
  | 5, 0, 2 => 0x1d9640a0d00a80cb0011c8014760a0100400a3b2b958023951f00c1a01002954560d008e54062b2a00472a00050143a014298ac1a011ca8ec04010013547c060283470a3f02808124c51f028a40d00a8f81405288054a03f0680400a3e0283402145
  | 5, 0, 3 => 0x19840a0d00a8ec7e0b00801406053000472a062f8141a2e51d8fc04090028f80a0d0400547c070680400a0306804725e50185802390028ec0a0204975414050100438a3b2e0141a015030141a392da96814050680540006028080283e030141a045
  | 5, 0, 4 => 0x34814040126a9001405010054060d008e400a03029a0023951f828040100280006051380507c060285802a0a3183440395018acce011ca8f8140d0480148005010049aa3b2181404015200fc0a660229941405068054c8630688072a3b3103402395
  | 5, 0, 5 => 0x1f0180a0d00a818da05068054060506804d8a0a02834022651d8fc1e0d0228ec742b01005414050100412a401f8141a265200fc0a0204a9380605008c14d60a0280802a030b00442395018141a013528f81805068054763f0703408a4e018144e015
  | 5, 0, 6 => 0x18141a7504a814300d00871414740283402a3f02808027351f8141a393928ec7e0d388e547c050100438a3b1f81422015030145c391828e80a020093140667008e400a03028d802395380280a0200a8ec7e05010414766f0280802a0506804726e5
  | 5, 0, 7 => 0x3814300d00a8f80e05010054140506804f4a3e02834021251f814047900a8f8140118001406050c03402a3b15834f03951f00c0a0200a828da050b0054ee0a0283402a3b1d008020051f0280a5800a8f814050684149c031583402a3e05014ec015
  | 5, 0, 8 => 0x2700c1a010028ec0a0d1ca094803a0280802a3f06804728151da000a0200a8180a0d3f805406053f00472a3f02808027d51d814047800a8141a0102071474030280802a0a029f0024651f0540a0d00a8f80e0f0680540a16008e424a3b3d81404095
  | 5, 0, 9 => 0x1f0280a8400a9000a0d0213540605068048ca0702834020451d858f0211ca8fc04010013140a0d008e424a03028340204501814720918280c1e0d008e54763f0285c02a3e050140283505014300d04a8141a010e11947c0a0280812a00030141a044
  | 5, 0, 10 => 0x1d90c0a1600a814ce011c849434050684072a3e0d0141a015050141a0404a8f80a0d009e94d60a0283408a00060141a0141f018320d00a8f814053300540e05068048ca40050141a0451f0280a6700a9700a0d0091940c0d170e400a0a02858fe015
  | 5, 0, 11 => 0x1404010e20280a02008b94803f0100400a401f814042e51da1c0a0200a8180a36170e547c0a028050ca4e030141a015050141a092328f83605068054764302a1402a3b1d0144e015019481a011ca80c0a51008e5434050b00472a031583472095
  | 5, 0, 12 => 0xc0a0200a0ec7e050e825414050680510a3b03014040152e0280a0d00a8680a0d008e54760a0287402a3b218141a015228280a0200a82844050680547c0a0f0141aa3b1f8881a2151d8143a0126a8ec7e0501081480070280802a0a0286002305
  | 5, 0, 13 => 0x2834021c3d2828c60d178e547c050680448a3e0283402235270141a010928000e05010051160a0280802a3e050641a0151f0142c010e28282c2e108e54808a0283408a551f814640150183472090028280a1844805414053187402a3e050141a205
  | 5, 0, 14 => 0x200e80a0d02293814050680547c030285802a3b018144e0151f0180a0d04a8ec7e1806881476430299c02a8d05014040151f8141a043eaa300a0d009314f6050100498a3f050143a0150501402041828f814053e0054803f0281060a0a0280802005
  | 5, 0, 15 => 0x280fc0a0d00aa48140501005476910280802a9029034023951d9ec04010028fc0a02049cd47c070285802a3b02808028f51f0141a010e29b40a0d00871476054700472a0a0280460465000280a0204a154880d080e54062b008e460a061f81404015
  | 5, 1, 0 => 0x1f1700a0d00a828300d00801414950688472a0302960023951f0280a1604a80c7e051380547c0a0100400a0302834203951f00c0a0d00a80cda0506805414050100442a0a028080231545828300d00aa500a0d008e5476640280802a0a0283402935
  | 5, 1, 1 => 0x1d8e80a021c28280a0d4d805534990680472a3b1d0143a015200fc1e0200a8280a33010054807b0280802a3b02835300150180472300028280a630100551a0a0c03402a3e050152e0151f01c0a0d00a81cda050680552c050680472a030285802395
  | 5, 1, 2 => 0x2001c0a0d022a841405068054140d0081000a0a02a801a0151d8fc1a394fa8280a0d00a79406052b00472a401f83408005050601a0110a8281e0d170e540a0d3f80438a3e03014023051f00c0a6700a8fc0a0200a754146d0283412a9c1f81404015
  | 5, 1, 3 => 0x1aa01a011ca8fc0a1d0093140e05069fc02a3b0680472a75530fc0a0200a8ed140501005476060283408a050680472a55018141a7f00a8ec0c0506a914140d008008ca3e03814cc0155198c1a011ca80c0aa2008e540a0d1c82424a030280472835
  | 5, 1, 4 => 0x50b40a0200a93806050b0054763f1680842a3b02834023d5030fc0a0d0228f81405548054763f0280858a3b1f8740200501ab00a0d1ca8280a0d3f825476ab0280802a0a0283402aa5028345c390a280cae0d008e5406053300472a3b3d81552015
  | 5, 1, 5 => 0x18780a0d1ca8f80c05068b9476430283412a3e050b41a21501834026c002a400a0d008e547c0a0283458a8d1f98c3a0151fab81a011caa987e1806805476910283408a0a0283402ad53781404012628ec180506805414050c00802a0a3681402305
  | 5, 1, 6 => 0x1d81404010e28307e0506805406050688072a3b15834725d51d8fc22010028280a02008e14803f0287402a0506805261c5030142c2e1ca9380605068054000a010040083b1f8ac04015050141a0410a8f80c0d0080140a011c8c024a1a0283472095
  | 5, 1, 7 => 0x501404012328f81416008014ee0a0680400a3e0516002005030280a0200a8f81405068bd4803f0783408a0a02808020451f0141a0911a900f60506811406190680472a3e050ac1a015218280a0d00a9007e050101155e1a0283402a3b1f8601a2c5
  | 5, 1, 8 => 0x30141a7f1728ec7e051402547e050100438a3b03814040151f0141a090e2938060533805414053f80460a0a0283402b251f0280a6000a8ac1a011c8494760501004baa3b01814040151f0180a3600a8180a0d170e5476050680562a030280472b05
  | 5, 1, 9 => 0x2a8fc0a0200a80c0a161c825414055a03402a3e0505802215530fc0a0d0228680a011c8c14063f0280802a3b05014040951d90c0a011828f806050682547616108e4baa064a8141a395051b41a010028ec0a02049355660a0283402a8d1f98c04015
  | 5, 1, 10 => 0xa8141a2e1ca828da050e80540e0f068b872a3f028356e39505014880200a8685a0d108e54d23f0280802a0a02808024d51d81404015b280c0a97008e541a011c80024a3f0381404015052d40a0d00a8ec7e170080147c070283412a3e030141a315
  | 5, 1, 11 => 0x1f01402300e2a84140506825414050680574a3b02834027a5018141a013aa80cbe05068054342b0680472a3b218ac1a015018141a3904a8180a180680547e0a0280812a3e050146c01501ae41a011ca8f80c05010054140506ae002a340501404015
  | 5, 1, 12 => 0x18157a0d00a8ed1805068054060d008e578a060283402045030641a2e1ca8d014180680540605338e412a3e018140230505014301600a8ec7e0e01005476050100576a06060141a015218141a012628f86833068054140d3f80400a0c0283402045
  | 5, 1, 13 => 0x180a0d0091947c0a0703402a06050141a0450d03402390028e8060513805476430680400a3b5f014040151f01c0a011828ec7e0f010054062b068e072a153183402395
  | 6, 0, 0 => 0x1d8141a011cb098760602804723061d80c0a67008e58aa3f02834023961d8141a013a9358763a0283440396000280a18068054765f02834024d6298fc0a0d008e5876c115834023966000c0a0d008e58063f02834023961d8fc1a7f0080187605068e4babf61f814cc011c9318140506804728f6
  | 6, 0, 1 => 0x1db141a011c8018be0a0298c1a0161d97c7e05068258760506805885d61db0c0a0d008e58763f33004720064e0280a0d008e5876050680472b66200f87e0533005876be02834703961d8fcce011c8018140531834720960000c0a011c8c14763f028602c0161d8280a0d009d587c3b3d8142c016
  | 6, 0, 2 => 0x1f834026c001318763f0283402cd6200fc0a0d3f80587c3b0501402306660e80a0d008e58763f1683472cb61d8e80a0d650e5876c902834023961f0ec7e0e0680587ec80680472c761f0ec0a0d00aed87c3b02804604d61d8fc0a0d00b19876052b00472b661d8e80a011cac1876070299802396
  | 6, 0, 3 => 0x1d8fc1e16008e587e0569034023961db440a0d008e5814050680472d061daf8880d008e587605008e4608f61d8280a0d00b3d99c0506804724d61f0ec7e05048c18000a02834020451daf80a0d080e587c3b5f0141a0161f0ec7e0f06805800401f8141a0451d8fc7805068058063f0299c02396
  | 6, 0, 4 => 0x6c0141a011cad98763a1f814040161d8fc0ad7008e59240a0280472306000280a0d0091947c3b1d0141a0961f8141a201c9319ac0302834023961d814ce011cad98763f07b54023961d8fc0a16008118763f02834024160000c560d008e54763f6a03442396698280a0d008e5876be0285802396
  | 6, 0, 5 => 0x1d8e80a0d1c9759820302834023961d8fd580d108e5876456d83402396200fc1a2e1c80187605069e0423961f0fc1405008c18062d02834023961d8fc0a16009198763a02858720961d9900a011c8c199c3f02834720961db680a0d008e5876570680472b661d9380605068058763f0283402d96
  | 6, 0, 6 => 0x1d8fc0a0d6f0e58762d06884724d61f0ec8a4406805876be02834023961d8fc1e0d008e58763f0283472dd61f0e81405068058763f16a5c423961d8fc0a02009318763f0283402a461d8fc1a201c80188007028345c3961db700a0d008e58140d008b8720061d8e80a97008e580c0506804724c6
  | 6, 0, 7 => 0x468fcc60d100e58763a02834720961d8fc0a013a8c18760606804720061f0141a01269318765f1f814023061d8180a0d170e58764522058023961d8285a0d108e587c3b02834024a61f0ec7e52068058763a5c834023961f0ec8e0506805876df028340239605014c6011c8c1876452203420396
  | 6, 0, 8 => 0x50142c011c9318de05068e4124c61d8ac1a011c9358763a0283402756018141a011c0e58060570834023961d8e8be05068058765a1f8141a01602858023926931876e002834023961d0141a011c84987c0a02834024c61d8e80a381c8c18764702858023960000c1a011c80149c031f8141a016
  | 6, 0, 9 => 0x1d85802390013580c0302834023961f0ec140d008018760a028345e3961f8142c390493187658008e4004d61d8141a390488d8760a15834023961f0edca05068058763f06805c80061f0ec1a010013580a0d008e51e4c61db8c0a0d008e58760506b88023961f0fc0a0d049318763f0b00472cb6
  | 6, 0, 10 => 0x320141a011c93187c3b1d01402306000001405010050760530004724d61d8282c011c80187e054b804724c61d91c0a0d008e580c3f028345c3961d8fc1e66008e58763f15834720961f0ec0a0d0497587c0a02834021c67300c0a0d008e58760a2c004720061d9947e05068058003e030141a015
  | 6, 0, 11 => 0x1d8141a39048718763f0b0e4120061d8fc0ae8068058140506804724c60283402390e23d8763a0680472bc61d8280a60008e58803b1f814040161db9c0a0d008e58763f2c0e4120061d8e80a671c825876050b0e4125d61d83402390023d8763f31834403961f0ec7e0d0480187606028d802396
  | 6, 0, 12 => 0x1d9901a011c8018763f02808020961d97c0a0d008718803e02834024d61d8fd2e011c80199c3a02834023961f0ec8605068058763f0298072096050141a01650e58763f7603442396358ec7e05010058763f0283402eb6750fc1a011c8019240a06804720061dba47e05068058763a1583470396
  | 6, 0, 13 => 0x1d0141a381c9318760302834720961dbbc0a0d1c8258761600884724d61f8141a013a9318be3f02834024c6000f814050b00547c6902834024d6698fc1a011cbb9814050680472c76200f81405068058763f0283402ed61f0fc140d008018764702834fe0161d8fc0a0d0089981405068b842396
  | 6, 0, 14 => 0x1d8180a0d188e587c3b1d0ac1a016380ec7e05010058763a218141a0161d8fc0af2008e5874050680472f161d815e00d008e587c0a02834020960518c1a011c80191a6306804724d646990c60d008e58060506804721261d8282c01108e5876da0283440396200f87e05068258d63e050141a016
  | 6, 0, 15 => 0x1d8280a0d009b18763f06804ea006018141a011c9358765f1f83402006200fc1e0d170e58763f0b0847209646828c60d008e58d20506804728f6050141a011cbd58763f7a004720061d8fc5a211c8c18760702834720961d8141a013a9758e03b3d8141a016798fc0a0d008e58760506804d84d6
  | 6, 1, 0 => 0x28da05068054aa0522034023961d8fd2e01108e58763f7c03402396018280a0d008e587c3b378141a0161d8fc0a0d00bdd8763a16834423962a8141a011c93587c3f02804604c61d8e81a381c801876057b004724d601814880d008e58de05008e4604c61d8fce805068058763a1585802396
  | 6, 1, 1 => 0x1d8fcda050b0058760a028d8023963b8ec7e050680587c3a02834024c61d8fc0a0d00bed8763f22034203961d9bc0a16008e587c3b1f814b0016380f814050680587605069d5f40962a8280a0d008e58763f02834d80961f8141a011cbe58768702834024661f0ec7e050684191a3f3183472096
  | 6, 1, 2 => 0x1d8fc0afe008e5814630680442396000141a011c8494760a02834ea0961d97c14050682587c3b1f804600061dbf40a0d008e5874050b004724c601815320d008e58aa3f02834720961d8141a75049358763f15804723061dbf07e050680587c3f02834027361d8fc0a16080e58063f0283472096
  | 6, 1, 3 => 0x1d8e82c011c80187c3b0501404016670fc1a011c801876a302834023961d8fc0a7c009198760506804730061d8e8b0011c801876050c034024d61d8141ac40497587c3b1d034020061f0ec0a02009358763a15950023967f8141a011c93187605008e4601c61d8141a3904ad9874030283470396
  | 6, 1, 4 => 0x1f0ecf6050682587c3b1f814040961d8fc0a51100e58763a02980023961d8fc0a58008e58763f02836043961f0fc0a0d3c8058763419834023961d8fc0a0d080e58760a028601a016468fc1a011cb4194c3f028345c3962011c0a0d170e58763a06804725e61f02a0205068058766f0283402396
  | 6, 1, 5 => 0x1f98c1a011cc118760702804723061f0ed0005068058764406804730361f815a40d1c825876d102834720961f0fc0a0d009f587c3b02834f00161f0e806050680587c3b1f81402836200f87e05008c187e2d06884724c61d8fcf605010058763f028601a0961d81402392e8c1876030280472306
  | 6, 1, 6 => 0x1d8fc0a163f80591a3f31804723061d8e80a0d009a987e0a028601a0161d83c1a011c93587c3f05014040161d8fc0a011cc1d8763a029a0023961a0fcc60d008e5876050b1e0023961f8141a011cc198763f02c1402396000280a0d3f805474030285802396200f87405068058763a1599c02396
  | 6, 1, 7 => 0x468e8c60d008e58763f06c28730961d8141a011cc218063f02804723061f0fc1a01001318760a02834020461d8280a39048c18de0d008e4004c61d8281e0d008e58803b1f8141a0461d8280a0d00a9187e2b06804724c61d8fc0a01360c18763a0b004423961d8141a0102135876051c824604d6
  | 6, 1, 8 => 0x1d97c1405008c1876be02834720961d8141a011cc398760315834023961f8580239001318763f07834720961d8141b0d008e58aa3f0280472306358ec7e05068118763a02834026c61d8fc0a0d00c3187605068049a4661d8fc0a56008e58763f06806160061f9600239001318740533804724c6
  | 6, 1, 9 => 0x1d8fc0a75048c18763f02836220162a8e80a0d008e587605008e460b661f814c0011c9318763f02834031061d8141a78008e58a63a02834023961d8280a0d0091994c3f3183402396000680a0d008e54770f29034023961d8fc0a0d020258003b218141a0151d8185a05068e580a0d008e4384c6
  | 6, 1, 10 => 0x1d814a2011c9358760506c54023961d8fcc0011c8018766402944023961f8280a0d0081180a0d008e4ba4c61d8e80a0d3a8258060506804724c6030141a01170e59de0506804724c61d83402390007187c3b1f814028661dc501a011cc4d8763a33804720061d8fc0a0d04919a243f0283402396
  | 6, 1, 11 => 0x1d8fc4405068058763f2c004d80061d828a40d008e5876c502834023961d8280a51008e580e0506804724c61d8141a011c85180c0a028345c396018fc560d008e58763f2b834023966c0fc0a0d008e58763f02860023061f0ecf605008c18763f02808022e61d9481a011c9358763f5403402396
  | 6, 1, 12 => 0x1d8fc0a511c8258764702834720961d83402392e8018763a028601a0161d80c1a011c801874030299c023961dbbc1a011c80187c3b438141a0161d8fc2c01360018764522034720961f0ec7405010058763f0283402c461f85802211c9318760602834703961d9147e050100587e0a0283402466
  | 6, 1, 13 => 0x1d8fc0a630e80587c3b1f8141a206200f80e05068058763f02834028861dc600a0d008e587e0506804d84c6000f80a0d008714762b0680472b661f0280a0d008b980a0d1c8249a4c61fc5c0a0d008e58803e1f834020061d8fca40d1c8258760506804731661d8280ae8068058803e1f8141a2e6
  | 6, 1, 14 => 0x2f8280a0d0093187605069e0731a6458ec7e05010058763f02835d60961d8fc0a16100e58aa3f02980023961da280a0d00811814050b0045c3961f114140506805814058c834023961d8fc2c2e108e5876050682002396050141a3904931876070680472006200fc0a16170e58763f0286112016
  | 6, 1, 15 => 0x1d8fc0a01020c18763f0f0141a3961f0ec7e053e005876be02804723060283402395b1318003e018141a0151d8fc1e011c8c18763f02808020064d00c0a0d008e58763f02834031d61d8fe3805068058760d1c824004d61f0ec0c050680588e0a0283402396000ec0a02009354763a0283636396
  | 6, 2, 0 => 0x458f81405068058764e1f8141a0162a8fc1a011c801a420a02834023961d8fc0a011cc81800030285802395050163e0d008e58800302834023965f0680a0d008e591a3b1f814040161f8141a7504931876060285802396018fc1a011c8018760a068e4120061dc780a0d1c9758003b0501404015
  | 6, 2, 1 => 0x18141a011c82587c3f02808024c61d8340239002d987605069d4125d61f0280a0d00801876be16834423961d8fc0a0d100e58760578034720961d8fc0a0d00c898763f02804604661d8e80a0d008118763a028e412306000ec7e05010254765f0503402006000f80e05068054763a0783402396
  | 6, 2, 2 => 0x1f0187e05068058763f02834032761d8fe4c16008e58760506804d4b66270e80605068058772502834023961d8e80a0d009199243b1f81404016468f81405068058763f069d4120061d8fc320d008e587e050c034024c61f0ec0a160093587e0592004724c61f1ec0a0d00931877230283402396
  | 6, 2, 3 => 0x1f0ec7e02008018764522004723061d8fc0a011cac18763a02834f03960000c0a0d008e54803f02834fe2e61d8fc0a02008858003f0501404015458ec7e180680587c3b02834028f61d8180a0d008e587e050680473296940fc0a0d008e58003e050141a0951d8fc0a0d00a4d87c3b050142c016
  | 6, 2, 4 => 0x50141a011ccb180c0531834023961d91c0a011c8c19243e050141a0161f0ed2205068058763f0c034020061d8142c011ca3d8149502834023961d8fd2a0d108e587c3b3d834020061f0fc0a0d049cd876be15834023961f8141a011ccad87c3b1f8142c096050141a7f008b98772a0283402396
  | 6, 2, 5 => 0x698281a011c80187d2e050141a0161d8e8560d1c8258763f0283402e461d8141a101c9358772d02834023961d9b40a0d009359240a02858023961f0ecc805068058763f0298c0401622b380a0d008e591a3b1f8601a0161d8141a211c97580a011c8c09a4c6660fc0a0d008e5806050680472b66
  | 6, 2, 6 => 0x1f83c1a011c9318773102834023961d8fdae011c8018760a02834203961d9900a16008e58760a368141a0161d8280a76008e58763f02cc072096978280a0d008e5876052c004724d61d8e8a40d008e58763a02944023961f0280a0d0088581405008e4604c61f0280a0d008c58803f029985c396
  | 6, 2, 7 => 0x1d8fc0a0d9a0e58763f368141a0961d8d0880d008e59be0506804724c61d8fc0a011cccd876011c8c0004d61d9bc0a0d1c82587e0506804084c61f8147209181318763f02834033261d8fc1a016c8018770f02834023965f0141a011c9318763f02835360161f0fc14050b0058760a0296002396
  | 6, 2, 8 => 0x1f0280a33068058140531858023961d8141a011c8498803f028601a0161f8141a791cbd58803e3d8141a0161d0141a39049318764506804733560000c0a67008e54760a008e460006200f87e05010058763f02960720961d8141a011ca3d8070102834023961f0280a63068058146d0298c1a016
  | 6, 2, 9 => 0x1d8fe4c0d1cafd9383e1f8141a0161a028c60d008e58763f06804080061d8fc0aa0068058763f1c824600061f0ec7405068e1876be06804720061d8fc0a0d00a798773806804733761d8fe6c0d008e59d43f02834023961d8fc300d008858763f078345c396200f87e0f06805876051c824ba306
  | 6, 2, 10 => 0xec7405010055f8ce1f8141a0169d00c0a0d008e587e0a368141a0161daf82c01108e58763a02858703961d8141a011cce58761502834023961f0fc0a0d00a758de0a02834023961d9900a0d008e58763f0285802756378141a011ca758760707834023961d97c7e050b0059423b1f8141a016
  | 6, 2, 11 => 0x1f8141a011c8498763f02bd0023961d914560d008e58760a02804728361f9481a011c93187e0528804724c6238141a011c9318003e05014023051d8140239419358763f5c83402396229101a011c9318c80531834023961d9148860008e58763f06804004661d8fc0a0d00ced8763a068e412006
  | 6, 2, 12 => 0x1d8e856011c8c187605069e0720961f0ed1405068058740302834720961f0ec74050b0058760a02834fe0161d8fc1a011ccf587cce1f8141a0161d8280a0d888058763f028e412836200fc0a0d008118763f0283618096738141a011c93187605069fc024d61d8fc1a011ccf18763f0b00473096
  | 6, 2, 13 => 0x1d8fe820d108e58760a0299c023961d814cc011c9358763f02834fe0961d8fc0a0d1cd018803f0283402466068047200269318763f028367e3961daf80a4f008e58004e018141a0151d814ce011c9358763f28804720061dcf80a0d008e58764706804720061d8fc0a0d00aa994c3e1f8141a016
  | 6, 2, 14 => 0x6b0f814050680591a3f31944023960d0141a01108e58763f0299c720961d9ec0a180680580a0d1c824ba4c61d8fc0a18010058763f02840723061d818320d008e58763f36814023061d8280a66008e587c3b3d814040161d8fc5a05010058140d008e4004c61d9bc0a011c8c18b4551f8141a016
  | 6, 2, 15 => 0x1d8fc0a0d00b3d88a5522034023961d8e80a0d080e58763a368141a0161d8141a781cad98763f02998720961d8fc560d1c0e580a0d008b8721c61d8680a0d008e587c3b558141a0161f8347209001318763f0680472bc61dd080a0d008e58763f0283402ad61d0140239181318003f02808024c5
  | 6, 3, 0 => 0x1d83472092e8018763f02834734561d8fc0a0d0208587c0a028601a0161d8141a011cd118761b02834023961d8e80a671c0e580006028345c3951f0285a050680587c3b1f8b41a2161d8fc0a01a1a0d8763f02835880961d8e80a58008e587e0a02834fe0162380c0a0d008e587c3b1f8141a2c6
  | 6, 3, 1 => 0x2280c0a0d008e58760a06804d80061d82a38050680587c3f02858024c61d8fc0a02008e1a8c0a0283402396378142c011c93180605068045c3961d834026c001358060515834023961dbfc0a0d008e58763a008e460006000ec7e020080147f1702834720961d8fc5a16108e587c6f02834024c6
  | 6, 3, 2 => 0x1f0ec7405338058763f15858023961d9900a0d100e58763f069b0120061d0ac1a011c9318760506805268f61d9ec0a0d008118003e0503402005200141a2e1c9358763f0280802046038141a01170e58343f02834023961d8283c05068e587c3b1f8ac1a0161d90c7e050680587e050680472f16
  | 6, 3, 3 => 0x1d8280a0d100e58763f02808024661d814f0011c8c187c3b02834021c61f0ec7e16008018763fa4834423961f0280a0d008e187c0a02b841a0163b8ec7e0d008018740302804723061d8fc1a017d8018763f0680473486200280a0d170e58763f02834734761d8141a201c93587c3b1f96002006
  | 6, 3, 4 => 0x1d8142c011c87187c0a02834020461d8fc0a7f008c18763f02980203961d8e80a011ca0d8803f02834725b61d8fc0a0d00ac9876fd06804720061d8fc2c38108e58de0506804724c6001007e05010054763f02804734b61d8fc1a211cd298803e1f8141a0461d9ec0a0d009198763a0295802396
  | 6, 3, 5 => 0x18141a011c8018760506804722461d8fc1a011cd3587c06050141a0161d8141a011c88d8154c02834023961d8fc0a0d00c2d87e052c004724c61d8fc0a0d910258140506804725b6050141a2e1c82587e0506840724c61d8141a01499358760a0c834023961d8e80aa2008e587e6d02834024c6
  | 6, 3, 6 => 0x1d8fc0a0d178e58763f15950023961d9bc1a011c8018763a02834734e61f80472300013191a0302834023961d8fc560d008e587c3b02834025d61f0ec0605068058763f9305872096490141a011c87187c3b778141a0161dc940a0d1c82587c0a02834024661d8e80a0d3f8058be0a02834022e6
  | 6, 3, 7 => 0x1d8141a011c87187c3b1f858022161d8fc1a011c9798740d008e4004c61d8fe9e0d008e58803e1f8142c0161d8e9500d008e587c3f02834021c61f0ec0e05068058763f2c004720060000c0a0d1c825476050b004725d61d80c0a16008e58763f06840720061d8180a0d1c8258763f3683402006
  | 6, 3, 8 => 0x1f0ec0a0d0493591a3e1f98c1a016468fcda63068058763f5a8141a0161d8fc0b52008e59240302834023961d81c0a16008e5aa23e050141a0161d8141a381cad98740315834023961d8fc0ab4068058763a2b834023961f540140506805876062f8141a0166c0e80a0d008e58763a0299802396
  | 6, 3, 9 => 0x1d8fcda050e805876050b0e4124d61f00c7e05068058060506804423961f0ec14050682591a3f31858023961d8fe0a011c8018760506806a83961d8fc0a4401005a5c030283402396978280a0d1c8258763f02960026c61d8141a011cd4d8763a560141a3961d8fc0a020093580a6306804721c6
  | 6, 3, 10 => 0x1d8fc0a0d5c00580a0d3c004724c61d8fc0b57008e58063f0285802396200fcda05068058760a02858720961d8fc5667008e58aa3f0283420396050141a01ab0e587c551f8141a0161f8140239419318760302834023962acb80a0d008e58763f05014040161d8141a011cd558763f02858026c6
  | 6, 3, 11 => 0x1d8fc0a0d009a98765f050142c0161f8141a7f009318760a02a5c023961f1a47e05068058060531834023961f0280a0d0093587c3b0283402b661d81c0a0d008e58aa3f02858023961d8141a3904a3d87c3f038141a0161d8fc0a0dac8e58760506804735861d8152e011c9358763f009b060006
  | 6, 3, 12 => 0x1f0d014050680587e05068b8727d603814c60d008e58763f02a5c720961d00c1a011c8019423b1f8141a0961d8fc0a0d00ae981405008b8723061d8fc023941801a5e3f02834727361d8142c011cad98803f028b872306490280a0d1c8258763a06804d80061f0280a44068058003b3d81404015
  | 6, 3, 13 => 0x3e0501404015200e80a0d170e587c3f050141a0961d8141a013abe98764e1d0141a0164917c14050680587e0533804724c61d9900a0d1c8258763f02880723061d834f0011c8018763f02858ea096
  | 7, 0, 0 => 0x1d8141a01108e49ae001d8141a011cad98772e02834023926b8ec7e050680420397490ec14050680472e3b1f8141a39049cdc003b2f8280a0d00b0ec7f0106804720071d8fc0adb0680472e3b1f8141a01ab0e5c00551f8141a011cb248760506804724d7468ec7e05068e412e00018fc0a0d008e58003b050141a3904b4bc763f0283472097
  | 7, 0, 1 => 0x1d8fc1a011c80212e3b0298c1a011c935c763f050142c011cb8ec7e0506806b43971d8fc0a440b00472e3b1f814022e1c8c1c763f02858023926b8f8763f050141a0171d8280a0d0088472e3b050141a01188e5d243b1f8141a3904b8ee5c0a02834023971dd407e050680472e001d8fc0a0d3a82587c3b1f814880d00b8f8763f02834024d7
  | 7, 0, 2 => 0x1d8fc0a63068e412e3b8a0141a011c935c803b1f83c1a011cb8ec140519834023971d91474050680472e921f8280a0d008e5c003b1f814300d00b0ec14053183402397000f8767b0283402c3b1d0141a01170e5c763f02834023947b8ec74051583402397000f8763f0280802c3b228fc0a011c8c1c763f02834423904b8ee5c3f0283472097
  | 7, 0, 3 => 0x1d8fc0a0d008e69ce001daf80a0d008e58763f0283402395fb800763f07834023961d8e80a0d008e400e8d1d8fc0a011c8c1c7e0a0298c1a011cb8ec0a0d3c004724d7000ec1405008e460c3b1f814023918001c76341f8141a011cb8007605008e4604d61d8fc0a0d008e608e3b1f8141a011ca75d383b1f8141a011cb8ec7e640283402397
  | 7, 0, 4 => 0x1d9147e053000472e921d8fc0a011c8c1c003b1f8141a01233298763f0283402397000ec7405068e412c3b1fb500a0d008e5c7e05068045c392638ed9c3f0283402397698ec7e050680472e3b1f8340239003b9c763f0283402396838ec743f0283470397468ec74050680472f2e670fc0a0d008e5c003b1f8141a01023000763f028e412306
  | 7, 0, 5 => 0x1d8fc0a63008e460e3b168141a011c935c003b229101a011cb0ec8a3f06804720071d8fc5a054b80472e3e1d8e87e0506805c763a0283402211cbb58760a02834023971dcb874050680472e3b1f834022e1c801c763f0283402398d38ec7eac02834023976b0ec0a0d008e49ae3b1f81402211c8c1d243b1d0141a011cb9147e0506804724c7
  | 7, 0, 6 => 0x468fc0a0d008e498e3b1f8b40a0d1c825c7c3b1f8141a01263800140506804724c61d9bc0a0d008e498e3b1f8141a01ae0e5c763a0298c1a011cb8fc0a0d008e4004c71d8fc0b5b0680472e00028340239269318760a168141a011cbb58763f0283472097000ec7e520680472c3b1f8141a011cc4dc003b238141a011cb0ec743f0285802397
  | 7, 0, 7 => 0xec0a0d1c824bac921f8141a011c931d1a3b1f83402390038ec0a0d008e0724d71d815c20d008e49ae001d8281a011c801876c01d0141a011cb8ec7e050680440397229547e050680472e001d8340239001358763f640141a011cb8007e05068e4124c6200fc0a0d008b872e3b1f8142c011c931ebc3b1f8141a011cb8ec7e0506804735d7
  | 7, 0, 8 => 0x1d81814050680472e921d8fc1a011c801c763f06c2802390038fc0a0d3c804724c71d8fc0a0d1c0e412e3b1f815c20d1c825c763f02834026c0038fc0a0d00884724c7970fc0a0d008e498e3b1f816be0d008e5cde3f028340239263800763f068e412006000ec7405008e460c00000ec7e05010054760a0283402381cb8ec14057083402397
  | 7, 0, 9 => 0x358f8763f0283402e3b1f9601a011c801c803b1f8142c011cb8ec7e0506804721c7000f8763f0285802c3b1d0fc0a67008e5c763f02834023963b9007c3b1f8141a0171d8fc1a01108e400e3b970fc1a011c801c763f028345c211cb8fc0a6306804724c71d8fc0b600680472e00000f81405068054763f760141a011cb8ec7e050680594397
  | 7, 0, 10 => 0x1d8e85a050680472e3b018fc0a0d008e5c003b378141a011cb0ec7eef0283402397000fc0a011c8c098c3b1f8141a011ccddc763f02858023904ba34763f31834023971d8fc0a0d008e5eae3b02834023926a3dc763f168140239183b58763a0283402397000ec742b0680472c3e1d8fc0a0d00825c763f3183402390038eea00a0283402397
  | 7, 0, 11 => 0x1d8280a440680472e001d8fc0239180018d23b1f8141a011cb8ec140506804724d71d814880d008e49ae3b1f81c0a0d008e5c763f930141a011cb800740506804724c6000ec7e052c00472c701f0ec7e0506805c76551f8141a011cb8ed823a0283402397000ec7e050684072c001d8fcda05068058763f0283402392eb8ec7e050680473617
  | 7, 0, 12 => 0x1d8fc0b630680472e3b2f8fc140506805c764702834022e1cbb587e0506804724c71d8fc0b620680472e3e1d8fe020506805c763a0283402381cb8ec740570834023971d8fc1405068e412e3b1f814880d1c825c003b1d03402390030ec680a02834023971d8fc0a0d1c8249ae3b1f81402381c8c1c763f3183402211cb9007e053183402397
  | 7, 0, 13 => 0x1d8fec8050680472e3b5f0141a01108e5c763f1683402390038f8763f3d8141a017000ec7e05069fc02c3b02834023926c69dac3b1f83402390038007605069e002396000e806050680472cd61dbbc0a0d008e5c7e2d028340239263800763f0280472836200ec7e053300472e3b1f8141a3904afdc763f0283402395b38ee703f0680472007
  | 7, 0, 14 => 0x1daf87e050680472e3b1d014880d008e5c763f1683402211cb8ec7e0d008e0720071d8fdc20d008e400e3b1d0141a011c935c763f0501402391838ec7e0522004723071d8fc0a0d008e612e3b1f814023918135e743b1f8141a011cb8fc0a0d008e0724c7468ec7e052880472e3f02b841a011c931c003f0680472002630ec0a0d008e49b137
  | 7, 0, 15 => 0x1d8fc0b660680472e3b1f8141a3904931c7645970141a011cb800763f02834403961d8fc0b5f068e412e3b02d801a011c935c7c3b1f8141a011738001405068045c3961d8fc0a0d008e66ae3b1fd940a0d008e5c760a028340239263800803f028345c3961d8141a011c93498e3b1d0fc0a0d1c825c003b1f834026c0030ec740a0283402397
  | 7, 1, 0 => 0x1f814880d008e498e3f02834023926931c0000018141a011ca8ec140506804721c71d91c7e050680472e001d8180a0d008e5876451f8142c011cb8ec7e0506804736871d8fc0a0d008e5dce3b228fc880d008e5c763f168141a211cb8ec8a3f0283420397b38ec7e050680472e3b1f8142c01170e5c7c3b228fc0a0d00b8ec7e058c83402397
  | 7, 1, 1 => 0x468f8763f0283402e001d8142c011c9358763f2203402390038007c3b050141a0161d8fc0a58008e400e401d8141a011c935c763f06804720026b8f8763f0283402007000f87605068049ac3b1f8141a011cda5c763f028ac1a011cba2c7c3b1f8141a0171dc847e050680472e3b1f8163e0d008e5c7e0a0283402392638fc0a0d008e4989d7
  | 7, 1, 2 => 0x1d8fe4c05068e412e3b1f8141a7f008b9c803b1f8141a3904b8ec743f02804723071d8141a011c8249ae001d8141a011ca3d8763fb50141a011cba34763f0285802397000f8763f0283412c3b1f8141a3904975c003b050142c011cb1a4760506804724d7200ec14050680472e3b1f8281a011c801c763f0285802390038ec7e05068e042397
  | 7, 1, 3 => 0x1d8fc880d0088472f2f1d8fc0a0d008e5c7c3b1f8141a0110b8ec7e05008e4604c7000f87e0a0283402cd31d8fc1a011c801c7c3b970fc0a0d00ba48763f0285802397000ecc8050680472c3b8f0fc0a0d008e5c763f028340239963a487c3b1f8141a0170024814050680472c3b1fa540a0d008e5c760a02834023904b800763f0285872096
  | 7, 1, 4 => 0xec7405068e072c001d8fc0a0d009d58763f0283614011cb8ec7e053185802397000ecbe3f0283402c3b1d0fc560d008e5d1a3f0298c1a011cb8eed83f02834023971f0ec7e053183402e3b1f9b40a6306805c000a0298c1a011cb5ac763f02834023971d8fc0a0d008e4e6e3b1d0141a011c931c763f0285802211cb8ec7e0506804ea097
  | 7, 1, 5 => 0xf8763a0283402c3b1d00c0a0d008e5c803b1f81402391838ec7e0506806363971d8fe0205068e412f6d1d8fc0a0d008e5c003e1d8fc0a011830ec7e052c034023971d0fc0a0d008e498e3b1fb84a40d008e5c763f02834f2011cb8ec150102834023971d8fc0a0d008c472e3f640141a011c931c766f1f8141a011cb8ee020506804724d7
  | 7, 1, 6 => 0x1d00c7e050680472e3b1f8141a011cc0dc763f068047200263db8763f02834023971f8141a011c9318ee3b1fd040a0d008e5c763a02834023904b8ed803f02834023971d8fe28050680472e3b1f8140239048c1c003b1d0142c011cb0019c3f0283402396200ec74050680472e3b1d0fc1a011c801c763f028cc1a011cb8ec7e0506804727d7
  | 7, 1, 7 => 0xfc0a16008e498c401f8141a011c931e8c3b1f8141a011cb8ee703f0283402397000f87e050680498c3b1f8b40a16008e5c006f028340239263234763f02834403971f0ec7e050c03402e3b1d0141a011cad9c763f0283c1a011cb8f8763f168141a017000ec7e2d0688472c3f028340239263d5c763f02834f0011cbb587c3b1f8141a017
  | 7, 1, 8 => 0xec0a0d008e438c3b050141a01170e5c003b1f85802390030f8763f02834023871f0ec7e057083402e3b1fdbc0a0d008e5c803b1f8340239003900763f028345c397000ec7e58008e400c001d8e80a67008e587605068045c3926b8fc0a0d008e4124c7000f8763f0680400c3b1d4040a0d008e5c763f0680472009bb800763f1583402396
  | 7, 1, 9 => 0x1d8fe98050680472f3a1d8e80a0d008e5c763f0680472090038ec7e0506804725b71d8fc0a520680472e3b1f8141a2e1c825c7c3b1f8141a010238ec8a0a02834023971d8fc0a16008e072e3b02834023904975c763f028340239a538ed823f02834023971d9140a440680472e401d81c0a0d008e5c764502834023926b8ec7f490283402397
  | 7, 1, 10 => 0x1d8280a0d008e400e8d1d8141a011c935d1a3b320141a011cb800763f0b00442396000ec0e050680472c3b02834023900135c7e0a02834022e1cb800803e1f8141a016000ec0a0d008e4bac3b1f816e00d008e5c003b018141a011cb00076ef02834023961d8fc0a0d008e596e3e1d8fc0a0d00919c76451f8141a3904b8fc0b6306804724c7
  | 7, 1, 11 => 0x3b030fc0a0d008e5c763f0283403721cb8ec7e05068e412007000ec7e0506804d8c001d8141a390493591a3b050141a011cb8011a3f31834023961d8fc0b710680472e3f808141a011c931c771e1f8141a3904bd447c3b1f8141a017
  | 8, 0, 0 => 0x468ec7e050680472e001d8280a0d008e58763f028340239003800760506804724d61d9147e050680472e3b1f8141a01170e5c763f808141a011cb8ec7e050680472097000ec7e050b00472c401d8fc0a0d008e5c003e1d8fc0a0d00b0ec7e0506804724c71d8e87e050680472e3b1f8280a0d008e5c763f029101a011cb8ec7e0506804724d7
  | 8, 0, 1 => 0xec7e0506804703971d8fc0ae10680472e001d8fc1a011c8018003f0283402392630ec7e2d02834023976b0ec7e050680472e001d8e80a0d008e58003b1f81402391830ec7e0531834023971d8fc0a0d0088472e3b970fc0a0d008e5d243b1f8141a011cb800763f0283472096
  | 9, 0, 0 => 0x763f0283402396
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
  | 0, 0 => 0xfff2b3fffe00fffffffffffff0cfccff99ffc0cd4c141032ffffff0a66000f0030006000c0cd4cf599ff0f3033006600
  | 0, 1 => 0xf0cfccff99fff0cfccff99ff0f0030e0e1c4ffffff1e76320f0030006000fff2b30a66003f32b30a6600c0cd4cf599ff
  | 0, 2 => 0xf3033006600000000e081c4ffffffffffff0000000000000c0020004000000000f599ff0f3033006600c0cd4cf599ff
  | 0, 3 => 0xf0030006000f0cfccff99ff0c0020004000000d4cf599fffff2b3fffe00ffffff0a6600f0cfccff99fff0cfcc1e1032
  | 0, 4 => 0xf00300060003f32b3ebefcd0f0030006000000d4c0001ff3f32b30a6600f0cfcc1e1032c0cd4cf599ffc0cd4cf599ff
  | 0, 5 => 0xc0cd4cf599ffc0cd4c000000f0cfccff99ffc0cd4cf599fff0cfccff99ff0c0020004000ffffff1e76320f0030006000
  | 0, 6 => 0xe189cd0f0030e0e1c4ffffff1e7632fffffffffffff0c2800a00000f0030006000c0c000000000f0ffcf1f1e3b
  | 0, 7 => 0xfff2b3fffe00ffffff1e7632bfbbbb1e7632fcefee1e5432ffffff0a6600ffffffffffffacab2a1c5432c0c000f59800
  | 0, 8 => 0xfffffffffe00000000e189cdfffffffffffff0c280ff9800ffffff1e7632fff2b30a66000f3033e1efcdffffffffffff
  | 0, 9 => 0xf0030e0e1c4ffffff1e7632000d4c0001ff000000f599ff000000e189cd000d4c0000320f0030e0e1c4c0c000f59800
  | 0, 10 => 0xf0cfccff99ff0f0030e0e1c4ffffff0a6600000000e081c4ffffff0a6600c0cd4cf599ff0f0030e0e1c4ffffff1e7632
  | 0, 11 => 0xfffbbb1e76320f30330066003f32b30a6600fff2b3ebefcd3f32b3ffffffffffff1e7632ffffff1e76320f3033e0e7c4
  | 0, 12 => 0xf0030e0e1c40f0030e0e1c4ffffff1e7632fff2b3fffe00f0cfcc0a0000f0c280ff9800fcefee1e54320f0030e0e1c4
  | 0, 13 => 0xfff2b3ffffff000d4cf59800fcefee1e5432afbb3b1c7632ffffffffffffacab2a1c5432ffffff0a67ff0f0030e0e1c4
  | 0, 14 => 0xffffff1e76320f0030e0e1c4bfbbbb1e7632ffcffc1e70323f32b30a66003f32b3ffffffcffd7ff5fffffffffffffe32
  | 0, 15 => 0xecef6e1c54320f0030e0e1c40000000000000f0030e1e9cdfff2b31e7600000d4c141032c0cd4cf599ffc0cd4cf599ff
  | 1, 0 => 0xfff2b3ffffcdf0ffcf1e16320f00300060000f0030e0e1c4f0cfcc1f183b3f3fff0a67ff0f3033f5fffffff2b3fffe00
  | 1, 1 => 0xd4c000000000000e081c4fffffffffffffff2b31e7632fffffffffffffffffffffe32000000000000031011e1abcd
  | 1, 2 => 0xe081c4fff2b30a67fff0cfcc0a0000ffffff0a6600acaf6e1c5432fffffffffe00ffffffffffffffffff0a6600
  | 1, 3 => 0x3002800a0000000000e189cd000000f59800fffffffffe00e0cf4c1c1032fffffffffffff0cfcc0a0000c0cd4c141032
  | 1, 4 => 0xf3d7f0067ffffffffffffff000000f599ffc0c908141032ffffffffffff0f0030e0e1c4ffffff1e7632cfcd7c147032
  | 1, 5 => 0xffffff1e7632f0cfcc0a0000c0cd4c141032f0cfccff99fffff2b3fffe00c0cd4c1410320f0030e0e000f0cfccff99ff
  | 1, 6 => 0xc0cd4c000000000000000000ffeffe1e7432efef7e1c7432ffffff1e7632000000e189cd000000e189cdf0ffcf1f1e3b
  | 1, 7 => 0x3002800a0000fffffffffffff0cfcc1e10320f3033006600000d4ce189ff131091e3abcdf0cfccff99ffecef6e1c5432
  | 1, 8 => 0xf599ffacaf6e1c543bfff2b3fffe00bfbbbb1e7632fff2b3fffe00000d4c0001ffffffffffffffffffffffffff
  | 1, 9 => 0x444e189cdfff2b30a6600acab2a1d5c3bffffff0a66003f32b30a6600c0cd4cf59800ffffffeae7c4f0cfccff99ff
  | 1, 10 => 0xf3033e0e7c4ffffffeae7c4000000e081c4f0cfccff99ffffffff0a66003f32b30a6600fff2b30a66000f3033f5ffff
  | 1, 11 => 0xffffffffffffc0cd4cf599ff3f32b30a6600fffffffffe00f0c280ff99c4ffffffffffffacab2a1c5432ffffff0a6600
  | 1, 12 => 0xfff2b3ffffffffffffeae7c4fff2b3fef600808908141032ffffffffffffc0cd4c0001ffcfcd7cf5f9ffffffffffffff
  | 1, 13 => 0xfff2b3eae6000f3033006600bcbbab1e5632f0cfccff99ffbfbbbb1e7632ffffff0a6600fff2b31e7600f0cb881e1032
  | 1, 14 => 0xafbb3b1c7632000000e081c4000000f599ff0f3033e0e7c4ffffff0a66000f0030e0e1c4000000f599ff3f32b3eae600
  | 1, 15 => 0xfff2b3ffffff0f0030e0e1c4fff2b30a6600fffbbb1e7632afbb3b1c7632bfb2b31e7600000d4cf599fff0ffcfff9fff
  | 2, 0 => 0xf0ffcf1f1e3b000000f599ff0f0030e0e1c4000000000000000000000000c0cd4cf599ffffcffcfff9ff000000000000
  | 2, 1 => 0xffffffffffff000d4c0001ffc0cd4c000000bcabaa1e5432afbb3b1c7632cffd7ff5ffff0000000000000000000001ff
  | 2, 2 => 0xffffff0a66003f32b30a6600c0cd4cf599fff0cfccff99ff000d4c0001ffffffff0a6600eceb2a1c5432bfbbbb1e7632
  | 2, 3 => 0xf0cfccff9800fff2b3fffe00acbb2b1c5632fcebaa1e5432c0c000f599c4000d4c0001ffcfcd7c006000fff2b3fffe00
  | 2, 4 => 0xacab2a1c5432fffffffffffffff2b3fffe00000000e081c4fff2b3fffe00b08b881e1032fffffffffe00f0ffcf1f1e3b
  | 2, 5 => 0xffffff0a6600fff2b3ffffc4ffffffffffff0000000001ff000000f599ffffffffffffc4000000f599c4ffffff0a663b
  | 2, 6 => 0xf3033006600f0cfccff99ff0f3d7f0067ffc0cd4cf599fff0cfcc1f183bacab2a1c5432fff2b3fffe000f0030e0e1c4
  | 2, 7 => 0xc0cd4cf599fffff2b3fffe3b3f32b30a66000f3033006600acab2a1c5432ffffffffffff000d4c0001fffff2b3fffe00
  | 2, 8 => 0x3f32b30a6600fffffffffe003f32b30a6600000d4c0001c4fcefee1f5c3bfff2b3fffe00f0cfccff99ff3f32b30a6600
  | 2, 9 => 0xf0cfccff99ff3f3fff0a67ff0f3033006600ffcffc0a6000f0ffcf1f1e3b0f3033006600f0c280ff98000f0030006000
  | 2, 10 => 0xf0030e0e1c4c0cd4c000000000000000000c0cd4cf599ff000d4c1519ff0f3033e0e7c4fffffffef7f6fff2b3eae7c4
  | 2, 11 => 0x3f32b3eae7c4ffffffffffff000d4c00003bc0cd4cf599ffcfc030f5f800c0cd4ce081c4c0cd4cf599ff3f32b3fffe00
  | 2, 12 => 0xffffffffffffcfcd7cf5f9ffffc2b0fff800ffcffceae1c40f0030f5f9ffcfcd7ce0e1c40030030006000f0d7ce0e1ff
  | 2, 13 => 0xffc2b0fff9c4ffffffffffffffffffffffc4ffffffffffffffffffffffffffcffcfff9ff00000015183b3032830a0600
  | 2, 14 => 0xc0c000f59800f0cfccea81c4cfc030f5f9c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000d09800fffc0cd099a7fa0fc0ff01f8c5fc0cd011a2fffc0c800100ff0c30d041a0c5fc0cd099a705f03f00fe07
  | 0, 1 => 0xfa0fc0d001a0fa0fc0dc01b0ff0c30f0e1e4fffc0cd011a2ff0c30d0e1a4fff0008000003a03f32f6658c5ffffffffff
  | 0, 2 => 0xfffc3fd055a2fa0c00f001e0fffc00d001a00003f32f6658fe0c20d041a00003f37ffefffffc3fd0ffa7c5fc00d099a0
  | 0, 3 => 0xff0c20d041a0fffc0cd099a7fe0c20d041a0000fff7ffffffff000d00000fffc00800100fa0c00d001a0fa0fc0dc01b0
  | 0, 4 => 0xff0c20d041a03a03f32fee5dff0c00d001a0000fff2f67ff3a0000000000ffffccdc11b2c00c00d001a0c5fc0cd001a0
  | 0, 5 => 0xc5fc00d001a0c5fc0c800100ffffccff99ffc5fc0cd011a2fa0c00ff01a0ff0c20d041a0fffc08d011a2ff0c30f061e0
  | 0, 6 => 0x3f32fee5dff0c00d081a4fffc00d001a0ffffc0ff01f8fa0000800000ff0c20d041a0c5f00080000000f3cf0f1e1b
  | 0, 7 => 0xfff000fffe00ffffffdc55b2bea8087f76a2ffffeedc55b2ffffff800100fffc0cffffa7acab2a5c54b2c5f000d09800
  | 0, 8 => 0xfffc0cffff0000000023aa4dffffc0fffff8fa0000ff0000fffc0cdc55a2fffc0080010005f03f23fe4fffffffd099a7
  | 0, 9 => 0xff0c00f0e1a0ffff2edc55b2000fff0001ff0000007ffeff0000d123aa4d000fff0001b2ff0c30f041e0c5f3f3d09858
  | 0, 10 => 0xfa0ff3ff01f8ff0ff3f0e1fcffffc0800100fa0c00f001a0ffffcc800100fa0c00f001e0ff0c30f001e0ffffffd099a7
  | 0, 11 => 0xfffb2adc54b205f3ff00fe5f3a00002f6600fff000a3aa4d3a03f37ffeffffffeadc55b2fffc00dc55a0fffc3ff0ffe7
  | 0, 12 => 0xff0c00f0e1a4ff0c30d081a4ffffc0dc55b0fff000ff0000fa0fc0800100fa003fff0007feaf2adc55b2ff0c00f0e1e0
  | 0, 13 => 0xfff000fffeff000fff7fff00feafeadc55b2adfb3f5cfeb7ffffffdcddb7acabfb5c54faffffff8001ffff0c30f0e1a4
  | 0, 14 => 0xffffffdcffb7ff0c00f001e0beabfb7f76faff0ff0dc41b03a03f30000003a03f35098a7c00c33d067a0ffffffffffb2
  | 0, 15 => 0xedff2edc55b2ff0c00f001e00000002f6658ff0c30f3ebedfff000dc5400000fff5c55b2c5fc0cffffffc5ffffd099ff
  | 1, 0 => 0xfff000fffe4d00f3cf0c1412ff0c00d041a0ff0c30d0c1a40003c00f00183a0c0c2f67a705f03f7f00f8fff000ff5400
  | 1, 1 => 0xfff000100fa0ff3f001f8ffffffff01f8fff000dc54b2ffffffff55fafffc0cffffa2fa0c00d001a001501523aa4d
  | 1, 2 => 0xff0c00f081e4fff0008000ffffffcc800100fffc00800100acafff5c55b2ffffffffff00fffc0cdcdda7fffc00800100
  | 1, 3 => 0x3ff3cc2f985f0000000088050000007ffe00ffffffd09900e80f00dc01b0ffffccff01f8fa0c00800100c5ffffd011b2
  | 1, 4 => 0x5ffc000fff8ffffffd001a00003ff7ffeffc5f808d010a2fffc0cff01a0ff0c00f0e1e4ffffffff77fafffc3cd051a2
  | 1, 5 => 0xffff2adc55b2fa0fc080ff07c00c00d001a0ffffccd099a7fff000dcdc00c4ac08d011a2ff0c30f0e1a0fa0fc0ff01a0
  | 1, 6 => 0xc5fc0caf67580003f3000058ffaffadc55b2ffff3edc55b2ffffc0dc01b00000002300480003f323aa5d00f00c0f1e03
  | 1, 7 => 0x3a03c02f0058fffc00ffffa0fa0f00dc01b005f00c00fe07000fff23abff1200d123aa4dfa0c00ff01e0ecaf2adc55b2
  | 1, 8 => 0x7f00f8acabef5c54bbfff00cfffe07beab2a7f76b2fff000ff9800000fff0001a7ffffccfffffffffc3cffffe7
  | 1, 9 => 0x4d523ab4dfffc30800100acab2a5f5ebbfffc3c8001003ff3ff2ffe5fc5fc0cd09900fffc0cf0e1a4fa0fc0ffffff
  | 1, 10 => 0xfffc3ff0e1e4fffffff0e1e4fa0c00d001a0ffffc0ff99f8ffffff80ff07ff0ff3800100fff000af660005f03f7ffeff
  | 1, 11 => 0xfffc0cffffffc5fc3fd099a73a03f32f0058fffc00ffff00fa0c00ff01e0fffc0cffffa0adfb2e5cdcb7ffffff800158
  | 1, 12 => 0xfff000fffef8fffc3cf0e1e4fff000fcf40085f80c5098a7fffc0cff99a7c5ffff8001fffffc3cf0f9e7fffc0cf0f9a7
  | 1, 13 => 0xfff000f0e00005f03f000000acabeb5f56baffffccff01f8beabfb5c54b2ffffff809907fffc30dc55a0fa0b00dc00b0
  | 1, 14 => 0xacab3b5c76b2fa0c30f001e40000005098a7fffc30f0ffe4fffff0800100ff0c30f0ffe70000007ffea7ff0000ffe600
  | 1, 15 => 0xfff000fffea7ff0c30ffe7fcfff00080fe00ffff3adc55b2adfb3f5c54b2bea0007f76000003cf7ffefffa0fc3ff07f8
  | 2, 0 => 0xf3c00f1e1800003f7ffefffffc3cf0f9e700000000fe0700003f000007c5fc0cd0ffa7ff0ff0ffe1fc0003ff00005f
  | 2, 1 => 0xfffc00ffffe0000fff00ffffc5ffff800100beabea7f54faadfb2a5cfeb2c5fc3fd0ffa705f00c0098070003f30000ff
  | 2, 2 => 0xfa0ff38001003ff0002ffe00c5ffffd099a7fa0fffff01ff000fc00001f8ffffff800107edfb2adc54b2bffbff7ffeff
  | 2, 3 => 0xfa0fc0ff0100fff3f3fffe58acfb2f5c5eb3feab2adc54b2c5fc00d099a4000c0c0001a7fffc3c800100fff000ffe000
  | 2, 4 => 0xacab3f5c54b7fa0ff3ff67f8fa0000ff6600fa0c00f0e1e4fff000fffe07ba0bc07f00f8ffffc0ffff0000f3cf001803
  | 2, 5 => 0xffffffaf6758fffc30ffffe4fffc00ffffa40000000000ff0000007ffef8fffc0cffffa40000007ffee4ffffff80011b
  | 2, 6 => 0x5f00000fe00fa0fc0ff67f805ffff00ffffc5fc0cd081a400f3cc0f181bacab2a5cfeb7fff000fffe58fa0c30f061e0
  | 2, 7 => 0xc5fc00d099a4fff000fffe1b05f3ff0ffe1f05f03f2ffe5facab2a7f76faffffffffffa7000fff0001f8fff03ffffe07
  | 2, 8 => 0x3a03f32ffe5fffffffff01003a03ff2f665f000fff0001e4acabea5f54bafff000f0f800fffc0cff99a73a03c02f6658
  | 2, 9 => 0xfa0fc0f001e03a0fff2f67ff05f03f009807ff0ff080010000f3cf0f0018000033006600fff000ff980005f03c00f807
  | 2, 10 => 0xff0c3ff0e1e7c00c008001000003f3000000c00fffd001ff000fff0f1fffff0c33f0e7e4fffffffcf5f6fffc30f0e1e4
  | 2, 11 => 0xff0ff3ffe7fcfffffffffff80003cf00001bc50c00d081a4fff000f0f800c5fc0cd081a4c5fc0cd099a03a00007ffe00
  | 2, 12 => 0xffffffffe1fcff0c30f0e1e4ff0000ffe000ff0ff0f0e1e4ff0c30fffffffffc3cf0e1e400f00f001e03ff0ffff0e1ff
  | 2, 13 => 0xff0c30ffe1e4ffffffff99ffffffffffffe4fffff0fffffcfffffff0f9e7fffffcfff9ff0000000f1e1b0003c30f0618
  | 2, 14 => 0xc00000d00000fa0fc0f001e0fffc30f0f9e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 371 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 371 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 371 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 371 then wireAt i else 0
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
  | 4 => 35
  | 5 => 199
  | 6 => 711
  | 7 => 389
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdf542f7f846954ef23db480ef8481e6eaf5450fe20c39f3db749d8cd9a1e25ad89aa2e2d0eab6f3c083c714b561bd10aa8d0f0d967d2ab390e9fd6f8e1443fb86452f368612bbe681b7523d7ec3af9874f9870e6c6faa485db1ea6752a4024e3ff73ac13e28966b3735275937130a2533fdcbfc32a5ea8229bcdf662752dba226c35ffd224a281e063b73b6
  | 5, 0 => 0x547b260b545ffecf53099e24501139424f3ab35b4f3835874d6c0f054d6935914b34e3514b0446a4482bfab048224a9a467fd04f465682bf45c338c244cb9f2e43ba80904341449642394eb541edad4740fb15f64070a6f2406b41b1403494223f619e103e89f2f73e52fe2b3dccb5ca3dab8f053c06d14137fe30c133fdcbfc30799cc72bcce98a29f33a1f29518d5c28ef625027e76ca1271ee83e26c9cefb2248889d1ff9a4491c2bd0bf1b181c4d1ab01ae81782664d16e2ff4415e8a33b12b863931147afa410d0aecb0fd399190d38bb910af76ef9078a0de806dbd89b06a805760602950c054324fc0353a13101a71fcd01812d1a00eb9543007b553d
  | 5, 1 => 0xa4529488a2b55b7ea2053519a15de1e29f61c2f39d57bc959c611ef49c2bcb7e9aebc4339ab50c319a98ed269a416bba98ee699298c605b49779148b9677216095f2f7f692c881fe925abd9b9180f9b8908e68e08fd12d318f9126458ec5a7e58e0728328cc45e208bbfa9ba8a95ef1187347d158603a39e85919a28843cffa8832880a6807ec2aa800312047f067cca7cf5a86f7bd5541f79866fcb76caa598768c44b375882ae87550031474ca31a27277b72070a007c36fedd0b16fa0552f6f76bba369f99f176867204a65e7fc97659643d26594609563a37662621f54f15b2a0c305b0b7ac8590392bf5881543e55a5a92954c8e882549dc87754975d02
  | 5, 2 => 0xf4ad6966f35bda51f23db480f1855df9f11c0a68ed176a35eac671b8ea851885ea44aa80e99e5e62e8e55af4e8a009e1e8527367e68c7edce30098ede1dae67be1c3051de19cb712e09507dbe0869d53e02e2f8ddfb8d9a0df08638ddd33c846db8ece4adae05659da20f379d91048bad7bade69d6bf1a06d4b7953cd44abd2ad3ab33b3cd3d0379ccc90ee3cc801365c90497e5c822f3a6c75fc258c39b4eccbf998e0bbe3cea26bd3041e4bc57c331baa1c8f6ba4775edb9d087a7b852e4a2b79a4243b750faa2b6733815b6294920b5df1b27b5b3b394b060403bae652c45add1b361abf0ed46aa8d0f0daa28ae4da96b83f3a5ecff4ca5c0a34da525d209
  | 5, 3 => 0xfffd01a2fdec1986fc80546ffbfcb6bbf709bd03f5c33447f59ea295
  | 6, 0 => 0x14b93747145b12dd1415241213b13c8e131293a012fbf56f1182c6e91142323f10ea986710943a76108dfb001050454c0fd7a41c0fb57c4d0db0d3410d0bc5880ca8fa370ca4f57c0c86d19d0c578e490c31198a0b3720ba0b163f130ae66c630a9746080a5a9dcf0a33799409e3ba1b099008e7097f4255097a668a0932f6620924f53909213d8508cb361908683527084975360846175407f0940f0754fb5b071ebcc6071bce13070b6e2706a21a96064d359d063e36ac0573298d0524aa2c0506ace104d61224046aa921037e4845034235440336944e030f320202eade9e02e8500f02cdd66e01812d1a00dc8ce400b0cf8900870fb9006237a80010041b
  | 6, 1 => 0x2e1bcdde2d7f30292d7eac952d019c6e2bcce98a2b1187762addf1cc2abba3112aa184d62a1cd32229f3938229d8170d28edcfc228c08ef9289e41292896304b2884112e27b4808326e0140526d2ccfe269a27222694437e2678c456264c90a82645e26a263343872608ac4425275248249be8b62424837a233b4167231faf7321fbdc2d21d7edd52123caf620d7641620a7df21209abc95202745e31fd503bc1f3e1a121f1711b31edc0a971eace16f1da1811e1d39ac611c970e8c1c4ace631c0b90161bcba7ce1bbefd001b2de5871ac9352a1a78c6941987414b1916943218da739a18c510ff18917f94181b10ba17b900e116d88603165c882415bf2309
  | 6, 2 => 0x433d423d4321b53b430b3ca442ed00d242a7b76542030925419ad8b2417eb9a741623a3240aae2e63fdf8f763f7d44603f53e8783f282b1d3ef14fff3eedc8a83d0d28593ca4f86c3c4fdf293bd217023bb02c833a842e223a7a71b03a22318839f6d3fc389f1170389505f6381475cb37eed58c3779bfcc37698972374262e236e64155366617b5364194093582312935389f9734a173d83471866a346fa32d344b14f13387c5c4336ba6b93342e2e63312c59232f45bef32a786a7323c8efa322057b631f34f6831d6dade3173559f30fa978930c08bd630955b10309181622fbbd81a2f89bd162f7f7b3a2f5852db2f1627a92e3e0f752e2ecac82e2c9efa
  | 6, 3 => 0x5c9ba2565c29e2115c18dcb25be2bd595bb7c6685b4948f05aabee995a785beb59f16d3b5950fc4b594090be58a0de18589b9a1a585b32aa577153eb57498f2856fd7fd356c78b6d55c348e955a8a4e4554f3248546985ed54652d6353fedf8753e2c07c53ddd8b052b0740e52969bf8518ce16f517cc74f50884a3e507c18da505c8ce3503e8e90500ea7164fb41f8c4fa8b48a4f5a6fd74ed4afe64db991244d8440ef4d0678c84ce69ba94c7d48184b34e3514ad4adef4ab096b74a8de427480b2282479a797b46b9a942467a2a0045eb319d459329a74592709744e3171544d9360a4479c38443f1bb5243d56f4943b3b11743a5743a43a1de0c4370f0c0
  | 6, 4 => 0x6ff14a9a6f76bba36f4c16b66f300be06f13ecd56f0cb6a46e89a2ed6e3206276e2d0a4f6d2744a46cc910c86c78282b6b437eae6b3c618c6a4ef8b06a4ef3626a081d1269fdfe6a69904ec96974934769742fbe68cac7ea68155dca67a1484c6785dc5d6748509766c7c69766b441d7665fbe6d65c791b36539ae466519057f64ef0a7e64e921c364c3ec3c644c16fc63e1411163dad59c636a546d62ef45bf6258019b622c5a9961ded86661c65e3560a462ac60956ca76058b16f604f49696042a5de5ff422a35f9b268a5f71edf25f5f3b795f57bc545f1f3ab55f16df6a5e7bae215e2194e45dd275755dcb36bb5dc250ec5dbd09885d1580eb5ce0e9ea
  | 6, 5 => 0x83bd560383a89c88833e1ca18317641382be82ec8257fb39822b0cab81b49dd1819b4b08818707a9817986fa8041186a80383f3b7ff6153b7f7faf457f5fc0887f55c1867f48b3307eb41dca7df49ff47dd1079b7d9e80da7d7f8f387cacf5f97c01d2847bd99d307bb3936c7ba5ac467b1c54007ae670257acc2fde7a7db1137a7ca15a7a2be2bb7a2788177a00ee8279422b20792986907846c68b77a5651f77a34ca376146c5e75f84e0275f11b6075b015aa75985b987590a84d752b753174f651ad74391d8f74059216740114a17318cf6c71e3024d719dff7e718a21267161eee1715db15b70cf885070b75d1f70b4a21a70539c7b701786986ffb678d
  | 6, 6 => 0xa0c6eeada01972329fdc8f379f1bbe409e31fd9a9e2954c09ccb92449c029e899bcfda929ba4cf5f9b8cdc7f9b0322549a9eaecb9a98ed269a5a18ed99d967ab995437aa99234a2d9920f1de985821c997c857df97680ef1971839ac96fdb000945f6d9c935f6e7192f9ae4292c305c392bbc7dd92a80de092890d2d925a1c1091d7069f9181eff09180cfe5912a770190f643ab90113c018fc23b448f92ad8e8f648a5d8f468a9e8f2901ba8c870c7e8c851cd58c83f89b8c6185ee8c50b5c68b6352d28b5be9dd8af19b8f8a58178c89a3748f897d0b8e883db46387257d2686e26002868e67f0863a315385cfbd4d8498e7e784937bae844d31328446c8f8
  | 6, 7 => 0xb4814cd8b464d06fb427713eb42407bfb40a363cb3136853b2d206edb2c44ee3b2b1414cb178830fb148adb3b03b1c5fb02a2632afedb434afbb196aaf2bfdaeae72c321ad8b4869acc13e45acbd7c8baca39ab9ac8cfde5ac614bdbac191658ab8e7ab3ab84c9f8ab5a70beab48556baa9b79a9aa57abf3aa4d43a7a9dbad5ca9a9c8cca8fcb9a5a8f3391ea8ca7341a82f6458a826a19ea7f3bc58a7eb8b52a7a225f7a7240407a70aed3fa6613d8ba63ffba9a6195fa9a5cc4276a56dac4ea559da9aa4a1c594a44bb813a4333b0ba413b9c7a413514aa406231da3fb7575a3906113a38e7dd6a37f1985a2d4afa7a19e3635a19d93a3a1247672a0fdb8f1
  | 6, 8 => 0xccbfc526cc4e1692cc3c097fcc1fea74cc0a1f19cb5b9707cb1afab4ca523962ca285eb4c978dbe5c93ab5fac8a301e3c89ff666c88028c4c83d4dc7c7d9c888c783f4afc74f6e12c6ddbaddc6300f83c55bd304c55adcc7c3ef848ac2613d87c1ba9ae2c1558437c11e285ec0b02316c068c43ec0605f74bfa724e7bfa3b8d5bf5442abbf4f9f72bf04b412bd842e2bbd8092a1bd575833bd4686eebd009a0bbcff0dd8bcf93822bc0e880fbbf2accdbb67b744baefc5b0baabe237b9d087a7b9cf7160b9a1b450b9720104b938cffbb8f3fceeb8b8baf5b811d2e0b7c5596ab7a93e01b749d50ab72db5ffb7012f7eb65e1225b5b5d604b57d0e0db4c4c2d9
  | 6, 9 => 0xe9eb0a87e9d1cc52e92b2b22e90aad35e8fff504e8ce8d80e868b871e822cb8ee76a94b2e765a134e744d3d5e59b5f9be4c3e5d3e3fb0dd6e3e26edde31fef4ae2c313a7e253cb3ae2236101e1e260f1e12dad4ae0b0c46fe03c95e6e03baf3ae00f95c0dfd42396dfbcf95bde1e508cddd372cfdd9e38b0dd8ac6c1dcb029fddbf99c90db0fe5b7da5b3c35d91048bad8ec8c0ad8af2972d848107fd83c1955d7cb933ed7c8ad1bd7666c40d732ea92d6c022f5d5ba5b61d5b0907ad5a65f81d58e9e06d4d98ad4d4b61f53d43a869fd2dec766d2b65212d23889ebd1ddd35fd11f6974d0973915cff94b84ce889795ce554875cd9720e3cd8062c0cccc8a9e
  | 6, 10 => 0xfdd88395fdb6fa3dfd6239b5fd5abb6efccebbc2fc697111fc6939e5fc27dba3fb7093b6fb2a5f25fa51e072fa39429df9c8911ff97779f8f8fd18b4f89ef678f89be637f8838b25f7eebc21f7cc1f30f7af8d38f790dc4df7751f32f760f6a9f6b5bc52f69a08d6f6209995f61649e1f6019973f5ece40cf5dd3d9ff5922468f585ad9ef5607dcdf4236661f41e9333f3e15271f3c53366f35f7f4af35ec6e6f353e2dff33eb27bf3181916f2fbfa0bf2b9d874f27f4f9bf123cb35f09861a3f0666687f0089112efa703a7ef1d7628ef0000a9ee3274feee12c54dec452a34ec1879e4eb6c5ea0eb34d81feb03f5d0ea76742eea44aa80ea4304a0ea26e595
  | 6, 11 => 0xffbc9c1dff66d6c4ff63888bff002797fea365bffe6faf54fe6ba077
  | 7, 0 => 0x283ec7c127ded557264c0bd524f1d90e244dff9123a42b1a2232fccd20bd10b41d0c61251c91f0b51c7f660e1c4478291c1160c61b9b06e319e4b4771983ef5b193ae90618b98c2018572f9f17c2485d1788669517802805170a65fb169873f5167ebc1d16629d12149e7b5a147be17a14445611141f8fdd140ddc3213ec0a3313b478a21295c328122bc8a911f546a61038dfc1100de95a0fb8102d0f88aeee0e43a0310dbed9ef0d95e17e0d359d660c56f7340c11c00d0bacb27f0ae68dfb0ae213d90a6e47250a4a18090a0dfbfc09c8d28f0801277907852a5a06d973590564122f03cabac20396e73d0355f04502f5fddb02a306a200f26ece00e84b5e
  | 7, 1 => 0x54d9f8a6537f76e65318e7e35310cae852b2351452652dd5510cb0e150c1bb7d509f8ca3509cfade4f2308104cfebf194c8d80f44c50a0f34b0d465448e4e5c048be36e948bd6fe8481a343c472d13a346d9577146cd9c5046bd386645d1eda145a5e8304541e84842a809fe425dbedd3ed6aa253eca17bc3da2639c3d084ce73b9517d93a43de8338d4e1af38b8130137b083fa37890e22376a4f6935d7bc1835a9aa79358af98e35895b043582615734d1c21a3471866a335a9b0e333c7658327eb8fa31dfadd331c32ec330fa97892fd10e1f2ee5f83b2df05a092cfda1512c6e01d62c4612372ad2a9b429bc3f2e29667be1292e66d9290f7cbd28f2496d
  | 7, 2 => 0x8518316384fccbd184d2c17584135e9583b31a7d83490ab083199136824f20f680e1781880b18522804dee4d7f129df97dc3c7c37d4e05b97c3a52057b901b097b7c8fb079200ff078e4f5a2780e408477afb277772f6e9576abcfae75a33707740114a171e3fb216db5f55b6dad8e6a6c15eb1f6bf88c416bbf6b7e6bb76e036afb3f026ad5427669904ec96986998d690b0d3968e6a66067e36ec2679e3ab8673423ef6722ad00664a2e4d6640f86d660e5a6c6608c4136540beb763d8096f62ec404962a89ff7628c80ec6271ccbe62615f4b608a602b6013f4555fecffb25eec2d245da0ea7d5ce560465b17602057b2449a560409b255ffc229559741d6
  | 7, 3 => 0xae08364cad70d8e4ac911da0ac272790ac0f0adeaba7945faac32e09a9bb98f1a8fc3611a8aceb64a6bea662a64e8b36a5ef21d7a59a5c9ea4ae5f18a4072725a3dc3944a103dc80a0c5688aa039bc459e9fd4829deb9d439c1846119c0a3ca09bea8a5f9bca85189b5cbbda9b0e75849a7f96a99941b91698a6ec6897b41da8967edfc89668f5c095feb81b956af0e494ea215094dbd1b493494f8992a9353792560f7f9244de83910f431b90dec3a2909436918ed4acb68e82677f8e72c8808e0e71cc8c8fab938c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8ac1d328895dd9a188c8f8608888016887d517c5868b6671861a5c81853493fa85276cea
  | 7, 4 => 0xd2b37aa2d2a90af4d2598addd175aa0ed111535ad0fb95a8d0bc3a17d087d5e7d03a22d3cedaf033ce16f6e3cdef810bcc85cd60cad7f953c9ad816cc98e47ffc972257ac90dcec6c87c4895c82a4e78c75b6fd1c6ecb69bc66c1ee5c388abfec2d474bfc2157f87c18ac36bc11b76cfc08d2267c08ae272c060a091c026c9e4c00c52d3bff74d00bf75efa6bd4fdec7bc00f525bab4727aba11faf3b9653685b8db3bf4b8687b24b772dcf2b72db5ffb6270e0bb5e0fc76b5c668b8b57d0e0db4552c9db40e899fb3eb29e3b3aa32ebb2f74948b2383e46b19e29acb158ad0fb13c8e04b0b62913b0b06ff8b0316723b01efd54af359018aef48215ae745bf7
  | 7, 5 => 0xfe83ae67fcf71076fc327fb3fba0a51cfa7850b9f9392866f911b28ef899af3df75ba0adf72878aaf5fa2ad6f5a51193f46969daf3b2e47ff29bf981f2628577f2218e7ff16ea4dcf07125e4efb5a3deefb3e998ef7f27d4ef53a218ee9658e8ee18b783edf6a642edacebaced6973f8ed5a8c58ed36436aec663512eb406b8feac36ef1ea982129e5f93c5de5d6a3fde45de151e4386609e27e82b9e2760958e1f09bdde1edd638df81d1a5df3cc41ede7c5035ddba2f26ddb2f137dd44ebefdc851221dc5b1b28dae1e332dab6ff36da5e734eda1f7dc7d982c8fbd97c8480d916e5cfd90e7f38d8930a67d80e38fad7c3a15ed6a4388cd6363344d41e6794
  | 7, 6 => 0xffcabaaeff18459fff047dfbfebb539efeaa4057
  | 8, 0 => 0xfe971ab2c68acfd0c43bc065ba47a138b91fed18a7eb8b529437159c8ff96af68f8b65ae8302b3d669904ec969742fbe4e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2028010080000100403028620060200000021008c1aa4018080114304806306080c602004310820100000000000000032040000000142018c4050430184a1882180800853208021882014602003200e200001902010043104008c04004099040000404c82008c1aa8018080105320800006400440000320412000021060900000c8018802080b21860200048c820080a1882180e1114304c04006810240000320c4200
  | 1 => 0xa2a2860980801000388072a8620060301450c13010020a86100c60c1048c05928a1826031830485301000006088041514304c04000000c20118304803010020809100800c83008000080a08402004308420100202861008000003840000a220240314510c13018c182209808000000000400001022001a450c13018c18205180c60c1008c063060908602002110020100218821008010c04880628a41826020043100201
  | 2 => 0x1282090080114314804000b182402004240e2010029884900800c9320804000021820200008122010022864900e1514304c06928a18260309450c13010021282100801484048040082200402004300a20162a2860980c60c1204c0400a6202402004000a20100290861008010c018807028a18260315450c130100182801008010c008804008000c402003050c201001aa80100e2514304c040080004402005010c201
  | 3 => 0x403100800d5200804004202440200018122010000080880800d50488040064908402000180e201001024010080140324804000101440200304062010010205100800d40088040062982402000501220100292861008000a0388040042004402000010810100102091008010900880400a0a1840200304c02010028860900800c121080400a0212402002100e2010001c091008010943080400000042020021080201
  | 4 => 0x2182090080055048804002081c40200254122010021205100800150388040084824402002500620100182071008000a048804000101c40200425082010029260900800c1028804000a814402000180a2010000005080800c502880400a620a4020030509201002024210080109018804006282440200001041010002c8610080084028804004a024402001540a2010018201100800c104880400a41824020000100101
  | 5 => 0x10005100801050488040040024402001040a2010019260900800c1214804006480c402001041220100182829008014442480400808044020030480201002020710080081210804004000c402004500e2010002a09100800c11048040064804402003250c2010010a01100800c9038804008610a402002140e2010020a0110080105038804004000440200430802010021a861008008003880400208044020015402201
  | 6 => 0x82880800004244040000182202000000e101000aa07100800c1204804004080c402005150c2010018a01100800c5430804006281c402002540e2010022a60900800810088040086102402002040e2010028840900800950088040064990400004040a2010020209100800c9028804008490840200514c12010010a05100800c904880400a219240200000121010020a05100800850488040060a024020040406201
  | 7 => 0x32440400001802020000085101000006408080000104404000000c20200000801010000062880800002104040000102202000010d101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7010414130c12110210030c0f010c0e060d0c0b0a0908070605010403020100
  | 4, 1 => 0xf0900
  | 5, 0 => 0x162a16062928272625241d1b23221621201f16161e1d1c1b1a16191618171615
  | 5, 1 => 0x372128231c161736221615011635341b1933160132163116302f2e2d2c2b2623
  | 5, 2 => 0xc10002c01264127160d403f3e291b163d3c213b2721253a2a00391616381632
  | 5, 3 => 0x1628161d171e013747283d2346192845441716281643012535231616172e4217
  | 5, 4 => 0x1625161d231612161b16264e274d174c4b16402c4a16161b4948162c21163101
  | 5, 5 => 0x25291601542121093d12532c2628520107205101171d28011701193d504f1604
  | 5, 6 => 0x23565527161617
  | 6, 0 => 0x176160175f5e43181c5d155c175b5a2a1717591a015816571617171a46352a15
  | 6, 1 => 0x71507035016f6e6d6c17582a1e6b6a3069686722166665175e1764162a63621a
  | 6, 2 => 0x807f7e7a527d7c297b1735164a16177a795e2a2978307776292a7574732e7216
  | 6, 3 => 0x1a7a7c8b2a8187778a89888487818685291e8404671617831816177d8217817a
  | 6, 4 => 0x164d35902e638f81071e5f2a432a66728e821a8d2a845a2e017629168c2e7a1e
  | 6, 5 => 0x74161a168d967272571620501a46765f096e9594582a93879291358460222a81
  | 6, 6 => 0x4617861700969c2a9594359b592d831a7d4d3744355d9a2e1a999816752a9772
  | 6, 7 => 0x8f2a4a84a3a2762a177a787ca12a2aa0105d17171a169f8181949e579d171a68
  | 6, 8 => 0x1f17832a17179aa6a58f162a90161a7f662a7e1f6017521c17a42a87167d8217
  | 6, 9 => 0x171a1e17985aaa6901a91a174d17a81717a72a172a1617746559171a203b1c92
  | 6, 10 => 0x961658ae29648163590183221aad352a2a2e4617635f1643acab7e599a521a1a
  | 6, 11 => 0xb42a175f432f7574a31e825a6d72b3b21ab15850b02aaf2a30062a676e2a2a22
  | 6, 12 => 0x682015724a1f172ab81750182a2a166eb7588f1eb69261221ab577175b2a6317
  | 6, 13 => 0xbe8217901e17162e1a7c82175d1a84176976bd167abc7cbb1a7535ba1765b981
  | 6, 14 => 0x7d7ab0c316c2c12a7a302e812a1e8d2a7a60642a2a1535599281c09a1766bf5e
  | 6, 15 => 0x1cca1ac92a2250c87a591763c7775b9a1a9882a32a69c62a84c56dc42a76172a
  | 6, 16 => 0x8780861696cb84672968172a6129151783811522962a7e7a1858617d842ac492
  | 6, 17 => 0x667e165ec42a322a962a2a72cecd1a8d524d2a691acc84171c57011a169a1a17
  | 6, 18 => 0x5d77291ad28288176957179e741a0c2a465fd17c179594d065cf201f601e174d
  | 6, 19 => 0xd36d6517699e8467b081163081172a2964657d2a201c2a161c2a1f177a2a1716
  | 6, 20 => 0x521a67d872721a87d716168d154a6682155278d65a5b63d5d41aa361871a3586
  | 6, 21 => 0x95351794772aa3636883da161c602ab0922e4d2a011a1c157f2a18967e17d916
  | 6, 22 => 0x2a5bdb22171c8f
  | 7, 0 => 0xdde51761e416e38fc459e215e12ae0dc2adedf592a61c4616c59dedd2a59dc8f
  | 7, 1 => 0xdd2a59e5df2a178fe32a352a8fc4171759c4e217e717dd6cdcdc2a2e1ce6c42a
  | 7, 2 => 0x17e12ae2e9e6611729dd6cdf2a8fdd17e2e87b2ae2e517e4c47b17e2dd17e12a
  | 7, 3 => 0xdce71735ea17298fe11780c4e81c2ee9c4e616ddc48fc4178f1517e2ddc4c4e5
  | 7, 4 => 0xe0dc2adc35592a1ce7612a17dc8f1717596161ea1e7bdc1717e27be85917e716
  | 7, 5 => 0x16dce5e515612edc172a175917dddc17dc17ea17e8e2618017612959dd1717e4
  | 7, 6 => 0x61c459e4e3dcdd1c176117e0c4e5dd1659596115dc2a351c61dedd59168fc459
  | 7, 7 => 0xdedd7b291717dd17e5c417e58f2addea2a6180e5e2c4e217616c7b2ae637df59
  | 7, 8 => 0xe32ae1dde0dfc417e5e21761e817e9c41729dedd5961178f8f178fdcdce517e2
  | 7, 9 => 0xc417dd358f1761177b17e9e6598fdc352ec4c48fe86cdde2c48f2ee5e42a17c4
  | 7, 10 => 0x2ee12adf1761ea176117598017591c611717dc8f17178f162a59dd2a1715dce5
  | 7, 11 => 0xe32ae317e0e9e6172ae28f618fea2adedd59802a8f1716dc59c4e5151717e7dc
  | 7, 12 => 0xdc29e42add
  | 8, 0 => 0x17172a2a2a2a2a172a2a2a2a2a172a2a172a2a2a2a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 96 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_464 : ∀ i, 464 ≤ i → i < 475 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 464 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 475 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464)))))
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
private theorem z6_976 : ∀ i, 976 ≤ i → i < 987 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 976 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 987 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592))) (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)))) (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))) (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 443 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 443 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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

def target (x : Fin 6 → Bool) : Bool := (17351511743913767935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125891__k10_aux

theorem PEqualNP.Outside.V_meta_125891__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17351511743913767935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17351511743913767935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125891__k10_aux.upper, PEqualNP.Outside.V_meta_125891__k10_aux.lower⟩
