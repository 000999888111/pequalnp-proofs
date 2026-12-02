import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126403__k10_aux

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

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1100dd00550055001100dd00550055001100dd00550055001100dd0055005500
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33f0ff00fff0ff0033f0ff00fff0ff0033f0ff00fff0ff0033f0ff00fff0ff00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x11d0dd005550550011d0dd005550550011d0dd005550550011d0dd0055505500
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (9, 8), (11, 10), (11, 43), (16, 24), (18, 26), (25, 24), (27, 26), (58, 26), (32, 40), (34, 42), (35, 43), (41, 40), (41, 43), (58, 42), (59, 43), (48, 56), (57, 56), (58, 56)]
def r1sG : List Nat := [0, 2, 9, 11, 11, 16, 18, 25, 27, 58, 32, 34, 35, 41, 41, 58, 59, 48, 57, 58]
def r2sG : List Nat := [8, 10, 8, 10, 43, 24, 26, 24, 26, 26, 40, 42, 43, 40, 43, 42, 43, 56, 56, 56]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [65125579491336]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 11
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf260aa50be2578ffaa77fe4780705fa86af3e39b30c076422c8982d01a0cd31e19c65e1317e83a1e02176ac3
  | 5, 0 => 0xe4fac21bcf7e460eaa77fe479545ce889113e54381e50c077e50c0867c729c915bafac8c56eb0cc30f0260ba
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0e0a0a0a0af0f000000000000f0000000f000000c0c0c0c00000000f0f00000f0f0000f000f000f000f00c000c0000000000a0a0a0a0a0a0a0a
  | 0, 1 => 0xf0f0f0f00000000c0c0c0c0c0c0c0ca000a000a000a0030303030f0f0f0f0000f0f00000f0f505050505050505c0c00000000000000f000f000f000f
  | 0, 2 => 0xf000f0000000000303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1888d41880c41888041100b41888a4111204190084188e44308804114804188204
  | 5, 0, 0 => 0x3c4e02d5e31394a018880418a2e02bc6e0215e31100af309c05788ae02bc620415e3139aaf189c05
  | 6, 0, 0 => 0xf189c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdfb9cf8200d838099a00f83e0de39c982005719c
  | 0, 1 => 0xffe0099b5a5619c665ff07c1fa8e639820021c63
  | 0, 2 => 0xde200664a5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1d810e0000e03e01d810e03e0fffff1d81015010
  | 0, 1 => 0xffc101db5a15010e27ef1fc1feafef0000000000
  | 0, 2 => 0xffc10e24a5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (4, 12), (4, 20), (6, 14), (6, 22), (16, 20), (16, 24), (18, 22), (18, 26), (58, 26), (62, 30), (32, 40), (34, 42), (36, 44), (36, 52), (38, 46), (38, 54), (58, 42), (62, 46), (48, 52), (48, 56), (50, 54), (62, 54), (58, 56), (62, 60)]
def r1sG : List Nat := [0, 2, 4, 4, 6, 6, 16, 16, 18, 18, 58, 62, 32, 34, 36, 36, 38, 38, 58, 62, 48, 48, 50, 62, 58, 62]
def r2sG : List Nat := [8, 10, 12, 20, 14, 22, 20, 24, 22, 26, 26, 30, 40, 42, 44, 52, 46, 54, 42, 46, 52, 56, 54, 54, 56, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [68437049608200]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7534405f1cf70156
  | 4, 0 => 0xf3c45b84e2475481d25e1af6d06cda2dc56bfb639901265464d683f15731fd6a48a463a023394ee0012aba31
  | 5, 0 => 0xd8a06880a92b75249e7b792b85d3f3cd5731fd6a516275354e683ff43460b32e1a3d9d910c99170a033d0547
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa00015555555400000002222000022220000505000005050000088880000000000015540000155400002a802a802a802a804444444400000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a44444445555555562222222222222220000555500005555aaa0aaa0aaa0aaa001540154015401568282828282828284400440000000000
  | 0, 2 => 0x888888888888888d500550000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x241988203
  | 4, 0, 0 => 0x3840f43852e43082d40a40c43852343ac2043a40a4385204385284384804304854
  | 5, 0, 0 => 0x18e12354c70b5ea63853153052d6280e14810c70a4aa63ac2d5386096a98e96a94c70a5aa70a5a05
  | 6, 0, 0 => 0x63852d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff03f03fffc00f303c02880800f3030038c0c00e303003cf2c00
  | 0, 1 => 0x5d0df0c30d3fff3cbcc803f03fe3f30f073f3ffa2f20f38c0c00
  | 0, 2 => 0xc343378c0c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfca3fa3fff0003083c82d289683080003f28fe8cb5fa5ccf2000
  | 0, 1 => 0x490da0f30dfff33cbcc80d7017ffffffcd28168b6f25f00d2000
  | 0, 2 => 0xcc343372d7000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 8), (2, 10), (4, 12), (4, 20), (6, 14), (6, 22), (9, 8), (11, 10), (11, 43), (13, 12), (15, 14), (15, 47), (16, 20), (16, 24), (18, 22), (18, 26), (21, 20), (23, 22), (23, 55), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (32, 40), (34, 42), (35, 43), (36, 44), (36, 52), (38, 46), (38, 54), (39, 47), (39, 55), (41, 40), (41, 43), (58, 42), (59, 43), (45, 44), (45, 47), (62, 46), (63, 47), (48, 52), (48, 56), (50, 54), (51, 55), (53, 52), (53, 55), (62, 54), (63, 55), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [0, 2, 4, 4, 6, 6, 9, 11, 11, 13, 15, 15, 16, 16, 18, 18, 21, 23, 23, 25, 27, 58, 29, 31, 62, 32, 34, 35, 36, 36, 38, 38, 39, 39, 41, 41, 58, 59, 45, 45, 62, 63, 48, 48, 50, 51, 53, 53, 62, 63, 57, 58, 61, 62]
def r2sG : List Nat := [8, 10, 12, 20, 14, 22, 8, 10, 43, 12, 14, 47, 20, 24, 22, 26, 20, 22, 55, 24, 26, 26, 28, 30, 30, 40, 42, 43, 44, 52, 46, 54, 47, 55, 40, 43, 42, 43, 44, 47, 46, 47, 52, 56, 54, 55, 52, 55, 54, 55, 56, 56, 60, 60]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [69540872980488]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 99
  | 5 => 678
  | 6 => 1010
  | 7 => 404
  | 8 => 28
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa20b69a99eaefd239e747f2494e597968f19105c8c37ccf188373c41882faff38815927e880f635e87394002848ebc2283c6ac0381bc3c2e8107f2bd8102a8f57fed6aa87ca10624777601157575fbab71211bea6cb8b8e66a54b3ee6568099262063c8c602c3169601d67965f007fcc5e7fd4bc5be18781567deba05638caca5484ef09540443f9534df19a4f7bb9334db8f78949f628d845788bbb433d66c6433bc0a43fb028893bd0187f39a13aa03598a12932a246822c59a7ae29a3178c29469e7b29017da528c5f36b2880d2951abb133817ff1638166e65ca0a2a94da0a152fc50a0f3f7407462af80737785205595c05048ee569007eb64000753668
  | 4, 1 => 0xffb1d1d9ff460bb4fecb1478fd514317fcf2ec54fcca9a35fa72cb7af5364116f12c9ba2ef16b195ec1c70beeb9a14f0e9be1705e8c81783e6b9728be49b20d2e08a3f11dfd0abd8db6f0907db2aad94d7ccd955d42e6075cfc361decfc1b3c2c9f7f088c9b2cfb2bdccb231bcf32153b95cd044b917af6eb64b2f0cb384c7a4b2779090a42b5f69a28c14b9
  | 5, 0 => 0x1aec55ce19659b9518f0997518bb304e18a606f7187aba1d18695a4e183599471817e3af16ca4d1d16a9d60816a67591160e2fc91609d88a15b324e4158dbd2515850f0715670d62155aafa31442c41a143ea25412e962ca12decb8d12939bc511eb6ef41180dd7311762cf8114fd098112e6b1e11229888105ed46b10274df10fc3eb9c0dedc98b0ded54920d213aee0cdc950e0cb69e620c844cce0c269d6a0c215df00b3e22b4094b124708b4e99408a43cc4082ad21e0810af8b07a35104072da352062fcd3c04a50c20045d719a045d2b5e03ce2b590371c3cf03507d42033ed4eb02bf1a860208b206011431990104087e00a0b8300082896a00786d83
  | 5, 1 => 0x2ff66f702fc9387d2fb599612f9b7bec2f954ccc2ee8fce72eda60d12eae129a2ea7b1e92ea280552e8ecdd02e6609bd2e2b3c6b2e1261992e03a9482d8849172d1b071b2b7b5d1e2b4c95712addafe82a2f377c29e9509f2942259c2918bfc728889263285a985e27d1f1a4274ed5f526d8f9c42655060225e95ca5251876a824c07f34246d6c242426ef9223bf7b1c23520fe522d2df6222c2611422be82ac227961d6222bdc642178abbb2159454b2159134e2122065420fa5e1d20d8683e20c4a605207866a82063c6b0202eb5a7202215df1fd9a93e1fa5f9761f4e063d1d8678631d5223d01cb707bd1c3f60b81c0a2ea01b4e8b511b3157fb1b05e644
  | 5, 2 => 0x43a8f692439f56d14383abbd436d52a4433d66c642e890dc4264fed74229e6f541642cfc41616e33411a8a8d4087876e4014f54e3fb5d96e3fad3b3b3e2041813e1b23fa3df5402f3de4b36f3dc7be453d9c1a5f3d6abba83d61b2f63cfe9f5c3cb68fd13be9ae8d3a8fa5503a170caf398cdd2b394aa364390a5e9338f1ca87389f0548388dbacf387805da385085e7377d550c377c4b0137796a7d372b393736bde491369ef9ca3677d68135f1bb9b35bbbd62357f233e35338a0234e4a13134de67e733f957c733d8fe0433bdb65f33a61b543351f03a33334d3633201bfa32dec13332c5b6d0328095fa323c2dd7316e1dca311fa1ec3064ed68303b9046
  | 5, 3 => 0x57f182ff57ce59075708d5a45702e553560b5b3455edbaa55595ddde55938a8f556d880a5527c46a5518908454e387a3549897215484ef09540d6447540443f9533b09de524d01e45222c9c951828b485178e97f5137764750bb5443507d347f506829fb4f9ddb894f6ab58f4f5ce5f74e99f84a4e9060734e7814ca4e349b6e4dfcd33a4d9415644d68e71a4d3725ea4ca577b84c4f33bf4c3a5a374c39b1934c0afabe4bd15be44bce642b4ba9d3944b2d02734adec0904a44e8f64a1ddf7649e3780f499cf7a748980e344877f32d47e5390b47c3067d479c7afa47683e4745fa689245ed938545a590d84555412244aea2a4444a255a43c1ef5b43b90aab
  | 5, 4 => 0x752fcced745c2bb273f08255727491d47198b555716f79af70f4577870b879af705de532702b6ada700305e26ff77fad6fecf3326f335ff96f307ec76f12998f6ed302e86e6944d56e58e6996db9f3be6dad1f266c99dd8b6c942a3b6c86a7e16b8321686b1839ba6ad1bd286a94719c697a694c68ae0ce4687f98216832b63e670cecbb66d9833d65f57197659c40b664f2bc1764674b07644f95786415557963dd55d663ba4a9463620ba95fea7ac25fe918cd5f8e3cd35dd1187a5d9663fd5d5143275d3963125ca367d45c5df27a5c3ddd315bf4ef3b5bdb7ef85b81143b5b79e0d45ad69c105acf501f5972c281593487ff589a88c5588cc0b3587863fd
  | 5, 5 => 0x8eecb9398ee6ff638ed127688eaafb138e7feb2c8e7ce5d68e546a168ca3ce688c3757a78a63d84189c35237897b475b88d4b48b88c3be5e88c33bc887da07b786a1b9788694e07f8630f489862e853d860da0ad860a470685d9948d8522f47484fb39be841eef0682e58d97828c4708828431308206c0b781c4dc0f81bc3c2e8170485c8058ebe97f52c2c37f4bb4d57dbcbf117d49c7607d20558b7c95f3807c8685b47c6349117c00b8e87c00a5e37bb449e37ba4d7067b78d2ea7b22b7a87b0aaa377ae416647aa944677a8e9f927a6883f57a13f042790e7ab877494b4c76e9c6f476e36643768fb813766066f77646498275c3fd717549693075399b66
  | 5, 6 => 0xa7cec0bca737bb47a6cbf522a6954858a64a1efda4d72c85a497a68aa48dd7b9a4526072a413a80ba371917fa34a77eda3494cb9a32c70a9a2fc52d8a27246eaa259a59aa2391ffca224ae6aa1b57ea8a14931a0a0b093489ed748829ec279f39e67ee359d90e71b9d7ad46b9c6f5f129c49e6b49c1855a09c03f8ea9ac8dadd9aac9d689a73c4a39a5fd1379a45b3c299d689c999ba316a99b7a5c09948e403991f1f7c98f3cd9c98b2851096cc14cd964d2e6f95b13e6c957a7c3e95588e9994ce8a6194b3658d944662209386b8c29350454e9332ca3991c0305b911faa5190893170904e00f190310ca5902f6683901d6b4b8ff7bee78fed013c8f5492a4
  | 5, 7 => 0xbc217704bc10b9a5bba4f380bb9f2af3bb14c8e8bac88ec7bab13783ba47e3b7b9ac5ec5b960b4a0b8f09503b8ea57d0b83eba3cb7e386b6b7cba6a1b7a5ac5eb6cd1d0db5ea569bb50e8d7bb453a903b4018c56b35ef4dcb341708db3317577b2da36dcb2d2deb3b2779090b26f57bdb25f158eb1fd75e6b1e47b86b19b1933b177c1bcb16f4517b15eb857b0f3673cb0c5afc0b0c3992caff35771afd0672daf4a1d67af34efc8aedf6f27addf0e66ad7d3923ace81a3dacdf4573accad61daca3a845ac9d4794ac5dce02ac518c4aac14ced7ac0bcefeac0b2d0eab7ddec2aa65182aa9810684a92f7e98a911d6c2a8c1ac9ea85ea619a85bebb2a7fed1d9
  | 5, 8 => 0xd79df4e4d722b3bdd6dbda3bd6dbaacdd5d9f5c9d5cd4495d57e29fbd52355d2d509385dd503093dd40b9c97d3e1029fd33b24e6d32a1a24d2e1ea86d27f49bed1dfff03d0ba51e2d03f05c3d0111d57cf9e7fb9cf4afe20ceafe20dce878dacce3933f8cdf64ed4cce55d57ccb5cd74cc85f61ecc61594ccb38d543caeb1b5fca0fa408c9f7f088c9b2cfb2c994ac03c8bf9423c74a45adc6a7f6abc600d023c5b4e8e8c51bfd48c4f6f593c324f4e2c2ab867ec27d8097c26b61a9c20a655bc1dfc46ec1bfec20c14a2f12c0d677c6c0bd4480bf84ffa6befaf77cbe7d1d19be151a8fbdf44f38bdf418e2bdd4cc42bd85a020bd52b551bcd20a41bc3b9479
  | 5, 9 => 0xf02f3d32f028dc81efe792c1efab9bd8ef0973afedea027aede288ddedbabc1ced8df52aed76c2b8ed50ef46ed36d1d1eb682503eac35034eac1aa12ea8a0276ea74d456e8e3ed92e8d20ccce8cc8467e8c3d849e8a7719ee7ffdbece790ac2ae78f377de7834a77e75c9728e731397fe6bd526de623e848e5b548fee537c099e529880ce49b20d2e44dc5e6e37d0acae366f81ae35601ede3428a0fe2d87819e2af78fde26ab8c5e26a5827e22d262ae1f38322e1c24577e0d1fae9e0ad879bdf28fc4bdeb0a5b3de88e2c9de814875ddbf6cf4dd48f903dd1e8a97dc0cb63bdbe22aefdac8fa5dda972b08d9cacbf4d9c0cef6d92b72d0d8337341d7ee526b
  | 5, 10 => 0xffb1d1d9fea5eb9afdce71eafdca3634fdbeb438fd46f90dfc997b85fb822fa0fb2ed188faac59ecfaab0c17fa202c0bf9f2042ff92f1b96f92dcbf3f8e9fac0f8e89f04f87b921ef83ff678f71a6cb4f7125989f7041063f701a2a1f6bca73ef5bac9abf5853db5f58037d2f53ee0f7f5364116f523ce97f4ea4d44f4d31ad2f4ade15ef43a4faff3d526b8f2d6a38bf1590c44f0b7d883
  | 6, 0 => 0xa403c9e0a3edfed0a1e39b10a112a1309d2c3a109c73357098a0e81097f42550962d24b09620eff09230a81090ca4c608c0717608b2fe61086bb74007bcbd670745edbd0740f9780740f164074099ab06de02a206d8abc106a5dad8068b2e4406697bff0644bf33061ec7a905f3a13e05a617bc05a60b08058bb6e50576a0bc0573298d0558271f054c2a1f0532601b05127dcf04f2c66004b04224044d8ec2039fbae7039208d60371c3cf0330b3530321e5720306fda90261044b022ed1c20207ae4701766d81016b26070142d29e0125383d011b5cc60102a8bd00f8abef00f495ed00deecc100d07ad500cc52f700a0b27c0091daa4007eb3880035ca15
  | 6, 1 => 0x16cb6dcc16b79c5416a6759116711bec166d087c162179a015e9c52315b324e41561ff3b154852a814f1a68014972ac214498cb9143deb8c13bc3f47138174a713492dac133cbb75131b9fca12c1b7ca12b7be2112b435d81279b51d11e1f31d1182c6e911755fbb112d0e5110fafe6d10ef39b010dcc76910be6719108dfb00108d2ef010886d1610737b161031dc190fc3eb9c0fbcb5210f856abc0f4f8fa90f3c20c30f323d150efb57510ee5c09a0ed4dee30ea83cc00e3592780e291c9b0dedc98b0dc576640d8687440d5babb30cf2a6ea0ce919930cc81e7a0caea4b60c815f800c5be1980b8161930b3452190accc1e50aa6be960a69a9b20a5bbb06
  | 6, 2 => 0x21ecb4c921e938f621dc168d21d8bcf021d6d2582159134e212acd6b20d47d1920d3d93220621f25200c227c20067cd61fbbaa661f9210cd1f7df05c1f76c01b1f72ef9d1f4a28031f1fb9041e6c474a1e0b9a8c1dff6e551df9ef811de01bef1dd816c61ceeaed11ccf529e1cb356241c97840d1c6ab5321c3ed9d41bb968751b4bbe1f1b30be7f1ada309c1aa585c61a5cf2ff1a3d0b5f1a16c32619799bfd1960c388192358041916943218daa2e418a2887018917f9418785cda186d774618636389184b91ca1838f4ae180126b817ec1e1117b2e4d517b1544817951258178c615c1788ef501783d36c174a85a71746a36f173fcca6170095b516eb9667
  | 6, 3 => 0x3123b9bd30d6f4ba30b17a1b3070b0a93040cf6a30362fee2fe8570e2fb9fad02fb599612f9b7bec2f89bd162f37a4402f192fdb2e8ecdd02e70df342dddf23f2d7eac952ca23b6b2c9019c32c81232c2c6b85002c6261182bf0eb492baf0e1b2b4606da2b2f56602ae868082a6a88422a0d8757298caa25298c1c582942259c293216bf28b9c5e428afa33d28889263285bacb2285367de284e05192825e62927c5751827bca03c2776743126f682bf26aab89b2656b60f262f9faf26135ace25e95ca525999f73256ead0a2556479b246f06e0246d6c242426ef92239a2f8623868f5122e9080922e4e37422a816392271cfda226a02232214890021f604ad
  | 6, 4 => 0x3c2d8a3e3bcc4b8e3b8fd7923b8623143b7aa2a33b3a508c3b39d37b3aefc9ab3aba712f3a9f694e3a8e18033a7feac33a6b113b3a4ffc3c39ff1b2f39edb632396e01d039684e80395f96ae395acc263952b44c38cc09753831e95c38132deb37ec5dff37a08911377da855376895e1374897ec372dec0836fcb3ef369ef9ca3672a2a7365be24335f3bd81359b177d35823129356e6b02353a4a593508e3263506da8334eea3f034dfa18034bd92e334337f78341e4a8933e1110033bdb65f33b0f84c338dc01b3385f826336922ac32dfd22e32a8eedd328bae7a325fad01323613c13224325832130d4031f0f7d531a73571317940ed316e1dca316c6b9a
  | 6, 5 => 0x49a6da61491c785648d4ca284878fb4b483044d5481af5714816c9fe4815f08247f6dbed47a37985479f6383477d68ac4762397846f8474e46e8148746e0545d46a91b01465d31f045f7656045d63c9845701e22454f11c44516d089441e71a943d0296143cfd02243bdeb3943b90aab43b78a884389e258431884a1429821b6427ed3a24273ddb1423cb56b4229e6f5421d8d75420dbfab4203f13241f959c141dc42dd41c7695541a1873d4197cdb1415b734940ee336a40e28a1e40d19f574077072b405380cd3fea39b03fa40da53f4b285f3efb16aa3ebf5c103e9101993e7ec94b3e6cd99a3e0a297c3d75f3c43d50159b3d3209773ccba3f23cc11777
  | 6, 6 => 0x57f05d1757aab698578794ff578562665737fc8656d006d556ca67325697767c562582fc55a8d8d05597e2a35597600d556d880a554bf21e550617db5504556a54f9d623547db4535457b0ed5426289b5391b86c5305b0605302a98252adb8d252968634524758075241f281522ac00f51dd5c7f51cf5e0351c5c2db50eb0a3450c083ea50383ce050042a014f3d3c814f3964e04f2ec0a04ec6e29e4ec2c41c4e9060734e112ff04e07d7784e05731b4dfcd33a4df7ae5d4df6cd324dc8b0f14d86e26f4d4444104ca577b84c9e5ede4c6118ec4c4ad1124bd5d5044b976b174b3060ba4b2d2a544b17f9cc4ad0615b4a19000849c0aa8849b1cb3f49aa97d8
  | 6, 7 => 0x68a4a409689eda766824fdda681ddbe96725c47366ecb4b866b45baf66aaae0e667d161b6659417465c7f1e1650b898e64f83f6464ef0a7e64dc587464d3112c6452eb0d6412729763e0f03863dd55d663d51d0362d8cb5d628dc57b628562b16215c32d61d1e15e61a2aea6605add0760297d0c5fc96c595fc4a3aa5f7566e65e7f55035e7483525e6a7b7b5e5c21de5e46b5315e04075e5da62f275d915def5d03b9ec5ccbe32c5cc125815cb7917b5c5df27a5c3855f35bfdc2d55bef18b95bbb23a85b79e0d45b78285e5b45a6f85b27966f5b0ab1125af5168c5a8a783159f327c159e1e4e459cf20b15977f2ad59245b2e58814a3c582e775e581db4c9
  | 6, 8 => 0x79f9780b79bc3e827998894b794bbfde7931f2477928b1497891b1e477b4cbb177494b4c771b7e3f76eb9d0076bb8fd376078b5a7603a2dd75985b987560b2f175300ff774a2e50174867f45740bdf8c73b91fc173a019677336f0ed732bf0c273241c62723ff342721ea4eb720c1c8771c7d0b2715db15b715da1147150c563714ed3937138b920712684b770f57a3e70e7cc507045b5c4701e9c32700ad3156fecf3326fb2288b6f6d07b56f31bd816f2dc9df6f0d44416ef8d2af6e89a2ed6e79b7086df032966dee03fc6db84be46db1357f6d54f5796c3f8a176c2f4ef96aa885416a880e476a74f17b6a4ef8b06a2e735369b5638d6914cfb968bf5696
  | 6, 9 => 0x88620e1087e8ed2d87dfc1ff879cb30c877fa42c87555ff486acf24a86ab52a18680830a862eae4f860da0ad85de10cf849fcae6848a74c88480c3ef847e797f8479c85783d8d95383cb685e837590b282e41c9182be7ae082771924825b8c1e8208b7c081e31da681ae6612819b4b08814f2487812906028103242c80d7a98580d5b09b8099c133805b184580463ebd800599bc7fda48b17fb95caf7f743bd97f4bb4d57f437c027f0a86f57ed19a2b7eafeec97e80eb2c7e6b005c7dc78b817d33fe487d1d703d7d0413697ced81b67ced13987cbcde5c7ca48b727c9a35ae7c894c787c1e41ac7bceeb037ba061757b8a6f167b113dd27a8848dc7a05332c
  | 6, 10 => 0x9a3c86029942d99e99357d9199349fce992e001698d7870b98c75aa798c20a0a97b1bd88977621a4972b5b0296e3c84d96cc14cd95ce1225959da87994ea77d094dcaa48941e69f293ec5d7293b63be6934c3598931ffe5e92890d2d920a199591fe871b91f0218d917b2ef1917a56a59092fcb090310ca5902d5b0c8f8cf8c18f875d3c8f658bee8eb3e8b38e9410658e433bdb8d3b326c8ce6acb38cbec0d68ca0e11a8c8448838c833b648c2fb4d08bb2f9968ae93ed48ac8737d8abb64248aa8f0878a7a9db88a59c4658a39b5fb8a34afee8a26d99689f99f2b89f2d53c89f2453b89694858896611f28929a13888d4b48b888a4536887c2b8588734f38
  | 6, 11 => 0xab94a992ab84c9f8ab556cbaab52f45cab28cf69aa939139a89a1b07a890f89aa889f1eca85ea619a7a441aea781b203a76b4f4da737bb47a6e32794a6d7c214a6cbf522a69cbe3ea6768364a5a499dba56c09dca55d764ba5079786a4ce7a8ea4374f60a42a7979a3f6d802a3de8bf0a3afcf12a3625f11a2e16084a2dee76ea2a168daa2281782a221b6d1a21fdeafa1de28c2a1d72d82a1600f88a1319188a11cda7da1024dffa0a76897a02eafbd9fc2b68d9f536e039efdaaf79e6683d99e2dbe589e271abd9e011e319d7ab9039d70da5e9d132a089cbc2a849cb275489c7f14889c72a3fe9c33cacc9bdf16c59b8406529b5bb1f19af079199aa8ebcf
  | 6, 12 => 0xbd1f10b9bcf6abc1bcd754cbbcbbb706bcb5c208bcaf6157bbf4d41bbbc6a8c7bb8ff885bb0ef9f8bab6ad22baaf657aba62196fb946383cb9071e44b906c6e1b8cf97cab828a78cb8003918b7d170e9b75e26bbb749d50ab748f89bb5ce851fb5b811d7b5a63111b5a0a8acb57b95e3b57afcb1b57a9931b5733e00b4d40031b464d06fb45c8f06b4576ebcb454cfaeb430bb6db4055dc4b4018c56b3f122f3b3a3d2d4b39176b2b2a179deb2896d43b23f27e3b1fdac51b19528e2b1707312b16f4517b15b998ab121ea2bb03b1c5fb02a2632afedb434afac9c5eae9a8418ae7a07f8ada61f2ead81abe0ad75e7d7ad27e3b1acd99b96ac86d0f3ac10d15d
  | 6, 13 => 0xd3ca8f6fd2919a78d2355385d1eedf9dd1adc1ced134c7c5d1106dbad056097bd045e814d024a187cfd1fae1ceafe20dcd4c91c8cd32d22ccc9e6016cb7a0fdfcb0fec2dcb0b3919ca20f594c9aabb83c9519f0ac92a93d6c8f9b161c8bf4a13c896cc9fc881f317c880478bc85246a6c84a8f73c815fd0bc80f9b4ec80c58dcc802f5cdc7bfce93c7824571c7807e31c77f305cc6f45050c6d99631c6b93702c647d954c6033fdbc52bb8c2c4b27879c447a71cc3ee90f9c3aee0ffc2f89dbfc2a19238c24af241c23f0a86c20a655bc2008871c1f7f2dcc1c565cdc170d21ac0b000c2bfaac7d0bf84ffa6be8c5b34be6cb3b6be684479be3bf042bd5ed979
  | 6, 14 => 0xec51406beb25403feb0d46f0eac35034eaa527b1ea848cfaea5a9ca8e8e661aee8de52e5e854bc93e8057c40e7da0a89e7ae4b3fe6dd7b81e5a19da1e58f5493e57a2b3ce55ed9aae4ec07f4e48488cae458c67ce3dc4bb3e3b0eed6e37d0acae366f81ae35d42dee2de9862e2874929e261e16ae2586b32e2360009e22ed3e8e1cab2aee13a07ffe127240ee1204fb3e112c699dfafdee5df6952c0dee76adddeb61762de5b8a15de3480bcdd8e82ecdd32f8b0dc2811ccdbe05f18db2c04c2dac1edd0d9a8cf76d97a66f1d96a2915d8fac1afd8f58235d7565c73d74f21ebd719f0d9d6d828a2d69b579cd667e130d63092f0d61f368cd4fef663d3d21400
  | 6, 15 => 0xff99db15fe3bd468fe2c1ca4fe03d50efdf3c631fdd00e43fdcfde5cfdb2aab8fd0fb48bfd03f230fcc40d0cfc9d5cc2fc89bda6fc3dc346fb8236dffb562a33fad792e2fa5c6d5cf9a484b0f967a173f95b9e27f8fed2edf7f87e67f78373aef6d63872f6981e4af61649e1f55cb6a8f53ee0f7f5364116f52ebca3f43ebc84f40df88cf3d51d2df3c043a5f1b88d83f1a27ad3f18dea47f1419069f03e1dccefa703a7ef185449ef00198def0000a9eeab85daee4cd000ee2d6990ede288ddecf91ba1ec887fa0
  | 7, 0 => 0x1c02e4e51b9b06e31b96e8611b7dd38d1ae554351a9cd5361a2efa0819728323196939d219570811191e9ec318bc18ae186b8f5c17b1544817a485a016ed244d168319a4167ebc1d1658ec56161ad83314c25be7147387c8141a2b17140ddc3213b478a2131d3b54108d2ef00f52f7e70efe0b3a0ecd7e060e62c7b30de1f81f0db6ae630d31a8270b8bbf6b0b8161930a4a180909d69a71093db68008165c68080127790766625a07540f0806d33f740626d89105b64b5605a02dba0499b2c10474ad560451cc9a0402104d03be3f610346c6ec0306fda902c7e1c602b51b88026f3bc201dd076b01c0cf2f00f8abef00f26ece00851c91003d46f1002f4827
  | 7, 1 => 0x3d4b1aee3cc117773c394efb3c2d8a3e3c05e1c63bcc4b8e3b8c25f93ac228413a9cdd1a3a2919be3913ae5c386dc675375c328c368987d23672a2a73661bf2535db23933578c84e34f9221f34bd92e333ac494933513a6031dfadd331c32ec3315f0dca30b17a1b30a941483070b0a93015b40f2ee9e7722dadaeb82d6782ad2cfda1512c9d909e2c81232c2b5379482ad82ba32942259c293216bf28a5bcb42862de56284e051927c93ad126c74c0626b609292564f23a2563fe1925029ba324f1d90e24c4815c23bebf212214890021f40ce021da3c20212bd5321eb180c41e08fcca1de01bef1dbf2e791db36f6a1d7d6fd81d0c61251cdca4e31c1160c6
  | 7, 2 => 0x5d6720f55d017f515cb7917b5b1760205a5780695a0f56b15975055f58871ddb5756509b56c66980563d6c9d563a363755fdc57d55a8d8d05391b86c537f76e652fb438552c780f052b235145296863451529dc450acfd98509f8ca34f2308104e828a574dabcdca4d2f3c8a4cfebf194cae6cf64c9baf514c8d80f44c86d5c94c1adfbd4b550f714ad0615b49d837ae49c137dd49aa97d8499102a148a30f484864ec2d481af57147e56217470ecdb246e757da46d9577146cd9c50464f44064514c0b44488eff64433319843cfd0224389e2584229e6f54133469f409f8ab4408d44064027bccd400015073ff9b6cd3ef2c9303eca17bc3e22f7d83d99f510
  | 7, 3 => 0x85203f7884fccbd1824f20f6824ee3cb824ebd768208b7c08130b34b8128f3f380d5b09b8077f7197e4497577d0413697adb1b247a05332c79fc07f679b86a15795af53878e4f5a277e2f71d76a6ae1375a3370774e52aef740bdf8c7278be20721ea4eb71e530e771e3fb2171a29ed3717dd9f66f1f7e7a6efc3bc76ef402f46ee55b736ed02f1b6e13b8366e05b5cd6dd672446d7b8cdc6c96dad26afb3f026ad5427669da45856986998d68bb602a67108e526616fde36608c41365962e4f655e0be16438425e63ff7f476271ccbe61be9c1561b0ce8d618ad0a160c081b7608a602b603fd012602cf47e5fb55da95ed2ab605e7cdd7a5e4f53365e4e7aea
  | 7, 4 => 0xb03b1c5fb0316723af0a244eadf473f8acd99b96ab7128a0ab5d1858ab2fae5aaaf7ad3daabb0592a8fc3611a737bb47a64e8b36a54975f0a42a80b8a4234630a3ac4ce7a396f37fa304b735a27129fca0e187959ec303e29de491ff9d0621409cee05e09cbc2a849c33cacc9b8406529af079199aa7bad89972845b993e76f198d247e09839f57d97e4107296f519d9967edfc8966e67f095feb81b95c87007956af0e495546bd094ea21509492ddb29242763791ffdd0791869cbe911bcb61902d5b0c8f75b67d8f3934cb8ed4acb68d8425078c0b847c8b607f798b02f4388a7a9a9d895dd9a188c8f860878389bf861a5c8185db428985a3bc0f8547b550
  | 7, 5 => 0xe9a376e3e9877a69e78c552be50d18f3e48488cae3bfbaace366f81ae2874929e1c5cac5e1120fd1e010dfbadc06615adb7c6105db2c04c2d982c8fbd77ae2dbd74f21ebd65b2656d6363344d5f72ec6d53fdb85d4b5a9d7d41a1202d35f5289d2c7c583d24ac501d045e814cf352890ce16f6e3cdc8ba32cda49f1acc9e6016cbd6d1cbcad7f953ca94fea2ca86cefdc9d81675c9983151c911e78bc82a4e78c7abb727c58557c3c5825014c4cca2acc2b74169c20a655bc0a94172c09467eabe769f18be620e8cbd124211bbec788ebb7faa1fbab4727ab7f96484b7794bf6b749d50ab6f09d56b40748eeb3b19fc6b275c1e6b1838f47b158ad0fb0b06ff8
  | 7, 6 => 0xff7d1322ff0a3806fee73185fbed5420fb62f215f93fa945f8037aa5f61649e1f3d51d2df3c043a5f3544d99f2bd80eaf1419069eee8ad45eeca28f2ec663512ebf3dd49eb406b8feace13c6eac35034
  | 8, 0 => 0xf61649e1e5f2c308d43a869fc0a94172c02871deb749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959cbc2a848f8b65ae77cbd18269904ec95d017f51481af57146d957713ef2c9303e51fe3b3ba45360358f846f272ba4ae242a74e01957081117a485a0167ebc1d0efe0b3a
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccc000000000fff0ff00fff0ff00ff000000ff00000033333333fffffffffcf00000fcf00000cccccccc00000000aaaaaaaaaaaaaaaa00ff00ff00ff00ff
  | 0, 1 => 0xccc0ccc000000000cccc888800000000fef00000faf00000eeeeeeeeaaaaaaaaaaa0aa00aaa0aa0033303330fff0fff0fff00000fff00000ff00ff00ff00ff00
  | 0, 2 => 0xfcf00000f0f00000fff00000fcf000005555555555555555aaafaaafaaafaaaff0f00000f0f00000cccc00000000000022222222aaaaaaaaeeeaeeeaaaaaaaaa
  | 0, 3 => 0xccc0cc0000000000ccc8ccc800000000aaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0000fffff000fffff00ffffff00ffffffffff0000ffff0000fff00000f0f00000
  | 0, 4 => 0x30fffff030ffffffffcccccfff00000ccc0000000000000cccfcccf00000000fff0ccc0fff00000ff0000ffff0000fff0f0f0f0f0f0f0f0eeeceeecaaa0aaa0
  | 0, 5 => 0xeeaaeeaaaaaaaaaaffccffccff00ff00cc00cc0000000000fef00000fef00000fcfc0000f0f000005550555055505550fffa0000fffa0000ff00000000000000
  | 0, 6 => 0x3333ccccffff0000ccc8888800000000cc88cc88000000001111111155555555cccccc0000000000aaaaaaa0aaaaaaa033cc33ccff00ff00cc00000000000000
  | 0, 7 => 0xcc33cc3300ff00ffeee0eee0aaa0aaa0fffc0000fff0000000ffff0000ffff00aaa8aaa8aaa0aaa0cccc33330000ffff333f333fffffffffaaaaaa00aaaaaa00
  | 0, 8 => 0xffff0000f0f0fff0fff0fff0fff0eeeeaaaaaaaaaaaa030fffff0f0ffffffcf0cc00f0f00000eeeaaaaaaaaaaaaacccfcccf000f000f000f00ff000f00ff
  | 0, 9 => 0xf0f00000f0f0000f0f0fcfcf0f0fcfc0000ffff0000fffffff0f0f0fff0f0f0ffffffff00000000ccccccccccc0ccc0cccccccccccccccc00000000ffffffff
  | 0, 10 => 0xcc00cc00cc00cc00fc00fc00fc00fc00ffffff00ffffff00fcfcfcfcf0f0f0f000f000f000f000f0ffff000000000000fff0ff00f0f00000f0f0f0f0f0f0a0a0
  | 0, 11 => 0xffff000000ff0000f0f0f000f0f0f000ffff0000aaaa00003333333333333333fcf0fcf0f0f0f0f0cccc3333cccc3333fcfc0000fcfc0000cccc0000cccc0000
  | 0, 12 => 0xf0f0f000f0f00000cccccccc000c000cffffccccffff0000fff0ffa0fff0ffa0fff0fff000000000ccc0ccc0ccc0ccc00f0f0f0f0f0f0f0f22aa22aaaaaaaaaa
  | 0, 13 => 0x33332222ffffaaaaccccccc0ccccccc0ccc88888ccc88888fff0fff0f0f0f0f0f3f0f3f0fff0fff0f0f0c0c0f0f00000f0f0fffff0f0ffffffccccccff000000
  | 0, 14 => 0xff00f000ff00f000fffffffffff0fff0fffcfffcfff0fff0000f000f000f000ffff0fffffff0ffffa2a2a2a2aaaaaaaafafafafafafafafaa0f0a0f0a0f0a0f0
  | 0, 15 => 0xffff3333fffffffff0f0f0f0f0f0c0c0f0f0f0fff0f0f0ffc0f0c0f0c0f0c0f0c0f0c0f000f000f0aaaa2222aaaaaaaa0000ffff0f0fffffffff0303ffff0f0f
  | 1, 0 => 0xf0f0a0a0f0f0a0a0ffccffccffccffccfffffffffff00000fff00000000000000000ffffffff0000f0f0f0f0f0f00000aaeeaaeeaaaaaaaa33223322ffaaffaa
  | 1, 1 => 0xcc33cc33cc33cc33000f0000000f0000ccccccff000000fffff0f0f0f0f0f0f03333ffffffffffffccccdddd000000000f0f0f0f0f0f0000ffff3300ffffff00
  | 1, 2 => 0xeeee0000aaaa0000ffff000fffff000fffffcccc00000000f0f0f0f0f0f0ffffccc0ccc0c0c0c0c0ffff3333ffff3333aaa8aaa8aaa8aaa833333333cccccccc
  | 1, 3 => 0xfffffff0fffffff0f0f0f0a0f0f0f0a0ccccccff00000000ffff3300ffff3300fffc0000fffc0000eeeeeeccaaaaaa00ffffffffff00ff00ffffeeeeffffaaaa
  | 1, 4 => 0xffff0000fff00000000f000fffffffffffffffffffff000033333300ffffff00fff0ffc0fff0ff00eeeeeeeeeeeeeeeecccc8888cccc8888aa22aa22aaaaaaaa
  | 1, 5 => 0x33330000ffff000033773377fffffffff0f0f0c0f0f0f000fffff0f0fffff0f000ff00ffff00ff00fff0fcf0fff0fcf0fcf0f0f0f0f0f0f0eeaaaaaaaaaaaaaa
  | 1, 6 => 0xf0f0f0f0f0f0f000fffccccc0000000000000000ccccccccf0f0fffff0f0f0f000000000fff0fff0ffaaffaa00000000fff0fff0faf0faf0cccccc8800000000
  | 1, 7 => 0x1155115555555555eeeeeeaaaaaaaaaaaaaaeeeeaaaaaaaa0000fff00000fff0fff0fcf0fff0f0f0ccff000000ff0000ffffff0000000000f0f000f0f0f000f0
  | 1, 8 => 0xffffcc00ffff0000f0f00000f0f0f0f0ffff0000fafa0000ccccccccffffffffccff0000ccff0000eeeeeeee00000000f0f0fff0f0f0fff0ffff00ffffff00ff
  | 1, 9 => 0xff33ff33ffffffff33003300ff00ff000f0f0c0c0f0f0000f0f0fcfcf0f0f0f0ccccdddd00005555fff0fff0fff00000ffcc0000ffcc0000fffffffff0f0f0f0
  | 1, 10 => 0xffccff00ff00ff0000f000f0f0f0f0f055555500555555000033003300ff00fffff0fff0fcf0fcf0f0f03030f0f0f0f000f0f0f000f0f0f0ccc8ccc8ccc8ccc8
  | 1, 11 => 0xf0f0f000f0f0f00000000ff000000fffff0aaa0fff0aaa0fcfcfcfc00000000f0f0f5f5f0f0f5f5fff0ccc0fff0ccc0f0f0c0c0f0f0c0c00000cccc00000000
  | 1, 12 => 0x30f030f0f0f0f0f0c8c8c8c8000000000f0f0a0a0f0f0a0af0f0c000f0f00000cccfcccfcccfcccf0000ffff00000000ffeeffeeffaaffaaee00ee00aa00aa00
  | 1, 13 => 0xff00ffffff00ffff0000ff000000ff00ccccc8c800000000ffff0303ffff0303fefe0000fafa000033337777fffffffffff0fff0fff0ff00fffaaaaafffaaaaa
  | 1, 14 => 0xfff0ff0000000000ff00ff00000000000000fcfc0000f0f0333333ffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaa003333ffff3333ffffffccffcc00000000
  | 1, 15 => 0x2222aaaaaaaaaaaaffaa0000ffaa0000ccccffff0000fffffef0fef0faf0faf0000033330000fffffffcccccfffccccc0303ffff0f0ffffff0f0f0f0fff0fff0
  | 2, 0 => 0xccddccdd00000000aaaaaaffaaaaaafff0f0e0e0f0f0a0a0ffaaffaaffaaffaa1111555555555555ccffccff00ff00ff00cc00cc00000000f0f0f3f3f0f0ffff
  | 2, 1 => 0xcccccccc33333333000f0f0f000f0f0f00ff000000ff0000ccddccdd00550055ffcc0000ff000000eeeeeaeaaaaaaaaacc88888800000000fa00fa00fa00fa00
  | 2, 2 => 0xff0fff00ff0fff00ffff0000cccc0000ffffffffccccccccfffafffafffafffa33ff33ffffffffff030f030f030f030fccc00000ccc00000030f030f0f0f0f0f
  | 2, 3 => 0xcccccc00cccc0000fcf0fcf0fcf0fcf0cccccc00cccccc00aaaaaa88aaaaaa00fc00fc00f000f000ffff0000fcfc0000fff0faf0fff0faf0eeeeee00aaaaaa00
  | 2, 4 => 0xffffcc00ffffcc00ffccccccffcccccc030303030f0f0f0fffaaaaaa00000000fffffcfcfffffcfcffffffcc00000000fcfcfcfcfcfcfcfcfffcfffcfffcfffc
  | 2, 5 => 0xccccffffccccffffcccccccccccc0000cccccc88cccccc88ffffffffaaaaaaaaccccccccc0c0c0c0eeaaeeaa00000000ffccff0000000000ffffffffffccffcc
  | 2, 6 => 0xffffffff000f000fee00ee00ee00ee00ffffaaaa0000000033ff33ff33ff33ffaaffaaffaaffaaffff00ff00ffffffff00000000ff00ff003333333300000000
  | 2, 7 => 0xfffafffa000000000303ffff0303ffffcc88cc88cc88cc883333333333330000fffffcfcfffff0f0cccccccc0000cccccccccccc88888888ff00ff00cc00cc00
  | 2, 8 => 0x5555ffffffffeeee0000eeee0000fafafafa00000000ffffccccffffccccffffffff33333333cccccccccc00cc0000000000ffccffccffccff00ffccff00
  | 2, 9 => 0x3333333330303030ccccccffccccccffffffffff11111111cccccccccccc8888003300330033003300550055ffffffffffffffccffffffcc3330333033303330
  | 2, 10 => 0xcc000000cc0000000000555500005555f0f0f0f000f000f0ff00aa00ff00aa00333f333f333f333f03030303fffffffffcfcf0f0fcfcf0f0ccccccccffffcccc
  | 2, 11 => 0xff00ff00000000fffffffffafafafaccccccccffccffccffffffff00550055f3f3f3f3ffffffff0000000055555555333333333333ffffffffcccccccccccc
  | 2, 12 => 0xffff00000505050505050505ffffffff0000ffffcccccccccc000000fffffff00000000000cc00cc00cc00ccffff0000f0f00000ffffffff00ff00ff
  | 2, 13 => 0xffffffffcc00cc00ccccccccccccc0c0fffff0f0000000003300330033003300fffffafafffffafacccc888888888888ffffff00ff00ff00ccffccff00000000
  | 2, 14 => 0xf0f00000f0f11111111ffffffff000000ffffffffffffffffccffffff000000000000ff00ffeeaaeeaaeeaaeeaaffffffff03030303ccccccccccffccff
  | 2, 15 => 0xf0fff0fff0fff0ffffeeffeeffeeffeeffffffff00003333ccffccffccffccfff3f3f3f3f3f3f3f3cccccccc00cc00cc3333333322222222ccccc0c000000000
  | 3, 0 => 0xfafa0000fafa0000ffffffffeeeeeeee0000fcfc0000fcfc333322223333222233330000333300003322332233223322ffaaaaaaffaaaaaaffffffaaffffffaa
  | 3, 1 => 0xbbbbbbbbffffffff0000333300003333ffffffff00005555000000000000ffffffffffffffffaaaaaaaaffffaaaaffff00000000ffffff00ffffffff33330000
  | 3, 2 => 0xff00ff00ff0000000303030303030303bbbbbbbbbbbbbbbbffffaaaaaaaaaaaaffffffffffffccccccccccccc8c8c8c8ffffffff33003300fefefefefafafafa
  | 3, 3 => 0xfcfcf0f0f0f0f0f00055005500550055fffffffffcfcfcfc0000ffffffffffff3333333333ff33ffcccccccccc88cc88ff00cc00ff000000ccccc8c8ccccc8c8
  | 3, 4 => 0xffff0000ffffffffffffffffffffff0000ff00ffffffffffc8c8c8c8c8c8c8c8ffffffffcccc0000ffff0000ff000000fffff0f0f0f0f0f00000000033333333
  | 3, 5 => 0xfffffffffffff0f0ff33ff33ff33ff33aaaaaaaaffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc020041540c0201e0140405c041540405c1e0140b02004014048202a04404820041440404c2411404820200f4048201c014040341802403014040b404820020a4048200e01403014020440180802004
  | 4, 0, 1 => 0xc020040140405c0401411084040140482040024048201804404820040b4030143e0140482002044048203c01404820041d404808380040482008114048202002404004081b403008021a40c8201e144
  | 4, 0, 2 => 0xc8201e2a4048b85a014040b004014040ac1e01401004001b404820042a4148201e014030a0040140400802274130204a01404820480140c020180240405c180241182024014048082a0040483c02004
  | 4, 0, 3 => 0x405c0204404008381b4048201e154048206c014048206a0140483004004048203e01404820043440482066014048200432403014041540c88402314048201e1c404808020040300860014048205e024
  | 4, 0, 4 => 0x10808023c404820043b404820180f4048040800404084740140482004154048201e014030485a0140301418024040082a1b40403c021b404820023940482004384030140401404084023740c02002044
  | 4, 0, 5 => 0x4820380440410c24014040340401404820840240482004014048208201404030041b4028080240404820041140c8847e014048207c0241e8201e01404008021b40b808020040405c5e0241705c5a014
  | 4, 0, 6 => 0x482018024048208a0240400802444
  | 5, 0, 0 => 0x29144104900a820421502135432082800802a19030085a0150c82042330aa8180a490092148c090400802a19040082a4f50c91810011ca8209c02009354324c0400408a4b048209401504820040f00a82410490e12141021010048ea192302004385
  | 5, 0, 1 => 0x2582410012e2864105b0100548c090403004a4b04084b401504164420c01292c0c582b80549609041243aa0904008021b50c918ac0200a92c0c05010054aa460280802a19041501e01525824921c00286404150014d496090400838a190408448015
  | 5, 0, 2 => 0x2582006490aa864d0081083148c02008009aa0815884180250c8204202152864106701005432460419802a6510848020050c990100200a98c1208310054320822808c2a1904084046052f8840401002820bc0209005426022c00400a5d0404c04015
  | 5, 0, 3 => 0xc820420137a92c12083700549609041b402a1903014040150c82026021c2864d80801055432082d83004a19360201e0150482042020e292c12082482d40c080104802a19230201e0150c820d60200a820d4022c005432083480802a1904820041c5
  | 5, 0, 4 => 0x3a824100200a8f48c08010054320820804e8a19041a41802525888424900a820260209055432210104400a08019240401539820040126a864102139011432460081000a1904038026150404c04010d282410490a921412083880802a1901004e0005
  | 5, 0, 5 => 0xc91810021da8641002009d14322e108b402a0810808027952582492150028200415309354f0081080802a4b048200415525824100f00a9540a21010e14aa050980802a19231dc0401525860104900a8648c080603d4ec090400802a4b0405c92015
  | 5, 0, 6 => 0x492404010029948c0809005432081083c38a1904178180250c8202a0430a9fc101300811432210100400a19041f8040150c820422f012864107d0100541021020449aa19011f0020050c820047b00a8641021011e9432060400802a650482004015
  | 5, 0, 7 => 0xc824100f00a954120801005432081080868a1904084660150c8204202192864100c011d149608248044ea0509808020050ca0804010028645c21060b543208010049ea19041c41e0150c820420240a864102100a014105b0b80802a1301004004d5
  | 5, 0, 8 => 0x44020420200a864ea0807805410870104802a191083004005258250c5700a8644245010014106a010049aa85420209201504084920141a824102101055412081083c02a4b030a09201504084020426a820d2020a935432060403004a190482004155
  | 5, 0, 9 => 0x2a81442020aa8648c0801045524080980802a1904084049150c820420148292c32214780543208010051ca19040851a0150ca30100200a86410211a8054ca081080516a0824804364850c918103e012864102145005432080100512a190980408005
  | 5, 0, 10 => 0xc8841c0100292c92010006d4320c01000a6a6304820025c54c0204297012a58102101005496080100436a0904008020054a820265800a820420c02135432083500408a19040841833525824104915286410940100543208060089ea4b0c02126015
  | 5, 0, 11 => 0x32820261200aa7c120801005432082180802a4b0c820c414500024100102211810020e135432084f00802a1923020040150c820429d00aa7010210100543208108306aa1926008020054d820420200a86410214d009532090400802a192302082015
  | 5, 0, 12 => 0x4178045800a864a208010054320810aa004aa73182092015048209201532a94120801005432081080548a1951820040150c820420f0aa82410a2010054320801050e8a4b0482142015108082a0026a92c102c248054320810a8008a193602004015
  | 5, 0, 13 => 0x25824100200a864108706009410210100436a19042b4040150c918100c01282410022b805412080104802a19230208a0250c8842a04002864100408985558090400802a191092402ab50caa8100200a86410020086d432460407008a19042a404015
  | 5, 0, 14 => 0x4820920159a8648c0800829412b20412402a19230200e015230241001022865620801005432080980822a63048201e01504164420102286410215800540c080116002a630c020920150c82042af08a92c12490080143208108055ca193602018025
  | 5, 0, 15 => 0xc8210e0e00a82056210081143246040401ea19230201c0155b024104900a824104900ad5432085a00802a0809830041250c820020430a820264501049410280980802a4b04820923250416c040126a80030080100509606029242aa000405c04014
  | 5, 1, 0 => 0x230201e0126a918100200af1432bb0400802a0834808024d504085740200a864105b0081154e460400802ab904820920150c824100200a86410b8010054ca08108482aa9504820920150c8216e0200a82026022c0554100c011849aa4b0482018025
  | 5, 1, 1 => 0x4178040126a820d20c01135432090403004a19040857c0250c91810150228641013228094d8180400802a19041ac020452a814420200a864106900811432460400828a190408404bd50c820180430a864100200901432081080472a46040082a4d5
  | 5, 1, 2 => 0x4821844900a864105e008114aa051083004a0604014040150c88408110028210e022c00540c08010049aa19043040401525820921c0da82004013a13545c21168049aac00404c040150c82042025fa864041530801412081083004a080297804015
  | 5, 1, 3 => 0x64820260200a86410213d011432060400408a19040040874564024100200ab1c102109005432086300802a08098086001562820420200a92c120862005496093100400a0810b0c0401510808020026a820422f01135432080983802a4b0c020025c5
  | 5, 1, 4 => 0x1e820420200a949940824805432060400816a09040080204510830040026a8080200299354326a0100400a1910804080050401426020aa86410820105543208108bc08a0810808684d504084660126a82026020a935498090400802a08010049e4d5
  | 5, 1, 5 => 0xc804080029a92c1208248e1432081080876a4b03014920150c82042041a2820423500935432080985408a1904004084f50cb3c4201672864100200b35432086600802a6304820040150c820420c07a86410020a94d4320810b2c02a552601404015
  | 5, 1, 6 => 0xc82004016b28648c0802045496082485436a190408404d5532820421200a864422d00b51432d30400802a19043480401504820045800a92c520831005510081080408a1923020200250c820040168a92c120868005432210601000a000480802004
  | 5, 1, 7 => 0x4820042d00a9644202008014322e16804c2a9504364b00150c820040138292c1003009714101306008b0a1923020041d50404c04016c29b010020093541087010049aa196b8845a01523020040126a8648c020e0014324c040082aa4b04164c4015
  | 5, 1, 8 => 0xcb74100200a82410dc24805412080097090a190436c0401523020180226a864102f011854326c0400408a190421c0204532820420c09286410211f009432460400408a19230203c015328204245092918120200801432da0400802a190409002745
  | 5, 1, 9 => 0xc918100c022864b6020080143208010d0c2a19040cc026150404c0401712864105b17809496190418854a1970885c00250404c2401022864100200b7d432081090402a4b0482092155158840401002814420200b794320810b3822a191716c5a015
  | 5, 1, 10 => 0xc820040172a864d2020080141208010049aa0810808704d50c8206a0130a86410e401005496090438c02a190404c081150c830046100292c12083107141021010709aa19230204002525824025c002820020430935496090400408a1904008f8015
  | 5, 1, 11 => 0x23020b20200a864102106009432081091404a08108097a4d5043ac420200a86410210e0114320810805d4a19748200401574024100200a8a48c0801005432460105400a0904014040150c820040173a8648c0f008014320810831cca191182004015
  | 5, 1, 12 => 0x4014260c0128641082060094101301005e2a0809a5c040150c820420700a825e00824805412081080408a0809830044d5041a4020426a8641208008115de2101005dca1904084700450c82042ed00a8641013008115d8081080802a4b10924023c5
  | 5, 1, 13 => 0x408404017aa92c10490086d4320806008a6a190100400745043ac420c012864102100bd14322e108bc5aaf304820040150002410020e2118102b010054320810809e4a4b0c124020050404c242d00a864bc0200801432081080414a4b0405c04015
  | 5, 1, 14 => 0x404c189701286410f801005432211780800a067b814920150c930100200a864047b00801432082f0cc02a0860808024d50c820260c022864102109045400060280802819030080200525a18065700a86010f6010054aa051080408a1904084200f5
  | 5, 1, 15 => 0xc884660100286410210603943208109141ca19098082a0050c808024f002864300801005432210120400a190405c040150c9181002152820420200be5496052480480a19030203e0152582410620aa820420f00935410210100578a09040084a015
  | 5, 2, 0 => 0x7f020260200a8640c022b80543208350082aa0810bf402d850c821f80200a86410210a8114102109005f6a1926020180257d024100200a86410210105144201020009aa080980802ee52302410020e2860102101005410171080802a191080868005
  | 5, 2, 1 => 0xc8204202832800120801055000090403c02819230b85a0150c8220a0200a826080801005432081080a06a1910c08030150c820043830aa581002009d1432088000802a19108d40200504330040126a8641021013fd43208108bc6aa4b0482092015
  | 5, 2, 2 => 0x404cb0010228648c08078714326c0100400a1904086140250ca1c04010028641021011c9432460100400a5502808026157982042970128648c08178094320810c2402a4b0400c0401525824100c24a8648d0801005432087e03004a19040860e015
  | 5, 2, 3 => 0x98082401002820b2210105548c08008109aa19398200401532820d41200a821b2022c0054122e0400802a1923020043450c918103300a8648c08010c9496060292416b0b0404c040150c8220a0c01286410d200811496083100436a090400802485
  | 5, 2, 4 => 0xc820430c00a864105e010e14102b108082aa1904008387452a88404010d2820d40209005432081084004a19230206a0153f820260200a824100c0100540401308009aa0810808224d53f820420157a8648c0c0100148c09040082aa46048201e015
  | 5, 2, 5 => 0xc820040189280010020086d012080144402a4b04820c401504084040126a86442020e001496090412428a9623020040150c820b6020aa864100200c41432082d83c02a19040861e0150c80408610028645c131680543208010061cac010808030d5
  | 5, 2, 6 => 0xc820d2020aa9a404010013562c080980802a0841008024d510ae80401002c54120801005432090100400a19108087000525858104900a9540a5e01005432b80100400a0604820040158a024100200a8641013178094120801004e8a191708403135
  | 5, 2, 7 => 0x40142601022864108200811433170400802a1982085c00250404c020426a8641021198e141021060089aa080b8085a01504008025326a820424501135432080980868a190404c660150c918100f0aa864102100811432081087802a091080802005
  | 5, 2, 8 => 0xc82042200129540a2119805432081080940a19040845a11504820a80200a86410210601140009040080281904178041550c820020429a864102122811412086200490a190404c6a0150c820431801291810020086d432130600800a650404802615
  | 5, 2, 9 => 0x13024100200a820260200a2d634081080802a4c04008024d50c81810020aa866320801005433140403c02a19040082a7452581892010d2864100f009d14322e108b42aa19040857c335040841c0126ab002602008015ee090412402a19041a818025
  | 5, 2, 10 => 0x9040300482904084040150c82042028e2864100208985432210780400a192346c04015
  | 6, 0, 0 => 0x25864104900a25a441904084920162586426012e0018320810808b01562586410130081183208908840415625c8012082480592a1904084920160cbbc10210100589619040863e0162a82042022c00583208248040861625864111e248558961910830920060c82004012e18589619230223a016
  | 6, 0, 1 => 0x259540a21248558324c041240248625a481013248058961923020c41562586410d9010058320810808032560c821ec21060098961904124028e60c820422f01005896194602092016001181208010054332404084920169186410210100597219040849201600020b221010054320810924041c6
  | 6, 0, 2 => 0xc820260200935a581904085844960c821f049009218961923022560160c8218801309218320904124040160c820432a248058322101004004860c8204249010e183329040849201625864109424805a5019040840401625c9c10212c005896196c924020060c820420200bed833260408404016
  | 6, 0, 3 => 0xc820432f010058969604084920160c948101301005810541588404016258241049008018000815884040150c8b842020080181021248549a486048204249010058107110808024d60c820420200b7989619044b8026162586410219680583304040846a0160c8200a13010058106924808024d6
  | 6, 0, 4 => 0x64105b0100566a190408542016258650c2100cd189619261240200604085fa02009358969b040849201625864980801005832081080a660164c92c12082480583332109240331625864102100cc183208108085a1560c8204202008d18330410808ae0160c8223c490100589619040841c016
  | 6, 0, 5 => 0x25864d8082480592a19043649201625a7c1208248058320809830920260012c1208009714964604124384d60c820426200921896190404e720162a814424901005832089c084040160c918100231005a6e1904124027460c8841802008018320810cd80401625a70102124805a58192302004016
  | 6, 0, 6 => 0x328204202009359801904084040160c82236210100589609042889201625864102100cf18961904188027462586410490a1d180019040300461525884921500135a761904084040160cbc0101324805832086e084921562582042020a9358961904086740160c820e221008118320810854b8486
  | 6, 0, 7 => 0x258648c080e171896082f124b0016000648c08078054961928820920169a8641021010058ca5204084040162586680212b80580019041a4040150ccfc8c08248058320810830043467986410130100594a4b048209201625820424900cf98324682020040162586628083100589619230227a016
  | 6, 0, 8 => 0x2586410138e80589619040842a0460c884040100435896195502092016258202649090058961904124021b6258641021620058966504084b0016a20648c080100589619109880200652948104900985a86190404c920160c8204342009218320810924034169a864424900801800192302004155
  | 6, 0, 9 => 0x10924040100135832081092403476258202746248058ca1904084020460c8228a21010058960810924021b60c8204302010058961923020184960c8204202180058960904124ae0162586410218e8e18322e10808ae01625ab01208248058961910854b80060c820420202045832e10408404016
  | 6, 0, 10 => 0xc9181002009218961910d08020062a8200a210100583208108082a4d6258656208248058964604820025c62a8204202009358328604084040160cb24102101005896082c884025c60c930102101005a2a1910808020060c8204249078058ca19041a8040162581810492c005896190408403486
  | 6, 0, 11 => 0x2582050132480589655028863a016258641021a700597219040846601625a184257009358004b0c02092015a6864102124805832081083184496258641021a60058001904178040150c820420200d2d8324624804004860c820424900d298320802884041560cac810211a805a92190408404016
  | 6, 0, 12 => 0x640c08010054961904084034f62582026492c0558aa1904084020460c820420102339800190400802745000645c21168055901904084180260c98c102101005832e104084180260c820432e009218322124804080060c9185c080100589619042d0920160c820420200811832082b08404016
  | 6, 0, 13 => 0x25820d2490093583221620040048625a9c8c082480580019040845e0250ca18102106009832f00408492156258641208248058961936021260160c819ee0824805832460403004016258648c020080183208a8884040164c865ec21a1005a58190404c040160c820420200cd18320810d4002486
  | 6, 0, 14 => 0xc820921530921a6e1923020920160c820420c010118320810808b00160cc101013010058961904124024060c820424900d49896190404e7a0169a8641021070058102101004004d625864432e0080189646041242a4d625918104900af18961904085a00160c950420200801800191080802005
  | 6, 0, 15 => 0x259b0300824805a6a190421c92016259540a21248058961923020c4016258641069009718961923020921469a8648c0824805a88190404c04016000641021010d14001904084660152586410218e8558101324808b0016000641013010554001904008024f5a18641021248559320810808024d6
  | 6, 1, 0 => 0xcc508c08010058961904084035962582042a100935800190100400535ac0641021010058324604008027460c820420102001832081080aae0160c820420200d5989619aa924020060c822a821010058961923020035362586410130612589619230202a5c6000204201021354ca081092424016
  | 6, 1, 1 => 0xc82042021680583208ad8840204652820420200935a2a19230200401625864921530801832cf04084040164c8641021008118320810808035a6258200a5e2480589619040082a6160c820420200b6181021248049a486230209202009358102151008024d625820bc4900935800191083004005
  | 6, 1, 2 => 0x258210e492c0058960604124024d6529484249008018961904304920160c82042028e80594a520408404016258648c08a10058320810804093062582092013a1358320809808024860c918420200801896c00404c9201632864100200985832083b884040160c820420c0116180019040846a015
  | 6, 1, 3 => 0x258204202009358320810804b84860c9181049008118320810d74024860c82042a200811ab81904084920160c820420200c058961904178025c60c820420c9c8098322e0404c0401625818100524805810210115c024d6040840412009358961917084ae01656020420200935896190408408116
  | 6, 1, 4 => 0x258640c08009719640810924024d60c820260c010058961909808020060c9240401308018961904004b8746b0064424900d7d8326c31820920160c8204249010459904b04820920160c820426207805abc19040840401652864102100811896c504084920162582042c3248058962124804004d6
  | 6, 1, 5 => 0xc820420200b898324604150040160c9a01021010058001923020040152593012082480589608248049e4d625b241013248058aa1904008026160c8204257008118320810848020460c91810c400921a88081096002486560641021008118320810830042d60c8840401005898976104084025c6
  | 6, 1, 6 => 0x25820420c011358961904085c6016258641021b2005896194315c02616b186410212480589619041a8040162586410213107181021248049ab56258648c08970058961910804b8006258200a1324855800193602004015258641082248558961904084020460006410870100549608099242a4d6
  | 6, 1, 7 => 0x2586410130a9718961904004b84f62598c12082480589619041242a5362586410713100583208109240401679820420209005a6a190404c920162595498052480592a0810924024d6778204202009358961903020920b60cac8102100971aca081092402e2625924020029935a88190408404156
  | 6, 1, 8 => 0x401426490100583304108085a016000648c0806009432081080a7a0160404c9202009358960904084c40160c8204368248058320810808036764c865ec21009718320810804b8b56000202602090054320802884040160c820420200d998961904820c40165c8204249009358320810808024d6
  | 6, 1, 9 => 0x5c864102100971ad6190408404016258641021b5005832711080802006290202649010058320801004c20060c82042020a921ad21904084040160012c1249008014000801004c24d5258648c08250058961904084180460012c12080100543246040081e01625864025c0014da2a190404c04016
  | 6, 1, 10 => 0xc820429701005a889504084b00160c820420200db18320810830044d60cbc0102124805896920404c025c625864102124b558961969820920160c820420c2480994a5223020920160c82092020094d8320810914920264c8641002009858960904124b00160c8b81021010558102197808024d6
  | 6, 1, 11 => 0xb0064102101005832086c9240401625820433a00935896190428402616259b01049009358001904084041c52586442020a8018960843924024d60c8204212168058964604124024d6258648c490e001896192602092156000641001021854320802884180260c820420200bc58961923020041c6
  | 6, 1, 12 => 0x259644249008018001904820040150c8b84202168058961904086e001625820b221010058001904084043852a864105e010058ec19318209201652864100200985ade1904084040160c82026c4009218961923020921d6328644202008018961904086dc016b6864102101005832085100802616
  | 6, 1, 13 => 0xc8200457009858324631820c40160c8200412009858960810b10024d625864d8080097180009040840401525864108700971ae21904084920160408584490093589646049240200625865b408248058961923020025c600020d20200935496460482004016258641013970058969c04084025c6
  | 6, 1, 14 => 0xcac81049009858320810b08025c6ba0641021010058005502884040152a864420200801832f6109240373625820562101005896051092402de60c9301005010059e619040841802625865ba0824805896190436c920160c8204372010059900810808024d62586410213105583208108312e026
  | 6, 1, 15 => 0xc820b221010058960800970c24d60c9181071010058320824804c2b566406410210081183208108086601625864105b01005896080992402e260c820420200bb98961923020dc01625864104900b7d8324604084041c60c820424900dd9a2a1904084041560c820424900dd5800190404c18025
  | 6, 2, 0 => 0x2586410690100583208108086a0163b0648c08010058327523020040165c864104900985832081080803776230241021010059e619040841c01625864100c01185832fe0408404016529481013248058960810924384d62a864102119805832460482004016258216849009358102101004084d6
  | 6, 2, 1 => 0xc82043420100580019040841e01525ba01208248058320810b102a486258a48c082480589619231242a0062582410052480583208158840401600084040100135496192302004156258648c080780583332040840401625864104900b95896193492402006258241049009358960810924704d6
  | 6, 2, 2 => 0x25bb010212480589646041649201625864437a008018961904084184964c86442020080189619040848a496960641021060098102101160024d625864102197055896190408403796a20641021010058ca1923020040160c820a821010558961904084385c60c82042a100921832081080af0016
  | 6, 2, 3 => 0xc885440200801896192f1240200625864111e0097183304040841802625820264900bc58961904178040162582410210097183208bd88404016000644201020014964604188024d625820d2012e135832082d8840401625864120800971896ef1092402ee62586410211c1718a4087b04c92016
  | 6, 2, 4 => 0x258641002009d181021010b4024d60c8b810210100589619170845a0160c820432e010058aa19230200401625bcc120824805a881904084180260cc2c1021010058004b04820921c552864420200801afa19040849201604084040126b6183221be008020060c820425800811832081080802486
  | 6, 2, 5 => 0x258649808248058961923218ae0160c884045700801832210104802006258218249009359581910808020060c91810210105583246040841e0160012c0c052480549619031240200625d8410210100589618043d892016258640c0801005832083488404016259540a2100971896192480400746
  | 6, 2, 6 => 0xc820422d008118000809808b00150cdf8102101005832cf04084020460437042490093589619043e09201604084025c2692189619043100261625864420200801832081091404016a206410d90100594a520408492156258641021178098961904085260160c8218449009859e60810808b0016
  | 6, 2, 7 => 0x2586410211980589619248049e00625864101301055896190c020920160c8b81021060098961904008024f65c864105e24805833810408404016258648c08248a9832b210924020060019410210900570019040840401625820424900af18fe1904084040160c820420c011218337f1080802006
  | 6, 2, 8 => 0x25820264900bb98962100970004d6259181208248718ca190404c04016258204201021358961804084920160c8849201002d5832086e084025c60c918100200801932197b084040160c820420200ad581021010049ae2600118100200935496190408403826258641021010d189619099242a006
  | 6, 2, 9 => 0xc820420200abd89619040846a01625bf81013248058961903124ae0160cc5010210100583208108080274625a48102100e0d8320801004086164c8648c080100589619108300400625864102100d4d8961901004005360c820420200c35896fa0482092016258641021248518324631820025c6
  | 6, 2, 10 => 0xc8230e21010058960982020920160006404013080170c19040840401625820424900e158001904084041152586410491c18589619040840384604484b22101005896960412402746040144202009358331604084040164f8648c08010058001923020020458a864102101005972191092402006
  | 6, 2, 11 => 0x780204249009358324604008ae016258648d082480583221014cc020060c918100209005832080288402046258650c132b8059581923020040160c820420102135832087b086840160c8200458009858961904084930660012c1208248557101904084920162a8641021010e18aa190404c04016
  | 6, 2, 12 => 0x29020424900e31b16190408404016798204202009358961943478ae0160c918c6080780589619361240200600064102101005432081080b140160c820424900e258961943924020060c82042c400921896190421c04016258648c4900801896550292402616258648c0801005a2a190408418026
  | 6, 2, 13 => 0x25821b2492c005800080284c040150006410820100543208098080200604370b22124805896192302092326328641021010558326c043d8040160c820042d009858000809808024d50c820420200e39832460412402b3660064420200801896090412402486c68641021248058960809960025c6
  | 6, 2, 14 => 0x641021228094322181008020060c820025c30921990191080802006258648c08060099e619040840204625918120824855932190404c040162586442c4008018320810808028b625820b2212485589608098082401625864e608248058964604004b84d60c918104900ad5832216112402006
  | 6, 2, 15 => 0xc82042c400ad58961904178923862586410490e1d183208c80840401664064c608248058965510924021a625864102125005832081080b1e0160c820420207805800190404c020450c820b60216805832082a08418026259240261001358001904084180250006410020094d4960801004c24d6
  | 6, 3, 0 => 0x12c10490086d432080980824016258241049888058960810924024d62586442490e0018961943084ae15625a588c082480583221010040800625864025c308018961904124030e625b00424900c35b2219040849201604084040126bb994a5204084920160c9b01021010058aa190408404156
  | 6, 3, 1 => 0x2586442491c001832081080803626259540a5e248058320801004c24d625865704900801896060482092016000649808010054320810b8004016c9864102101005897140482092016258641021c900589609041240274652948108224805896190412403126000641021070054320809808ae016
  | 6, 3, 2 => 0xc97410210100580008108082a4d563864102101005896190447804016258244249008018961904084025c62586410692485583208c808418026259a4920100135897160404c9201625821044900935a2a4b0482092016820204202009358320802808026160c918102106009896190492402006
  | 6, 3, 3 => 0x258648c08620058961923188020060cc10102100811896198b82092016258200a13009718961904208025c64c8641021010558324604308920162582026012e135832080992402b5625820420c24935a4e1904084040162582092012993583208108082a0060c8840458008018326304084c4016
  | 6, 3, 4 => 0xc820d202009358320863124024860c820422f010b58004b048209201579864100200985896190417892156258641021061718961904004b8536040840401269218964604124021b60006410210a8115901923020040160c820420c70009896520404c025c60cbc01049009858ca081080824016
  | 6, 3, 5 => 0x25c681021248058322101004010160c9181002008118964c04124024d6258640c0824855896198c820920162586410d9009719301904084040160c82042fd0100589619041242a746041a44202009358320810808021a60c824102101005896c009924020061702042020093583221010b402006
  | 6, 3, 6 => 0xc820420200e598322e04084020462a8640a2101005832081080b2a01625885864900801b2819040840401604084180200935832dc10924020060c82042022b8558320810808241563b0641021010058322100970004860c9d41021010059581904084041562a820420209005832081080408486
  | 6, 3, 7 => 0x258641021cc0058fe1904084020460c82042490aad58324604008b0016258204262009359301904084180260c8232e21010058320810830020462591812082480589619041242a4f60c820420273005800192300802005258648c08248e183208388841802632864102101005896290408492016
  | 6, 3, 8 => 0x25864105b248058961904084039b60cc101002009858961904087340162582410490086d8961923158920160c8144202008018aa19040840401632864102106009a2a0810808024d625820562124805832081080802ce60c8840401001358965523014920162586492150014d83208cc88404016
  | 6, 3, 9 => 0x2a8641021060098324604004b848600064102102045524190408404016258641021248a98320809808020460c8b8102116805832081080802d4625864100c24985a581904085440268a864102100811832081080408af62584c92580080180019040082a6150c9181002168058961943084ae016
  | 6, 3, 10 => 0x258641013248e192a1904084b00162582410212487183208108080200652820424900e719e6191080802006041504202009358004b04820c4015000204202009354102101628024d60408588012692189619041a49201625864120824871832d704084040160c8221021010058964624804004d6
  | 6, 3, 11 => 0x3286410210900593e1904084040160c820a82100811800190408402045ce8641021010058961923020c41c6259cc10490093583208108081c0162582026490086983208ad88404016258241071248058961924804e00060c8b8100200985800190980802005a1864102101005896190301492016
  | 6, 3, 12 => 0xc8204202090058964604820c4016230204202009358320810808039e6258641049009d1832460401404016258209215309358324604008024d60c820420c010018965502884923860c82004010014d896550284c92016258648c77248058000810830044d50c82018020098580019041a804015
  | 6, 3, 13 => 0xc8233e21010058320809804b8486258241049010058324604084020460c822fe21010058320810808031360c82042020a8118320810e3c020462586442490080189619040845e4960006410210601140000048200401425864107d2480597219040863a0160c8202602168058320810808ae016
  | 6, 3, 14 => 0xcac810219e80580019108082a00525820d2490a935832081091404126560641021060099e6190421c0401625864120824855832081080803a06798648c0801005896550482092016258641021248d18001923020041c5258142649008018330410808020068a8641002009858961324804004d6
  | 6, 3, 15 => 0x25824102124855832081083004126
  | 7, 0, 0 => 0x2586410132480490e4b0c918424900801c9619041dc424900b92c32460408404017258641021248b402e005c86410212480594a4b04084920126bbcc320810924040178a92c32460412402e4b0c820424900d69d324b0c82042012e38012a1904084920162582042a2248049ae4b0cc508c0824805c004b0c924020029b50c961904084025c7
  | 7, 0, 1 => 0x25864424900802c4e4b0c820424995805c961904124040130b80096190408403306af12c32081092402ea525864102100971c97a10c820424900b92c324604124025c725864102151004b8e00000641002009854960810924ae0126b92d580810924024d725864102124c7402e000c82026490100594a4b29020424900b92c320810804b9307
  | 7, 0, 2 => 0xd192c32081092402e4b0c820424900935c001904085844900b12c33a204084920172586410f610804b8e4b77820424900935e581904084920200b8641071109240248725d103208109242aea50c948102124805c004b0c9b0104900b12c32081092402e270012c32460412402c4b2a864104900985c961904084ae012e392d581904084025c7
  | 7, 0, 3 => 0x2586410490098400e4b0c82042490a921c97690c820424900b92c320838884040170012c1049009849ad1525864101324805c330404084920200b92c3208109267a01725864102124806e6e4b0c948102124805c00c80c820420200b12c3208109274801725864102124806cee00258641021620058961904014424900b92c32081092403667
  | 7, 0, 4 => 0x2586410a224804c2f6025864102124805c9619040849201d2b800320810808020460012c320800970c2c4b0c820424900bc5c9619040849201b63a64961904124026170c94810f61092402e000ca181021010058960810cbc920126bcb096190408672017a206410212480802e4bb5864102124805c00190408492020ab12c32711092402007
  | 7, 0, 5 => 0x258641021b912402ec825820424900935c001904084045800b12c32082495c026170012c12081092402c00000644202008014004b041a4920126b154320810924024870c8b810212480802e0025864120824805896550c820bc4900ba9496190412402617b792c32081092402e4b32864102101005c320810924040124392eda190408492017
  | 7, 0, 6 => 0xc82042490080090e4b0c820b22124805c961923020e24900b8001021248049a4866412c320810804b8e4b0c820424900bb9c96192302042490e3c549619040849215725a181021248049ae00259540a2124805896550c8849201003800961923020c40162595432081080802e4b0c930100524805c320810830920200b92c32212480802007
  | 7, 0, 7 => 0x2586410210100400e00258849201001358001904370424900b000960810808024d62586664081092402e000c82042012e121a2a1904084920200b9d896192302092017d312c32081092402e4b0c820424900dddc964604820424900b92c328604084025c725865fc081092402e4b0c918120824805c001904084042d00b12c320810924c4017
  | 7, 0, 8 => 0x79cd432081092402e4b0c822f62124805f4e19040849201243800961910804b80060012c32081080408c00000648c0801005432081092404012e3a94320810924024874c92c32212480400e4b0cc1010219e805c960810924b00126ba649619040840401725d1032081092402e1904085444900921c961904084934200b95572190408492017
  | 7, 0, 9 => 0x25ab032081080802e4b0c820d22124805c001904014420200b12c322e040849201725864102124cb802e000c820420200935896550c918104900ba94961910924020070c820a8212480802e000c8204249010058961910df0920100392c320810960025c725864112110804b8e4b0c820424900921c961910a88920100392c32460412404017
  | 7, 0, 10 => 0x2586410f61080802f430c820424900971c97800c820424900b8003208108309202625866fe212480400e002582026492c00589619bf020424900b92c3208108309201725d1032086c92402e4b7982042492c005c961910924ae01003864102124ea00248725ab032212480400e4b0c82042022b805c96192302042490ab92c32081080824017
  | 7, 0, 11 => 0x25a7c32460412402f1525864102124805c004b0c91810012e312c331404084920170000032080980802a4b0c8204249009d1d324b0c918104900b92c320810924030d7003cc32081080802c4b0c918104900801d324b0cbd8424900b92c32081092402b5725820424900935c4e00259181049009358001978020424900b12c33810408492017
  | 7, 0, 12 => 0x25864100510804b8e4b0c82042012e135c961904124b00130b92caa1904084923872595432080992402e4b0c8230e2124805d4a4b0c918104900b800961924804c2006c312c32081092402f6525864102124805c004b0c820040130b12c324604288920172582242591092402e4b0c820264901005c960802884920126b92c33160408492017
  | 7, 0, 13 => 0x25864102100972d8e000cc101021010058004b0c820433d00b12c326c043d8920170012c1013248049ac4b0c820424900e39c96c00c8849201003e2c9619040849201725bcc1021248049ae4b0c820a82124805c961904084938a00b8025819040840401625864a40810804b8e4b0c91810492b805c961910926660100392d58192302092017
  | 7, 0, 14 => 0x25864d8081092402e4b2a864102124855c96190404d444900b92c32860408404017258641021248082ae00258641013009718004b0c820420c24b320961910924020070051032081080802cc825864102101005c96f30c82042012e3a6496190404c92017000003208108082aa4b0c82042c224805c004b04014264900b12c32080992402007
  | 7, 0, 15 => 0x2586411211080802e002582042490a9358970404084920126b8003208108300401625864100524804c2e002586442020080189619040849201b1392c320824804c24d70012c324c0412402d9325864102124805c96190404c925700b800322e04084040162586410210100408e000c8204202009218960810924024d773a9496190404c92017
  | 7, 1, 0 => 0x45432081080802c4b0c820d24900935c961904084042d00b92de61904124026172582042490093490e002586410210a9719904b0c918104900b800961904084c4016004d432081092402c4b0cc10102100971d324b0c82042490ab92e4e1904084920172586410212485400e4b0c884925800801c96192e820424900b92c320810808b0017
  | 7, 1, 1 => 0xc82042a22480802e4b0c820424950805c9619040849201cb392caa19028849201725864102124e5402e4b0ca1810212b805c97940c820424900b92c324631820920172586410212495c2ae7625864102124805c96ac0c82042490ab92c320810804b848725864117b10804b8e4b041a4424900935c96190408492010d392c32090408492017
  | 7, 1, 2 => 0x8a92c1021248049ae4b0c8200a2101005c961910924020026b92c320810808024d72586410212480802e4b0c91810492c005c96190465c424900b80032082a084040160c820424900922cee000006410210100540019040858801243000961923124020060012c32460400802ca50c820424901005c96650c820424900b92c324604084c4017
  | 7, 1, 3 => 0x12c1021248049ac4b04084938a00935c961904420424900b92d2419040849201700294a4081092402c4b0cea4102100971c9619040841849013cb096190408544497000648c081080802d1525864102100971c004b0c820921530b0000019040841802525866080824804c2e4b0c948102101005c961902884920100392caa190408492017
  | 7, 1, 4 => 0x259181021248049ae4b0c820424900e79c9619230200a4900b92c324604124024d725864104900800a6ec825864102124855c969f0c820424900be74961904084920170012c320810804b8c4b0c82026492c005d324b0c820424900b80096190992402006a192c32081092402e4b0c820920130921c961904084920100392de6191092402007
  | 7, 1, 5 => 0xc82242dc1092402e002586442490a80189619040a0424900b92de6190421c920172586410212480740e4b798648c0824805c004b0c91810490e312c330410924020078a92c320824804c2e4b0c918102100971f544b0c820424900b92c3208bf884920170006410711080802c000012c1208248054961904084925700b92c32081092424017
  | 7, 1, 6 => 0x15432081080802d444a864102124805c960838884920126b92c32081092402de72586410050992402e19433c0102124805c96190404c920126b92c322124804004879412c32081092402e4b0cc98102124805c004b23024104900b00096082c88492016258641021249602ae4b0cbbc102124805c965504084925800b800ca190408404016
  | 7, 1, 7 => 0x2586498081092402f1525864424900801c960810924040126b92c322124804010d70006410210100400c00258648c08248558000004084040126a8009619041a49201625bcc32080992402e4b0c91a080824805c96c00c820424900b92c32089c084920172586410219b12402e00258650c212b8058961904084933300b92c330410924ae017
  | 7, 1, 8 => 0x12c3208248049ec4b0cc10101324805c960810924020026b800961910924020060006410210115c02c000c820420209005800ac0c820420200b000961903020920160012c320824804e8c4b0c820424900811c961904158424900b92c320802884921572595410051092402e4b0c82042490a935c965504084920126b80000190408402045
  | 7, 1, 9 => 0x258648c0824804e8e4b0c820424900d59c961904550424900b80096190404c92156
  | 8, 0, 0 => 0x2586410711092402e4b0c918102124805c004b0c820424900b454961904084920170006410212480802c4b0c820424900921c97440c820424900b800961904084921562586608081092402f2c25864102124805c004b0c820264900b12de619040849201725864a4081092402e4b0c8200a2124805c961904084920126b80096192302092016
  | 8, 0, 1 => 0x12c32212480400cc825864102124805c004b0c820920130b12c320810924ae01725ab032081092402e00258641021009719324b0c820424900b92c320810924020070012c1021248049ac4b2a864102124805c961904084920200b80000190408404015
  | 9, 0, 0 => 0x96190408492016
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
  | 0, 0 => 0xaccccf04800003fc3fc01ff0fc0fc0cc007e000014cccc32dfffffef0cc007dc0002b3333cd2000005b8bbc237c3f000fc03fe07f03f
  | 0, 1 => 0xac0ccf04800002b333309200000ff0cc007fc0003ff3ffcdff0fc05b0bb0037c3f014c0cc30df0ffcff0cc007fc0003f03fc01f80fc0
  | 0, 2 => 0xef0cc0079c0003fc33001f70000a47443dc83c0fd6feef0edfffc3cf0c00071c0002b333001200000530330037c3f03fe3ffc9ff0fc0
  | 0, 3 => 0xac0cc004800002b2333c92000005b8bbc237c3f016c2ef00df0fc000f33ff803fffc0fccffe07fffffffcc007ffc003fc33001e70000
  | 0, 4 => 0x10f33ff823ffffff333cdff0000ac0cc004800002b3f33cf200000ff0ccf07fc0003f0333fff8003fcf0f0fc71c38f3ff3ffcdff0fc0
  | 0, 5 => 0xff8ffc27fc3f03f33ffcdf80fc0ac0cc004800003fc33001ff0000efccc0079c000290110f120003cff8cc007fc0003f033001200000
  | 0, 6 => 0x53300f337fc002b233309200000ac8ccc2480000000c003200f03facccc0048000016e2ef00df0fc050c33f33603f02b033001200000
  | 0, 7 => 0xaf3cc0cc9fc0fffc3ffc1ff0fc0ffccc007fc00000fccc0007ffc05b8bbc237c3f02b33fc33200fff53f330fb7ffffd6e2ec00df0fc0
  | 0, 8 => 0x33ff80038f3fc3fff1ff0ffcffcffc27fc3f0043ccffe18ffffef0cc0079c0003fe3ff09ff0fc0acfccf3c83c00c03c03fe00f03f
  | 0, 9 => 0x30f0c000e3c0033c3c3fdc70fbe00033ff8003ffffc3f3f1ff0e3cfffffffc800002b3333cdb60db0accccf36db36c80000000dfffff
  | 0, 10 => 0xac0cc006c03603b03f001f00f80fffff007ffff03bf3f3fde70e3c03000fc01c00f3fff3001200000ff0ff0079c00033c3c3f1c70e00
  | 0, 11 => 0xfffcc0049fc0033c3c001c70e00fffcc007fc00014cccc3249324def0fcfc79c38f2b33fc33b6c24defccc007df0002b333001b6c000
  | 0, 12 => 0xcf0f00071c0002b3333cd20c002fffccf37ffc003fc3ff01ff0fc0ff0fffc4800002b0333c1b60db030f0f038e3c70d4e0cf08df0fc0
  | 0, 13 => 0x533330037fff02b3333c1b6cdb0ac8ccc26d83603fc3fff1e70e3cdf0f3fc77c3ff33c303c1c70000cf0f3fff1c3ffff3333cdf80000
  | 0, 14 => 0xfc0fc007e03803fffffffff0ffcffcffff7fc3ff003c000e00f003ff0ffffffc3ffd6c2cf00df0fc0df8fbfe77c3ff12c2c3f0c70e3c
  | 0, 15 => 0xfffff0cfffffff3c3c3f1c70c30cf0f0fff1c38fe3c303f1870c3c8f0c0fc41c00f16e2ec00df0fc000033ff863fffffff3c03fff1c3
  | 1, 0 => 0xcf0f0c071c3803f33ffcdfecff2fffffffffc0003fc3300120000000033ffb7fc0033c3c3f1c700005bcbbf337c3f014c0cc00df0fc0
  | 1, 1 => 0xaf3cc0cec4f63403c000000f000accccffc8000fffc3f3f1e70e3c53333ffb7ffffeb3333ff20000030f0f038e3c003ffffc01ffffc0
  | 1, 2 => 0xffccc007fc0003fff300ffff003fffccf348000033c3c3f1c70fffac0ccf069830c3ffffc33fff24d5b8bbc237c3f014cccc3296cdb2
  | 1, 3 => 0xffffffc7fffff33c3c301c70e00accccffc800003ffffc01fff240ffccc007ff0003ff3ffcdff0fc0ffffffffe03f03fffffcdffffc0
  | 1, 4 => 0xfffcc007fc000003c000edfffffffffffffffc0014cccc00dfffc0ff0fff07fc3f03ff3ffcdffcff2accccc26db36016c2ec00df0fc0
  | 1, 5 => 0x533000037fc0014dcccf6dfffffcf0f0f071c3803ffff3f1fffe3c03f00ffb603f03fc3f3f1ff0fbcef0fcfc79c38f3fe3ff09ff0fc0
  | 1, 6 => 0xcf0f0fc71c3803ff333cd200000000000025b36cb3c3cfffc70e3c000000037c3ff3fe3ff09200000ff0fffc7fc3ff2b333309200000
  | 1, 7 => 0x7003d803c0ffff3ff09ff0fc05b8bbf337c3f00000cff0000ffcff0fcfc7fc38f2bff300127f000fffff0048000033c303f1c7003c
  | 1, 8 => 0xfffcc007ffc0033c30001c70e3cfffcc007fc0002b3333cdffffffaffcc006dfc003ff3ffcd200000cf0f3fc71c3ff3fff33fffff03f
  | 1, 9 => 0xff3ff0cffffffd400cc00d80fc030f0c030e3c0033c3c3fdc70e3caccccffc8000fffc3fff1ff0000fcccc007fb0003fffffffe70e3c
  | 1, 10 => 0xfccff007e03f000c003f0c70e3ca474400483c0000cc003207f03fff0fffc7dc3ef33c3c031c70e3c03030fc01c38f2b2333c9b60db0
  | 1, 11 => 0x30f0f000e3c70000003fe00003fff0ffc07fc3f03bf3f3fd200000cf0f0fdf1c38fffc333c1ff0db0cf0c0f071c30c000003cc000000
  | 1, 12 => 0x43030fc31c38f232323c900000030f0f020e3c7033c30001c70000acfccf3edbf6cc000cffe000000ffcfff37fc3f03f03fc01f80fc0
  | 1, 13 => 0xfc0fffffe03ffc000cc00000fc0accccf24800003fff3c03fff041ffccc007fc00014ccccf6dfffffff0fffc7fc3f03fe3ff09ff0fc0
  | 1, 14 => 0xff0ff004800003f03fc0120000000030ff00038f14cccffedffffffffffc27ffff016e2ef08df0fc053333ff924fffff33ffcd200000
  | 1, 15 => 0x53033c237c3f03fe33001ff0000accffffc803ffffc3fff1ff0ffc000330c8003fffff333cdffcdb210333ff863ffff3c3c3f1df0ffc
  | 2, 0 => 0xacfccffc8000016e2effedf0fffcf0f0f071c3803fe3ff09ff0fc0003003d803c0febff33ff27f03f00c00f300000033c3cff3c70fff
  | 2, 1 => 0xaccccf35a4c93403c0c0e00f1c303f000001fc002b3f33ff20f03ffcccc007e00003ff3ffc9ff0fc0ac8ccc24800003703ec01d80fc0
  | 2, 2 => 0xfcfff007e3ff03fff3001b6c000fffffffedb36cbfe3fff9ff0ffc53f33ffb7ffffc43c0c0e08f043ac0cc006d8000043c0c0e18f1c3
  | 2, 3 => 0xacccc006db0003bc3f3f1f70fbcacccc006db36016e2ef08df0fc0ec0fc007803803fff3001f7c000ff0fffc7fc3ff3ff3fc01ff0fc0
  | 2, 4 => 0xfffcc007fff603f3333cdfecdb21030300863c70ffe3ff09200000ffffcff7fffefbfffffcd200000efcfcff7df3efbff3fffdffcffe
  | 2, 5 => 0xaccffffedb3ffeb3333cdb6c000accccc26db3603fffffffff0fc0accccf369830c3fe3ff09200000fccff004800003ffffffffecff2
  | 2, 6 => 0xfffffffc83c00ff03fc01f80fc0fffffc248000014fccffe4ff27f5bfbbffb7ffffff03fc01ffffff00000003603f014cccc32000000
  | 2, 7 => 0xff8fffe480000040ccffe083fffac8ccc26d836014cccc32493000ffffcff7fff8f2b3333cd200db2accccf36d83603f03fc01b00d80
  | 2, 8 => 0x3db7fffffff33001ffc000df8fbfe4000003fff33cdfffdb2fffffffda4c936b3333cdb00d80000000037b3fcbf33fc01fecfc0
  | 2, 9 => 0x533330c9040832b3333ffb6cdbffffffffc80c036b3333cdb6cd80033000c804c03401c00f6dfffffffffff37ffffc94c0cc3049024c
  | 2, 10 => 0xac0cc006c0000000000f600003fcf0f0fc41c00f3f03fc01f80fc053f330f927c93c40c0c02dfffffefcfcfc7df38f2b3333cdfffdb2
  | 2, 11 => 0x3f00ff8000003fffffffff0ffcaccccf37fb3fcbfffffff20f03fdf3f3fcf7ffffc000000000f03f533330c924fffffff33cdb6cdb2
  | 2, 12 => 0x37fc00081c100620f003fffffffc803ffeb3333cdb00000ffffffc480000003003cc06c032fffcc0079c0003fffffff27f03f
  | 2, 13 => 0xfffffffec03602b3333cdb6cc30ffffcfc4800001400cc00480240ffffffe7fffff2b333309b60d80fffff007e03f02bff33ff200000
  | 2, 14 => 0x303800070c00c0032dfffff00000ffb7ffffffffffcdffffc0000000001fc0fffe3ff09ff0fc0fffffffca0c106b3333cdb7fdbf
  | 2, 15 => 0xcfff0fff1ff8ffff3ffcdffcff2fffffffc800936bff33ffb7fdbfdf3f3fcf3cf9f6b3333cd26c032533330c9240902b3333c1200000
  | 3, 0 => 0xdf8c80077c0003fffffffffcff200030ff0003ef94cccc004932405330000124c0014c0cc00490240ff8ffc27fc3f03fffff09ffffc0
  | 3, 1 => 0x5bbbbceb7ffffc000cc3200024dfffffffc8000fc0000000000fffffffffffffff016e2effedf0fff000000037fff03fffffff693000
  | 3, 2 => 0xfc0ff007e0000040c0c020830415bbbbceb7cff37fffff09ff0fc0fffffffffff6cab3333cdb60db0fffffffda00903ff3fffdff0ffc
  | 3, 3 => 0xefcfcfc79c38f001c00f600f03fffffffffdf3ef8000cffedfffff533330c93fc9feb3333cdb60d80fc0cc007e00002b3333c9b6cdb0
  | 3, 4 => 0xfffcc007fffffffffffffffffc003f00ffb7ffffe32323c9960db0fffffffedb0003fff3001f80000ffffcfc79c38f0000000049324d
  | 3, 5 => 0x3ffffffffffe3cff3ff0cfe4ff356e2ef08dfffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeceef30102403ffffffffffffff0200007e28003c4c4433fbf6ffcfd00a87df40a03b3bbcc0409000a8aac201024003f402a0075028
  | 0, 1 => 0xeceef301024003b2ab88040900cfd00a871d40a03b3bbcc0409000a8aac20102403c4c4433fbf6fffff00a87ffc0a3c0bfd5ff8afd7
  | 0, 2 => 0xcfd00a871d40a3ffc02a1f7d028f57553dfefdbfc2a2ab08040900cfd00a871d40a03b00280040000000000000000003b3bbcc040900
  | 0, 3 => 0xeceef301024003b3bbcc0409000a8aac201024002a2ab08040900000ff578003f5c3f7fffe075ffffff00a87ffc0a3ffc02a1c75028
  | 0, 4 => 0x302ff57820bf5ffffbbedfff9280ec00a001000003b3bbcc040900fffeefb7ffe4a3c080001f8a000cfdf0fc71d78f03b3bbcc040900
  | 0, 5 => 0xa8eed30102403fbbffdffcafd7000ee5300024033f402a1f7d028cfd00a871d40a3d5d54f7fbf6fffff00a87ffc0a3c080000000000
  | 0, 6 => 0xf13ee5b7efe4a03b2ab880409000a8eed30102403c4c4433fbf6ff0eceef301024002a2ab08040900fee11a4ff29b5c0000000000000
  | 0, 7 => 0x11ee5b00d64a03b3bbcc040900fff00a87ffc0a03f7fffe075fff0a8aac201024003b046920406d7f13110cfefdbfc2a2ab08040900
  | 0, 8 => 0xff578003c53fffffffffffff0ecaae20102400c0bfd5e38afd7cfdeefb71d64a03b2ab880409000eceef301024000000000000000
  | 0, 9 => 0x30200000e280033f7fbfdc75fbe000ff578003f5ffffc3f1fffe3cfffffff81024003b3bbcdb6cdb20eceef36db36c80000001fbf6ff
  | 0, 10 => 0xee536c2364b003f95df08f96ffffffffffffff3f7fbfdc75f3c0fd00a801d40a3ffc02a0040000ffffffff1d64a33f7c3f1c75828
  | 0, 11 => 0xfff00a801d40a33f7c3f1c75e3cfff00a80100003c4c443249324dcfdfeff71d7cf03b04693b6c265cfd00a87df40a03b00281b6c020
  | 0, 12 => 0xcfdf0fc71d60a03b3bbcc040900fffeefb7ffe4a3ffffffffffffffffffff81024003b3bbcdb6cdb23020f038e2870c2a00200040000
  | 0, 13 => 0xf1300087efc0a03b3bbcdb6cdb20ecaae26db2483fffffffc75f3cffff1fcffffbff3f783e1c75828cfdfffff1d7ffffbbbbcdfca900
  | 0, 14 => 0xf02f0547e2b853ffffffffffffffffffffffffffc0000000000000fffffffffffffc2a28300040800cfdfafe71d7cf03f683a0075828
  | 0, 15 => 0xfff11acfffdbff3f7c3f1c75c38cfdf0fc71d78f03f783e1875c380fde0f801d60a02a00200040000000ff578e2bf5fffc06a3fff0eb
  | 1, 0 => 0xcfda0e871d60a3fbbffdffeeff7ffffffffffe4a3ffc02a0040000000ff57fefe4a33f7c3f1c758280ecaae20102403c084413f8a6d7
  | 1, 1 => 0x11ee5b6c6766800000000000000eceef30102403fffc3f1c75e3cf13ff5ffeffffc3b3ffde0409003020f038e28403ffc46b3fff6ff
  | 1, 2 => 0xec00a00100003ffc02a1fff028fffeefb01024033f7c3f1c75eff0eceef361934c3ffc46b3fff26d0a8aac20102403c4c4433b2c4b2
  | 1, 3 => 0xffffffffffffff3f7c3f1c75e3c0eceef30102403ffc46b3fff26dfff00a87ffc0a03b3bbcc040900fffffffff2bf5ffffbbedfff928
  | 1, 4 => 0xfff00a87ffc0a00000001fbf6ffffffffffffe4a3c4c4433fbf6fffffffffffffffc3b3bbcdb6cdb20ecaae26db2480002a908000900
  | 1, 5 => 0xf1300087efc0a3d5c44b3fbf6ffcfdf0fc71d78f3fffc3f1fffe3c0fd00a87f29b5fffffbfdffffbecfdf0fc71d78f02a2ab08040900
  | 1, 6 => 0xcfdf0fc71d78f3fffbbec04090000000006cb12cb3f7ffffc75f3c00000007efdbffeabff5e040900ffffffff1d7cf03b3bbcc040900
  | 1, 7 => 0xf57112cfefdbfc3b3bbcc0409000a8eed30102400003fd5e000fd7ffffeff7fffcf03f402a0075028fffffff81024033f402a1c75028
  | 1, 8 => 0xfffeefb7ffe4a33f402a1c7563cfff00a871d40a03b3bbcdffffff0fd00a86df40a03b3bbcc040900cfdfffff1d7fffffc02a1fff028
  | 1, 9 => 0xf13ff5ffefffffc084413f8a6d73020e030e284033f7fbfdc75f3c0ecfff78103f5fffffffffff928fee00a07fb8083fffffffc75f3c
  | 1, 10 => 0xfeefff7ff2bf5c3f402a1c7563cf57553dfefdbfc0440020035028ffffffffdf7efb3f442b1c7563c0fdf0fc01d78f03b3bbcdb6cdb2
  | 1, 11 => 0x3020f038e2870c0000000000000fffaaea7ffe4a33f7fbfc040900cfdf5fdf1d7bfffffbbedfffdbacfde0f871d70e0003b94c000900
  | 1, 12 => 0xcfd10ac71d58f03b3abc80409003020a020e284033f783e1c758280eceef36db36c8003fd5e000900feefff7ff2bf5c003b94c000900
  | 1, 13 => 0xf02ff57fe2bf5c003fd5e000fd70eceaf20102403ffc06a3fff069cfd00a871d40a3c4d5477fbf6ffffffffffffffffffeaba9fff928
  | 1, 14 => 0xfffffff8102403c0bfd5e000900000fe570003c53c4c4433fbf6fffffaaea7ffe4a02a2ab08040900f13ff5f924ff7ffbbffde040900
  | 1, 15 => 0xaa420002403ea80201fca0000ecfff78103f5f3f7fbfdc75f3c00011048001b5ffffbbedfffdba302ff578e2bf5f3f7c3f1fffeff
  | 2, 0 => 0xfdeefb01024002a2ab08040900cfde0f871d60a3eabff5ffcafd7f13551dfefdbfc3f7bbec0759280ec00a001000033f7c7f3c75eff
  | 2, 1 => 0xeceef3134ed340003c0e0001c30fd00a801d40a03f7bbec075928fee00a07f280003b3abc80409000a8aac20102403003e959c00f14
  | 2, 2 => 0xf02ff57fe2bf5fffc02a1b6c020fffffffedb36cbffffffffffffffff11acfffdbfcc0804020820410ec00a06db0080c08040238a0c3
  | 2, 3 => 0xeceef36db24833f7fbfdf7dfbe0eceef36db36c82a2ab08040900c00fe577003c53ffc02a1f7d028ffffafe7fffcf03b3bbcc040900
  | 2, 4 => 0xfffeefb7fff6ebfbbbbcdfeedb230201008e2830feaaab08040900ffffeff7fffefbffffffe040900cfdfeff7df7efbfffffffffffff
  | 2, 5 => 0xecfff7edb3fdc3b3bbcdb6c9200eceef36db36cbffffffe0409000eceef361934c02a3bb4c040900feefff78102403ffffffffeeff7
  | 2, 6 => 0xfffffff8102400003b94db08d92fffaaea0102403ffc46b24f726d0fdaaea01d64a3c0bfd5ffbffff00000007e29b5fc4c4432000000
  | 2, 7 => 0xfffffff8102400c0bfd5e082fd70a8eed36d2364bc4c4432493008ffffeff7fffcf03b3bbcc040d920eceef30102403c0bfd5fb08d92
  | 2, 8 => 0x5515fefdbfc3b00281b6c020cfdfafe0102403fffbbedfffdbafffffff934ed343b3bbcdb48d9200000007eb9bdffbbffdffeeff7
  | 2, 9 => 0xf13110c90448303b3bbcdb6cdb2fffffff934ed343b3bbcdb6c9200110008004402015400a1fbf6ffffffffffffffffc4c443249324d
  | 2, 10 => 0x6c2000000154560006d7cfdf0fc01d60a3c0aa909f8a900f13110c924c934c080403fbf6ffcfdf0fc7df78f03b3bbcdfffdba
  | 2, 11 => 0xfd00a80100003fffffffc75f3c0eceef37fbbfdfffffffe075928ffff1fcffffbfc0000001fbf6fff13110c924db7ffffbbedb6cdb2
  | 2, 12 => 0x7efc0a0c08140638a0c3fffffff8103f5c3b3bbcdb48900fffffff81024003b00280064020fff00a871d40a3ffffffe075928
  | 2, 13 => 0xfffffffed236483b3bbcdb6cd30ffff0fc0102003c084412482245ffffafe7fffcf03b2ab88040900fffffffff2bf5c3f7bbec040900
  | 2, 14 => 0xf03800070fc4c4433fbf6ff00000007efdbfffffffffffffff000000000d40a02a3bb4db48d92fffffff830a5043b3bbcdb7ddba
  | 2, 15 => 0xcfdf0fc71d78f3fbbffdffeeff7fffffff8102d143f7bbedb7ddbaffff1fcf3df9f43b3bbcc064920f13110c80000003b383c0040800
  | 3, 0 => 0xcfd00a871d40a3fffffffb6cdb2000fe570003e5bc4c0020493008f130008124c023c084412482245faaaac27f2a403fffffffffffff
  | 3, 1 => 0xfbbbbceffffffc0004412000245fffffff8103f5c00000000006d7ffffffffffe4a02a3ff5e040fd700000007efdbffffffffe4d3908
  | 3, 2 => 0xf02ff57fe2a400c080402082041fbbbbce934ed37ffeaba8040900fffffffffff6e83b3bbcd864d30fffffff930ad173f7fbfdc75f3c
  | 3, 3 => 0xcfdf0fc71d78f015400a0035028ffffffffdf7ef8003fd5ffbfffff13110c92dc9b43b3bbcdb48d92f02ee537e2a4003b3abc9b6cd30
  | 3, 4 => 0xfff00a87ffdbfffffffffffffff0fd00a87ffdbfc3b3abc9864d30fffffffedb2483ffc02a1fca000ffff0fc71d78f0000000049324d
  | 3, 5 => 0x3fffffffffff3cf13ff5ffe6ff7c2a2ab09ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 427 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 427 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 427 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 427 then wireAt i else 0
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
  | 4 => 9
  | 5 => 185
  | 6 => 386
  | 7 => 195
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe762c024c8d2403aaf4a1d67ae1f33bb7b623af979f2b01e4fec01a34a631f0826e26927
  | 5, 0 => 0x543401f4527cfa725230c21d50fc3ad750ad59214fe1b2b24e112ff04c26d8674b86bd1b4b6936264b17f9cc476ab54446dd184946c6d4634578363e4276f62341617ed93ff02e263ecc95ae3d89dfa33ccfb4e73893d60c360038f835ff14883500d9fc336922ac31e92a7e30dad80f2ed40f052e424fda2e308f082df37f8d2a8cd26426992057232558ed227c5e4220621f251fdd07e91f6db3321e99aa231cc025e81b9f5d4317da34131737434d1703541216eb96671614b66615c5e619146b5cba13fd57721299fcda11e1f31d11c791940f0d82a00ea8a6230e8e8ee10da802ff0b60a93c09c7335707f7b60a0766625a064baae50261044b01c368bb
  | 5, 1 => 0xaf845e5baf6e1f7fab89ecb3ab660281a837e302a717883da6e32794a52ab426a529e1a8a50f190ca438fb83a2281782a221b6d1a1024dff9df5e11f9cbc2a849b0cc6a098b329709756c4e7969f5dd595a9a5b294628cc193ec5d72931ffe5e900b09fd8e85a22f8d925c3d8c84248c8bcbd7bc8a6145eb8a3d0cff8656d85485bb7277857ff85383d8d953820893c97efcc6c27e4e38e67c1e41ac7af358007830d77474a838fd74a6c3a274716b2d742708c573d60f0672c90d2c729f9eb3717dd9f67138b920705829a86d0b3c216992f1fd6910f7ba67a393a86604659b64d3112c62e628a15e04075e5c93404c5b0ab1125a57806956ca433b55279483
  | 5, 2 => 0xfe03d50efd2cf50dfcde24c0fc3dc346fa3b41c9f9dc471ff7803f20f4dd8209f3b68d6cf331d9d6f023e706ee5d9591ec9ddcbfec887fa0e905009ae6f9b44ce6dd7b81e127240ee0f8ea4fe0837a4ce0296958df8951e4dbe2f0f6db5131cbdb02617edac04f84d8e0acbdd731fed8d5d8a153d5a1ebd1d2bd68ffd0314a8fd00fb979ce685295cd7935deca1c6e12c9d92ae2c9543534c8b3615fc8ae3f34c8a87b8ac855e0d8c762893cc6c862ecc62589fdc4acaba0c17a3eabbffc5a30bfa0dd4fbeae1fa5be5f4f58b8a3b440b85e936ab828a78cb702f73eb4601447b19528e2
  | 6, 0 => 0x1f04e6621d8947221d88e1d31d817d661d24f06e1cdca4e31cb5d6f71c05c4e21bb6f4951ae5543519251818191e9ec31914119e18fafcac18676f73185ae1601805dfcc1789bd0c1658ec5615a1e513156a170713b13c8e124c5a831246dfb811a82bf0112c6c6110f778180fb0eddc0f97bb250f86f6e30f39231c0efe0b3a0e0dbeed0d8a4f090d5922550d3259230ca8603b0c76b2fc0c42c18a0b3a14b50af5ddca0aef7d190a4b7ec00a30585f09d014470924f53907b059160766625a071ebcc60684a5df05b64b560567fa510524aa2c04a185c9043d2f150435b54104323c4e02d338cd023fab94023e59480206cbee01e32ce3003d46f10010041b
  | 6, 1 => 0x45eb319d456ec1d04557a46444f5d8144391de8d42d567a842b48aa9417c5d42417ae7e740fb2d0a40aa334b40617921405d83e23f3d9bc83f26a70a3e51fe3b3e1269b63dc87bbd3d9b28c93d7d0f9c3d2c4ded3ca896f23c3e87303c394efb3c1e400839df6066371fff313621d996355289e23548db4e35389f97341b2bc1340c055d31e72f5931c2f66d310d147d303ee06c2ecc80d72eb569e02d675eb62d61793f2cfd4cb22c5c49792c18000d2ad82ba3296764912849052c27ded55727aac05527954595272ba4ae2675e9362608ac4426057a5825c7d53c239e678022e8246721f40ce02189533f20d8c76720954fb32031019e1f6e331f1f511eb7
  | 6, 2 => 0x6e3726e26e13b8366dd672446db546b16cd0adc86c39e43b6aca056469904ec968bb602a6893032267fd9dd5679cff226539ae46642ae92c6373821a6211d3f66136b10660c081b7602cf47e5ff422a35f3c4a0f5f16df6a5e656a0e5dfe856f5bef837e5b9c4c025b9174b95b59c6745b540f715ad711ff5aa177255a5780695a395d335756509b57356a30571131445710933d555645e854791a4054351c9f53e8ec6f5375ddbd50fcb6f250acfd984fbdcc704fab41c94f5855754edcb80e4ed591294d1090324ccd68b54cafcb164c95027a4c5278d24bbe22794b7cdd514b225d2b4aee24184aaf9a9a4aac03c0489e4a1d47bdd13b4717e5ee45f52ae2
  | 6, 3 => 0x95826379933fd0109318db6d9309a0c392f9ae429180cfe58e26e5f78dbce6708cd07e758c7501948c0b847c8bc03b8d8b8016b28b34a47b8b02f4388a7a9a9d892fe56d88e6690687e6ed1d863ca6a3859109908577d88584fccbd1849041f483ed973883c8d69982b16c35824ee3cb824851608232c4c0820893c98182b7598052974e80493c247fca1c1d7c996a9e7c5882a07bb3936c7baeb68b7aafb96578fdc95c786dc403785e10f877b733fd75d3e5b974e52aef74a1e06673c9e57673b74bd972d87a347244ecfb721dd9db71fe05ed71e33d51717dd9f670a6f9f5705829a8703428a26fef8e606f88ac4c6f70acc56efc3bc76ef5db166ed02f1b
  | 6, 4 => 0xc0aa2054bfa0dd4fbe620193be3b4e52bcf80b4bbc3e4c92bb9554cdba680446b9720104b95ca3e5b8ab1332b7fe9d30b73f3a50b6def638b62e8f91b502f205b482ffe8b3e5c014b3dd60ddb3b19fc6b379ca08b2f80b7ab2a00218b2230bc7b0efa37eaea86b6badcd0e94ad2b6ba4ac5d7629abe64ae9aaf7ad3da9791970a976e80aa8cc5a0fa871aff6a8255610a70aed3fa6e386d1a5b4d102a5067f7da406231da3edd501a3a81e18a37295e4a2acc5989f2467fc9e71b9079dc4f2209d0621409d056ed49cd558919c963e4f9c36e8f49b0f4a7d9ac821149a9c282a9a4d5a239a104a2199760a0897e6f6239778f0db96ad4f2796689a06958785a4
  | 6, 5 => 0xfcd95d27fcba23bafc697111fb62f215fb16741ff9b6ab8bf8f623f3f7679c20f760f6a9f7003c3cf5ece40cf52b88e1f447528af36d449cf3544d99f2bd80eaf202beebf1e90876f1b681a6eff97d32ed36436aecb12c2eec41d777e8738188e3e204cee3d77857e3bfbaace2e8daabe2616bd3e24bfe7be0d17bb7df6e211fded3701adc43c788db7cca68db62b326da41df7cd9ea821dd91afd92d754ebcad70814ffd6ea99b3d6b9f4a8d6830cf9d43a869fd31fcf2ad228ce82d1de821acf4381d5cf352890ce785afdcda0d774cd0030facad7f953cab79fa6ca011952c911e78bc762f157c6b06b64c5be59adc406c3f6c32546b1c2b74169c1b1a64e
  | 6, 6 => 0xfdff4cebfdaefc54
  | 7, 0 => 0x3e51fe3b3d7b1e3a3d084ce73c5cd0913ba453603b9517d939a4d20d358f846f3567276734d1c21a31c2f66d2ee5f83b2cbbaac62ad2a9b42aa9504828f185fd2870704727ded557272ba4ae242a74e023a42b1a237a559e2315feea2232fccd20bd10b42029837b1c91f0b51c7f660e1bebd8d51b92f38f19e4b47719b15e681983ef5b196926bf19269d1718b98c20189246be1851019617c2485d17802805147be17a1444561113ec0a33122bc8a911f546a611c9fc59106602d20feca8e60f88aeee0ef521b50eccb7400d8a4f090d359d660c11c00d0ae68dfb0ac3db090a6f4d0e0a5133e109c8d28f07852a5a03490f6b02f5fddb0226ae27021cff93
  | 7, 1 => 0x8b3625d88b1d15ca8ac1d328857f377784d2c17584135e9583b31a7d831991368302b3d681d7164a80b18522804dee4d7dc3c7c37b7c8fb079ff8fe978ba6f2e77cbd18277b733fd76abcfae764d3db57545d43b73b74bd9703428a26ef5db166bf88c4169a97cd669904ec9690b0d3967e36ec2679e3ab86722ad006650e12d664a2e4d64bb1a68644d15206013f4555fecffb25eec2d245a910ab5560409b254bb11625310cae852e2f8d7527d3daf52652dd55164663950c1bb7d509cfade502e2e444fbdcc704f85907a4f1c75a54edcb80e4d26bb934c95027a4c50a0f345d1eda14541e84844efaef6448b584242a809fe417604ab409e09bb3f191140
  | 7, 2 => 0xf8ec2452f7679c20f46969daedacebaced6973f8ed36436ae9f914b3e5f93c5de5f2c308e45de151e2760958df1b03fdde7c5035dc851221dae1e332da5e734eda067d68d916e5cfd7ca020fd7c3a15ed7047ca4d6a4388cd43a869fd111535ad0e21cd5cedaf033c9ad816cc98e47ffc762f157c68acfd0c5ca4838c43bc065c32546b1c169a7a0c11b76cfc08ae272c02871debed6e330bebd2cbbb97ac3e0b9653685b93bfb01b62e8f91b0b62913af359018aba7945fa8845e94a6bea662a5ef21d7a55b949ea429100fa404d723a3dc3944a3bebdf8a38e18ed9c17a61a9bea8a5f9b4c7f4299d4553f9437159c9244de838ff96af68f8b65ae8c750194
  | 7, 3 => 0xfebb539efa359d84f9b6ab8b
  | 8, 0 => 0xc68acfd0c43bc0659437159c8ff96af68302b3d644efaef6448b58423d084ce7196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4104c201004305020100131042010005104201002510420100325002000035050201004000a20000400062000045084201004000e2000035100200004100220100059002000032104201003508520000311002000020104201002150020000505042010032504201004100a2010005904201004508020000351042010014090201004100e20100311042010030504201c435100300d821500300d440085300
  | 1 => 0x105002000000050101004150420100000121010041084201003405020100000021000004090200003050020000000c0100000000000100000061010014002201000000e1000000000000000000a1000000010100000009010100001041010000100100000000a101000000e101002110020000500d020000344502010041080201002510020000320502010031504201004008520000355042010051090201
  | 2 => 0x2050420100321002000025500200003150020000155002000020500200001050420100300c4200000585020100000c4100001400e201000008010100000d01000000090100001400620100215042010000084101004050020000000801000000085100004001220000504502010035500200000001210000255042010000006100000004c10100301002000000002101000010c10100000c810100000c4101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x202040810204080
  | 5, 0 => 0xa54514160499220447901e3468d1c3450c0e2c08a12203860a14203
  | 5, 1 => 0x18788873a0428a2a7039b1440893244881a1854c9824284972c3c90f
  | 5, 2 => 0x125020546108101860c0722883a12a8091d2a7c911181c897341498c
  | 5, 3 => 0x1e60212024851222052914e153151a2468a4a4c5122844b8c1005214
  | 5, 4 => 0xe4450512940891a0461136148871a1c10a0a3820a24489962a542a8
  | 5, 5 => 0x18306068a14485102454605425090a24a47921a58b97
  | 6, 0 => 0x2ab47ac74e5c37229db0f0ad56ad68cd6b26228c1218c17ae5ab15aa
  | 6, 1 => 0x82b56401ab082c58a9fbe5aadf3218f57ad24adaac2225e0a5aedab5
  | 6, 2 => 0x7235f2d58123ad5ac9f2c83184b16a61aac6b1624358d1f170ab16c2
  | 6, 3 => 0x5649f135934c3061066055b2ca312ad56af62fa53e931641a1eb5e07
  | 6, 4 => 0x58b0841588560530d63405829ab5a54572d58b560f81417ad9e2672f
  | 6, 5 => 0x253552d1afaa315eb4ab56931a9786adf31a6d29ad5a344c16ad56ad
  | 6, 6 => 0x5b62b8cacc578c5b5602c5ad160f6ac178c824162c58b4daf2905aac
  | 6, 7 => 0x82556be56aa1ac80d5ccc5ae67d31702c8a7d0d92c30f962c58b16cd
  | 6, 8 => 0x5ad56c678fa0ad575963e54b4d925a406b41462d92202ad135904aaa
  | 6, 9 => 0x58b4a89644979754d562d2e1560fba1ee2b5ab64255a558ac980d6ac
  | 6, 10 => 0x7c6082b1214c0dbcb1f2d6aaa7ac5b0098c58c16b098b1a9272b562b
  | 6, 11 => 0x2a298b5acb6fac5495a8d2ec96b51ab16ab6a421c15b5a64c2e4d8b5
  | 6, 12 => 0x1646
  | 7, 0 => 0x6ac5ac86359ab578d18b5730d8b560bd8ad54c59356ac58c85cc6b35
  | 7, 1 => 0x62c5ab162d66316ac5f465ed58b698c5ab162b563560bd8ab7cb5ac3
  | 7, 2 => 0x630d8b26ad58b56aae93e6ac58355eb18b16ad56346aa9ab16ac6b31
  | 7, 3 => 0x64ada316b1953c63598b56ac98b56ab1cb16ad56b56b318ab62d1cbe
  | 7, 4 => 0x5ac63316b318c06ad56358cd57b560be63562c5ab5730d8b172d58b5
  | 7, 5 => 0x62b184654d66316ad5ab16ad593562c60b5aca9ab05ad592b58d5ab1
  | 7, 6 => 0xc5aad
  | 8, 0 => 0x3562c5ab16ac5ab1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 99 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 99 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_672 : ∀ i, 672 ≤ i → i < 678 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 672 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 678 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496)))) (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576))) (range_split (range_split z5_592 (range_split z5_608 z5_624)) (range_split z5_640 (range_split z5_656 z5_672))))))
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
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1010 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 1008 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1010 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008))))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 404 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 404 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 28 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 28 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (1283768887301657856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 13]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126403__k10_aux

theorem PEqualNP.Outside.V_meta_126403__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1283768887301657856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1283768887301657856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126403__k10_aux.upper, PEqualNP.Outside.V_meta_126403__k10_aux.lower⟩
