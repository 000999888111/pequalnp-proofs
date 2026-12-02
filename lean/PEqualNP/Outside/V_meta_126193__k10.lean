import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126193__k10_aux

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
def goal_30 : Nat := 0xcc00f000cc00f000cc00f000cc00f000cc00f000cc00f000cc00f000cc00f000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xccccf0f000000000ccccf0f000000000ccccf0f000000000ccccf0f000000000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x4c0070004c0070004c0070004c0070004c0070004c0070004c0070004c007000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccccf0f0cc00f000ccccf0f0cc00f000ccccf0f0cc00f000ccccf0f0cc00f000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x4c4c7070000000004c4c7070000000004c4c7070000000004c4c707000000000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x4c4c70704c0070004c4c70704c0070004c4c70704c0070004c4c70704c007000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 12), (6, 14), (8, 12), (10, 14), (10, 26), (28, 12), (18, 26), (22, 30), (24, 26), (28, 30)]
def r1sG : List Nat := [4, 6, 8, 10, 10, 28, 18, 22, 24, 28]
def r2sG : List Nat := [12, 14, 12, 14, 26, 12, 26, 30, 26, 30]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [30906954550284]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf833ca8cda
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf43ffabfda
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 12), (5, 13), (6, 14), (8, 12), (9, 13), (10, 14), (10, 26), (11, 27), (28, 12), (15, 13), (29, 13), (15, 14), (18, 26), (19, 27), (22, 30), (24, 26), (25, 27), (31, 27), (28, 30), (31, 30)]
def r1sG : List Nat := [4, 5, 6, 8, 9, 10, 10, 11, 28, 15, 29, 15, 18, 19, 22, 24, 25, 31, 28, 31]
def r2sG : List Nat := [12, 13, 14, 12, 13, 14, 26, 27, 12, 13, 13, 14, 26, 27, 30, 26, 27, 27, 30, 30]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [34218525330444]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 30
  | 5 => 106
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd65ad71f110f734f08c3934f03f72e0e6e5b21fe0594b8cdf2d9123dd83cfb0dc0b2cfbcfcf22d7c68d69bac4227f65c13149269ca00da988857d068435f5c77d7316f67be870c77ab38851733e5e546a809aa967ab1ecd66327c18563f251d550642064e49ce8213690d0a0f8090410a5c76b5079a6613
  | 5, 0 => 0x9a15847992b4184b906efd64901814768c33a7a0887f5fa9870d1af5859478407f95d5887ddddbc87d7316f67c9da73d7a23c09a7016b4ff6e28a4d16c6f13c16aba946b65ba88e361d20c1a618213e05f84236f5e2e0e305da9503059ebe1ec599be9b2587a1417584d6a3b52b9fb644fb7294a4f6731104aa0e6ac49795193492843f74782c8ca472e25f7462958ee4290eeb934ade1b233337731320ec84b317f0cfc2f7dd14f2c4e578927b9bfe1273501e126fc623b266f74b72565d7d12515df97243cd3961cc7a99914f34778142c985d12b3f5a811346a120fbbc75d0e0ae49e0df3a9c50c5ebf740aef172a08669b7e079a661305cd3a89044b0fb7
  | 5, 1 => 0xffd187def4444d81f2c4d105f2b12500f2765820f14c2e50eef18982eea19148ebf95b37eba962fdea902df2e42ed18de05b7550de2a5e55d33acc35ce52c4face39eca0cd89c22acd39c9f0cd05042accb50bf0cc3f0898bf55ea1abdf3e4bbbcd21682b9fc9aa6b9aca26cb909db86b883f7f1b833ffb7b41bdfa3b3e5c1fab123b158afa8c772a9e72701a6eef8b6a3a4acb0a2aeaeeca09b4a5b9bc8334f9acea3769a9a4279
  | 6, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316c3e14ac6b98e8086b41bdfa3b123b158aacb8ff0a78f08149dcd98c6974979bd92b4184b922f5a4b7f5dffb97f26f0c77dae4e1262f7203659ebe1ec599be9b2569c8b90564c93562c35619126fc623b258c480e1f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000ff00ff00000088008800ffff0000f000f000cc00cc00aaaaaaaa
  | 0, 1 => 0xfff0fffa0a0a0a088888888fc00fc00c0c0c0c0cccccccca000a000f0f0f000
  | 0, 2 => 0xccc0ccc00000ffff00ffffffff00f000f0f00000f0c0f0c0aa00aa0055555555
  | 0, 3 => 0xf0a0f0a0fffff0f0cccccc00ff00ff0033333333ffff00fffff0000033ff33ff
  | 0, 4 => 0xf000f00ffcc0000ccccc0c0cc88cc880f0f0f0fccffccff00ff00ffcccc8888
  | 0, 5 => 0xf0fff0fffff0fff0ffffff00fcfc0000fcfcfcfcffffc0c0ffffcccccccc0000
  | 0, 6 => 0xffccffcc5500550033003300aaffaaffafafafaf44444444bbbbbbbb50505050
  | 0, 7 => 0xffffaaaafafafafaeeeeeeeeffaaffaaffaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8a0154513280414228040d204040c2051414229040c100f40c204e40c204d40cc2c0414228940c804041c1006414204040c204440c20404
  | 4, 0, 1 => 0xc2050414201b414229146870404642280414a00f40c2049414228e414228d40d428e40c2018414828040c25c040810164
  | 5, 0, 0 => 0xca023854370705157051ca41431e2021570728e595c1ca35650dc1c1394370704d5687280854370780050dc7ca015e0dc28e50dc1dd01400c204040dc1d16d431c20405
  | 5, 0, 1 => 0xc728d856a7072805a5c1e8015c1c1016569c1ca014370a027599c1ca015c1ca01550dc08a254370794050c508a015c1c06d65707291595c14728050dc1e4014308a0215
  | 5, 0, 2 => 0xdc1d7015c1ca006570508a015c14a02350ee08a01431c06e150c7291854370228050dc2808d6d0c7040572c1ca014372b2c050dc08a414370a42350c728e85437078805
  | 5, 0, 3 => 0x7051ca454370701b565c1ca0143707a0d50dc1cac54370741b57051ca395c14728d51ca02159437072b0500508a01031c1021514708a014370701850ef28085435072805
  | 5, 0, 4 => 0xdc28e8d5c14704050dc08a354370a3635707280594370704450dc1c101431cad215707290594370705050dc1cacd4372f28050dc20a01437072b250cc1ca015c14701b5
  | 5, 0, 5 => 0xc728085437072b450c7290854370ace350f71c1016d14728050dc48a014370201b50dc01b8d4370229150dc2918d437072b6579c4ca014370703550dc2803d4370228e5
  | 5, 0, 6 => 0xdc1f16d4308a04050dc1ce6d787072805147280854370735b5702280595c2808d650dc08101437010235
  | 6, 0, 0 => 0x370728e500370728d50dc1ca0166003702280500370a02350dc1c228060dc1ca02360dcec7280601c14728050f7707280600370728050dc1caa00600370729050dc1fa28060f970728060ee7072806
  | 6, 0, 1 => 0x31ca0215a4370728060dc1d328060dc14728060dc1ca02160dc1ca2c06f03707280601c1ca01650037070405b43707280678370728060dc1ca04060dcac7280600370701b500370729150dc1ca01b6
  | 7, 0, 0 => 0x37072805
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
  | 0, 0 => 0xe4f0700af8f8500a0a80ff500e0f00a0ae0b2e92
  | 0, 1 => 0x1f0ffa0e02a2a80e0fe0a4a04a7ae4a0e00e4f00
  | 0, 2 => 0xa4ae400aff07afff8f00e4500e4f04b0e904d16d
  | 0, 3 => 0xe0f02fff07a7ae0f8ff85851bff507fc5005f51f
  | 0, 4 => 0x180f8ff500a7a04a2ae01b0f8a7ae707007a7a80
  | 0, 5 => 0xe7f07fcfffffff8e7500e7fe7fff04fffe4a7000
  | 0, 6 => 0xffffc4816858518b7e97bbefa05064faf9b44105
  | 0, 7 => 0xfff92f6f97b7ef6faffafa500
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc4f3f00f3fff0c032080ff0c0c4f3fff8e432692
  | 0, 1 => 0x3b0c00061232080fffffc4824ff8e400612c4f3f
  | 0, 2 => 0xff8e400f3f00f3ffffffc4000c4f3f32692cd96d
  | 0, 3 => 0xc4f3ffffffff8e4fffff0071bff0c0ff0c00071b
  | 0, 4 => 0x3b0c0ff0c0ff8e4ff8e43b0c0ff8e400000ff0c0
  | 0, 5 => 0xc4f3fffffffffffff0c0fffffff8e4ff8e4ff0c0
  | 0, 6 => 0xfffffcd96d0071b326923b6d2cd8643279bc492d
  | 0, 7 => 0xff6d2f6fbfffef6fffffff0c0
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
  | 5, 0 => 0xf6a9631dee324607dc94bc9bd8f0e129c2e94eae989ce8d7922f5a4b8f9570a77f482aa17f26f0c77dae4e126782717155cfe0745193853b433f097021d848af1f16380d14e17f6b08417fda083a5e55004cc024
  | 6, 0 => 0xb762f0af8fd54a8734b0cb8f21a8620b202fbf56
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
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 4, 12)] (by decide +kernel) (by decide +kernel) low_54

def isoMv_55 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 38), (8, 12), (9, 13), (10, 14), (10, 26), (11, 27), (28, 12), (15, 13), (29, 13), (15, 14), (18, 26), (18, 50), (19, 27), (19, 51), (22, 30), (22, 54), (24, 26), (25, 27), (31, 27), (28, 30), (31, 30), (32, 36), (33, 37), (34, 38), (34, 50), (35, 51), (52, 36), (39, 37), (53, 37), (39, 38), (40, 44), (41, 45), (42, 46), (42, 58), (43, 59), (60, 44), (47, 45), (61, 45), (47, 46), (48, 50), (49, 51), (55, 51), (52, 54), (55, 54), (56, 58), (57, 59), (63, 59), (60, 62), (63, 62)]
def r1sG : List Nat := [4, 4, 5, 5, 6, 6, 8, 9, 10, 10, 11, 28, 15, 29, 15, 18, 18, 19, 19, 22, 22, 24, 25, 31, 28, 31, 32, 33, 34, 34, 35, 52, 39, 53, 39, 40, 41, 42, 42, 43, 60, 47, 61, 47, 48, 49, 55, 52, 55, 56, 57, 63, 60, 63]
def r2sG : List Nat := [12, 36, 13, 37, 14, 38, 12, 13, 14, 26, 27, 12, 13, 13, 14, 26, 50, 27, 51, 30, 54, 26, 27, 27, 30, 30, 36, 37, 38, 50, 51, 36, 37, 37, 38, 44, 45, 46, 58, 59, 44, 45, 45, 46, 50, 51, 51, 54, 54, 58, 59, 59, 62, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [69540873243660]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 356
  | 5 => 1228
  | 6 => 812
  | 7 => 254
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x247cfb982460dc8d24377e9623be5be523a071d62387ec1f233ab2da221945172196a99c209b8a091fbca5531f85869f1f6967941e62aa731e0226d11de8717a1cce85e61c91763a1c522e991a60a26b195b3e81191f1c0e18dafa86178b4a8b1749318416bdee8116b5183b15f725fe15b5327d1438dc0b13f70ab713eecf4a12db6987117995290ff544860ef2a4960ee1aff80db6d57d0da6c87b0d4c2a3a0d2b94400cbef7a70c04099f0c034a280ab6d3290a1bcc5709ab6da5099aef2a079e13db0798ef3e07643ee607005afc06cc2fc205f0b53c058dbec90562eb30050b596e04c4b596045a5990031f38e602c38f4202bb54fc0255d110014f9ee9
  | 4, 1 => 0x5e4f2af25e3d4d445e212e395dc630605b1d7e965a8aa3cb5a42a8cf5846a09e583e299b582a8193572fc2e156ebd879552d87fd544386af53987b9852b869435213dfd151659447509e2bcb4f8a02574ded95bb4db0d9ba4d56d9b74b9c22834b911cbf4b325e1e49c4796248a5994b487cfa784535215d438f3fc14353402a4311bab141e37a7540e1d9073f02608d3eb999d73e269d2f3d945d583c1622bc3b3395143b1776093afb7d043a2d84cf38e5190938c8f9fe38964b9e3817fcc3366e4a0b351b4cd0345288bd33645d653329603432fefcb63213d8ba3111bf852ee4c5442e8ca0b32d79e9c72d0850102a6d398829d20331264034a024922f5b
  | 4, 2 => 0x85ad2e23852d0aa784716cfd8465246b8442e52e8379c767835f007c834c10e882d9c04782d4d31182b956548292074a8218379f81de62aa817a7ec0817207bd7faa50247e1aae0e7e0646e67dff37e07de318d57dd14be07bfbc6e67bc61a667b62367c7ae3f9cf7a72da62788e3c2877eee547779daf557643d6f275ec84d6740c99e77363a47a72f0bf03723681d970ab87227016576b6f1524ee6d24d72b6ceb02366c9d0de16c871e4c6c39f9f96b4237696b3566cf6a69e5416919b17968e89af966f5318d666a292a6630543565cc704b65a64aca65900602657efbc0642594de640db12563d3dc30636ff84662482ce76218f72b5f00aadf5e714e47
  | 4, 3 => 0xb385a73cb317d1e8aff45225aead9ed5ae0c38efadcceb93aae8a0b2aacc81a7aaa31e5ea991ab0fa9449774a9287869a8b734b7a7d63eeda60026dfa5d481b4a5b12af0a5950be5a4e81adaa48436f0a43a2779a3c17c82a2401631a1afd772a1847887a06f58859cbd5bae9b665a939b2db9989b2937219b12436a9af6245f9ae5986e9a3ec7a399d7a6b397d798c797d4b28b9740e8719704d3fa94a8963194230f4192e1469b919a934b91361ac2910cc66b9092601a904d3c989013af3e8f4c17408f4c01b38f2fe2a88ef60db38e9229c98e03bfc18d3cd80f8ac3336388c1762a8874b758885542f3882a642187f5a06586fe3d2286ae70f8869e9f4a
  | 4, 4 => 0xe762ac96e655fa59e60a42f3e5b2ffeae5792af5e5745989e515470be5147c6ee1bb38c5e07d6256dfcc8ac6dedba002dea1cb0dde3de723dde6e49bddcc7cdadd963cd2dd57b79bdcbbcf4bdbce20d5db131bced96d1c16d8fdb80bd87567edd6c631a1d5f6cf49d592eb5fd55444fed4b6be4cd43d3038d1fe5942cee50912ce4fb4f7ce3e368dcd623e50cbf56220cba43d86ca4946d1c7fbac3cc7df8d31c76febd1c6a4b699c66787afc64b68a4c36483f9c34e4763c2b97f3cc256a45cc0be8ecec0b97150bfa9cb90be80d40dbd028914bc746b50bc584c45bbc83c3eb98c5663b912d898b7a3b2c2b751d32db69e6757b684cfdcb4a44b7bb453f3fb
  | 4, 5 => 0xffab95abfecd1780fea53c17fc182927fa783f01f9f6c491f93eab0af8e12c5ff8d435c3f7a59632f767abe7f6e3ff2df5887377f540c93ff4473611f3d93d2bf36ab131f2afb774f2484682f1cd433df1936e48f12f8a5ef02939fff01888b6ed08c0cdeb690b24eabcfd36eaa264f0ea85e3b4ea7df340e9b92438e9086daae8c54679e8ab462ee87ab33fe7b1aa0c
  | 5, 0 => 0xc4023650c0019390bf4caae0bd2178e0bc8ffb70ba050c60b306b750afc403b0ae7f2150aa9bf120a9950d20a3894420a01296c09bdcf4209b4af99099c18310992705c095d7be6093f89ee093b69e7092456e50910299008f536b708f4c60f08c0c3dd08c072fb08a5c899089e190607d29fb8079c23a707811d0d076971e0074d5ef6071ce5ff06f39fbb06eb657506dce16206bc46f8068c2cda067800b90658630e05f7dd3d05d8ebce05ca652b05a32d6305870e58053c3f9304ab53cd044359840429d3120416e37e03eaf8850355d2140301853f026b5714023cda53022cbb26020ac72201b917f4018ddede018dddf401575d2400c7929100c4c3bf
  | 5, 1 => 0x1a4510fb1a1751c61a05999d19e542f619a855d2199a1d53197790b11973ed79194d9563191b5856184139b818271b30180efa8b18059c5817cfa69017cb430417838923171ec94215b739a5158a52141565a4d3155355bb155342a81422c8ac140aeb7913eaa73913dfa9ad13c38aa213bb507c13b666fa13ac193112df581512d68a4b12bb473e1272a661126e91011268d806121d336c115e7d94115d32b0115ba4b91156b3611143bfab10fa83de10de81d4103275541016e9d61016d4490ffab53e0ff206040fd82de80fc0e0490fbc0edd0f8837320f5cfc5f0ee6e3a20ec2b1d00e7ef1380e4bdcd00dcaffa30d9711230d213aee0ca3b5de0c589356
  | 5, 2 => 0x24af2f312489755c247cfb98245a237524031c4e23c6bf55239f386423886aa6236eccb1236b28c3236268a123492f63232d1058231b243b230ae8c722b32f0722afdc4a2292baec227aaa08224f4b1d222508a7220c1fac219efc8a219140a52171faa320eeb1ae20db9c6e20ccc18820c186b32068dd9e205e256a205b9c95201490c91fb94d7f1f85869f1f11dc831f0b32121ecc25431ead8f8c1e9c0a5e1e757a7a1e6a68ae1dd7cf491dc9d98f1dba9de21d35884a1d290e9a1d243db91d0b0aff1ccbd0151cc5f2501c8cac7b1c5c70181c0850af1c01b73b1bf88c2e1bdf5d461bcf5ab51bbb5b041bb06b041b4da8bf1b099a391b014b401ae528b4
  | 5, 3 => 0x33d2ef4633c04a893314259b32bcb12c3270d3a2318dad9931386089312308a531067dda30c9728430bf24bb2fee30892fe9a45b2fcd85502f41a28d2ed750de2ed70b852e9d7be92e97be292e9422a22e7803972e3f4bfa2e3997ff2e18187b2e0213aa2de324052d23c1252ccc2f6c2cb010612cab276d2c9b42bc2c50dfea2c15aae52bdd625a2bd70e962bbd945e2b674a002b11d4f92a7d855c2a22a3e729db496f29c1e7b2298737982982074d29532eef28d0738528c23fd42849545f2815b09927db7a33271434f627095fd026d46b5a26a57be626708770264034a02615087a25fab09725b2ed7025b1249025736a462566179c254f098625423198
  | 5, 4 => 0x3eef740f3edd81ff3e59ac8a3e1fc5723e11a1e93dc06a453daf5c9e3d954a9c3d7972fa3d5c865b3d43743e3d24be2c3d158f103d1387cf3cf59fa73c751f543bec69ee3b8886043b3395143b1393663ae01f193adce5193ac477de3aba55ca3aaacca03a9e5a843a70f7ab3a5728f93a3c3dff3a3c1a243a0d13c139d6d3b9399bd41a3950ad4738f268d038e51909388089ad386e85583831c150381ca5c337824ca237586679374fa272373a420137110cc736deb5af36c5907136ad28dd3686f9033676923235d18d5e35a3c2a33579d9f7356f1e11356429f33531eb4d351b4cd034f4b29934b8099234b4ee2734468868341d012733e2a47e33db482e
  | 5, 5 => 0x4ba89a8f4ba72e2c4b8b0f214adbdb4b4adb7f024ab7918c4a2d284c49fdaccc49ea5a3749c2783b49be32f749b257b0494cdeaa48e38b1948d1f6de48a73685487a558a484b401d483abe6747eaa7a4478350a3476e36f1476480d446b2994746a53afe465e43b3458b8ea844d13aa744cc2bc8449fb541446ddebb446a10be43f380e9438451d24355c8644353402a4312fa4f42fb229942ba3f9c4225efff4220bdaa420c2b3141f3e27a41c72032419c80e6418443e641821eac417fb056416a5255412b59a140d9cadf40c8a2a240b9839340ac83974075742b40749e26405bda58403613234003e5063f8f42583f77036c3f2b8d7d3f199c383ef9a10a
  | 5, 6 => 0x5a3829c15a2693595a16df6759df37c559c88aa1591d827d58e54ce45846a09e5845f2a857de7dc65758f6985747cc755737acfb57155f2456f9401956c1a1df5682fb7e5663b8d1565dbdf556476b9f561f179455e574cc5595a4c0558190e25532cbb2552272e554a3626154a10dc1546a54835456ad4e53eca3af535cb3a452fdabb652d4146d529ce6295254db88519c881e51390125513739fd511ce21a50d35613502731254fda2bf34fd041464fc7c5ea4fbe50c84faba6df4f0909234ec8e6334e7595504e70cc6a4e5974c94e3d55be4df489db4dd20dcd4d7c9ae64d35a39b4d0c94964d0bc2944cc034b64c7729614c11ee204beef30b4bb8718f
  | 5, 7 => 0x66a50f16667dd28066783d6066755b3d6643fd8b663f2c1f6609ec0565e019a1655e4ba7655a2f38655275e464a936106470861763deaac2636f47fc62ff95086244ce67621d063d62077bbe6200e73261eb0a8d61bfd48561bb227161992fee614834ec60fb414660975d5c6084d1e16044c07b6040197d5febd42e5fa672985f6c9da35f69b9325f67cc375f1618455f08b9b95efb6bb65efb335a5e974f705e92bbe05e7349565e63dee95e610f685e52b2b35e4c86045e3d4d445e2d93d65d26c4b85cf42d775c98f36b5c7ff3ed5c76b1175c737f2b5c5a920c5c3096485c0a2b9a5bddee645bc742b75b5fd35a5b1077075ae6761f5a8dd91c5a8a7743
  | 5, 8 => 0x74db979b74db0c4e749c981a748d29777480cc45742b7c2f73987f8a737a8a0a7376fd027355f50373131918730e25fb72d8cdb27240cb7b71e147ce71c6529c71987de07145dcd5710241aa70f232f570e35b4c70cd1e5a70b72ec5705a9f11704faaec704d65396fee5d4b6ef3f5bd6ee80cb36ed07b556e99f5ba6e62760d6dc4fee36cbeb2696cb7da146cb4fef86cb1f9856caf4fda6c183c3d6c13d3846c10e5326bf6913c6bcfd07f6ba185e16b59ce216b24b5886b051e476a83f6ce6a53d2e06a46a7e46a37242a6a0153b269fc80c469f3fcf969d3404069c0167b6990190f694ce9696910899d682d7f2c6809f9f167d3363d67a008bf678eac0a
  | 5, 9 => 0x863d8d52863a0fee85f6d4e285d62c0485aa8f3985387a3085252c268516f83384fb20d984faab8684b3144983f245c283c5902c838e61d8836c07e3835c132e83332da382fa9d9a819061fe811e9b8a8118f7387fb264947f97ea167f9246f57f7942aa7efe16177ece2dfb7e23c0f17db256a87da32a9c7cf6cfb17ccefc5c7c5bcdbb7bcdbfce7bcc16487b8654e07b71f5d27afca1567ae0824b7ada4bdc7ac10c1f7a87372a7a8265be7a7dbcdc7a2353407a0fe2df7a0a662b7a097da079e585e379e4df0c79b02d9a79abfef579419a9178f161df78327e7d778d52eb77220afa76a5b08f759f40387586a2b2757f65ee7578c52d753ef038753a1ecc
  | 5, 10 => 0x8f4430bd8f122cbe8f0dfae88f099eed8f0504a78eae48d48e92fc418e893f598e8228e38e719b118e5a4ac08e368e6a8e2e1e398df666d68df367398dca3a4f8db793fb8dac93d48d4ac1e08d430efa8cdf46ab8cce1cbe8cb3274b8c85536c8c65854c8c25b0de8be589a98be386df8bb36fe58b81a5bf8b7581978b50e45f8ac9a5aa8ac09b568a65c1c08a63829e8a4367cb8a2bb6fc8a27c7258a016a4b89f83aad88ee477888ea5b8a88d0bd9588bcfd5988ab2047886cd9ab8868e67188534ce7882f117c87fae64287ead00787d6273787d10af287cb2d928797025887737038870f8c4e86edfbc186ea1dad86e966cd86c217c386bb87d28650a292
  | 5, 11 => 0x9c2a52ab9c12fb0a9bd099d49ba7b3199b9ab0659b36cc7b9b2b75019a93dc319a873c5c9a2db6709a26111799e9eea499c49857998d4b1b9960b46d993e5a78991eb19798c7062d98b1244e98206a7497f6fd7797ed576697e3cebb977fead1977667429735035b972fa0d996f8916d96e3f51c96b85f8196ac687596936168967e6908967293809665b33b960eaf9695bd91a39584e43d957185809569036b95609f41953cd6e49504425f9503aea194a05e75945893aa9433db0693b15c3e93587c4d92c23a42924467bf922e205091b3abcb91a26ba391978cc0918380c9913e87b990f3cb279090c672905840f1902131858fdf76408fac828e8f4c01b3
  | 5, 12 => 0xa67026aaa62ec421a62a9386a5b48900a5b12af0a5860131a547ce2ea52baf23a502512ca4f1333ca4e4167ca4c07300a45b91eea4552b0fa452beb5a4307f78a41cdc4aa4015b5ca3ce1b81a3b73a6ba3ae7d51a3664023a3217eada312d0c4a3114d82a309e06ca2ff1743a2dd787ba2bd9ac3a2a96910a272104da20e2c63a1b2df51a1a629f0a15e9c44a0ed6c27a0e2f757a0c89f74a07fb9e2a07f136da078f0499fe2981a9f5dca119f5764399f4962e99f480aa69f4253e39f28b8c79f2634d89f0cdf499eff823d9ece5d5f9eccf9679eb344109ea8fb5f9e7fcef29e0f4d1f9de913189dc02cba9d7dcb279d5c48d09d35cb6a9d1d012f9c2bed10
  | 5, 13 => 0xb284f1d2b259b500b1aca48cb19ed5e2b16b9f34b156cb41b1190665b06168cdb03929b6afe4f3e9afd68c7eafd545ccafbb5733afaf97daaf577349aec90feaae44bc5dae2cb114ad7c5d5bad78df97ad116e0eace54187acd027d5accd56fbac2e7bbcac210672ac064f66abfa5082ab9e14caab380c1eaae8a0b2aabf9f5eaa9fb087aa9cacf7aa397a2eaa393fceaa303758aa04922da9f25235a9a3d8e0a996dfe8a980c8f8a978e79da97890d6a9449774a9406f63a8ecc79fa8c7d3d3a8b44769a8b24954a863efe9a835203fa8190134a7f1b002a7f18cfba7ba573fa79fff5ca7567355a741e7baa70b0736a6f4f273a6e634caa6b20990a6a4fd73
  | 5, 14 => 0xc025dc4ebfcd3323bf9a1aa5bf4409e5beedc3e7bee2dca8beabb936be95698bbe90b757be8a405cbdc40297bd784f72bd3d3f3ebd2f838fbcb45dc5bc775008bc746b50bc6c5324bc6a6fc3bc3d0ba6bc2a3384bc28b471bc128dc7bbe338fbbbe168e9bbc64f9abb81e3a6bb1ac2b6ba9457b5ba71fdc0ba1266c0b9afeb9fb993cc94b94bc11eb903ac9fb8e2cf59b8840474b866cbd4b7ed4fceb7c24cd5b79d008bb747e261b7391ca1b6ca0fdeb6b549ecb69af209b6516602b631bd21b5662b44b530441bb52041acb51d5b53b50a0901b4ed8d33b4b1d0d3b434601db424629eb3f569acb3eba47fb3c9cf4cb3501dbcb333f0f3b30e0c50b2ddaf4e
  | 5, 15 => 0xceb1e16cce7bac50ce79574ace727a81ce31b9b3ce2c11efcd75c739cc66f519cc2bbcb5cc0f9daacbe63a61cbd74c21cba1eb65cb90af55cb9054d6caf32fe2cae4518ccad4c712ca8f4bf8ca8c3fa5ca87b377ca6b946cca034bcac9ba3a6bc8fcea89c8b62797c887d987c8781e68c8450b72c8373744c819d812c7fbac3cc7eed4b8c77ef721c73e3c54c70b138cc6de07ebc688263ac6717a8dc66787afc4b50ac0c481f6aac41e12c0c3ee833cc3cb2bb1c3982035c354b186c341cfabc338ec2fc2ae4d0bc2424986c2262a7bc1d8a1fbc1bf96fac1a76eecc1a2a94ec1438b02c11466e6c1135c88c0eb0eaec0c1c43ec0b97150c07f8f6dc057dbce
  | 5, 16 => 0xe05e923ae042732fe0315e93e0299dc4dfc3f010df555510df3c20dddf393605df081fdadeec00cfde935ae3de3d18aadd8ec2b2dd628e89dd584eb8dcc3ff1bdbe8512cdb9c6acbdb557661db4f8957dae156d2da64dcd5da55f49bda3d887fd9c2fbd8d9a30372d98926e3d9845577d94b13f1d942b47ad92542f9d908fc31d8e6cec5d85e7961d82c57d0d804e1f8d7fa9577d7e85a34d7e1835ad785094ad712fd3bd6e2ba9dd65423d9d5f85a93d5ef20aad5b1a282d449fd97d3bac173d2deb267d2944ac7d286ec22d23066ddd213ea69d1f6e089d19eff8dd168fe61d1639f8dd114a14ed1078502d035e743cf7c0209cf4f54f2cf0c6c0fcef04d04
  | 5, 17 => 0xf3022c34f301546ff2ba1f8bf27c8ce2f2606dd7f203ad49f1d5bc17f16b7acff16015f7f14b6e15f0e40d64f0e12a01f0282515efe005d7eef29a22ee9bc86eed9bbad2ed387e23ed04cc8fecf556f2ec0d09ffebe2c7a1eaef51abea9a6b14ea8cf1c5e9b36d8fe9aa5330e960bbffe9455784e9448ce7e91edaefe8e8ea39e8b759a1e8a1591fe88160eae821a209e81aaa02e7d68f48e7c00423e7aaa3b2e78e84a7e6926001e5f2de35e55172d9e5180d0ae4d883bbe49eaec6e499dd5ae4809f6ce4648061e43acadce3fc9b3fe341db60e33919f8e30fbb4ce2f39c41e2e3c9c1e2d5cea8e26df79ce1fc8d53e1a60bd5e1434a1ae1310e0ee10bce55
  | 5, 18 => 0xfdb1283ffdaaeb18fd113cd8fcf28e13fcc6997cfcb6937ffc5de3a1fc494e05fbe63755fbe29d5ffbaecc65fb3589e7fb23d564fa759a13fa74c8c9fa22186cf9b883f0f9af3c7df9a8ad44f995cbeaf9928fd6f94bafddf8fc4686f8cc65d5f8b9b7ddf89d0bd4f880ae27f86881ebf86294e1f85792a5f8404a31f840371ef819c7fbf8139491f80aded5f8094da4f7dff306f7c4be8ef77ce6c0f77c0f1cf733fed4f72e259ef7170c7bf7159caff70fbd22f6f97da4f6b28659f695df94f693b507f67856fbf5eea680f5804c3bf55f9ad7f555cc7cf5419c58f53f635af5257d4df517ed82f4f1e892f4d76c7df3bb9199f3aa0b0af3673cf5f366101e
  | 5, 19 => 0xffe4e710ffdb1e80ff942252ff810326ff28da61fee580a4feb4140cfea38006fe9c1e76fe0ecf02fe02b423fdfeeb4e
  | 6, 0 => 0x15236640146dd6781451a0bb14498cb91420f60a13dfa9ad13b2f0c2138fa7f91364651b12ded9d7126d3e39124e535f12095a4f1195ba9e114fe80510ec041b104494741016d449100f03530ff03ee00fdcff540fd82de80f791b6a0f3aa7360e78bffd0dffd9e80daa19410d8265b60d123d5f0cae59750ca4f57c0ca438170c40542d0b9e265e0b8b6dec0b591b5f0b1419d90acc3ce10abd54ce0a8c6c670a4b7ec009fa75a409edd58509c80e500995e03309213d850919ab4b08c78fb007146a8c070b6e2706b6b95906640e8a05a32d630548f506054425750484fbb604721a46045d85de03ce392c03c0dca0032dcf4702742a11021284da00ea61a6
  | 6, 1 => 0x23f9ca8823dda35a23d778cb23ca24ee23a8da94238c569423492f63230edd5722b577c8229a792722296eda2207dfc221d7edd521ae7062214a8c7820eaf1c520cb0aeb2031c7b41ff38b5d1fca54d31f992ff51f3600981f1007781ec4c6df1e35aa161dfc4fb01de8a87b1d7e9edc1d3d18831ceeaed11cce6e001c9b6c6a1c6068b81b520ef21acafc521ac9352a1aaedd471aa66adc1a5073b019e9842d1983663419835321197bf6e41950b86119230f0918e9619318c1d00d18bf2b1f185ea0b0185bdb0b185ae1601852d925185065c4182747ed1807907d17c3640317833217176408fa1698e87f163c5816163504951609248e15f70e18158908d0
  | 6, 2 => 0x3b2a790d3add39563ad7d8023ab7097c3a842e2239e1a61939df606637da3257376073a136fc8fb736de6b3b366ca8793638bf8135d4db9735b85fc935783cd9354f524534f982fd348bd0b83462a7733405d96e33fec38933dc699433d8dee633c91f573385f8263365154932e67dcb32a084863269a878323671ca322fc160321bff0c320ea9ef312461873111a79f30cb533530a3a25730070b532fef3bb52fe9a45b2fa72d392f7fb7612f5a29252ee471112e9422a22d833f682ccc2f6c2bc960ad2b9976eb2b5b5b652b44456f2b2108b52ad58c5f2abd24cb2a38abd728df3faa27bf8f032791efa126b8bfe52611ef1a26057a582498ee172444a142
  | 6, 3 => 0x4d5b29204d578b594cfd74e84cd0a1e54caa66034c6cbdfb4c0b12164c095b794ba72e2c4b225d2b4af79e0d4ab096b74a993d914a8d94b04a227d7549d82c034952ac1d492c588248f7640c48675f2848634b794838012c47af7d2a478350a3471ca4424626150045cc915f453abc134509db5844a584a4444ffcf24427b221441ed81443a1de0c439c615842835d0c4225efff418c96d4418443e6415492ce415018ac40f0aee440c8a2a2404e4e154045445a3fb8967d3f8f42583f313b653f11611b3f0cf5923ef9a10a3e6f2c4c3e6c2a9d3e3d243a3e12c7723d47782c3d4144473d2279493d1276b83d101f693cdd605d3cac3b7f3c6ac8df3c26b22d
  | 6, 4 => 0x5efafe985d7b68c35cea777a5c93f05d5c76b1175bf867955bc742b75b5fdde15a93c94a5a7c5aa85a3829c15a22c19f59c6fbbe58f72a6658cfb48e58c568a558c02ca0589b9a1a5896ffd4586211b3584840f35824f76e57ec45ed57c8899757a9876c5785626657498f2857155f2456ef509756d50a27561796ef557784d654efe2cf5463c9cb5457419e5450156b542d334c53b9c252538a35da537a65f85319cac151d25798518ce16f51682264515359085139012550ef751e50968e72507c18da5052b94a502db052501f633b4fe097ec4fcc0b1b4fc7c5ea4fbb1f9a4f7cb4024f2a1d814f2072f54e5974c94e4f84774dee43704dee2cd84d8440ef
  | 6, 5 => 0x760a35f075e2c01875bcbb28758c4baf757f65ee7544aef875300ff77474dda073e9230d73e0022c73cb755b73cb3afb735a32af730ae2ca724444817183ab2f70f232f570eec2e270971e917086eda0700a7c566e97bb3a6dd8543c6d4935986cdad1746c6f73a86be6cd216b38251d6a74f2846a5a9aa169adf1c2698e5c2069749347692810966910899d689eda766811ca1f67a1484c670fc65466c7c697665e116f6641f26465b5515a657a6ab26553fd0e6539ae4663bfb19d63626276631f464862c2cc59621d063d61b265a161981de06175c9e86140ae87610f89a960106435600bb61c5ff7ae685fc3e1845f9cc88d5f9c6bac5f5f8ad05f16df6a
  | 6, 6 => 0x90d037819092f702901397588fa592108d807e698ce6acb38ccae75c8c9cea248be97d318b34a47b8b2916358a66eac789e9d6fb88d60512889d724e883db463862a4a7b8602d4a385bc2eb1858a7a788575342884df1f288448624c83cc57d5839689f78387ea6a8341fbfc832e269082fe3e7481c7ede481c3144481a4c97381926527812efbb87fb665597f7ee6a27f52ea937f2b74bb7e43cc007e2e983b7de099b97dd729147dc47aae7d7cd2857d61f6a97d555cad7cad6ff57c3ff2747bebb02d7b4194be7afca1567af6f4c97a609e807976ef16790b1cc7790b09b478de672777e1df1177beac41766e19da765f52287646a40276209f127618693f
  | 6, 7 => 0xa274679ca25c133ba22d7051a1434749a128f800a0df635fa0842015a074b5ca9ff49e609f66dcf49f439daf9ee226ed9e94ac259e0c3f8b9df3e1309d90c4e69d90b1d39caa2fdc9c7c5f3f9c2645f49c1d67df9c18e74f9c187b559befa3ad9b291f3b9b28a1e69abb19f39aa647319a9ebd309a6d841a9a460e429a4263479a3ec00f99c7e27098fa85bf98d06eee981ed36096820c3b9681f928962d4419961e2851961e153e95ce1225956e98329540b03395253d289522500394fdc7509499110694852b0f945141fe938619d493517940934c35989333aa9c92de594d920a199591df64cd91d7069f91b3abcb9180cfe5916dc82d90ff0f8890e7a1bb
  | 6, 8 => 0xb7b5af83b796f8c6b764016cb751cb99b73314dcb72db5ffb6bbf320b692602ab574c2ceb5391c76b4814cd8b431cc96b3c56455b24eb1d4b221983fb1eacdeab1ea9483b1d15070b1352570b0ff77eab0c8cb06b05548c1b05116ebaff164d7af287401aeefafd7aee36e06aeaa0837ae2262aeae129a99adf67b8eada8a14fad19d481acbb4288ab380702aa281802aa0d300caa00195ca9bb98f1a99668eaa91426f5a851fff4a835203fa83117c4a8255610a7df078ca7d1243aa739f0e5a6ea49e5a694edc0a63e3cdca630ea32a547ce2ea53d40c8a52e65f8a4f197dea49191eba42d3b37a3f6d802a3e991afa353bf27a334fe9fa2efdb3da2d4afa7
  | 6, 9 => 0xc5dd4b76c5783282c577557dc544775fc542b189c4f06c52c455ecc7c4209afac406c3f6c34137aac3248b03c31a5444c305f009c2beb510c28e41b3c279894fc24a82ecc208815fc1e98dd2c1a49d75c1a42aabc19cda02c14046c1c12fd7fbc0c5fa01c0c020cbc09a803cc0448186c0429e40c025b034c0117962bffa6a97bec4682ebcf93822bcf80b4bbc3d6016bc0e880fbc0b9b99bbf26904bba7b7afbb759f36bb6ad0a4bb67b744bb40c648bb3bca41bb36f8d5bb06ecbabafd75fcbad7e657baa1a64fba81767bba816368ba760891ba61cd9aba211f50ba1b7fddb9bd3b66b9afeb9fb9720104b93a197ab937ea91b884954fb86f773cb7db279f
  | 6, 10 => 0xdd584eb8dd2cab35dcc3ff1bdc086171dbb519c3daf078c1dae8ae8edac2bee7da8c7f0bda2cc2cbda21f3f2d9f2ed8fd9a9e7d7d8d8429ed854acfdd82afa59d66cd2d1d5b1a282d42b4bffd3ca8f6fd31e7132d2e1f1e5d2b65212d25c2268d1c4b200d13c486bd0ed9b7cd09faf79cf6ae6fbcf352890cf190985cf0c6c0fcea7fa50ce521545ce4830facddbed0fcdbe368acd92cc51ccece49bcc2bbcb5cbfd5241cbc7cc3acbbe0a70cba65198cb582623cb4b1321caf7fae2caed5218caeacc85ca8d4ad1ca87b377c9dd4ff1c9c819a7c9c11a12c9173a0ac91612b3c8bad58ec8b2e356c8b07b0ac86de1dac8357b33c794af50c771e024c64b50be
  | 6, 11 => 0xefe8c8b3efa703a7ef9b4debef8cabc4ef7da301ef2d48a3ee188329ed9bbad2ed95177becfd23f0ece30ed3ecdbb7c8ecdb2a90ecbf0b85ecad07c2ec4f0149ec452a34ec41d777ec346d8bebef881eeb9e1ad9eb03f5d0eaee0d45ea783b0fe8a64319e83f8ab9e80c2e7fe7f2ae53e7aaa3b2e76fe1ace757a7cbe69f6bf6e68d0227e6291e3de607eb9fe5ee6b45e5a394ebe59a4bdce57408a6e4a97d58e46278cbe45a1c14e3ca679ee3856589e369467ee2ad5383e15d3e31e0bfa4ade0b0c46fe05e923ae05b4df9e0299dc4e00b05d9dfc63e4cdfc17260df6a3ae4df5d8e76df3b3481df081fdadea5edccde4c7d43ddf779c8ddebbd9adde3557a
  | 6, 12 => 0xff63888bff35bdd0ff0bd524fea5aa8cfe7895aefdd8bdbdfdd88395fdaefc54fcda23b8fc97cc12fc92a55afc02cecffbac1f95fb2690d7faecdd50fab05879f9f07f48f96f73d3f947fdfbf8e80ab8f8d39dbaf7897ba2f7751f32f7159caff6cea564f6b5bc52f67a57a6f5e2db17f5a7a612f557fc0df5419c58f4f64ec5f4a3d026f3d8f891f3c62a15f3835c00f36d449cf353e2dff27c8ce2f256a1e4f1d5bc17f0998700f0666687f0663f31
  | 7, 0 => 0x45d1eda144d38feb4488eff6400015073fd89f2f3f11611b3ed6aa253d7b1e3a3cec2ddc3a842e223a2919be376a4f693578c84e32ba0bc32ff00c9c2fd3ed912fc34c442f9bd66c2f474c872ee5f83b2cf45da32ad2a9b42955dcb1292e66d928f185fd24f1d90e240e55d523ca24ee2358f6eb225227cd21f40ce021da3c201dbf2e791d0c61251ae554351acafc521a28899f19e4b47719b15e6818bc18ae1780280516ed244d16629d12159b56a6141f8fdd13b478a212895f3911f546a611c9fc59114178570fb8102d0eccb7400de1f81f0ae68dfb0ae213d90aa88b7209d73f870935ca5609213d850801277906d9735906d33f740560448000f26ece
  | 7, 1 => 0x84135e9583b31a7d820172698128f3f3804dee4d7dc3c7c37b7c8fb07b5db3c97af95d157a5ac63378ba6f2e76abcfae764d3db57560ce0374c0030e7490fcab73ba132f739f2b39737651ba71e3fb2171631f67710ae1ed6d7b8cdc6bbf6b7e6ad5427669aa7b2b6986998d6874221a679e3ab86722ad00660e5a6c64bb1a68644d15206438425e6430b85d63ff7f4763d8096f628c80ec61b0ce8d6013f4555ed2ab605a9879b35a910ab55a24f22f557b785e54bb11624fd73ea54fd72b924f1c75a54dda5d794d2885244cecc0f04cd3f7294c88dd064b550f714b36c4a048e4e5c048bd6fe847c09368477294e6475675db470ecdb246f3f1d646e757da
  | 7, 2 => 0xc11b76cfc060a091c00c52d3bd15572dbc0e880fbb67b744ba2b822db97ac3e0b7aa7e56b72db5ffb5e0fc76b5c668b8b4800872b2383e46b19e29acb0316723b01efd54af99e6ccaf359018adf473f8a9bb98f1a99d0106a9536d8da8fc3611a837e8f9a7de7870a77db8c7a77550a7a6ea49e5a6bea662a59a5c9ea3bebdf89fe234919f439daf9a7f96a99a31aaa69916a4ca9839f57d97e41072976de83c975031b7967edfc894ea2150947f4d459353153f92a935379244de839242763791ffdd078fdd4beb8f6f46a38f0950aa8ed4acb68e82677f8cac4f718c97eb368c0b847c8b9a7c8c8b3625d88ac1d32885cf5b43859d96c684fccbd184d2c175
  | 7, 3 => 0xffcabaaeff0a3806fee14d72fdf4a2a0fcf71076fc327fb3fbadfa39fba0a51cfaa9c538faa3a2ccfa359d84f9392866f911b28ef8ec2452f69676b1f66551d3f3caa704f0b5a60bef8df1ebedb7d9dded6973f8ed1e51c1ecdb2a90eca0d884eb406b8fea5d0618e8a202a5e6a92132e6453d48e4763b1fe4386609e2e2b38ee1f09bdde1edd638df890945df1b03fdddb2f137dd44ebefdcf66048db27b5cbdae1e332d71460e3d6a4388cd6363344d41e6794d2784173d2598addd17c7a57cff609b7cf352890cedaf033ce16f6e3cdef810bcd52d7cdcbc270a3caa51a6fc93231bec66c1ee5c6676fc9c629c73fc5f96a81c3827a75
  | 8, 0 => 0xf9554771f92dd199d43a869fc43bc065c02871deba47a138b91fed18b749d50ab03b1c5f9ffe539c9437159c8ff96af68f8b65ae69742fbe62a89ff744efaef6448b58423ef2c9303e51fe3b3d084ce7242a74e0196926bf167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f000f000cccccccccccccccca0a0a0a0a000a0000000ffff00ffffffffff0000ffff0000cccccccccc00cc00aaaaaaaaaa00aa000f0f0f0f0fff0fff
  | 0, 1 => 0xffff0000ff3300000000ffff0000ffffa0a0a0a0a0a0a0a03333333333333333ffff0000ff000000fcfcfcfcfc00fc00c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa
  | 0, 2 => 0xcccc0000cc00000088888888888888880f0f0f0f0f0f0ffff0f0f0f0f0fff0ff8888888888ff88ffbbbbbbbbbbbbbbbbf0f0f0f0f0f0f000a0a0a0a0a0a0a000
  | 0, 3 => 0xaaaaa0a0aaa0a0a0eeeeeeeeeeeeeeeeafafafafafffaffffffff0f0ff00f0003333333333ff33ff5f5f5f5f5fff5fff8888888888008800a8a8a8a8a8a8a8a8
  | 0, 4 => 0xcccccccccc80cc80ccccc0c0cc00c000ffff0000fff000005555555555555555f0f0f0f0f0f0f0f00000ffff0000ff008080808080808080f0f0f0f0f0c0f000
  | 0, 5 => 0xc0c0c0c0c000c000ccccc0c0ccccc0c0bbbbbbbbbbffbbff7777777777007700ffff0000ffff00ff0f0f0f0f0f0f0f0f5555555555005500ffffc0c0ffffc0c0
  | 0, 6 => 0xafafafafafafafaf3333333333003300ffffaaaaffffaaaaaaaa0000aaaa00005f5f5f5f5f005f00444444444444444433333333333f333ffcfcfcfcfcccfccc
  | 0, 7 => 0xcccccccccc33cc33bbbbbbbbbb00bb00a0a0a0a0a0ffa0fffcfc0000fcfc0000fcfc0000fc0000003f3f3f3f3f3f3f3ff0f0f0f0f0c0f0c00000ffff000fffff
  | 0, 8 => 0xfcfcf0f0fc00f000ccccccccccc0ccc0ccccffffcc00ff00ffffccccffffcccca8a8a8a8a8a0a8a0ccccccccccc0cc00ccccc0c0ccccc000cccc8888cc008800
  | 0, 9 => 0xcccccccccc00ccccfcfc0000fccc0000afafafafaf00af00f0f00000f0f00000aaaaa0a0aa00a000aaaaaaaaaa55aa5577777777777777773333333333cc33cc
  | 0, 10 => 0xcccc0000ccccfffff0f0fffff000fafafafafa00fa00cccc3333cccc3333ffffffffff00ff00c3c3c3c3c3c3c3c3ccccc0c0ccc0c0c0f0f00000f0000000
  | 0, 11 => 0xfcfc0000fcf00000ffffc0c0ffc0c0c0ffff0000ffaa0000aaaaaaaaaaaaaa00eeeeeeeeee00ee00ccccccccccffccff00000f0f00ff0fffcccc0000cccc0000
  | 0, 12 => 0xf0f0f0f0f00ff00f5f5f5f5f5f5f5f5fffffc0c0ffffc000ffff0000ffa000005050505050005000a8a8a8a8a888a888aaaaaaaaaaffaaffa8a8a8a8a800a800
  | 0, 13 => 0xf0f0f0f0f080f080ffff0000ffc00000ffff0000ff0000fff0f0f0f0f0a0f0a00f0ff0f00f0ff0f0ffffccccffffcc00aaaa8888aaaa88008080808080008000
  | 0, 14 => 0xfffffafaff00fa00fafafafafaaafaaaaaaaa0a0aaaaa0a03333cccc3333ccccaaaaaaaaaaa0aaa0ffffccccffccccccffff0000ffff00335050505050505050
  | 0, 15 => 0xffffaaaaffaaaaaaaaaa0000aa000000aaaa5555aaaa5555aaaaaaaaaa88aa884444444444004400f0f0f0f0f0f0f0c07777777777ff77ffa5a5a5a5a5a5a5a5
  | 1, 0 => 0xf0f0f0f0ff00ff00303030303ff03ffffff0000ffcc0000aaaa8888aa8888885555555555ff55ffffff0000ffff00f00f0f0f0f0f3f0f3faaaaa0a0aaaaa000
  | 1, 1 => 0xaaaa8888aaaa8888f0f00f0ff0f00f0f8888888888808880f0f0f0f0f0a0f000cccccccccc88cc880000ffff0000ffccffffaaaaff00aa000f0fffff0f0fffff
  | 1, 2 => 0xa0a0a0a0a080a08099999999999999998080808080ff80ffcccc8888cccc88880000ffff00ffff00cccccccccccccc00cccc8888cc888888eeeeeeeeeeaaeeaa
  | 1, 3 => 0xfcfcccccfcfcccccf0f0f0f0f0fcf0fc0000000000ff00ffffffffffff33ff33ffffc0c0ff00c0003c3c3c3c3c3c3c3cf0f0c0c0f0f0c0c0ffffccccff00cc00
  | 1, 4 => 0x550055fffff0f0fffff0f02222222222222222fffffcfcff00fc00aaaaaaaaaafaaafabbbbaaaabbbbaaaaf0f0f0f0f0fff0f0cccccccccc0ccc0c
  | 1, 5 => 0xff00ff00ff00ff00fcfcfcfcfcfcfcfcffffffffffffff00ffff0000ffff00cc0000f0f00000f0f0ccccc8c8ccccc8c8ccccccccccccccc0fcfcfcfcfcf0fcf0
  | 1, 6 => 0xf0f0f0f0f000f000000000000cc00ccbbbbbbbbbbaabbaafafafafafafafafa8888888888cc88ccfcfcf0f0fcfcf0f0ccccddddccccddddffffffff00000000
  | 1, 7 => 0xccccccccccffcccc8f8f8f8f8f8f8f8ff3f3f3f3f3f3f3f33030303030303030cccccccccceecceeffffffffff0fff0faaaaaaaaaa0aaa0affff0000ff0f0000
  | 1, 8 => 0x3f3f00003f3f0000aaaaaaaaaaaaaafff0f0f0f0f030f030ffff0000ffff000f3333ffff3333ffffffff0000fffa0000ffffffffffccff00ffffffffffaaffaa
  | 1, 9 => 0x8888888888aa88aa0000333300003333ffffffffffc0ffc0a0a0a0a0a0f0a0f0fffff0f0fff0f0f0f0f0f0f0f0f3f0f3fffffffffff0fff00000000000aa00aa
  | 1, 10 => 0xffffffffffccffccf3f3f0f0f3f3f0f0afafafafafaaafaa0000ffff0055ffffaaaaffffaaaaffff0000aaaa0000aaaafffffffffff0ff00ffffffffff00ffff
  | 1, 11 => 0xaaaaaaaaaaeeaaeea0a0aaaaa0a0aaaa88888888888888000505050505050505f0f0f0f0f000f0f000000000000000ff1111111111111111aaaabbbbaaaabbbb
  | 1, 12 => 0xccccccccccfcccfcffff0f0fffff0f0f0f0f00000f0f0000ccccccccccccccff8c8c8c8c8c8c8c8c3333333333223322fffffafafffffafa00003f3f00003f3f
  | 1, 13 => 0xffffffffffa0ffa07070707070707070aaaaafafaaaaafafc0c0f0f0c0c0f0f0eeeeaaaaeeeeaaaa88888080888880800000000000f000f0bbbbbbbbbb33bb33
  | 1, 14 => 0x303ffff0303ffffcccc8080cccc80800000000000ff0000ccccccccccc8ccc8ffff0000ffff005555555555555055500f0f0f0f0f0a0f0a3333333333303330
  | 1, 15 => 0xbabababababababacccccccccccccc88cccc8888cccc88000000555500005555eeee0000eeee0000ffffffffff33ff00cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c
  | 2, 0 => 0x330033afafafafaf0faf0f0000000000fc00fc00000f0f00000f0f5050505050f050f00f0f0f0f0f0f0f0033333030333330305555444455554444
  | 2, 1 => 0xc0c0ffffc0c0ffffffff0000ffee0000a0a0a0a0a0aaa0aacccccccccc88cc000000000000ff00f00f0f0f0f0f0c0f0cf5f5f0f0f5f5f0f0ccccffffccccffff
  | 2, 2 => 0xaaaa8080aaaa8080aaaaaaaaaaffaaaaaaaaaaaaaa00aaaaf0f0f0f0f0e0f0e0ffffffffffaaff00bfbfbfbfbfbfbfbfababababababababf0f0f0f0f0f5f0f5
  | 2, 3 => 0xffff0033ffffb0b0b0b0b0b0b0b08a8a8a8a8a8a8a8a0303030303030303aeaeaeaeaeaeaeae3333333333333300afafaaaaafafaaaaa2a2a2a2a2a2a2a2
  | 2, 4 => 0xffffffffff03ff03aaaaaaaaaaafaaaff0f0f0f0f0faf0fab3b3b3b3b3b3b3b3ffff0303ffff0303a0a0f0f0a0a0f0f033333f3f33333f3f0f0f0f0f0f5f0f5f
  | 2, 5 => 0xffff3333ffff33333333000033330000ffffffffff88ff88f0f0f0f0f0f0f0ff4444444444cc44cc3333333333773377ffffffffffffffcc0000ffff0000ffaa
  | 2, 6 => 0xcccccccccccfcccf8888aaaa8888aaaaaaaaaaaaaa22aa2255555050555550500000fcfc0000fcfc3333222233332222ffffffffff00ff0fffff0000fffc0000
  | 2, 7 => 0x33333333333333ff3333777733337777ffff8888ffff88880000ffff0000fff0ffff0000ff8800004040404040404040fefefefefe00fe00aaaaaaaaaabbaabb
  | 2, 8 => 0xa0a0a0a0a0a0a0a4c4c4c4c4c4c4c4c55555555554455445454545454545454ccccccccccddccddf0f0f0f0f0f0f0a0f0f0fffff0f0fffffefe0000fefe0000
  | 2, 9 => 0xececececececececfafaf0f0fafaf0f0ffffaaaaffffaa00fffffcfcfffffcfc00000000000f000fcccccfcfcccccfcf5555555555555500ffff0000ffff00aa
  | 2, 10 => 0xffffffffffeeffeeff03ff03ff03ff03fefefefefefefefec0c00000c0c00000ff00ff0fff00ff0ffafafafafaf0faf0ff33ff00ff33ff00eeeecccceeeecccc
  | 2, 11 => 0xfafaaaaafafaaaaaffffa0a0ffffa0a0f8f8f8f8f8f8f8f8fffffffffffafffafffffffffffffff0ffffffffffffffaafffffffffffcfffcc8c8c8c8c8c8c8c8
  | 2, 12 => 0xffffeeeeffffeeeeeaeaeaeaeaeaeaeaf0f0a0a0f0f0a0a0eeeeeeeeeecceeccfafa0000fafa0000ffffffff333300005555000055550000e0e0e0e0e0e0e0e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x181c321b40581c0c1a403808320e40581c041940581c0c1840581c2e1640581810154018500c1340581c240c4058440c1040781c0c08405024100e40581c1a0c40582812084038180a0440180802004
  | 4, 0, 1 => 0x1828120140181c04294018440424414028120840181c4e0840581c4c0841281c0c24411820362240581c0c214018800408401828120d40581c0c1f40581c3c1640581c0c1d40e02c0c0540581c020c4
  | 4, 0, 2 => 0x11808022240581c103641a81c043440181c0c3340181c043240181c10314058c05e084058181a00408818100441281c0c0540581c5c084118081a22405820180040181c042d40588c0c2c415808102a4
  | 4, 0, 3 => 0x381810044038182c0440181c800840188c7e0840188c7c1b40181c0c3d40180832004050f0120841588c041941d81c0408401828103a4018e404084018e404164058180200403818103840181c04374
  | 4, 0, 4 => 0x581c0c3240e00c0c0d40181c044940188c104840191c120840181c8c244119142c0e401020542242201c2e0840581c0c2940181c04434058440c2440181c84084058800c0840181c040540581c82084
  | 4, 0, 5 => 0x2980ca40840181ca20840e1400c0840181c9e08411808322242701c04084018189a0040181c8c054018440408401844041640581c0c3740e1300c4b41281c0c0841281c0c1640188c0c4a40181c2e194
  | 4, 0, 6 => 0x781c100c40581c0c4942e81c04084018083a0040e1304c084038081004401844045c40181cb61640188cb43d4018181a5940581cb016411914105742b00c040d401954040d42988ca80840581c0c054
  | 4, 0, 7 => 0xe00c040d40181c8c0840181c8c16401828121840181c5a1b40181c045c40181c04604058440c0842f81c0c084058440c1640581cb40840e1305c0842f01c0c0842b140040840188c041340191c0c0d4
  | 4, 0, 8 => 0x3281c040843201c0c084018e4101b41c808100e4058e4040840181c046342b02c0c0d40181c0462401828122140181c481b403808480e40581c04244059540c0d41281c0408401850b46140181c4e0d4
  | 4, 0, 9 => 0x38181a04429818106b41581c0408403820180440588c0c1343501c2e084018e4040d40181c0a1b4038080a0e4058183a0040581c040540181c046940181c046840199c0c084058440c5c40e00c0c664
  | 4, 0, 10 => 0x1808480040181c047041588c04244019bc04084019bc041642e81c0c0143701c0c0840e0181a0e40e02c0c0d403818020440e1300c2443688c0c0841281c8c0840581c0c5c42e9b00c014018e404014
  | 4, 0, 11 => 0x393c100e40181c046140181c047541588c0c3d415850040842988c107441281c0c7343901c2e0843888c040840e00c1a0c40581c0c6340581c0c62401844101b408808100e405844040842f81c04084
  | 4, 0, 12 => 0x1281c0c0140181c101b40181c2c1b4038082c0e40581c041643b80c0c0d40e00c0c21401844040d4018080a0041281c0c0d40581c0c6840581ca20840581c480c40302000044019d8040541281c100c4
  | 4, 0, 13 => 0x1401c040840181c04124018e4047c4018e404194158500c614019b0040140181c047b4050ec12084019e8040840181c04734018440401401828122440581c0a0c40181c047942980c0c7840380810224
  | 4, 0, 14 => 0xe1300c0840e1300c16403918100e40581c8c0840e1100c0d4059d80c0540581c0c6143f81c0c7e40581c0c7542988c0c7d4058184800412818100040581c0c7041180848224059bc0c084059bc0c164
  | 4, 0, 15 => 0x1844041940581c2c0c40581c0c734058440c0141e01c040840181c8c0d40180810004018082c00401808108140181c048041588c040841588c041640181c8c734058440c0d405844100c4058180a004
  | 4, 1, 0 => 0x1918100040181c041940181c2e164428e4040841193c102240182812084018281216426018105940581c0c8442b130040840181c048340581c0c1244108c040843201c0c0d40181c8c014059b00c014
  | 4, 1, 1 => 0x1828126044481c0c3440e018108840181c0466401818108740588cb46140581810004058182c0040181c4c0840581c0c8041180810224118082c2240e00c0c054239300c0840181c047c40182410864
  | 4, 1, 2 => 0x181d201940e00c4c0d40188c043e40181c048f40181c0c4d429a380c0840181c8c8d401a30040842b00c0405403820360e40581c101b40581d160840581c0c83411808108a4018285e0840e13004084
  | 4, 1, 3 => 0x4281c040840e00c5c0d41588c046140181c021b403808020e40181d160140581c0401405845240840e1300c7540581d220840581c0c7c40181c1a1b4038081a0e40581c040d4019b1160140581c0c194
  | 4, 1, 4 => 0x1020000e405808100041588c101b40181c042140181c041d40188c8a164018e4049742980c469640181c041a40188c0c9540181c041840581c0c6640581d28084118181093401808101540184404104
  | 4, 1, 5 => 0x18081a0040581c0c4b403818480440581c0c8f41588c040d40e2640c0841d81c0c0840188c042c405a300c0840e1300c0d4018e4042442b02c0c0540e130100c44c01cb00840581d240840182036004
  | 4, 1, 6 => 0x1588c040144d81c0c0842980c109a40e1300c014
  | 5, 0, 0 => 0x5200c460604294c4a23031cd4a6721185c10a530188c0ca350188c04244ea8d40607010214a60311a8818a532f88c040852980d420604294c0623500214a69f1196010a530188d2424501a780c084ea80c0e0204015538030382018a031181c040d5
  | 5, 0, 1 => 0x298ac460630a80c1423031814a6030383418a5301828120850188c0c0153a94c0e06008394a6a6018081aa531193c100e52982c0e0600a94c0623011854a603118494aa0b1801c0c085298f0460604294c7823030594a60311808eaa2b11818489d5
  | 5, 0, 2 => 0x185004084ea94c06021b8a94a625118181aa530181c240c52988c480c07294c0623548214a60b1194410a53018440c10511818100411294c1623120314a6850381810a5301808482a501aa00e0604280c4607010054a6031802410a531288c100c5
  | 5, 0, 3 => 0x5680c220204294c06390325d438032601810a0303818c29d52980c0e060d294d5823030214a6030380832a530181c0c185158500c084ea88c0c08022754a6060683956a530188d540850181ca00204294c06060405540623030f53aa03038188c085
  | 5, 0, 4 => 0x2980c46160da94c0c08150114a60311a2c10a53118082c0e52980c468b0b28ac0623010214a60b118082ca530181c3c1652980c46b1042870464c030214a603038183aa530181c020c52e88c0c084eaac15e232a021560035794810a5301ab85e085
  | 5, 0, 5 => 0x29818100007280c0e06042d94a60b0302000a530188d6a0c50581c0c0807280d680606a754a623260b810a530188c047952980c0e0610a94d4c03031994a6031181966a5301ac80c0d52988c04081128700606040354a6251181802a530188c101b5
  | 5, 0, 6 => 0x188c0c5c4ea94c06bd042f140e06040393aa53018e40c2450188d76084ea82c0e0604275416070302048aba05818102a52980c0cb915294d7006040a94a603030216ea53018182cb7529a14460612280c4602040014a60311808e6a532e818102a5
  | 5, 0, 7 => 0x29b08460604294c5623030355820b1181810a5301820180052980cec0606ab000623010054060b0382018aad0181c040850188d7e084ea94c0623032f94a62b1182018a530188c0c2c529974468b0428700607030214a60311808f6a530188cb08f5
  | 5, 0, 8 => 0x2980c602f04294c06062e0a940607040313aa536208c0c0852988c0c7007294c88230430d416230382018a530588c0c7050181c040815280c465a010214a6030303400a531408c040850182c0e0606a94c0623010494a60311a4410a530181c5c085
  | 5, 0, 9 => 0x1a82c0e06042b24060703091400031c8081082511818109d5018c0460204280c460630b214a623030218ea03038181a9d501828460204282c0e060401541623038181aa440181c040852980c460663294c06c5040314000303808488030a018c29d5
  | 5, 0, 10 => 0x29a98980612294c0606008014a67f11818fca530588c0c7550182c0e0600a94c465804339456232d0213aacd0181c0c0852980c46120b294c5623030054a6031181998a23030901c9d52980c0e081b282c460612275596030381810a5301b280c085
  | 5, 0, 11 => 0x588c0e0600aab406230109140007030200885312818102a529a980c0d07280c0e02048214a6a6058181aa530188cb4cf52988c0c6107294c06233803140607010202ca530188d280852980c46940b28700623030914a60b11818c2a5311818ea0e5
  | 5, 0, 12 => 0x188c101b1b280c462406275416072801810a14030201c9d5298186e2a07282c2806042754a60b030dc54a000181c0405429818482a07294c0623170914a623230201ca5305818482a50181c0c014eab400607030214a60b1191810a030508c12085
  | 5, 0, 13 => 0x2980c465810aab44606040114a603118906ca5301819aa2a52b00c0e0204294d4c03068314a6031198418a531181810d452988c0cd369294c06233a831406230380832a530188c8c7355682c2206042b240607030154a6030390410ad10181c0c085
  | 5, 0, 14 => 0x298f04602042b5c4602040394a603119181aa0311808109d50188c04164ea80c1606040015ae0b1180810a030a020189d52980c400604294c0637060a94a6031203054a530188d240852980c46920b280c4602040894560b1181810a5301b580c085
  | 5, 0, 15 => 0x2980db60604294c06020b0a94062301021b4a530181c0c2952980c46166ca80c0c08002754a6030881848a5311818e60e501aa00e0204282c4606040014a60b11818e6a030a0181a9d51588c0c084ea8ac46060b2754a60311819b0ad70188c101b5
  | 5, 1, 0 => 0x5682c0e0604280c46066fa754a623033781ca531e08c1208529a98060610a94c0623230054a6230403044a5315818102a500070060606a14c06066aadd4a60311a49baa533508cb00852988c2c0c07294c060606b714a60b1185818a0311968c29d5
  | 5, 1, 1 => 0x2988c0c0870280c0e0217821416070302054a001281c0c0842988c0c1207294c06230120d4a603119cc18a530588c0c1256b80c460206a94c06061b8354a664118181aa53118181a2256008c0c0107294c066c0309140614030053aac00588c0c015
  | 5, 1, 2 => 0x508c0c0807282c14230302140003088081080311818e09d52980c0ce3152910160703021406232d0216ca530188c10e250181c0c080da94c0607030c940e06010201ca530588c0c84529b84060606a800160703091016070300810a0303a4004085
  | 5, 1, 3 => 0x2980c46922e294d0a23030595ae031180802ac00188c020c52988c0c0111288cb408072754a60311b9c10a531a81c0c34529ab8120807282c465a0427550423030213aa537301810e552982d5c0904294c0602042dd560af03020d6a530188dc8085
  | 5, 1, 4 => 0x188c0c754ea94c060676021416070302410a53018e40c0852980c46eb0b294c06390305941607030202ca530188c2e1652980c0c7015294c5023040314a603118b9d4a530188c240c5018500c0874a94c0607030dd4a60311ba018a534288c0c085
  | 5, 1, 5 => 0x2980c0c0878a94c0623011f140607030081aa000581c0c05429910465806a80c14230403154c03030353aa0311818c29d52980c460878294c5023030355de030381810a530188c0cee55682c460612294c0623010654a60311819daa0303808100c5
  | 5, 1, 6 => 0x2b02c0e060428000607010590a6031189810a533908cb00852980c0e0602a94c0606308a94a60311819e4a5301818ea2a50188cb40d4ea94c06ae04835406061b8a93aa030508c0c0d501818482a4ea94c0623030754a623261602ca0311918109d5
  | 5, 1, 7 => 0x1828460600a82c46060427541623030593aa5301be410f856480c0e060b294c4606043dd406070300802a530188dec08529910465800a80c0e06043d5416230302044a5301918102a5298a15c0904294c5023030054a60311bd010a537988c0c085
  | 5, 1, 8 => 0x2988c0c347e294c06237d8595f4031181810a1c0188c0c0850e00c46060b294c06072c0594a6a6260182ca0311968029d52980d5c0900a88c0c0811275560af11820e8a530188c0466529a98880606a80d5c0a04821446060b0393aa530188c7c0c5
  | 5, 1, 9 => 0x188c2c0c4ea94c06237f0215ae030102054a5303020542252980c46fd00a94c0623170214a6060b0a81ca530188c5c1652982c0c1615282c46060436940623031cd3aa5301aa0120855680c460204294c06140309155a03118082ca534488c0c345
  | 5, 1, 10 => 0x2988d160807282c0e06178214a60b1182036a0303008100052982c468b04294c4606418394a6030381892a530588c0c835298f0460606a94c0606398a9456230300810a5301818110252980c460880a94c0623034014a60311819fea531e08c100c5
  | 5, 1, 11 => 0x2980c0c0d15294c1606042dd4a6035702074ab001abc0c7852980c464646a8ac460204275488232c0213aa00058440c0842980c2c0c1528a04606042754a6030303608a530188c0d0350188c0c124ea94c0623040d94a603118586ca5311820360e5
  | 5, 1, 12 => 0x298a00c0815294c0623418314a603118091ea5301818242a52980c220604294d5c3c048214a603088182ca0357024109d5298f0460600a94c06230313540623030053aa530181cb40856000c0c0115282878230302140623030220aa53030216e0e5
  | 5, 1, 13 => 0x2988c040d07294c9c07030214a60311a2c1aa530188c820852982c460206a9a80607010214a623030641ca530588c0c1950581c0c0806280caa230102140606040016ea530188d201952980c460683287016070302140003039181085322160102a5
  | 5, 1, 14 => 0x6b80c46023e294c066c030214a60311c202ca53019b00c1655680c46022e280cb408152754ac031180810a530182018b752982c469104294c46063e0394a60b11818f8a0311808110756b80c46020cab000623458054060a0302054a530188c1a1b5
  | 5, 1, 15 => 0x6582c0e0604294c06230086d4a6032a8181aa530188cb42452988c040107294c0623458054a6031186418a530588c040150002c0e060b214c06a8178214a6038481848ac91281c0c0850188c0c082ca80c0e020406d4a603030356ea030a01c0c085
  | 5, 2, 0 => 0x29974d80604294c060600add4a623031981cab05788c0c7d52980c720204294c4694040394a60b11818cca532b00c0c0d52982c469404280c460651a754a6031181852a534288c040852980c467c06280c1406048214a6030380848a0350818109d5
  | 5, 2, 1 => 0x2980c470c042ab4162303059406230302216a5301a80102a52980c285a0428ac460630a75406070300832a5301818110a56801c0c0807280c8e23030214a603118185aa535300c0c0550188c04614ea80c0e060b82147823030213aa530188c04185
  | 5, 2, 2 => 0x2988c0d0f04294c06233303155823030213aa530188c0c3252980c460210a94c06060e8014a603038080aa538708c0c0852980c465824a94c7806040a9406060b0a93aa5303818100452980c280686a80c0e4c010214a60308818b8a035a01c04085
  | 5, 2, 3 => 0x2980c460609a82c460204275406230320d3aa980181c0c0852980c460688ab2406070102145623030216ca534c08cb00852988d240807288c0408070894a60b11a4810a0303808100d52980c469406a94c0710030214a65d0381810a230300810225
  | 5, 2, 4 => 0x181c040800a94c0606418a94a60311a5002a530588c0c8f50181810b74ea94c0623034494a63b1181810a1c0188c0408529a98980204280c460659a754a6a60302110a532b1400c0852980c46061ba80c46080da7544602040393aa0311a2c109d5
  | 5, 2, 5 => 0x2980c469206a94c0607031714a60311ad46ca0b2a88c0c0852980e280604294c0614030214a6030a0182cb130188c040852980c101b15294c0408150394a6034582054a536d818100e52982c040815294c4606478394a6036b02018a531181848045
  | 5, 2, 6 => 0x2980c469200a94c06060c8a94a6b22601810a530188d1e0c56680c460204280c46063e2754a69b1181810a530e00c0c0d51588c0c0d4eaab41623031714ac0b1181810a03118081a9d50188c0c194ea8ac4608062754a65d1181848a531181a2a0e5
  | 5, 2, 7 => 0x188c0ccc4ea94c461206039406230380848a530588c240c52980c220204294c0623034594a60f1181810a5303818480e50188c04014ea94c06063e0a94a60b0381848a5311834180e52980c0cbe15294c1623068314a6030103454a531281c0c085
  | 5, 2, 8 => 0x188c720204294c46020c8394a623030601ca536580c0c0d529819d808072b440623010214a60b1180832a530588c0c185298e40c0807294c1639030215ae851180810a532208cb08f52980c0e0631a94c0607031894a60b1185c2ca2b11818029d5
  | 5, 2, 9 => 0x2988c020c07280c0e06040114a60b1180418a1c0188c0c7552980c040115294cca07030214a6281181a2eac90181c8c08529a9898063aa80c460633275406232d33d3aa23031841c9d56b80c720204280c46940427541623031853aa530188c321b5
  | 5, 2, 10 => 0x2980c471806280c4602043a5446070302008a530188c5c7556000c0e0204294c16230307d4a6851182018a530181c0c6855d00c460204294c0607120314a6230f0581ca0b039300c08553070060606a94c16230f059416b40381810a53019b004085
  | 5, 2, 11 => 0x3902c0e060428000e020403900623038080aa530188c300c52980c46068ca8001607010210a6a6018b81aa534288c0c0d52980c720806294c4a23030914a623030841ca5301818cc2a52981c0c0507294c1623030854a6034a02054a530581c0c055
  | 5, 2, 12 => 0x2980c46068da94c0607010594a6031180852a0311a48109d52980c465a042b240e06040394a603119682caef0181c0c0d56482c0e0604294c0623044694a6038481810a53018e40c0d50581c0c0806a80c4661062754a6031189c10a000181c101b4
  | 5, 2, 13 => 0x2988d3258042ab44602040394a6030347454aad0588c0408529938460604294c0609044715920303818e6a530188c420c529a14460600a94c06070283143823030201ca530188c042d50e02c460604280c0e020b8214a62b0381810a53659400c085
  | 5, 2, 14 => 0x181c3c0204280c460647a75592030382018a5301ab8121850000c0e0206a44c1623030214a623170201ca530588c5c0852980d240815280c460667a754a6031c81802a0b03818100150188c8a060429fc16070302155a031182036a030508c0c185
  | 5, 2, 15 => 0x7d00c4608062870062304031406070102032a5353130100c5118181a0e4ea82c460606a754a6031181866a2b03020549d56480c0e0606a94c5023030854a6031180864a530188c1031511820180e4ea94c06237b03541623040313aa0301020549d5
  | 5, 3, 0 => 0x2980cde060b294c100c1503954c030380810a000181c040142988c0c081c294c0623010dd4a60b0403054a5301ab8122152980c0c8f1528700623030354a623040d81ca53531300c0d52982c46081b294c0623034794a6351180868a5301a780c085
  | 5, 3, 1 => 0x1288c0e0604294c06237f831592030381802a530181848005298181a2a07294c0623170354060b0381848a53058181a2a54e00c46081b294d4c99030214a60303818e0aad0188c040d5298ac460612294c46060447d4a6033781810a031281c0c085
  | 5, 3, 2 => 0x299c4460604280c46110102140607030913aa531408c5c0852980c0c08902b404606040894a611030201ca0303808103450188dce084ea82c460703091560af4701810a530188d283452982c220604280c460d0627544606008393aa0b11818029d5
  | 5, 3, 3 => 0x2980c0e0630aab406230100540639030213aa530181c0c75500070980604214c5614030214a6230302008a53118182c0452980c464004280c4612062755a20b1181810a1c0188c0c0154288c0c084ea94d4c4c030054a603118187aa530185004085
  | 5, 3, 4 => 0x2980c0e4604294c47080b0394a60b3601810a532e88c0c0852997446060b294c060d060a94a6033b0180aa5303004540e52980c462e00a94c1606008a94ee031181810a530188c04055298f046060c280c46020ca7540623030613aa530188c1a365
  | 5, 3, 5 => 0x1588c0c087aa80c461e0b2754a6030903054a5301818112252980c220806294c0606028015800b0381810a5342818102a50182c0e0602a80c4601062754a6031182242aba0588c0c085000ac460204214d7023030214a603118486ca5336018100e5
  | 5, 3, 6 => 0x2980c460221a94c0623034914a603118046cac901818100050188c0c214ea80c0e0602a7540606308a93aa530188c2cc352980c041915282c4607030154a603088181aa5301818302a529c8c460604294c06232102140003010200080b1181810e95
  | 5, 3, 7 => 0x6000cd80600a94c0606108a94a603360181aad70181c040850581c0c1704294c0e060408940623038082ca0392818109d52981c0c1607294c061e0b0a94a6033602018a530581c0c1652988c0c2907294c88230b8214a60b1181852a5301804182a5
  | 5, 3, 8 => 0x2980cf406042c9c06230302140614030913aa530188c044950002c0e0606a2240607030214a6031181944ab001abc469652980c0e0639a94c0623034994a60311afc10a530188c8c245531300c084ea800160704031138030381810a53018440c015
  | 5, 3, 9 => 0x2989446060b294d0a23031f1438030302054a530188c2e1952980cd80600aca40623010214a6230302250a53018500c6152988c0c3207294c06070b0314a60b1181864a530188c520c503020540e4ea80c462e0427541606040a93aa0b038780c085
  | 5, 3, 10 => 0xc140904214c46061208955a0b118181aa531588cb40852988c0c3707294c50070302154c0b0381810a53018b8102a50002c0e0600a14c1623030dd4a6030381824a53018e40c7c55682c4608062ab40602040a9580030381802a531288c0c085
  | 5, 3, 11 => 0x581c0c081a294c06232782140606068a93aa5311c2010575018280e0604294c072c030214a603118c818a530188c0d2b52980c460895280c16110302140608060a93aa1c2208c0c0852980c460631a94c88072c0215ae031180848a03118206c9d5
  | 5, 3, 12 => 0x2980c463706294c06232882165a031180810b2d0188c04165018440c084ea94c06081b0a94a614030201ca531a88c680c52982c280604282c4611030214a60311819aaa1c01818120850181cb4084ea8000607010650a6651181810a532208c5c085
  | 5, 3, 13 => 0x299300c0882280cd806042754a6281181848a031181c8c0859880c460604294c0606268a940606008a93aa0011808102242980c46065aa94c4606028394a60b118180aa53018181aab50188c0c6100a94e6023030214a72f118225caad0588c0c015
  | 5, 3, 14 => 0x18e40c0204294c0607032014a60b119602ca53018500c0d5298ac460604294c5623030594060a1181848a5311818113352980c0d0615294c061404031406070300848a530188c11325299104658122ac006af0426955a031180832a000581810004
  | 5, 3, 15 => 0x6b82c0e0604294c4602040114a60311968c2a0311818529d529b2c160606a82c4607030594143b1181810a530188cb61652980c0c0800294c06060b0014a6030302102a0311968489d50182c0e060b294c0623028314a6035702448a53119602c0e5
  | 5, 4, 0 => 0x2983c460806294c4606248394a6031181a68a530588c0c49501850b4084ea94c066c4582140607030080aa532e88c040852980c280600a94c06230337d416070302008a530188c0ce352980d8a0604294c78070302140607030213aa03038182c9d5
  | 5, 4, 1 => 0x2980c0e0641a94c465a04039406070116010a035701c040852982c465a04294c06239a8314a6821181810aad05818102a55d00c0c085ba94c50232c02140623030c93aa532f08c0c0852980d680206a94c0623031c140614034353aa5301818522a5
  | 5, 4, 2 => 0x2980c462d0da94c0606190a94a60311808b8a033b01c040850188c0c374ea94c7823030914a6562601810a0311818269d52980c0e080da94c0623248314a607010201ca530181d160851a88c0c344ea94c46069b0394a60b0380810a532f88c0c085
  | 5, 4, 3 => 0x18500c084ea80c28060b2754a6031181a70a53018186e2a529a147206042cb41623030214a6031189c1ab2d0588c0c1652980c464604294c0623230594a635030d054a530188e6e085119140c0807280c0e02040014a6a6018181aa530188c0c615
  | 5, 4, 4 => 0x29cf4465804294e7a232c0594a60b1180848a530181c0c7c52988c0c089e280c460602a754a73b1181810a539d88c0c16529894460204287006230312d4a603038081aa530181c0c1952980c46069d294c06232d03540623010206ca039c88c0c085
  | 5, 4, 5 => 0x18c00e0204294c0606122dd4a6030301454a030501c040852980c465a00ab5c0623010594a6641181810a5311818102252988c0c1611280c2206010214a60311a402ca530188c113e52980c461697294c06231206d4a623010901ca530188d16245
  | 5, 4, 6 => 0x2980c461606294c0607031994a60311808d2a530181d280852980c460234294e8023030214a60311c7818a031181a2c9d5299fc46061a294cca2301021406232c0593aa53018186eb752980c0e0200a94c0611490214a6a62801810a530188c113f5
  | 5, 4, 7 => 0x2982d680606a94c4608060114a60311d0c10a531408c0c085298a046060b294c0742030214a6031181824a5301ac8120852980c460674280c460624a754a606044881ca533508c2e08529870980604294e8206042ad4a6032c05854a530188c0c7b5
  | 5, 4, 8 => 0x2980c0c4915294c0607490214a65d1182018a5311818108a52980c040800280c0e02040394060a1181810a0b03818b00850182846060b282d5c07030214060b0380810a53118181a045298ac460204280c0e06010594a644119602ca535a0181a0e5
  | 5, 4, 9 => 0x188c0e080da82c0e06041f94a60311a5048a532b00c0c0551181c040807294cba23030354a6031181a8aa0b1181c04085298d446941a294c062303511406072d81810a0311968109d55d00c040815280c465a0b2754a603570242ca1c0188c4c085
  | 5, 4, 10 => 0x2980d180604294c06068c8a955a0b11a4810a2b03818109d52980c0c37a3a80c460686a754a6031181a8ca5311818b80e5298944646042b00ba23030054a6cb2601810a530588c0c5c5059d80e0604294dcc030303540607010213aa030380810245
  | 5, 4, 11 => 0x2980c4606a4a94c1607040314a603038191eac10188c04085299b8460604294c06232c0654a6032d02054aa60e1300c0852980c472406280c0e06042dd4a6230300408a530188dfa0850188c0c0843282c0e06040014a6035a03418b4811818109d5
  | 5, 4, 12 => 0x2981c0c0d07294c06232e03143803118b810a530581c0c0d529a98982e04294c0623011c1406070302296a530188e9408529974460600a94c0e08060394a6030346c54a530188c0c3e5
  | 6, 0, 0 => 0x29d34062303021960af57024100e6583995e06043958a74c0188c0c0860014c7823030214a6030302054e560000c46060b2754a60311818b02465800d5e06718a98a6035708c0c2465838406af030358a60303020182a6582bc4606043818a6031181810366582bc46060903996003578186e0d6
  | 6, 0, 1 => 0x2982d682303021960285788c0c0d62980c460604011960035788c0cee65800d5e23033b5992530188c8c0865800d5e067602180053018182c2a55800d5e23758598a6031801c0c0865800d5e06380a9960285788c100c65800d5e23173a9960035788c240c66b94c0623030598a6440188c0c8f6
  | 6, 0, 2 => 0x5800d5e063a8a9800530188c101b5299c81623030219600357ab8120d60014c460204039400530188d160850014c162301021400530188c0c8352980cba2303021960af11930b01666014c0623010218a60311c200c0862988c9806040398a60b119300c086581115e232c0358a6b411818100e6
  | 6, 0, 3 => 0x2980c46020b8219600357be410f860188c0c084eba5960af1181810f762980c464c04031800530181810b752980d682304031960035788dec0862980e9c23030219602857ab8120866494c4606040399de530188c0c0d66494c1623030218a6e60188c0c0862988c0c08068398a60b11818100d6
  | 6, 0, 4 => 0x2980c4608068318a60311a640c086582bc46061a3f19745301818102a60014c0623030654a62303020020e65800d5e237d8598a60b1181810016299fc162303021960a6579300c1662980c0e0604039992530188c0c7362980c160703021960a6222bc0c0d62980c464c030358a6035a08c0c0d6
  | 6, 0, 5 => 0x2980d682303005992530188c0c0d65800d5e2317021960af03058540e65800d5e23170598a60311848100c60014c0623031f14a60311878040862980c0e06042758a60303818102466494c0623040318a60311d3c0c0d62988c0e06040398a60311818482960014c0623010354a60b1181c0c086
  | 6, 0, 6 => 0x2980c4606120c98a6031181c100c62980c4a23030218a6a60188c040860014c0623010054a60311820020c62980c475003021960af1e08c0c0d66094c062303021960035788c110165800d5e2303401960035788c0cff60188c0c6104275960af1e08c100c62980c464c030058a6031180810196
  | 6, 0, 7 => 0x2980ea423030058a60311808103462988c0c08072ad96003578181a2a65800d5eae040e9800530188c0c6650014c06234a0214a60311818122165800ea223040318a60303818100566494c0623030058a6031181c0c0d65800d5e16060a98a60311818480e62980c16230309196003578181b046
  | 6, 0, 8 => 0x188c980604275960035788e1016601ad04606042758a603039400c0866014c4606040398a6030a018109d66014c1623030218a6035908c0c0862980c4607030059604457960102a65800ea623030219602857818102a65800d5e06090a9960af570f0120862980c4606122758a6350181c0c086
  | 6, 0, 9 => 0x29cbc0623040318a6031181aa80866480c4606042758a60326018102a6298ac0623030218a6035a018102a60188c0c0806a7580623030213af56000ac4606042754a60311818b01662980d5c23030598a6350188c0c2465800d5f09030918000311808109d55694c061103021800530188d24085
  | 6, 0, 10 => 0x2980c0c08068a98a60311818100060182c4607030218005311820180e56014c062303035800530588c100c50014c0602040a9538530188c0c086582bc460633039960af11a50100e60014c06230323d4a6033b08c0c08629a980623031d59ae530188c040862982c46060b821980530188c100c6
  | 6, 0, 11 => 0x582bc460687821980530188c0c0165800d5e233303195a530181c0c0865800d5e23030c9960035788cb0496582bc7806040a98062303818109d62988c3c06040398a60b118780c0860188c0c0800a759925301818102a60014c460606839400530588c0c0d529a240623030218a6031181810fc6
  | 6, 0, 12 => 0x5800d5e23030dd8a6440181c0c0860014d0a23030214a60311878100c60014c0607030914a60303818040865800d5e2303445800530188c1a0c529a984606040398a60303818102a62980c465a030218005311818020e529a98162303021800530588c0c0155800d5e234a0358a60303020022a6
  | 6, 0, 13 => 0x14c062300831560af118191e0e65800d5ed604031960035788c0d1260000c460630a754a60311968109d60014c0623010654a62303020680e60014c0623030614a60b11818103460014c0639030214a6031808c0c0862980c461e030358a6030508c0c0860014c062309031560a65781810886
  | 6, 0, 14 => 0x2980c4606010918061411818109d62980c46061b8a9800000181c040842980c46081a0318a60311818482a60014c062303085400530181c0c0552980c461e030058a6a60188c0c0d65694c062303091800530188c3c1652980c0e06048218a603038181016629a980623040318a6031181810296
  | 6, 0, 15 => 0x2980c46060437196003578197c2a629a980623030058a603118182c0e6299580607030218a6030588c0c1660008c0c08072754a60311818103260002c460604275560af591300c08600324060703021560035788d1e0c65800eac23030218a603aa88c0c086299100623030919800311818109d6
  | 6, 1, 0 => 0x581115e232c23d8a6031181810bc62980c4608060d98a60311818122466b94c460604039960af11848180e6002b40623010214a603118182c9d66b94c1623030218a6031181ab00866014c0606040a98001c0188c0c085ab94c0623030218a60311818102260014d4c4c03021560af11834180e6
  | 6, 1, 1 => 0xc460606a756b2530188c0c0862980c460604369980530188d160862988e100604039960285788c0d176582995e4c031d58a6e10188c0c0860000c4608062754a60b1181810046582bc46060c039960af033b0100e60014c0c0815039400530188c5c0850014c1606040a94a603118186e086
  | 6, 1, 2 => 0x298a0062303021960035788c300c65800d5e23034658005301820182a52980c46060430d960a601abc5c0d6582bc4606108399600357818cc2a6ad14c0623030219600357a50102a65800d5e238c031800530188c103656b94c062304031960035788c5c7560188c3c0604275960af118782c0e6
  | 6, 1, 3 => 0x5800d5e23108318a74d0188c0c0165800d5e230346d8062303818040860014c06110302154c0311818109d60000c460600a754a6030f018102a62980c0e06178218a6350188c0c1660014c0606068a95600357c240c0862991006232c0218a60311808b00862980d5c23010219ae530188c0c0d6
  | 6, 1, 4 => 0x5800d5e237b0358a60303818100c60014c066c030215600357ab8121862980c465003021960af118b8100e629a980606040a98005301818022a5582bc46992c0218062303020689d65800d5e068e8a98a60311960120866b94c0623030058a6035708c120862980c4658040599600357824111c6
  | 6, 1, 5 => 0x582995e99030218a6a601818120860014c0623030a5560af04030540e65800d5eae0488596003578191e2a6582995e4c03035960035788c0d1e629cf40623030218a73d0188c0c16629a98882303021800000581c0c0842980c0c081a0a9960a657930100c6580a15e23030858a6031181810576
  | 6, 1, 6 => 0x14c0623030c955a530188c0c1662980c460604411960af1e08c0c1860000c0c08152755ae0311818109d62980c460612031960285788c5c086002b4162303021560035788d283462980c782303021960035788dfe0c6582bc0c0d15039960035788c5c0d6ad94c062303021800530181c0c165
  | 6, 1, 7 => 0x2982c46062c0218a60b5708c0c0862980c1623010219600357818302a60014c0623030dd4a6440188c0c1665848d5e23030218a60311818041660014c6a23030d15ae5301818102a65800d5e12060a99600357818112262980c46060b0a9960035788c11216582bc47080b0399600357834182a6
  | 6, 1, 8 => 0x5800d5e06108a98a60311818121660014c0614030214a6035e88c0c086298ac46060427596003578782c2a62980c4602042758a60311808102462982c4606041f98a6031196c0c0865800d5e23034918a62303160100e65800d5e230b30d8a6ae11818100e62980c460204039ab8530188c0c086
  | 6, 1, 9 => 0x4e14c062304031960af11818640e62980caa23030218a60311818114b62980c46062c0358a6035708c0c0d65800d5e23032898a75e0188c0c0862980eba2303021800530188c0c0552980eba23030598a60311960100c62980c46f9030218a6035708c100c62980c4606042dd8a6e601818102a6
  | 6, 1, 10 => 0x2980c46062c0058a6035708c0c016582bc46061b8398a60311818487065800d5e2e040a9806ae0508c0c0860014c06232c0594a6350188c040862980d3e23030219ae530188c0c7c62980ebe230302195a530188c0c5c6299580623030218a60311818110762980e8223030218a6031181810f86
  | 6, 1, 11 => 0x580a15e23030918a60311818112e62980c0e4c030218a6035a01c0c0865800d5e0606aad9612f5788c112e65800d5e231b8318a60311818c29d60014c062303125560355788c680c62980c4760030218a603118188c086581115e2317021960af11c20105762980d502303021960035788c640c6
  | 6, 1, 12 => 0x2988c0c0807089960af119602c0e62980c0e06040358a6031181810b666b80c460601021960af11818113362982c460604039800530181c040855800d5e23044c980623030213ac86581115e232c091800530188cb4085582bc9806044118a60311a400c0862980c4606125858a603118185e086
  | 6, 1, 13 => 0x5694c062301021960035788c0ce362980c46060b0318a61c0188c0c0862980ec623030218a623030201c9d62988c0c08120398560311818109d62982c4606042758a60b1181810246b100d5e2303021992530181c0c08629ab87823030218062303160109d65800d5eae04891806ae11818109d6
  | 6, 1, 14 => 0x2980c4608120318a60311808102a62980c460606839960af11818920e68994c062303021960035788c0d3462980c1623030358a60311d900c0862980c464c030918a60303818100162980d6823030918a60311820180e62980c4606043958a60303160102a62980d5c06040a98a6030588c100c6
  | 6, 1, 15 => 0x188cb4060427599a530188c0c0862980d5c06048218a63511818100e629b2c0623030218a6350588c0c0866494c062303091960285788cb00862980c4606698218a603118181a9d65800d5e23031c18a64411818b0086299100623010218a6031182018bc60014c0623010914a60311820189d6
  | 6, 2, 0 => 0x5829806af0303598053019b00c0862980c460600a759a0530188c0c0860014c4606040114a6034288c0c0865800d5e06190a994c1c0188c0c0862980c4602048218a6031180810166582bc7823030918a6031181810ce62980c460600839960035788c920c62980c162303005960af1181a6c0e6
  | 6, 2, 1 => 0x2980c4608062958005301ad00c0d55800d5e23034e98a6350188c0c0d62988c0c080715d9ae53018e40c0865800d5e061b8a98a603118e40c0866894c0623030218a6350188c100c60014cba23030215ae534288c0c086580d55e061a0a98a60b119400c08629a980623170218a6031181c0c246
  | 6, 2, 2 => 0x2988c0c08073498a6035408c040860000c4607010214a6350188c0c0162980c4606041c18005303818100e52980c460703015800530581c0c0852980c4765030218a6031181810e965800d5e23044f9960035788c2d2e66014c0607030219613d5788cb0086584f55e232c059974530188c0c086
  | 6, 2, 3 => 0x5694c4606040398a60303020540e60014c06070403155a530588c0c0862980c1606040a9960035788c2c0c629a98464c030218a66a0188c0c086582be8023030218062303020489d65800d5e238f0318a6a6019300c0866480c46070302180623030201c9d60014c0623031714060b11818109d6
  | 6, 2, 4 => 0x2982c4606010218a60311a40040862980c0c08152758a60303020482a6582bc0c08910398a603038780c0862988c0c08150398a603118085e0862982c4606040a9800531288c0c085582be8206042ad800530181c0c0d56014c06230309196003579602c2a629a980606040358a60311818c2086
  | 6, 2, 5 => 0x5694c062304031960445788cb0166582bd6806068398a6031181811616580a15e23030218a64411818100e6580a15e23030598a6440588c0c0862980c46060406d8005311818480e55800d5e23030498a603030dc102a62988c0c02040398a60311819160860014c1623030915600357ac812086
  | 6, 2, 6 => 0x2980c4602040318a62303024100e65839806af030358a60b11818120862988c0c080b039960035788d282462982c4606040598a60311820182a6580d55e234a0d1960035788c0d4465694c0623030359600357ab81216629a980607030219600357818922a60014c06070300546a0311818109d6
  | 6, 2, 7 => 0x2980d682303059960035788e480c62980c461e030918a603118440c086298d40606040a98a6440188c0c0d62980c0e06040d18a60311818040d65800d5eb406831960035781a322a65800d5e061bd1d8a6440188c100c62980c4606068a99de530188c0c0865800d5e2303519800530188c480c5
  | 6, 2, 8 => 0x2980c466c030218a6031181810f560014c5623030214a60311818022a6299c80623030218a60311d3c0c0862980c460904031800530188c04165582995e4c170218a603118202c0c62980d7a23040318a74111818100e65800d5e23a5021960035781a362a65694c0623030058a603119300c166
  | 6, 2, 9 => 0x2980c46064a0218a60311818111c60002c4607030214a628118181208629d780623030358a603a908c0c0862980c4606090218005301818100055800d5e23510318a6440188c0c0160000c160703021592530188c0c16629a98062303091960af4f88cb00862980c4606010058a60311818120d6
  | 6, 2, 10 => 0x5680c460604275800530188c0c705582bc0c0d072ad960035788d540865680c1623030219ae530181c0c086582bc4624060398a6031181c0c1662980c4606048058a67f0188c0c0862980d5c23030618a60311d980c0865800d5e2309295960af1e08c0c086582bc7823030598000303818109d5
  | 6, 2, 11 => 0x14d4c03030354a6031181810ab60014c062303185400530188c0c7555694c0606040a9960af119305c0865829806af031998880311818109d65800d5eb2030358a6350188c0c3460000c4606122754062303008109d69494c0623030218062303020549d65800d5e23588218a6031181924086
  | 6, 2, 12 => 0x5800d5ebd042f1800030a018109d50188c0c080b27580053018186e2a5299100606040a98a66a0188c040862988c0c08060398005301818482a52982c4606040318a60303008102a60014c0623230214a60311818103a62980c4608064b99ae530188c0c2462980c4606043658a6350188d28086
  | 6, 2, 13 => 0x14c46060b039400530588c0c1652980c0c09040a9960af11818e00e62980c0c080b0a9960445788c10c366494c4a23030218a60311808101b629cbc062303021980530188c0c1662980c282303021a5a530188c0c0869694c062303059960035788c0cbe65800d5e232c23d8062303024109d6
  | 6, 2, 14 => 0x582bc46063a839960a6579300c2462980c46eb030218a603118182e086582bc465804339960035788c241662980c460609031800530188c0c7352980c460606831960af1181810c762980df206040a9800d70188c040850014c4606040894a6cb0588c0c0862980c0c08152dd8a6230334c100e6
  | 6, 2, 15 => 0x2988c98062c021960af03090540e62980c464c01021960035788c5c2462980c4606008318a6035a08c040862980c460604221800530188c2c0c5582995e0606839960035788ce00c62980c4606010659a05311818100e65800d5e234a021960035788d281666014cba23030218a6030302054f86
  | 6, 3, 0 => 0x5800d5e232c0858a6980188c0c0860000c142303021592530188c040865829806af068318a60311808100d60000c0e0601021400532208cb0085582bc460669b49960035788cea0c60014c5023030214a60311d900c0160014c0623030494a603118780c166582bc0c3715039800c00188c0c015
  | 6, 3, 1 => 0x2980c46070102195a0311818040862980c46060429d8a60311808100162980c46fb030218a60303818b00862980d5c070302180623030213ab665800d5e23033618a60303020554765800d5e37060a98000311968109d50014c06ae048215600357890182a629a980623030599600357b580c086
  | 6, 3, 2 => 0x582bc46066f039960af1e08c120865829806af030858a60303818100060188c0c080627595a530188d24086582bc46160603996003578181adc629d9c0623030218a603118185c0862980cec0703021960035788c2cd96
  | 7, 0, 0 => 0x5800d5e230309054e005800d5e2303085960a601abc460606b80160035788c3c1665829806af1182018eb05788c0c081a039c00b001abc46060c3000005301818102a55800d5e230f0181ae006b94c062303021800b001abc46120632c006af11878100c7002c006af1183418cb0532bc460604039c00000188c0c084eaac15e230f018100e7
  | 7, 0, 1 => 0x582bc4708030201ceb07080d5e2303021c00b057818102a07300160035788c5c0865800d5e23030dc10eb001abc4606042f1d60035788c0c09123ac006af1181ab0087002c14caf2601810cb001abc460604371d60035788c0c16073ac006af11818103275800d5f551181810eb02200d5e2303091d60035788c0c37153ac006af11820680c7
  | 7, 0, 2 => 0x14c06230316010c002980d5c2303021960a6222bc4606043ac006af03020682a75800d5e2303020aeeb05300d5e06040a9d60035788cb009043ac006af5708c120875800d5e232c0202ceb001abc3c06040a9d603501abc46060b38016003578181a2a65811006af1196010eb01400d5e2303021c00b001abc100c1532c006af1181810c37
  | 7, 0, 3 => 0x5839806af0302054eb001abc460604859d600357af44606043ac15e2303160100e7582bd5c23030201ce005800d5e23030dd9604401abc46060b380160355788c0c3465800d5e230305854e005800d5e23030c9960035788c0c08823ac006af11818480c75800d5e3c1181810eb05300d5e0604821d613d01abc4606043ac27a035788c0c167
  | 7, 0, 4 => 0x5800d5e2303090e0e005800d5e232c0599600357a7c4606043800a60311818100e65800d5f5f1181810e002980c1623030219600357d044606043ac006af1181810f875800d5e23031601aeb001abd5c2303035d615e01abc4606043ac006afae88c0c0875800d5f5d118182ceb001abc465804031d60035788df206043ac006af5708c100c7
  | 7, 0, 5 => 0x5800d5eb41181848eb001abc460806039d60035788c0c0872bac006af03160102a75800d5eae0302054eb001abc46060b031d600357d8c4606043ac15e2303020480e7582bd5c3c1181810e00298d4062303021960035788c0c24b0bac006af11818112e7002c006af1181892cb001abc476003021c00530188c0c084eb000a6031181810246
  | 7, 0, 6 => 0x580d406af118181aeb05788c0c080715dc00530188c0c081532c06a035788c100c75829806af118b810e005694c062303021960035788c0c08673ac006af5701812087580d55e23030201ce000014c060703021560035788c0cd3043ac088af11818b00875800d5e230403178eb001abc460812031d60035788c0c0d073ac006af119300c247
  | 7, 0, 7 => 0x5800d5e060409054eb05788c0c0815039d60a601abc0c0806bac006af03020540e7582995e232601810eb05300d5e4c03021d60af11818100e693800a60311818120860014c0623030202ccb001abc4606041c1d60035788eca06043ac006af1182018a57002c006af5a0181ac0029910062303021800002980c4606122800a6031181804086
  | 7, 0, 8 => 0x582be8223030201ceb001abc464c03059d600357ad046060b3ac006af118780c247580d406af0302054eb02200d5e2303035d604401abc4608063ac006af118181a2a7002c006af1189018cb05788c0c0904039d60af118181016073ac006af11820182a75800d5e2303022c2eb0222bc460604039c00b05788c0c240732c006af030dc102a7
  | 7, 0, 9 => 0xa603118182ca005800d5e23031c19600357ab846060c3ac006af11d980c0870014c06230302018cb001abc46064a021d60035788c0c088e3ac050af11818120875857806af118181aeb001abc460609021d60a601abc4606123ac006af11818120d75800d5e23a781810eb001abc460904031d60035788c1016063ac006af5e88c100c7
  | 7, 0, 10 => 0x2c15e23030581ccb001abc0c09040a9d6003578181016153ac25e035788c0c087002c006af030dc54cb02200d5e06040a9d60af11818100c073801600357818482a65800d5e230302074eb001abc4608064b9d60035788c0c086cbac06a035788d28087002c14c03578181acb001abc4606042adc00b001abc46063ab2c06a035788c0c347
  | 7, 0, 11 => 0x5800d5e06040aa8ee005800d5eae04821960a601abc46060b380160445788cb0086002c050af1181810c005800d5e2303049960035788c3c060b3ac15e2326018b00875800d5e230302110e005800d5e230b0319600357818102a7c3ac006af11bac0c0875800d5e230304818eb001abc460606831d600357be40c08153ac15e230334c100e7
  | 7, 0, 12 => 0x5811006af118191ee002980c4606040059614c01abc460604380160af1e08c0c0865800d5e06040a9caeb001abc46062c091d600357ab84606123ac006af03020182a700324a6031181810c002980c460604035800002980c4602042ac2ce035788c0c0870014c06232601810cb001abc460617021c005301ad046060432c006af11bec0c087
  | 7, 0, 13 => 0x5800d5e230902018eb001abc474f03035d60035788c100d063ac006af11a640c0875800d5e23260181aeb001abd682303035d60035788c9808063ac006af5a08c100c75800d5f4e1181810eb07300d5e2303021d60af11818100d073ac006af11c200c087582bc464c030201ceb057ad0460604039c00b001abc0c16153000a6031181c0c086
  | 7, 0, 14 => 0x14d4c031181810c000014c0623030055600357ac84606043800a603118780c08600000a603118181aa000014c062304031560af11818100e55b80160035788c0c666002c006af11a5010cb001abc460604885d60035788c0c24073ac006af11818483275800d5e23a801810e000014c460604039400002982c460604280180530188c0c086
  | 7, 0, 15 => 0xb05788c0c0d0732c006af1181810fc75800d5e060403454e00582bc460806039800b001abc460647b2c14c035788c0c757584bc06af1182018eb001abc4606aa021c00530188c0c081a32c006af26018102a75800d5eb40302054eb001abc46062c059d600357ab846060b3ac06a035788c0c247
  | 8, 0, 0 => 0x2c006af1182018c00582bc460604039800002980c4606042ac006af11818100d75800d5e232601810eb001abd682303021c00b001abc46060b32c006af11818100c75800d5e230302410eb001abc460604059d604401abc460604380160035788c0c2465800d5e230302054eb01a80d5e2303021d60035788c0c08123ac006af11818100e7
  | 8, 0, 1 => 0xb001abc46062c021d600357ab84606043801600357818102a65800d5e230302068eb05300d5e2303021d60035788c3c0604380160035788c0c0d6
  | 9, 0, 0 => 0x160035788c0c086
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
  | 0, 0 => 0xe73c1e0e01e00294ae5729fd730a5381c0a01c00000afd7c1fd7ffffd40a0ffea00294ae572805700b5ba5d2b01d200630f87c7f87ff
  | 0, 1 => 0xffd40a0f80a00000afd7c0057ffa5381c0a01c0316b51a8d6028cfffd40a0f80a0039cfe7f3807f00a528140a6140c2d6e974ac6748c
  | 0, 2 => 0xa500000a00000294a854286540018c3e1f19e1fff9cf07839ff83fa52a150a7f50fffff9fcfe67ccfe73c1e0e61e00294e0702807000
  | 0, 3 => 0xb5b81c0b01c032d6ef77adff7bcbdfbfdfbffdffffff0783e078005ad46a35fea3fd6b1f8fd7f8fffa52a150a01500294e874286740c
  | 0, 4 => 0xa52b95ca015c0294a0502805000ffd40a0fe0a00129168b5398b73e73c1e0e61e0fc00afd7c0057c0a528140a0140039cf0783987800
  | 0, 5 => 0xa528140a01400294a05029fd030fffe7f3ffff3fd6b57abd602bc0ffd40a0ffea0fc630f87c6787c04a45a2d4802d03fff0783fff830
  | 0, 6 => 0xbdfbfdfb9fdf316b51a8d6028c0fffe5f2ffff232d640202c620005ac7e3f5803f0000060301983305ad46a359ea33f9cfe7f39fff30
  | 0, 7 => 0xa52b95ca015c3ffff9fcfe07cc0a5381c0a7fc0ff9c502839fa800e7140a0e00a0016b5fafd67afcfe73c1e0e61e0c000afd7c07d7ff
  | 0, 8 => 0xe73c1e0e01e00294ae572985730a52bf5fa015f03fffe7f3ffff30a53a1d0a01d03294ae572985700a528140a7f400294a8542805400
  | 0, 9 => 0xa52b95ca015cc39c502839fa800bdfbfdfb81df039c50283982800b5b81c0b01c002d6e974ad9f4b35ad5eaf5e6affd6b51a8d7fa8f0
  | 0, 10 => 0x2b95c0015cc3fff0783fff800f7be5f2f01f202940180e9f80cfffffffff81ff02f7a1d0ef850f0a528140a6140c39c50283802800
  | 0, 11 => 0xe7140a0e60a003fff0783f87830ffd40a0f98a002d6e974ac67480b5bbddeb01de0294ae5729fd73f0003e1f07e1ffe94000029f8000
  | 0, 12 => 0xe73c1e0e1fe0016b1f8fd7f8ff3fffc1e0fffe003ff50283e028004204020400200294e8742867400b5ba5d2b7fd2fe94e8742807400
  | 0, 13 => 0xe73c1e0e01e003ff50283f82800ffd40a0f80a0ff9cf078380780c18e814019f40fffffe7f3ffff00b5ba1d0b19d00294a0502805000
  | 0, 14 => 0xfffe5f2f81f203def97cbc67c8cb5b81c0b19c0316bfe7f1607f30b5ba5d2b01d233fffe7f3ffff30ffd40a0ffea03d0810081180833
  | 0, 15 => 0xfffe5f2f99f232d640202c02000b591a8db188dced6e974ac67480000180c0000c039cf07839878305ad5eaf5feaffeb5e6f36a1f34c
  | 1, 0 => 0x18c3e1f1e01ffc630180c7f80ffffd40a0ffea002d6e8742c674004a45a2d4fe2dffff50283ffa83f18c3e1f19e1f3ed6e0702c67000
  | 1, 1 => 0xb5ba1d0b19d0039c5faff982fc0a52a150a0150039cf0783807800a52b95ca195c0000afd7c0057f0fffe5f2f81f20063afd7c67d7ff
  | 1, 2 => 0xa5381c0a01c003bdb8dc7a65c43a528140a7f40fe94a85429fd400002bf5f07f5f0294ae5729fd700a52a150a195002d6ef77ac6778c
  | 1, 3 => 0xe73f9fce7ffcc39cf07839ff83f000000007e00fffffffffe07fcffffc1e0f81e001085e2f107af0fe73c1e0e61e0c3fffe7f3e07f00
  | 1, 4 => 0x6600cffff0783fff83f10904821008233fffe7f3e07f00b5ba5d2b79d2fffff97cbe67c8ce73c1e0e7fe0fe94ae57287d700
  | 1, 5 => 0xf83fe00f81ff039cfe7f39fff3fffffffffffff03ff50283ffa830002814000140fe94a85429fd430a52b95ca7f5cc39cfe7f3987f3f
  | 1, 6 => 0x18c3e1f1801f0000000001f8030fffe7f3f99f333def97cbde7cbfa52a150a7f50c39cf07839ff83fa52bb5da7f5dcfffffffc000000
  | 1, 7 => 0xa52b95ca7f5cc2f7afd7ee7d7c0fffc7e3fe1e3fd085028100280fa52b95ca7f5cf3fffffffe7ffc0b5ba5d2b19d203ff50283e7a800
  | 1, 8 => 0x5ad40a059ea002d6e974ac674bfe73c1e0e01e03fff50283ffa8005afffff581ffffff50283fe2800ffffffffffff03fffffffe67fcc
  | 1, 9 => 0xa52a150a195030000180c0000cfffffffffe1ffc294e070298703ffffc1e0fe1e0ff9cf078398783fffffffffe1fffc000000006000c
  | 1, 10 => 0xffffffffffffc3fff0783f8783fbdfbfdfb99df3000afd7c19d7ffb5bbfdfb19dffc00a954800548cffffffffe1ff03fffffffe07fff
  | 1, 11 => 0xb5ba5d2b7fd2f294e974a80748ca52a150a1950002106834218340e73c1e0e01e0fc000000000003f4a44221480210ed6e9f4ec674cf
  | 1, 12 => 0xa52b95ca7f5cffff5faffffafc018c000019e000294ae5729fd73fa52b95ca1f5c016b51a8d6028ccfffe5f2ffff2fc000f87c0007cf
  | 1, 13 => 0xffffffff81ff31085028118283fb5bbfdfb19df3294a050298503fb5ba5d2b7fd23294a0502865000000000006000fffff9fcfe07ccf
  | 1, 14 => 0x18ebf5f1815ffe94a05029fd000000000007e000294ae5729e5730ffd40a0ffea0cd29168b5380b7318c3e1f1981f016b51a8d6028cf
  | 1, 15 => 0xf7be5f2f19f23e94ae5729fd700a52a150a7f50000006834000373b590080b7e8003fffffffe07fc0bdebf5fbff5fc0000e070078700
  | 2, 0 => 0x3ef7eff7ee7f7c0000000007e00fc000f87c0007c0420402046020fc630f87c6787c05ad40a0580a03d29160b1398b30
  | 2, 1 => 0xa52bf5fa615fffff50283ffa800a5381c0a19c03294ae572865700000000007e00fc630f87c6787c0ef7c1e0ee7e0fe94afd7e9fd7ff
  | 2, 2 => 0xb5b81c0b19c002d6e974adff48cb5ba5d2b01d2339cf078398783cffffffff99ff03fffffffe7ffcfbdfa7d3b99d3339cf078399f83f
  | 2, 3 => 0x2bf5f0015fff9cf078380780fb5aa552b195200630180c6000c0b5bbddeb1fde316b51a8d6028c0bdfa5d2b9fd232d6e170ac0708c
  | 2, 4 => 0xffffffff81ff02d6e974ac7f48ce73c1e0e79e0fffff1f8fe078cfffd46a3ffea30294e070280703f5ad7ebf580bf3c630f87c7f87f3
  | 2, 5 => 0xffd46a3ffea33d6b50281602800ffffffff99ff039cf078398783f000180c07e0cc16b51a8d79a8ffffffffffffffc000afd7c0057cc
  | 2, 6 => 0xa52b95ca7f5cc294a954a86548cb5ba5d2b01d2312910081398833002b95c0015cfd6b5128960288cffffffff81ff03ff50283ffa800
  | 2, 7 => 0x5ad46a3580a3fd6b57abd602bfffffe1f0ffff00000afd7c0057ffffd40a0f98a0000000000180030f7bfdfef01fe02d6e974ac6748f
  | 2, 8 => 0x10824121181200000e0701f87304a45a2d4e62dc108160b1198b33a52b95ca7f5ccf9cf078398780ce73ffffe61ffffde50283dfa800
  | 2, 9 => 0xa53b9dca7fdcf3def0783de783ffffe5f2ffff203fffe7f3ffff3f000000001e000294afd7e9fd7f04a45a2d4e62d03ff50283ffa80c
  | 2, 10 => 0xfffffffffffff3e3ff80fe07fc0f7bfdfef7ffefe9400002980000f83fe1ff81ff03def97cbd87cbffaffea0f81ff02d6ee772dff730
  | 2, 11 => 0xf7be5f2f79f233fff0783fff80ce73e1f0e79f0ffffffffffe7ffffffffffffffffffffffffffffccfffffffffffffe94a85429e5430
  | 2, 12 => 0xffffdfeffffef2d6e974ade74bce73c1e0e61e032d6ef77adff7b0f7940a0f78a003ffffffd6028004a440204e6200294e070298703c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc63cfe7c61e7ffff8e473ffc73000184c2000c23000f3f9c0079ffffc3018ffe1803ff8e473ffc730319a4d2318d230e70c060e78600
  | 0, 1 => 0xffc3018ffe180000f3f9c0079ff00184c2000c2300071b8c0038cfffc3018ffe1803fffffffffffffc620904c6104c0c669348c6348c
  | 0, 2 => 0xffc3018ffe1800c608040c6040039c301839e180318f3f9f1879ff31820103181000c679bccc63ccfc63cfe7c61e7fc006130800308c
  | 0, 3 => 0x319a4d2318d233ffef77bfff7bc39db4da39eda33fffffffffffff001c6e3000e33fff9ecf7ffcf7331820103181000c669348c6348c
  | 0, 4 => 0xffe391cfff1cc3ff8e473ffc730ffc3018ffe18033996cb739cb73c63cfe7c61e7fc00f3f9c0079ff0000000000000318f3f9f1879ff
  | 0, 5 => 0xc620904c6104c3ff8e473ffc730319e6f3318f33f39f7fbf39fbffffc3018ffe1800e70c060e78600ce65b2dce72dcfff8e473ffc730
  | 0, 6 => 0x39db4da39eda300071b8c0038cfffdb4daffeda30c608040c60400ffe7b3dfff3dcf398643339c330001c6e3000e33ffffffffffffff
  | 0, 7 => 0xffe391cfff1cc0c679bccc63ccf00184c2000c233ff0c063ff8600ffc3018ffe1800e77dbece7becfc63cfe7c61e7fc00f3f9c0079ff
  | 0, 8 => 0xffffffffffffffff8e473ffc730ffffffffffffffff8e473ffc730319a4d2318d233ff8e473ffc730ffe391cfff1cc3ff0c063ff8600
  | 0, 9 => 0xffe391cfff1cc3ff0c063ff860039db4da39eda331800003180000319a4d2318d230c669348c6348cce7dfefce7effc0071b8c0038cf
  | 0, 10 => 0x2090400104c3ffffffffffffff7beff7f79f7ffff7dbefffbecfffffffffffffff1882413184130ffe391cfff1cc31800003180000
  | 0, 11 => 0xffc3018ffe1803ff8e473ffc730ffc3018ffe1800c669348c6348cfffbddefffdef3ff8e473ffc73000000000000003ff0c063ff8600
  | 0, 12 => 0xc63cfe7c61e7ffff9ecf7ffcf73ffe391cfff1cc3ff0c063ff8600c624b25c6125ccc669348c6348c319a4d2318d230c669348c6348c
  | 0, 13 => 0xc63cfe7c61e7ffff0c063ff8600ffc3018ffe180318f3f9f1879ff39fffff39fffffff8e473ffc730318201031810000000000000000
  | 0, 14 => 0xffffffffffffffdefbfdfde7dff319a4d2318d2300082410004130319a4d2318d233ff8e473ffc730ffc3018ffe18031892c97184973
  | 0, 15 => 0xffdb4daffeda30c608040c6040031a6b3531935ccc669348c6348cce6190cce70cc318f3f9f1879ffce7dfefce7effc216532821b28c
  | 1, 0 => 0x39c301839e18000000000000000ffc3018ffe1800c608040c60400ce65b2dce72dcfff0c063ff860039c301839e1800c669348c6348c
  | 1, 1 => 0x3182010318100318000031800003182010318100318f3f9f1879ffffe391cfff1cc000f3f9c0079ffffdb4daffeda30e7ffffce7ffff
  | 1, 2 => 0x184c2000c230c6188c4c60c4300000000000003ff0c063ff8600003cfe7001e7ffff8e473ffc730ffc3018ffe1803ffef77bfff7bc
  | 1, 3 => 0xffe391cfff1cc318f3f9f1879ff00000000000003fffffffffffffffe391cfff1cc0e77dbece7becfc620904c6104c3ff8e473ffc730
  | 1, 4 => 0x3fffffffffffff00184c2000c233fffffffffffff319a4d2318d230c669348c6348cc63cfe7c61e7ffff8e473ffc730
  | 1, 5 => 0xf83fe00fabff57fffffffffffffffffffffffffffff0c063ff8600003cfe7001e7ffff8e473ffc730ffe391cfff1cc3fffffffffffff
  | 1, 6 => 0x39c301839e18000000000000000319e6f3318f33fdefbfdfde7dff31820103181003fffffffffffffffe7b3dfff3dcfffffffc15002a
  | 1, 7 => 0xffe391cfff1cc0e70c060e78600c63cfe7c61e7fc0071b8c0038cfffe391cfff1cc3fffffffffffff319a4d2318d233ff0c063ff8600
  | 1, 8 => 0x39c301839e1800c669348c6348cc63cfe7c61e7ffff0c063ff8600003cfe7001e7ffff0c063ff8600fffffffffffffffffffffffffff
  | 1, 9 => 0x318201031810000071b8c0038cffffffffffffffc006130800308cffffffffffffff18f3f9f1879fffffffffffffffc0000000000000
  | 1, 10 => 0xffffffffffffff18f3f9f1879ff39db4da39eda3000f3f9c0079ff31beff7319f7fc006130800308cfffffffffffffffffffffffffff
  | 1, 11 => 0x319a4d2318d230006130800308c318201031810002104020218200c63cfe7c61e7fc00000000000000004221000210cc679bccc63ccf
  | 1, 12 => 0xffe391cfff1cc3ff0c063ff860039c301839e1803ff8e473ffc73039c301839e18000071b8c0038cffffffffffffffc0071b8c0038cf
  | 1, 13 => 0xffffffffffffff18f3f9f1879ff319a4d2318d23318f3f9f1879ffffdb4daffeda30c608040c6040000000000000000c679bccc63ccf
  | 1, 14 => 0x3cfe7001e7ffff0c063ff860000000000000003ff8e473ffc730ffc3018ffe18033996cb739cb7339c301839e18000071b8c0038cf
  | 1, 15 => 0x319e6f3318f33fff8e473ffc730ffc3018ffe18000092c94004973ffc3018ffe1803fffffffffffffffe391cfff1cc0e70c060e78600
  | 2, 0 => 0xe76d368e7b68c000000000000000000000000000c624b25c6125cce70c060e78600001c6e3000e33f398643339c330
  | 2, 1 => 0xc63cfe7c61e7ffff0c063ff860000184c2000c233ff8e473ffc73000000000000000e70c060e78600ce7dfefce7effffffffffffffff
  | 2, 2 => 0x31820103181000c669348c6348c319a4d2318d23318f3f9f1879fffffffffffffffce77dbece7becf319a4d2318d23318f3f9f1879ff
  | 2, 3 => 0x3cfe7001e7fc0071b8c0038cf31820103181000000000000000039db4da39eda300071b8c0038cf39db4da39eda30006130800308c
  | 2, 4 => 0xfffffffffffffcc669348c6348cc63cfe7c61e7fc0071b8c0038cfffc3018ffe180000f3f9c0079ff001c6e3000e33ce70c060e78600
  | 2, 5 => 0xffdf6fbffefb3c0000000000000ffffffffffffff18f3f9f1879ffce6190cce70cc00071b8c0038cffffffffffffffc00f3f9c0079ff
  | 2, 6 => 0xffe391cfff1cc0c669348c6348c319a4d2318d2333996cb739cb73003cfe7001e7fc006130800308cffffffffffffffff0c063ff8600
  | 2, 7 => 0x1c6e3000e33c00f3f9c0079ffffc3018ffe180000f3f9c0079ffffc3018ffe18031882413184130fffffffffffffcc669348c6348c
  | 2, 8 => 0x31820103181003ff8e473ffc730ce65b2dce72dcf3996cb739cb73ffe391cfff1cc318f3f9f1879ffc63cfe7c61e7ffff0c063ff8600
  | 2, 9 => 0xfffbddefffdef3defbfdfde7dffffdb4daffeda33fffffffffffff00000000000003ff8e473ffc730ce65b2dce72dcfff0c063ff8600
  | 2, 10 => 0xffffffffffffffe0ff803eaffd5ffffffffffffff1800003180000f83fe00fabff57defbfdfde7dfff83fe00fabff57ff8e473ffc730
  | 2, 11 => 0xf79a4d2f78d233ff6d36bffb68cf7beff7f79f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffde8a453de4530
  | 2, 12 => 0xfffbddefffdef3deeb75bde75bcc6184c2c60c233ffef77bfff7bcf782010f781003ffffffc15002ace41008ce6080318e371b1871bc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 360 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 360 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 360 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 360 then wireAt i else 0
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
  | 4 => 2
  | 5 => 107
  | 6 => 206
  | 7 => 196
  | 8 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x657a6ab248675f28
  | 5, 0 => 0x977f4195963159fd93e9bef99297e6e48ec9377d8e68bee18c95ba218be97d318a2ed3f38510de3b83a3bec67faebac97e176e797e069e447dd729147be02e267a13790d74c0030e743a268873951d806b35ca3369aa7b2b68ed0b9668e2eae864a271c05852cc29562090635027cd3b5017b6334f3315d24c7c689447af7d2a46873312429ddb81421cd828415018ac3ffe0dba3b0479b137a98ddf36242ec6347aad7b3365154931d31277314204b32df92ce12bbb7b6529c8b578238c5694206513e61e46301a1abebe631a5073b0185065c416c90eb311607d8c0f3aa7360da593550aa88b72093b9494066ec3ca056044800351d25f0226988601289f83
  | 5, 1 => 0xfa263d22f66551d3f5a0157af4103f4df07c6dc2f074b9b5ef8df1ebef75699bef26bfc8edb7d9ddea783b0fe829548ee6a92132e6453d48e0b9a731dc086171d9ecebc6ceaeb922cb8907b6c93231bec61378b3c3d0ee6dc2d92bddbda8ed46bd15f034bcc3fcffbae6c710b55b4775b454a458b221983fb1eadc72b1d99d43ae0ef3e5abe2cf64abd6db50a9de71b7a9c7c043a960b3a3a80d6bf1a7ea2dc2a08e71819fe23491978aa30d
  | 6, 0 => 0x4090fe933fea2dc83f8ac57a3f53944b3e51fe3b3d2718ad3bb02c8338f02fe83830cd0836e64155361ee0dc34cef39534a173d8336ba6b932977d7b30c1c91c2f2b863b2e7834a62e3e0f752e346ced2d7eac952c7d73e92c3496232c05dd8b2b6cc0692a1cd3222909fe5428eddf4923c6143322c6a5ae22aa86a3210c18a620de48f32051e4971fe205301d815c911c6741301bcba7ce1b401b7319f58fc019b9c86818c510ff157a8cef143162c813a474e112e6d71511417857108dfb000e7c3dcd0c95bc360c7b64530ae213d90996049b099008e7097f42550930900608497536084617540581d4ac02f5b12502f1e05802d338cd013b890c007d1f41
  | 6, 1 => 0x8317641382771924817986fa81414c057eed42a27d76b7087c52e8b87c0fc1877be0d6677b7cd79f7a32935a7a2be2bb77e4097e77a0ef127574ca91737651ba725643fd71a0c845715da1146cef82496b3fc6ed6a206cae69904ec969742fbe6700a5b566e486aa6352fe8b611c9e3a61113cc25fc3552a5f604e405e69bf875c29e21158ee519858a0de18585b32aa57faba0e5627b54e557b785e53b79f145110c36f4fd73ea54fd72b924fbb0c874f9537884f004b914e331d674cecc0f04c49ee244b431f064a9c4e3b4a39638749ce8c7f4940b5f648a38e1447a969a647989971472be05f47198b5f46624cf644e3171543a5743a4197cdb140b8cdf1
  | 6, 2 => 0xd9fdeee2d6e86f66d4d98ad4d43a869fd25cd3fdd1605b4cd000bef7cf6b74aacb7d67b5ca88fb64c58f6393c3b8384fc393d79fc1fd94bebf06a4a6ba0e68efb91fed18b8b8baf5b749d50ab71f89f5b59b5ed0b131e5dbb03b1c5faf554fcfaa4ba25ea87defe7a84c9b72a6768364a63e29c9a59a5c9ea3225a0c9ffe539c9f67cab99f66c9e19f4d72d69ed629319e31fd9a9c029e899a16aad0992c9f8b9916a4ca9855d47c982dd2d7960e0a5095c3eedb951b02e3934f2dc49123b0848fa573e08f648a5d8eff51a58da3b4098d38c0c38d2939978cdf43cc8c2ba76d8b5be9dd8a58178c88fe7bb287d26b0c8655f82c85f3954d8478c23d844d3132
  | 6, 3 => 0xfea37f18fcf71076fad3ffe0fa8da62df78b280ef5679c34f54d7692f3678e48f34b6f3ded1e51c1ea51cfbae7d82b47e0d9af5ee0b34ed3
  | 7, 0 => 0x31b30d7c315f0dca313507a630c2219f30a331313092a0e2307681d73002663c2eb8b4e82ceb381e2ccf19132c9d909e2aa9504828f2496d236bac9322f2b39022d42c94212bd5321f2e01ed1ebffca51eb180c41c91f0b51c75d1aa1c02e4e51b9b06e3196926bf194d07b418b98c20189246be17c5189417886695169873f5168319a4167ebc1d161a6e1f15dadce114c25be7147be17a147387c814445611140ddc3213cb5eb41038dfc10f52f7e70ecd7e060e62c7b30db3a33c0d359d660bacb27f0b8bbf6b0b198ec00a5133e10a4a180909d69a71082f241e07540f080544cdf60499b2c10402104d0396e73d02c7e1c601c0cf2f00e84b5e002f4827
  | 7, 1 => 0x75a337076f1f7e7a6cb4553969904ec968f8c50e673423ef655e0be1636f1d9662a89ff7603fd0125e4f53365db7a25f5ce560465b2497bf5ab5abb159bf3e1358bcfd2356713ef955fdc57d55e7a0d6555e780a545907f85370575c52b2351452652dd551646639509f8ca3509cfade50429db54f85907a4f5d08d54e14e5134c8d80f44c102132497c382f48bfad1f48be36e94854840f46bd3866467e6c0144aae86242a809fe417604ab40fd5c893f6fb3563eca17bc3da2639c3d084ce73c5cd0913be83f2a3bcc4b8e3b9517d93aefec363a43de83386dc67536a016f7363bc043358261573573656434d1c21a34bd92e333ac49493387c5c431c32ec3
  | 7, 2 => 0xedf6a642ec663512ec58a0dbec3c81d0e9e3dfc4e7baf5ffe72b167be5f93c5de3412cc1da5e734ed80e38fac972257ac90dcec6c8357a45c6ecb69bc66eb0c5c41fa15ac3753fb4c3254894c2d474bfc18ac36bc09467eab8db3bf4b7f96484b3eb29e3af0a244eaa7319c3aa6baa8baa454a00a8aceb64a888922ba4072725a3dc3944a0c5688aa07a6a93a039bc459fd23c049deb9d439dc0a26d9bea8a5f9bca85189b4c7f429b0132a198fd6fd794ffe11f94dbd1b49492ddb2941af6918d84250788c8f8608889de6888626890851f22be83490ab0824ebd7680b185228077f7197f2d59fd7dd7bdf57db0481d7c3a52057ac3e10878e4f5a277afb277
  | 7, 3 => 0xfab21684fa02b812f29bf981f27fda76
  | 8, 0 => 0xee12c54dc708d5a6c68acfd0b40748eea4234630a0e1879577cbd18269904ec95d017f515b40b6ca4e31041e46d95771358f846f17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21203101800800288000003014400004241220300004031018000a03880000a219240000424802030000409101800c932080000428044000050109203001024010180000000000004a0804000020480200000000000100041100800008002440000200122000000c091000010c04880000820244000010012200000040910000108048800000502440000001091020001c0910000000000006100b218601084100e300
  | 1 => 0x1800850388000084a10406000000a1000002c401018014440480c002001c400001000a2030022842901800000484000000004200000000e100001922010000016100800004290840600415042030022a421018001501880c0062080400000080e20000080031018010902880c002002440600214402000002a05100000c1300800000a814406000080a203000a8011000009400880c002a81c4000032402200
  | 2 => 0x840818000020040c0000014206000000210300000408818000004840c000010020000000061030002c201018014021480000820804060040500203000a80110180080038800000301c400002000a2030000c051018000a04880c0042814400003508520000000030800009410080c00208804060050085203001000310180085210800004002440600214802000000c091018014041480c004280c4000051109203
  | 3 => 0x648800000040440c000010a200000010510300000428818000010440000001082060000041103000008008180000210400000018a2000000109103000002008180000100400000020820600000c1100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x4102040410102041010408081020810104041020204142040608102
  | 5, 1 => 0x808102041020204081040810104041c104041820408102040808102
  | 5, 2 => 0x80c5040808204121010408082020410204041010404081040410404
  | 5, 3 => 0x10682040820c0808584
  | 6, 0 => 0x42109200460d9f1e3cf173a7079b0468c8f303cb962a50992224078e
  | 6, 1 => 0x5eb96a9583d5a548a8c1452a02274c8928f480919230502044410204
  | 6, 2 => 0x1e11c0f1e3c7b708d9a84621023460bd704083d98f1ec87ab623d804
  | 6, 3 => 0x890e1411f01dba7e3df3d083c7bc08edd04043c9390811c0f1e3c137
  | 6, 4 => 0x9c1203f9af644c96b8247943e4841f222ae050c1428f182041e107c5
  | 6, 5 => 0xae12b1aaa10784081010f4b5298fa43e8820810d041e1284f083c212
  | 6, 6 => 0x20f1e107821e1020f083c204
  | 7, 0 => 0xc2d2ce0977da4bb63ecbf792da34bd75adcb761a346b60959b52ecd8
  | 7, 1 => 0x78d1e5fca3c7b5798b15ab83ef5cc84afdb78ff1bcb8d47de1e3f159
  | 7, 2 => 0x6ba7412cf7b1d8c8f07bfb5a2f3cb83ec3fcf665e6c57b18fb56095c
  | 7, 3 => 0xb8fc7921f665dd9769a4bc7887bfba3ed3f792f3e0ba3f55dbc3f263
  | 7, 4 => 0x258c7ddbd72f586ad6d0f7f6ac0fb4d70ebbd61e0fd83f0ebb43dae2
  | 7, 5 => 0xc6d478f1f76c0f7efc7e9c63f1621fb36dcbafeeefc44890f1fbb6e2
  | 7, 6 => 0x696478f
  | 8, 0 => 0x1f92244893f2449f927efdf92
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 356 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 352 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 356 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160)))) (range_split (range_split (range_split z4_176 (range_split z4_192 z4_208)) (range_split z4_224 (range_split z4_240 z4_256))) (range_split (range_split z4_272 (range_split z4_288 z4_304)) (range_split z4_320 (range_split z4_336 z4_352)))))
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
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1228 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 1216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1228 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432)))) (range_split (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592)))))) (range_split (range_split (range_split (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 (range_split z5_720 z5_736)))) (range_split (range_split (range_split z5_752 z5_768) (range_split z5_784 (range_split z5_800 z5_816))) (range_split (range_split z5_832 z5_848) (range_split z5_864 (range_split z5_880 z5_896))))) (range_split (range_split (range_split (range_split z5_912 z5_928) (range_split z5_944 (range_split z5_960 z5_976))) (range_split (range_split z5_992 z5_1008) (range_split z5_1024 (range_split z5_1040 z5_1056)))) (range_split (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136))) (range_split (range_split z5_1152 z5_1168) (range_split z5_1184 (range_split z5_1200 z5_1216)))))))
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
private theorem z6_800 : ∀ i, 800 ≤ i → i < 812 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 800 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 812 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))))))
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
private theorem z7_240 : ∀ i, 240 ≤ i → i < 254 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 254 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (5497892872726278144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [4]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [9, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126193__k10_aux

theorem PEqualNP.Outside.V_meta_126193__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497892872726278144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497892872726278144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126193__k10_aux.upper, PEqualNP.Outside.V_meta_126193__k10_aux.lower⟩
