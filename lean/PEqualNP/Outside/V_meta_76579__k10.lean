import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_76579__k10_aux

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
def goal_23 : Nat := 0xe8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8e8e8a8a8
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xe8e8e8e8a8a8a8a8e8e8e8e8a8a8a8a8e8e8e8e8a8a8a8a8e8e8e8e8a8a8a8a8
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xece8a8a8ece8a8a8ece8a8a8ece8a8a8ece8a8a8ece8a8a8ece8a8a8ece8a8a8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeae8eae8a8a8a8a8eae8eae8a8a8a8a8eae8eae8a8a8a8a8eae8eae8a8a8a8a8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8e8e8e8e8a8a8e8e8e8e8e8e8a8a8e8e8e8e8e8e8a8a8e8e8e8e8e8e8a8a8
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xee88aa88cc888888ee88aa88cc888888ee88aa88cc888888ee88aa88cc888888
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeee8eae8ece8a8a8eee8eae8ece8a8a8eee8eae8ece8a8a8eee8eae8ece8a8a8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 22), (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 17, 17, 18, 18, 20, 20]
def r2sG : List Nat := [3, 5, 3, 5, 7, 22, 19, 21, 19, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19864560731395, 18717770908421]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aa00aa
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
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000000000000000000000000000033400000000000000000000000000000000000000000000000000000000000000c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe00000000000000000000000000000000000000000000000000000000000000eba0000000000000000000000000000000000000000000000000000000000000b7500000000000000000000000000000000000000000000000000000000000005df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 18, 26)] (by decide +kernel) (by decide +kernel) low_23

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 38), (9, 11), (9, 13), (9, 41), (10, 11), (12, 13), (14, 15), (14, 46), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 9, 9, 9, 10, 12, 14, 14, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 44, 44]
def r2sG : List Nat := [3, 5, 3, 5, 7, 38, 11, 13, 41, 11, 13, 15, 46, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 45, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [10076733965571, 9956441531909, 10076230648617, 36310394735875, 48559051572006]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4092c611
  | 5, 0 => 0xd975ad847bde9db27247e48c058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 1 => 0xffff0000000000000000000000000000000000000000000000000000333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x521095652085672105652145
  | 6, 0, 0 => 0x652105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f31ff40000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001f01fc00000000000000000000000000000000000000000000000000000000001ff1e3c0000000000000000000000000000000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000018c1c380000000000000000000000000000000000000000000000000000000000631a34000000000000000000000000000000000000000000000000000000000000e1c3
  | 0, 1 => 0x1fff00000000000000000000000000000000000000000000000000000000019ce5cb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fbbff50000000000000000000000000000000000000000000000000000000001fff1200000000000000000000000000000000000000000000000000000000001f09fc000000000000000000000000000000000000000000000000000000000014a10200000000000000000000000000000000000000000000000000000000001fed1200000000000000000000000000000000000000000000000000000000001ce5cba00000000000000000000000000000000000000000000000000000000016b3a750000000000000000000000000000000000000000000000000000000000b5efdf
  | 0, 1 => 0xedf000000000000000000000000000000000000000000000000000000000094c58a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xddfd62dfd91a4a0d3b576e7918745f7a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_39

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

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 22), (6, 38), (9, 11), (9, 13), (9, 41), (10, 11), (10, 26), (12, 13), (14, 15), (14, 30), (14, 46), (17, 19), (17, 21), (18, 19), (18, 22), (18, 26), (20, 21), (20, 22), (24, 26), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 4, 6, 6, 6, 9, 9, 9, 10, 10, 12, 14, 14, 14, 17, 17, 18, 18, 18, 20, 20, 24, 25, 25, 25, 28, 28, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [3, 5, 3, 5, 7, 22, 38, 11, 13, 41, 11, 26, 13, 15, 30, 46, 19, 21, 19, 22, 26, 21, 22, 26, 27, 29, 57, 29, 30, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [46240040027430, 54134608364329, 55036418071062, 9956742272259, 55083780342554, 27745726104873, 55186908644611, 27548627370757, 18718477134083, 55233700562198, 27548928576779, 19852047296022, 27746329035525, 15651282950694, 57385765710085, 55083963651347, 36310662060547, 46437606163238, 27548928574723, 55234101838614]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 65
  | 6 => 616
  | 7 => 495
  | 8 => 40
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf70d1a7685ec50a82b078182
  | 5, 0 => 0xf71c1030f6a3f843f6035647f5709c25f2363960f0619279eb53215fe980204be22d262add1a5b1cdc21be2bdb7a8548d6ee44abcba49ca0c5d39618bf57c15bbddf31ddb4986dc9b434601db13a478aab23472da8ea7202a34cb07e9edd327c9c4e19a09bc12f5299bd0b2a99057c0694a4b902947729f78ee1fa167dac21747ce2474a7c84269d78389f6e725b4a906b54ec6d6525a35659df37c55997321858b762a2515972e44639f0e1457a8313454a1035452d39883e3b7f5a377c4b013360285f2d6ce886285e234826111348252a3de21e60f8c413e349ce1394a9d810d0e26e0ca3b5de0b2a23d80afddc6109024bb108f487230843d2f401e2d4f1
  | 5, 1 => 0xfd3cb3f5
  | 6, 0 => 0x15a29c41156ea40414b726ea146a4426140e99e713d4b9421371087b1313b31412bab9a71182c6e91175a33c10dff4ad108dfb001016a5eb0fd3d8060f2e11c00efc98350eccb7400eb8d46c0dbbbcde0da2053a0d5091710c76b2fc0c4b673a0c0ad54d0be81d540ba05b630b2ce6710b05271e0a42f4950a3edfed0a077844097f42550979a5d309772b5908eb11d108a714d3082627880815db4b077a2ac7071ebcc6070b6e2706e4120e06b8053105ff18740561edf20524aa2c050caf6c04c0cd4a0462e13503fe10b50370d01e02f2e5b202ef67e502d338cd02a58c86027b432e026aed280253c1b2023e594801e5bb5500391bec001492510010041b
  | 6, 1 => 0x31f655bf31df196d319dee29315af5bb31380e9330656af8305bb5122f828b1b2f3679eb2e9f17e82d7eac952cfd4cb22cd5684e2c5e54df298caa252967649128910cf8285367de282115c8280611332691cdf026057a5825cfb6be25a1eb18254f9c34254c936024fed6352444786c23f8980c234f6a07222e481b21f40ce021f0559321bc88db212acd6b21259d1720fd647b20d3d9322014b8841fbf3ceb1f2e7fac1ea7e76f1e732f6a1de8e6291d5b97f41d490ecc1ceeaed11ca58c691c7dcb341c7283ac19ecd0ff19af0e9619a9dd701996d3a018917f9418667dc91765f31f174ceb11173fcca6172afb1816e53d6716d1a88d164cdf4915cd944a
  | 6, 2 => 0x4d8edfa44d4c66a74d264e0d4d0203e74ce69ba94cd1cab54bd291ea4b7565ca4b3334694b3060ba4b03fab74a6cd03a4947355047b0d43a47a969a647468a82467fa50d466a846245d63c9845c4616d453591d244e317154471991443e2545443cfd02242694ba6426442044206f138417ae7e7410be4d84043d173404296163fda45403f7b84a73ee3c7563ec0ecb33e51fe3b3e26d9273cafee803c4ad0ab3bcc4b8e3aa905753a75cc8339df606639a6d15b394b9ea739321f41390d0b54388da0e2384e102a3846c73e37b2f21836f8b52a3596a62c3582312934dec6133456a4b4340c055d33f5467333c44d7f33b0f4e332fb54f7329818b032008a29
  | 6, 3 => 0x67a812d06700302366fae659667b89e265ff6a2e654da47864ef0a7e642cd5306412729763849819632c34926327452263233d9962b513026280cd0861f6eaff61c5d6cb60c081b76014d05d5fe2391e5f16df6a5ef7a2cd5e997aee5de0c5d75d37ff785d251b845d03b9ec5cfd9b2c5c2756425bfa05395bef18b95b3a98675b0a17b259e8d94359dd3199592a4abf58dbfe4c58bcfd2358aad328581dc9b75743c5bf563267f6562b742b557784d6553778d3549d984f5443f2bb53b79f145336b8fd5292faa051cd60d251a3b229514d96cf50fcb6f250edc22b50e4827550b4ff144f66a9ef4f5a6fd74f2cf1304e6a9c174e2ee3624dba12d74da55e4c
  | 6, 4 => 0x7f561b2f7f19202a7d9e80da7d1311567cc86c177c8d51b07c85c9b07bf891e37b8a2c837b3592ae7a8eee8f7976ef1678cfe17b7891b1e4787c201278734632764a9339760b20f275300ff7752a5f8b751a848574ed2c6b74908430747fb36a747a456a74391d8f74388b8974347754738ea2f57361579772db17d67284db1071cbd6c071a8d4f071973864718e49e4716d67677111f553706fc19e703bd3726ee8d5556e7d846d6e6a04f06e02eec26df384186dde73c06d8847ba6d51290c6d4541c66d129f076cbd04226c76c0d66c55d0e46bb156c16b2ac9b66aaf72af6a8d3dc26a74f53b6a6359d56a2c09ed69520be1689eda766838c0c56821124f
  | 6, 5 => 0x9b52b2589b2a2dda9b27740c9b1401f69aa9f3c59a66b75b9a3c860298c6984898b5e8a798693dad9826567b97fb54b097ef9c3996dea6ab96dc14bf95826379956a5a7b95626b3195225003942d0a4993fca1ae936a0d26934f2dc4934c359892f9ae4292a88494915e5498914b1dc6913b811e9129b3919081cf049022d1e78f7d1bab8f037d7a8ec56b198e26e5f78c0b847c8b6e36028af4dc708ae435ad8a7a9db88a41daa18a35f35b8804873d87b6b26e87347efa865d3e278577d88584ef754a849fcae6847b5ba0843161b5840206a983fd562083e1371583ae4b3c8308306482e5430282771924823e560d8232a1da8103242c80d3660f7fafdc00
  | 6, 6 => 0xb58cdd66b5170810b3667e10b2a00218b25b0c10b0e6ffbab03a9b5bb037fa42afedb434af5aa227af451055aeb1faadae8e0bd7ae7a07f8ae65c2dbae4f062dade4d713ad40cc1bad13837cac637b96ac207a85ac0d8531abd51dd7abb61caeab41e29caaf860f8aabce512a9232ea0a8fc3611a8ea7202a7e83ec5a77709d8a76b4f4da7454648a6c7661ca68ad7f7a6768364a63cff26a5ee9a0aa5219aefa4acb5aba4a14780a463c125a41a194fa40e3209a3f6d802a296fa28a27be885a204a732a1853204a14b3ead9fce969f9f97a6339f67cab99eccf3839e6e1c509e64d8669d999b1e9d3c4f3b9ca08d959c7675b69c6f54319c6e691e9b726d57
  | 6, 7 => 0xd3ca8f6fd3b20e6cd3af67b4d2b65212d27d8efbd23889ebd222218ed1c4f305d1a51e2fd000bef7cf6ae6fbceef46bece107466cdd8cf9bccd0c62ccccc8a9ecc3dbb03cc334abecb8ad16fcad7f953caa3c40ec9ac6cdec8d639c3c85246a6c84e4c6dc80f6476c7e9128dc68314e4c5ff5b49c5c9a184c576664ec4f09b0fc406c3f6c3b30390c3a85e1ec2ed6255c2d474bfc1438dfbc1157a5cc0aefa8cc09e976cbf625b31bf4ef06fbe7c50d7be3bf042bde8c39ebcf80b4bbcb5f9c4bc7123b4bb9554cdbacc76b0ba2d00d0b9aeb3f6b9ab0739b853a286b8383cd0b7ebde0ab763de43b749d50ab725f4bbb678cc43b63ea31cb6187b80b5af7852
  | 6, 8 => 0xef12d323ed78178fed5c182cec8b4efeec8679c4ec5ed828ec55cda9ebeaa7cbebbfb7d3eb813c55eb1a9bc8ea8d40fde9e1f97be87b8304e8637a06e7fc7670e6bd54c5e6801e89e5b4daf1e5a1a41fe577c119e54da7b3e542f83be541787ce483e165e3735aeee3267a97e3259c4ce2e68f6fe2c10b79e1c1513be164f719e163a4abe0b0c46fe0a17cace0620ad5e032bb3fdf9bd708df04a407decc1ed2dea4ce9ede53d5edde4beef0de3eef08de29ad41dd889314dd580b4fdc530cc6dc240b61dc08c412dbe10228dbbc2d29dba5c180da2d9e85d7f5eb5cd798ea71d761bad8d74edd41d6d828a2d63b0657d51f2d11d51552b6d436cf52d4053f7e
  | 6, 9 => 0xff99db15ff844943ff2ee50eff0d80a2fe6faf54fdfbf995fdb6049dfdaefc54fd52bc6afd22e068fd03f230fca6220bfc82b88ffc02cecffbf5559cfba0428cfad792e2fad3ffe0facfb439fac0f34cf9f0e2f7f9236a9df914bcf6f8cfc7b4f7f56088f777c7d7f6b5bc52f6602d42f62b4b74f585ad9ef4fbad49f459523df3fe9935f32379dcf2ab5983f17d1e6cf0b9b9e0f0a82380efa703a7ef3eb845
  | 7, 0 => 0x196926bf194d07b418bc18ae18b98c2017941e3716ed244d169ad4dc1658ec56159b56a615303b8814ffc7cb14c25be7147ef837144456111435991e14352eb4141f8fdd140ddc3213ec0a3313b478a213a260fd1321916911c9fc5910dff4ad108cbea210739a89106602d20f741bf20f1633bb0ecd7e060eccb7400e9e27910e62c7b30de1f81f0db6ae630d40c0c30d31a8270c11c00d0ba05b630b8bbf6b0b5d6d290af2840f0a5133e10a4a18090a42f49509d69a7109c8d28f098a3f7e085dcf47080127790700687906e4120e05af3368058c8cb80544cdf60499b2c10451cc9a03343bea02fbbdeb01dd076b01c0cf2f0185e19d00f26ece002f4827
  | 7, 1 => 0x3dad5fbf3cc117773ca49d893c5cd0913bcc4b8e3ba453603b8c25f93a9cdd1a3a4949613a4179283a2919be3913ae5c38ebe293386dc6753797b31a376a4f693661bf25358f846f35895b04352ef43834bd92e333ac494931f655bf31c32ec331b30d7c315f0dca3092a0e22ff00c9c2cfda1512ceb381e2cc710002c9d909e2b5379482ad2a9b42ac299d12aa9504828f2496d28a5bcb428910cf82818739c2733a62a26c74c0624f1d90e22f2b39022af2a83225227cd21f40ce020c3fe2c20bd10b42039fdd71f97a2cb1eb180c41d0c61251cbb6efa1c1160c61c02e4e51b9b06e31b5f5bff1ae554351ae156291ac2a53e1a01f53119b15e6819728323
  | 7, 2 => 0x6013f4555faaa4325f10dd595ed2ab605db7a25f5d017f515b1760205a0f56b1592b668a58bcfd2357c4634856c7b29456713ef9563a3637555e780a5391b86c5360be5f533db7de52eda10b52b2351451b4732951646639509f8ca3509cfade50429db54f85907a4f82c8fa4f2308104f1c75a54d8457f24cae6cf64ca3de694c8d80f44c50a0f34c26f1244c1021324b36c4a04a6cd03a49c137dd48a30f4847f7376147c0936847b0d43a477294e646e757da46cd9c504541e84844aae862448b58424488eff643cfd02243a4ce574353d32142ea7fa942a809fe42694ba6417604ab410be4d840c92568409f8ab43fd89f2f3f0ac68d3eca17bc3e51fe3b
  | 7, 3 => 0x8682d83b861a5c8185b3ccb1857f377784fccbd184135e9583b31a7d83490ab0824f20f68130b34b80b185228077f7197f2d59fd7dd14b2e7db0481d7c3a52057ac3e1087a98c065795af53878e4f5a278101b4377cbd18277b25d08773a3b4c7723946b770282c076abcfae764d3db575a337077278be2071e3fb2171a8d4f07162e77e70f15046705ab05b6f36b6b86ee55b736e7107e06e0cb12c6dbfad186d7b8cdc6cb455396c62464a6bbf6b7e6afb3f026a75398c69da4585690b0d3968f8c50e686021f667e36ec267d35725679e3ab8679b211f6722ad0067103ec56689a5d1664a2e4d6525ac4a644d152063d8096f62a89ff760c081b7608a602b
  | 7, 4 => 0xa039bc459eccf3839e86591b9deb9d439ce2885c9ca6bdbc9c31e4e49bea8a5f9bca85189b4c7f429b2fddca9a31aaa699d4553f99d276fc9972845b9946354f9941b91698e1de9b98c698489839f57d97fb54b097e4107297942172978477cd967edfc8956af0e4956a5a7b95546bd094ea215094dbd1b494acc9529492ddb29353153f93494f8992a9353792a884949244de839242763791ebe8bb915ed340914b1dc690dec3a290943691902d5b0c8ffad9b98f8b65ae8f0950aa8ed4acb68e9d72eb8e6a85208d8425078cac4f718c29f8e18c0b847c8b9a7c8c8b3625d88ac1d32889e60ac8895dd9a1895adeb088c8f8608888a3fa8765a6d0868acfaf
  | 7, 5 => 0xc169a7a0c11b76cfc060a091c026c9e4bf75efa6bf51c55bbebd2cbbbe769f18be620e8cbde6d522bdb86e86bc896e54bbc01f92bab4727aba47a138ba2b822dba11faf3b99fd817b9653685b90cbe98b8db3bf4b7f96484b7794bf6b749d50ab6ff2650b65b2236b5e0fc76b5a1bf82b4659c05b275c1e6b1838f47b15805aab0b62913b0b06ff8affa9edcaf359018aeec9bcaae107fabae08364cadf62d26adf473f8ad7136f2ad08763cac719787aba7945fab7128a0aabb0592aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba77db8c7a708bb6da64e8b36a5ef21d7a5cfa42ba4a77657a3ac4ce7a2878a77a14d2a6ca12a23a9a0c6aa12
  | 7, 6 => 0xe604fcffe5f93c5de5f2c308e4386609e3e1ec07e3c8fa22e2a22ed1e2848539e2760958e1f09bdde1df1b87e183f5d5e17cf3aae0cb2df4dfb8f64bdea4ce9ede53bb01ddda770fdd88a1d8dd44ebefdb2c04c2dae1e332dabcacbbda067d68d80e38fad7593a2fd6363344d5fbd361d4b5a9d7d43a869fd358ca24d2c7c583d205b6aad175aa0ed111535ad0bc3a17d03a22d3cff609b7cfa211b3cf64937bcdef810bcd52d7cdcd10f587cc2257dbcb78c448cad7f953ca62e07fc9d81675c9ac6cdec98e47ffc972257ac90dcec6c82a4e78c7abb727c6b0bde5c66c1ee5c629c73fc58557c3c5825014c47d69b0c3753fb4c2d474bfc2157f87c18ac36b
  | 7, 7 => 0xff123350ff0a3806febb539efe3ef46efdf4a2a0fdbbdf89fd76da79fd1304b1fc4e4806fbadfa39fb81b1b6fab21684fa359d84f92dd199f8ec2452f879cc89f77c0b91f75ba0adf71c65bbf61649e1f5380deef46969daf44d6af7f3daa720f1dccc71ef2e9b0fee9b0dd6ee12c54dedacebacece046c1ec907bd6ec4ae460ebed4b1aeb7c0bb4eac36ef1eab44034ea8d40fdea5d0618e9e3dfc4e9877a69e88d9bf5e84d8b5be7f44a52e78c552be72b167be6527f1ce60ac73e
  | 8, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871debde6d522bc896e54bc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c9311a7b38f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000fffffffff0f0a0a0000000000000000000000000000000000000000000000000fff0faf0fff0faf0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeaaaaaeeeaaaaa000000000000000000000000000000000000000000000000cccccccccccccccc
  | 0, 1 => 0xe0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000fff00000fff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8
  | 0, 2 => 0xccccc8c8cccc8888000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000fff03330fff03330000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee
  | 0, 3 => 0xfff0aaa0fff00000000000000000000000000000000000000000000000000000fffaaaaafffaaaaa000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000fff0aaa0fff0aaa0
  | 0, 4 => 0xeee0eee0eee0eee00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0
  | 0, 5 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0
  | 0, 6 => 0xfcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c80000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc00000ccc00000
  | 0, 7 => 0xffffaaaacccc8888000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffc0ffc000000000000000000000000000000000000000000000000000000000ffc00000ffc00000000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000ffc0aa80ffc0aa80
  | 0, 8 => 0x6666666666666666000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000aa55aa55aa55aa55000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000fffcfffc000000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000000f555f000f555f
  | 0, 9 => 0xf0f0f0f0000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000000f000fffffffff000000000000000000000000000000000000000000000000eee0aaa0eee0aaa0000000000000000000000000000000000000000000000000fefefafacccc0000000000000000000000000000000000000000000000000000cccccccc33333333
  | 0, 10 => 0xff00ff00ff00ff000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000fffffffff0f0f0f0
  | 0, 11 => 0xffff3030ffff3030000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005f5f00005f5f000000000000000000000000000000000000000000000000003f003f003f003f000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 12 => 0xffc8ffc8ffc8ffc8000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000fffffffffff0fff00000000000000000000000000000000000000000000000000000444400004444
  | 0, 13 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffff2222ffff2222000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000fef0fef0fef0fef0
  | 0, 14 => 0xffccffcc000000000000000000000000000000000000000000000000ffffaaaaffff8888000000000000000000000000000000000000000000000000fff0fff0ff00ff000000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ecec0000ecec0000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa
  | 0, 15 => 0xffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ff00ff00ff00ffff0000000000000000000000000000000000000000000000001111555511115555
  | 1, 0 => 0xff003300ff003300000000000000000000000000000000000000000000000000ff00ff55ff00ff55000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 1, 1 => 0xffffaaaaffffa0a0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000cc88cc88cc88cc880000000000000000000000000000000000000000000000001313131313131313000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0
  | 1, 2 => 0x5050505050505050000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000fffffafa0000000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000fff0fff0fff00000
  | 1, 3 => 0xdddd0000dddd000000000000000000000000000000000000000000000000000000000000fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0f0f0000000000000000000000000000000000000000000000000f5f50000f5f50000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 1, 4 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffffff00aa00aa000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000ff00ff00ffaaffaa
  | 1, 5 => 0xffff1111ffff1111000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000fffc0000fffc00000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffff3300ffff3300
  | 1, 6 => 0xf0f0000ffff000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000fff8fff8fff8fff800000000000000000000000000000000000000000000000000ff00ff00ff0000000000000000000000000000000000000000000000000000ff00ff00cc00cc0000000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000ffff0000ffffaaaa000000000000000000000000000000000000000000000000ffffffff0c0c0c0c
  | 1, 7 => 0xfff0fff0ccc0ccc0000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ff00fa00ff00fa00
  | 1, 8 => 0xffffffff000f000f000000000000000000000000000000000000000000000000fafafafaf0f0f0f00000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ff00ff00fff0fff0000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8000000000000000000000000000000000000000000000000ff550000ff550000
  | 1, 9 => 0xff00ffccff00ffcc000000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000ffffffffa8a8a8a80000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000000055550000ffff000000000000000000000000000000000000000000000000005f005f005f005f
  | 1, 10 => 0xeeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ff00ff0055005500000000000000000000000000000000000000000000000000ffff0000ffff3333000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffffbbbbffffbbbb000000000000000000000000000000000000000000000000fcfcf0f0cccc0000000000000000000000000000000000000000000000000000000000005f5f5f5f0000000000000000000000000000000000000000000000000000000077777777
  | 1, 11 => 0xff30ff30ff30ff30000000000000000000000000000000000000000000000000ff00ff00ff33ff3300000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000ffffaaa0ffffaaa0000000000000000000000000000000000000000000000000b3b3b3b3b3b3b3b30000000000000000000000000000000000000000000000000077007700770077
  | 1, 12 => 0xfffafffa00000000000000000000000000000000000000000000000000000000ffff000055550000000000000000000000000000000000000000000000000000ff55ff55ff55ff5500000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300
  | 1, 13 => 0xff00ff00ff00aa00000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffffffaaffffffaa0000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000ffffffff05050505
  | 1, 14 => 0xff00ff00cc00cc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000fff0ffa0fff0ffa0000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000ff50ff50ff50ff500000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000fffffafaffffaaaa
  | 1, 15 => 0xaaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffaaffaa0000000000000000000000000000000000000000000000003333777733337777000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000ffccaa88ffccaa88000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee
  | 2, 0 => 0xeeeeeeee000000000000000000000000000000000000000000000000ff55ff5500000000000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff3333333300000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000007777777777777777
  | 2, 1 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000ccccccccc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e
  | 2, 2 => 0xffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 2, 3 => 0xcccccccc000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffffffc0c0c0c00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000f0f00000f0f
  | 2, 4 => 0xfff0fff0f0f0f0f00000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ffffffffeeeeeeee0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 2, 5 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000ffffffffffffcccc
  | 2, 6 => 0xffffffccffffffcc00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50241007403014000440180802004
  | 5, 0, 0 => 0x4808460b022860040002089414160108440a0a0f808000450f00c04000228283a090e06d414090d06408a0a0c000080d50502404170228282c090a8114140e0100028a0a0980800045050481211082828120f058114060e000101aa0c0480816045
  | 5, 0, 1 => 0x502410360228286a021a00141409010d066a0307008003250505804310a280c04001801141416048005ea0e17008000450504c040416a8b0520200011456160484420a16048a800045050a450000228282c021389944a030100008a0a0b00848045
  | 5, 0, 2 => 0x30a404000228280a1a00011414160480884a0a0f00800205050588200022828300200011414020001080a3f048087c0450b00c0421022828121c1e80142c090100078a3b1d00800045050a404390228287002000114141d048dc0ea0a0c00800325
  | 5, 0, 3 => 0x50589a0f1328283002020b5498030100008a0e01000084b50500894000228249202000114060e010105aa0a04844680050b02404480228282c090111d414090101c16a4604808720450186004000228282c0200115414092202c08a430700800045
  | 5, 0, 4 => 0xa0e82422105
  | 6, 0, 0 => 0x281c020001040c00050240400021758000a0480800042e30001409000101a5b600028120200010b4c00050580400021658000a0b07000582bb000141d14800080d6000281202081584cc0005154040002139800530700800041130002c0304800080d600028a8530100008c0005058a402000118000a28824082d06b000a00927800084e6
  | 6, 0, 1 => 0x2404001913844c0005058aa02020b58000a0b000080d32b000c8090100008226000282c0200010c6c0005024220031011800610b00c040002300014090100008606001402c09278105ac00050246e36021398002b0b02404000230001409010001632600028be09010105ac0005078a602000118000a0b02404000a3000141d2997800046
  | 6, 0, 2 => 0xac2c350100008c00050581202080998000a0b1b80431023000a01d0493c0004600028da090100008c00051b01202000118000a0b1ac046a16b0002c4329808000460002852020002c08c000b000080d348898000a0e824040416b00014163400800046000282c670100008c0005058a602020b58000a33024040002300012021195800046
  | 6, 0, 3 => 0x282c091b81c08c00050241e00310118000a0e8246e360230001409010105a7460014c06020018808c0005024041b398118000a0e8240407003000141d35808006a6001c8e2090100008c000500800322b9398000a048083662023000141d2980800046000581202190b444c0005074aa02000118007004808006237b00014160c00800046
  | 6, 0, 4 => 0x7452020001044c00051441202000c98005104808082d11300014163c8080004600028a60200010e8c00051501200020358000a0b008642d2bb00014161480800326000282409010105ac00050240400021e1800160480800043bb0003a090100064226000282c35010404cc00051d81202000118000a3a80800042730002c530100064226
  | 6, 0, 5 => 0x28a202020b4aec00418581202020b5800820b0240400023000140901001020460020012020018808c000505812021c8118007f0b02404003f3000147d04808082d6000283a02000c8aec00391f012021f0118000a1294c04000230002c0901000087b6000282c75010105ac000480800042d8898000a049e8040416b00014122980800046
  | 6, 0, 6 => 0x283a09000101ac000b0b81202000c98000a0e8240419023000148601000085b60002804344280008c00050246e7a1b0118000a0e824500002300108460480800046000281211000109cc000500800042b96d8000a3e94c04000230001409010d000326000283a750100008c000b0080004328898000a299e804000230001416048105a0d6
  | 6, 0, 7 => 0x2812020002c08c00160741202000118000a0b14c22000230001409000101a7460014c0602000109cc00158240400310118000a0b22c040416b000141d4500912046000291009010105ac0005024041b021398001604800640d113000e00901000de4e600028a2870100008c00050581211020b58000a0b0240421023000141635800d40d6
  | 6, 0, 8 => 0x2922090100008c0005024041031099800162980c040416b00014164800800046000283a8b0100008c000523c1202000118000a0b000640d2bb028128e01000c4047000282409000101ac00380581202378b58000a0b228048d023000145301188082d6000282c090101118c00050741211000118000a0483c000427300014090115800326
  | 6, 0, 9 => 0x2404230018808c00051980400021958001d2980c040002300014120484400046000282c090100064c00400240400021398000a3e824000406b000141d0480836046000581202020b444c00380741202001bd8000a0b1ac040010300014093d000080d6000282c09078105ac0038058a602001bd8000c0e8240400023000e4160480924046
  | 6, 0, 10 => 0x28d609010d000c00050586a02000c98000a0b229120406b000147c04808082d6002002c09010105ac000b0246e36020898000a048092c000230012a1d0480800046000282c02020b4aec000e8240400020898001629808000425b0001409010c9282d6000282c02001a926c000b14c0400020898000a0e8241e000230002c550100008226
  | 6, 0, 11 => 0xac1202000109cc00050591600020358000a0ea18040002300014094e00800326000282c371b010aec00051c41202000c9800800e82404000230001409310105a0d6000240400021d044c004d8593402020b58000a3e14c0400023000141d01000085760002812020001132c00051441202000118000a0b02530004bb00014530100064946
  | 6, 0, 12 => 0x2804000215ce8c000514c1c02000c98009b0ea68040002300144160480800046000283a090100142c00380581200378358000a29808082d2730001416450086204600028a600310101ac000502404340009980016010006457113000141650008000460002812024f80064c0009024040002089800162980800044f300014164e80800046
  | 6, 0, 13 => 0x28d809010105ac00050594e02000818002b0b14c0400023000146404808003260000c1c090100008c000b0240004068898000a0480800a602300014162980800146000282ca5010105ac000504804000215d8000a52024000406b0001409010404c4e600058a603000101ac00158581202020b58000a518080062023000127a0100008226
  | 6, 0, 14 => 0x282c53010404cc000505800040695d8000a07008000432b00014ac2980800046000282c091b01156c000502400324a0358000a0e94c040416b000141d528080004600028cc530100008c00052a8121a00011800090108c0004273000141d0100008636000282c0019034d2c00052a41202058118000a54024040416b000561d0480800046
  | 6, 0, 15 => 0x2c412020001044c0015848120200011800b00b024040002300014af04808000460022012020001044c0004808c40416889800720b024043e19300014180480800046000581202118105ac00050743002000118001604ab804001930002c090880008226000283a09010404cc00051f01200020358001604ab4040416b00014090102c6c046
  | 6, 1, 0 => 0x281202022505ac0a0e824040019811c000a0e8a404001930002c090106c082260005806090100064c00050fc1202000118000a0b04400042bb0003a090108c000460014c04003101044c00050580404169a580016171ac0400023000145104808642d600058a6021180008c0005024082d069398000a0e808000459300136164d000080d6
  | 6, 1, 1 => 0x283ab60100008c00050586a02000118000a0b2d42200023000561604800080d6000294602000109cc00050740400021a5800160483c000411300014160100008b46000282409010404cc00050596602020b58002e32024040002300014880100008576000282c02268105ac000514c0004069398000a0480800322db0001402310105a576
  | 6, 1, 2 => 0x283a09020b41ac005d8581202000118000a5d0240400023000141d0480872046000283ab30100008c0005058a604168358000a0e8089a0002300014160280800046000282c020d810aec000b0249e00022e58000a0eae00400023000141652800080d6000282c02000c8cac00050240400022dd8000a1480800042db00014530100008946
  | 6, 1, 3 => 0x282cbf0100008c00050754602000118000a0b02404005f30005c0901000c4046000282cbd0100008c003e0240400020898000a0b14c042102300056160484400046000283a53000101ac000502404bc310118000a28a1c040416b0001416048404c0d60002404001925044c00050381202020b58000a0b28c040416b00014160780008576
  | 6, 1, 4 => 0x28a6020002c08c00050240400023158000a6200800042bb0002cc30100008226002002c0200010aec00050581211080118000a0b024221013300014540480800326000283a090100184c000530412020001180009010105a4e1130001200310101a2260002980090100064c000b0244600020358000a0100064942bb00014090102c082d6
  | 6, 1, 5 => 0x1c02c090100194c00050240400023258001629808082d113000a0160493c00326000282c09010c85ac00050596600020358000a0b0080004643000141626800080d60002804041695c9cc0005000c4040695d8000a04800089406b00014a31d008000460014c04000213844c00638581202000118000a0b14d8c0002300014162997800326
  | 6, 1, 6 => 0x28a209010105ac000e94c0400020898000a0b0246e361930001416048dc66046001c02cb30100008c001585804000215d8001604808202611300014090100008cb6000282c5e00010cac00050741202000c98000a0b0a4040416b00014162980800326000282ca500010cac00050581210078998000a0b15404001930003a09010105a226
  | 6, 1, 7 => 0x282c0208098aec00050d404003101180016048715c002c300014cf010000874600028a2530100008c000502438021a0018002e048080004273000140901000085b60005812230780008c0067058a602000118000a0e808082d2bb000141d1480800046000282c09000119ac0005024046219811800cc0b0240400023000140e04800080d6
  | 6, 1, 8 => 0x282c6b01001a8c000534c1202000118001617024040416b00014090e000c45860002812d20100008c0004800080d270898000a0b008000432b00014120480800326000183a090100008c000000c1c02000114000a04808680416b00014090002c080d600058120200011a2c000b0240400023418000a0b21c040416b00014090100064746
  | 6, 1, 9 => 0x2800040695c9cc00050580400023618000a3e82404001930002c5317008000460005812041683444c000507412026b8018002c04808000b02300014160487036046000282cd60100064c00053541202000118000a0b1d40400193000040031010ae2260002404000225044c0005024f402000c98000a0b1341e000230001453010d000046
  | 6, 1, 10 => 0x282cdf010105ac0005059bc02000118001d04800080d11300014160100008dd6000ac2c09010404cc0038058120200371800530183804000230002c53000101a2260002812020036c08c00050240456020b58000a6d02404000230002c030100062046000282c09000c81ac00000283002000114001d170240400023000141604809b2046
  | 6, 1, 11 => 0x281202310c85ac000507400040695d8000a0b02422001930002c0901000dee3600028a209000101ac0005000c404069a58000a0b024041071300014530115800046000282c8a0122464c00070240400020898001651808000411300014167080808e0600028dc0e0100008c0005058082d0695d80016019ac0400023000141614800080d6
  | 6, 1, 12 => 0x31c2c0200010cac000b0240410118998000a29808006219300014091a000080d6001c812021f18808c0005024043d000118000a1a80800042730002ca31d80800046000255c020018808c00050591602000c98000a0b024040416b00014530c008000460002404000581044c00052201202000c98000a0b394040072300014090400800046
  | 6, 1, 13 => 0x282c090e1605ac0a048080e0031011c00e80b02404000230002ce72980800046000581202000c844c00010000857270898000304808006202300014160483c0032600029cc090100064c00050586a02020b5800162980c040019300014020002c08576000585c09000101ac0005024043e058118000a04870005827300014160480836326
  | 6, 1, 14 => 0x2002c090100064c00288240400020898000a29838040416b00014160100064576000283a090e000b0c00050481202000118000a0e81404000230002c02020b4ae22600028040031010cac0005058121c003898000a04958000406b00014ea1480800046000283a350100008c00051c41202020b58000a0b008204d13300014090100008e96
  | 6, 1, 15 => 0x282c090106408c0005075de0200011800165000800041130001409010c85a4e6000281200310c81ac004d8593402000c98000a32024040416b00014121a80800046002c02c09000101ac00050581202773b58000a0b02404ec75b0003a0200010ae226000280004069a49cc000b29c0602000118001601808000432b000147c0480800326
  | 6, 2, 0 => 0x5812ae010105ac000500868000215d8000a780240400023000141d000101a696000ac2c090100064c0063858a602000118000a29808003227300014530100008c5600028a6640100008c000502404100581180072048087c04273000144c2980800046000282c0416834d2c0004ab80400021398000a2880800042bb00012021a00008226
  | 6, 2, 1 => 0x58a6ae0100008c000505812f6023d58000a0ebd00400023000141d04808642d6000282cf30100008c0005024ac0f000118000a0b14c043216b001080a1480800046000282c090880008c0005059e402000c98000a0b2940400193000060901000084e6002882c0200010aec00160581202000118000a0b009120478b00014161a800080d6
  | 6, 2, 2 => 0x282c350880008c000502404041696d8000a0e8a4040416b000141d2980800326000280400021949cc000b00c1202020b580016000101a57113000145501000c4046001c83a09010f808c00053e0120205811800720b14c043e02300014b1048080004600140124f0018808c000e8255c02000118000901158000411300014160100008f76
  | 6, 2, 3 => 0x28c809000101ac000502404007d8118000a7d024040002300014290106800046000282c02020b4cac003905812025e0118000901000c4321130003a03048080004600028a60200010b6c0005290120200011800160480846001930002c530180800046000281237310d808c000514c1c00020358000a2894c040416b00014f904808082d6
  | 6, 2, 4 => 0x2988090100008c007f0593402000118000a0b024642d06b00014030700800046000586a020001044c00050596602000c98000a0b0089a001930001402001886457600028120200011fac00050740400021958000a0b025f80002300014160100064696000281c8a0100008c00050580427000118000a04800640d27300014d304808082d6
  | 6, 2, 5 => 0x283a09000c81ac000507412440001180016048087c04823000145404808082d6000282cb50100008c000505812021340d8000a0b14c003206b00204160480809016001c82c091f0101ac0005058120208401800160487000581130002c0901000089e6000283a0901001fec00051d40400310118001604ab8000406b00014164300800046
  | 6, 2, 6 => 0x281c090100064c00050594602000c98000a0b02400048430002c090100009076000282c532f0105ac000b4181202000c98000a6d14c0400023000141604800b1056
  | 7, 0, 0 => 0x4d8283a090100008e0a0b0240410020b5d360a0b14c04000238005616048080004605074120200010aee0a45190120200011c14167282404000238282c09010105b01705058a60200010aee000514c0400021398141604c2404000238282c090100008e374d8282c09010105ae0a0b228d60200011c1409010400004273c08141604808082d7
  | 7, 0, 1 => 0x50581202448105ae0a880581202020b5c141601000085787b8282c5301040000470505812020043808e0a0b024040002435c000a0e824040416b0282c09000f8080d705058128e0100008e0a86058a60200011ce00a0b0240400193c2c14160480800047000282c53010105ad0a050581202020b5c141604808000461380014165280800046
  | 7, 0, 2 => 0x505813130100008e1604870040002089c14160480800046e38295216048080032705058a6020022408e0a88058a60200011c141604808003206b800141d29808000460505813120100008f0a05074120200011c1416358240400193940140901000c4047850282c530100008e0a88858120002035c000a0b02404101330283a090104000047
  | 7, 0, 3 => 0x505812020001064e0a0b0240400130c9c1416048080033023858120200010b02270002404003101044c0a0b024040002415c141604c5004000238002c090108c0004605058120200011dae0a2a058120200011c141d0480800890238282c094d008082d7054403a090100008e0a0b024045e020b5c148a0480800620239c814165980800047
  | 7, 0, 4 => 0x5058040002160aee0005058044d000118000a01000c4042bb26c141604800080d7052a82c090100008e00050580400021a5814160e00800042bb8282c09000101a577050581202000c844e0a0e825340200011c000a04800080d2730283a090117800047053e03a090100008e0a0b14d340200011c14160480800361938282c09010011a047
  | 7, 0, 5 => 0x50581200448101ae0a88058120002035c000a0b28c04000230282c0901000647e705058120200011d6f110b024040002089c000a0e824000406b028120227800c4047000282c53000101ad0a05058120002035c141604840000406b8282c0901000de327050246e020018808e0a8a858120200011c000a0b024082d06b00014165980800046
  | 7, 0, 6 => 0x50581202000c408e7005058120200011c14168b8240400023c28141645808000470002404000213844c50050581202020b5c000a04808000b0231c81416048080032705058129a000101ae0a45024040002139c1416048080004803828241604808000470505812026b80008e0a0b0d4120200011c14168b0240400023940140901000084e7
  | 7, 0, 7 => 0x5058a68a0100008e000500800042b93981416048401e000239fc14160480800327000581202020b444c0a0b1ac120200011ce41604808003e023c6414160480800047280283a090100008e700b025340200011c14160480800048c3828a60e0480800047280282c530100008e0a0b2281202020b5c141d2302404000238282c0901000642d7
  | 7, 0, 8 => 0x50581202000104ce0a0b025ec0200011c000a0b008082d2bb0001416148080004605058a6030100008e0a048080062020c9c141604800080d34b8003a090100008226054682c090100064e000b14c0400020898145104808000416bc282c090100008227050246e02000109ce0a0ea28120200011c2c0901040000411380014160480800326
  | 7, 0, 9 => 0x5058a6090100064e0a0b024044f020b5c1416298dc0400023c70141604808000470505812020001236e000507404000215d81416048080092023c281416010000857785058120200010dee0a44058120200011c000a2882404000230282c090880800047050581237010105ae0a0b00820000215dc14090113c0004273c402c090100008227
  | 7, 0, 10 => 0x5074120200010b6e0a0e824520200011c141d048089e00023829d416048080004705058a6020001040e0a0b024380002161c14168f0240400023940141604800080d7400282c090100008e0a0b0253002000c9c000a0480868000230282c090147400047050581202000c92ee0a0e8246e0200011c15100b00800042bb8282c350100008267
  | 7, 0, 11 => 0x50240400020c89ce2b05058120200011ce00a04808006202382812373d0080004705059c2090100008e7205058120200011c14165382404000238282c090100008657281c02c090100008e000b0240004068898141604808006a193c28e41604808000470505812020001240e0a0b02404000247dc141645024000406b8002c2e0480800046
  | 7, 0, 12 => 0x505812020016064e0a0b024052300011c1416048080004913800140901000c4326050581202020b5eae7f05058120200011c141604808083216b85812020808c00047050240400310101ae0a0b024040002351c146b0480800620238282c090e00800327050581237000101ae0a0b0240400020b5c000a0b000080d2bb48414160480800047
  | 7, 0, 13 => 0x52a83a090100008e0a0b008204d00011c140901000c40411385914090100008227050581202020b5c0e0a0480800621b011c140901000c4041338283a090100008327050581202000124ce0a8d058120200011c14162980800041938282c091b8006c047420282c090100008e500b024040002089c141604c9404000238282c0200010af247
  | 7, 0, 14 => 0x505812980100008e000b00800042b8898141693824040002382a2216048080032700028e2090100008c0a0b14c120200011c140901000c40437b8282c8a0100008577050742c530100008e0a0b154120200011c141604808082d75b80014160487000586050581202000f864e500505804000215dc141d0b024040416b80014161a80800046
  | 7, 0, 15 => 0x3902812020018808e0a0b02404001915dc14161b80800042bb8282c090100064e47000281202000c89cc0a0b024000419035c140901000080d2739c0141604808082d7051ac1202000109ce0a0b02404000243dc14160480800047fbca0141604808000470505812027700064e000514c1c020001182c091b80800041139c0140901000084e7
  | 7, 1, 0 => 0x5058a66b0100008e000b0255c02000118140901000084e113829521604808082d7050240400310105ae00050581202190b581409010006c042738281202000104c4e7050581202020b41ae7005074120200011c141635824040416b8282c5301000620474d8282c090100064e7005058a60200011c000a0b000080d34b0282c8a0100112047
  | 7, 1, 1 => 0x505812020d80008e0a54874120200011c1416048086c0416b800141d0480800326050581202020985ae0a0b025ec02020b5c14a90b14c04000238283a0901000080d7000282c530100064d0a050581202000c9c2c0901000082286b800e416048087c04605074d6090100008e0a0b024380200011c14160480820001938283a1604800080d7
  | 7, 1, 2 => 0x3905812022780008e0a0e824040002099c000a0480800042db0282c090100016047000283a290100008c0a0b0240400022adc00160182404000230282c530100008267050581202003b008e0a0b0240400448c9c000a28824040416b18414160480800047054402c090100064e0a04808000437939c141604ca404000238282c09010105a227
  | 7, 1, 3 => 0x380282c09000101ae000505804000219581416048dc04100238581202000106422705058132c0100008e0a0b024052b00011c141604b1804000238282c0901010de2d705058129a0100064e0a0b024045e000c9c141d0480800041138282c090101c0004705058d60200010d4e0a0b14c040002089c152a0b02404000238283a09010006c047
  | 7, 1, 4 => 0x52a42c09000101ae0a04808000416939c000a0b024003206b0742c09010000822705058dc090100008e0a0b02404000240dc14ea0e82404000238282c6b04800080d7050580400020c8aee162980c120200011c14120480800041339c8140901000084e705074120200010dee0a29824040031011c141629808000437b8282c090100008b97
  | 7, 1, 5 => 0x282c532f00008c0a0e85804000215dce40a0b14c04000238282c09000104c0d700028a8090100008c0a0b29ca60200011dfc0a0b024040002382812020815800047051442c090100008e0a0b0240400024b9c141629808000432bc2815100480800047050581200020365ae0a0b3841202020b5ce40a0b024040416b8282c09013b800047
  | 7, 1, 6 => 0x3805812020001044e0a0b024220002099c00500b0249e00023028121c01000c4047050581200021bc1ae0a86058120200011e5e0a0b0240400023800141604808082d6050741202000105ae0a0b0246e1c00011c141604800080d8db8282c5301000082d70b02438ae0100008f0205058120200011c141604800080d1139c8141d0480800047
  | 7, 1, 7 => 0x38058120200010dee0a0b024000406c81c000a0b0246e36023058d60901000082270505914090100064e8405074120200011c000a0b1ac0400353028a60901000084e70505812020001126e00050741202000118140901000c4042c380014162980800046000282c550100008c50050581202000c9c14160480820000238282c090104000267
  | 7, 1, 8 => 0x2824090100008c0a0b00800040695dc2c09010006c041138581202000104c22705058d60200010aee7205058120002035c000a0480800043a3029f0160480800047050581202004c408e0a0b14c1202020b5e600a0b02404000239402c09010007c0475485812020001044e000b0240400190898e00a0b00800042bb8581202000101a227
  | 7, 1, 9 => 0x28fa090100008c0a0b00800360215dc14160100008262bb8282c0901010d42d7391c02c090100008e0a99058120200011c000a0b1d40400023028120200010649470505812370100064e0a0b024000416835c141d0480834000238283a530480800047052a42c0200010aee000505804001915d81409010007c620238282c090100009047
  | 7, 1, 10 => 0x51c42c090100008e0a0b1ad340200011d360a0480800620238282c090e008082d7000282c8a0122408c0a0480800042c139c2c090100008228fb8282ce504808003270505812020001142e0a0e8240400021a9c14090e00800042738282c5301000086a70b2285c090100008e000505812000203581416048089e00193ccc14160480800047
  | 7, 1, 11 => 0x505946090100008e0a0b024040002389ca00a0b02404000238282c09013b0082d705074121c0100008e0a04808200031011c000a0b22c04000230282c530e0080004705058a609000101ae0a0b02404042c0b5c56160480800041339c82c0901000082270002910090100008c00050240462020b5a14500b024040002380014160484400046
  | 7, 1, 12 => 0x54d42c090100008e0005058120f000118e40a3e0240400023858120200010453470505914090100008e000b14c0602000118141604808003276b8282c090104008267390282c0200010aee0a0e824040002161cc20a0b14c0400023800141604808360460502404001f0109ce1604808000416889c00700b024040037b000145301000c4046
  | 7, 1, 13 => 0x54443a090100008e00400581202000118141604808000465382a22162980800047000282c0200010aec0a0e82404001f011c14160100008579138001409010006494605058a602000f808e0a888581202020b5c141601000082d2bb8282c09010f8082d70005812020001044c0a0b024000435035c141604808000478b8283a090100016047
  | 7, 1, 14 => 0xa0b02404041695dc14160480800042db8282c090100008207050742c290100008e00050240404169398000a04800c40406b00136164d00800046050581202002f008e1629824040002089c14510b024040416b8282c6e29808000474d8281202000109ce0a0b024380002035c1416048dc04000238283a160480800327
  | 8, 0, 0 => 0x5058120200010d4e0a0b14c120200011c000a0b02404000230282c0901000082d7390282c090100008e0a0b0240400021bdc14160480800041138282c09010006c047050581202000104ce0a54858120200011c000a0b02404001930282c0901000080d705058d6090100008e7005058120200011c141d0b02404000238282c090100008327
  | 8, 0, 1 => 0x505812022f00008e0a0b024040044811c15100b0240400023800141d0480800046000282c530100008d0a05058120200011c1416048082000023800141604808082d64d8282c090100008e0a0b02404000215dc000a04808000427302a22160480800047050581202000f808e0a0b024040002161c000a0480800620230282c090e00800047
  | 8, 0, 2 => 0x505812022780008e0a0b0246e0200011c000a0b00800042bb0002c0901000082260505914090100008e5005058120200011c000a0b024000406b0282c094d00800047
  | 9, 0, 0 => 0x14160480800046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 67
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
  | 0, 0 => 0x1c00e703e3f3000000000000000000000000000000000000000000000000003ffffff8600000000000000000000000000000000000000000000000000000003f030c1fe0f3f800000000000000000000000000000000000000000000000000001c00e7030383000000000000000000000000000000000000000000000000003f03fc000000000000000000000000000000000000000000000000000000000033030c1860f07800000000000000000000000000000000000000000000000000001c00e70303830000000000000000000000000000000000000000000000000000e0e3001cec74
  | 0, 1 => 0xe070000000000000000000000000000000000000000000000000003f00001fe00000000000000000000000000000000000000000000000000000000cfcf3e79f0f87000000000000000000000000000000000000000000000000003ffce3e00000000000000000000000000000000000000000000000000000000000e000001c0000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003c03f01f80ff800000000000000000000000000000000000000000000000000033e000187c0000
  | 0, 2 => 0xe000001c0000000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000000c1c10e783e3f30000000000000000000000000000000000000000000000000000000007000380000000000000000000000000000000000000000000000000003f031c1fe01388000000000000000000000000000000000000000000000000003ffc001fff00000000000000000000000000000000000000000000000000000033030c1860f0780000000000000000000000000000000000000000000000000000fce3e71feff7
  | 0, 3 => 0x3f00001fe00000000000000000000000000000000000000000000000000000003f1c00ffe30383000000000000000000000000000000000000000000000000003ffc00ffff038300000000000000000000000000000000000000000000000000331f0cff63f3fb0000000000000000000000000000000000000000000000000000e0e3001cec7400000000000000000000000000000000000000000000000000330000186000000000000000000000000000000000000000000000000000000000e000001ce070000000000000000000000000000000000000000000000000003f00001fe00380
  | 0, 4 => 0xe00700eff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f1c001fe3000000000000000000000000000000000000000000000000000000031cece063ec0b0000000000000000000000000000000000000000000000000000fce3e0000000000000000000000000000000000000000000000000000000000000001fffffff000000000000000000000000000000000000000000000000000000e00000ec700000000000000000000000000000000000000000000000000000000007000380
  | 0, 5 => 0xce0f3009c0c04000000000000000000000000000000000000000000000000003ce3f300000000000000000000000000000000000000000000000000000000003f1f1cffe3138b000000000000000000000000000000000000000000000000003fffffe01c0000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000000000000000000033030c079f0f87000000000000000000000000000000000000000000000000003c00001f8003800000000000000000000000000000000000000000000000000033030c18600000
  | 0, 6 => 0x33e3ef187cfc7c000000000000000000000000000000000000000000000000000000000000e070000000000000000000000000000000000000000000000000003c03f01f80ff800000000000000000000000000000000000000000000000000000fc00e71f0383000000000000000000000000000000000000000000000000000000000000e070000000000000000000000000000000000000000000000000003fe3ff18fcfc7c000000000000000000000000000000000000000000000000000000e00000ec700000000000000000000000000000000000000000000000000000000000000000
  | 0, 7 => 0x3ffc00e01c00000000000000000000000000000000000000000000000000000000e0e3000000000000000000000000000000000000000000000000000000000000e000001c000000000000000000000000000000000000000000000000000000001c00f8fcfc7c000000000000000000000000000000000000000000000000003c03f000000000000000000000000000000000000000000000000000000000003c00001f8000000000000000000000000000000000000000000000000000000000e0e3001c0000000000000000000000000000000000000000000000000000003c00001f800380
  | 0, 8 => 0xfce3e71feff7000000000000000000000000000000000000000000000000003ffc00e00000000000000000000000000000000000000000000000000000000003e00f077c03fc000000000000000000000000000000000000000000000000003300001860e070000000000000000000000000000000000000000000000000003fe3ff00000000000000000000000000000000000000000000000000000000003f031c18e010080000000000000000000000000000000000000000000000000030ff03f81ff0070000000000000000000000000000000000000000000000000000ffffe01ffc7f
  | 0, 9 => 0x33030c00000000000000000000000000000000000000000000000000000000000003ffe000ffff000000000000000000000000000000000000000000000000000000e00700ef80000000000000000000000000000000000000000000000000003ffc001fe000000000000000000000000000000000000000000000000000000000fc03ffffffff00000000000000000000000000000000000000000000000000000000070003800000000000000000000000000000000000000000000000000033ff0ce01c00000000000000000000000000000000000000000000000000000000e0e31fe3138b
  | 0, 10 => 0x3fc0fe07f007f0000000000000000000000000000000000000000000000000000fc00071f0000000000000000000000000000000000000000000000000000003c03f01f80ff80000000000000000000000000000000000000000000000000003ffc00ffff0000000000000000000000000000000000000000000000000000003f03fc1fe0fff8000000000000000000000000000000000000000000000000003f03fc1860fc78000000000000000000000000000000000000000000000000003fff1cffff138b000000000000000000000000000000000000000000000000003ffffff860f078
  | 0, 11 => 0x3fff0c1fff1008000000000000000000000000000000000000000000000000003003001800f000000000000000000000000000000000000000000000000000000003ffe000ec74000000000000000000000000000000000000000000000000000003f30000fff4000000000000000000000000000000000000000000000000000003ff0000fc7c000000000000000000000000000000000000000000000000000003ffe000ffff0000000000000000000000000000000000000000000000000003fc0fe07f000f0000000000000000000000000000000000000000000000000000000000000000
  | 0, 12 => 0x3c03f01f80fff0000000000000000000000000000000000000000000000000003ffc03ffff00070000000000000000000000000000000000000000000000000000fc03e01f0007000000000000000000000000000000000000000000000000003ce0001f9c00000000000000000000000000000000000000000000000000000003fc00e07f00030000000000000000000000000000000000000000000000000000e000001c0000000000000000000000000000000000000000000000000000003fffffffe0fff8000000000000000000000000000000000000000000000000000000e30000ec74
  | 0, 13 => 0x1c00e0000000000000000000000000000000000000000000000000000000003fe3ff1ffcfffc000000000000000000000000000000000000000000000000003ffc0cffff000b000000000000000000000000000000000000000000000000003ffc00ffff0383000000000000000000000000000000000000000000000000003c1ff0ff83ff830000000000000000000000000000000000000000000000000000000007000380000000000000000000000000000000000000000000000000000c00f007800f80000000000000000000000000000000000000000000000000003303ec1f60fff8
  | 0, 14 => 0x1f9cfff4000000000000000000000000000000000000000000000000003ffc00ffff0000000000000000000000000000000000000000000000000000003f03fc1f80ff80000000000000000000000000000000000000000000000000000000e30000ec740000000000000000000000000000000000000000000000000000e000001c0000000000000000000000000000000000000000000000000000003fffffe01cec74000000000000000000000000000000000000000000000000003fff0c1fff0000000000000000000000000000000000000000000000000000003fffffe7030383
  | 0, 15 => 0x3ffffff8fcfc7c000000000000000000000000000000000000000000000000003fe3ff00000000000000000000000000000000000000000000000000000000003ffc001fff0380000000000000000000000000000000000000000000000000003ffc00001c0000000000000000000000000000000000000000000000000000000000001f63f3fb0000000000000000000000000000000000000000000000000033e000187c0000000000000000000000000000000000000000000000000000003c03f01f80ffff000000000000000000000000000000000000000000000000003f03ff18e0fc7c
  | 1, 0 => 0x3c03101f801380000000000000000000000000000000000000000000000000003c03ff1f80fffc0000000000000000000000000000000000000000000000000000000007000380000000000000000000000000000000000000000000000000003fffffffff0383000000000000000000000000000000000000000000000000003ffffff8601008000000000000000000000000000000000000000000000000003ffffff8e010080000000000000000000000000000000000000000000000000000e000001c0000000000000000000000000000000000000000000000000000003fffffe0000000
  | 1, 1 => 0x3ffc00ffff000000000000000000000000000000000000000000000000000000331f0ce7030383000000000000000000000000000000000000000000000000000000e00000ec00000000000000000000000000000000000000000000000000003f1f1cffe3138b000000000000000000000000000000000000000000000000003c03f01f800000000000000000000000000000000000000000000000000000003ce3f31f9cfff4000000000000000000000000000000000000000000000000000000e00000ec00000000000000000000000000000000000000000000000000003ffc001fff0000
  | 1, 2 => 0x33030c1860f0780000000000000000000000000000000000000000000000000000fc00e01c0000000000000000000000000000000000000000000000000000003fff0ce0000000000000000000000000000000000000000000000000000000003fe00018fc00000000000000000000000000000000000000000000000000000003e00f007c007c0000000000000000000000000000000000000000000000000000e0e3001c0000000000000000000000000000000000000000000000000000003ffc001fff0380000000000000000000000000000000000000000000000000003f03fc1fe00000
  | 1, 3 => 0x3fe00018fc0000000000000000000000000000000000000000000000000000000000001fe0fff8000000000000000000000000000000000000000000000000003f03fc1fe0f078000000000000000000000000000000000000000000000000003fe00018fc0000000000000000000000000000000000000000000000000000003fffffff80ff80000000000000000000000000000000000000000000000000003c03f000000000000000000000000000000000000000000000000000000000000000e3e000eff7000000000000000000000000000000000000000000000000003fe3ff18fcfc7c
  | 1, 4 => 0x3f1ffcffe3fffb0000000000000000000000000000000000000000000000000000e000001c00000000000000000000000000000000000000000000000000000033ff0ff87ff07f000000000000000000000000000000000000000000000000003ffc00ffff0383000000000000000000000000000000000000000000000000003c03f01f80fff0000000000000000000000000000000000000000000000000003fffffe003000300000000000000000000000000000000000000000000000000001c0007030000000000000000000000000000000000000000000000000000003c03f01f83ff83
  | 1, 5 => 0x3fff1c1fff100800000000000000000000000000000000000000000000000000331f0ce0000000000000000000000000000000000000000000000000000000003f1f1ce0000000000000000000000000000000000000000000000000000000003fe0001ffc0000000000000000000000000000000000000000000000000000000c1c10e7830383000000000000000000000000000000000000000000000000003fff0cfffff3fb000000000000000000000000000000000000000000000000003ffce31fffec74000000000000000000000000000000000000000000000000003fff101fff1380
  | 1, 6 => 0xf3e000ffff000000000000000000000000000000000000000000000000003c00e01f80ef80000000000000000000000000000000000000000000000000003f03fc1fe0fff80000000000000000000000000000000000000000000000000003fc0fe07f0000000000000000000000000000000000000000000000000000003c03f00000ec000000000000000000000000000000000000000000000000000003ffffe07ffc7f000000000000000000000000000000000000000000000000003ffc001fff0383000000000000000000000000000000000000000000000000003fffffe01c0c04
  | 1, 7 => 0x3f03fc0000ec7000000000000000000000000000000000000000000000000000001c00e0000000000000000000000000000000000000000000000000000000003f03fc1fe0ff880000000000000000000000000000000000000000000000000000e0e300000000000000000000000000000000000000000000000000000000003fffffe063000b000000000000000000000000000000000000000000000000003ffc10ffff038300000000000000000000000000000000000000000000000000000000079f0f87000000000000000000000000000000000000000000000000003c03001f80f380
  | 1, 8 => 0x3fffffe01f000700000000000000000000000000000000000000000000000000331f0cf860f078000000000000000000000000000000000000000000000000000003fc0000fff8000000000000000000000000000000000000000000000000003ffc00ffff0003000000000000000000000000000000000000000000000000003c03f01fe0fff800000000000000000000000000000000000000000000000000001c00e7030000000000000000000000000000000000000000000000000000003ffc001fff0000000000000000000000000000000000000000000000000000003fe0001ffc0000
  | 1, 9 => 0x3c03f31f80fff4000000000000000000000000000000000000000000000000003ffffc00000000000000000000000000000000000000000000000000000000000cfcf3e79f0f87000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000003ef0000fc7c00000000000000000000000000000000000000000000000000001c00e0000000000000000000000000000000000000000000000000000000000003ff0000ffff0000000000000000000000000000000000000000000000000003fc0fe07f007f
  | 1, 10 => 0x1ce0e703ef83000000000000000000000000000000000000000000000000003c03f01880fc00000000000000000000000000000000000000000000000000003ffc001fff138b0000000000000000000000000000000000000000000000000000000007000380000000000000000000000000000000000000000000000000003fff1cffff138b0000000000000000000000000000000000000000000000000033e30c001c0000000000000000000000000000000000000000000000000000000000001fffffff000000000000000000000000000000000000000000000000000000001fffffff
  | 1, 11 => 0x3f03fc1fe0ff88000000000000000000000000000000000000000000000000003c03f01fe3ff8b0000000000000000000000000000000000000000000000000000fc03e01f007700000000000000000000000000000000000000000000000000001c00e000000000000000000000000000000000000000000000000000000000001ce3e703eff7000000000000000000000000000000000000000000000000003ffc001fff0380000000000000000000000000000000000000000000000000003f1f1cffe3138b0000000000000000000000000000000000000000000000000003fc0fe07f007f
  | 1, 12 => 0x3f1ffce0000000000000000000000000000000000000000000000000000000003ffc0018fc0000000000000000000000000000000000000000000000000000003fe3ff1ffcfffc000000000000000000000000000000000000000000000000003c03f01880fc000000000000000000000000000000000000000000000000000000000018fcfc7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f1ffcffe3ff8b000000000000000000000000000000000000000000000000003c03101f801380
  | 1, 13 => 0x3c03f01f800380000000000000000000000000000000000000000000000000003fe3ff18fcfc7c0000000000000000000000000000000000000000000000000000e0e3001cec74000000000000000000000000000000000000000000000000003f1f1cffe3138b00000000000000000000000000000000000000000000000000001c00e7030383000000000000000000000000000000000000000000000000003ffff0ffffff83000000000000000000000000000000000000000000000000000003ffe000ffff000000000000000000000000000000000000000000000000003fffffe09c0c04
  | 1, 14 => 0x3fc0fe01c0074000000000000000000000000000000000000000000000000003f1f1cffe3f3fb0000000000000000000000000000000000000000000000000033030c18601008000000000000000000000000000000000000000000000000003f03f01fe0ff80000000000000000000000000000000000000000000000000003c03f01f80ff80000000000000000000000000000000000000000000000000003f03fc1fe0fff800000000000000000000000000000000000000000000000000031c0ce063000b000000000000000000000000000000000000000000000000003fff0cffff0383
  | 1, 15 => 0x1c0007030000000000000000000000000000000000000000000000000000003fffffff83ff83000000000000000000000000000000000000000000000000003f1fffffe3ffff000000000000000000000000000000000000000000000000003f031c18e0f0780000000000000000000000000000000000000000000000000000e000001c0000000000000000000000000000000000000000000000000000003ce0001f9c0380000000000000000000000000000000000000000000000000003fff1cffff0000000000000000000000000000000000000000000000000000003ffce3ffffeff7
  | 2, 0 => 0x71feff7000000000000000000000000000000000000000000000000003fe3ff00000000000000000000000000000000000000000000000000000000000ce0f3009c0c04000000000000000000000000000000000000000000000000000000001fe3138b000000000000000000000000000000000000000000000000003f031c18e01008000000000000000000000000000000000000000000000000003fffffffe3138b000000000000000000000000000000000000000000000000003f1f1ce0000000000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 1 => 0xe003001c00740000000000000000000000000000000000000000000000000000e0e30000e0700000000000000000000000000000000000000000000000000000000007030383000000000000000000000000000000000000000000000000003ffffc1ffffff8000000000000000000000000000000000000000000000000003fffffff63f3fb000000000000000000000000000000000000000000000000003fffffffff000000000000000000000000000000000000000000000000000000301f00ff03f3830000000000000000000000000000000000000000000000000000fce3e71f0f87
  | 2, 2 => 0x3c1ff0e7030383000000000000000000000000000000000000000000000000003ce3f3001cec74000000000000000000000000000000000000000000000000003ffc001fffe0700000000000000000000000000000000000000000000000000033030c1f60f3f80000000000000000000000000000000000000000000000000033ffefff7fffff0000000000000000000000000000000000000000000000000033e3ef001cec74000000000000000000000000000000000000000000000000003ffff01fffff80000000000000000000000000000000000000000000000000003fff0c1ffff078
  | 2, 3 => 0x1cec74000000000000000000000000000000000000000000000000003cfff3ff9ffff70000000000000000000000000000000000000000000000000000fce3e7030383000000000000000000000000000000000000000000000000003fffffe000e0700000000000000000000000000000000000000000000000000000e0e3001c0c04000000000000000000000000000000000000000000000000003fffff1ffffc7c000000000000000000000000000000000000000000000000003fffffffffff80000000000000000000000000000000000000000000000000000000f3e0000f87
  | 2, 4 => 0x3f03fc1860f0780000000000000000000000000000000000000000000000000000031ce000138b0000000000000000000000000000000000000000000000000033e3ef1860f0780000000000000000000000000000000000000000000000000003000c006000780000000000000000000000000000000000000000000000000000e0e3071ceff400000000000000000000000000000000000000000000000000001c00e0030003000000000000000000000000000000000000000000000000003fffffe71feff700000000000000000000000000000000000000000000000000001c00e7030383
  | 2, 5 => 0x3ffffff87cfc7c000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000cfcf3e00000000000000000000000000000000000000000000000000000000030e3e3181cfc740000000000000000000000000000000000000000000000000000fce3e01cec74000000000000000000000000000000000000000000000000003ffce31fff0000000000000000000000000000000000000000000000000000003303ec1860fc78000000000000000000000000000000000000000000000000003fffffffffec74
  | 2, 6 => 0x3ffff31ffffff4000000000000000000000000000000000000000000000000000000001860f078000000000000000000000000000000000000000000000000003fffffff9cfff4000000000000000000000000000000000000000000000000003fffef1ffffc7c0000000000000000000000000000000000000000000000000000e000001ce070000000000000000000000000000000000000000000000000003ffffffffff078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x377f7fff6ff7ff000000000000000000000000000000000000000000000000003ffffffe6af37a000000000000000000000000000000000000000000000000003fdbfedffafffa00000000000000000000000000000000000000000000000000153d35ef27379f000000000000000000000000000000000000000000000000003fdbfec400824000000000000000000000000000000000000000000000000000334b4e5a6af17a000000000000000000000000000000000000000000000000003ffdb5ffff7fbf000000000000000000000000000000000000000000000000002ae6eb31ddecf5
  | 0, 1 => 0x334b4e5a6af17a000000000000000000000000000000000000000000000000003fd8801ffa4820000000000000000000000000000000000000000000000000000cb4b1a5950e85000000000000000000000000000000000000000000000000003fffffe4008240000000000000000000000000000000000000000000000000002ae4a131dd6cb5000000000000000000000000000000000000000000000000003fffffe4008240000000000000000000000000000000000000000000000000003c93f09f90ff80000000000000000000000000000000000000000000000000003beda57bff7dbf
  | 0, 2 => 0x2ae6eb31ddecf5000000000000000000000000000000000000000000000000003ffc801fff48200000000000000000000000000000000000000000000000000026525a9448e27000000000000000000000000000000000000000000000000000153d35ef27379f000000000000000000000000000000000000000000000000003fd994dffa5b2a000000000000000000000000000000000000000000000000003ffca13fff6cb500000000000000000000000000000000000000000000000000336f6f7b6ff5ff000000000000000000000000000000000000000000000000003fffffffffffff
  | 0, 3 => 0x3fd9b4dffa4a20000000000000000000000000000000000000000000000000003ffdb5ffff7fbf000000000000000000000000000000000000000000000000003ffdb5ffff7fbf00000000000000000000000000000000000000000000000000377f7fff6ff7ff000000000000000000000000000000000000000000000000003befef7bfffdff000000000000000000000000000000000000000000000000003349045a6a713a000000000000000000000000000000000000000000000000002ae6eb31ddecf5000000000000000000000000000000000000000000000000003fd9b4dffa7fba
  | 0, 4 => 0x3fdbfedffafffa0000000000000000000000000000000000000000000000000000242121052495000000000000000000000000000000000000000000000000003ffc801fff482000000000000000000000000000000000000000000000000000298ae451b2ec8a000000000000000000000000000000000000000000000000003fffffe4008240000000000000000000000000000000000000000000000000000000001bff7dbf000000000000000000000000000000000000000000000000002ae6eb31ddecf500000000000000000000000000000000000000000000000000151934cf22379a
  | 0, 5 => 0x1989844ab2391a000000000000000000000000000000000000000000000000003ef7fba400824000000000000000000000000000000000000000000000000000151914ce22130a000000000000000000000000000000000000000000000000003ffffff5ddeef5000000000000000000000000000000000000000000000000003fffffe505a6d500000000000000000000000000000000000000000000000000334b4e41958cc5000000000000000000000000000000000000000000000000003c91b09f907f8000000000000000000000000000000000000000000000000000334b4e5a6af17a
  | 0, 6 => 0x3befef7bfffdff0000000000000000000000000000000000000000000000000022424a1048e070000000000000000000000000000000000000000000000000003cb7f1bf95ff95000000000000000000000000000000000000000000000000003ffdb5ffff7fbf0000000000000000000000000000000000000000000000000022666b314de4f5000000000000000000000000000000000000000000000000002ac2ca10d8c860000000000000000000000000000000000000000000000000002ac2ea11d8ecf0000000000000000000000000000000000000000000000000002ac08011d84820
  | 0, 7 => 0x3ffdb5f5dd6eb5000000000000000000000000000000000000000000000000002ae6eb20008040000000000000000000000000000000000000000000000000003bed845bff793a00000000000000000000000000000000000000000000000000153d35f4d84a20000000000000000000000000000000000000000000000000003ed3fa84008240000000000000000000000000000000000000000000000000003ed0801fd84820000000000000000000000000000000000000000000000000002ae6eb31ddecf5000000000000000000000000000000000000000000000000003ed1b09fd87fb0
  | 0, 8 => 0x3fdbdedefadb6a000000000000000000000000000000000000000000000000003ffdb5e40002000000000000000000000000000000000000000000000000000016513a8f4837e000000000000000000000000000000000000000000000000000334b4e5a6af17a000000000000000000000000000000000000000000000000003fffffe40082400000000000000000000000000000000000000000000000000000242121052495000000000000000000000000000000000000000000000000003027413a05f1050000000000000000000000000000000000000000000000000000264b20058045
  | 0, 9 => 0x334b4e400080400000000000000000000000000000000000000000000000000000037fe000b7df000000000000000000000000000000000000000000000000003c93f09f90ff80000000000000000000000000000000000000000000000000003ffc801ffa4820000000000000000000000000000000000000000000000000000024013bff7dbf000000000000000000000000000000000000000000000000003fd9b4dffa7fba000000000000000000000000000000000000000000000000003ffffff5ddca60000000000000000000000000000000000000000000000000002ae6eb2a22914a
  | 0, 10 => 0x36c0f606f007f000000000000000000000000000000000000000000000000003ffc801fff4820000000000000000000000000000000000000000000000000003d9bf4dfb2ff9a000000000000000000000000000000000000000000000000003ffdb5ffff4a20000000000000000000000000000000000000000000000000003fdbfedffafffa000000000000000000000000000000000000000000000000003fdbfedffafffa000000000000000000000000000000000000000000000000003ffd94dfff5b2a000000000000000000000000000000000000000000000000003ffffffe6af37a
  | 0, 11 => 0x3ffd845fff592a000000000000000000000000000000000000000000000000003003401a00f1000000000000000000000000000000000000000000000000000000037fe000a6d50000000000000000000000000000000000000000000000000000037ba000b7d50000000000000000000000000000000000000000000000000000024a000080400000000000000000000000000000000000000000000000000000027ba00086c500000000000000000000000000000000000000000000000000012c056027000f000000000000000000000000000000000000000000000000001109044a22311a
  | 0, 12 => 0x3ef7fbbfddfff5000000000000000000000000000000000000000000000000003ffc813fff48250000000000000000000000000000000000000000000000000000240120050005000000000000000000000000000000000000000000000000003ef4801fdd482000000000000000000000000000000000000000000000000000036c05606f003f000000000000000000000000000000000000000000000000002ae48011dd4820000000000000000000000000000000000000000000000000003ffffffffafffa0000000000000000000000000000000000000000000000000000024a00008040
  | 0, 13 => 0x153d35e4000200000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffc845fff482a000000000000000000000000000000000000000000000000003ffd94dfff5b2a000000000000000000000000000000000000000000000000003dbff5ffb7ff9f000000000000000000000000000000000000000000000000001411308f003780000000000000000000000000000000000000000000000000000c90b085900e80000000000000000000000000000000000000000000000000003fdbfedffafffa
  | 0, 14 => 0x1bdd7db5000000000000000000000000000000000000000000000000003ffdb5ffff6eb5000000000000000000000000000000000000000000000000003fdbfedf90ffc00000000000000000000000000000000000000000000000000000026b2000a4d5000000000000000000000000000000000000000000000000003bec801bff4820000000000000000000000000000000000000000000000000003ffffff5ddeef5000000000000000000000000000000000000000000000000003fffce5fffc860000000000000000000000000000000000000000000000000003fffffef27b7df
  | 0, 15 => 0x3ffffff4d8ca60000000000000000000000000000000000000000000000000002ac2ca00008040000000000000000000000000000000000000000000000000003ffdb09fff7fa0000000000000000000000000000000000000000000000000003ffc8015dd4820000000000000000000000000000000000000000000000000000000001b6f75bf000000000000000000000000000000000000000000000000003bec801bff4820000000000000000000000000000000000000000000000000003c93f09f90ff9f0000000000000000000000000000000000000000000000000000024a00008040
  | 1, 0 => 0x3c91909f905b00000000000000000000000000000000000000000000000000003c93fa9f90ffc0000000000000000000000000000000000000000000000000003c91b09f907f80000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffee22934a000000000000000000000000000000000000000000000000003fffffe4008240000000000000000000000000000000000000000000000000002ae4a131dd4820000000000000000000000000000000000000000000000000003fffffee22b35a
  | 1, 1 => 0x3ffdb5ffff7b3a00000000000000000000000000000000000000000000000000377f7fef27b7df0000000000000000000000000000000000000000000000000028a6e13195ec950000000000000000000000000000000000000000000000000004101084000200000000000000000000000000000000000000000000000000003c93f09f90ca00000000000000000000000000000000000000000000000000003ef7fbbfddfff5000000000000000000000000000000000000000000000000002882e01190ec80000000000000000000000000000000000000000000000000003ffd845fff793a
  | 1, 2 => 0x22424a1048c060000000000000000000000000000000000000000000000000003ffdb5f5dd4a20000000000000000000000000000000000000000000000000003fffffe4008240000000000000000000000000000000000000000000000000002ac08010d848200000000000000000000000000000000000000000000000000002400a00480060000000000000000000000000000000000000000000000000002ae6eb31ddc860000000000000000000000000000000000000000000000000003ffdb1bfff7fb5000000000000000000000000000000000000000000000000003fdbfedffaca60
  | 1, 3 => 0x2ae48011dd4820000000000000000000000000000000000000000000000000000000001bfa7dba000000000000000000000000000000000000000000000000003fdbfedffafb7a000000000000000000000000000000000000000000000000003bc8801afa4820000000000000000000000000000000000000000000000000003fffffff90ffc0000000000000000000000000000000000000000000000000003c93f0840082000000000000000000000000000000000000000000000000000000037fe000b7df000000000000000000000000000000000000000000000000003bcbce5afaf97a
  | 1, 4 => 0x3fffffffffffff000000000000000000000000000000000000000000000000002ae48011dd683000000000000000000000000000000000000000000000000000336f4f7a6ff17f000000000000000000000000000000000000000000000000003ffcb1bfff4ea5000000000000000000000000000000000000000000000000003ed3fa9fd8fff0000000000000000000000000000000000000000000000000003fffffe427825f00000000000000000000000000000000000000000000000000153c212f272495000000000000000000000000000000000000000000000000003c93f09fb7ff9f
  | 1, 5 => 0x3ffc801fff482000000000000000000000000000000000000000000000000000377f7fe400824000000000000000000000000000000000000000000000000000375b5ec4008240000000000000000000000000000000000000000000000000003ffc801fff48200000000000000000000000000000000000000000000000000004101084000200000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffeeb3fffecf5000000000000000000000000000000000000000000000000003ffd909fff5b20
  | 1, 6 => 0x31a000379f000000000000000000000000000000000000000000000000003c93f09f90ff80000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000036c0f606f0060000000000000000000000000000000000000000000000000003c93f09590ee8000000000000000000000000000000000000000000000000000036e4f606f807f000000000000000000000000000000000000000000000000003ffc801fff7dbf000000000000000000000000000000000000000000000000003fffffe5958ec5
  | 1, 7 => 0x3fdbfed5d8eef000000000000000000000000000000000000000000000000000153d35ef27379f000000000000000000000000000000000000000000000000003c93f09f90ff80000000000000000000000000000000000000000000000000002ae6eb2105a4d5000000000000000000000000000000000000000000000000003fffffe422824a000000000000000000000000000000000000000000000000003ffc909fff4a200000000000000000000000000000000000000000000000000000000001950c85000000000000000000000000000000000000000000000000003c93f09f90ff80
  | 1, 8 => 0x3fffffe405824500000000000000000000000000000000000000000000000000377f7ffe6af37a0000000000000000000000000000000000000000000000000000037ec000b7da000000000000000000000000000000000000000000000000003ffc857fff483f000000000000000000000000000000000000000000000000003c93f09ffaffba00000000000000000000000000000000000000000000000000153d35ef270200000000000000000000000000000000000000000000000000003ffda57fff7dbf000000000000000000000000000000000000000000000000003ed0801fd84820
  | 1, 9 => 0x3c93fbbf90ffd5000000000000000000000000000000000000000000000000003ffffec4008240000000000000000000000000000000000000000000000000000c909084900a00000000000000000000000000000000000000000000000000003fffffef27b7df0000000000000000000000000000000000000000000000000000036f6000b5df00000000000000000000000000000000000000000000000000153d35ee22331a0000000000000000000000000000000000000000000000000000024a0000b5df0000000000000000000000000000000000000000000000000002640b204d0065
  | 1, 10 => 0x3dbff5ffb7ff9f000000000000000000000000000000000000000000000000003c93f09490ca00000000000000000000000000000000000000000000000000003ffc801fff592a00000000000000000000000000000000000000000000000000143531af053795000000000000000000000000000000000000000000000000003ffdb5ffff7fbf000000000000000000000000000000000000000000000000003befce51ddc8600000000000000000000000000000000000000000000000000000000011dd4ca5000000000000000000000000000000000000000000000000000000001afa592a
  | 1, 11 => 0x3d9bf4dfb2ff8a000000000000000000000000000000000000000000000000003c93f09fb2ff8a00000000000000000000000000000000000000000000000000036c0f606f007f00000000000000000000000000000000000000000000000000153d35e505269500000000000000000000000000000000000000000000000000153f7fef27b7df000000000000000000000000000000000000000000000000003ffdb4dfff7fba00000000000000000000000000000000000000000000000000151914ce22331a0000000000000000000000000000000000000000000000000003480e406a006a
  | 1, 12 => 0x3fffffe4008240000000000000000000000000000000000000000000000000003ffc8014d84820000000000000000000000000000000000000000000000000003ed3fa9fd8ffe0000000000000000000000000000000000000000000000000002882c01090c8000000000000000000000000000000000000000000000000000000000010d8482000000000000000000000000000000000000000000000000000112d256b27359f000000000000000000000000000000000000000000000000003d9bf4dfb2ff8a000000000000000000000000000000000000000000000000001411108e001300
  | 1, 13 => 0x3c93f09f90ff80000000000000000000000000000000000000000000000000002ae6eb31ddecf5000000000000000000000000000000000000000000000000002ac2ca10d8c86000000000000000000000000000000000000000000000000000153d35ef27379f00000000000000000000000000000000000000000000000000151914ce22130a000000000000000000000000000000000000000000000000003ffff5ffffffbf0000000000000000000000000000000000000000000000000000035ec000934a000000000000000000000000000000000000000000000000003fffffe4908a40
  | 1, 14 => 0x36c0f604d007500000000000000000000000000000000000000000000000000375b5ede6af37a000000000000000000000000000000000000000000000000001109044a22110a000000000000000000000000000000000000000000000000003fdbf4dffaffba000000000000000000000000000000000000000000000000003dbff5ffb7ff9f000000000000000000000000000000000000000000000000003ed3fa9fd8ffe0000000000000000000000000000000000000000000000000000108044022000a000000000000000000000000000000000000000000000000003fffffffffffff
  | 1, 15 => 0x153d044f27311a000000000000000000000000000000000000000000000000003fffffffb7ffdf00000000000000000000000000000000000000000000000000151b5ece22934a00000000000000000000000000000000000000000000000000334b4e5a6af17a000000000000000000000000000000000000000000000000002ae6ca11ddc860000000000000000000000000000000000000000000000000003ef5b1bfdd7fb5000000000000000000000000000000000000000000000000003ffd94dfff4a20000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 0 => 0x1bff7dbf000000000000000000000000000000000000000000000000003ed3fa840082400000000000000000000000000000000000000000000000000008808000900800000000000000000000000000000000000000000000000000000000000a22110a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffee22934a00000000000000000000000000000000000000000000000000151914c4000200000000000000000000000000000000000000000000000000003fdbdedefadb6a
  | 2, 1 => 0x2640b204d0075000000000000000000000000000000000000000000000000002ae6eb3048e070000000000000000000000000000000000000000000000000000000000b27359f000000000000000000000000000000000000000000000000003ffffedffffffa000000000000000000000000000000000000000000000000003fffffff6ff7ff000000000000000000000000000000000000000000000000003fffffffffca6000000000000000000000000000000000000000000000000000353f75ff27f79f000000000000000000000000000000000000000000000000000cb4b1a5950e85
  | 2, 2 => 0x3dbff5ef27b79f000000000000000000000000000000000000000000000000003ef7fbb5ddeef5000000000000000000000000000000000000000000000000003ffeca1fffe87000000000000000000000000000000000000000000000000000375b7edf6af7fa000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003befef71ddecf5000000000000000000000000000000000000000000000000003ffff09fffffa0000000000000000000000000000000000000000000000000003fffce5ffff97a
  | 2, 3 => 0x11dd6cb5000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffef27b7df000000000000000000000000000000000000000000000000003ffffff448e2700000000000000000000000000000000000000000000000000008a4a121950c85000000000000000000000000000000000000000000000000003ffeca1fffc860000000000000000000000000000000000000000000000000003fffffffffffe000000000000000000000000000000000000000000000000000000031a0000685
  | 2, 4 => 0x3fdbfede6af37a00000000000000000000000000000000000000000000000000000114c000130a000000000000000000000000000000000000000000000000003befef7a6af17a0000000000000000000000000000000000000000000000000003480e406a007a000000000000000000000000000000000000000000000000003ef7fbbfddfff500000000000000000000000000000000000000000000000000012c056027001f000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000043431a5050685
  | 2, 5 => 0x3fffffffffffff000000000000000000000000000000000000000000000000000000000000359f000000000000000000000000000000000000000000000000000cb4b1a4000200000000000000000000000000000000000000000000000000003ae7eb3bddfdf5000000000000000000000000000000000000000000000000003ffffff5ddeef5000000000000000000000000000000000000000000000000003ffeeb3fffc860000000000000000000000000000000000000000000000000003bcbee5bfafdfa000000000000000000000000000000000000000000000000003fffffffffeef5
  | 2, 6 => 0x3ffffbbffffff5000000000000000000000000000000000000000000000000000000001a6a713a000000000000000000000000000000000000000000000000003fffffffddfff5000000000000000000000000000000000000000000000000003fffef7ffffdff000000000000000000000000000000000000000000000000002ae6ca11dde870000000000000000000000000000000000000000000000000003ffffffffffb7a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 310 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 310 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 310 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 310 then wireAt i else 0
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
  | 5 => 7
  | 6 => 356
  | 7 => 329
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd67d3882d3ab8f699d999b1e8cfe7ada4b7597ce286f797e142f1872
  | 6, 0 => 0x2732949c26f8336326c8b869266a57682640d43825eb7b9e253f8be5241a1c8a23a8da9421d6d25820c3fe2c2039fdd71fe205301f97a2cb1f8bbb851f76f96f1e8569621d7550671d3ed48e1cbb6efa1cb356241bdc203c1af080381ae554351a8a316f185ae16017f4260017941e37178f9dc81783d36c167b58e81658ec5614c746c7146dd67813e889c513e23a6c13b13c8e1359c01c10ee9665100e76b80e8fbbed0d8687440d0994b80ce919930c5e56100c2387bb098a3f7e095022a3088b9c37077759310573298d0567fa5105205a4f04ad5dac0496165b0438fa7d03ea3e7403dd3adc03ca4ac60342f9cf03343bea01eda1a001766d8100412c3d
  | 6, 1 => 0x56882d2e563c195a54f6b5bf542488375391b86c529e822851e8184050fc801050350d144f82c8fa4ecd1a174eb4e2dd4ccd68b54c272b804a7ca7504a752b1c4a45571649bb56c1499b5245481c977a4798997147610a6f4735e73c46638c15463cc7e445eb319d45701e22455d53664421a80f439a5b43433fa33f41f44f354197cdb1417c5d4240d79020402f62f5401912e63fa021c53ee66aa53cc117773b7296e23aed69dd3a4c49893a36fff5395f96ae371fff3135586fb735389f9734f766ab34bd92e334761335336f124e336ab0ed330b98682fedf4002c1701f52c05dd8b2baecc1d2ad82ba32ac299d1294cfc67293a4a2327bf8f032733a62a
  | 6, 2 => 0x84fccbd18490d64484689b4d8341e6cc819b4b088192eb9980f382ad8038e4a07f5b88137e6b005c7de26d157dd14b2e7da27d9b7cc20ffc7c355bb07be78f457a98c0657a2269da79e2078079a8eca57854385f7840547578101b437751c4e1772d50a876c3c046764d3db573c3db82736c3eab72d87a3471fe05ed71518ca56ff442ca6fa458616ded31a56d362aea6d2627416c5e9d666a7947906a5146a369904ec9684ea6b867d35725676ecbc26724a55566e4cb6d6539ae4664f83f6463e8e7d063663c9062d8cb5d6226436761c4a0625ff2ebbb5fae7b465f4a5e6d5e8bb1c25d3edab75d0437f15bbe9a465bbb23a85a85e4375a2cc3f458d7e684
  | 6, 3 => 0xbb969c62ba39020eb9653685b95247afb8852f28b75e26bbb574c2ceb533f09fb0b62913b03b1c5fb0167aacaff5a17baf3e8a8faef7fbefaeec9bcaae651889ad70f268ac1a3638ac11b69dab94a992aa4ba25eaa28bfdca99125dda8cc5a0fa8255610a70aed3fa54674b0a4bc745ba406231da2dee76ea24d3e86a13de57ea048e4049ea8900c9e2dbe589dccd3d09c029e899babfd5e9b5bb1f19794217296e949dc9570bdb9956cd1a79311a7b39291bd3191d7069f9180cfe590743dc590584bd4902d5b0c8fc8f4e78e6a85208e0cb6028ce6acb38b34a47b8a65f51b8a4f9bed89082d8288f21cc988b703e687c57053879289638765a6d0863595e3
  | 6, 4 => 0xeb9e1ad9ea3b5d21e9c4d5cfe95e0499e83e85a5e7f44a52e6527f1ce60ac73ee526679de4db98e8e2c5f762e2ba5319e17cf3aae0cb2df4e017b384deea4cc4deb9fbbcde3480bcdcc9e4eedb2c04c2da3781fdd9084f52d804a941d7fb8f7bd78489b0d43a869fd205b6aad1793065d02c02fdcfeb0639cfd29977cfa211b3cf352890cd0e4f52cd029b64ccd7abf8cb7a0fdfcb093aceca011952c9465d40c8e2c485c89d7b8fc87d0e7ec82744dbc802f5cdc7e502ffc6fa342cc6d23c35c6b0bde5c52d6e65c3248b03c2292b6bc1fd94bec060a091bebd2cbbbdfede30bde6d522bdbc8780bda5ba88bc896e54bc2067d6bbff8fdcbbf07120bbc01f92
  | 6, 5 => 0xffe602bdffd2bb21ff4ea4d4ff0eb918feff5658fdf4a2a0fdbbdf89fda5e45cfd93ab53fc9291c7fa9321d7f9963cc4f943fd5ff80adb2cf77c0b91f760f6a9f705f1c8f61649e1f6045146f4b1393ef44d6af7f4211513f389f601f26433dbf1d10e6fef8bcdfbef6b2279ef6847e7ee39e296ee12c54decde4c59ec6f887bec41d777ebed4b1aebdce7faebb11d6b
  | 7, 0 => 0x2d6782ad2cbbaac62ad82ba3292e66d928b52a3026b609292563fe192521fe0625029ba324c4815c242a74e0241a19e723bebf212358f6eb2232fccd2222d264212bd5321f8bbb851ed943511dbf2e791d4bffee1c91f0b51c7f660e1c1d526b1a28899f19e4b4771983ef5b196939d219570811189246be186b8f5c17c2485d17a485a0178028051734dff0167ebc1d161ad833147be17a147387c8131d3b54129b1125122bc8a911f546a60f88aeee0db3a33c0d359d660d16e72c0c23ba7d07852a5a07540f0806d33f7406c8af810626d8910621f9fe05a02dba046cf47e0402104d03edab4903490f6b0346c6ec0342f9cf02f5fddb02c7e1c60122554d
  | 7, 1 => 0x61b0ce8d5fecffb25eec2d245e4e7aea5d3edab75bcd8fcd5ab5abb15a910ab55a24f22f59bf3e13595bb8d458871ddb563d6c9d560409b255fdc57d55e7a0d654bb1162538ed0be5310cae8526f455b52652dd551903a3d51529dc450c1bb7d4ef3597f4e31041e4def43ed4dabcdca4d2f3c8a4cfebf194c4e66fc4b8b4c2a4b5b950a4b0d465449d837ae48be36e947e56217479295b9470ecdb246f3f1d646d9577145d1eda1452bb7f644efaef64433319840fd5c89408d44064004728e3f1911403ef2c9303e22f7d83d7b1e3a3d084ce73c05e1c63b9517d93889bf7238495668375c328c35db23933578c84e313507a630b17a1b30a941482ee5f83b
  | 7, 2 => 0x97e8ce8197941ecf96f519d9966e67f094ffe11f9437159c938d511f9311a7b391ffdd07911bcb6190016c728ff96af68b1d15ca8ae474e18a713de3878389bf8726336285db428985cf5b4385a3bc0f859d96c684d2c17584689b4d84013fe7831991368302b3d6824ebd768128f3f3804dee4d7dd7bdf57dc3c7c37b7c8fb07a5ac63379ff8fe979fc07f678ba6f2e75d4877f739f2b3971cfa26f711403f86f1f7e7a6dad8e6a6c96dad26c50279c6bfb0bf96bf88c416bee9c076ad542766a9da52b69904ec96977dba8694152886874221a67108e526640f86d6608c413655e0be164bb1a6864a8dd9c6438425e6430b85d63ff7f4762df652162125aeb
  | 7, 3 => 0xcedaf033ce16f6e3cda49f1aca94fea2c9ad816cc87c4895c8357a45c708d5a6c68acfd0c5ca4838c4cca2acc43bc065c3827a75c3101f35c0cf08e9c0a94172c09467eac08ae272c088584ac02871debfb0bb14bd15572dbc1d1430bb969c62bb5f66ffb9daa94fb8b93da7b6e02c80b40748eeb19e29acb158ad0fb14a7c74b0bd8805b03b1c5fb0316723afe37ca7af99e6ccaf0a244eacd99b96ac840cc0ac584a90aa7319c3a837e8f9a7de7870a6ea9da8a5dd0329a5937c4ea42a80b8a4234630a3dc3944a3bebdf8a304b735a1f4e361a0e18795a022680c9e60f45a9de491ff9dd97e959cee05e09c26fc249c0a3ca09b0e75849b0132a198fd6fd7
  | 7, 4 => 0xf8037aa5f542c7dcf303c3f4f29bf981f08a2e90f071128bf05ab396f0336d18f00c28baefb5a3deeee8ad45eeca28f2ee18b783ed6973f8ec663512ec58a0dbec01c0ebebf3dd49eb781bb7eb406b8feace13c6eaac3b0bea2a9a5cea15c0d4e9a9cac8e8f3ed30e7baf5ffe73de06ae7311744e7303527e666e665e59e6d1ae50d18f3e45de151e44ff14fe414eaece3412cc1e2f28a81e1edd638e010dfbadf47c1a2df1b03fdde7c5035ddb2f137dd8613dddccedae9dc851221dc5b1b28dc06615adb7c6105db4ac3addb27b5cbdada05f9dab6ff36da5e734ed982c8fbd916e5cfd7fdd228d7c3a15ed5f72ec6d35f5289d2b37aa2d271ba71cf352890
  | 7, 5 => 0xff33d146fee73185fee14d72fe971ab2fcd4c3e5fba0a51cfaa3a2ccf9554771f80adb2c
  | 8, 0 => 0xf9554771c43bc0658ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000000000100000450c920000000450c920000000450c920000000450c92000000000000002
  | 6, 0 => 0x300000000000050000000000002000000000000400000000000040000000000005000000000000200000000c910000000000c91000000000000004000000000000000000000000000000000000005000000010c10000000000000040000000006100000000000000000000000c9100000000000210000000000000020000000000004000000000000200000000000010000000000005000000000000300000450c9200000000000c100000000000000000000000c9100000000000000500000000000030000000000005
  | 6, 1 => 0x4000000000000200000000000030000000000005000000000a100000000010c1000000000000000000000000000100000000000050000000000002000000000000400000000000040000000000004000000000e100000000000000000000000000050000000000003000000000000400000000000040000000000005000000000000100000000000040000000000001000000000a1000000000000002000000000210000000000000040000000012100000000000c100000000000a10000000000000050000000000003
  | 6, 2 => 0x12100000000000000400000000000030000000000005000000001210000000000000050000000000005000000000e10000000000000010000000000005000000000000500000000c9100000000000e100000000000000300000000021000000000000001000000000610000000000121000000000000005000000000000300000000000010000000000002000000000000100000000061000000000000004000000000000300000000000000000000000005000000010c1000000000000003000000000a1000000000000005
  | 6, 3 => 0x100000000c91000000000000005000000000000300000000000030000000000005000000000a10000000000061000000000000002000000000000000000000000050000000000004000000000000300000000000050000000000001000000000000500000000000020000000000002000000000e100000000000e10000000000021000000000000001000000001210000000450c520000000000000020000000000001000000000000300000000c91000000000000002000000000000500000000000010000000000005
  | 6, 4 => 0x30000000000003000000000a10000000000c9100000000000c100000000000000400000000c91000000000000005000000000000000000000000000000000002100000000000000200000000000010000000000002000000000610000000000000030000000000004000000000000200000000000010000000000005000000000000000000000000030000000000001000000000000500000000000040000000000000000000000000100000000000020000000000002000000000000500000000000040000000000004
  | 6, 5 => 0x2100000000000000200000000000000000000000000000000000210000000000000050000000000005000000000000000000000000040000000006100000000000000400000000c9100000000000000500000000000030000000000002000000000000100000000000010000000000004000000000000300000000000000000000000000000000000000000000000000050000000000000000000000000500000000000030000000000005000000000e1000000000000003000000000000100000000000020000000000005
  | 6, 6 => 0x20000000012100000000000000400000000121000000000000005000000000a1000000000000003000000000000300000000000000000000000005000000000000000000000000050000000002100000000000a10000000000c910000000000021000000000000003000000000e100000000000000300000000000010000000006100000000000610000000450c9200000000000c1000000000000002000000000000000000000000040000000012100000000000000100000000000050000000000005
  | 6, 7 => 0x40000000000005000000000000300000000000030000000000002000000000000000000000121000000000000005000000000000000000000000040000000000005000000000000200000000000040000000000003000000000000400000000000000000000000004000000000000200000000000030000000000005000000000000000000000000000000000000005000000000a100000000000000300000000000010000000000001000000000e100000000000000100000000000040000000000001
  | 6, 8 => 0x20000000000001000000000000300000000000000000000000005000000000e100000000000000500000000021000000000000000000000000000500000000000010000000000000000000000000500000000000050000000000000000000000000000000000000010000000000005000000000000400000000121000000000000005000000000000400000000c910000000000000000000000000000000000000210000000000000050000000000003000000000210000000000000050000000000005
  | 6, 9 => 0x610000000000000040000000000002000000000000400000000000020000000000005000000000000300000000c910000000000000040000000000003000000000000000000000000050000000000005000000000610000000000000010000000000000000000000000100000000000030000000000003000000000000400000000000020000000000000000000000210000000000000000000000000000000000000a100000000000000400000000000050000000000005000000000000400000000000030000000000005
  | 6, 10 => 0x30000000006100000000000a10000000000000030000000000005000000000000300000000061000000000000003000000000000300000000000000000000000005000000000000200000000000030000000000004000000000000200000000000050000000002100000000000000000000000000040000000000000000000000000000000000000030000000000003000000000000100000000000050000000000003000000000000000000000000030000000002100000000000000500000000000000000000000003
  | 6, 11 => 0x300000000c910000000000000010000000000000
  | 7, 0 => 0xc910000000000000000000000000000000000001210000000000000000000000000000000000000000500000000000030000000006100000000000000400000000000020000000000002000000000000500000000000050000000000001000000000000200000000000000000000000005000000000000200000000000050000000000000000000000000200000000000040000000000000000000000000300000000000040000000000000000000000000200000000000000000000000005
  | 7, 1 => 0x1000000000000300000000000000000000000005000000000000000000000000010000000000003000000000000000000000000030000000000004000000000000000000000000010000000000004000000000000000000000000050000000000005000000000000400000000000000000000000004000000000000000000000000000000000000003000000000e100000000000000000000000000050000000000005000000000000500000000000010000000000000000000000000000000000000000000000000005
  | 7, 2 => 0x100000000000010000000012100000000000000400000000000030000000006100000000000000500000000000030000000000005000000000000100000000000050000000000003000000000000300000000000010000000000000000000000000300000000000000000000000001000000000000000000000000050000000000003000000000000000000000000010000000000002000000000000000000000000010000000000000000000000000500000000000000000000000002000000000a100
  | 7, 3 => 0x5000000000000500000000000000000000000000000000000000300000000000000000000002100000000000000000000000000030000000000000000000000000000000000000030000000000005000000000000000000000000030000000000005000000000000400000000000040000000000003000000000000500000000000050000000000004000000000e10000000000000000000000000003000000000000400000000000000000000000004000000000000300000000c91000000000000003
  | 7, 4 => 0x500000000000040000000000000000000000000500000000c010000000000000000000000000001000000000000100000000000030000000000000000000000000400000000c9100000000000000000000000000040000000000003000000000000000000000c9100000000000000000000000c91000000000000005000000000000000000000061000000000000005000000000000400000000061000000000002100000000000000500000000061000000000000000000000000a10000000000000040000000000004
  | 7, 5 => 0x50000000000003000000000000000000000000040000000000003000000000000500000000000030000000000000000000000000000000000000000000000000005000000000000000000000000010000000000001000000000000300000000000020000000000005000000000e10000000000000000000000000000000000000000000000000000050000000000000000000000a10000000000000030000000000004000000000a100000000000a1000000000000000000000001210000000000000000000000000000
  | 7, 6 => 0x4000000000000000000000000000000000000005000000000000500000000000040000000000000000000000000200000000000030000000000005000000000000500000000061000000000000000000000000e1000000000000003000000000e100000000000000000000000000000000000000000000000000e100000000000000100000000000030000000000004000000000000200000000000040000000012100000000001210000000000121000000000000005000000000000100000000121000000000002100
  | 7, 7 => 0xa100000000000210000000000000000000000000000000000000000200000000000030000000000005000000000000400000000000050000000000005000000000000400000000000000000000000000000000000000300000000000020000000000004000000000000000000000000000000000000003000000000000000000000000030000000000000000000000000000000000000000000000000004000000010c100000000000000400000000000030000000000001000000000000500000000000040000000000004
  | 7, 8 => 0xe1000000000000005000000000000000000000c9100000000000000300000000c910000000000000050000000000004000000000000000000000000050000000000000000000000610000000000c51000000000000005000000000000500000000000050000000000004000000000000400000000000030000000000005000000000000200000000000010000000000005000000000000400000000000040000000000004000000000000500000000000020000000000001000000000000300000000000010000000000000
  | 7, 9 => 0x20000000000005000000000000400000000000000000000000002000000000000300000000000030000000000005000000000000200000000000040000000000003000000000000400000000021000000000000000000000000210000000000000050000000000004000000000000000000000000040000000002100000000000000000000000000000000000000002000000000000000000000000000000000000003000000000000500000000000000000000000003000000000000500000000000050000000000000
  | 7, 10 => 0x40000000000005000000000000500000000000040000000000000000000000a10000000000000000000000000000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_608 : ∀ i, 608 ≤ i → i < 616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 608 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 616 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 495 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 495 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 40 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 40 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (17215267861751703720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_76579__k10_aux

theorem PEqualNP.Outside.V_meta_76579__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267861751703720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267861751703720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76579__k10_aux.upper, PEqualNP.Outside.V_meta_76579__k10_aux.lower⟩
