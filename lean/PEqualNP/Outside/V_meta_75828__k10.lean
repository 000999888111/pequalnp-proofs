import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75828__k10_aux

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
def goal_31 : Nat := 0xe8a0a000e8a0a000e8a0a000e8a0a000e8a0a000e8a0a000e8a0a000e8a0a000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8a888e8a0a000e8a8a888e8a0a000e8a8a888e8a0a000e8a8a888e8a0a000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (7, 15), (7, 23), (9, 13), (11, 15), (11, 27), (12, 13), (14, 15), (14, 30), (17, 21), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [5, 5, 7, 7, 9, 11, 11, 12, 14, 14, 17, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [13, 21, 15, 23, 13, 15, 27, 13, 15, 30, 21, 23, 27, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [15440845609741]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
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
  | 0, 0 => 0x3ffc0000000000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000030e38f00000000000000000000000000000000000000000000000000000000000cdb6c0000000000000000000000000000000000000000000000000000000000031c7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe4a00000000000000000000000000000000000000000000000000000000003f93f500000000000000000000000000000000000000000000000000000000003aefbf00000000000000000000000000000000000000000000000000000000002ddb6c0000000000000000000000000000000000000000000000000000000000177dff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 35), (5, 13), (5, 21), (7, 15), (7, 23), (7, 39), (9, 13), (11, 15), (11, 27), (11, 43), (12, 13), (14, 15), (14, 30), (17, 21), (19, 23), (19, 27), (19, 51), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 5, 5, 7, 7, 7, 9, 11, 11, 11, 12, 14, 14, 17, 19, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [35, 13, 21, 15, 23, 39, 13, 15, 27, 43, 13, 15, 30, 21, 23, 27, 51, 21, 23, 30, 27, 29, 27, 30, 29, 30, 35, 35, 39, 45, 53, 39, 43, 45, 43, 45, 47, 62, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [7929283349781, 64017496149275, 20920972021013, 21140736975643, 66220764368158, 15441384579853, 21136157117723, 63969429228830, 12340064097563, 40927063906061, 62870739883299, 20938084388123, 5618727265037, 62905066068757, 62905066070805, 12344509735707, 59571315215646, 7895057831181, 62870739881251, 24220096406293, 66220428823838, 5618725164813, 66220428825886, 12293171452685]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 106
  | 6 => 586
  | 7 => 511
  | 8 => 35
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7b6d331740c4a12a
  | 4, 0 => 0xfdf337b1fd64fbc8f7b1a3f0e640a73c947f9eb6389bc99e301a6236
  | 5, 0 => 0x88cc35f6881d8a71871d2eb881bceeda7ddfc3857a068e4d79c47755792d301478f95c1f6bef7e7c6b006ef06a0153b2686fdad0686d9fcd6663bc5863c283346153c2fb5def06025a4d674c59df37c558f159b258b4d596584f1dfd57db0b1256975955541f25c8540a24ae4e8626c74d0bc2944c84361e4b6ca17c4a279e1449e3780f47ce0de14620119a457a8313424d29dc4072612240472c733cf59fa7388432a637b9bc9835e82dcb355d1cd43420ed1033dba0d232a9cc702e6e64012c79a9c22bf186772499d9ca202215df1efd07ca1a077bf218bfb06711ffacb51082b2830e82a3f80d5f57180d213aee0ca3b5de08ec82fa07093d2d059e9a86
  | 5, 1 => 0xfe46edd9f843a546f3a68e73ee1d34efed3afeafed30d33ce84341c0e22d262ae00b8f5adff948f9dea4af75de56981fdd1a5b1cdc9cdc4bd92fa376d8a19c4cd7c182b5d2b7c76bd214e2d1cc4c8453c8373744c77dfd96c77a450ec4f4d7a6c1f282aebb54bfbdb5a82bdcb4e03a77b451fe8eb434601db17c0975b09f8979ac882e07a7fed1d9a4bde303a2ff17439ac9f35e9aad70ea99bd0b2a98e143668f4176b68ee8f115
  | 6, 0 => 0x13e23a6c13b13c8e12b7be21126c23b31212edd912126c6c11e343ee1184e4d21182c6e910fafe6d10d6ef0210b459a0108dfb000feca8e60f3c20c30f39231c0f323d150f0a2ca10ed48efb0eccb7400ea563de0e3592780dc576640d8687440d15d59f0ce919930c76b2fc0ae213d90a762c270a4b7ec00a403c9e0a3edfed0a0d2c480a077844097f42550962d24b090ca4c608e5298e08c0717608a714d308497536071ebcc6070b6e2706b6b959065b03040630c5f60573298d0567fa510524aa2c04547ac403e8417902f5b12502d338cd027b432e022760e60142d29e0104b42a00d07ad500cc52f70084b00c007eb388004776160024af720010041b
  | 6, 1 => 0x22a81639228dce74225a76ca222f74ff21f40ce021d6d25821bc88db212acd6b20e8f50a20de48f320d3d93220b4a5ca2039fdd72014b8841ffcb5301fe205301fa3d4321f4a28031ed2190f1ea65d111e9e501c1df565bf1de8e6291daf23d21d815c911d7550671d62fcac1ceeaed11cdca4e31cb356241c05c4e21bdc203c1b8989a61b4bbe1f1af080381ae554351a3d0b5f19b9c8681932068f18daa2e418a1f77718917f9418667dc9185e1bcc185ae160184ec8a0184d71d41841966d1840c5c117e5a7ad17951258178f9dc81783d36c178028051746a36f173fcca6170095b516b79c54167b58e8153315f2146dd678145e7f4914498cb913e889c5
  | 6, 2 => 0x3a60712939df606639a6d15b396b594f395f96ae3952b44c394fcac637a5ab2f362870753582312935389f973506da8334d6594234bd92e3347c4ac4344e166f340c055d33eeb11b33e111003395cf30338dc01b3387c5c43385f8263342c8b8329818b0325fad0132008a2931be316231747fcf314fc4ae30d6f4ba30b17a1b3020be7a2f4894ad2f364e4c2ee5b6912ed00fd22eaac7592e7596672e70df342e346ced2d7eac952cfd4cb22c9221e72c81232c2c05dd8b2baf016a2ae868082ad82ba32a6538b32a410c03298caa2529676491285367de27bf8f032728ddce26aab89b262f9faf2608ac4426057a5825c57df725b515bc23a8da9422b577c8
  | 6, 3 => 0x4fd63c634fce462c4ed591294ecd1a174eb232304e4076434d0123ee4cad02654c9e5ede4c3ac3c24be7f4694b3060ba4b2d2a544b225d2b4a993d914a974fec49aef55f494d6eaf4947355048ef7a5e47ac8bfa47a969a647a37985479899714762397845f7656044e31715441e71a943cfd02243a4ce57433fa33f4323f83b42d567a842a5c751421efd3341dc42dd4197cdb141814761417c5d42409f53bf407261223fd129013f4b285f3f313b653f12d8e73ebf5c103e51fe3b3e12c7723d7b1e3a3d3209773d1009e13ccba3f23cc117773c904c443c153f903bcc4b8e3bc9815f3bc2caa43b8728983b3a508c3aefc9ab3ae2a9193a7feac33a728eb6
  | 6, 4 => 0x6539ae466514317164ef0a7e6452eb0d6412729763c2833463877279632c349262d8cb5d628562b16218058a61b265a1617feb5d6130f73c602bb2d36014a9d05fe924465f734c1e5f3c4a0f5f16df6a5ef83f6a5e7f55035e71f8f65dd275755da62f275d9e8de65d915def5d6eca4c5d03b9ec5cf2b5ff5c8e153c5bc4aaa55bbb23a85b59c6745b4dc5895b45a6f85b3a8c005b0f4bc15a85e43759cc583a59af2fc258d7e68458bcfd23589b9a1a58814a3c578562665745e0fb56d858735697767c5630c6f7559b0952557f5c91557784d654d7e45d547db4535457b0ed541f25c853b79f1453ac12f0522cd75c518ce16f50fcb6f250eb0a34500ea860
  | 6, 5 => 0x82e41c9182771924819b4b088103242c80f382ad807da9b37fa1e4517f5d02fb7eed42a27e6b005c7de64f3c7d9e80da7d73adbe7d6b27ea7c2a65757bb3936c7a1a3cad79c47755797ec6d17976ef16796125a87910669b78b54dc17891b1e4784a37a477c76e4b772d50a8764d3db5760b20f27603a2dd75d13e92758c4baf74391d8f732bf0c271fe05ed71c71b6c71b8b9ee715da114714ed3937086eda0706fc19e6ff14a9a6f85864d6f2dc9df6e13b8366df384186d5d4dc16cd020406c5e9d666ba2e3c56ae3ca936a962b24698d9ae06907c708689eda76681ddbe96817ae0e67e495196785dc5d66e4cb6d66cfa9b5667b89e26624a08365c7f1e1
  | 6, 6 => 0xa059fd589f67cab99f18498f9eeb47399c72a3fe9bd345fc9bc6cc179b9ffdd59b5bb1f19b450a139b27740c9aa6da719a6cd13e992c9f8b98b5e8a7988f9e29988d0e03977621a496c57ec896bc370a95d47bb295ce1225958d3b069582637995225003946f1f6a943e93bf934f2dc4934c35989309a0c392c42ceb9237841891d7069f9180cfe59129b39190fb28698f8431c68f6a7ab58f648a5d8f40cfbb8ec5c3078e26e5f78d7ea7078d5a4cea8ce6acb38c8a602e8c0b847c8b047cde8ae435ad8a7a9db889f2d53c89cec5d188fcfe5588ad1ada888a4536880cdd5b8786dcb9862eae4f85a4a1268577d88584fccbd1849fcae683a276fb8341e6cc
  | 6, 7 => 0xc802f5cdc6efaa1ec67ef0fac484c5f5c4596798c430c904c406c3f6c3a85e1ec3248b03c2d474bfc28ba3fdc1f7f2dcc1438dfbc0c5fa01c0c020cbc0aefa8cc060a091c00bab3abf7ce44dbd15572dbcecec10bc8b9d4cbb9554cdb792a617b749d50ab6b24ed4b6600f06b64a478cb5a0c1abb533f09fb4576ebcb4081b57b3b8f888b34b2de9b2c52d47b2a179deb2a00218b2295fe2b03b1c5fb0167aacaf5aa227adce3011ad2c0b55acbd3eedac142108ab42051eab3644beaa9b5389aa939139aa4ba25ea99d6bb8a940276aa8fc3611a801fc3aa76b4f4da768b603a6e386d1a6bf7766a6768364a4bc745ba406231da296fa28a1745b98a0ebef1f
  | 6, 8 => 0xfad3ffe0facfb439f93770f2f914bcf6f794c018f6b5bc52f65e2a99f52ebca3f3c7c120f35752b0f2ab5983f1dfc445f0ffaaaef0c1c55bef959e75eeb6c0aeedf3b601ed575de8ed36436aed30d33ced2e695febf5ef64ebed4b1aebd12c0feb1a9bc8e96cba81e7d82b47e5a19da1e55ed9aae3dba162e3963e6de3879866e2923d9de244b903e1d78511e0b0c46fe03ecf96dd8b140bdd580b4fdc240b61dbe1a6e5d854acfdd8078597d666a11bd43a869fd403029ad2fb1f89d29d8d76d25267c8d2355385d214e2d1d1ea4df1d03db7cad000bef7cf6ae6fbce978d00cc68b3bfcc43ba15cbc0ea12cb5b9707ca77f1c2ca2c216cc89b3aa8c8897092
  | 6, 9 => 0xff7df0b5ff2ee50eff0d80a2fdaefc54fd93ab53fd73a413fd03f230fc02cecffba0428cfad792e2
  | 7, 0 => 0x1780280516ed244d169ad4dc168319a4167ebc1d1658ec56161ad833159b56a615303b8814c25be7147be17a147387c814445611141f8fdd141a2b17140ddc3213ec0a3313b478a2131d3b5411f546a611c9fc59108cbea2106602d20feca8e60edcd7070ed48efb0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c11c00d0c0c577e0b8bbf6b0b5d6d290ae68dfb0ae213d90a5133e10a4a180909c8d28f093db6800801277907852a5a07540f0806c8af810626d8910544cdf60499b2c1046cf47e0451cc9a0402104d03a5f4b302fbbdeb02f5fddb02c7e1c602b51b8801dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x2ceb381e2cc710002c9d909e2c81232c2b5379482ad82ba32ad2a9b42aa95048292e66d928f2496d28f185fd28a5bcb42880e0ed2862de56280c081527c93ad12572009524f1d90e24c4815c24bad1af242a74e0241a19e7237a559e2358f6eb2315feea22f2b390225227cd2232fccd21f40ce021da3c20212bd53220bd10b42039fdd7201138cd1ed943511eb180c41dbf2e791d7d6fd81d0c61251cdca4e31c1160c61c02e4e51bd38e271b9b06e31b96e8611b92f38f1b6588df1ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be186b8f5c184d71d417c2485d17a485a0
  | 7, 2 => 0x44aae862448b58424488eff643cfd02243a4ce574323f83b42a809fe424b4c73417604ab4133469f4027bccd400015073ff9d5ab3fe16c1f3fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3b8c25f93aefec363a9cdd1a3a2919be3913ae5c3889bf72386dc67538495668376a4f69375c328c36c151b13661bf2535db2393358f846f35895b043578c84e34d1c21a34bd92e333ac49493387c5c433513a6031c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a941483092a0e22ffd69612f1086872ee5f83b2dadaeb82d6782ad2cfda1512cf45da3
  | 7, 3 => 0x61b0ce8d618d5a7e608a602b6014a9d06013f4555faaa4325ed2ab605e4f53365e4e7aea5db7a25f5d017f515ab5abb15a910ab559af2fc2595bb8d458bcfd2357c4634856713ef95656782a564fc878563a3637560409b255bf66c7555e780a54bb1162538ed0be537f76e65310cae852c780f052b2351452652dd551d26b815164663951529dc450c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54d2885244cae6cf64c9baf514c8d80f44c8364a34c50a0f34c1021324b550f714b36c4a049d837ae48a30f484864ec2d481af57147c09368477294e646f3f1d646e757da4621c46945d1eda14541e848452bb7f64514c0b444efaef6
  | 7, 4 => 0x82adecd882843189824f20f6824ebd7680b185228077f7197f2d59fd7db0481d7c3a52057b7c8fb07ac3e1087a5ac63379ff8fe979fc07f678e4f5a278ba6f2e77cbd182773a3b4c76abcfae768e6365764d3db575a337077547f2db748bed8272c1bc4471e3fb2171cce63970f150466f36b6b86ee55b736e84119e6e160c566e13b8366d7b8cdc6d5d4dc16bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec96986998d69415288690b0d3968f8c50e6874221a686021f6679e3ab8679b211f6722ad0067103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206438425e6430b85d63d8096f62a89ff762615f4b62125aeb
  | 7, 5 => 0xa022680c9f33e81a9ec6680a9deb9d439cee05e09ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189a7f96a99a31aaa698d247e097e4107296f519d9967edfc896221b2195d47bb2956af0e495546bd094dbd1b494acc9529492ddb29437159c941af691935864a69353153f92c42ceb92a935379291ef969244de839242763791869cbe90943691902d5b0c8ff96af68fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078e6a85208d8425078c0b847c8b9a7c8c8b3625d88ae474e18ac1d3288a7a9a9d88c8f86088ad1ada87263362861a5c8185cf5b4385a3bc0f8507f4ca84fccbd184d2c175842625b584135e9583b31a7d83490ab08302b3d6
  | 7, 6 => 0xc8e27018c8357a45c7abb727c47d69b0c3cb5e91c3827a75c2d474bfc18ac36bc169a7a0c11b76cfc0a94172c060a091bead66f1be620e8cbd15572dbb5f66ffbab4727aba47a138ba2b822dba11faf3b9653685b95ca379b8db3bf4b7f96484b7aa7e56b7794bf6b749d50ab5e0fc76b4659c05b40748eeb34b2de9b2c52d47b275c1e6b19e29acb1838f47b03b1c5fb0049811af99e6ccaf359018adcd7c31acd99b96aba7945fab7128a0aabb0592aa6baa8ba9536d8da8fc3611a8aceb64a888922ba837e8f9a77db8c7a768b603a6ea9da8a6bea662a54349f0a4234630a3dc3944a3ac4ce7a37ea8d1a32c9765a304b735a10a5eb9a0c6aa12a039bc45
  | 7, 7 => 0xff33d146fee14d72fd73a413fd1304b1fa359d84f92dd199f7f3cd67f75ba0adf62f2c48f56a71faf3c7c120f303e5cdf29f8f19f1dccc71efb5a3deee9b0dd6ee82c328ee12c54ded36436aec663512ec58a0dbec4ae460ebed4b1aeac36ef1ea5d0618e9e3dfc4e9a376e3e8dba282e7baf5ffe72b167be6527f1ce5f93c5de5f2c308e45de151e4386609e3963e6de1f09bdde183f5d5e173acfedf1b03fdde7c5035dd44ebefdd3b2710dc5b1b28db27b5cbdabcacbbd7b87841d7a32b09d5f72ec6d4b5a9d7d43a869fd358ca24d24ac501d0c9d227d0657b73cdef810bcdc8ba32cd52d7cdcbd6d1cbca2c216cc9d81675c972257ac90dcec6
  | 8, 0 => 0xfe971ab2f92dd199f56a71faee12c54de5f2c308d43a869fc0a94172ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff00000fff00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ccccccccccc00000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000cc888888cc000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff000000ff000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000cccccccccccccccc
  | 0, 2 => 0xc3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 3 => 0xff00ff00f000f000000000000000000000000000000000000000000000000000cccccccccc00cc000000000000000000000000000000000000000000000000003333333333ffffff000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000cc00ff00cc00ff00000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 4 => 0xffffffff000000000000000000000000000000000000000000000000ff0000ffff0000ff000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e000000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a80000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 5 => 0xf0ff0f00f0ff0f00000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000fcfc0000fcfc00000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8000000000000000000000000000000000000000000000000000000007777777777777777
  | 0, 6 => 0xf0a0f000f0a0f000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000fa00f000fa00f0000000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f
  | 0, 7 => 0xfc00f000fc00f000000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000003333cccc3333cccc
  | 0, 8 => 0xfcccfcccf000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a00000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000aaaa5555aaaa55550000000000000000000000000000000000000000000000000f0f0fff0f0f0fff000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000fa00fa00fa00fa00
  | 0, 9 => 0x8888888800000000000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a00000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000000fff0fff0fff0fff
  | 0, 10 => 0xe0e0a0a0e0e0a0a000000000000000000000000000000000000000000000000055aa55aa55aa55aa00000000000000000000000000000000000000000000000099999999999999990000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000cccc8888cccc888800000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 0, 11 => 0xcccccccc333333330000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000cccccccccc00c0000000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000c8c88888c8c888880000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000a8a8a8a800000000
  | 0, 12 => 0xfafafafafafafafa000000000000000000000000000000000000000000000000fffffffffff00000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000ffffffffff00f000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffa00000ffa00000
  | 0, 13 => 0xfc00fc00fc00fc00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000033333333ffffffff
  | 0, 14 => 0xffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000
  | 0, 15 => 0xf8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000fffc0000fffc0000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ccccffffccccffff
  | 1, 0 => 0x333333333333000000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000000000000088888888000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000ff00ff00cc00cc0000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555
  | 1, 1 => 0xffccffcc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffffff222222220000000000000000000000000000000000000000000000000303ffff0303ffff00000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f0
  | 1, 2 => 0xffffffff77777777000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 1, 3 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000000fffff000fffff0000000000000000000000000000000000000000000000005555ffff5555ffff000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000ffccffccff00ff000000000000000000000000000000000000000000000000000000555500005555
  | 1, 4 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000bbbbbbbb333333330000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000aaaaaaaa2222222200000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ff00ee00ff00ee00
  | 1, 5 => 0xf0f0a000f0f0a000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ff33ff00ff33ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111
  | 1, 6 => 0xffffffffaa000000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa0000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 1, 7 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000333333333333ffff000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00
  | 1, 8 => 0xffff0000fafa0000000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccff0000ccff0000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000afafafaf00000000000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000003232323232323232
  | 1, 9 => 0xaaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ee00aa00ee00aa000000000000000000000000000000000000000000000000000f0fffff0f0fffff00000000000000000000000000000000000000000000000044444444cccccccc000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab
  | 1, 10 => 0xeeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffaaffaa0000000000000000000000000000000000000000000000000000000000000000cccccccc
  | 1, 11 => 0xcccccccc44444444000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000eccceccceccceccc
  | 1, 12 => 0xecececececececec000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000aaaaaaaaa000a000
  | 1, 13 => 0xfafa0000fafa000000000000000000000000000000000000000000000000fcfcccccf0f000000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0
  | 1, 14 => 0xcc00cc00cc00cc000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000ffff1111ffff11110000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff
  | 1, 15 => 0xff000000ff00000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ccffccffccffccff
  | 2, 0 => 0xfaf00000faf00000000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 2, 1 => 0x3333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000033223322332233220000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 2, 2 => 0xffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ff00a000ff00a000000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000dddddddd555555550000000000000000000000000000000000000000000000000000fcfc0000fcfc00000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 2, 3 => 0xccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffffffffcc0000000000000000000000000000000000000000000000000000001111ffff1111ffff
  | 2, 4 => 0xffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ccccffff000000000000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffccccccff000000
  | 2, 5 => 0xdddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000cc888888cc888888
  | 2, 6 => 0xffffffffc0c0000000000000000000000000000000000000000000000000000022222222aaaaaaaa000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000cccc8888000000000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ccccddddccccdddd0000000000000000000000000000000000000000000000000000000000ffffff
  | 2, 7 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000dddddddd00000000
  | 2, 8 => 0xaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f
  | 2, 9 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa
  | 2, 10 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c00000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0
  | 2, 11 => 0xffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc
  | 2, 12 => 0xffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f00000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 2, 13 => 0x55ff55ff55ff55ff000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffffffaaffffffaa
  | 2, 14 => 0xf0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aa88aa88aa88aa8800000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 2, 15 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffff0000ffff0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 3, 0 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000ffccccccffcccccc0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc
  | 3, 1 => 0xcccccccc88888888000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80101980802003
  | 4, 0, 0 => 0x4808100040780818004070100200406818180040102c140040481010034038180a004
  | 5, 0, 0 => 0x583014128a14001b06820001050006c1a080009d40016130101000500060282505891400160c0501023500058282210881400180f8103c005000602804000754001c0d8341000500060080b0d001400160a010320050005830140b801400160682000155000502612040454000f0102000105
  | 5, 0, 1 => 0x50040b19801400161903410005000583014110c5400180a0c0100050001c0c0805801400160c0504a2450003c08080800d400160a020002f5000580e06040b9400160a0b44421500060280402801400160c050422c500058282b1289140014020300020500060280b15045400180a0a852115
  | 5, 0, 2 => 0x58040805001400180a08820215000587e0d04001400160c050103e500060083d05801400161e010763a50003c040805801400180a030003950006028221089d400160c0505411500010161a000814001607808102e5000582804000e140016078dc1000500038080b05001400360a0d410345
  | 5, 0, 3 => 0x501a0808131400160c050544b5000582825120814004a0681810005000d89204040d1400160382000485000581e020400140018238108c005000602813150454001822820203a500058301412111400160a01010435000581e080010940016020ac8224500060800808045400160381810005
  | 5, 0, 4 => 0x583004041594000e0481010005000381e0406001400160c05008555000580e0600151400180a02c44215000582835298d140016020200052500060285111085400160a1401000500058282a08881400180a094484f5000602804041394004a078081000500134280404001400180201818005
  | 5, 0, 5 => 0x60280400801400160c10054115000583014021794005d07808100050006036042e001400180a0a8222750005830140896d400160c050b411500058301411085400180a094202450005830140016540016078080054500060282210961400180a09448275000602804060b9400160c050ae245
  | 5, 0, 6 => 0x3c04080009d42c0d03020140060005804080018d400620d8341000500060286112891400180a0101800500058c00604001400180a010be005000f00808080e9400180a0a820115
  | 6, 0, 0 => 0x58301402020dac000b0506a08000d1800160c050086c0030002c181f8101000600058306704044d6c000b050086a15891800180a19c101008b00030140202c662e600060280400150d2c0007050080b19801800180a02000681cb0002c18339001011600060280b0015072c000c050080810961800660c0500808003000ca143202000206
  | 6, 0, 1 => 0x58ec140400072c000a010c22b0400180014020205c2013b0000e1402020160060005830143a80072c000b06c080d04001800160c05008740030002c18020200073600058306f020205cc0032860286400151800160a1c844001030002c710a0200070600058301b0682000c000c144de0404001800160703c08081730002c6e0202074206
  | 6, 0, 2 => 0x6028820202c00c000c0101000409ad800800c05008080030002c180a010d42460005830143f88800c000b1f8280404001800360c05008530030002c183e810007c6001ec30140202000c000b1e8280404001800160c1b8083a2a30002c180a010102160005008080013c40c000b06028043c891800180a010f00b0030002c770a01010006
  | 6, 0, 3 => 0x5830040400114c000b061120800221800160c050080043b0002c1802020008660021430140015072c000c1bc080805801800180a01010004230003014020009e546000580808171ac40c000c050a204040b98001402020202e1030002c0f0681810006000602804171504ec000b0602835040018000e07810100b0030002c180a20c10006
  | 6, 0, 4 => 0x581c040402800c000c050081017151800164a05008330030002c9324810103460024922140400072c000b240280d04001800180a0103c0013b000301402020008f6000d8300404000d6c000b050040819801800160c0501000223000941802020006b6000583014470011ac0046060280404001800160a010100045b0002c041590410006
  | 6, 0, 5 => 0x5830141280048c00020201600358818001809810100035b0002c1404000722060005828040400138c000b24c28040426d8009a0c050080800300030990202c8c0060006026400202000c000b060082e2a1ad800160c124080817300100180a01010106000582804040d130c004b860280404001800960c050080800300030144a82000396
  | 6, 0, 6 => 0x6028040028ca8c000b060081e001ad800161e05008002a3000381402020002060006028040f00020c000c05010001c9a5800180a010100051300142180a0101000600058301b020205cc000b061400404001800160c27c08460030002c1416810005460006028040402c5cc004f060080b001ad800930a010100b1a30002c184e81010006
  | 6, 0, 7 => 0x600808001a0d6c000b061540604001800180202c005435b000304902020160060005830140015072c000b1f4084600081800a90c05008002a300150180a0101000600050080b1980068c000b010101a00081800160c05008a7003000301402298005460005830042082000c004006028040429582c180681810460038002c185201010006
  | 6, 0, 8 => 0x580e140202000c0025060080604001800800a010102e1030002c180a0116400600058306e040e872c000c2c42804040b9800165805066001cb0002c180a2bc10006002b830ad0207800c000c050080b001f1800160c05158080030002c14390b4440060005830041e82000c000e060280400151800160c050e4001630002c185581000546
  | 6, 0, 9 => 0x6008085c800d6c000b0f00808000e9800160c050540008b0002c185c010100060b06028040500048e005b860280404001800180a020004f1cb0010a180a010102e60005830143f82022c000c050102e1c89d800b60a01010101030002c180a01000b56000602804058cc00c000b061680404001800160c05166080030002c18021d4006b6
  | 6, 0, 10 => 0x2d8301402040a8c004286008002a1ad800160a00810001030002c180a2ec101160005830140200174c000b060de0404001800160a010a6001030015c180f810100060005828250400040c000c050080b05001800160a01056081730002c180a114102e60006028040404098c0040060280417151800360c0506a080030002c0e0781010006
  | 6, 0, 11 => 0x6028040400186c000b0505a08000e5800160c0504a002a30003014043080039600249220404000d6c000c050080b60801800160c05008006030002c180302000bf60005830045f02000c000b060102e1c9ad800185e818100013b0002c140780810006000602808080b872c000a01010001009d800160c0100c1e0030002c145e03410006
  | 6, 0, 12 => 0x5926140202068c000b31c280404001800180a01010c60030002c140231410006000580808001ac40c000c2f40c080004180014020200010103000301402000a827600050082b0402c00c000b0f02808000e5800180a114100b00300188180a0101000600058301401000a8c000b060280411085800140202c8c001030002c400202000206
  | 6, 0, 13 => 0x583014020ec5cc000e0602808000e5800160c050082a17300030140211800686002c02804198004ec000b060800400151800160c01010cf6730002c180233410006000002c180a09448a000c0101000359a5800180402c003935b0002c900a02000cc60006028040400196c0065060080800325800160c05008081730002c180a01010c86
  | 6, 0, 14 => 0x36430140202c00c000b06028046c001800160a01010006bb0016014020cc00106000602804150a400c000b06028d604355800d40a01010001030002cd30a01010d2600061a21402000a8c000b060280406001800180a1c8440013b00028040400040d0600058300400150d6c000b0609204040018001837010103a13b00030140200020546
  | 6, 0, 15 => 0x5830042080048c00250381e0404001800183734408081d30002c180a3781000600350301402000a8c00400602808170e5800160c05008dd0030002c180a37010006000602804058ec00c000c050e42200041800180a010162a0030015c18568100054600060280400151a0c000b051b60d04001800160c3680808003000306e02020203a6
  | 6, 1, 0 => 0x5828350400040c000b0500833003898003c0a010100013b001001402020002060005828043509040c000c050ce0805845800b06a050083300300030140202c00e16000002c180a0a822a000a0b408080009d800180a0101000703000301402021be2e60005828040408440c005b0602808080e580014021e01600103000ba180a00810006
  | 6, 1, 1 => 0x585a0404000d6c000b050360d04001800160c05044111230002c180a011d20060005830147402000c000a0b4080800041800160c051ce22003000301402398005460021430140202000c000b06008e523001800180a020003913b0002c180a010425460005830140239000c000b0602853000e5800180a0101081173000ca180a38c10006
  | 6, 1, 2 => 0x6028ee0202000c004b0617a0604001800360c05008081730002c180a08800ed60025828040400040c000c0501646000e5800160c10010001cb0002c180a01010ec60005830141a800a8c000b0f00808001ad800eb0c050080800300094180a010102e60005008610400040c001e050080800041800800c05008002a30002cea0a03410006
  | 6, 1, 3 => 0x59201406800a8c00250602804060018009e0c050080b17300030d10a0200039600060280430800a8c00000580e06040014001402020162e103000301409810102e6000615a0404001e2c000b03c0808003c18008c0c05008002a30002c180a1c844216000583014228ec00c00688f0280404001800160a010100077b00030140400020396
  | 6, 1, 4 => 0x5830047c001eec006a0602808000e5800180a010102e34300030140202c5c54600060280405bd800c000c050086a1213d800160a000a83910300030140400072d060005828f50202000c000c05008f400041800160c050081e1730002c0420820002060005830142b82000c000b3cc280404001800160a2ec08081a30002c180a02000f26
  | 6, 1, 5 => 0x60286404001fac000a010163300081800165e81c0c080030002cfc0a01010006000602802040004ec000c05008530009d800180a0103c0b0030002c141681010216000602825040004ec000b06028fb04001800180a0108c0027b0002c180a02000fa6000583014020ec00c000b060084100151800160c050082a0030002cf90a01010346
  | 6, 1, 6 => 0x583014338a822c00000581e0204001400800c05010001cb0002c180a1a84839600058300429800d6c000c050040800041800180a010a6000830002c070a01000546000608004040004ec000c0504a0800041800160c05204080030002c180a19c101160040430140202000c000b4000808003fd800167f03c08080030002c180a02042396
  | 6, 1, 7 => 0x50a2040400040c000a01000541009d80092488500808173000301430820003960005830148402022c000b0520e0404001800182001010000830020c180a010102e60005830140202062c000b0381e0400151800160c41408080030002c180a010110460005830140408842c000c05008086f801800850c050082e2a30002c180a01011036
  | 6, 1, 8 => 0x5830410400072c000b010005435881800180a14408002a3000280400040a8206000602804040021ac0025060280404001800160c05008008630003014020205c696000602808058b872c000c3440808001ad800160910008080030002c185e818102e6000582804040b840c000b05008080042d8010a0c05008080030002d090a01010006
  | 6, 1, 9 => 0x596014020cc5cc000b0501a0800449800160c050d4251230002cea0781010006000581e040400006c000b06c080800081800180a010102113b00030bd03020160060005008080580040c00328602864040b9800d40c010100035b0002c18888108c0060005a2014020021ec004906028040f001800160c050082e2a30002c188701010006
  | 6, 1, 10 => 0x6028040413c5cc000c0515a040f001800620c06c08080030003014020202021600060280405800a8c008a860280404001800180201816460030002c070a02000396000583014390885cc000c0506a080009d800180a01228081730003014021a8482760005828040400226c000c050e45111001800160c050081e00300030140981054006
  | 6, 1, 11 => 0x21428040400040c000a02000391009d800168b8501a0800300030143902c4400600058303504000d6c000c024280404001800180a0d4100008300160140202c66006000581c0f0400072c000c0501e0406001800180a19c260808b0003014021a8202460005831160202000c000b0b4de0404001800180a1844a0800300030140202018006
  | 6, 1, 12 => 0x581c0404000c6c000b06028670412d800928d05008080030002c180a0104a246000583014040b872c008c8602804040018001604000726b1030010a180a010005460006028510400072c000a02000101c881800180a000a83913b0003004208200027600059200d04000d6c000b060822504001800160a01010008c305830040302014007
  | 6, 1, 13 => 0x6028040404006c000c0500808001a5800180a02016001cb0002c180a0123e006000602804040423cc000b060dc45040e9800160a01010001030002c1802474103a60001c2804040004ec000c05000102a0e5800160c050440010b00038180a010102e60006008410400020c000c050080800471800180a01010008db0020c180a01010006
  | 6, 1, 14 => 0x5830143908800c000c052440404001800180a01228080030002cb00a01066006000583014020a822c000703c080800041800180a010d4611230002d210a0101000600058301402000a8c0003850080800041800650c050081e00300031200a010100060005830400400022c000703c08080009d800160703c04080030002c14020a800206
  | 6, 1, 15 => 0x5a52140202000c000b060920429801800180a011ce0b0030002c3c0a114100060021430140400072c000b060280494001800160c050ce112a30024e180a010100060005830140449a4ac000c05008081709d800140249010001030002c180a008102e6000101000358804ec000b24c2804298d1800160c050080891b0002c180a094102e6
  | 6, 2, 0 => 0x6080040402c00c000c050080817341800000b060282210a80030140202000a3600060280400204a8c000b060280497cb9800160c050092d9630002c180a020012b60017430140202000c000b060083b000e9800180a008100b0030002c180a010112a60006028250402c00c000c0500808080b98000404000206b1030002c1820010102e6
  | 6, 2, 1 => 0x581e040102000c000c0500808004d98007b0c05008081730002c180a4d40134600060280429ccc00c000c050a20404085800160c0108c00993000301409810005460005830140400084c000b060280498801800160c05054001cb00094180a010005460005830140400072c0054860280404001800180a01010a600300030140202001306
  | 6, 2, 2 => 0x2683014020205cc000c050086a05891800160c050040800300000180a010180050006028080020472c000b06028042d001800160c0504a080030002c180a09410246000602804308205cc000c050080805885800160c05008e71230010a180a01016006003503014020cc00c000c050080034151800800c05008081730022a180a01000546
  | 6, 2, 3 => 0x583014021a850c000c050ce080889d800180a010540008300030140982000396000583040020a800c000b060282e2a0e5800160c050093b0030002c180a4e8100060005830400202000c00250602808000e5800160c05272080030003014020a80027600058301402000b6c000c0500938040b9801370c05008080030002c180a01210246
  | 6, 2, 4 => 0x160c050102a08b0002c180a020014360006028040400284c000b060280808d05801400c05010009fb00030140202000d06000602804058027cc000b0602804124f5800850c05008009e30013c180a02c00396
  | 7, 0, 0 => 0x58301402021820070005831450a0101000700058301402000a93c700059d4180a010100070005830bd02020006b70005830140d81010007000617a140202000107000583014a2010100070005830140202000037002482c1402020002070024c3014020201600700058301402020011e7002b82c180a0100054700001a8180a010100060005828043502000207002142c180a01000547
  | 7, 0, 1 => 0x58280403020002070005830140202294007000583014020200069700058280f02020003470005830140402c00397000583014a4810100070005828040400068207000002c180a01010216002d82c180a010102e7005202c180a0101000700058301402020014770005a8c180a01010007000583014021a800547000602804040007427700058280404118002070005830140408800117
  | 7, 0, 2 => 0x58301402020014c70005960180a010102e70024830910a010100070005830140200068547000583014020205c397000583014a58101000700058306e0a010102e7000002c180a0d41000600060280404000203a70000100180a01010006000581c180a02000397000002c180a010d424600058301402118005470005920180a0100054700058300404000d6f770005828ad0202000207
  | 7, 0, 3 => 0x2c900a034100060005830140202001417000583014a781010007003642c180a010100070005830140202000207000003014021841000600058311a0a0101000700058301402020012e70005a9c180a01010007000583014568100054700060280406820002770005a001402020002070005830140201800547000583014a681010007002d8301402020160070006028670202000277
  | 7, 0, 4 => 0x583014020224c0070005830140202001347000583067200101000700058301402020442e70005830bd020181000700058301402020760070005830140202000f1700058301402020002e700058301402020482e70005830140202054007000602804040002227700059261402020003470005830140202001517000012c180a0101000600058301402540100070005830140781010007
  | 7, 0, 5 => 0x2c180210410006000602804040002011700058300404118003a7002b82c180a020003970005828043c02000207002c0301402020160070005aa6180a0101000700000301402020162e600058306702020006b700058301404000726b70006028040682000107000583014020205c2770005aa4180a010100070006028040402c003970006028670202000107000002c140400072206
  | 7, 0, 6 => 0x5831560a010100070005830143502000397003282c180a0101000700058300403020003a70005926180a0101000700058300404000d6c970006028040402c440070005960180a010660070006028040402c0024700058301402020202e70005aaa180a010100070019430140219010007000002c180a000a839600058301402020015470005830140202000e1700058300404000226b7
  | 7, 0, 7 => 0x58309f0a010100070005831590a01010007001942c1402020002070000030140202c660060005830140411800397000002c070a010100060005920180a02000397000583014020205ca57000583014390104400700058301402020012c7000583014020cc002470003830140202000277000602804ac0200010700061321402020160070006029570202000107000581c180a00810007
  | 7, 0, 8 => 0x5830140202000ff7002782c180a010102e7000583014568200039700058fa1402020002070005830140302000397000702c180a01010007000002c0e0781010006000581c1802020006b70005830140202000287000383014020200010700058306e0a114100070005830140400068397000602804ad820160070005830040402c006b7000583014024741000700058301402020015a7
  | 7, 0, 9 => 0x597a070a01010007002b83014020200027700058307d0a010005470005abc180a01010007000583014020205c54700058303c0a01010007001283014078101000700058301402021ec00700060280404000d6277002d82c180a0101000700058315d0a01010007000583014168101000700058301402020015c70000028040400040276001942c180a01000547000002c183781010006
  | 7, 0, 10 => 0x6028043502000277000002c180a010102e6000583014020203c007000002c930a0101034600060280404000206b70005830140202000397000002c0404000d62060005830143509410007002002c180a010102e70000030142881010006000002804040002020600000301402000a82760027830140202016007005802c180a010100070057c2c180a010100070005830140202001127
  | 7, 0, 11 => 0x2403014020200027700058301402020002470005830149a81010007000002c1802000a86b6000002c182481010006000003014020002054600058301404000736170b060280f020200011800059a6180a010102e70006028040402c0054700058306e0a01076007000582804040cc00207000581c18020208c007002b83014020200010700058287202020002070005960180a01010007
  | 7, 0, 12 => 0x583014b18101000700058301402020008d70005830990a01010007002482c1802020006b7000602962020201600700000301402020160060005a2e180a010100070005830143f8101000700058301402238100070005830143901000547000602804350200010700058e2180a02000397000582804320200020700060280404118002770024c6c180a010100070005830140202044007
  | 7, 0, 13 => 0x583014338200011700058308902020006b700058300404000686b70005831670a01010007001942c180a02000397005982c180a010100070005830146b010102e70005830140256c10007000583014020205cd57000583014b28101000700059201802020006b70005830140202c8c0070005830bd0a010102e700060280404118001070005830140219000547005902c180a01010007
  | 7, 0, 14 => 0x58301402020742e70005830140202001257000617a1402020160070b060280403020660080005830140202000d070005830140200810007002b82c18020181000700058307d0a0200039700058301402094100070005830ad02020006b70005830f90a0101000700058300403020006b700214301402020005470005ad0180a01010007005002c180a020003970005830140682000117
  | 7, 0, 15 => 0x58301409010100070006028040402c003a7005b82c180a010100070000030140400020396000582804040005c207005b42c180a01010007000582872168101000700058280f020200020700058316c0a0101000700058316b0a01010007002782c180a0101000700058301402020016a7000583014020205cd27000010a180a010100060005831690a010100070000030140400072276
  | 7, 1, 0 => 0x58301402000a9347002002c180a01010007000583014020005c5470006028043518410007000583014020200171700058301402020017070005830040433c006b7000583014078100054700058301402034102e700058301433810102e700058301402000a8207000583014020200070700058301439020003970005830140202000547000583004030208c00700058301402020016f7
  | 7, 1, 1 => 0x2c180a010760060005830140202001747000002c180a010540060005830bd0a018100070005830143902044007005cc2c180a0101000700059261402020002070019430140202000277000583014b101010007000002c180a0101000600058301402022e4007000583014320200039700058300404000d688700058301402020222e700059601402020660070005830140239410007
  | 7, 1, 2 => 0x5830bd0a0101000700058307d02020006b700058301402000a92c700060fa140202000107000002c180a19c1011600058301402020162e7002583014020181000700058301402088002470006028040402c001170005926180a010005470019430140202000107000583004351041000700060fa14020200027700058301402000a8e1700060280406820160070006028670202016007
  | 7, 1, 3 => 0x3830140202016007000003014020200081600058dc140202000207000583014078200039700058301402020004c7005d42c180a01010007000583014024bc102e70006028720202000277002d82c14020200020700058280404000415c70005830146b010100070005830140202000d5700058306e0a010103a70005828040400040ff7000581c180a010102e7000583014020d410007
  | 7, 1, 4 => 0x58301402000a8397000006c180a01010006002b82c180a010102e70000094180a01010006000583014025dc10007000583014020205c6b70005830140202000d270005831760a010100070006028720202000107000002c14020205c20600058301404498003970005830140681810007000583014040005c3970005828040400072207002d82c180a0100054700058301402020003a7
  | 7, 1, 5 => 0x5830149a810005470005830140202000637000602804040004e697000013c180a0101600600058301402034100070006028040402c006b70005830143381010007000583014021a8102e70005926180a020003970000028040402c0020600000301409810100060005828040400040277000002c180a0105c546000582804040880020700058280404000482070005831780a01010007
  | 7, 1, 6 => 0x583014020225a00700000301402020006860000030140202c00546000583014020208c2e7005e82c180a010100070005828040400020207000583014bc8101000700058301402000a82770005830140202000117000583014020202224700058301433810540070005830140239c10007000002c180a0103c0060005830140208800547002b8301402020160070005830140200048547
  | 7, 1, 7 => 0x583014bd810100070006028040402c8c00700060280404000484f7000602804040005c277000602804040004f5170005830140256010007000583014ab8101000700060280f02020002770005830140238c10007000583014020002054700058301456810102e70005830143901010217000583014024201000700060280435020160070005830140202000ed7000581c180781010007
  | 7, 1, 8 => 0x58317f0a0101000700058301402020002c700058301402020013d7000010a180a01000546005f82c14020200020700058301402020017d700060280404000202e7000581c180a0101000700058301402020017c7002782c14020200020700060280f020200010700058dc3c0a0101000700058300404000d620700538301402020001070005830140202000fd7002d82c180a02000397
  | 7, 1, 9 => 0x2142c180a0101000700058301447020003970005830140400072277000002c1402020002060024c3014020200010700058301404088003970005830140400048397002495c180a010100070000124910a0101000600058301404000733f700058316b0a01000547002782c180a01000547000583014024bc1000700058280404000a8207000002c180a0205c3960024c30140202000277
  | 7, 1, 10 => 0x1942c180a010102e7000583014021a810007000583014021a810247002d83014020200027700000ca180a1901000600058300f020181000700058301404000203970005b02180a010100070005830140202000cc7006002c180a01010007000002c180a0100054600058301404000728d70006028670981010007002b82c180a0101000700000301402020006960000030140402c00396
  | 7, 1, 11 => 0x602804040002039700058301402020004b7002782c180a02000397001943014020201600700000301402020004f6000583014020ac10007000003014020205c2760006028040400072277002d8301402020001070005830140400073257000583014020208c007000002c180a1c84400600200301402020002e70005830140202001827000002cb00a01066006000583014023e010007
  | 7, 1, 12 => 0x2b8ca180a010100070005830140202000f0700060fab10a01010007000002c180a0200039600058301402190102e70005831830a010100070006028040408800107000602804040002024700058301439010102e70005831000a0101000700058301404000a8397000602872288101000700000301402020202e600058301402020013e700060280404088002770006028040400048277
  | 7, 1, 13 => 0x5830140202000217001942c180a010100070005830140261810007000583014024b4005470000100180a010102e600058301402000225470027830140202000277001282c180a01010007000583014338101011700058301402614100070005830143381000547002b82c180a0103c007000583014020230800700058e2180a01010007000602804040004ed070006028720202016007
  | 7, 1, 14 => 0x5830140202c0054700060280404000205470000030140202000276000002c180a0081000600058301407810102e700058301402020018870005b0e180a01010007000002c180a09410006000602804040004f707000583014020205d2e7000583014021a8002470005830aa0a010100070027830140202000107005002c180a0101000700060280404000a8277000016c180a01010106
  | 7, 1, 15 => 0x583014020201400700058301404000223970000030140202000d060005830140202316007000583014338200039700058301439010100070006028040402c002e700058301402020018a700060280f02020160070000030140202000106000002c1820010100060b060280f02020440080b060280f0202000248000581c180a010005470005830140202001897
  | 8, 0, 0 => 0xb060280404000a8e9e0b060280404001c2c180a0101000083800301402020160060b0602804040004ee160c050080811001c2c180a010100012385960180a01010007000583014020205cc160c0500808000e5d6c160c050080800385926180a010100070b0602804040005ce160c244280404001c2c180a03c080800385830140202000207
  | 8, 0, 1 => 0x602804040004ec650b060280404001c00160c05010001cb0583014020208c0070b06028043502000e000b06028040015195c160c05008080038002c1402020002060b03830140202000e160c050080805801c2c180a010100008b858301402034100070b06028670202000e160c0500808000e9c2c185e85008080038002c180a01010006
  | 8, 0, 2 => 0x160c050086404001c2c180a1c8080800380030140202000106
  | 9, 0, 0 => 0x2c180a01010006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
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
  | 0, 0 => 0x3fe0003fe00000000000000000000000000000000000000000000000000000003003803001c000000000000000000000000000000000000000000000000000000cd3488cc000000000000000000000000000000000000000000000000000000030e38f30e1c3e000000000000000000000000000000000000000000000000000030c30031e3c000000000000000000000000000000000000000000000000000030e38030e1c000000000000000000000000000000000000000000000000000000c00000c00000000000000000000000000000000000000000000000000000000030c37431e3ff
  | 0, 1 => 0x3f00003f000000000000000000000000000000000000000000000000000000003ffff03ffffc000000000000000000000000000000000000000000000000000030e00030e00000000000000000000000000000000000000000000000000000000cd3488c000000000000000000000000000000000000000000000000000000000cd34880000000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000003f0c377f000000000000000000000000000000000000000000000000000000000cd3488cddbb9
  | 0, 2 => 0x3cf3843c38780000000000000000000000000000000000000000000000000003fffffc00000000000000000000000000000000000000000000000000000000000fc7fc0fe3ff0000000000000000000000000000000000000000000000000003f03f03f01fc000000000000000000000000000000000000000000000000000033efbf400000000000000000000000000000000000000000000000000000000033ec0033fe000000000000000000000000000000000000000000000000000000000007000003e000000000000000000000000000000000000000000000000000030c374000000
  | 0, 3 => 0x3f03f03001c000000000000000000000000000000000000000000000000000000cd3488c01b80000000000000000000000000000000000000000000000000000332cb773fffff0000000000000000000000000000000000000000000000000003ffffff0e00000000000000000000000000000000000000000000000000000003f03803f01c000000000000000000000000000000000000000000000000000000c03f00c01fc00000000000000000000000000000000000000000000000000000cd0b74cdc4460000000000000000000000000000000000000000000000000003ffc003ffe000
  | 0, 4 => 0x3ffffff0000000000000000000000000000000000000000000000000003f000fff0003f00000000000000000000000000000000000000000000000000000c30f00c183e000000000000000000000000000000000000000000000000000000000001c3b900000000000000000000000000000000000000000000000000033efb873fffc100000000000000000000000000000000000000000000000000000c30800c1838000000000000000000000000000000000000000000000000000000007001c3bf0000000000000000000000000000000000000000000000000000003ffc001fff
  | 0, 5 => 0xf1f8f0f1fc3e0000000000000000000000000000000000000000000000000003cf3c8bce1c000000000000000000000000000000000000000000000000000003cf0003cfc0000000000000000000000000000000000000000000000000000003f3cf7ff3e7c70000000000000000000000000000000000000000000000000000fdc000fde00000000000000000000000000000000000000000000000000000000c30800ddbb900000000000000000000000000000000000000000000000000000c30800000000000000000000000000000000000000000000000000000000003fffffffe3c46
  | 0, 6 => 0x3003803001c000000000000000000000000000000000000000000000000000003ffc37400000000000000000000000000000000000000000000000000000000030e00730e003e000000000000000000000000000000000000000000000000000030c00031e0000000000000000000000000000000000000000000000000000000cd0000cdc0000000000000000000000000000000000000000000000000000003303803301c000000000000000000000000000000000000000000000000000003ffff8ffe3c4000000000000000000000000000000000000000000000000000030e38f0f1e3c1
  | 0, 7 => 0x3c03803c01c000000000000000000000000000000000000000000000000000000c10478c0003e0000000000000000000000000000000000000000000000000000c03400c01b800000000000000000000000000000000000000000000000000003f0c003f1e0000000000000000000000000000000000000000000000000000000c03400c1dbb900000000000000000000000000000000000000000000000000003003003003c00000000000000000000000000000000000000000000000000000f1c70cf1e3c1000000000000000000000000000000000000000000000000000332f48b323bb9
  | 0, 8 => 0x3cd3c8b001c000000000000000000000000000000000000000000000000000000c03400c01b800000000000000000000000000000000000000000000000000003003873001c3e0000000000000000000000000000000000000000000000000003f3cf0ff3e7c1000000000000000000000000000000000000000000000000000030fc8831fc000000000000000000000000000000000000000000000000000000f1c7fcf1e3ff0000000000000000000000000000000000000000000000000000f03700f01bc00000000000000000000000000000000000000000000000000003303b03301fc0
  | 0, 9 => 0x30c377ce1c000000000000000000000000000000000000000000000000000003ffc000001fff000000000000000000000000000000000000000000000000000030c07031e03e0000000000000000000000000000000000000000000000000003ffff8fffffc10000000000000000000000000000000000000000000000000003fffffff000000000000000000000000000000000000000000000000000000003f00303f003c00000000000000000000000000000000000000000000000000000ffc7fcffe3ff
  | 0, 10 => 0xc00700c003e0000000000000000000000000000000000000000000000000003c0fc77c1fc3f000000000000000000000000000000000000000000000000000302080303c7b9000000000000000000000000000000000000000000000000000332cb773224460000000000000000000000000000000000000000000000000000cd0000cdc3b900000000000000000000000000000000000000000000000000000fff000fffc00000000000000000000000000000000000000000000000000003cf3cf800000000000000000000000000000000000000000000000000000000030e070f0e03c1
  | 0, 11 => 0xcd348b3224460000000000000000000000000000000000000000000000000000fdf7fcfc38460000000000000000000000000000000000000000000000000003ffffff0e1c000000000000000000000000000000000000000000000000000000cd3488c018000000000000000000000000000000000000000000000000000003f3cf7ff2244600000000000000000000000000000000000000000000000000000c00000dc3b90000000000000000000000000000000000000000000000000003c30c7bc3c7870000000000000000000000000000000000000000000000000000000070000000
  | 0, 12 => 0x33efbf73fffff0000000000000000000000000000000000000000000000000003fffffffe00000000000000000000000000000000000000000000000000000003ffffff0e1c3e00000000000000000000000000000000000000000000000000030e38f000000000000000000000000000000000000000000000000000000000000ffffc0fffff0000000000000000000000000000000000000000000000000003fffffff01c000000000000000000000000000000000000000000000000000000fdf7fc0000000000000000000000000000000000000000000000000000000003f00003f00000
  | 0, 13 => 0x3c03c03c01f800000000000000000000000000000000000000000000000000003f0ff77f1ffff000000000000000000000000000000000000000000000000000030037031c3ff0000000000000000000000000000000000000000000000000000cd3488cddbb900000000000000000000000000000000000000000000000000000fc0fc0fe03f0000000000000000000000000000000000000000000000000000fdf7fcfdfbff000000000000000000000000000000000000000000000000000000000031e3ff000000000000000000000000000000000000000000000000000332cb77ffffff
  | 0, 14 => 0x3ffc00fffe0010000000000000000000000000000000000000000000000000003ffc70fffe0000000000000000000000000000000000000000000000000000000cd3488cdc0000000000000000000000000000000000000000000000000000000cd3400cddbb900000000000000000000000000000000000000000000000000000fc0740fe03f0000000000000000000000000000000000000000000000000003cf3cfbcfdfbf0000000000000000000000000000000000000000000000000003ffc70fffe3c10000000000000000000000000000000000000000000000000000f1c000f1e000
  | 0, 15 => 0x30e38f30fdfbf0000000000000000000000000000000000000000000000000003ffcb03ffe4400000000000000000000000000000000000000000000000000003fd3f8bfddff900000000000000000000000000000000000000000000000000033fcbff3fe47f0000000000000000000000000000000000000000000000000003fffffccc18000000000000000000000000000000000000000000000000000003ff0003ffc0000000000000000000000000000000000000000000000000000000fdc374fde3ff0000000000000000000000000000000000000000000000000000cd3ffccddfff
  | 1, 0 => 0x332cb773220000000000000000000000000000000000000000000000000000000cfc4fccfe03f0000000000000000000000000000000000000000000000000003ffffff322446000000000000000000000000000000000000000000000000000000000001c3b900000000000000000000000000000000000000000000000000030e38730e1c3e0000000000000000000000000000000000000000000000000003f03f00c01b800000000000000000000000000000000000000000000000000003cf3c8bffffff0000000000000000000000000000000000000000000000000003ffffffce1c00
  | 1, 1 => 0x3fddff90000000000000000000000000000000000000000000000000000fdf78cfdfbf90000000000000000000000000000000000000000000000000000c10408c1c3810000000000000000000000000000000000000000000000000003fffffc302046000000000000000000000000000000000000000000000000000030fffc303fff00000000000000000000000000000000000000000000000000000ffcfc0ffc3f00000000000000000000000000000000000000000000000000030ff8ff0ffc3f00000000000000000000000000000000000000000000000000000e00f00e003e
  | 1, 2 => 0x3fffffffe3c460000000000000000000000000000000000000000000000000003ffffff001c000000000000000000000000000000000000000000000000000000fdf78c0000000000000000000000000000000000000000000000000000000003fff48bffe0000000000000000000000000000000000000000000000000000003ffc377ffe3ff0000000000000000000000000000000000000000000000000003ffffffffe0000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003fff8f3fffc3e
  | 1, 3 => 0x3f03f03f1dff90000000000000000000000000000000000000000000000000003fffffccddbb90000000000000000000000000000000000000000000000000003f03f00f01bc0000000000000000000000000000000000000000000000000000001fffc01ffff0000000000000000000000000000000000000000000000000003cf3fffce1fff0000000000000000000000000000000000000000000000000003ffffff0e1c000000000000000000000000000000000000000000000000000003fd3f8bf01fc00000000000000000000000000000000000000000000000000000003c88001c00
  | 1, 4 => 0xcd3488cdc3b9000000000000000000000000000000000000000000000000000332cb773224460000000000000000000000000000000000000000000000000003cf3c880000000000000000000000000000000000000000000000000000000003f03b03f01fc0000000000000000000000000000000000000000000000000000030c37430204600000000000000000000000000000000000000000000000000000000033fffff0000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003f03703f01bc0
  | 1, 5 => 0x30e00030e00000000000000000000000000000000000000000000000000000003fffffff01fc00000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000030e38f30e1c000000000000000000000000000000000000000000000000000003f2ff03f23fc00000000000000000000000000000000000000000000000000003fe38f3fe1c3e0000000000000000000000000000000000000000000000000003ffffff0204060000000000000000000000000000000000000000000000000003ffffff020400
  | 1, 6 => 0x3fffffc3000000000000000000000000000000000000000000000000000000003fffffc31e3ff00000000000000000000000000000000000000000000000000033fcbff3e24460000000000000000000000000000000000000000000000000003f03f03f01fc000000000000000000000000000000000000000000000000000030e38f3001c3e0000000000000000000000000000000000000000000000000000cc3480cddbb90000000000000000000000000000000000000000000000000003fd3f880000000000000000000000000000000000000000000000000000000003fff48bfffbb9
  | 1, 7 => 0x3003703003fe0000000000000000000000000000000000000000000000000000303300301bc00000000000000000000000000000000000000000000000000003fe3ff3fe1ffe00000000000000000000000000000000000000000000000000033ef8f33ffc3e00000000000000000000000000000000000000000000000000033ec3773fe3ff000000000000000000000000000000000000000000000000000332cb77323fff00000000000000000000000000000000000000000000000000003fc3fc0000000000000000000000000000000000000000000000000000000003f03f03f01fc0
  | 1, 8 => 0x3ffc0033fe0000000000000000000000000000000000000000000000000000000cd34880c00000000000000000000000000000000000000000000000000000000cfc000cfe0000000000000000000000000000000000000000000000000000003fffffc0e0000000000000000000000000000000000000000000000000000000030c3743000000000000000000000000000000000000000000000000000000000f1c77c0000000000000000000000000000000000000000000000000000000000cd3400cddb80000000000000000000000000000000000000000000000000000332cb77322446
  | 1, 9 => 0x3fc3fc3fe3ff000000000000000000000000000000000000000000000000000000c07401e03f0000000000000000000000000000000000000000000000000000f00300f003c00000000000000000000000000000000000000000000000000000f1fffcf1ffff0000000000000000000000000000000000000000000000000000cd3488cddbb90000000000000000000000000000000000000000000000000003fffffc0fe03f00000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000030c37431e3ff
  | 1, 10 => 0x37fc001bff0000000000000000000000000000000000000000000000000003cf3cfbce1c3e00000000000000000000000000000000000000000000000000030e38830e1c000000000000000000000000000000000000000000000000000003fff4880000000000000000000000000000000000000000000000000000000003fffc8bfffc000000000000000000000000000000000000000000000000000003cf0003ce00000000000000000000000000000000000000000000000000000003f0ff740000000000000000000000000000000000000000000000000000000000000000cddbb9
  | 1, 11 => 0xcd3488cc180000000000000000000000000000000000000000000000000000030c38f30c1c3e0000000000000000000000000000000000000000000000000000c03400c01b8000000000000000000000000000000000000000000000000000030f38fb0e1c3e0000000000000000000000000000000000000000000000000003cf38f3cfdc3e0000000000000000000000000000000000000000000000000003f0ff07f03fc00000000000000000000000000000000000000000000000000003fffffccdc0000000000000000000000000000000000000000000000000000000cd3488cddbb9
  | 1, 12 => 0xcd34f8cddbbf000000000000000000000000000000000000000000000000000332cb740000000000000000000000000000000000000000000000000000000000fd3788fddbf90000000000000000000000000000000000000000000000000000cd3488cdd83800000000000000000000000000000000000000000000000000030e38f3001c00000000000000000000000000000000000000000000000000000030c00031e3b90000000000000000000000000000000000000000000000000003300b03300440000000000000000000000000000000000000000000000000000030c374000000
  | 1, 13 => 0x3bf4001fff0000000000000000000000000000000000000000000000000003cf348b0e0000000000000000000000000000000000000000000000000000000030c304302040000000000000000000000000000000000000000000000000000030c37431e03e0000000000000000000000000000000000000000000000000003fffffc3020400000000000000000000000000000000000000000000000000003fff803fffc000000000000000000000000000000000000000000000000000000cd3488cffbbf000000000000000000000000000000000000000000000000000300007300003e
  | 1, 14 => 0xd00880dc0390000000000000000000000000000000000000000000000000000cc3480cc1bb800000000000000000000000000000000000000000000000000030e00030fc0000000000000000000000000000000000000000000000000000000cd0000cdc0000000000000000000000000000000000000000000000000000003ffc803ffe4000000000000000000000000000000000000000000000000000000f1c700f1e3c000000000000000000000000000000000000000000000000000000000000fe03f00000000000000000000000000000000000000000000000000000000fc00003f
  | 1, 15 => 0x3f00001fc00000000000000000000000000000000000000000000000000003f0ff03f1ffc00000000000000000000000000000000000000000000000000000000000f1e3c10000000000000000000000000000000000000000000000000003ffc003f1e00000000000000000000000000000000000000000000000000000030e38830e1c380000000000000000000000000000000000000000000000000000f1c304f1e3c10000000000000000000000000000000000000000000000000003f0c377f1e3ff0000000000000000000000000000000000000000000000000000cff4fccffbbf
  | 2, 0 => 0x33e00033e00000000000000000000000000000000000000000000000000000003ffffffce000000000000000000000000000000000000000000000000000000033003033003c0000000000000000000000000000000000000000000000000000030c37401c3bf000000000000000000000000000000000000000000000000000030c37431e3c000000000000000000000000000000000000000000000000000030e38f00c183e0000000000000000000000000000000000000000000000000003fffffc0220060000000000000000000000000000000000000000000000000003f03ffff01fff
  | 2, 1 => 0x332c0033220000000000000000000000000000000000000000000000000000003f13f0bf01fc00000000000000000000000000000000000000000000000000000000003cfdfbf000000000000000000000000000000000000000000000000000330cb773024460000000000000000000000000000000000000000000000000000003ff0001ffe0000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000003ffc003fe000000000000000000000000000000000000000000000000000000003cf3f43dfbff
  | 2, 2 => 0x3ffc073ffe03e0000000000000000000000000000000000000000000000000003f00003f000000000000000000000000000000000000000000000000000000003ffffff3220000000000000000000000000000000000000000000000000000003cf3c8bce1c000000000000000000000000000000000000000000000000000000003cf8001fbf000000000000000000000000000000000000000000000000000000070c0003c10000000000000000000000000000000000000000000000000003cd3c8bcddfb90000000000000000000000000000000000000000000000000003ffcb77ffe446
  | 2, 3 => 0xcd34880ddbb90000000000000000000000000000000000000000000000000000000003ce1c000000000000000000000000000000000000000000000000000000f0f774f1fbff0000000000000000000000000000000000000000000000000000000003ffe3ff0000000000000000000000000000000000000000000000000000000000ffe3ff0000000000000000000000000000000000000000000000000003ffc003f000000000000000000000000000000000000000000000000000000003fffffcc000000000000000000000000000000000000000000000000000000003023fff021fff
  | 2, 4 => 0x3fffffcc000000000000000000000000000000000000000000000000000000000f1c77cf1e3ff000000000000000000000000000000000000000000000000000030c30431e3c10000000000000000000000000000000000000000000000000000cd3ffc0000000000000000000000000000000000000000000000000000000003cf3c8bce1c0000000000000000000000000000000000000000000000000000033ec3770e00000000000000000000000000000000000000000000000000000003ffc08bffe0000000000000000000000000000000000000000000000000000003fd348bf00000
  | 2, 5 => 0x3cf3c8bcfdfb90000000000000000000000000000000000000000000000000000cd3488cc1800000000000000000000000000000000000000000000000000000332cb7733e7ff000000000000000000000000000000000000000000000000000030c3743020460000000000000000000000000000000000000000000000000000f1ff8cf1ffc1000000000000000000000000000000000000000000000000000030c30031e3f90000000000000000000000000000000000000000000000000003ffc003cfc0000000000000000000000000000000000000000000000000000000c00000c1c3b9
  | 2, 6 => 0x3fffffc0c0000000000000000000000000000000000000000000000000000000030c37431e3ff00000000000000000000000000000000000000000000000000033efbf73e3c7e00000000000000000000000000000000000000000000000000030208730204060000000000000000000000000000000000000000000000000000cd0000000000000000000000000000000000000000000000000000000000000002c0740220060000000000000000000000000000000000000000000000000000cd3c88cddfb900000000000000000000000000000000000000000000000000000000000fffff
  | 2, 7 => 0xf1c70c00000000000000000000000000000000000000000000000000000000000000033224460000000000000000000000000000000000000000000000000003020803020400000000000000000000000000000000000000000000000000000332cb740000000000000000000000000000000000000000000000000000000000cd3488cddb8000000000000000000000000000000000000000000000000000030e38ff0e1c3f00000000000000000000000000000000000000000000000000030e38f30e1c3e0000000000000000000000000000000000000000000000000003cf3c88000000
  | 2, 8 => 0x30c37431e0000000000000000000000000000000000000000000000000000003fff8f30e1c3e0000000000000000000000000000000000000000000000000003ff3f8bfe1fc0000000000000000000000000000000000000000000000000000330fb7731ffff0000000000000000000000000000000000000000000000000000f1c70cf1e3c10000000000000000000000000000000000000000000000000000000000fdfbff0000000000000000000000000000000000000000000000000000c10408c000000000000000000000000000000000000000000000000000000003fffffcf1e3c1
  | 2, 9 => 0x33e3bf33e1ffe0000000000000000000000000000000000000000000000000003ffc377ffe0000000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000030c37401c3b90000000000000000000000000000000000000000000000000003cf3cf8cddbb90000000000000000000000000000000000000000000000000000cd34880c183800000000000000000000000000000000000000000000000000033efbf431e3ff0000000000000000000000000000000000000000000000000003ffffff3fffff
  | 2, 10 => 0x33efbf70e1c3e0000000000000000000000000000000000000000000000000003fd3f03fddfc00000000000000000000000000000000000000000000000000003fff083fff838000000000000000000000000000000000000000000000000000332ffff323fff0000000000000000000000000000000000000000000000000003fffbf7ffffff0000000000000000000000000000000000000000000000000003ffff03f01fc00000000000000000000000000000000000000000000000000000000003ffe00000000000000000000000000000000000000000000000000000030c38830c1c38
  | 2, 11 => 0x3ffffffffffc00000000000000000000000000000000000000000000000000003ffc303ffe3c00000000000000000000000000000000000000000000000000003f0ff7431e3ff00000000000000000000000000000000000000000000000000000003740003ff0000000000000000000000000000000000000000000000000000fdf7fc31e3ff0000000000000000000000000000000000000000000000000000003488001bb90000000000000000000000000000000000000000000000000003fd3f88cddbb90000000000000000000000000000000000000000000000000000fdf7fccddbb9
  | 2, 12 => 0x3fdfffffdffff0000000000000000000000000000000000000000000000000003fffffc00003e0000000000000000000000000000000000000000000000000003cf348bcfdbb90000000000000000000000000000000000000000000000000003fffffc0c183800000000000000000000000000000000000000000000000000030e3fff0e1fff0000000000000000000000000000000000000000000000000003cf3cfb0e1c3e0000000000000000000000000000000000000000000000000000f00700f003c00000000000000000000000000000000000000000000000000003fffffc31e000
  | 2, 13 => 0x3cffcffcffc3f0000000000000000000000000000000000000000000000000003fffffcfdfbff0000000000000000000000000000000000000000000000000003fffffc01c3b90000000000000000000000000000000000000000000000000003ffc000cdc0000000000000000000000000000000000000000000000000000003f2ff77f23fc600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc0030e00000000000000000000000000000000000000000000000000000003ffff77ffffff
  | 2, 14 => 0x30e38f000003e0000000000000000000000000000000000000000000000000003ffc00031e0000000000000000000000000000000000000000000000000000003fffffffffbb90000000000000000000000000000000000000000000000000000000b740004460000000000000000000000000000000000000000000000000003ffffffffe3ff000000000000000000000000000000000000000000000000000030fffc31ffff000000000000000000000000000000000000000000000000000030030031c3f900000000000000000000000000000000000000000000000000000000030e1c3e
  | 2, 15 => 0x3ff3ffbffdfff0000000000000000000000000000000000000000000000000003fffffc001fff00000000000000000000000000000000000000000000000000000038f0001c3e00000000000000000000000000000000000000000000000000003000003000000000000000000000000000000000000000000000000000000003f03403f01b800000000000000000000000000000000000000000000000000003fffffffe1ffe0000000000000000000000000000000000000000000000000003ce3cf3ce1fbe0000000000000000000000000000000000000000000000000003fe3ff3f01fc0
  | 3, 0 => 0x3ffff8bfffff900000000000000000000000000000000000000000000000000030e38f00c1838000000000000000000000000000000000000000000000000000300000300000000000000000000000000000000000000000000000000000000000030000018000000000000000000000000000000000000000000000000000003fd348bfddbb900000000000000000000000000000000000000000000000000000f00880e00000000000000000000000000000000000000000000000000000003fffff3fffffe0000000000000000000000000000000000000000000000000003ffffffcfdfbf
  | 3, 1 => 0xcd348801c3b9000000000000000000000000000000000000000000000000000030c37400003e00000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000038
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fea043fef1140000000000000000000000000000000000000000000000000003a83a23a81cca0000000000000000000000000000000000000000000000000002dd759eddd3310000000000000000000000000000000000000000000000000003aebaf3ae7cfe000000000000000000000000000000000000000000000000000177df6177efde0000000000000000000000000000000000000000000000000003aeba63ae7cde0000000000000000000000000000000000000000000000000002dd759ed99321000000000000000000000000000000000000000000000000000177dffd77efff
  | 0, 1 => 0x3f82003f891000000000000000000000000000000000000000000000000000003ffff63ffffde0000000000000000000000000000000000000000000000000003aea043ae70140000000000000000000000000000000000000000000000000002dd759ed993210000000000000000000000000000000000000000000000000002dd759c0102210000000000000000000000000000000000000000000000000002d82002d891000000000000000000000000000000000000000000000000000003fffffff993210000000000000000000000000000000000000000000000000002dd759edddbb9
  | 0, 2 => 0x28c30928c58b80000000000000000000000000000000000000000000000000003fffffc010221000000000000000000000000000000000000000000000000000007c5dc0762350000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003fffffc0102210000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000001269af1266cfe000000000000000000000000000000000000000000000000000177dffc010221
  | 0, 3 => 0x3f83f23a81eca0000000000000000000000000000000000000000000000000002dd759ed99ba90000000000000000000000000000000000000000000000000001228a61266cde0000000000000000000000000000000000000000000000000003ffffffaf72350000000000000000000000000000000000000000000000000003f83a23f89dca0000000000000000000000000000000000000000000000000002d83f22d89fca0000000000000000000000000000000000000000000000000002dd6a22ddd5520000000000000000000000000000000000000000000000000003ffe043fff114
  | 0, 4 => 0x3fefdde0000000000000000000000000000000000000000000000000003f8209ff891210000000000000000000000000000000000000000000000000003aebaf3ae7cfe000000000000000000000000000000000000000000000000000055559c55cbb90000000000000000000000000000000000000000000000000002d9650ed9930100000000000000000000000000000000000000000000000000028c30928c58b8000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000000001fbc000eeb
  | 0, 5 => 0x515ab0518dea00000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003ffe043fff114000000000000000000000000000000000000000000000000000173cf6d73a7470000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000002dd759edddbb90000000000000000000000000000000000000000000000000002dd759c0102210000000000000000000000000000000000000000000000000003aaaa63aa3446
  | 0, 6 => 0x3aeba63ae7cde0000000000000000000000000000000000000000000000000003fffffc0102210000000000000000000000000000000000000000000000000003aebaf3ae7cfe000000000000000000000000000000000000000000000000000177c04177e1140000000000000000000000000000000000000000000000000002dd6002ddd1100000000000000000000000000000000000000000000000000003f83a23f89dca00000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003aebaf0508120
  | 0, 7 => 0x3f83a23f89dca0000000000000000000000000000000000000000000000000001269af1266cfe0000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000002dd759edddbb90000000000000000000000000000000000000000000000000001701f21708fca000000000000000000000000000000000000000000000000000051450c51830100000000000000000000000000000000000000000000000000012295dd222aad
  | 0, 8 => 0x3fd7fbfa91eeb0000000000000000000000000000000000000000000000000002d83502d89b880000000000000000000000000000000000000000000000000003aebaf3ae7cfe000000000000000000000000000000000000000000000000000051450c518301000000000000000000000000000000000000000000000000000177c04177e114000000000000000000000000000000000000000000000000000051459c5183210000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003f83f23f89fca
  | 0, 9 => 0x55559c010221000000000000000000000000000000000000000000000000000177dffe8912210000000000000000000000000000000000000000000000000003ffe040010cca000000000000000000000000000000000000000000000000000177daf177edfe0000000000000000000000000000000000000000000000000002d9650ed993010000000000000000000000000000000000000000000000000003fffffff993210000000000000000000000000000000000000000000000000003f83f23f89fca000000000000000000000000000000000000000000000000000057c5dc57e335
  | 0, 10 => 0x3aebaf3ae7cfe00000000000000000000000000000000000000000000000000028fe0de8f7035000000000000000000000000000000000000000000000000000055559c55cbb90000000000000000000000000000000000000000000000000001228a612224460000000000000000000000000000000000000000000000000002dd759edddbb9000000000000000000000000000000000000000000000000000007df60076ede0000000000000000000000000000000000000000000000000003fffffc0102210000000000000000000000000000000000000000000000000003aea54fae7215
  | 0, 11 => 0x2dd759d2326670000000000000000000000000000000000000000000000000003aaaa63aa34460000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000002dd759ed99ba90000000000000000000000000000000000000000000000000001228a612224460000000000000000000000000000000000000000000000000002dd759edddbb9000000000000000000000000000000000000000000000000000173cf6d73a747000000000000000000000000000000000000000000000000000177dffc010221
  | 0, 12 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fffffffff3350000000000000000000000000000000000000000000000000003ffffffaf7eff0000000000000000000000000000000000000000000000000003aebaf0000020000000000000000000000000000000000000000000000000000007dffc076eff0000000000000000000000000000000000000000000000000003fffffff99feb0000000000000000000000000000000000000000000000000003fffffc0102210000000000000000000000000000000000000000000000000003fea043fef114
  | 0, 13 => 0x3f83f23f89fca0000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000002dd759edddbb9000000000000000000000000000000000000000000000000000007c0dc0760350000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000000000176edde0000000000000000000000000000000000000000000000000001228a63fefdde
  | 0, 14 => 0x3ffe04ffff1150000000000000000000000000000000000000000000000000003ffe54ffff3150000000000000000000000000000000000000000000000000002dd759eddd3310000000000000000000000000000000000000000000000000002dd759edddbb9000000000000000000000000000000000000000000000000000007c0dc0760350000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffe54ffff3150000000000000000000000000000000000000000000000000000514000518100
  | 0, 15 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffea63fff5560000000000000000000000000000000000000000000000000003fd7fbffddffb000000000000000000000000000000000000000000000000000127cafd2764770000000000000000000000000000000000000000000000000003fffffe8912210000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dd7fbedddffb
  | 1, 0 => 0x1228a61222004000000000000000000000000000000000000000000000000000007c0dc0760350000000000000000000000000000000000000000000000000003fffffd232667000000000000000000000000000000000000000000000000000000000054c9980000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000003f83f22d89b880000000000000000000000000000000000000000000000000002882003fefdde0000000000000000000000000000000000000000000000000003fffffe891221
  | 1, 1 => 0x3fcddda0000000000000000000000000000000000000000000000000002dd759edddbb9000000000000000000000000000000000000000000000000000051450c5183010000000000000000000000000000000000000000000000000003fffffd2326670000000000000000000000000000000000000000000000000000001fbc000eeb000000000000000000000000000000000000000000000000000007c0dc0760350000000000000000000000000000000000000000000000000003affaffaf7cff00000000000000000000000000000000000000000000000000000680d0066034
  | 1, 2 => 0x3ffffffab36670000000000000000000000000000000000000000000000000003ffffffa91eeb0000000000000000000000000000000000000000000000000002dd759c0102210000000000000000000000000000000000000000000000000003fff5dffff3350000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffffff3350000000000000000000000000000000000000000000000000003ffe0400100000000000000000000000000000000000000000000000000000003fffaf3fffdfe
  | 1, 3 => 0x3fd7fbffddffb0000000000000000000000000000000000000000000000000003fffffedddbb90000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000000015fbc010eeb0000000000000000000000000000000000000000000000000002883fbe881eeb0000000000000000000000000000000000000000000000000003fffffe8912210000000000000000000000000000000000000000000000000003fd7fbff99feb0000000000000000000000000000000000000000000000000000000000000000
  | 1, 4 => 0x2dd759edddbb9000000000000000000000000000000000000000000000000000177dffd23266700000000000000000000000000000000000000000000000000028820000000000000000000000000000000000000000000000000000000000003f83f23f89fca000000000000000000000000000000000000000000000000000177dffd2326670000000000000000000000000000000000000000000000000000000003fefdde0000000000000000000000000000000000000000000000000003ffffffa912210000000000000000000000000000000000000000000000000003f83f23f89fca
  | 1, 5 => 0x3aeba63ae7cde0000000000000000000000000000000000000000000000000003fffffff99feb0000000000000000000000000000000000000000000000000003f83f200002000000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000003fabf63fabfce0000000000000000000000000000000000000000000000000003febaf3fefdfe0000000000000000000000000000000000000000000000000003fffffd2326670000000000000000000000000000000000000000000000000003fffffc010221
  | 1, 6 => 0x3fffffd7183210000000000000000000000000000000000000000000000000003fffffd77efff0000000000000000000000000000000000000000000000000001228a612224460000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000002dd759edddbb90000000000000000000000000000000000000000000000000003fd7fbc0102210000000000000000000000000000000000000000000000000003fff5dffffbbd
  | 1, 7 => 0x1769ff176effe0000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003febff3fefffe0000000000000000000000000000000000000000000000000003fffaf3fffdfe0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000001228a61222cce000000000000000000000000000000000000000000000000000177dffc0102210000000000000000000000000000000000000000000000000003febf63feffde
  | 1, 8 => 0x3ffe043fff1140000000000000000000000000000000000000000000000000002dd759e8d52310000000000000000000000000000000000000000000000000002dfe042dff1140000000000000000000000000000000000000000000000000003fffffc010221000000000000000000000000000000000000000000000000000177dffd718321000000000000000000000000000000000000000000000000000177dffc0102210000000000000000000000000000000000000000000000000002dd7502dddb980000000000000000000000000000000000000000000000000001228a61222446
  | 1, 9 => 0x177dffd77efff000000000000000000000000000000000000000000000000000007c0dc0760350000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000000515fbc518feb0000000000000000000000000000000000000000000000000002882002dcd9980000000000000000000000000000000000000000000000000003fffffc076235000000000000000000000000000000000000000000000000000007c0dc010021000000000000000000000000000000000000000000000000000177dffd77efff
  | 1, 10 => 0x1fbc000eeb0000000000000000000000000000000000000000000000000003aebaf3ae7cfe00000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003fff5dc0102210000000000000000000000000000000000000000000000000003ffe043fff11400000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003fffffc0102210000000000000000000000000000000000000000000000000000000002dcd998
  | 1, 11 => 0x2dd759e8912210000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000002dd759ed99ba90000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000003fffaf3fffdfe0000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003fffffeddd3310000000000000000000000000000000000000000000000000003fd7fbffddffb
  | 1, 12 => 0x3ffffffffffff000000000000000000000000000000000000000000000000000177dffc0102210000000000000000000000000000000000000000000000000003fd7fbffddffb0000000000000000000000000000000000000000000000000002dd759edddbb90000000000000000000000000000000000000000000000000003aebaf3a81cea000000000000000000000000000000000000000000000000000177d5dd77ebbd0000000000000000000000000000000000000000000000000001200a21200442000000000000000000000000000000000000000000000000000177dffd210eeb
  | 1, 13 => 0x1fbc000eeb0000000000000000000000000000000000000000000000000003fff5dfaf72350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000003fffffc0102210000000000000000000000000000000000000000000000000003fffa63fffdde0000000000000000000000000000000000000000000000000002dd759edffbbd0000000000000000000000000000000000000000000000000003aebaf3ae7cfe
  | 1, 14 => 0x5409c0540310000000000000000000000000000000000000000000000000002dc3592dcdbb80000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000002dd759eddd3310000000000000000000000000000000000000000000000000003ffe043fff11400000000000000000000000000000000000000000000000000005145005183000000000000000000000000000000000000000000000000000000000000066014000000000000000000000000000000000000000000000000000000009c000021
  | 1, 15 => 0x1f20000eca0000000000000000000000000000000000000000000000000003ffff63ffffde00000000000000000000000000000000000000000000000000000000005081000000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000003aebaf3ae7cfe000000000000000000000000000000000000000000000000000051450c5183010000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000002dff5dedffbbd
  | 2, 0 => 0x3fea043fef1140000000000000000000000000000000000000000000000000003fffffe8912210000000000000000000000000000000000000000000000000003f83f23f89fca000000000000000000000000000000000000000000000000000177dffd77efff000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000003fffffc0322250000000000000000000000000000000000000000000000000003f83fbff89feb
  | 2, 1 => 0x12280412220040000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000000000003fefdde0000000000000000000000000000000000000000000000000001228a612224460000000000000000000000000000000000000000000000000000001fb0000eea0000000000000000000000000000000000000000000000000003fffffd2762350000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 2 => 0x3fffaf3fffdfe0000000000000000000000000000000000000000000000000003f83a23f89dca0000000000000000000000000000000000000000000000000003fffffd2322250000000000000000000000000000000000000000000000000002dd759e8912210000000000000000000000000000000000000000000000000000001fbc000eeb000000000000000000000000000000000000000000000000000000050c0002010000000000000000000000000000000000000000000000000003fd7fbffddffb0000000000000000000000000000000000000000000000000003ffea63fff556
  | 2, 3 => 0x2dd759edddbb900000000000000000000000000000000000000000000000000000000028810000000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000000000003fefdde000000000000000000000000000000000000000000000000000000000056e1140000000000000000000000000000000000000000000000000003ffe043f991000000000000000000000000000000000000000000000000000003fffffed993210000000000000000000000000000000000000000000000000000001fbc000eeb
  | 2, 4 => 0x3fffffc010221000000000000000000000000000000000000000000000000000177dffd77efff000000000000000000000000000000000000000000000000000051450c5183010000000000000000000000000000000000000000000000000002dd7fbc01022100000000000000000000000000000000000000000000000000028820028810000000000000000000000000000000000000000000000000000003ffffffaf72350000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000003fd759ff99321
  | 2, 5 => 0x2dd759edddbb90000000000000000000000000000000000000000000000000002882002881000000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000001228a61222446000000000000000000000000000000000000000000000000000051450c518301000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000003ffe043fff1140000000000000000000000000000000000000000000000000002dd759edddbb9
  | 2, 6 => 0x3fffffe8d52310000000000000000000000000000000000000000000000000001228a6176edde0000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000001228a612224460000000000000000000000000000000000000000000000000002dd759c01022100000000000000000000000000000000000000000000000000000280400220040000000000000000000000000000000000000000000000000002dd759edddbb90000000000000000000000000000000000000000000000000000000000066cde
  | 2, 7 => 0x51450c010201000000000000000000000000000000000000000000000000000000000122244600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001228a600000000000000000000000000000000000000000000000000000000002dd759edddbb90000000000000000000000000000000000000000000000000003aebaffae7cff0000000000000000000000000000000000000000000000000003aebaf3ae7cfe0000000000000000000000000000000000000000000000000002dd759c010221
  | 2, 8 => 0x177dffd77e3350000000000000000000000000000000000000000000000000003fffaf3af7cfe0000000000000000000000000000000000000000000000000003f83f23f89fca0000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000051450c5183010000000000000000000000000000000000000000000000000000000003fefdde00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc518321
  | 2, 9 => 0x3febff3fefffe0000000000000000000000000000000000000000000000000003fffffffff3350000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177dffc55cbb90000000000000000000000000000000000000000000000000003fffffedddbb90000000000000000000000000000000000000000000000000002dd759e8d5ab90000000000000000000000000000000000000000000000000003fffffd77efff0000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 10 => 0x3ffffffaf7eff0000000000000000000000000000000000000000000000000003fd7f23fddfda0000000000000000000000000000000000000000000000000003fff0d3fff9bc0000000000000000000000000000000000000000000000000001229ffd222eef0000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003ffff63f99fca0000000000000000000000000000000000000000000000000000000003fef1140000000000000000000000000000000000000000000000000003ac3ab3ac5cfa
  | 2, 11 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003ffff63ffffde0000000000000000000000000000000000000000000000000003fffffd77efff0000000000000000000000000000000000000000000000000000001fbc000eeb0000000000000000000000000000000000000000000000000003fffffd77efff000000000000000000000000000000000000000000000000000000159c000aa90000000000000000000000000000000000000000000000000003fd7fbedddbb90000000000000000000000000000000000000000000000000003fffffedddbb9
  | 2, 12 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fffffd276eff0000000000000000000000000000000000000000000000000003fff5dffffbbd0000000000000000000000000000000000000000000000000003fffffe8d5ab90000000000000000000000000000000000000000000000000003aebfffae7eff0000000000000000000000000000000000000000000000000003ffffffaf7eff00000000000000000000000000000000000000000000000000005005005083000000000000000000000000000000000000000000000000000003fffffd77e335
  | 2, 13 => 0x28fe0de8f70350000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003fffffc55cbb90000000000000000000000000000000000000000000000000003ffe042ddd1100000000000000000000000000000000000000000000000000003fabf63fabfce00000000000000000000000000000000000000000000000000012680412660140000000000000000000000000000000000000000000000000003ffe043af70140000000000000000000000000000000000000000000000000003ffffffffffff
  | 2, 14 => 0x3aebaf1266cfe0000000000000000000000000000000000000000000000000003ffe04177e1140000000000000000000000000000000000000000000000000003fffffffffbbd0000000000000000000000000000000000000000000000000000000a200004420000000000000000000000000000000000000000000000000003ffffffffffff000000000000000000000000000000000000000000000000000177dffd77efff0000000000000000000000000000000000000000000000000001755fbd75cffb0000000000000000000000000000000000000000000000000000000003ae7cde
  | 2, 15 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003fffffc010eeb0000000000000000000000000000000000000000000000000000001ab0000cea00000000000000000000000000000000000000000000000000017000017081000000000000000000000000000000000000000000000000000003f83503f89b880000000000000000000000000000000000000000000000000003ffffffffffff0000000000000000000000000000000000000000000000000003febff3fefffe0000000000000000000000000000000000000000000000000003febff3f89fea
  | 3, 0 => 0x3ffffffffffff0000000000000000000000000000000000000000000000000003aebaf28c58b80000000000000000000000000000000000000000000000000003a82003a8100000000000000000000000000000000000000000000000000000028830028818880000000000000000000000000000000000000000000000000003fd759ffddbb900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffff3fffffe0000000000000000000000000000000000000000000000000003ffffffffffff
  | 3, 1 => 0x2dd759c55cbb9000000000000000000000000000000000000000000000000000177dffd276eff0000000000000000000000000000000000000000000000000000501500508b8800000000000000000000000000000000000000000000000000000410900448b8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 396 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 396 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 396 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 396 then wireAt i else 0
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
  | 6 => 82
  | 7 => 56
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb9695cedb9653685b5b4c94fb187c3e5ad975e97ad209d4facd99b96ab94a992a70aed3f9ed6293196221b21902d5b0c8e6a85208a7a9a9d8a2f0bc1896611f28284318978b9448073b23fea736c3eab6ff442ca6fa4586169f194fb69904ec96602341964f83f645ef5b1065cf3f3cf5a2cc3f455e2737254306802509b8e214bd5d5044b83029749ee7a49481af57146c1b2c8468e3af943df8d0243b89a5d3d4cb9023c9dc9243c394efb3b113a1f371fff3132dfd22e316c6b9a2bf0eb492a4abc0b20f0ba561c0015e91b30be7f1914119e1658ec5615459a960c5be1980c12d1f908a8672206a5dad805ecc2ee05eb79380330b35301766d8100f8abef
  | 6, 1 => 0xffe602bdf56a71faf49b75c0ee12c54dec6f887bebb11d6be6527f1ce4db98e8de3480bcdcc9e4eed76d37a2cfd29977cec12179ce46ef54c3cb5e91bcd4bababc2067d6bbf07120
  | 7, 0 => 0xfe971ab2fb1c975df071128beee8ad45e8f3ed30e7311744dd21c15adb4ac3adda5e734ed2b37aa2cd7353edca94fea2c87c4895c3101f35c08ae272b8e919f6b6e02c80afe37ca7a86c13e6a5937c4ea0e187959f1f0e9294ffe11f8a713de3831991366f1f7e7a6bee9c076724e6de5bcd8fcd59bf3e1355e7a0d652e2f8d7526f455b4e31041e4cfebf194c6505a34b8b4c2a479295b946d957714433319840fd5c893f1911403c05e1c63bbd9fd83b9517d92cbbaac62563fe1925029ba323bebf211c91f0b519570811122bc8a90f52f7e705a02dba0346c6ec0122554d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 586 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 586 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 511 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 511 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 35 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 35 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764834918858530816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75828__k10_aux

theorem PEqualNP.Outside.V_meta_75828__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918858530816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764834918858530816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75828__k10_aux.upper, PEqualNP.Outside.V_meta_75828__k10_aux.lower⟩
