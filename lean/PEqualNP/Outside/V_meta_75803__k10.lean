import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75803__k10_aux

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
def goal_31 : Nat := 0xe8808880e8808880e8808880e8808880e8808880e8808880e8808880e8808880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa880a88088808880a880a88088808880a880a88088808880a880a88088808880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe880a880e8808880e880a880e8808880e880a880e8808880e880a880e8808880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 29), (14, 15), (14, 30), (19, 23), (19, 27), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 5, 6, 9, 10, 13, 13, 14, 14, 19, 19, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [7, 11, 7, 7, 11, 11, 15, 29, 15, 30, 23, 27, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [15449469099271]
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
  | 0, 0 => 0x3ffc0000000000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000030f3cc00000000000000000000000000000000000000000000000000000000000ccf2b0000000000000000000000000000000000000000000000000000000000033cd7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe8000000000000000000000000000000000000000000000000000000000003fabf200000000000000000000000000000000000000000000000000000000003af7cd00000000000000000000000000000000000000000000000000000000002ddf7f0000000000000000000000000000000000000000000000000000000000177dff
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 45), (14, 15), (35, 39), (35, 43), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [3, 3, 5, 6, 9, 10, 13, 13, 14, 35, 35, 37, 37, 38, 41, 41, 42, 44, 46]
def r2sG : List Nat := [7, 11, 7, 7, 11, 11, 15, 45, 15, 39, 43, 39, 45, 39, 43, 45, 43, 45, 47]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40832944900871, 38539365254923]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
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
  | 0, 0 => 0x7fe00000000000000000000000000000000000000000000000000000000000007c1f000000000000000000000000000000000000000000000000000000000000639cc000000000000000000000000000000000000000000000000000000000005272b000000000000000000000000000000000000000000000000000000000000ded7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe80000000000000000000000000000000000000000000000000000000000007d5f2000000000000000000000000000000000000000000000000000000000006bbcd0000000000000000000000000000000000000000000000000000000000056f7f000000000000000000000000000000000000000000000000000000000007ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (19, 23), (19, 27), (21, 23), (21, 29), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (35, 39), (35, 43), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (51, 55), (51, 59), (53, 55), (53, 61), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 6, 9, 10, 13, 13, 13, 14, 14, 19, 19, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 35, 35, 37, 37, 38, 41, 41, 42, 44, 46, 46, 51, 51, 53, 53, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 7, 7, 11, 11, 15, 29, 45, 15, 30, 23, 27, 23, 29, 23, 30, 27, 29, 27, 30, 29, 30, 39, 43, 39, 45, 39, 43, 45, 43, 45, 47, 62, 55, 59, 55, 61, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [58494118857479, 14552122918685, 63991625680651, 66220763974430, 30842935979293, 20947447654155, 66168486168350, 59602269773063, 27578843473693, 38681450519303, 58472592705325, 62900652410669, 3355329772295, 66203516995358, 59593646279431, 14539238016797, 40833212291847, 64004459005726, 66199187293981, 66220026824478, 66216367163165, 15450008071431, 62892098258699, 66202846955294, 14492228263175, 14522058148637, 59571416402718, 66220662130462, 58494168210695, 66203482261278, 63969462912798, 66168486169374, 50775878085895, 14539439278893, 64004559669022, 62892214721803, 58472659814189, 64004492560158, 62870639216429, 14522192299821]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 60
  | 5 => 445
  | 6 => 1272
  | 7 => 633
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc1b74adb4d379580291613f9
  | 4, 0 => 0xf2f253f0f01851d4dab7e12eca47f264c71f5404c15b5470b7b68bf5b7546078b4fa9766b08306a6aad1af899aaaa639994eae0d8e6100088c020180865764df7f8618997c6f81347b38e6c971d5f8e07104b1d06ccfc8376ca1b6fb69fd05b468408534682c30e86675bd79663a5af0621e58195fbeda735f9065ec5d9c8bc65316a53e4bfb302a49243d8847e38066422ed0c440b4e0a53f0cd9c33ebeb5263e6313bf3b16c449353b433331ca4b3b2e3c211b2d081bff2c0023e229b2cb3b28ba1d8e28a6fd4c272faf7824687c681d39dca715def14312dd5ff7123078a710f731b808f57c4c002a04be0022ceb2
  | 5, 0 => 0x17d3b1b916c9d2ec165568bb163e0d7d1582fad814e72a6e14c609b61458c11e1444a2371413b85313f88cc21310d8991212d72411830e631168e2c110f524961039e5f70fce03210f69b2430ef8e7d90ef5be490e8f779d0e89c7bd0e87fdd00e82b4b60e551c960e4455b40d619f540d213aee0cfd218b0ce3b92d0ccfb8b40cab8f320ca3b5de0c48d9830bc49caa0bbde2e20b6efe2e0afe9ac80aa018b40a98195f0a67efaf0a5155b008d8bd4207ec96730784ed88076cb51a06f3c1a40542dcf90521616604f6eb1504561dce03cb6edf039cc80b0351d1ce02ed717902ea2e91017bda3f016d805c01588b9b009937100097dd91002d858e002d40db
  | 5, 1 => 0x3171ea9331371cc530a88b95309f71963063d0dc303a89342ff537832f08af5d2ea0c4482d6ccb562c79a9c22c0e14a12bb398002ba0de4b2b4669d42ae7b9182ae21a092a419e4029ac4d0028b54e3f28431f682834e94d2810a2ec27e5f26427161fbe26ba18322671105424e0e81d24d3203b24cda3b2240c6fc223eebd27235a6186225a30402242147122059dba21d0dfcf2187b16c21831036215bd7b6213466bd20d6a2342046abec20315dc3202215df201d80a11f2f0f971eeaea5f1dd65f851cea487c1cb3ff1a1c5595101c431cdc1c1c7a841bbbdf641ba10c071abc43ca1a077bf219e579ea1985d5f319634a8318bfb067189bc8b0181449da
  | 5, 2 => 0x55fefad6551f6d875513f8cc54d8fa7f54a95491541f25c852eb20894fc76efa4f1211dc4e028a724de5590b4d84e5564d563c944ca5fb154c89d0324bcc6f4b4bb8e6144b86f6a44add30a049923ccd4985d9ca48da6143486fc24d479d9f504749a25f4620119a457f1957457a8313452455db44b8a0fe43ef78fe434c7fc342c8181d428b2bd54266018b416562524155f230407261223efc0feb3e43727c3e3a1a7d3d9f5f813d9e13f03d0fcad53bbd70243a3894653a16e507395f4038385ea02437d75f2737b9bc9837a1ee6136face8136d7baf63653fc18363ceb56360735fc358fa63e355d1cd434e4904e346e7e543420ed1033a692e43297b8cb
  | 5, 3 => 0x6f7c4fa86f75006c6f155df76f0eebe86e5e9e756cd28cd76c3d47b56c02c3716b36e4596a1ae3c66a0153b269fd05b469d634d3697d9137695e2aa46919958b68c7bb0e68b06b506806a54c67ca1f546761eabb66f8b9766663bc586602500a65ac33fa65786ff064a8274363f793be62e2f89262a19e3f626b4bdc62253be4621a2085620ccc85614077646121a85f60829800605f6e835f80cee15f0c0fab5e9adde95e97ea2d5e8c8e4c5e02cebf5d6e363c5d4bce575d35ad705c8e82ab5c552d1e5bd6c9675bce23165b49577159f3089e59df37c55935f3ae58b4d5965851c37c582fbf5a57f26efb57b35c8956d7bbe156bb557c5654b5ee56125888
  | 5, 4 => 0x8dde86b38d2ea2508cafd5908bd72ff58aad867d8a925554896db046888ce452886e62ac881d8a71871d2eb88632cb2685b31c958536ba3a853528a3850a521983f6719783492c7f82a4e78a8230e3a18221bbcf821f7e4880f2b8ca805dbe157fe453c67fba53517e01281a7d83bbf97d81ff367d4f84c87d09f5577d06b4c27cce84267baaca5779d2dd8b7971089878f95c1f78a13f59787236f3786ef9997830ebdd77fb248177c8c0a67798af1577512046765c2413761cff4775b25e0f75af0815758aa61e7570fd9a7534378b74e0e01a746c6be2742df615734d227872e707a072d28dc472c1deef7279084071e8015a71b1e0d7702dbfb96fbf23fb
  | 5, 5 => 0xb434601db1ac4cefb0802a1dafaafb42ae939becadf190daadb86cf9ad8c7a07acf65b6eac882e07ac2695e1ab23472daa4808eca953f693a9430703a853fc20a7fb3417a67803c1a627481aa5e0c597a5be43d0a5b456e3a3df8fe7a36f3c6ba3395041a187abcaa0e7232ca08e7f37a039de149f6c46a39f36a4059f2e15079e511edd9de93b7a9dce12459d4be3f09d2f1b169c0c59cc9bf4cc0e9befbce199bd0b2a993279e698aefb3b9811b16e9591f0ee952469c794f6fad594ebd61694c35f2d940e952993e5a48e92ccc5db927f0db5925a20fe923a5f409205f71b908f80e890819e5e9073fddc905f5f8d8f4176b68f35e44c8f1a39788e1bedd3
  | 5, 6 => 0xff30961bfef955f1fda75a5cfb62721df923cee2f739210ff71c1030f2f253f0f1f11e72ee97c4deedd7bd90ed1a00cdec172132e98ccb53e868a5dce727e8bae6968cc3e45872fae22d262ae1815425e110f92fde56981fdd1a5b1cdbac8068daeebe71da899927da3156e2d970e56dd6f33259d652e981d44fcc6ad426ce6bd421e744d3bcdb79d295ad77cf46f77ecefbcb1ece25ed70ce097c74ccf85c3ac81634e1c77a450ec6a8b1a6c56d92f5c4f4d7a6c41b4df5c3ed4bc9c3a6e73fc215a156c0d0417cbe0b1669bdb37f0cbd2a8a5dbbdd9218bae0112bb96b4206b8eedfabb84354a1b7eb041cb7b0b4c6b4e453be
  | 6, 0 => 0x71ebcc607183318070b6e2706e4120e06c8af8106b6b959068dc3d406533b1406494e0e0630c5f605fee19c05f4183005eca6a305bfdea5057fb2bf0573298d0567fa5105668ea60558c6c405437c4a0524aa2c04f262f504beab8f04a8471c0464b11904547ac40445ec04043aed2d043a407d0412d3a80405a80703fe10b503f54c9103f1a14a03e8417903cc60dc03ca4ac6034974aa033f33a903296f63031476fa02f60f2802d338cd02cb43c002a69759027b432e023e5948022760e601d045a5016a112501588b9b0135cd9e011ce9dd0104b42a00d6de4800be393e008ee2c40084b00c006610b300477616001f238800196e570010041b0004ac72
  | 6, 1 => 0xfeca8e60fce03210fc5ca4e0fb57c4d0f9408920f90e7c10f8eb4710f886e6d0f856abc0f74c8b60f39231c0f0a2ca10ed48efb0eccb7400ec0b7fc0eaa99e30ea563de0dfe87010dfcc1720dc576640da2053a0d8f57470d8687440d7a66490d15d59f0cd64ec30c76b2fc0c58a3390c3d02b30c2606440c01601d0b830a520b7ca9b60b7aa43a0b760dc10b7562550b052fcd0ae213d90ab5165e0aa50bd80a5a9dcf0a4b7ec00a3edfed0a232fa50a0d2c480a07784409b2dc29099be559097f4255095e84ee09571b04094dd467090bfa2608eb11d108defe5008c0717608a714d30892ea83088dd89708497536083a0ceb083137aa082a1dbb0807ec25
  | 6, 2 => 0x170095b516dd176916d1a88d167d5873167b58e815eae97115d150fb15c00e1e1576ce4215464706153cb616153315f2152b19b514d6810d14d0213d14cdfcae14cd083e14ab8778149e9d9f149a449b146dd6781442dc7a1418b8d5140ca0981401a17513e889c513e23a6c13ce865113b734db13b13c8e137eabf9135be6a3133fdf23132f83ee131b153c1305faff12e8e9b512e6d71512e34edb12c8c41612a8bcce12a8906c1274662d126c23b3123e6ab8122c61ce1219efdd121323f51203045e11fcb88511dfeecf11d7ef0c11a58ee011a2fa931182c6e910fafe6d10f7dc1910f5bbce10ee966510d6ef0210c02fbd108dfb00107ac0641042be7e
  | 6, 3 => 0x1df565bf1de8e6291d7550671d6a5e5d1d21fe5f1ceeaed11cb4d3181cb356241c321cbe1c0b1db81bdc203c1bd114f51bbefd001bba40231bb968751bac78411ba8fd461b8989a61b7a5ef31b4c93481af080381ae554351adda0ab1ac720e31aab4b721a9a0c751a81704b1a6e248f1a5c11a81a305b931a2abd101a09b19c1a00311a19f58fc019dfaf4d19b775791996d3a0195dd60e1932068f19084dea18e2799218b1b33e18a966bf18a1f77718a1db0a18917f9418667dc9185e1bcc185ae16018491f3e181ff916181d4a451817360717e5a7ad17d0e5d917b900e1178f9dc81788ef501783d36c176c3e871765f31f174266f2173fcca6170d28fa
  | 6, 4 => 0x2709954426b622e026a60199267850102650eca326057a5825dda42d25cfafe525c57df725b515bc25ad929c254dc78324fac72624f7ed0f24ebf29024e285d224c1317424a70702246acbab244eb627243a5fd623ed20eb23a42b1a238b380a23582dc0230e6ebf22fc9bdb22725c46227064542257403b22253f4c22059dba21f40ce0215bd7b6213eb0b521369d99212acd6b20e5fe2620d3d93220cd33b820bd12712090380e207d600820583cea20476526203a263f2039fdd7201ddecc201909542014b884200dffac1fa76a351f9748ee1f8d306c1f3289d01f1339b11eef54901ed2190f1ec054711e8104f21e7df9bb1e68e75a1e3f16cb1e373834
  | 6, 5 => 0x3116b5de30d6f4ba30c5a1fa3020be7a3007fae53001770d2ff4f1b92fedf4002fe2e0532f8a205c2f5852db2f4894ad2f364e4c2f2c033e2f16dd022f149e4b2f0aa1722ef431192eb2619a2eadb3d22e67bff12e3934a52e346ced2e2316352d82ca302d7eac952d6ecb4f2d4df9072d47d4242d4599c22cfd4cb22cbb12112c9221e72c5b3a6b2c5215d42c05dd8b2bde99f52bbc89022baf016a2b88840d2b7ac2912b66d5862b57a1952ae7b9182a6f09802a419e402a410c032a34e6df29ea084c299e07c429942e43298caa2529814ba0296c5440291b64552866bf5628561fd3283a0e3d2817a1ca27bf8f0327bd8e7e27b164f52713e13a270fa55f
  | 6, 6 => 0x3ab9c1273ab7b46f3a94af393a728eb63a6071293a4139e73a11b10239aa4f6c39a6d15b39955ad5394fcac639485204390d0b5438ed460a3899aedb384380063839ba7d3818317e37b7d27837ad689437ad143d37a5ab2f36ed2d8536e64155368ed393367fe06b3664ee0d363ceb563628707535e35c6635994833358fa63e35823129357446e435636ed435389f9734e1be4134d6594234bd92e334b9efcf34abc1a93459aef93456a4b4340c055d33bde2333395cf303387c5c43385f8263376f899334b791132e29cf832db49ce32ab05a8329818b0327f6bf2325683a632008a2931ed640031be3162318569d3314fc4ae313700c03134e2c23121131f
  | 6, 7 => 0x43a6d47543a5743a43654ba543611f1643575f6f433fa33f4323f83b4303f2f442ed00d242e2380a42a9adf842a7be6c4298d5b3429374d9426d9733422d12f3422b667c421efd334215e9814197cdb141814761417c5e0b417c5d42417ae7e741794a504177077d41730c30415c588440d60fc540d19f57409f53bf407b06a44075d01a40726122405380cd404969473f8b2cfe3f228ba93f0b3c833ebf5c103eaab5b23e51fe3b3e12c7723e0bcbab3de6e0fa3d3b09133cf948e23cb3b2033c904c443c5d338d3c153f903bd37f5f3bcc4b8e3bc2caa43bb597783bb15ba63babd8623b7a7d2d3b5aa5e83b3a508c3b1a26273af7e42c3acea5463abe3cd4
  | 6, 8 => 0x4cd391e84cd068964cc5fa3c4cad02654c4ad1124c3ac3c24c3100eb4c17e98e4c0b84464bd121864bbccb9c4b60c7774b5882384b2870a74b014a6c4af0b99a4ae5bac34ad794c24acb11904aa0170c4a993d914a94ba174a81d6d94a64fe6e4a5305234a48324d4a12326249a5c57f499f207949973a2e496afadf494fd5c44948fc3d494735504932a51249215d7348ef7a5e48e7cc2148e321934883fa034881c4db4856c31048501028484290cf47a969a64798997147623978475821f247224d9e465d31f0463a036a45eb319d45d63c9845d333c345b2a54c459a6236454771924546b5aa451dffdb4516d08944e317154487715b43fc1d4d43e02b98
  | 6, 9 => 0x588abc655883ea50584b577d58017ea857febcd657bff59157b99de1578562665745e0fb56c2b53356c1f2db56a52614569d4e595697767c56738d615630c6f7562b742b562609a65618d351559b09525586900f557f5c91557784d6554c7d9d554afd6254aaa4ce549d984f54453dff541f25c853df2141532b85a651f4736e51eea6ae51e96a1651e27bff51a7fdc351a3b22951901126518ce16f514d96cf5132bddf50fcb6f250e664b450b98cc05052d77b4fff82024f852c6d4f7d46494f3e5ad44ed591294eb4a9274e99469a4e967e4e4e4076434e2ee3624df632194d8edfa44d704fb84d4b754a4d2663bc4d0295c24d0203e74cfa5fe94cf748a5
  | 6, 10 => 0x6410c46763d9d96f63b6134d637d11e1632c349262d8cb5d62ad9431628e6f07628d2c46628562b16280cd0861f0cf7061b265a161998a686186cf60617feb5d60d36edb60c081b7605add076014a9d05fe7cd205fd2e99f5fc4a3aa5f3c4a0f5f16df6a5e71f8f65e656a0e5e655d4c5e29836f5e0962825dd029f45da62f275d9e8de65d915def5d6eca4c5d51cc7b5d03b9ec5cfc81f05cf2b5ff5c8e82ab5c8e153c5c83831c5c7a379c5bfa05395bdf984a5bbb23a85b4dc5895b3a8c005b0b3ef55ae82afe5aaea9d15a86b4fa5a75721d5a1f1dbf59d95b0059cc583a599395ba592a4abf58e7bdd358dbfe4c58d7e68458c2049758bcfd23589b9a1a
  | 6, 11 => 0x715da114713584bc7127bcda7111845170dba58270cfd2d67086eda0706fc19e701370f8701142476ff14a9a6fc7ff896fc4c6ae6f986eb36f81fc0e6f5ef0786f4c16b66f1bbb206f19fe846ee8d5556ee525036eaa49506e9f58c56e6a04f06e5c328b6e5220c56e3412e76d7ff5b76d5d4dc16d3cf0896ce2bb5c6cc76c076c55d0e46c1448fb6c031f576bf89d0c6bc331326b74c2336b6871146aca05646a4ef8b06a145e33689eda766866d1d3680a94f067e16b2f67b83906679c2b59672381046700302366fae65966a9da6a6694b153667b89e265f604fd65727670654ff6ea6539ae4664ef0a7e64818a9364618c5f64570b426415575464127297
  | 6, 12 => 0x7e7f34b57e2bfdb87e1c26677da329187d9e80da7d1d729b7ceaa5307cce63a77cc86c177cbb40697cacc80e7c07eb4e7bc583277baaca577b725a9f7b4daf147b366d597aff326e7afe7e117acc2fde7a94f1247a70f6017a38ec477a32935a7a2be2bb7a271abf7a2269da7a1a3cad79960ac6797ec6d17976ef16792e645b7921bb5678fc834178e6661678b54dc17891b1e4788ff4d678734632784a37a478249e1f7814c6db77c76e4b776f51797768eef4764d3db5756aeb3675346f6c74e4160d749263217452eaad73fef7b273e89d1d737c6a247370aa5872c5acef729330ea7288cc4f722f2814720f427a71fe05ed71ad4054718e49e4715db15b
  | 6, 13 => 0x8a8af92e8a4ae59e89f2d53c89cec5d189aec08a897fd931893c789988d133a788a51e9d8880453c880cdd5b8785c8f48779fbe08746fe8e87347efa8697e97e86396a27862eae4f862496c9862295548614974685d1b7bf85c3efdd85a4a1268577d88584fccbd184c9277b849fcae68498e7e7846fbb3c8408a2fd83ae4b3c839ce2a7833fcf3683386b8d8308306482e41c9182cf70fa827719248231084281a7924b819b4b088182b759815a7dfc81414c058103242c80f382ad80de6531809521478094d00f805dbe15803127a97fe8c8977fe581c87fbaa5987fa1e4517f80b8e37f5d02fb7f5b88137f20d6ab7f0b838f7eed42a27ee2a92a7ec2ff14
  | 6, 14 => 0x97680ef195ed34d69582637995225003946f1f6a9425fa4b9419aea493d611bd9353e877934f2dc4933784ad9309a0c392f9ae4292d7861c92a2d2b29291bd31928ccb8b927e36f292655130925b9ccb923784189223dc85920a199591d7069f91d301e19199b1d9912b58d69129b39190bd793590b9010d90853dfe903f9c678fe727818fb4e8f18f8431c68f35e44c8f308dbe8f037d7a8ef463db8ea119658e725f848e5638628e4e62f08e26e5f78ced8c018ce6acb38cdb19438c8b4a718c87dbf08c833b648c6eb7d78c452fcc8c236ba78c0b847c8be8e88b8bc8cd718ba0673b8b7565708b4e15358b34a47b8b1da96c8b02f4388afd75c28ac8737d
  | 6, 15 => 0xa8255610a7bffdc9a7b0e629a78229f8a76b4f4da6e386d1a6dd5c15a6bf7766a6768364a5da4240a570f6d1a4d670c4a4cd1909a4c467f2a4c1447ba3df8fe7a36f3c6ba35a4b36a2c26954a2b12677a296fa28a2642b0fa1ea4d8da1734de5a0fdb8f1a09d03cba05481699ffc394e9f6c46a39f6861d19f67cab99f18498f9efdaaf79ea165819e6e1c509e2dbe589dfb40999dccd3d09dc7b8199d58cf549c8b5c7e9c808b149c72a3fe9c6f54319c029e899bd345fc9bc6cc179b624f859b5bb1f19b5572649b3c76da9aa6da719a482b1f9a2ec32299f0e88f99795ef0997486349952a78899428cac993cbbb5992c9f8b98e3b7e998b5e8a7989f4104
  | 6, 16 => 0xb792a617b749d50ab71d2031b6eb0984b6b24ed4b62bf158b5ed3c51b5a0c1abb5937946b58ff299b5681dccb56049b5b4ed1118b4a3af31b44ffd55b40a363cb4081b57b34b2de9b3208aadb3097d2bb2a179deb2a00218b28d777ab22ac669b21e551ab17c46f1b13c9edfb110084db102406bb0f756bdb0f45aa7b0e62160b0d17b42b0b62913afc57384af7e4e4baf5aa227aee36e06aeb1faadae8a636eae7a07f8ae129a99adce3011adc8f520ad94f686ac6ef4bfac637b96ac207a85ac0d8531abdd1220abd3209dab42051eaaf860f8aa9e82cdaa97474aaa7c5c56a9d0c5fca97755a4a95a76f5a9012b27a8fc3611a8b2cf0da89a1b07a826a19e
  | 6, 17 => 0xcf6ae6fbcf0fe529ce00b9e2cdf1cc24cdef7705cd7d885ecc588568cbcbe9edcb079048ca2c216cc9ea9cccc9ea613bc9ac6cdec955416bc92eff1fc8c3d232c7e9128dc6fa342cc5f236b8c5ed9b64c5e610b9c5d3a1b6c582ca07c4f09b0fc430c904c3ed4bc9c372a021c2d474bfc29d9c4ec1fd94bec1c74be6c19cda02c0eb8503c0d0417cc0c5fa01c0aefa8cc0a8d512c076f128c060a091c0507b35bf5e8ac1bf54dca4becb0a92be4ec97ebe3bf042be0b1669bce537febc9eab44bc741982bc69a964bbfbc9c3bbf13299bb9554cdbb25780fba395bbeba26d3d4b9ce2fa6b906c6e1b850c4b9b8031352b7c8f818b7c62c7eb7bc51e7b7ad0865
  | 6, 18 => 0xe6a15dd3e5eb024ee54da7b3e542f83be4ec07f4e3a2e59be3963e6de3879866e2d0e57ee261417de1dcd815e1d78511e1d1ec39e1c1513be142fc6ee112c699e0f48f56e0568aaedfddf97bdeb9fbbcde3eef08dd889314dc85c203dc5fc220dc0d1a39dbc78eb0dbbbbc27dba5c180dae74a72da916137da899927da839955d9245039d8fc9c9fd8c3e448d8bdf00cd854acfdd83420ded825bc9ed8078597d7560820d749fb11d72af889d70860edd6d828a2d59bfc3bd578c17bd4f3c4e7d43a869fd2b65212d29d8d76d228ce82d2205d4ed1f8e2cbd1adc1ced1a3faf3d19460c6d138918bd1256833d0f95577d0973915d03db7cad000bef7cf89ee0c
  | 6, 19 => 0xff99db15ff0d80a2febbc6acfe6faf54fdf4a2a0fd1cc63efd03f230fcbb26fbfca6220bfc731467fc697111fc02cecffba0428cfb6b201bfad3ffe0fac0f34cfa9321d7fa1b5c1bf9f5fb7ff9668c91f93770f2f88ed30ef7e9791bf7bad5e3f7b51a05f7ad0e01f7681821f760f6a9f65e8d6cf579840af3ad4233f27dee33f1dfc445f1b74c4bf13efbbbf13e2b22f0c4596cf0a2a9e6efda37b6efb9afc6ef52b4eaee139e3aedff4ae2ecdb2a90ec9aa4e8ec5ed828ec17723aebf6128deb9e1ad9eb813c55eb1a9bc8ea7009f5ea012874e9d25bfde918fde8e7fc7670
  | 7, 0 => 0x106602d20feca8e60f90e7c10f88aeee0edcd7070ed96cbf0ed48efb0ecd7e060eccb7400e62c7b30e5b66e90e56808d0de1f81f0db6ae630db3a33c0d7a66490d4e01930d359d660d31a8270cf973980c56f7340c11c00d0b8bbf6b0b5d6d290ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907f908f707852a5a07540f0806fed3e006e4120e06d33f7406c8af8106533b140626d89106259b00058c8cb80544cdf605152b6504b0d4b10499b2c1046cf47e0451cc9a043aed2d0402104d03edab4903a5f4b3038f05d20306fda902fbbdeb02f5fddb02cb099502c7e1c60218385101dd076b01c0cf2f00f26ece007bfa2a002f4827
  | 7, 1 => 0x23a42b1a237bfe7b22f2b39022d42c9422ce1c66225227cd2232fccd21f40ce0216845b420bd10b42039fdd71eb180c41e1b1b781df0a8231dad523a1d26fbc01d0c61251c7f660e1c567a591c1160c61c0b1db81c02e4e51bd38e271bb0c3a11b9b06e31b6588df1b30b0d61b22957d1ae554351a93f4c61a28899f19e4b47719c2d80519b15e681983ef5b196939d2196926bf194d07b418bc18ae189246be17c2485d178028051742223f16ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147be17a14445611141f8fdd140ddc3213ec0a3313c64d7e13b478a2132f5a0212766fe611f546a611c9fc59108cbea2107ac06410739a89
  | 7, 2 => 0x3818317e37f14df1376a4f6936ce802a3661bf2535e35c6635db239335958136358f846f356e0b5e356a86a334d1c21a34bd92e33463105d3387c5c433513a603284d74d325683a631dfadd331c32ec331b30d7c317904b9315f0dca313507a630c2219f3092a0e2301873802ffd69612ff00c9c2f55b7b22ee5f83b2e67bff12dc35a212cfda1512cf45da32ceb381e2c9d909e2b5379482b42fd002ad82ba32ad2a9b42aa950482aa4095a2a36041229b5cb3829444417292e66d928f2496d28f185fd28dc699928a5bcb42880e0ed280c081527b164f526f479f926c74c0626b6092925720095250869ae24f1d90e24c4815c24bad1af242a74e0241a19e7
  | 7, 3 => 0x49a1a3af493d4cfb48be36e9485c142b47f7376147e56217470ecdb246f3f1d64667b1cb4621c46945d1eda1459a6236452bb7f6451dffdb4514c0b444efaef6448b58424488eff643e02b9843a4bde943876b20432830454323f83b4303f2f442a809fe41ba41a0417604ab40fe68b2409f8ab4408d4406407b06a4405648194027bccd3fe16c1f3ef2c9303ecde4943eca17bc3eb5e2393e51fe3b3e518b853de6e0fa3d7b1e3a3d3b09133d32d0403d084ce73ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93aefec363ac6befb3a9cdd1a3a4179283a3b4fbd3a2919be391c69b53913ae5c38b8fc733889bf72386dc67538495668
  | 7, 4 => 0x6107040460c081b7608a602b6014a9d06013f4555faaa4325ee65ec95e6214035e199a5c5dfdbd4f5d3edab75d017f515cfc81f05c6ed33a5b8b47325b53dfd65b1760205a910ab55a0f56b158bcfd235883ea5057c463485731eb8a571cea8356c7b29456713ef9564fc878563a3637562609a655fdc57d555e780a54f23f9c54bb116254aaa4ce545c920b53e4bf65538ed0be52652dd55264f3015223ea5a51f4736e51d26b815164663951529dc450429db55015e3964fb0e21d4f85907a4f2308104f1c75a54eb1e7524def43ed4d2f3c8a4d2885244cd3f7294c8d80f44c8364a34c0b84464c034b734b36c4a04b0d46544ae5bac349d837ae49c137dd
  | 7, 5 => 0x79ff8fe979fc07f6795af538794886ac78e4f5a278ba6f2e7838b07777e48d2577cbd182776f517976b0ffbe76abcfae768e6365764d3db575a3370774e4160d748bed82739f2b3971e3fb2171cfa26f719204c5717e297e711403f8711184516f9675c96f7a8d556f36b6b86ee525036e4243826d7b8cdc6d5d4dc16cb455396bfb0bf96bbf6b7e6afb3f026ad542766a498d1169904ec96874221a686021f6679e3ab8679b211f675a94b06722ad0067108e5267103ec566ea28f0664a2e4d6608c41365f604fd655e0be164c1724564bb1a686482b4d96438425e63ff7f4763d8096f6356820c63201c0762a89ff762125aeb61b3740a6139bdd861356e34
  | 7, 6 => 0x97aac54297942172967edfc895feb81b95546bd094dbd1b494acc9529492ddb293ffe5d593494f899244de839242763790dec3a290943691902d5b0c8f0950aa8ef463db8ed4acb68e6a85208d8425078cd7daf68cac4f718c0b847c8b3625d88b02f4388ac1d3288a7a9a9d895dd9a188c8f86088ad1ada87b4a88f8726336286c3604986229554859d96c6855ede98852f6aa284fccbd184689b4d84135e9584013fe783b31a7d83490ab0833fcf368302b3d682e694cb82843189824f20f681c3b156812fe8bb8128f3f380cebde18077f719804dee4d7f2d59fd7e0ce9f17dd7bdf57d601b887cc8e7197c7dc63b7c3a52057b7c8fb07a5ac6337a3e2a5c
  | 7, 7 => 0xb110084db102406bb0b62913b03b1c5fb0049811afd73875af359018af0a244eaeec9bcaae96a897adf62d26adf473f8adcd7c31ad7136f2acd99b96abd3209daabb0592aa7319c3aa6baa8baa014fa2a99d0106a9536d8da8fc3611a8d53ae9a8aceb64a888922ba85bc329a837e8f9a7de7870a77db8c7a77550a7a7376a35a6183f77a5cfa42ba54349f0a4a77657a42a80b8a4234630a3ac4ce7a258df4ea10a5eb9a039bc45a022680c9e60f45a9deb9d439de979739de491ff9cee05e09ce2885c9ca6bdbc9c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad89972845b993e76f198fd6fd798e90a559839f57d98210bea97e41072
  | 7, 8 => 0xd0bc3a17d0657b73d03a22d3cff609b7cedaf033ce16f6e3ce00b9e2cdef7705cd52d7cdcbd6d1cbcaccec61ca86cefdca2c216cc9d81675c9ad816cc9ac6cdec90dcec6c82a4e78c7abb727c68acfd0c66c1ee5c58557c3c4da6697c4cca2acc3753fb4c2d474bfc169a7a0c11b76cfc0cf08e9c060a091c0510313bf75efa6bef995f1bed51344bead66f1be769f18bdbc8780bd15572dbc69a964bc1d1430bbfbc9c3bb25780fba47a138ba2b822dba11faf3b9653685b8db3bf4b7f96484b7c62c7eb7ad0865b7794bf6b749d50ab68c65c3b5c668b8b4ed1118b4659c05b413c523b40dd47bb40748eeb401a675b34b2de9b275c1e6b1838f47b1295a81
  | 7, 9 => 0xffb3f673ff0a3806febb539efdf4a2a0fd533e5bfd373359fd13df5cfd1304b1fc4e4806fbadfa39fb34fe8ff9294428f8f9194ef8ec2452f56a71faf0a9d6b2ee9b0dd6ee82c328ee18b783ee12c54decdb2a90ec58a0dbeb406b8feab44034eaa4b7c1ea5d0618e9e3dfc4e8dba282e8a202a5e78c552be72b167be7125d9fe6527f1ce59e6d1ae47a7377e4386609e3963e6de2295a12e1df1b87e183f5d5df35f6a6dcf66048dccedae9dc5b1b28dc06615adb27b5cbdabcacbbd99d6794d8fc9c9fd80e38fad7fdd228d75bfcc7d533317ed43a869fd2925225d271ba71d11892ce
  | 8, 0 => 0xf9554771f56a71faee12c54deab44034d43a869fc708d5a6c68acfd0c43bc065bc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187958302b3d677cbd1826e42438269904ec96356820c62a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000fa00aa00f8008800000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f000a000f0000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0f0f0f000f000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ff00aa00ff000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cc888888cc888888
  | 0, 2 => 0x8888888888888888000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0f0a0a0f0f000a0000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000
  | 0, 3 => 0xff00ff00ff008800000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000f000f000f0000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000f0f0a0a0f0f00000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0
  | 0, 4 => 0xc8c88888c8c88888000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000555555555555ffff000000000000000000000000000000000000000000000000cccc8888cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000f0f0a0a0f0f08080
  | 0, 5 => 0xe0e0e0e0e0e0c0c0000000000000000000000000000000000000000000000000ffffaaa0ffff0000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ff00aa00ff0088000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000ff00ff00ff00cc00
  | 0, 6 => 0xcc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffffa8a8ffff0000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ffaaaaaaff888888000000000000000000000000000000000000000000000000aaaaaaaaaaaa00000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 7 => 0xf0f5f5f0f0f7f7f000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0f0a080f0f08080000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000fc00fc00fc00cc00
  | 0, 8 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f0f0f0f00000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000eeeeaaaaeeee0000000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000a8a8a8a8a8a888880000000000000000000000000000000000000000000000003333777733337777
  | 0, 9 => 0xc8c0c8c0c8c0c8c0000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ffffaa88ffff000000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000f080f080f080f080000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ffffffff00000000
  | 0, 10 => 0xaa00aa0000000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffffcc00cc00
  | 0, 11 => 0x55550000ffff000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c00000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ff00ff000f000f00000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000f0a0a0a0f0000000000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 0, 12 => 0xf0f0f0f0f0f08080000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000f0f0f0f000f000f0000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffffaaaaffff8888
  | 0, 13 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000aa80aa80aa80aa800000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 0, 14 => 0xfafaaaaaf0f00000000000000000000000000000000000000000000000000000fff0fff0ccc0ccc00000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000ffffaa88ffff8888000000000000000000000000000000000000000000000000ffffaaaaffff0a0a000000000000000000000000000000000000000000000000f0f0f0f0f0f000f0000000000000000000000000000000000000000000000000ffff3333ffff00000000000000000000000000000000000000000000000000000f0f5f5f0f0fffff
  | 0, 15 => 0xff0000ffff0000ff000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000aa00aa0088008800000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000005555555555557777
  | 1, 0 => 0xffffffffaaaa0000000000000000000000000000000000000000000000000000ffffaaffffff00ff000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000fefeaaaafcfc0000000000000000000000000000000000000000000000000000000050500000f0f0
  | 1, 1 => 0xee00ee00ee00cc00000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000000000005f5f0000ffff000000000000000000000000000000000000000000000000aaaaaaaaaa888888000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ff00ff00fc00cc000000000000000000000000000000000000000000000000000000cccc0000ffff
  | 1, 2 => 0x3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000aa88aa88888888880000000000000000000000000000000000000000000000000055555500ffffff000000000000000000000000000000000000000000000000aaa0aaa000000000000000000000000000000000000000000000000000000000ffffa0a0ffff80800000000000000000000000000000000000000000000000007777777777777777
  | 1, 3 => 0xf0f03030f0f00000000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000ff00ff00ee00cc00000000000000000000000000000000000000000000000000ff00fc00ff00cc00000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8
  | 1, 4 => 0xffffffffc8c8c8c8000000000000000000000000000000000000000000000000f3f33333f0f00000000000000000000000000000000000000000000000000000f0f0a000f0f00000000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000ffaa0000ffaa00000000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ffffffffffffcccc
  | 1, 5 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffff2222ffff0000000000000000000000000000000000000000000000000000fffaaaaafff00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffffaaaaf0f00000000000000000000000000000000000000000000000000000ffffaaaaffff8080000000000000000000000000000000000000000000000000a8a0a8a0a8a0a8a0000000000000000000000000000000000000000000000000ffff0000eeee0000
  | 1, 6 => 0xf0a0f0a000000000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ffffff00ffff00000000000000000000000000000000000000000000000000000f0f5f5f0f0f5f5f000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0
  | 1, 7 => 0xffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ff000f00ff000f00000000000000000000000000000000000000000000000000f0c00000f0c00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000ffccffcc00000000
  | 1, 8 => 0xfff0fff0fff0fff000000000000000000000000000000000000000000000000ffff3030ffff0000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000ffffffffccc0ccc0000000000000000000000000000000000000000000000000ffa0a0a0ff0000000000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f
  | 1, 9 => 0xe0e0e0e000000000000000000000000000000000000000000000000000000000ff888888ff888888000000000000000000000000000000000000000000000000ff00ff00ff000f000000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fa000000fa000000000000000000000000000000000000000000000000000000f0f0e0e0f0f0c0c0
  | 1, 10 => 0xff333333ff000000000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffffafafffff0000000000000000000000000000000000000000000000000000fffffafafffff0f00000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000ffffff00ffffcc00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000fafafafa00000000
  | 1, 11 => 0xffffafafffff0f0f000000000000000000000000000000000000000000000000f0c0f0c000000000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0aaa0fff00000000000000000000000000000000000000000000000000000f0c0f0c0f0c0c0c0
  | 1, 12 => 0xeeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333333333330000000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000aaaaa8a8aaaa8888000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ff00ff00ee00ee00
  | 1, 13 => 0xf0f0f0f0f0f3f3f00000000000000000000000000000000000000000000000000ff00ff33ff33ff000000000000000000000000000000000000000000000000ffffbbbbffff0000000000000000000000000000000000000000000000000000ffaaaaaaffaa0000000000000000000000000000000000000000000000000000faaaaaaaf0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc00000000000000000000000000000000000000000000000033cc33cc33cc33cc000000000000000000000000000000000000000000000000fafaaaaaf8f88888
  | 1, 14 => 0x333f333f333f333f000000000000000000000000000000000000000000000000fcfca8a8fcfc00000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000aaaaaaaaa8a888880000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000cc80cc80cc80cc80000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000f00ff00ff00ff00f
  | 1, 15 => 0xcccccccc333333330000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000555f555f555f555f000000000000000000000000000000000000000000000000ff00ff00880088000000000000000000000000000000000000000000000000000000555500007777000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000ff008800ff008800
  | 2, 0 => 0xffffff00ffffff000000000000000000000000000000000000000000000000f0f000f0f0f000f0000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeeeffffcccc000000000000000000000000000000000000000000000000eeeeeeeeeeee00000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ffffffffffff8888000000000000000000000000000000000000000000000000aa88aa88aa888888
  | 2, 1 => 0xffff00000000000000000000000000000000000000000000000000000000eeeeeeeecccccccc0000000000000000000000000000000000000000000000000000ffcc0000ffcc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000f0f0f0f05050505000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000f0f0f0f0a0a00000000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 2, 2 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000fffffcfcffffcccc
  | 2, 3 => 0xffff0f0fffff0000000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ffff00ccffff00cc0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cccccc88cccccc8800000000000000000000000000000000000000000000000000ff00aa00ff00aa000000000000000000000000000000000000000000000000fffffff0ffff0000
  | 2, 4 => 0xf0f08080f0f08080000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffffffaaffffff00000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffff000fffff000f
  | 2, 5 => 0xfefefefecccccccc00000000000000000000000000000000000000000000000000ff00ffffffffff000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000fa00fa0000000000000000000000000000000000000000000000000000000000ffff0033ffff0033
  | 2, 6 => 0xffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffffff00ff0000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ffffffffff00cc000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0
  | 2, 7 => 0xff55ff00ff55ff000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000ffffffffaaaa88880000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fffff0f000000000
  | 2, 8 => 0x1f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffffffffffff0f0f000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffffffccffccff000000000000000000000000000000000000000000000000ff0f0f0fff0f0f0f000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000003030303000000000
  | 2, 9 => 0xfffffcfcffff00000000000000000000000000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000ffffffffffcccccc000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000ffccffcc0000000000000000000000000000000000000000000000003333333300000000
  | 2, 10 => 0xccccccccffffffff0000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000000000003330333033303330
  | 2, 11 => 0xfcfcfcfcfcfccccc000000000000000000000000000000000000000000000000ff55ff5555555555000000000000000000000000000000000000000000000000ffffffffffff5555000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000e000e000e000e0000000000000000000000000000000000000000000000000005555555500000000
  | 2, 12 => 0xf0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ff000000ff00ff00000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000fff0ff00f0f00000000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000f0f0f0f0c0c00000
  | 2, 13 => 0xaaaa00000000000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000ffff0000f0f000000000000000000000000000000000000000000000000000000000ffaa0000ffaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa000000000000000000000000000000000000000000000000ffffffffccccc0c0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000fe00fe00fe00fe00
  | 2, 14 => 0xaaaaaaaaaa000000000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f00000000000000000000000000000000000000000000000032323232323232320000000000000000000000000000000000000000000000000303030333333333000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffffffffffccffcc
  | 2, 15 => 0xaa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ececececcccccccc00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000afafafaf0f0f0f0f00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ffffffff00550055
  | 3, 0 => 0x5555000055550000000000000000000000000000000000000000000000000000cccfcccfcccfcccf000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ff00f000ff000000000000000000000000000000000000000000000000000000ffff0000ffffff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000aaffaaffaaffaaff
  | 3, 1 => 0x303030300000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000f0f00000000000000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 3, 2 => 0xffffffff0f000f00000000000000000000000000000000000000000000000000ffaaaaaa00000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff03ff03ff03ff030000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000fffff0f0ffffc0c0000000000000000000000000000000000000000000000000ffff00f0ffff00f0
  | 3, 3 => 0xeeeeaaaacccc000000000000000000000000000000000000000000000000000000f0f0f000f0f0f0000000000000000000000000000000000000000000000000ffffffff00aa00aa000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ff0fff0f0f0f0f0f000000000000000000000000000000000000000000000000f5f50000f5f50000000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5
  | 3, 4 => 0xaaffaaff00ff00ff000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000ffffffff55ff55ff000000000000000000000000000000000000000000000000f0fff0ff00ff00ff000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000fff0f0f000000000000000000000000000000000000000000000000000000000ffffffaaffff0000
  | 3, 5 => 0xffffffffcccc8888000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000ffffffffffffff00
  | 3, 6 => 0xf000f0f0f0f0f00000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffffffff00f000f0
  | 3, 7 => 0xf0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f000f000c000c000000000000000000000000000000000000000000000000000fafaf0f0aaaa0000000000000000000000000000000000000000000000000000ffffffff0a0a0a0a000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fcccfcccfcccfccc
  | 3, 8 => 0xfffcfffccccccccc00000000000000000000000000000000000000000000000088888888aaaaaaaa000000000000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000fcf0fcf0cc00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000f0f00000ffffffff
  | 3, 9 => 0xeaeaeaeaeaeaeaea00000000000000000000000000000000000000000000000000000f0f0000ffff000000000000000000000000000000000000000000000000ffffffffeeeecccc000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000ffffffffdddddddd000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 3, 10 => 0xffffffff000f000f000000000000000000000000000000000000000000000000faaafaaafaaafaaa0000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000fff00000ff000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ffffffffffffc0c0000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa0000000000000000000000000000000000000000000000000f0f0f0f0f0fffff
  | 3, 11 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000a0a0a0a0808080800000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000aaafaaafaaafaaaf000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f0000000000000000000000000000000000000000000000000ffccff00cccc0000000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ccccffffcccccccc
  | 3, 12 => 0xfffff0f0000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000f0fff0ff00000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000f3f30000f3f300000000000000000000000000000000000000000000000000003333222233332222000000000000000000000000000000000000000000000000ffff0fffffff0fff
  | 3, 13 => 0xff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ffffff00cccccc000000000000000000000000000000000000000000000000000000000077777777000000000000000000000000000000000000000000000000fff0fff0fff00000000000000000000000000000000000000000000000000000f8f88888f8f88888
  | 3, 14 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f5f5f5f500000000000000000000000000000000000000000000000000000000ffff333300000000000000000000000000000000000000000000000000000000ccccccccccc0ccc00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000
  | 3, 15 => 0xaaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffff0000ffff33330000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000005555555577777777000000000000000000000000000000000000000000000000ff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300
  | 4, 0 => 0xccccccc0ccccccc00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000002222222200000000000000000000000000000000000000000000000000000000fff0f0f0ff000000000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0
  | 4, 1 => 0x4444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000000000f0000000f000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000f8f8f8f88888888800000000000000000000000000000000000000000000000000000000222222220000000000000000000000000000000000000000000000000000777700007777
  | 4, 2 => 0xcccccccceeeeeeee000000000000000000000000000000000000000000000000000000005555ffff000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff0fff0fff000000000000000000000000000000000000000000000000dddddddddddddddd
  | 4, 3 => 0x11111111333333330000000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000000000003333ffff000000000000000000000000000000000000000000000000cccccccc888888880000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000aaaaaaaa888800000000000000000000000000000000000000000000000000005550555055505550
  | 4, 4 => 0xfff0fff0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa000000000000000000000000000000000000000000000000055005500ff00ff00000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000f0f0a0a000000000000000000000000000000000000000000000000000000000aa00aa00aa000000000000000000000000000000000000000000000000000000ffff0000ffffaaaa
  | 4, 5 => 0xfffff0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f00000000000000000000000000000000000000000000000000000000000eeeeeeee000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa00000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333
  | 4, 6 => 0x30303030303030300000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000fefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa
  | 4, 7 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000afafafafafafafaf
  | 4, 8 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa
  | 4, 9 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffafffafffafffa00000000000000000000000000000000000000000000000000000000cccccccc
  | 4, 10 => 0xfffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ff00cc00ff00cc0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 4, 11 => 0xffffcccccccccccc0000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000c000c000c000c000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20100630140400cc02004003
  | 4, 0, 0 => 0x150242408d00008815084174000150801e00100007c090780040001d0700100100006c0906817400015064010010160541800c175000160541400d00004c020100040001201000031000044100040040000f03804001000034040000c40000b0240401900002809020074
  | 4, 0, 1 => 0x150d40408d0000d015060334000320240401d0000541e0c43040001d0542f05d0000b82d010064000220b4040190220541800c1750002c0ac0401d00008815050034000150241e08d0000a809010294000280241e0010000540909c264000200100003100005409078254
  | 4, 0, 2 => 0x150d41e0c501d07037060005000220f83700100005412010004000150f4040010000540d0100040002a0240408d00006c3c010074000150241e0ed0000e8390100340001d0e0180010000a80901000400022024370d90000a820010004000050240400100006c1509c034
  | 4, 0, 3 => 0x150241e0c500003c35010314000150244405d000054090203140002210c0400d0000741c0100640002a024001090000741506041400015024311010000882d0040040001104004019000054040003f4
  | 5, 0, 0 => 0x6c1d0b40401c03600015024040c454505453148040600060005103c09010315000500743e0dc005000480742d13c0050004803c350104e50004d05409010365000480740905c4c50004805420010005000480744b0dc0050001502c090100050001d0244a12417500048054470841750001d1182d0040050001d024370d8455
  | 5, 0, 1 => 0x1d07c0901000500048074151880050006114c090dc00500060054090004250004814c2d004005088090103700007600015024040a45f500015178040005d5000480b4010005c50005b14c040003050005a0540901029500015024590100050001d0245801c5750001d0243712436500016054090102950001502456124555
  | 5, 0, 2 => 0x22054090100650006514c090100050006c074091281750001d0542001000500048074090dc6b50004814c090106a50002205400108305000480744301069500068054670100050001d0544606033500066194090100050001d1943e01000500048054091900050001518c470100050001b0241e0000c5000220244a010005
  | 5, 0, 3 => 0x1d1c8040000c50001d10c460100350006c074090dc36500071054090102950001d04c1c010005000150d41901000500015024040007050002a024040006f500048054470500350000a0543c01000500013054190100050002e054090100650006e0740912817500015024200100050001b0e4090100050746d02437060006
  | 5, 0, 4 => 0x481ec2d010065000480747a0100350004811c2d0100650001d1182b0100750007914c090040050001d0540901078500071024001080c5000151dc040000350001d1d82d0100050004807415010755000480545306033500074054090100050002c0540900042500048054180cc5c500073054040003050003a05435010005
  | 5, 0, 5 => 0x6c1d0b4370600060004814c4301003500087054350100050001d0540901023500086024040000c50001d0248512817500084054830100050001d0a0090100050004810c0400c5c50002c2080901007500015204090100050001502404000805000481fc09010005000221f80901000500053024040007d50007c05447010005
  | 5, 0, 6 => 0x15024040008d500051054090103150001d038040000c50006005404000305000480744300c4250001514c090108c50008b1c8040000c50004814c2b0100750008a054090784e50001b054350780050001d224090100050001b03c090004250000f02404000315000480e44701003500015024001088850001d0f837000455
  | 5, 0, 7 => 0x1517810010005000150240400093500015178470004250001d0b40401892500015064040000350002203c090100050001b0d4040000c500015024560c417500091054090100050001d0244616007500048074150849050001d0248f01000500015024020100050008e0540e0100050001d0f8370004950002205409010295
  | 5, 0, 8 => 0x1526819010005000480245801c5c500048054990603350001d054830040050001d1f8460600050001d0545e0109850002c0540400030500015024040005f500068054090103150005a0540901000500048074150cc975000480244712817514c0925804000076000480549508417507415024042500360001d0a009010235
  | 5, 0, 9 => 0x150249f0100050004814c7e0600050001b05409000405000481f8180005c50006005409078005000480741508417500048074152781750001d274090100050001d2700901000500060054090104e5000150249512417500048054350105550003a0549b0100350001b074150841750006c0743e0dc0050545320c04060006
  | 5, 0, 10 => 0x480540907831500015024041582350002802404158005000220542b010005054090640400017607415060032901760001d0b4010004550004828c2b01007500048074090200750004807415060a250001b054090783150001d054a10100050001d05479084175000a0054090780050001d1b4090100650001502419010295
  | 5, 0, 11 => 0x1841511c040000360001b0540907829506c1d0541800c1760540907004158006000480742d010a9500048074150500350001526c090103150001d0b4010004950001502c09000425000a8054090106f50001b07415050035000a70741505003500022010000c00c5000152980900042500015024a50100050003a03c09010005
  | 5, 0, 12 => 0xb205419010005000480745801c305000b1074150603350001511cb001000500022054090500050004807415010af50001d054090783150004828c09160075000ae054090004250002c024040000c5000ad054090100050001b054090200050001d054092b0235000ab054090100050001b0742d010065000aa05409010005
  | 5, 0, 13 => 0x1b05404000b450001511c041bc0350001d1e42d01006508815024180001760001d0b411004005000482647e0600050001d2cc090dc0050001d10c0400c45500048074180cc0c50006c0742d0040050001502485254175000480747e0009750006c0a8090100050001503847010005058150240400c176000480742d010065
  | 5, 0, 14 => 0x1d194bb010005000150240408c5c500028024040005c5000a0054350100050002205409010235000ba194090100050001d10c041240350001511cb90100050001d2e0090dc3650001d0acb7010075000480743901003500071054090a442500022054b6010035000b5054090780050001d054210106f5000151b409078005
  | 5, 0, 15 => 0x88150240401c1760005e11c040000c50001d0a009000425000480740930c075000c20742d004005000c1054090100050004807437000c050001502c04000305000480b4100100650001b2fc090100750004805409010be5000000a8090100040001514c09010235000792f404000305000480f8bc0dc0050005105409010255
  | 5, 1, 0 => 0x1d0245801c455000cb054091582350001b074090dc3650006c07443010035000cb0a0091580050001d054ca010035000480743e0dc2950004810cc90100350001d054c80100050004807404018c75000c60540900042500048074090dc6a50001d0540e010295000150241e000c550001d3102b0100750001d0540908c425
  | 5, 1, 1 => 0xd214c0901000500048074090dc365000480244a3441750001d1e4091281750001d054d005003500022054090a44250001d0542133c17500048338090100750001b0543501029500051054090c4425000220540901036500022054090040050001d334090100050005105409010235000480740401ccc5000510a009010005
  | 5, 1, 2 => 0x15024001085f50005a054090004250008433409010005000d7054090100050006805409010235000d6054190100050b009010370000760001b05409078005000d505404000305000d405419010005000480742d0040650001b03c35010005000600a8090100050004807404000d350000a054090200050001d02458124075
  | 5, 1, 3 => 0xb024040000c50001d0540936c3150001d0540408c3050006c0740916007500048074091e81750001d3682d0100650001d2e03e0dc005000d905409010005000152645e0100050004807415050695000480542105c5c50001502444010005000b505435010005000151b435010005000481ec2d0040050001d054d8010005
  | 5, 1, 4 => 0x150d404000c55000480744b0100750001d05409010e250006005409010295000e1054090104e50001d380090106f50004805447060335000150241e1244e5000df05409010005000150249f0004250001d0f8de0dc0050001d05446050035000dd0540901000500071054090004250004814c09020075000dc05483010005
  | 5, 1, 5 => 0x150240407831507415070040600060001b0540939c1750002204c2d0100050000b024040dc005000480747e0603350001526c0901026500048054530500350001d05409010e650001b0743e0dc005000480742d004295000e505409000e4500022054040a430500048074090681750545302404000e3600051054040c4305
  | 5, 1, 6 => 0xed05409000425000ec054090100051b01d0b40401c036000153ac090100050002c03c090100050000a0540907800500022054090004250001b05435010005000480b4040185c50001d054093a817500015010000c05f5000481a0150841750005a05404000305000480743e0dc0050004807409000e95000153a009010005
  | 5, 1, 7 => 0x4807415024f550001d05409010f450008e05409010235000480740901cf3500048074093c807500073054090100050001d0a00e010005000510540907831500022054f106000500048054350784e5000710540400030500048074f0010005000480742d0184250001d05404000ef50005302404000ee500051054090103b5
  | 5, 1, 8 => 0x1d0545e010335000480742d004005000153d8090100050005a024040000c5000220540400030500060054090100050001b0742d004005000480400401c03500015024e7010315000481f847060005000b503c090100050006d03c0901000500022054c80100050001d024460dc36500015178470102950007914c09010065
  | 5, 1, 9 => 0x15024040008850001b07443010035000480742d010fc50001b0241a01000500015024950106f5000480b4100040050006005409010235000fb14c090100050001502404000fa5000150241e000315000480742105c0c50001d10c0400ca450001d054180ccf95000793e009010005000480742d000f750001d0542105c455
  | 5, 1, 10 => 0x22054090105550001d0b404124065074150604900c17600089024470100050001d054090110050001d054093fc00500028024470100050001d0b40401845500048074430500350004807415024fe50001d1183e0dc005000480749e0dc00500048074430100350004807401000c75000220540907800512053024fd010006
  | 5, 1, 11 => 0x87054090780050001304410010005000151190601000500022054094141750001d0b4110100650006c0742d010065000480744a08417500000054090783140001d3682d00400500104054090900050001d0540940c1750001520c040010250010105409078005
  | 6, 0, 0 => 0x15024040006f17180012084024040000c6000000540b024040014003581514c460100060001d0540942c040a580007415024001090a60001d0540942404001800210150240400049606c1d054040600000dc001201d2d84301003607415024180004905dc0007415024040ccf96000151e5080240400180006c8b024040000c6000d6054460100017180012015024040a5076
  | 6, 0, 1 => 0x48024470004203180007415024b001000600048074150250c0018000547914c090004260004803c0911c040018000540911c001244260006c1945302404001800054790244701029600022054090100017180005453024040006f600048074b6010030318000e81511c04000306000151e4090004217180012015025052541760001d36815010000c1800074152d804124036
  | 6, 0, 2 => 0x48208090100717180006c51054090004260005105409010000c58000546d02447010006000480741502404449800444840540400030600048024100100003180006c1d05409010336001100741502404001800120150d4040004e60001d054090004243d8001b01d05409010006000220545302404001800054090400400049600015024474380400180012015024040010d6
  | 6, 0, 3 => 0xd6074151180010980007409118040a40c600048054f1060001718001b81d054090100061201d054040600000dc00120840540400117600048208530240401d8001208b024040000c60001d0540901000459800075151f8090100060002205409010000a5800074150240e0100060006805409118040018002d415024470100060001d05514024001098001211314c09010296
  | 6, 0, 4 => 0x15024040a45c1158001211d024040000c60001b14c090100001d80005409118040011c6000131e4530240400180046c15024040004560001d054090006f1098001201d0540946800600048074090100046580006c1d054094141760011807415024040018001201d1f80901029600048074090f8370018001201514cf106000600048054b64200400d8001b01d05409050006
  | 6, 0, 5 => 0x480742d0100700d81d054790101800003700121074150240010980005499024460100060008b1e409010000318001201d054090103360001d054090106f00d80005453024040a445600048074152ec040018001201d0540939c1760004848015024040018000881d054090004260004847c15010000c180005409214950100060001b074150d404001800074150251e010006
  | 6, 0, 6 => 0x48074154a818001800074434a409010006074150242d010000c5c002281d05409078006000484a0150240400180012015025270100060004807526024004958000741502404001246001230741502404001800074090100015c0c6000480748202407109800028bf054090100060001b054090d40400180048822054090100060004805453024080018000740920c040000c6
  | 6, 0, 7 => 0x48074150d4040018000006514c090100050001d194090100003180007415024040d84560001d05479024040cd80012053024040000760006c210150240400180008815024041242960001d0540900400115800120530240401c17600048074154b40400180007409010004b00c60012b07415024040018001201d0540941417607415024041240705dc0007415024b9010006
  | 6, 0, 8 => 0x132074150240400180005453024041242960001d05409010004c58001b01d055300100060001d0552f0240400180005409010004b85c600048024040a40c17180007415454090102960006c074152d80400d8001201d0544b0100060004846c090100003180005409010490a45c600051088150240400180007415024291084560001d05446010000c180046c1502404000496
  | 6, 0, 9 => 0x4805404000031758000741516c090100060013b074150240400180007415010004e83060001d05539024040018004e015024040005c60006c054090400400180005453024040012e600137054090100017180012053024040a40c60013607465024040018001201d0240400135607415024040dc001bdc0007415010004d03060006c0540911c001098004cc1d024040000c6
  | 6, 0, 10 => 0x6c074280240400180006c15010000c05c60001d054790d40400180014015024040005c60004807415508005058001e453024040000760001d05409000425018004e01514c09010006000c20741502404001800120092544a0100060004807409010004fd8004dc1514c09010006000b80540911c040018001201d4f8040013d60001d054790250505d80007415024040013c6
  | 6, 0, 11 => 0x8a07409010000318000741502401000496000481801502404001800074150004252030600048074150100051d8005181d054090100060001b05453010000c18001401514c090100060006c074150240408d8005141d054090100060004805409010294098000281d024040000c600144074090100003180012143054090100060001502447010003158000540904410010006
  | 6, 0, 12 => 0x48054090104e1518001b01d05409010986074150242d010001bdc0007409178040000c60014b074150240400180007415024490a442600048074150b4040198001201d024040d80c6000481440f024041398001201d024010000c60001b52815010000c180007526024460dc006000481a015024001098000540911c04000a460001d05409010005258000741502404124366
  | 6, 0, 13 => 0x1b07409128040018004e01d054090004260001d0546d024040a58004dc1d054090004260004808815010000c180006c09010560000c60014d074150240400180007415530090100060001511c040003011580007415024001092e6001370244701000031800074d010c090100060001d05409438040a58001201d024291080c6000480740f024040a58004ac1d05409010496
  | 6, 0, 14 => 0x5007415024001098001201d0542100017600111074090100003180053c1d054090100060001d340090100003180012015010000c05c600015024040004917d80012015024001091c600061054090100017180006c1d0540936c0060004819815010000c180005453024040014e6000b507415024040a58001681502404000496000220540906404001800054090100043d1c6
  | 6, 0, 15 => 0x1d0540400030429800074150240400153600048075520240400180006c1d0540901006600048054470ac0400180012015264090004260001d05409010003b98001b01d025510000c6000b20547911c040018001201514c0400030600048074e0024040018001841514c090100060004807415024042a580006c1d0540010830600048074150240054180007415010000c4306
  | 6, 1, 0 => 0x74151b4090100005dc004ac1d0540901158600048054bd010000c18001b015024040a45c6000151e404000301718001201511c040006960001d0540955c005598001b11b0540901000600048075550b404001800120a30540900042600154074150240400181b074090b4040000770004807415024041ad800120bf14c090100760001502447010005218000281514c09000426
  | 6, 1, 1 => 0x4807415000420c18000001d0a00901000500146210150240400180007415010000c10f60015a074150240400180012047010000c00c60004807415024db0018001b01514c09010296000151e453010000c18001201d4983e0dc006074151b40901018001c48074150855901000700015341080240400180005447010001243060004807409128040018001201d0244a010176
  | 6, 1, 2 => 0x1d57815024040a58000e80911c040000c60001d04c1520c040018001801d054090100061201d0b4040dc0000dc0007415084cf01000600048074150240401981d1e409010370000770015d07415024040a586c074150b40400003700048498530243700180057015024040005c60001d05514010000c180006c51054040003060015b08815024040018000001d05409010235
  | 6, 1, 3 => 0x4807409010370d98001b01d054090a44260001d05479000420c1800075620540901000600053024040000715d800120153c4990600060006c07415024040d980007415010001bc3060004807409584040018000e81d054090004260006c074150240100180012009128d10100060001d0540958004001800074650242d0100060001d1e409128040018000741557c09010006
  | 6, 1, 4 => 0x48054470100700d8000881502404000306000480742d0dc180018001201d054095980060001b594150240400180007415024040a4c560001d054091181e0018004841d054040003060001d054790240401980008882054090100060001d0556402404001800120cb054560003060010408815024040018002801d054090100060002207415010000c180058c1502447010006
  | 6, 1, 5 => 0x4807415024003cd800074150250b0100060003a14415024040018001201d5a0090100060001d05409010a40a580006c1502404078006000480741559c0400180032c22054090100060004807415024f20018004ac1514c090102960001d05409070040018000002205409010295000150244755c0400180000051054090103150012b05409010291718001201502506010006
  | 6, 1, 6 => 0x6c05447010000c180007415024040016b60016a07415024040018000285302404000076000151e40911c04001800120150244716000600048074154a80400d80056c1514c09010496000480540911c1400180007415010290c04560006c074150256900180006c1d1f8090100060004821015000420c18004dc1d024040a40c60015b05409010491718001201d0242d004006
  | 6, 1, 7 => 0x15024040005c5bd8002281d054350100060001d05409414041bd800074090116e0000c60001d10c09118040018001201d05409128176000151e4090100041d80006c4803c090100060008707415024001098001ec151e4090100060016d0540911804001800120a30240400007600048074150500000d80040468054090100060004805409010005b180007415024040003b6
  | 6, 1, 8 => 0x1d0543e01000115800075710540901000606c1d0542d01018001c0007415024040a548600000058150240400140012015084040005c6000482101511c0400180007409118040000c60004805409254040a58000b01d0540901000600048074150ac040a580008815024040600060012b07415024291098000540911c040015660017007465024040018000881502404000176
  | 6, 1, 9 => 0x48074040a4300318003081d05409004006001131e45302404001800074130b4040004560001d024040013a03180007415010490a430600015024040005c115800121720540901000600048054530241e0018001981502404000456000481a015010000c180056c1d054091244260004805453084040018001201d0549b010036000480747e02404001800120150241e0005c6
  | 6, 1, 10 => 0x1d1e47e0240400180006c1d0540901029600048054040003047180005508024460100060001b14c09010000318001201d0b4040000660004807415024370d98004e01d054040003060001d05409010005cd80021c51054090100061201d054180000305dc0000015024040005f500048074091e804001800054530240400045607409010370000715dc000005a05409010005
  | 6, 1, 11 => 0x1d054090106f139800054091184701029600071054090100010980012043024040005c60001d05409010005dd80006c150240400102600048054100100000d8005d81d024040000c600048074150840010980007415024040017560004807415024005d18001201511c0000c4260006c07415024ac0018002801d054090102360005007415010000c18002801d0a009010006
  | 6, 1, 12 => 0x1d04c2d0100012580012066024040000c600015024040004917180005409010001717960001d0540900042115800120a305404000306000480545e11c0400180019815024040004960016307415024040a58001201d0f8040000c60001514c09118001098005e01d05409010006000b1054530240400180006c51054090780060001d0543e010001258000244701000030456
  | 6, 1, 13 => 0x15024470100015d8000004807415084175000c4054090100017180044415010000c05c60005007526024370018000540920c470100060001d0540955c040a58004dc1d024040017c60001d18415010000c18001201d054090102960004807415024045ed80012039024470100060004814c090100003180005453024040004960001514c09010005e5800074150117a000306
  | 6, 1, 14 => 0x1d02463010000318001201d054090502960000911c040004903180032c150245600045600048074430240010980000071054090100050004807409011805fd8001201d0240401d7e6000c4054530240400180006ce50540901000600079024040000c171800074150257d0100060001d054830100000d8001216d054090004260004807409068040018001201502404001026
  | 6, 1, 15 => 0x6c07415010290c18001201d05409011826000151940911c040018006041d024040000c600048074430240400d800074820240401c4560001d0540900049109800074151e409010296000d65b4151180400180007415024001097960001502447010004b184805447010370000370007914c090100003180022c09118040000c60001d054fb02404001800144151e4090104e6
  | 6, 2, 0 => 0x1d05409118040cd8001201d054096180060018505409010001258003581d118040000c600048075260dc000c180007415024040a5566001330540911c040018002d41d05409010006001361e4530240400180007415610090100060001d0546d024040018001201d054090040660001d054f10600011580058c1502404000c56001830741502404001800074150250e010006
  | 6, 2, 1 => 0x1b0540939c0400180012015024040018e60001d0545e11c040018000752619409010006000cb0540915800125848074150b42101000700048074090ac0401d80005409010001718d60001d1e409000420318000747903c090100060001d054090100063180062c1d0540901000600048074156280462580012188054090118760001d31015024001098004441d05400108306
  | 6, 2, 2 => 0x6c05409010001718006541514c09010006000480743e01037001800228150244701000600048075940240400180007415024520100060006c198150240400184807415024fd01000700048074150240464d800121920540901000600191074150240400180012084054090102960006c074150f8040018001b0220540901000600048640090100003180007415024040018f6
  | 6, 2, 3 => 0x8707415010000c180005409044040005c60018b07415024580018001201d05598010006000481ec1502401001800074153c418000496000480540911c2910980065c1d054090100060006c054530240400180014c0911804000076000150245e11c040018001b01d04c2d010006000480540911c040d9800120150244700400600196054530240400180005409000421710f6
  | 6, 2, 4 => 0x22054090100010980007482310090100760006e054530240400184805453010180000370015d07415024040018004ac1d054040a430600068054090100011580005453024110100060006e054090100017180007415178040000360001d04c2d044040018000741502404000e360001d054093a80400180012015664090102960004805409040040a58001206805409078006
  | 6, 2, 5 => 0x1d0540967c040018001e453024040dc006000480540901000679800074da054090100660019d074150240400180005409010004704560004805409010331718001205105409010556000a0054090105600180056c1d054041243060006c02447010000318006701d054090100060006c0540911d510018000755e05409010006000480759b0b4040018000759a05404000306
  | 6, 2, 6 => 0x4868815010000c18000002205409010005000151e4090100017580028c15024040004560006805409010001258004ac15024040005c60004805409414171718006841514c090100060001514c09010004918000741502404000c560006e07415024001098006801d05409010006000001201d0541400d40007415024110004260001502419010001258001b01d05409000426
  | 6, 2, 7 => 0x15024040005c4c58004dc1d024040000c60001514c46010000c18000741519409010296001a407415024040018001b0cb05409158006000da0540911c040018001201d0541e0003060001d054090112c0a580006c1d0542b01000600048074090dc000d98004ac1514c0901000600048054530250505d800120150d4040005c60001d055a3024040018001201502456000556
  | 6, 2, 8 => 0x6c074153c4180018006a01d1b40901000600048074150f83700180006c1d010000c00c60005007409010000318001201502c090100060001d05409011a700180007415025a600042600048024040000c4718001211b054090102960001502404000494718003687b054090100060004807409694370018004e01d024040000c60001d05404000301158001201d054090cc426
  | 6, 2, 9 => 0x4828c09010000318006a81d054090100060000a07415024040a580005815024040000360001502485010001718001201d0542b010006000a30540901000125800000480742d0100650012b07415024001098002801d054092b00060001d0244612804001800120cb0540907800600048074156a41800180012099024040000c600048074150600305d8001201d0543c010006
  | 6, 2, 10 => 0x1af074150241e0018001201d010000c00c600048074156b80400180007415010001243060014b054530240400180007415010000c17960004807415024010a58002281d054090102960004807415060006b58001201d10c04000306000512281502404139800089ac054090100060001514c092140400180006c51054350100060001d054096ac040018001201d05435000426
  | 6, 2, 11 => 0x840540400030115800074152d80400ca460011107415024040a58000741502404001b760001d054d0024040a58000747902404001b660006c6d415024040018006d01d054090100060001d05409010006cd8001205302404001b260001d055b102400109800054790249501000600048074153c4180cd80006c1502404158296001b007409010000318001201d0542b160006
  | 6, 2, 12 => 0x1b07415024140018001b86805409010006001bb074150240400184814c0901037000077000486e853024040a5800121b905409010006000150244611c0400180007479010000c00c60001d0540901000391800120b2054470004260006c07415025510a58000e81d024040000c60002204c15024040018001b0680540901000600048074156e0180018000741502485000426
  | 6, 2, 13 => 0x1d36815024040a580012084010000c00c6074150257d0100000dc000540911c001094860006c28c15024040018001201514c090100660008405404000490c18001201d04c2d0100660004805409010061718006f01d0540400030600048054001083017180018015024040006f60004814c091280400180005404000301710f60006c05409010004718000741502c09010006
  | 6, 2, 14 => 0x480742d010010018002d4150240415800600048054470f80400180012068054094141760006c07415010000c180006c8405409010006000151b409010560018002e11b05409010006000a0054090100017181b0741502418000177001370747902404001800074156f40901000600048074150241400186c074150240401c0370003a0540911c040a58002c81d05483010006
  | 6, 2, 15 => 0x1d054090780011580006c15024470004260001502447010000c580007415024040015660004804c470b40400180007415044040003060004805499024040cd80007415084040004560001b074152d80400d800054470100000c45600048074156fc040018000747e02446010006074151b4090100000dc000881502404000076000a0054530240400180007415025be010006
  | 6, 3, 0 => 0x48210150240400180006c1d05409010236001c1074150240400180008815024040900060001b0742802404001800074150250e000176000150244701000429800074151e40916000600048554530240400180032c1d0540e0100060006c2a01502404001800074151e4090500060004804c7b0b40400180005409700470100060006e07415010000c18001201d05409018426
  | 6, 3, 1 => 0x1b075c3024040018001201502400109076000480543e2f004001800074150241e000496000481ec1502400109800121c214c0901000600048074210100003180007443024040004560001d0540400030491800120470100000c0c60001d054210100012580012015024470004260001511c040004900d8001201d054b6010036000a00741502400109800074b805409010366
  | 6, 3, 2 => 0xa032c1502456001800074151e4b60100360001d05409010007158001201d0540901023606c150244701037001c0007415710090100060006c21015010000c18001207e024040005c6000b24e01511c0400180014c09118040000c60004807428024040018001201d054b60500360008405479024040018004ac1d054040003060004807415414170c18003841d05409010006
  | 6, 3, 3 => 0x8b05479024040018000540901056000c56001ca07415024040a58007241d0540901000600048074150240426180007415024040a53a6000151e4090400400180006c510540901031600048075c802404001800054091180400102606c1d054090100705dc00280510540901000600048074150100030180000048074090dc3650001d71c15024040018000741502404001c66
  | 6, 3, 4 => 0x14607415010000c180007415024291094860000006c150241e00140005477024470100060001b05453024040a58007341d054090100060001d184150243700180007443024040004960004850c15010000c18007301d0540901029600048075c3024040018000741572c090100060004832c150d4040018001201d05409010a26000482080911c0401d80006c15024040a45c6
  | 6, 3, 5 => 0x1514c090004211580007415194090100061401d024040dc0001dc0012051054090103160001545409010001718007481d0540901000600015024001085c1158000545302404001776074150240400ca405dc0006d4a054090102960004807415025d105d8000741502404001d06000480747e024001098000741521404000306000480741573c0400d8000741502404001ce6
  | 6, 3, 6 => 0x6c054470100000d800074c4024040000c60011107404000300318001201514c0901029600048075d60240401d80006c1d054090a44260001d05409010310a58001210810c0901000600048074130b4040a580012015024040a45c60001b07415024010018001201502404001d560004819815024040a580075015024460100060006c075d3024040018001202205409010296
  | 6, 3, 7 => 0x150250e01000171800074150240476c0060001d055150240010980005409000491085c6000151e40901029171800075da05409010006000220540943804001800074150240412455600144074150240400180008815024001244260001d05409010294298001b01d0540907800600048764150240400180007415025d8010006001d707415024040018001b01d05421010006
  | 6, 3, 8 => 0x1d05514024040a58001201d05409000f760001b14415024040a58002d415024040005c6001370540911c040018001201d054090a44260014621015010000c18000546d024040005c60004814c09000420318001200f14c090100060001d054090102943d80012051054091384260001502447010004b98001201d054090040060004802447010290318001201d05409011dc6
  | 6, 3, 9 => 0x1d054090106f0a5800074151e4090040060004814c090100077d80000071054090004250001b394150240010980012015024040005f6001110741502404001800528151b4090100060006c07443024040018001205a054090100060004807415010060c18003581d054460102960001d0540901000779800120e505409001dd600048054092540005d8001204332409010006
  | 6, 3, 10 => 0x1b05409010001518004841d054090102960001514c09148040018002801d054040003060001d054d0024140018001201578809000426000480741502400785800120cb05409158296000486e85302404001800074150250e0004260002207415024040a58001201d055050841760001d054790242910980044c22054090100060005107415024040c5800121e005409010006
  | 6, 3, 11 => 0x48074090103303180012015010000c1076000481ec15010000c18001201d054f10602960001d05435010001158001841502447010006000487941502404001800075e4024040000c6000b50741502400109800074150250505c45600048074150d41e001800074153c515060006000480742d0100078d800074151b40900042607415010180004900dc003581d05483010006
  | 6, 3, 12 => 0x4844c53010000c18000540901000170c560004807415024043f18000741502505124176001112101502404001800075e905409010006000b51441502404001800120157a009010006000510546d0240400180007415025030100060001d054090100079d800074151182b010006000482647e0240400180005409011e60004960001d05485084040018001b015024001085c6
  | 6, 3, 13 => 0x1ee07415024040018001201d02404001ed6000481a015024040a58005281502404000c561201d0540956404001c001201d20809011ec60001502404000a41718007ac1d0540901000600048074090105801d80007415024040005f60004807435010000318000741502404001ea6000b205447010001158000745a054090100060001d05435010001258002e01514c09010006
  | 6, 3, 14 => 0x6c150d4040014002c81511c040004960001b07415010290c18001401d05409010296000480744a084040018000741502400108c560015b07415024040c586c07415010180000370013807415024040a58004d822054090100060013714c0901000031800074150f8de010006000001201d0f8370014001201d7bc0901000600015010000c05c115800120dc05447010006
  | 6, 3, 15 => 0x48144150104e0c18001c41d054090100060004807415010007c5800074150240400134600048010000c00c171800074154540400030600022054094140400180005404000490c05c60001d0540010830115800120a3054090102960002205404000490c1800074150240029042600048054530ac0400180005409010005205c60001d055f0024040018000002205409000425
  | 6, 4, 0 => 0x15b07415024041bd80a05453024040600070001d05409000425218000741502404001f56000480540925400109800074157d0090102960006c074150d40400180006c1d04c2d010006001f307415024001098001b01d05409414176001ca07415024040018001441502404000c560004807415010290c180006c22054090100060004807415025f20018000741502404018456
  | 6, 4, 1 => 0x2205409010001398001201d04c2d01000600015024040010711580007415024041240660007b05409010001158001201d0540900040600048075f9024007e1800074154380400030600048074001083003180012068054091580060001d05400124420c18001201511c04001f760016305409010001718001201d054091600760004807409010007d98001b81d05409414176
  | 6, 4, 2 => 0x48054090500017180007415024040010a600022054090b4040018000741502400108e460004807415025fe0018000741502404125fd60001d054b61180400d8001b0b205447010006001fc07415024040018001b060054090100060004805409010007ed80006c1d054090004260001d05409010000c58000741502404001fa600015025570100017180007415024040c4176
  | 6, 4, 3 => 0x4880c15024040018001201d0540900042600015024040004941d80021c1d054090102960007b05409010001258002808e054090100060020207415024040a58001201d10c040000360001d05409010008058001b015010000c05c60001d04c790b4040018000741511a00010006000151e4090100017180058c1d054090004260004821015010290c18001201d05409011ff6
  | 6, 4, 4 => 0x1b054091580005d8000881d054090100060001d0547902400109800074150240010a0560001d054094148505d80007415024040006f6120150242d25404001c0006c1d054f1060006000c40540911c04001800074da054090040060020405453024040018000741502557000426000480240400107031800074154500901000600015024040005c55980006c5105409010006
  | 6, 4, 5 => 0x480741502607001800000220540400030500048144150241e1398001201d054210102960011b054091180400180006c150240400206600048074153c4180018001201511c0400c2960004804c2d0400400180007415010000c0c560001d05409000425598001b01d054090100660001d2e015010000c180000060054090100050004807415025a505d8001b01d05400108306
  | 6, 4, 6 => 0x4805495010000c18001201d04c04000c760004805409040001098001b015024040010760001d0560a0240400180007415024040020960006c1ec15024040018001201502404002086000480741502408001800000480742d0040050001b1a0150240400180007415024040a44560004821015024001098001441502404138456000cb05479024560018001201d05409078296
  | 6, 4, 7 => 0x48074150260e8358004041d054090100060001b07415010000c180005409760040005c600050074150240400180012015024040020c606c1d054090100700dc0006e0b05409010006000480540911c040cd800074150240412429600015194090100017180007415024040a5796000481a0150240400180014415024041244e600015024040012c1718000741501000520306
  | 6, 4, 8 => 0x4807415010000c180012015024291085c60001d05409010005398001201d04c2d004006000b5074090100003180005409010291710f60004805409004001718000746d024040000c60016307415010000c181d05514024040000770008a0540901000171800074151940900042600048074150f8040d980007415024004b042600048074150261083d80007479024040a40c6
  | 6, 4, 9 => 0x1b120150241e0018001b01d054090102960001502404001026358001201d054580003060004807415026150018002281d054090004260006c14415024041398001201d054140003060021407415024040c580008926054090100060004884c09010000318008481d054090106f60006c0540954400171800120a3054091600060021107415024040018000741555c04000306
  | 6, 4, 10 => 0x1d1b4090103700180006c1526c090100060001d4987902437001800074133682d010006000da05409010001718006bc1d0540901000600071054090004252180007415026170100060001d05409010008598005701d054090100060001d05404000305598001b81d054090102960001d05409044040a580006c1502456000426000001201d10c0400d4000540901056000316
  | 6, 4, 11 => 0x1b074150241e00180008815024041580060001d36815024001098000740400030030456000481ec150240401980007409010002900c60012b07415024040a58008681d054090004260001d05409010008658004101d0540901000600022054090100017d80048c1d054090102960001d1d8150240400180005409254040004560004805409078001398001201d05409012186
  | 6, 4, 12 => 0x1d054090100087980006c15024040a58760001d05409010008758001201d054090780060001d01000124300318001b01d054098700060006605409118040018001201d0540930c00600048054091580086d800121a2054090100060001d05409214040a581b0741502437060007000480740f0d40400181b054090b4041580070001502495010001258001207105409000426
  | 6, 4, 13 => 0x1d054090100624980005409010000c45c6000cb074150240408d800120130b4040005c60002205409010000c58001c41d05409000426000481f80911c0400180005409000425205c60001d05409050001158008901d054090100060001d0540988c04001800074150d6220100060001d05409010008858008801d054090100060001d054090100009580007415024040021f6
  | 6, 4, 14 => 0x4808815024001098002801d054090102960004807415024048a98001201d0540905e2960022807415024005218001b01d010000c00c600048074150250524180007415024040022760001b52815024001098001201d8980901007600015024040005c42980021015024040004560001d054090500012580007415024040022560006c054092540400180006c15024001085c6
  | 6, 4, 15 => 0x481ec15024040a580007415024040022b60001d05409000311098001201d04c2d00042600048054090004217180007415024040002360001d05409544005598000540904004000456
  | 7, 0, 0 => 0x1b01d0540901000600048074158b0090100070001b1201514c090100070001d04c15024040004970001b0741502404000317000006541d05409010006000480741575809010007000480741502404001df70001d054091182d0100070001b12015024040005c7000480545302505010007000480741502404001fd7001361201d054090004270004805409414040005c70001d05409118040004e7002281201d05409000427
  | 7, 0, 1 => 0x1d054090100001c4570004805409010370005c7000480540911c04000457000001b81d05409010006000482c815024040005c7000480741501018000037000001208b024040000c60004807415024048b8007000000741502411010006000484991b0540901000700048075ba05409010007000480540911c04060007000480540911c04000177000480741502400109487000488b41d054090100070004807413024040000c7
  | 7, 0, 2 => 0x48056330244701000700048054090b4040005c70004807415024048c8007000480549b024470100070004807526054090103670004807415024040010a700048074150115100030700048074158c409010007000001201d054090103360015b1201d05409010297002301201d054090100070001b1201d05409000427000480741502404000317000488bc1d05409010007000480741502505000427000482c81514c09010007
  | 7, 0, 3 => 0x480748205409010297000001201d0543501000600000120530240400007600048074090100001c0c70001d0540901000124077000480547914c09010007000004ac1d054090100060004844c1d05404000307000001201d0540941417600048074150243700042700048054530242d010007000480540911c04000497000482c81d054090004270004807409010000323470004805479024040005c7000000741502404001246
  | 7, 0, 4 => 0x480881d0540901000700048074151e4090004270001d0540911c0400045700048074150242d00042700048074158d4090100070001d054b6024040004570004807415024040006f70013707415024040000c70004832c1d054090102970001b07415024040002970006c07413054090100070004807415024001384270004807415024040a43070004807415450090100070000007415118040003060001b1205105409010007
  | 7, 0, 5 => 0x48074b610c0901000700048074150240406029700048074130242d010007000480741502404001b6700048074150240400029700048074150240405c2970004807415024040500070004814415024040004e700048074150243e01000700000120b2054470100061201d054090b505010008000480741502404002367000480741566c09010007001211201d054090100070000007415024850100060004807415024040020f7
  | 7, 0, 6 => 0x488e81d05409010007000480740911c040000c70001d0547914c0901000700048074b6024040000c7000001201514c040003060004807415010000c00c70001d0540911c04000497000488e415024470100070004807415024040a44570001d054b6024040004970001d05479024040005c7000a01b01d054090100070000012015010000c05c60013307415024460100070004807415024048e0007000480741502404002377
  | 7, 0, 7 => 0x1201d054090100660000006c1502447010006000480741502404124297000b24e01d05409010007000480540911c04000427000488ec1d05409010007000d60741502446010007000001201d0540010830600048054b64200901000700048074090100000c0c7000001201d0244a010006001361201d054040003070001d05479024040002970001b1441d054090100070006c07415024040000770006c1201502447010007
  | 7, 0, 8 => 0x48074150245600017700051074151e4090100070011307415024040004570001d05409438040004970001d0549a02404000497000002801d054090100060001d49815024460100070001b1201d05404000307000501201d05409010007000480763c054090100070005007415024040dc007000480741541404000307001371201d0540901000700048074090b404000077000481441d054090100070004807409010000317c7
  | 7, 0, 9 => 0xd61201514c090100070004807415025d1010007000480741502404002067000480763d05409010007000d612015024040005c7000480741501037000307000001201502404001076000001207b05409010006000482c81d054040003070004807415024040a55870006c07415024470100070006c074152d8090100070000012015024470100060000a1201514c0901000700048074153c4090600070004807415024040020d7
  | 7, 0, 10 => 0x484981514c090100070000007409118040000c60004807413054090100670006c1201d0540901029700048074151e4040003070001d184151e4090100070004849815024040005c700048074150b4040003070003a1201d0540901000700048074150240400090700048075260543e010007001130741502404000497000481a01d054090100070001b56c1d05409010007000480741501000138307000000547902447010006
  | 7, 0, 11 => 0x6c1d054090102960004804c15024470100070004807415024040a44270001b07415024040003070004807415024040040070000005453024040004560001d05409010000304570001d05409118041580070015b1201d054090100070001d054f1024460100070001b07482054090100070004807415024040023e7000000540901000170456001a806c1d05409010007000001201d1f8090100060004807415024040011c7
  | 7, 0, 12 => 0x5409010001245c60000007415024001084560004807482054090100070006c0741502404544007000871201d05409010007000000881502404000496001a81201d054090100070015b074151e4090100070001d900151e4090100070004807415024040023f700048074150b4040600070004804c7b054090100070001b32c1d054090100070013607415024040004570004807526054090004270004882c1d05409010007
  | 7, 0, 13 => 0x4807482054091600070013607415024040004970004832c1d054090100070006c44c1d054090100070001d05409414040004570001b0741502404060007000001201d054090102960001b07415024040001770000012053024040000c60000012051054090104e60000005453024040004960001d05409010001240c70004807415024040003070004807415414210100070012b1201d05409010297000000741545409010006
  | 7, 0, 14 => 0x48074150240400017700048074159080901000700000074150250e010006000cb074151e4090100070001b07415024042b0007000480540911c0400007700000074150240012442600000074151e4090102960004807415010000c24170001d0547902404000307000486201d0540901029700048054533c4090100070001b0741502404000457001361201d024040000c70000012015024040010260001d208151e409010007
  | 7, 0, 15 => 0x1d05479024040600070001d05479024040001770001d05409010001384570004821015024040003070001b0741502404000497000480740990c040000c70004807415024560004270004807415025420100070004805453024460100070001d0540941404000497000482101d05404000307000002d41d054090100060001d054090103700045700000074151b409010006000512281d05409010007000480741502404060007
  | 7, 1, 0 => 0x4807415026450100070004807415024040a5897001361b01d054090100070004807415024040017970004807409010370000c700048074158cc09010007000480741526c090100070004807413054090102970001d0540901037000497000001b01514c090100060006c07415024040000c70004807415024040014170001d054090b404000457000001b015024040005c60004807644054090100070004807415024042b0007
  | 7, 1, 1 => 0x480741502421010007000000741502404000c56000480540911c040000370001d05453024460100070004807479024040000c7001111201d054040003070001d054090b404000497002471b01d05409010007000001b01d05409000426000480741511c0400003700048074152d804000037000480753e024040000c7002461201d054090100070001d05409010001244e700048054b602447010007000480741562809010297
  | 7, 1, 2 => 0x4807649054090100070004807415024040a5877000480741502404001e370000007415010000c0456000004dc1d024040000c600048074150240401c2970001d0540901000109487000000741502404000a460001b1b01d05409010007000480741502404001f771201d054090b4041580080004807415024040024870000000022054090100050004805409010001710f70004807526054040003070006c0741502505010007
  | 7, 1, 3 => 0x480540911c04544007000001201d010000c00c6002121201d054090100070000007415010001243060004805409010000a45c70006e1201d054090100070006c07415024040004e71201d05409010180000780000007415024040014861201d054090100001c1780000012015024950100060006c1201d05409010007000001201d0542b0100060001b07415024040004270004807639054090100070006c07415024040dc007
  | 7, 1, 4 => 0x4807409011800000c7000000540911847010006000480741514c090004270021406c1d054090100070004807415024470102970006c07415024040015670004807415024001085c700048074150105600030700048074153c4040003070000006c1d054090100060001d054090b411010007000480741502404000427000480741502404001ec70006c074151e4090100070004805453024040002970006c074150242d010007
  | 7, 1, 5 => 0x481441514c0901000700048074153c404060007002141201d054090100070004814415024040005c7000000741502557010006000001201d054090100060004832c15024041580070004807415025a501000700048074150240010a3770012b1201d054090100070001d05479024040004270004807415024000a4427000480754a054090004270001d05409414850100070000058c1d05409010006000480741502404000367
  | 7, 1, 6 => 0x480741502418000177000480540901000172067000481441d0540900042700048075ac054090100070001b0741305409010007000480540911c040000c70024a1201d054090100070000007415024040015661201d0540901018000038000d61216d054090100070001d4981502404000457000001b01d0540400030600000074151e4090100060004807415024040021b7000001201d05409050006000486201d05409010007
  | 7, 1, 7 => 0x4807482054090100770004805409010001711c7000480764b054090100070001d05409118040003070004844c1d054090102970004807415024350100070000012015024100100060001d20815024460100070004807413054090100070000012015024470004260006c074151940901000700048074150240010a0d70001d4981502404000497000001201d054b6010036000480741502404544297000001208405409010006
  | 7, 1, 8 => 0x1d054090100000ca470001d05409118040600070004807415010000c05c7000480540911c040dc007000a01201d05409010007000482c815024470100070004807415026100102970001d92c151e4090100070001d05409010560004570015b1201514c090100070001b07415024040000770001d04c151e4090100070015b12015024040005c70004805409010001723e7000480741502404001897000a006c1d05409010007
  | 7, 1, 9 => 0x4832c1514c09010007000001201514c090102960004832c15024040005c70006c07526054090100070001d05409010560004970000012015024040a45c6000001211b054090100060004807415010000a4307000480754a054040003070004805409010000c05c70015b1201d0540900042700000074151940901000600048074150240400007700048074150240401c1770000007415024040012c60004820815024040005c7
  | 7, 1, 10 => 0x4441d05409010006000481441d054040003070000007415340090100060004805409010001704570000006c15024041580060004832c1d05409000427000001201d054090a442600048054090100005c5c7000001201d05409004006000480741502400108307000002281d05409010006000480748205409000427001361201d05409010297000000281d054090100060001d054790240400007700048074150264c010007
  | 7, 1, 11 => 0x1b074151b40901000700000074da05409010006000480741502404838007000485941d054090100070024d1201d054090100070004805409010001245c700048074156a4090100070004807415024001084570006c07415024041580070004832c510540901000700048074150240005c4270004807415908090004270001b1201d054090102970001d05409010001150a7000001b01d05409544006000480741502505010297
  | 7, 1, 12 => 0x48074156e00901000700048074150250e01000700048074150265001000700048074150240012442700048074151e40901029700048074150242d0102970004807415024040024f70001d05409010001704570001b0741502404544007000489381d054090100070004807413054090040070004807415024041382970001d0547902404000037000480741502404078007000000e81502447010006000480741502404001ad7
  | 7, 1, 13 => 0xd612015024470100070001d04cda054090100070001d0540901000124297000481a015024040001770004807453024040000c70004844c1d054090100070006c12015024040005c70001d05409010001245c70002207415024040004970015b1201d05404000307000480741594809010007000482d41d054090100070001d05409010000a44570001b44c1d0540901000700048074151b4090100070001d0540901000116517
  | 7, 1, 14 => 0x6c1201d054090004270004807415024040025470004807415026100100070000006c15024040005c60004832c1d054040003070004805409010001085c7000001201d054040a430600113074151e4090100070005107415024040004570004807653054090100070000007415024040013a6000480741502404000977000480741502400109dd7000480741502404002297000481441d054090780070001b0741502404000c57
  | 7, 1, 15 => 0x6c1d05409000426000000741502404000316000001201d04c2d0100060000012015024040005c600051074150240400049700000120660540901000600048074150100005c307000480741510c090100070000012022054090100060006c07415024040006f7000480540941495010007000483941d054090100070001b4d81d05409010007000480741502404000c570000006d4a05409010006000000741502400109486
  | 7, 2, 0 => 0x7415450090100060000006c5105409010006002471201d05409010007000001201d054090004260000007415024040010f60004807415024e70100070000005479024040005c60001d054b6340090100070006c07415024040002970001b0741502505010007001361201d054090100070006c0754a054090100070000007415024040010a6002281201d054090100070004807415010000c04570006c07415024040005c7
  | 7, 2, 1 => 0x1d05479025050100070006c1441d054090100070012b07415024040002970004804c15024040005c7000004841d0540901000600000120cb05409158006000000881d054090100060001b1201d0540901000700000074151e4090004260000007415024040006f60004807415025050100070004807415025050101770015b0741502404000457000003581d05446010006000480741501000124307000489541d05409010007
  | 7, 2, 2 => 0x1d054090100005c4570004807482024040000c70006c1201d0540400030700048074150242d010007000489581d05409010007000480741305409000427000b2074151e40901000700048074154f809010007000cb07415024040004570000007415024040a44560015b07415024040004970004807415010000c1f770001b074151e409010007000001201d054f10600060001b074150242d010007000480752605409010297
  | 7, 2, 3 => 0x48074150240001c4270001d05409010001241770006c56c1d054090100070004895c1d054090100070004807415010000c11770004807415024041582970000006c1d05404000306000001401d054090100060004807415010001083070001d054f145409010007000cb0741502404000497000481441d0543501000700000074150240412429600048074150240400156700048054090100001c5c7000001206805409010006
  | 7, 2, 4 => 0x480741596409010007000480741502404000c77000480741502404960007000480741519409010007000482101d054090100070001d05409010001164870006c32c1d05409010007000001b01d0540901029600048074150240400055700048074150240400241700048054532d80901000700048054090b410010007000001201d0540400030600048074150240401c0370001d054090100011579700000120a305409010006
  | 7, 2, 5 => 0x4807415024040a60f70004807415025050001770006c074150240400049700048074150265a0100070004805409011510005c70001d05409010001084571201d0540911c040dc0080000056c1d054090104960001b12015024041580070001b075260540901000700048074150260e000427000004ac1d054090102960000021c1d054090100060006e07415024040001770006c07415024040004570006c0741502404000177
  | 7, 2, 6 => 0x483941d05409000427002121b01d054090100070004805453024040000c70006c0748e05409010007000481441d054090102970000007415024040004960004807415024370600070004807415025510004270001d0540901000124427000480754a05409010297000000741502404000456000001201d054090780060004807415024040025b70004807415024040a45c7000480752605409010007000d6074151e409010007
  | 7, 2, 7 => 0x489701d054090100070004807415024040005470004807415024040000670000012015024001085c60006c07415024040004270000005409010001710f6000a032c1d054090100070004807415024048700070001d04c1502404000457
  | 8, 0, 0 => 0x1201d0540901000125c4807415024040004571201d0540901018001c480741502404000177120cb0741502404001c001201d054090102961201d05409010000c1c48074820540901000756c480741502404001c001201502447010006120510741502404001c4807415024040002971201d5281502404001c480741514c090100071201d0540901000171c001b01d05409010006
  | 8, 0, 1 => 0x1201d054090b404001c4807415024040004e706c480741502404001c4807415025050100070004807415024001099361201d0540901000700048054090100017184844c1d054090100071201d0540901151001c4807415024040000771201d04c1502404001c00074151e40901000600048074150240400180006c1d054090100061201d0540901000109c6c1201d05409010007
  | 8, 0, 2 => 0x1201d0540901056001c0007415024040004960001d054090100011584807526054090100070004807415010000c1848074151e409010007
  | 9, 0, 0 => 0x1201d05409010006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x300300601d000000000000000000000000000000000000000000000000000000330360661d4000000000000000000000000000000000000000000000000000033003060000000000000000000000000000000000000000000000000000000000ccf49999e2b00000000000000000000000000000000000000000000000000000030060061c4000000000000000000000000000000000000000000000000000030000060000000000000000000000000000000000000000000000000000000000cc3481986280000000000000000000000000000000000000000000000000000033c378679d7
  | 0, 1 => 0x3f00307e01d0000000000000000000000000000000000000000000000000000030f38e61e608000000000000000000000000000000000000000000000000000030f00e61e00c000000000000000000000000000000000000000000000000000000fc0f81f80f00000000000000000000000000000000000000000000000000003f00307e000000000000000000000000000000000000000000000000000000003ffffffe0000000000000000000000000000000000000000000000000000000030f38e61e7cc00000000000000000000000000000000000000000000000000000c0c01981803
  | 0, 2 => 0xc0180180300000000000000000000000000000000000000000000000000003ffc067ff80000000000000000000000000000000000000000000000000000003f03f07e07f0000000000000000000000000000000000000000000000000000000cf09819e0b00000000000000000000000000000000000000000000000000003ff3fe7fe7fc000000000000000000000000000000000000000000000000000030f00661e00400000000000000000000000000000000000000000000000000003003800000000000000000000000000000000000000000000000000000000000300000600000
  | 0, 3 => 0x3f03f07e000000000000000000000000000000000000000000000000000000000ccc0199980300000000000000000000000000000000000000000000000000003ffc007ff800000000000000000000000000000000000000000000000000000030038060000000000000000000000000000000000000000000000000000000003ffffffff80000000000000000000000000000000000000000000000000000000f00301e01d0000000000000000000000000000000000000000000000000000030f00661e000000000000000000000000000000000000000000000000000000000c308018608
  | 0, 4 => 0xcc018198030000000000000000000000000000000000000000000000000000033c3780600000000000000000000000000000000000000000000000000000003cc3c87987ff00000000000000000000000000000000000000000000000000000ccc019998000000000000000000000000000000000000000000000000000000033c3786780300000000000000000000000000000000000000000000000000003ffc37fff800000000000000000000000000000000000000000000000000000000f30e01e7cc000000000000000000000000000000000000000000000000000030f00661e000
  | 0, 5 => 0xf30e01e60800000000000000000000000000000000000000000000000000003ffc367ff80000000000000000000000000000000000000000000000000000003003806007c000000000000000000000000000000000000000000000000000003ffc307ff80000000000000000000000000000000000000000000000000000003033866067c400000000000000000000000000000000000000000000000000003f00307e000000000000000000000000000000000000000000000000000000003cc3c879862800000000000000000000000000000000000000000000000000003f03f07e0620
  | 0, 6 => 0xc03401806200000000000000000000000000000000000000000000000000000030c318619d3000000000000000000000000000000000000000000000000000030f00661e1c400000000000000000000000000000000000000000000000000003ffc07fff8000000000000000000000000000000000000000000000000000000003c078079c700000000000000000000000000000000000000000000000000003f3c37fe18030000000000000000000000000000000000000000000000000000033c3786780000000000000000000000000000000000000000000000000000000f0c719e1833
  | 0, 7 => 0xf0ff99e1fff000000000000000000000000000000000000000000000000000030c3886187c8000000000000000000000000000000000000000000000000000030f00061e00000000000000000000000000000000000000000000000000000003030066061c40000000000000000000000000000000000000000000000000000033c3006780000000000000000000000000000000000000000000000000000003fffffe1e00000000000000000000000000000000000000000000000000000003300306601d000000000000000000000000000000000000000000000000000003c03c0780620
  | 0, 8 => 0x30f00061e000000000000000000000000000000000000000000000000000000030f38e00000000000000000000000000000000000000000000000000000000000000007fffff00000000000000000000000000000000000000000000000000000ffc379ff80000000000000000000000000000000000000000000000000000003303b06607d000000000000000000000000000000000000000000000000000003330b66661d40000000000000000000000000000000000000000000000000000003c0780780300000000000000000000000000000000000000000000000000003333fe6667fc
  | 0, 9 => 0xc3080186080000000000000000000000000000000000000000000000000000033c0006780000000000000000000000000000000000000000000000000000003ffc31fff800000000000000000000000000000000000000000000000000000030fc8fe1f80f00000000000000000000000000000000000000000000000000003003806007c000000000000000000000000000000000000000000000000000000f03701e07f00000000000000000000000000000000000000000000000000000033c3780000000000000000000000000000000000000000000000000000000003fffff800000
  | 0, 10 => 0x3003000000000000000000000000000000000000000000000000000000000000ccc001998000000000000000000000000000000000000000000000000000000033c0186780300000000000000000000000000000000000000000000000000000003c800062800000000000000000000000000000000000000000000000000003f00007e0000000000000000000000000000000000000000000000000000000030f38e60000000000000000000000000000000000000000000000000000000003ffc37fff9d700000000000000000000000000000000000000000000000000003fffff980620
  | 0, 11 => 0x3c80007ff000000000000000000000000000000000000000000000000000030f38e01860800000000000000000000000000000000000000000000000000000f0fff9e1fff00000000000000000000000000000000000000000000000000000003ff8007ff00000000000000000000000000000000000000000000000000003f03f01e003000000000000000000000000000000000000000000000000000003f3c37fe0000000000000000000000000000000000000000000000000000000030300660000000000000000000000000000000000000000000000000000000000c0f41981e23
  | 0, 12 => 0x30f38e61e00000000000000000000000000000000000000000000000000000003ffc007e000000000000000000000000000000000000000000000000000000003f03f018062000000000000000000000000000000000000000000000000000000cccb61999d4000000000000000000000000000000000000000000000000000030f38e01e00c000000000000000000000000000000000000000000000000000003c33807861800000000000000000000000000000000000000000000000000003fcff9999e2b00000000000000000000000000000000000000000000000000003ffc37fff803
  | 0, 13 => 0x33c3780180300000000000000000000000000000000000000000000000000003fffff80180300000000000000000000000000000000000000000000000000003f03f07e000000000000000000000000000000000000000000000000000000003fffff999e2b0000000000000000000000000000000000000000000000000000000c018019c300000000000000000000000000000000000000000000000000000300300601d000000000000000000000000000000000000000000000000000003fcff9ff9e3b00000000000000000000000000000000000000000000000000003ffc01fff803
  | 0, 14 => 0x33fc37e1e00000000000000000000000000000000000000000000000000000003ff3fe198628000000000000000000000000000000000000000000000000000033cfb9e79e1b00000000000000000000000000000000000000000000000000003ffc31fff80300000000000000000000000000000000000000000000000000003ffc37fff813000000000000000000000000000000000000000000000000000030f38e61e00c00000000000000000000000000000000000000000000000000003ffcb67ff80000000000000000000000000000000000000000000000000000000f0ff99e1fff
  | 0, 15 => 0x3f000ffe000f00000000000000000000000000000000000000000000000000003c03c07807e0000000000000000000000000000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000003fff8e199e0800000000000000000000000000000000000000000000000000003ff0007fe00000000000000000000000000000000000000000000000000000000303300607d000000000000000000000000000000000000000000000000000003f03f000000000000000000000000000000000000000000000000000000000003cc3c87987fc
  | 1, 0 => 0x3fffff86780000000000000000000000000000000000000000000000000000003ffc3ffff80f00000000000000000000000000000000000000000000000000000fff7f80000000000000000000000000000000000000000000000000000000003ffc71fff833000000000000000000000000000000000000000000000000000030f38e61e00000000000000000000000000000000000000000000000000000003f3ff7fe7ff700000000000000000000000000000000000000000000000000003ffc37f9f80000000000000000000000000000000000000000000000000000000003880007cc
  | 1, 1 => 0xf03701e062000000000000000000000000000000000000000000000000000003ffc0019980000000000000000000000000000000000000000000000000000000003f98007ff0000000000000000000000000000000000000000000000000000033c3786180300000000000000000000000000000000000000000000000000003ffc0ffff80f00000000000000000000000000000000000000000000000000003ffc3780000000000000000000000000000000000000000000000000000000003f03f078062000000000000000000000000000000000000000000000000000000003498007ff
  | 1, 2 => 0x3f3cf7fe79f700000000000000000000000000000000000000000000000000000fcf79999e2b00000000000000000000000000000000000000000000000000000ffc001ff8000000000000000000000000000000000000000000000000000000030c31801803000000000000000000000000000000000000000000000000000000c3c801ffff000000000000000000000000000000000000000000000000000003303600000000000000000000000000000000000000000000000000000000003ffc067ff80000000000000000000000000000000000000000000000000000003ff3fe7fe7fc
  | 1, 3 => 0x30f08661e000000000000000000000000000000000000000000000000000000000c3080187c800000000000000000000000000000000000000000000000000003f03f01e062000000000000000000000000000000000000000000000000000003f03c07e0620000000000000000000000000000000000000000000000000000033fc37e7f9d7000000000000000000000000000000000000000000000000000033ffbfe1e7cc00000000000000000000000000000000000000000000000000003cfc0079f8000000000000000000000000000000000000000000000000000000033c378079c7
  | 1, 4 => 0x3fffff819e0b000000000000000000000000000000000000000000000000000033f0b661e000000000000000000000000000000000000000000000000000000030f00061e000000000000000000000000000000000000000000000000000000000300600000000000000000000000000000000000000000000000000000000003f3c007e780000000000000000000000000000000000000000000000000000003fc3f87f8638000000000000000000000000000000000000000000000000000030f38e1e183300000000000000000000000000000000000000000000000000003ffffffffe2b
  | 1, 5 => 0xc30461861e400000000000000000000000000000000000000000000000000003ffc367ff80000000000000000000000000000000000000000000000000000003ffc37ffe00000000000000000000000000000000000000000000000000000000ccf4999980000000000000000000000000000000000000000000000000000003ffc37e1e00000000000000000000000000000000000000000000000000000003ffc37fff80000000000000000000000000000000000000000000000000000000030060061c400000000000000000000000000000000000000000000000000003ffc001ff800
  | 1, 6 => 0x303386000000000000000000000000000000000000000000000000000000000033ffbfe7ffdf00000000000000000000000000000000000000000000000000003ffff07ff80000000000000000000000000000000000000000000000000000000f0ff99e1e3b00000000000000000000000000000000000000000000000000003fcff9ff9e2b00000000000000000000000000000000000000000000000000003fff8e7fffcc00000000000000000000000000000000000000000000000000003fffff818608000000000000000000000000000000000000000000000000000000f30e018608
  | 1, 7 => 0x3f3c37fe79d70000000000000000000000000000000000000000000000000000033fc8067e2800000000000000000000000000000000000000000000000000003f00707e0030000000000000000000000000000000000000000000000000000030c000618000000000000000000000000000000000000000000000000000000030f38e6187c800000000000000000000000000000000000000000000000000003ffc007f9800000000000000000000000000000000000000000000000000000030c38801860800000000000000000000000000000000000000000000000000003fcff9800000
  | 1, 8 => 0xffc7f9ff83f00000000000000000000000000000000000000000000000000003ffc867ff80000000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000003f3ff78000000000000000000000000000000000000000000000000000000000000f01801e0300000000000000000000000000000000000000000000000000003fffff99862800000000000000000000000000000000000000000000000000003f30067e000000000000000000000000000000000000000000000000000000000f3c779e7837
  | 1, 9 => 0xf30e00000000000000000000000000000000000000000000000000000000003f0c01fe180300000000000000000000000000000000000000000000000000003f03f07e003000000000000000000000000000000000000000000000000000000fcc799f983b00000000000000000000000000000000000000000000000000003fff49fffe2b000000000000000000000000000000000000000000000000000033ffbf819e0b0000000000000000000000000000000000000000000000000000330000660000000000000000000000000000000000000000000000000000000030f30e61e608
  | 1, 10 => 0x3f30b67e000000000000000000000000000000000000000000000000000000003fffffe1e7cc00000000000000000000000000000000000000000000000000003ffc77fff80000000000000000000000000000000000000000000000000000003fffbfffffcc00000000000000000000000000000000000000000000000000000ff07e1fe03c00000000000000000000000000000000000000000000000000003ffff07ffe2000000000000000000000000000000000000000000000000000000f00001e0000000000000000000000000000000000000000000000000000000033ffbf800000
  | 1, 11 => 0x3ffc77fff833000000000000000000000000000000000000000000000000000030c38800000000000000000000000000000000000000000000000000000000003ffc000007ff00000000000000000000000000000000000000000000000000003ffc067ff9c400000000000000000000000000000000000000000000000000000ccf4999980300000000000000000000000000000000000000000000000000003ff3fe00000000000000000000000000000000000000000000000000000000003ff0367fe000000000000000000000000000000000000000000000000000000030c388618608
  | 1, 12 => 0xffc379ff9d70000000000000000000000000000000000000000000000000000033c37f9862800000000000000000000000000000000000000000000000000003ffcb67ff9d400000000000000000000000000000000000000000000000000003330b66660000000000000000000000000000000000000000000000000000000003c078018030000000000000000000000000000000000000000000000000000033c0786780300000000000000000000000000000000000000000000000000003ffc3799980300000000000000000000000000000000000000000000000000003f03f01e07f0
  | 1, 13 => 0xf0c719e19f7000000000000000000000000000000000000000000000000000000fc0fe7f9df00000000000000000000000000000000000000000000000000003ffcb7fff80000000000000000000000000000000000000000000000000000003f3c37fe78000000000000000000000000000000000000000000000000000000333c37e0000000000000000000000000000000000000000000000000000000000fff7f9ffe2b000000000000000000000000000000000000000000000000000033ccb9e799db000000000000000000000000000000000000000000000000000033fc37e1f803
  | 1, 14 => 0x333cb7e679d700000000000000000000000000000000000000000000000000003cfc07f9f8000000000000000000000000000000000000000000000000000000300c81e018030000000000000000000000000000000000000000000000000000033c37807803000000000000000000000000000000000000000000000000000033f0be67e1dc00000000000000000000000000000000000000000000000000000c034018062000000000000000000000000000000000000000000000000000003cffcff9ffef0000000000000000000000000000000000000000000000000000300f81e01fc3
  | 1, 15 => 0xccf49e661d400000000000000000000000000000000000000000000000000000ff37e1fe7fc000000000000000000000000000000000000000000000000000003c3380787d800000000000000000000000000000000000000000000000000003ccfc9f99e2b00000000000000000000000000000000000000000000000000003f03f000000000000000000000000000000000000000000000000000000000000003c80007fc0000000000000000000000000000000000000000000000000000003c0780000000000000000000000000000000000000000000000000000000003f00007e0000
  | 2, 0 => 0xffff81ffff000000000000000000000000000000000000000000000000000030f00e61e00c00000000000000000000000000000000000000000000000000000fff7f9fffff00000000000000000000000000000000000000000000000000003fff7ffffe2b00000000000000000000000000000000000000000000000000000fff7f9ff800000000000000000000000000000000000000000000000000000000038e0007cc00000000000000000000000000000000000000000000000000003ffffffff8030000000000000000000000000000000000000000000000000000030c31861803
  | 2, 1 => 0x3ff80000000000000000000000000000000000000000000000000000000000fff7f999e2b00000000000000000000000000000000000000000000000000000003f98007fb00000000000000000000000000000000000000000000000000000ccf49999e2b000000000000000000000000000000000000000000000000000030f38e61860800000000000000000000000000000000000000000000000000000000000679d7000000000000000000000000000000000000000000000000000030f38e006000000000000000000000000000000000000000000000000000000033fc0067f800
  | 2, 2 => 0xf0c001e180000000000000000000000000000000000000000000000000000000000000007f000000000000000000000000000000000000000000000000000003cffcf80000000000000000000000000000000000000000000000000000000003cffcf999e2b00000000000000000000000000000000000000000000000000003ffff07ffff00000000000000000000000000000000000000000000000000000033c378679d700000000000000000000000000000000000000000000000000003fffff9e183300000000000000000000000000000000000000000000000000003fffcffffe2b
  | 2, 3 => 0x3ffc71fff80000000000000000000000000000000000000000000000000000000ccf49ff9ffb00000000000000000000000000000000000000000000000000003ffc09fff80b00000000000000000000000000000000000000000000000000000003f00007f000000000000000000000000000000000000000000000000000003fcc007f980000000000000000000000000000000000000000000000000000000ccf41999e23000000000000000000000000000000000000000000000000000000fc0781f80700000000000000000000000000000000000000000000000000003ffffe7ff800
  | 2, 4 => 0x30f00061e00000000000000000000000000000000000000000000000000000003fcff9ff9ffb000000000000000000000000000000000000000000000000000033fcbfe7f9df000000000000000000000000000000000000000000000000000000000061e7cc00000000000000000000000000000000000000000000000000003fffff99862800000000000000000000000000000000000000000000000000003ffff7fffff000000000000000000000000000000000000000000000000000003fffff99980000000000000000000000000000000000000000000000000000003ffc01fff803
  | 2, 5 => 0x3fffff999e2b000000000000000000000000000000000000000000000000000000fc0fffffff000000000000000000000000000000000000000000000000000030f38661e7c400000000000000000000000000000000000000000000000000003cc3c87fffff00000000000000000000000000000000000000000000000000003ffffff98628000000000000000000000000000000000000000000000000000030ff8fe1ffcf00000000000000000000000000000000000000000000000000003303b000000000000000000000000000000000000000000000000000000000003ffc067ff804
  | 2, 6 => 0x3fffff81f80f00000000000000000000000000000000000000000000000000003ffffffe07f000000000000000000000000000000000000000000000000000000cfc4f99f82f0000000000000000000000000000000000000000000000000000033c3786181300000000000000000000000000000000000000000000000000003fff8e7ff80000000000000000000000000000000000000000000000000000003ffffffe062000000000000000000000000000000000000000000000000000000003ff80062b000000000000000000000000000000000000000000000000000030f38e01e7cc
  | 2, 7 => 0xffcf81fe2f000000000000000000000000000000000000000000000000000030ff8fe1ffcf000000000000000000000000000000000000000000000000000000f00e01e00c00000000000000000000000000000000000000000000000000000000000061c400000000000000000000000000000000000000000000000000003fffff86780300000000000000000000000000000000000000000000000000000f0c71ffffff00000000000000000000000000000000000000000000000000003ccfc9999e2b00000000000000000000000000000000000000000000000000003fff8e000000
  | 2, 8 => 0x3f0cf1fe183300000000000000000000000000000000000000000000000000003ffffffff83300000000000000000000000000000000000000000000000000003fff7ffff80000000000000000000000000000000000000000000000000000003fffff99fe2f00000000000000000000000000000000000000000000000000003f0c71fe183300000000000000000000000000000000000000000000000000000fcf799f9e3b00000000000000000000000000000000000000000000000000000c0c419818230000000000000000000000000000000000000000000000000000303086000000
  | 2, 9 => 0x3fffcffff800000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000003fffffe18608000000000000000000000000000000000000000000000000000033ffbfe7f80000000000000000000000000000000000000000000000000000003fffffff9e2b00000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000000000007f9ffb00000000000000000000000000000000000000000000000000003330b6000000
  | 2, 10 => 0xccf49ffffff00000000000000000000000000000000000000000000000000000000006661d400000000000000000000000000000000000000000000000000003fc3f87f87f800000000000000000000000000000000000000000000000000003fffff800000000000000000000000000000000000000000000000000000000000000067ffdf00000000000000000000000000000000000000000000000000003f03707e07f000000000000000000000000000000000000000000000000000000ccf4980000000000000000000000000000000000000000000000000000000003330b66661d4
  | 2, 11 => 0x3cffcff9fe2b00000000000000000000000000000000000000000000000000003fc3f879862800000000000000000000000000000000000000000000000000003ffffffffe2800000000000000000000000000000000000000000000000000003fffff80062b00000000000000000000000000000000000000000000000000003fffff8679d700000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000003000007c000000000000000000000000000000000000000000000000000003cc3c8000000
  | 2, 12 => 0x30f38e6067c400000000000000000000000000000000000000000000000000000ccf49999e2b00000000000000000000000000000000000000000000000000003ffc378679d700000000000000000000000000000000000000000000000000003f00007e07f000000000000000000000000000000000000000000000000000003ffc007fffff00000000000000000000000000000000000000000000000000003ff3f061e00000000000000000000000000000000000000000000000000000000c03401807e0000000000000000000000000000000000000000000000000000030f38e018000
  | 2, 13 => 0x37800000000000000000000000000000000000000000000000000000000003fc3f80000000000000000000000000000000000000000000000000000000003ffc0061e00000000000000000000000000000000000000000000000000000000003f78007f70000000000000000000000000000000000000000000000000000003c078679d700000000000000000000000000000000000000000000000000003fffff999e0800000000000000000000000000000000000000000000000000000ccf4998062000000000000000000000000000000000000000000000000000003f03f07e07f0
  | 2, 14 => 0x33c3786000000000000000000000000000000000000000000000000000000003fffff81980b00000000000000000000000000000000000000000000000000000000007e79f700000000000000000000000000000000000000000000000000003330b66661d400000000000000000000000000000000000000000000000000000300306661d400000000000000000000000000000000000000000000000000003ffc41fff82300000000000000000000000000000000000000000000000000003f3ff7981e2300000000000000000000000000000000000000000000000000003fffffff9ffb
  | 2, 15 => 0x3c07807807000000000000000000000000000000000000000000000000000000c00801800800000000000000000000000000000000000000000000000000000cff4f999e2b000000000000000000000000000000000000000000000000000000fc0f8000000000000000000000000000000000000000000000000000000000033c378679d700000000000000000000000000000000000000000000000000000f3c779e183300000000000000000000000000000000000000000000000000000000007e07f000000000000000000000000000000000000000000000000000003fffff818008
  | 3, 0 => 0x3cc00079800000000000000000000000000000000000000000000000000000000ccf49999e2b00000000000000000000000000000000000000000000000000003f3c007e000000000000000000000000000000000000000000000000000000003f03807e000000000000000000000000000000000000000000000000000000003ffc007ffff00000000000000000000000000000000000000000000000000000033c078679c700000000000000000000000000000000000000000000000000003fffff81f800000000000000000000000000000000000000000000000000000003fc3f87f9df
  | 3, 1 => 0x6061c4000000000000000000000000000000000000000000000000000000037f8007ff000000000000000000000000000000000000000000000000000000038e00000000000000000000000000000000000000000000000000000000000000006007c000000000000000000000000000000000000000000000000000003fffff981e2300000000000000000000000000000000000000000000000000003cf3ce79e7ec000000000000000000000000000000000000000000000000000030c38861860800000000000000000000000000000000000000000000000000003fffc87ffe28
  | 3, 2 => 0x3fffff9e003000000000000000000000000000000000000000000000000000003f3c3780000000000000000000000000000000000000000000000000000000003ffff000000000000000000000000000000000000000000000000000000000003f03f07e07f000000000000000000000000000000000000000000000000000003cc3c879862800000000000000000000000000000000000000000000000000003ffc707ff83000000000000000000000000000000000000000000000000000003fff8e7ffe0800000000000000000000000000000000000000000000000000003ffc0e7ff80c
  | 3, 3 => 0xffc37999800000000000000000000000000000000000000000000000000000000f38e01e7cc00000000000000000000000000000000000000000000000000003fffff80780700000000000000000000000000000000000000000000000000003fff7f999e2b000000000000000000000000000000000000000000000000000033f3be67e7dc00000000000000000000000000000000000000000000000000003f0ff19e183300000000000000000000000000000000000000000000000000003cf00079e000000000000000000000000000000000000000000000000000000030f38e61e7cc
  | 3, 4 => 0x3fc3f81f80f0000000000000000000000000000000000000000000000000000333cb780000000000000000000000000000000000000000000000000000000000fcf799f9ffb00000000000000000000000000000000000000000000000000003ffffff9fe2f000000000000000000000000000000000000000000000000000030ff8f81f80f00000000000000000000000000000000000000000000000000003ffc31fff81300000000000000000000000000000000000000000000000000003ff38e00000000000000000000000000000000000000000000000000000000003ffff7fff800
  | 3, 5 => 0x3fffff999803000000000000000000000000000000000000000000000000000030f3ce61e7ec000000000000000000000000000000000000000000000000000003003006001000000000000000000000000000000000000000000000000000003f3ff7fe07f000000000000000000000000000000000000000000000000000000f3f7798062000000000000000000000000000000000000000000000000000003fffff86001000000000000000000000000000000000000000000000000000003cf3ce79e7ec00000000000000000000000000000000000000000000000000003ffffffffff0
  | 3, 6 => 0xf00e61e7cc000000000000000000000000000000000000000000000000000000000001f80f00000000000000000000000000000000000000000000000000003ffc0079f80000000000000000000000000000000000000000000000000000003fff807ff8000000000000000000000000000000000000000000000000000000033c37800000000000000000000000000000000000000000000000000000000000000f80000f000000000000000000000000000000000000000000000000000033f3be00000000000000000000000000000000000000000000000000000000003fffff81e00c
  | 3, 7 => 0x30f38861e7c80000000000000000000000000000000000000000000000000000300380000600000000000000000000000000000000000000000000000000000033ff8e06780000000000000000000000000000000000000000000000000000003fffff86181300000000000000000000000000000000000000000000000000003fffff98182300000000000000000000000000000000000000000000000000003fc3f87f87f800000000000000000000000000000000000000000000000000003ffc807ff80000000000000000000000000000000000000000000000000000003ccfc9f99feb
  | 3, 8 => 0x3fffff999e2b0000000000000000000000000000000000000000000000000000000c018679d700000000000000000000000000000000000000000000000000000000000001d700000000000000000000000000000000000000000000000000003cf3ce18062000000000000000000000000000000000000000000000000000003f03f07e01d000000000000000000000000000000000000000000000000000003f03f00601d000000000000000000000000000000000000000000000000000003fffff80000f000000000000000000000000000000000000000000000000000030f0007fffff
  | 3, 9 => 0x3ff3f87ffdf00000000000000000000000000000000000000000000000000000000718007ff00000000000000000000000000000000000000000000000000003fffff9ffe2b00000000000000000000000000000000000000000000000000003ffffff9800000000000000000000000000000000000000000000000000000003f03f000060000000000000000000000000000000000000000000000000000003ffffff99e2b00000000000000000000000000000000000000000000000000003ffff9999e2b00000000000000000000000000000000000000000000000000003f03f07e07f0
  | 3, 10 => 0x3fffff8018030000000000000000000000000000000000000000000000000000333fb7e67fd700000000000000000000000000000000000000000000000000000003fe0007fc00000000000000000000000000000000000000000000000000003ff0007e000000000000000000000000000000000000000000000000000000003f03f07807e000000000000000000000000000000000000000000000000000003ffffffffe0800000000000000000000000000000000000000000000000000000f3f779e7ff700000000000000000000000000000000000000000000000000000f0c719e1fff
  | 3, 11 => 0x33c300679d0000000000000000000000000000000000000000000000000000000300600000000000000000000000000000000000000000000000000000000003330006660000000000000000000000000000000000000000000000000000000033c378679d7000000000000000000000000000000000000000000000000000000c30861e7cc00000000000000000000000000000000000000000000000000003fcff019980000000000000000000000000000000000000000000000000000003ffc007ff80000000000000000000000000000000000000000000000000000000ccfff999e2b
  | 3, 12 => 0x7fffcc0000000000000000000000000000000000000000000000000000033fff8007ff00000000000000000000000000000000000000000000000000003ffc007ff80f000000000000000000000000000000000000000000000000000030ff8f8000000000000000000000000000000000000000000000000000000000000c01801803000000000000000000000000000000000000000000000000000033f00067e00000000000000000000000000000000000000000000000000000003330366661d400000000000000000000000000000000000000000000000000003ffc7ffff83f
  | 3, 13 => 0x3f03f07e07f000000000000000000000000000000000000000000000000000003fffff800628000000000000000000000000000000000000000000000000000000fc0f81f80f00000000000000000000000000000000000000000000000000003cffcff9fe2f00000000000000000000000000000000000000000000000000003ffff0199e2000000000000000000000000000000000000000000000000000000000007fe7fc00000000000000000000000000000000000000000000000000003ff3fe7fe000000000000000000000000000000000000000000000000000000030fc01e1f803
  | 3, 14 => 0x30c31861813000000000000000000000000000000000000000000000000000000fc0f81f80f00000000000000000000000000000000000000000000000000000000007ff9d700000000000000000000000000000000000000000000000000003cf3ce00000000000000000000000000000000000000000000000000000000003ffcb600000000000000000000000000000000000000000000000000000000000ccf4999862800000000000000000000000000000000000000000000000000000f0c719e183300000000000000000000000000000000000000000000000000003cffcff9f800
  | 3, 15 => 0x33c378661d400000000000000000000000000000000000000000000000000000ccf49819e0b000000000000000000000000000000000000000000000000000000000079862800000000000000000000000000000000000000000000000000003ffc007ff9d400000000000000000000000000000000000000000000000000000003ff8007f000000000000000000000000000000000000000000000000000003cc3c87fe7fc00000000000000000000000000000000000000000000000000003f33f67e67f400000000000000000000000000000000000000000000000000003300b06601d0
  | 4, 0 => 0xccf48199e28000000000000000000000000000000000000000000000000000000034980062b000000000000000000000000000000000000000000000000000003303600000000000000000000000000000000000000000000000000000000003ff38e7e000000000000000000000000000000000000000000000000000000003ffc087ff80800000000000000000000000000000000000000000000000000003ffffff806200000000000000000000000000000000000000000000000000000033c000679d7000000000000000000000000000000000000000000000000000030f30861e608
  | 4, 1 => 0xcc3481986280000000000000000000000000000000000000000000000000000333cb7e679d700000000000000000000000000000000000000000000000000000330360661d400000000000000000000000000000000000000000000000000000003800007c000000000000000000000000000000000000000000000000000003ffc307ff9d0000000000000000000000000000000000000000000000000000030ff8f80180300000000000000000000000000000000000000000000000000000000000661d400000000000000000000000000000000000000000000000000000003fe0007fc
  | 4, 2 => 0xccf499fffff00000000000000000000000000000000000000000000000000000000007987ff00000000000000000000000000000000000000000000000000000ccfc9999e2b00000000000000000000000000000000000000000000000000003ffffffff9d7000000000000000000000000000000000000000000000000000030fc0061f80000000000000000000000000000000000000000000000000000003fffff9fffff00000000000000000000000000000000000000000000000000003fffff9ff83f00000000000000000000000000000000000000000000000000003ccfc9f99e2b
  | 4, 3 => 0x3000806661d400000000000000000000000000000000000000000000000000000000000001d400000000000000000000000000000000000000000000000000000000006667ff00000000000000000000000000000000000000000000000000000ccf4980180300000000000000000000000000000000000000000000000000000000b60001d400000000000000000000000000000000000000000000000000003fffffe660000000000000000000000000000000000000000000000000000000033c3780180000000000000000000000000000000000000000000000000000003cc3c8798628
  | 4, 4 => 0x7fe7fc00000000000000000000000000000000000000000000000000003f33f67e67f400000000000000000000000000000000000000000000000000003c03c07e07f000000000000000000000000000000000000000000000000000003fffff80060000000000000000000000000000000000000000000000000000000ccf49999fff000000000000000000000000000000000000000000000000000030f006000000000000000000000000000000000000000000000000000000000003003006000000000000000000000000000000000000000000000000000000003ffc007ff9d7
  | 4, 5 => 0x3fff8e61e7cc00000000000000000000000000000000000000000000000000000ccf40199e2000000000000000000000000000000000000000000000000000003fff807fffc000000000000000000000000000000000000000000000000000003f03807e07c000000000000000000000000000000000000000000000000000000000001fffff0000000000000000000000000000000000000000000000000000033c360679d4000000000000000000000000000000000000000000000000000030008060000000000000000000000000000000000000000000000000000000003fffffe661d4
  | 4, 6 => 0x3030866061c400000000000000000000000000000000000000000000000000000c004018002000000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000000cc0981980b00000000000000000000000000000000000000000000000000003cff49f9fe2b00000000000000000000000000000000000000000000000000000ccf49818608000000000000000000000000000000000000000000000000000033ffbf8679d700000000000000000000000000000000000000000000000000003fffffe7ffdf
  | 4, 7 => 0x7180003300000000000000000000000000000000000000000000000000000000378001d700000000000000000000000000000000000000000000000000003f0ff1fe1ff300000000000000000000000000000000000000000000000000003fcff07f9ff000000000000000000000000000000000000000000000000000003fff087ffe0800000000000000000000000000000000000000000000000000003fffbfffffdf00000000000000000000000000000000000000000000000000003ff3f07fe7f000000000000000000000000000000000000000000000000000000f3c779e79f7
  | 4, 8 => 0x3ffffff9ffef00000000000000000000000000000000000000000000000000003fffff8061c400000000000000000000000000000000000000000000000000000fff7f8679d700000000000000000000000000000000000000000000000000003fcff9fe07f000000000000000000000000000000000000000000000000000000cff4f99fe2f000000000000000000000000000000000000000000000000000033f3be67e7dc00000000000000000000000000000000000000000000000000000f00701e003000000000000000000000000000000000000000000000000000003f3ff78679d7
  | 4, 9 => 0x33c378601d000000000000000000000000000000000000000000000000000003fff49fff80000000000000000000000000000000000000000000000000000003fffffffe7fc000000000000000000000000000000000000000000000000000030f38e0061c400000000000000000000000000000000000000000000000000003ff3fe61e7cc00000000000000000000000000000000000000000000000000003fffffe007c000000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000000000199e2b
  | 4, 10 => 0x3fffcfffffef00000000000000000000000000000000000000000000000000003fff7fffffff00000000000000000000000000000000000000000000000000003ffffe7ffffc00000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003f03407e062000000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000030f38e6007c0
  | 4, 11 => 0x3fff49999e2b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff499ffe2b000000000000000000000000000000000000000000000000000033ff8e67ffcc0000000000000000000000000000000000000000000000000000000300000600
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1729f52e53f20000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000001275aea4ebcd00000000000000000000000000000000000000000000000000003aa3a475458000000000000000000000000000000000000000000000000000002ddf5bdbbe7f0000000000000000000000000000000000000000000000000000177dffaefbff
  | 0, 1 => 0x3fabf57f57f200000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003af7aef5ed8d000000000000000000000000000000000000000000000000000000540a80a80d00000000000000000000000000000000000000000000000000003fabf57f558000000000000000000000000000000000000000000000000000003fffffff558000000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000002ddf5bdbbe7f
  | 0, 2 => 0x55d5b8aba7f00000000000000000000000000000000000000000000000000003fffaefffd8000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003af7aef5ed8d00000000000000000000000000000000000000000000000000003aa3a400010000000000000000000000000000000000000000000000000000003aa200754480
  | 0, 3 => 0x3fabf57f57f200000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000003aa3a475458000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003af7aef5ed80000000000000000000000000000000000000000000000000000028d70ad1ae4d
  | 0, 4 => 0x2ddf5bdbbe7f0000000000000000000000000000000000000000000000000000177dffa4e980000000000000000000000000000000000000000000000000000028820051067f00000000000000000000000000000000000000000000000000002ddf5bdbbc000000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003af7aef5efcd
  | 0, 5 => 0x3af7aef5efcd00000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003aa3a47547c000000000000000000000000000000000000000000000000000003ffff57ffd8000000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003fabf57f57f2000000000000000000000000000000000000000000000000000028820051040000000000000000000000000000000000000000000000000000003fabf57f57f2
  | 0, 6 => 0x2d8b515b16720000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003ffffffffd800000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000177dffaef98000000000000000000000000000000000000000000000000000000508510a1032
  | 0, 7 => 0x508510a103200000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003af7aef5efcd0000000000000000000000000000000000000000000000000000177df52ef98000000000000000000000000000000000000000000000000000003ffffff5ed8000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003fabf57f57f2
  | 0, 8 => 0x3af60075ec8000000000000000000000000000000000000000000000000000003af7ae80010000000000000000000000000000000000000000000000000000000000007ffeff00000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000001220a42441800000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000001220a4244180
  | 0, 9 => 0x2ddf5bdbbe7f0000000000000000000000000000000000000000000000000000177c002ef88000000000000000000000000000000000000000000000000000003ffffffffd80000000000000000000000000000000000000000000000000000000540a80a80d00000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003fabf57f57f20000000000000000000000000000000000000000000000000000177dff80010000000000000000000000000000000000000000000000000000003fffff800100
  | 0, 10 => 0x1729f500010000000000000000000000000000000000000000000000000000002dde005bbc000000000000000000000000000000000000000000000000000000177d5baefaff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003faa007f548000000000000000000000000000000000000000000000000000003af7aef5458000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffdb1772
  | 0, 11 => 0x27f00000000000000000000000000000000000000000000000000003af7aed1af4d00000000000000000000000000000000000000000000000000000509ff8a137f00000000000000000000000000000000000000000000000000000001ff80037f00000000000000000000000000000000000000000000000000003fabf50a113200000000000000000000000000000000000000000000000000003fffffff558000000000000000000000000000000000000000000000000000003af7aef5458000000000000000000000000000000000000000000000000000002ddf5bdbbe7f
  | 0, 12 => 0x3af7aef5efcd00000000000000000000000000000000000000000000000000003ffe007f548000000000000000000000000000000000000000000000000000003fabf55b177200000000000000000000000000000000000000000000000000002ddea45bbd0000000000000000000000000000000000000000000000000000003af7ae80a90d000000000000000000000000000000000000000000000000000028d70ad1ae4d00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fffffffffff
  | 0, 13 => 0x177dff8abb7f00000000000000000000000000000000000000000000000000003fffff8abb7f00000000000000000000000000000000000000000000000000003fabf57f558000000000000000000000000000000000000000000000000000003fffffdbbf7f0000000000000000000000000000000000000000000000000000177dffaefbff0000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000002d8a515b143200000000000000000000000000000000000000000000000000003fff5bfffeff
  | 0, 14 => 0x3ffffff5ed8000000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000002d8a515b143200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffffffdb200000000000000000000000000000000000000000000000000003af7aef5ed8d00000000000000000000000000000000000000000000000000003ffea47ffd8000000000000000000000000000000000000000000000000000000508510a127f
  | 0, 15 => 0x3faa0aff548d00000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000001729f50a137200000000000000000000000000000000000000000000000000003fffaedbbf4d00000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003fabf50001000000000000000000000000000000000000000000000000000000288200510400
  | 1, 0 => 0x3fffffaef98000000000000000000000000000000000000000000000000000003ffffffffd8d00000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003ffe517ffcb200000000000000000000000000000000000000000000000000003af7aef5ed8000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffffffd80000000000000000000000000000000000000000000000000000000000000024d
  | 1, 1 => 0x3fabf57f57f200000000000000000000000000000000000000000000000000003ffe005bbc00000000000000000000000000000000000000000000000000000000005100027f0000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003ffe0afffc8d00000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003fabf57f57f2000000000000000000000000000000000000000000000000000000015b80027f
  | 1, 2 => 0x1728f52e51b200000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003ffe007ffc800000000000000000000000000000000000000000000000000000177dff8abb7f000000000000000000000000000000000000000000000000000000000000aa7f0000000000000000000000000000000000000000000000000000177dff80010000000000000000000000000000000000000000000000000000003fffaeffffcd00000000000000000000000000000000000000000000000000003aa2a4754580
  | 1, 3 => 0x3af6a475ed8000000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffff5efcd00000000000000000000000000000000000000000000000000003ffe007ffc800000000000000000000000000000000000000000000000000000177dffaefbff
  | 1, 4 => 0x3fffffdbbf7f00000000000000000000000000000000000000000000000000003af6a475ed8000000000000000000000000000000000000000000000000000003af7a475ed8000000000000000000000000000000000000000000000000000001275ae80010000000000000000000000000000000000000000000000000000003ffe007ffc80000000000000000000000000000000000000000000000000000028820051040000000000000000000000000000000000000000000000000000003af7ae8a113200000000000000000000000000000000000000000000000000003fffffffffff
  | 1, 5 => 0x1275aea4ebcd00000000000000000000000000000000000000000000000000003ffea47ffd8000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000002ddf5bdbbc0000000000000000000000000000000000000000000000000000003ffffff5ed8000000000000000000000000000000000000000000000000000003fffffffffcd0000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003ffe007ffc80
  | 1, 6 => 0x3af7ae80010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffff57ffd8000000000000000000000000000000000000000000000000000000508510a103200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffaeffffcd00000000000000000000000000000000000000000000000000003fffffd1af4d00000000000000000000000000000000000000000000000000003af7aed1af4d
  | 1, 7 => 0x3fffffffffff0000000000000000000000000000000000000000000000000000177c002ef88000000000000000000000000000000000000000000000000000003faa517f54b200000000000000000000000000000000000000000000000000003af60075ec8000000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000003af7aed1af4d00000000000000000000000000000000000000000000000000003fffff800100
  | 1, 8 => 0x55c5b8ab83f00000000000000000000000000000000000000000000000000003ffea47ffd80000000000000000000000000000000000000000000000000000000000000027f00000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fffaeff558000000000000000000000000000000000000000000000000000000508510a1032
  | 1, 9 => 0x3af7ae80010000000000000000000000000000000000000000000000000000003fff5bfffeff00000000000000000000000000000000000000000000000000003fabf57f55b200000000000000000000000000000000000000000000000000000508510a103200000000000000000000000000000000000000000000000000003fff5bfffeff00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003faa007f548000000000000000000000000000000000000000000000000000003af7aef5efcd
  | 1, 10 => 0x3faaa47f558000000000000000000000000000000000000000000000000000003ffffff5efcd00000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fffffffffcd0000000000000000000000000000000000000000000000000000055c5b8ab83f00000000000000000000000000000000000000000000000000003ffff57ffff200000000000000000000000000000000000000000000000000003faa007f548000000000000000000000000000000000000000000000000000003fffff800100
  | 1, 11 => 0x3ffffffffdb200000000000000000000000000000000000000000000000000003af7ae80010000000000000000000000000000000000000000000000000000003ffe0000027f00000000000000000000000000000000000000000000000000003fffaeffffcd00000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003af7aef5efcd
  | 1, 12 => 0x3fffffffffff0000000000000000000000000000000000000000000000000000177dffd1050000000000000000000000000000000000000000000000000000003ffea47ffd8000000000000000000000000000000000000000000000000000001220a42441800000000000000000000000000000000000000000000000000000177dff8abb7f0000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fabf57f57f2
  | 1, 13 => 0x508510a1032000000000000000000000000000000000000000000000000000000540aa4e88d00000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003ffffff5458000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001274aea4e98d00000000000000000000000000000000000000000000000000003fffffffffff
  | 1, 14 => 0x1220a424418000000000000000000000000000000000000000000000000000003ffffffffd800000000000000000000000000000000000000000000000000000055d5b8aba7f0000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000001220a424418000000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003aa3a47547c0
  | 1, 15 => 0x2ddf5ba4408000000000000000000000000000000000000000000000000000003aa2a475458000000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000028820051040000000000000000000000000000000000000000000000000000003fabf50a137200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177dff80010000000000000000000000000000000000000000000000000000003fab517f56f2
  | 2, 0 => 0x55ff80ab7f00000000000000000000000000000000000000000000000000003af60af5ec8d00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000000001ae80034d00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000177dffaefbff
  | 2, 1 => 0x1ff80010000000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000000001ff80037f00000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003af7aed1050000000000000000000000000000000000000000000000000000000000002efaff00000000000000000000000000000000000000000000000000003af7aea4e98000000000000000000000000000000000000000000000000000003ffe007ffc80
  | 2, 2 => 0x508000a1000000000000000000000000000000000000000000000000000000000000000027200000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003ffff57ffff20000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003fffff8a113200000000000000000000000000000000000000000000000000003fffffffffff
  | 2, 3 => 0x3ffe517ffc8000000000000000000000000000000000000000000000000000002ddf5bfffeff00000000000000000000000000000000000000000000000000003ffe0afffc8d00000000000000000000000000000000000000000000000000000001f500037200000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000002ddf5bdbbe7f000000000000000000000000000000000000000000000000000000540a80a80d00000000000000000000000000000000000000000000000000003ffffffffd80
  | 2, 4 => 0x3af70af5eecd00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001274aea4e98d000000000000000000000000000000000000000000000000000000000075eecd00000000000000000000000000000000000000000000000000003fffffd1050000000000000000000000000000000000000000000000000000003ffffffffff200000000000000000000000000000000000000000000000000003fffffdbbd0000000000000000000000000000000000000000000000000000003ffe007ffc80
  | 2, 5 => 0x3fffffdbbf7f000000000000000000000000000000000000000000000000000000540afffeff00000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000002882007ffeff00000000000000000000000000000000000000000000000000003fffffd1050000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fabf500010000000000000000000000000000000000000000000000000000003ffe007ffc80
  | 2, 6 => 0x3fffff80a90d00000000000000000000000000000000000000000000000000003fffffff57f2000000000000000000000000000000000000000000000000000000540a80a80d0000000000000000000000000000000000000000000000000000177dff8a113200000000000000000000000000000000000000000000000000003fffaefffd8000000000000000000000000000000000000000000000000000003fffffff57f200000000000000000000000000000000000000000000000000000001ff80037f00000000000000000000000000000000000000000000000000003af7aef5efcd
  | 2, 7 => 0x540a80a80d00000000000000000000000000000000000000000000000000003af7aef5efcd000000000000000000000000000000000000000000000000000000540a80a80d000000000000000000000000000000000000000000000000000000000024eacd00000000000000000000000000000000000000000000000000003fffffaefbff00000000000000000000000000000000000000000000000000000508517ffeff00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fffae800100
  | 2, 8 => 0x508510a103200000000000000000000000000000000000000000000000000003ffffffffdb200000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003faa517f54b200000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000000508510a103200000000000000000000000000000000000000000000000000001220a4000100
  | 2, 9 => 0x3ffffffffd80000000000000000000000000000000000000000000000000000000000000aa7f00000000000000000000000000000000000000000000000000003fffffd1050000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffe0000000000000000000000000000000000000000000000000000000000000000007ffeff00000000000000000000000000000000000000000000000000001220a4000100
  | 2, 10 => 0x2ddf5bfffeff000000000000000000000000000000000000000000000000000000000024408000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffff80ab4d00000000000000000000000000000000000000000000000000000000007ffeff00000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000002ddf5b80000000000000000000000000000000000000000000000000000000001220a4244180
  | 2, 11 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fabf551050000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fffff80037f00000000000000000000000000000000000000000000000000003fffffaefbff00000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003aa3a47547c00000000000000000000000000000000000000000000000000000288200000000
  | 2, 12 => 0x3af7aef5efcd00000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003fffffaefbff00000000000000000000000000000000000000000000000000003faa007f56f200000000000000000000000000000000000000000000000000003ffe007ffeff00000000000000000000000000000000000000000000000000003ffff575ed8000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003af7aed1ad00
  | 2, 13 => 0x1ff8001000000000000000000000000000000000000000000000000000000177dff80010000000000000000000000000000000000000000000000000000003ffe0075ec8000000000000000000000000000000000000000000000000000000001ff80037f000000000000000000000000000000000000000000000000000000540aaefaff00000000000000000000000000000000000000000000000000003fffffdbbf4d00000000000000000000000000000000000000000000000000002ddf5bdb167200000000000000000000000000000000000000000000000000003fabf57f57f2
  | 2, 14 => 0x177dffae518000000000000000000000000000000000000000000000000000003fffff80a90d00000000000000000000000000000000000000000000000000000000002e50b200000000000000000000000000000000000000000000000000001220a4244180000000000000000000000000000000000000000000000000000000000024408000000000000000000000000000000000000000000000000000003ffe517ffcb200000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fffffffffff
  | 2, 15 => 0x540a80a80d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffdbbf7f000000000000000000000000000000000000000000000000000000540a8000000000000000000000000000000000000000000000000000000000177dffaefbff0000000000000000000000000000000000000000000000000000177dff8a113200000000000000000000000000000000000000000000000000000000007f56f200000000000000000000000000000000000000000000000000003fffff800100
  | 3, 0 => 0x28820051040000000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003ffe007f548000000000000000000000000000000000000000000000000000003faba47f558000000000000000000000000000000000000000000000000000003ffe007ffef20000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000003fffff80a9000000000000000000000000000000000000000000000000000000177dffaefbff
  | 3, 1 => 0x24408000000000000000000000000000000000000000000000000000000001ff80037f00000000000000000000000000000000000000000000000000000001ae80010000000000000000000000000000000000000000000000000000000000007546c000000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003af7aef5efcd000000000000000000000000000000000000000000000000000028820051040000000000000000000000000000000000000000000000000000003ffe007ffc80
  | 3, 2 => 0x3fffff8a113200000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003ffff500010000000000000000000000000000000000000000000000000000003fabf57f57f2000000000000000000000000000000000000000000000000000028820051040000000000000000000000000000000000000000000000000000003ffe517ffcb200000000000000000000000000000000000000000000000000003fffaeffffcd00000000000000000000000000000000000000000000000000003ffe0afffc8d
  | 3, 3 => 0x3fffffdbbd0000000000000000000000000000000000000000000000000000000055ae80ab4d00000000000000000000000000000000000000000000000000003fffff80a90d00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fabf50a113200000000000000000000000000000000000000000000000000003af60075ec8000000000000000000000000000000000000000000000000000003af7aef5efcd
  | 3, 4 => 0x177dff80a90d0000000000000000000000000000000000000000000000000000177dff80010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffd1ad0d00000000000000000000000000000000000000000000000000003af7ae80a90d00000000000000000000000000000000000000000000000000003ffe517ffcb200000000000000000000000000000000000000000000000000003fffae80010000000000000000000000000000000000000000000000000000003ffffffffd80
  | 3, 5 => 0x3fffffdbbf7f00000000000000000000000000000000000000000000000000003af7aef5efcd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffff57f200000000000000000000000000000000000000000000000000003fffffdb177200000000000000000000000000000000000000000000000000003fffff80010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffffffffff2
  | 3, 6 => 0x540af5eecd000000000000000000000000000000000000000000000000000000000000a80d00000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000003fffa47ffd800000000000000000000000000000000000000000000000000000177dff8a1372000000000000000000000000000000000000000000000000000000000a80000d00000000000000000000000000000000000000000000000000003af7ae80010000000000000000000000000000000000000000000000000000003fffff80a90d
  | 3, 7 => 0x3af7aef5efcd00000000000000000000000000000000000000000000000000003aa3a451074000000000000000000000000000000000000000000000000000003fffaeaef98000000000000000000000000000000000000000000000000000003fffff8a113200000000000000000000000000000000000000000000000000003fffff8a113200000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000003fffffffffff
  | 3, 8 => 0x3fffffdbbf7f0000000000000000000000000000000000000000000000000000055d5baefaff000000000000000000000000000000000000000000000000000000000000027f00000000000000000000000000000000000000000000000000003fffffdb177200000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003fabf52e53f200000000000000000000000000000000000000000000000000003fffff80010d00000000000000000000000000000000000000000000000000003af6007ffeff
  | 3, 9 => 0x3fffffffffff000000000000000000000000000000000000000000000000000000005100027f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffd1050000000000000000000000000000000000000000000000000000003fabf551074000000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fffffdbbf7f00000000000000000000000000000000000000000000000000003fabf57f57f2
  | 3, 10 => 0x3fffff80010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000000001ff80037f00000000000000000000000000000000000000000000000000003ffe007f548000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000003fffffffffcd00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000000508510a127f
  | 3, 11 => 0x177df52efbf200000000000000000000000000000000000000000000000000001275ae80ab4d00000000000000000000000000000000000000000000000000001220002440800000000000000000000000000000000000000000000000000000177dffaefbff000000000000000000000000000000000000000000000000000028d70af5eecd00000000000000000000000000000000000000000000000000003ffff55bbd0000000000000000000000000000000000000000000000000000003fff517ffef200000000000000000000000000000000000000000000000000002ddfffdbbf7f
  | 3, 12 => 0x7ffecd0000000000000000000000000000000000000000000000000000177dff80037f00000000000000000000000000000000000000000000000000003ffe007ffc8d00000000000000000000000000000000000000000000000000003af7ae800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af60075ec8000000000000000000000000000000000000000000000000000001220a424418000000000000000000000000000000000000000000000000000003ffe5bfffcbf
  | 3, 13 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffff800100000000000000000000000000000000000000000000000000000000540a80a80d000000000000000000000000000000000000000000000000000028d60ad1ac0d00000000000000000000000000000000000000000000000000003ffff55bbf72000000000000000000000000000000000000000000000000000000000075448000000000000000000000000000000000000000000000000000003ffffffffd8000000000000000000000000000000000000000000000000000003fff5bfffeff
  | 3, 14 => 0x508510a1032000000000000000000000000000000000000000000000000000000540a80a80d00000000000000000000000000000000000000000000000000000000007ffeff00000000000000000000000000000000000000000000000000003af7ae80010000000000000000000000000000000000000000000000000000003ffea400010000000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000000508510a103200000000000000000000000000000000000000000000000000003ffffffffd80
  | 3, 15 => 0x177dffaefbff00000000000000000000000000000000000000000000000000002ddf5bdbbe7f000000000000000000000000000000000000000000000000000000000051040000000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000000001ff800372000000000000000000000000000000000000000000000000000028820075448000000000000000000000000000000000000000000000000000003fabf57f57f200000000000000000000000000000000000000000000000000001220a4244180
  | 4, 0 => 0x2ddf5bdbbe7f000000000000000000000000000000000000000000000000000000015b80027f00000000000000000000000000000000000000000000000000001220a400010000000000000000000000000000000000000000000000000000003fffaeff558000000000000000000000000000000000000000000000000000003ffe007ffc8000000000000000000000000000000000000000000000000000003fffffd105000000000000000000000000000000000000000000000000000000177c002efaff00000000000000000000000000000000000000000000000000003af70af5eecd
  | 4, 1 => 0x2882005104000000000000000000000000000000000000000000000000000000177dffaefbff00000000000000000000000000000000000000000000000000001220a424418000000000000000000000000000000000000000000000000000000001a400034000000000000000000000000000000000000000000000000000003ffff57ffff200000000000000000000000000000000000000000000000000003fffff8abb7f000000000000000000000000000000000000000000000000000000000024408000000000000000000000000000000000000000000000000000000000a4000100
  | 4, 2 => 0x2ddf5bfffeff000000000000000000000000000000000000000000000000000000000051067f00000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003af60075ec8000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffff8ab93f00000000000000000000000000000000000000000000000000002ddf5bdbbe7f
  | 4, 3 => 0x244080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002442ff00000000000000000000000000000000000000000000000000002ddf5b8aba7f00000000000000000000000000000000000000000000000000000000a400010000000000000000000000000000000000000000000000000000003fffffa441800000000000000000000000000000000000000000000000000000177dff8ab9000000000000000000000000000000000000000000000000000000288200510400
  | 4, 4 => 0x7ffeff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002882007f56f200000000000000000000000000000000000000000000000000003fffffd1074000000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003af7ae80010000000000000000000000000000000000000000000000000000001729f52e518000000000000000000000000000000000000000000000000000003ffe007ffeff
  | 4, 5 => 0x3fffaef5efcd00000000000000000000000000000000000000000000000000002ddf515bbe7200000000000000000000000000000000000000000000000000003fffa47fffc000000000000000000000000000000000000000000000000000003faba47f57c000000000000000000000000000000000000000000000000000000000007ffeff0000000000000000000000000000000000000000000000000000177dffaefbff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffa44180
  | 4, 6 => 0x1220a4244180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000000540a80a80d00000000000000000000000000000000000000000000000000003fff5bfffeff00000000000000000000000000000000000000000000000000002ddf5bd1ae4d00000000000000000000000000000000000000000000000000003fffffaefbff00000000000000000000000000000000000000000000000000003fffffffffff
  | 4, 7 => 0x5100003200000000000000000000000000000000000000000000000000000001ff80037f00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffff57ffff200000000000000000000000000000000000000000000000000003fff0afffecd00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffff57ffff20000000000000000000000000000000000000000000000000000177dffaefbff
  | 4, 8 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffffa4ebcd00000000000000000000000000000000000000000000000000003fffffaefbff00000000000000000000000000000000000000000000000000003fffffff57f200000000000000000000000000000000000000000000000000002ddf5bdbbe7f00000000000000000000000000000000000000000000000000003af7aef5efcd00000000000000000000000000000000000000000000000000000508510a103200000000000000000000000000000000000000000000000000003fffffaefbff
  | 4, 9 => 0x177dffae53f200000000000000000000000000000000000000000000000000003fff5bfffc8000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003af7aea4ebcd00000000000000000000000000000000000000000000000000003ffffff5efcd00000000000000000000000000000000000000000000000000003ffffff547c000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000000000005bbe7f
  | 4, 10 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001221a42443c000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fab517f56f200000000000000000000000000000000000000000000000000000000007ffc8000000000000000000000000000000000000000000000000000003af7aef547c0
  | 4, 11 => 0x3fff5bdbbe7f000000000000000000000000000000000000000000000000000000550a80aa4d00000000000000000000000000000000000000000000000000003fff5bfffeff00000000000000000000000000000000000000000000000000003fffaeffffcd0000000000000000000000000000000000000000000000000000288300510640
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 605 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 605 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 605 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 605 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 5 => 3
  | 6 => 249
  | 7 => 115
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x562609a6417c5e0b32ab05a8
  | 6, 0 => 0x2b42fd002ad82ba329f9f12b29b5cb38293a4a2328d427a82629066925c76fe9253f8be525093043249e5ee6237bfe7b22e7c9ee223769d3217ea90520f0ba561fcc26941fbbaa661ea65d111e8569621e377bea1dd2e05f1db48e521b30be7f1a9951631a3d0b5f1a15fd5119b9c8681951eec819264f94178028051658ec56155c3de514c746c714498cb911465b4811418fe4105e17d50e96301c0d7be6840d0994b80ce919930c5be1980c12d1f90baab2fc09296fa10927ab92088b9c37075016a506a5dad80644bf3306259b0005ecc2ee05eb7938058d1e990467551603c846100330b3530306fda90253d81a01d92c6d017ce86501766d810035ca78
  | 6, 1 => 0x64f83f646356820c618ea79e618359c860956ca7600d32ae5ef5b1065e199a5c5e1792275d3edab75c173fbb5a2cc3f4571cea8357050dfa564bdcd355e2737254b718e25416fb6f53334e99527c9356509b8e21506d52fe4fce462c4ccd68b54c70991f4bfbcd8a4b8302974b225d2b4aa4fd714a5fc91149ee7a49482f81774817ca0d46f8474e46c1b2c845701e22446a564443bcb8cd43b89a5d424e82534242c99840fb2d0a408a0596405b72513f313b653da13db43d7b1e3a3d4cb9023d3209773c3ea6853c394efb3b305b483ac6befb39b36bea3741517d371fff31344e166f33c6beda336f124e31180eb22da362162c5785802bf0eb492baecc1d
  | 6, 2 => 0xaa014fa2a99d6bb8a99125dda85bc329a62bfff7a39ac362a2d58b6ca190249aa1745b989c9ea1b19c79378498210bea97f220639794217297557c88902d5b0c8f7e12498f2338a18f1d7bc08ecc3bc28e6a85208e2278f18d7742728cd7daf68a7a9a9d8990c85b88d6051288ad1ada84689b4d83c714aa8341e6cc8338497982843189807da9b37e2ece907d35861679265e9d78b944807854385f784054757838b0777751c4e176c3c04676b1e2327603a2dd744fee3073fbe2cc736c3eab71fee3ba6ff442ca6fa458616ed9c95b6e4243826e37ac586c375dea6a498d1169f194fb69904ec9684ea6b86817ae0e66ea28f066c490a26624a083650679ec
  | 6, 3 => 0xffe602bdfd373359fd092d12f943fd5ff56a71faf36d449cf1d10e6fef6b2279ee12c54dea6be848e6527f1ce59a4bdce4db98e8e458c67ce41fa419e2295a12de3480bcdcc9e4eed78489b0d69b579cd11892cecfd6e79ecfd29977cf2c69f5cf171212ce3e72c4cc7cf22ecb7a0fdfcadec611c8b74ff0c7e07e8ac7c08386c4374b3ac16c8c4cbfdf6e4bbdbc8780bd15572dbcd4bababc2067d6ba5fe039b9653685b95247afb6db8a70b68c65c3b6142983b574c2ceb55ccfa5b39e9083b25bf2acb0cbf90fb03b1c5fafd73875af81c9c5aeec9bcaad209d4facd99b96ab94a992
  | 7, 0 => 0x603fd0126001d5a75eec2d245e4f53365e4e7aea5ab5abb15a24f22f59bf3e1358871ddb55e7a0d652e2f8d7526f455b50d632f74e31041e4d8180284cfebf194c6505a34b8b4c2a4b550f71479295b94704685f46d95771443331984125de8a40fd5c89400015073f1911403cd4cbae3c05e1c63bbd9fd83b9517d9375c328c36c151b13578c84e2cbbaac62870b3da264ce74e2563fe1925029ba32358f6eb21da3c201e08fcca1dbf2e791c91f0b51adb282019570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54126595bb122bc8a9116ab8e31044ef600f52f7e70c0c577e0ae68dfb07f8bba505a02dba03490f6b0346c6ec0122554d
  | 7, 1 => 0xfba0a51cf9554771f31b7ab4f29bf981f05ab396eee8ad45edbd194fe8f3ed30e3412cc1de7c5035ddc8da88db4ac3add7ca020fd71460e3d2b37aa2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14be01f3a8b6e02c80b0316723afe37ca7a86c13e6a6ea9da8a5937c4ea5312b42a3bebdf8a0e18795a07a6a939dd97e9594ffe11f938d511f91869cbe911bcb6185cf5b4385a3bc0f7dc3c7c377d5519e77cffac56f1f7e7a6986998d6724e6de639e21dd637ad31761279f2a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x100000000000010000000000001000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000
  | 6, 1 => 0x10000000000001000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000
  | 6, 2 => 0x1000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000
  | 6, 3 => 0x1000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001
  | 6, 4 => 0x1000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000100000000000010000000000000
  | 6, 5 => 0x10000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001
  | 6, 6 => 0x100000000000010000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000010000000000000
  | 6, 7 => 0x100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001
  | 7, 0 => 0x10000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000
  | 7, 1 => 0x10000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001
  | 7, 2 => 0x1000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001
  | 7, 3 => 0x1000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 60 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_432 : ∀ i, 432 ≤ i → i < 445 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 445 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)))))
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
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1272 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264)))))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 633 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 633 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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

def target (x : Fin 6 → Bool) : Bool := (16753575885428263040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75803__k10_aux

theorem PEqualNP.Outside.V_meta_75803__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16753575885428263040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16753575885428263040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75803__k10_aux.upper, PEqualNP.Outside.V_meta_75803__k10_aux.lower⟩
