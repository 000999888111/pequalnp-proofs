import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128536__k10_aux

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

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x38883888f000f00038883888f000f00038883888f000f00038883888f000f000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbaa8888ffaa0000bbaa8888ffaa0000bbaa8888ffaa0000bbaa8888ffaa0000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3baa3888ffaaf0003baa3888ffaaf0003baa3888ffaaf0003baa3888ffaaf000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 35), (4, 12), (5, 13), (6, 14), (7, 15), (7, 39), (8, 12), (9, 13), (10, 14), (11, 15), (11, 43), (46, 14), (47, 15), (33, 35), (34, 35), (36, 44), (37, 39), (37, 45), (38, 39), (47, 39), (40, 44), (41, 43), (41, 45), (42, 43), (47, 43), (46, 44), (47, 45)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 11, 46, 47, 33, 34, 36, 37, 37, 38, 47, 40, 41, 41, 42, 47, 46, 47]
def r2sG : List Nat := [35, 12, 13, 14, 15, 39, 12, 13, 14, 15, 43, 14, 15, 35, 35, 44, 39, 45, 39, 39, 44, 43, 45, 43, 43, 44, 45]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [51879699287052]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 15
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe8494910
  | 3, 0 => 0xfe41d905f7ce398cb698788c8026c6a074c9bd2a3bdb4eda2d95c3a02bbe3cd7
  | 4, 0 => 0xfe99049cd3586cbec8d17a88bce5307d879bb9887899b8b76ac41b396a542d7d45ccfe263f2033d53b0042e2348ca3692d95c3a00cfa21e30cde8fd6
  | 5, 0 => 0xfe99049ccec1e1d57bde9db26a542d7d499cf9b33bc75c353b576e791016d69b058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfaaa0000faaa888800008888cccc00000000aaaa0000aaaafaaa00000000cccc0000ccccf0000000f000c88800000000
  | 0, 1 => 0xff000000ff00f0f00000f0f000ff000000ffffff0000000033330000ffff5555000055550fff00000fff888800000000
  | 0, 2 => 0xf0f00000f0f333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x202
  | 3, 0, 0 => 0x916612a8ca44984a83384a61298c25218c223
  | 4, 0, 0 => 0x604444604a446044a47b8a846088947b8a64704a447b8a4461c2246049047b88b47b8aa4004a437148d4604464
  | 5, 0, 0 => 0x60444463c448ab1ee24140f71488c7b84656382222b1ee11158f7148ac7b84a5
  | 6, 0, 0 => 0xc7b8445
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xed67d6b42058c7c62c0056b36b5ed67001e317ce7840c007081800
  | 0, 1 => 0xff03f81c3e60f803f01fffff8000e74ffea5325287bf3ffd081000
  | 0, 2 => 0x7833e0873a0c6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffe6b5d8c4d6b210def76b5fffc8426b5fce7294def1ad6421
  | 0, 1 => 0xfe53fbd97e6ff806b010fffe421ca537bc8422528d6b2109ad6421
  | 0, 2 => 0xd03200e5280c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 17), (3, 19), (3, 35), (8, 24), (9, 25), (10, 26), (11, 27), (11, 43), (16, 17), (16, 24), (18, 19), (18, 26), (58, 26), (33, 35), (33, 49), (34, 35), (40, 56), (41, 43), (41, 57), (42, 43), (48, 49), (48, 56), (50, 51), (58, 56), (58, 59)]
def r1sG : List Nat := [1, 3, 3, 8, 9, 10, 11, 11, 16, 16, 18, 18, 58, 33, 33, 34, 40, 41, 41, 42, 48, 48, 50, 58, 58]
def r2sG : List Nat := [17, 19, 35, 24, 25, 26, 27, 43, 17, 24, 19, 26, 26, 35, 49, 35, 56, 43, 57, 43, 49, 56, 51, 56, 59]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [64021757171729]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa77fe47
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000c0c0c0c0c0c0c0cf0f00000f0f0000f000f000f000f00c0c0c0c00000000a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe001c89ce6f80f8063c43e39120000660d7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc1094abce6faafbdebc6be29541095ee5d7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
def pairsG : List (Nat × Nat) := [(1, 17), (3, 19), (3, 35), (4, 12), (5, 13), (5, 21), (6, 14), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (9, 13), (9, 25), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (46, 14), (47, 15), (16, 17), (16, 24), (18, 19), (18, 26), (20, 21), (20, 28), (22, 23), (22, 30), (58, 26), (62, 30), (63, 31), (33, 35), (33, 49), (34, 35), (36, 44), (37, 39), (37, 45), (37, 53), (38, 39), (47, 39), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (42, 43), (47, 43), (46, 44), (47, 45), (48, 49), (48, 56), (50, 51), (52, 53), (52, 60), (54, 55), (63, 55), (58, 56), (58, 59), (63, 59), (62, 60), (63, 61)]
def r1sG : List Nat := [1, 3, 3, 4, 5, 5, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 11, 46, 47, 16, 16, 18, 18, 20, 20, 22, 22, 58, 62, 63, 33, 33, 34, 36, 37, 37, 37, 38, 47, 40, 40, 41, 41, 41, 42, 47, 46, 47, 48, 48, 50, 52, 52, 54, 63, 58, 58, 63, 62, 63]
def r2sG : List Nat := [17, 19, 35, 12, 13, 21, 14, 15, 23, 39, 12, 24, 13, 25, 14, 26, 15, 27, 43, 14, 15, 17, 24, 19, 26, 21, 28, 23, 30, 26, 30, 31, 35, 49, 35, 44, 39, 45, 53, 39, 39, 44, 56, 43, 45, 57, 43, 43, 44, 45, 49, 56, 51, 53, 60, 55, 55, 56, 59, 59, 60, 61]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540873243660]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 34
  | 5 => 453
  | 6 => 895
  | 7 => 433
  | 8 => 31
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfed0785bfcfbff64fb830cb8ee2c1ad7eb81a682e9be1705e8d40797e54e77bfe072e80ade4f22e8d9f2d61cd7119560c025ea9fb712dd46aff7ce78a924cfe6a19f95c98d0b13808b35ebca848ebc22843469796c008d296ac3b8d3690bb79666fcb92a5d5f9fad5372d1333d2ec61a3d12a70f3790432b181353dc15193f8211f0758c0f5879fd
  | 5, 0 => 0x248969c22475481c244fa6f02426ef9223fff5ec22e8246722d2df622260db28221da97b2131d7c820cfc43b2046f5781fc800201f5c562b1f38cd661f0c1dde1ed268171e28cb991df078ee1d70783d1d6ee05b1cd3bb511cae865d1cae58c31c0231261bb0b3371acf3be619421b9718dbc1b51853aa5117d1c26e178c8c4b1714df2616d5bbbe168d95e7161dd2ea15b39e9413eec948138910ea10b6a27c109d80950f5238c10f42cab10f0d82a00e8653cc0cbc6b910ca3b5de0c92712e0bb9470a0b60a93c0a02ea5f09fac54b09f24efd09e6cb5406f786ca062fcd3c0464677004284f7e03f590aa03d0de46039e226b01ad567e0134e704003d8f9e
  | 5, 1 => 0x458a1eae4556117c450204f844aea2a443fe726c43c01631439b597f4276f6234264fed7419d55f2415c237840e7e1204055ecff3ff02e263dc489653d86798a3d2ec61a3b2a01853b1c6fca3ad74ef43a1110ac38ea1b463893d60c38776d80377d550c377c4b013753dc85369ef9ca3642e2ba35ff148833b2eb74336a3785322ef2b531e92a7e31d96142316e1dca30e2d5f830dad80f30ccf7fc30c3d199302783803006e7e72f492a892ee1e2b32e1261992d4a9e262bff79752bce123f2b7c1b9a2acbb4892aa5ad582a8cd2642a7841d82a2f377c2a0b2cf1295ab8a628cb2b66285a985e26a28127267e48cc263001a7259ad88924c0844424af06f6
  | 5, 2 => 0x660ecd4a65aa94b56593b1fb64ea0d1d64523a7c64254e356419adf163ec679163bac44463ac085263930427635a48fe625b80cd6242b8bd5edadd255ddb2b935d8af3465d595e715c93404c5b1071225af4a2965abdcb5c5a877b1759df37c559c6f37f59714c7b593487ff58c94df357bc70a05718ef14561aea92556d880a5545fac75533d24354fb251c54303c6f530de0eb53011ab7526d9eb0524b94395207e65251bc995a515b9adb5157ced750ad384c503ae0834f9ddb894e7ca4494e7814ca4d5268a64d3725ea4c0c92a04c0afabe4ba9d3944b4a11e84b24b0624b0650ae48483ff447a3698846dd18494670ba2a46253e3245e954194598fc47
  | 5, 3 => 0x8bcbd7bc8b440e748ab01a6c89d0d0b689ac19058923957a873b930e87166145860a470685bb727784a4139a83ebe7178236c4217fd8de207fa500147f8d00ce7f6e8cfd7e2a11e17dd8d3c47d49c7607c8685b47c7c361e7bee9fce7b72007b7b33beb67ad5456179f1cba27970d6c878acd30877872f797761de5677494b4c771d970d770d76e776d14ff574a838fd74a6c3a27442b1987409c699738ad9537317af4471af0ab871591c80714d942e70cb86306f7cacfd6eeea65f6ea658e86e6944d56bfa7d6f6b779ded6b76060b6afd64d16ad1bd286ab5ac0d69b7d8e769b128686992f1fd68b53e3868ae0ce467b7941267a393a867253bc5665ac058
  | 5, 4 => 0xad470c4face81a3dac64202eac55624bab660281ab23472da91796d2a8c1ac9ea88ea0c7a8248e7ba7ba86aca79e67a1a74b6322a72cf05ca616dfeda5fc8c62a5c6a7a0a4f2f727a4b14990a438fb83a4221042a4200beba4128763a3de855da3a92bcca25be79ba1bb3eb8a14931a0a0b57d119fc3bf0a9f4817279e273dcf9db8862e9d81af219d4451919c1855a09bba8efa9acd24079aa9530a9a439aac99bd0b2a99016b6a98f3cd9c9750e04b964f65a495f5583e95e7f9779597ae63954fe52e93edf55493ec5d729399a0dd9374d1e693092aa891560cc290ca69a18ffdd61a8f86396c8f2ab81f8ed127688d925c3d8d7a59408d0aecaf8c85c212
  | 5, 5 => 0xda972b08d94b3424d9275e68d9061dfbd6d32b41d66e226cd65b0165d5d585b5d5c5edd4d5a1ebd1d3173294d289b3b0d155307bd104f82ed0f8af8bccdfc7f4ccdbe817cc327613cbb14f5acba49ca0caeb1b5fc9f2ae8ac8bfffafc85730fdc7a26ae2c76d07bec72d936cc62589fdc600d023c4f49b3ec36c56dbc324f4e2bf84ffa6bdfe91c5bdf418e2bd77cb71bd52f314bcecba6ebca8e749bc66d130bbe2dfa1bbbac8e9bb879e4abb003f1cb8d01664b8a3b440b80b9adfb76c725eb72ba870b5ee6afab5c9b896b5a82bdcb55d9dddb461e608b4601447b3b1ba65b0848ed1af6e1f7faf0e3d34aef15ee2aedf6f27ae459155adf80b99ad809aa2
  | 5, 6 => 0xfc993890fafe1519fa8888a1fa3b41c9f93a11c0f8e89f04f8712948f81e1882f7b0a1b0f7803f20f5c1ac5cf59173adf534160cf523ce97f2e0bb70f29e750df2308fcdf1e90876f1956ac3f07262a9f0630d4bf023e706ee655442edd7bdf2edc58566ed8d129ced4f3cd7ecdf087bec86ba3bec4e3bbdeac35034eac1aa12eabe81d2ea8770f1ea00b4f9e944573be906b531e7966c3ae70d762fe695c0b0e6184a4de615c335e5553b9de54f490be537c099e4c79916e4c0a88ee231674fe22d262ae1f51b04e1f38322df28fc4bdef00af3dec499d1de429472de2f835bdd31ddcfdcdd02f7dc538ca3dc2ee7f1dc2811ccdbd7794bdbc326f9db0c4c0c
  | 5, 7 => 0xfea5eb9afe43d8b3fe056cf0fe03d50efdce71ea
  | 6, 0 => 0xd3c50b30d3259230d2a11440d28782c0caea4b60c76b2fc0c65e2710c5be1980c42c18a0bde0f070b8161930b3a14b50b3452190b29ade30aef7d190accc1e50a98adaa0a85a7150a02ea5f098a0e81097f425509620eff09230a81090ca4c608d4942408c0717608b2fe6107fe25ca07f0940f07b059160766625a071ebcc606de02a206a5dad8068b2e440684a5df066f3c0f05f3a13e05eb793805e6460405bcd5dc058bb6e5058566980567fa5104f2c66004a70f5f04a185c904446e89043d2f150435b541039fbae70321e572031706ff02f971ff02d338cd023fab9401766d81011b5cc600cc52f700870fb9008118d0007eb3880011387b0010041b
  | 6, 1 => 0x1cdca4e31cb356241c0015e91bb0b3371b4bbe1f1aa585c61a5cf2ff1a16c326195c62441930d8ba19251818191e9ec31914119e18daa2e418917f94186d7746184b91ca17f8d4a717b15448178c8c4b1789bd0c1746a36f173fcca616d88603166d087c1658ec56164143bf1633984e15a1e513156a170714a7d965145e7f4913b13c8e1344de6f133cbb75131b9fca12b7be21126d208c120cd6ae11c71d0011b98b451182c6e9117f96bc11755fbb11095fa210fafe6d10ef39b010be6719108dfb0010884cf40fb0eddc0f97bb250f86f6e30f323d150ed4dee30eccb7400eb4fd1e0ea83cc00e769f680e49ffdb0e0dbeed0d8687440d8147990d4b5982
  | 6, 2 => 0x296764912943bd7e2942259c28ea4da228b9c5e4285367de2849052c279545952791efa1275b9f5c274a53c726aab89b26805eaa2675e936264570c0262f9faf25999f732556479b247f7be2246f06e02426ef9223868f5122e8246722e4e37422de64ca22abcb4422a9ae1b22a816392214890021f604ad21f40ce021d6d25821bc88db218691d3212acd6b20f4e66f20d8c76720d3d9322090380e20621f252031019e2014b884200c227c1fe205301fbbaa661f8d533a1f847c961f7df05c1f76c01b1f4a28031ef4dbbc1edc0a971ed2190f1ebc31421eae35bc1e90bd9f1e487d5e1de8a87b1de01bef1d88e1d31d815c911d6ee05b1d62fcac1d0f04c8
  | 6, 3 => 0x3798d039377da855374897ec372dec08371fff31369ef9ca3672a2a7365be243363e5dbd362799a63621d99635823129356e6b02353a4a5935389f973508e32634eea3f0341e4a89340c055d338dc01b3376f89933639ec4332ee49d32e2f18f328bae7a327eb8fa3259f5fe323613c132130d4031e72f5931be3162316e1dca310d147d30edd23630c08bd6306609ba305a44fd303ee06c3022ec312ff9064d2f2fa5122f16dd022f039f6d2eb569e02e70df342dddf23f2ddb3bc92d7f860c2d7eac952d61793f2cfd4cb22c18000d2bf0eb492bc58af82b2f56602ae868082aaf4fd82aa5ad582a9f5d662a5454652a1bc29f29cb8a52298caa25298c1c58
  | 6, 4 => 0x45d63c984557a46444f5d81444c848e0448e9c83441e71a943f1bb5243ea872f43cfd02243b89a5d43a5743a43a3c9004391de8d4389e25842d567a842b48aa941f959c141dc42dd41ba2085417c5d42417ae7e7415b73494155c9d140e28a1e40c1bd3940617921405d83e2405380cd3f4b285f3f3d9bc83ebf5c103e8948e43e832efd3d7d0f9c3d75f3c43d50159b3ca896f23c47b0303c394efb3c1e40083bcc4b8e3bc2caa43bbd3abf3b8728983b8623143b7aa2a33b7a7d2d3b3a508c3b39d37b3b1c6fca3aefc9ab3a89830c3a7feac33a4ffc3c39d2be763952b44c389f11703870a9b1386ec4ef38132deb37fc8ae137e0d95637d1891637b69d17
  | 6, 5 => 0x57f05d175710933d56ca673256803d4a556d880a555645e854791a405457b0ed54351c9f53e8ec6f5391b86c528bbb4951dd5c7f51c5c2db51bc995a50fcb6f250e4aaa6509b8e2150383ce04fbdcc704f3d3c814f3d2be14f2ec0a04f2d25f44ed591294ec6e29e4e112ff04dbab2884d1090324d0123ee4cad02654c9e5ede4c95027a4c78e36f4bed799f4bd5d5044ba74d944b830b5a4b6f522c4b3060ba4b2d2a544aee24184ab096b74aaf9a9a4aacf8094aa6e2144a19000849c6b09749505a6348c7326148c2c413485c1743481af57147be732b47bdd13b47a969a6476239784717e5ee46e0545d46baa88346a2a93d468ba96c45f52ae245eb319d
  | 6, 6 => 0x67a1484c6725c4736717bef166ecb4b866a4b71466685213665ac058664b5faa65d58faf65c7f1e165aa94b564f83f6464ef0a7e6452eb0d6412729763e0f03863d51d036383c83263444f3b62fce9da62d8cb5d62bc1dbc626bd2a8624072f5623c6242617feb5d6130f73c6107178460c081b7606dc522602cf47e60297d0c601713d95fc96c595f16df6a5edf21cb5e7f55035e67ca945e61b8405e5c21de5dfe856f5d9e8de65d915def5d0b00ad5d03b9ec5ce81ae95c70547a5bfedc645bef837e5bce5bc35b9174b95b78285e5b45a6f85b1071225af5168c5a877b175a395d3359f327c159e1e4e459cbf0e059245b2e58814a3c582e775e581db4c9
  | 6, 7 => 0x79e743ee79e2078079bc3e82792986907928b149786dc40377b733fd77b4cbb1774ae32e77494b4c76bb8fd3767b9e8a7635727f75d3e5b9759e1ba874f8b2c074a1e06674964311748eaaf174867f457477455b74728be674293844741f876773b91fc1736c3eab73241c6272eb043272d87a3472d0b0a77244ecfb723ff342721dd9db71c7d0b271856dd5717dd9f67150c563714ed3937130ce2870f57a3e70531e6f6fecf3326f88ac4c6f31bd816f300be06ed02f1b6eb410106e8f62fd6e3726e26e31edeb6e13b8366df032966db546b16d89a1566d54f5796c1c3b6c6be3eebc6b75322369cad66768bf569668bb602a689eda76681ddbe9680102c4
  | 6, 8 => 0x89f99f2b89f2d53c899d1ab4897d0b8e89694858896611f2892fe56d88b703e6888a4536884ccd3487e6ed1d87997d83863ca6a3862eae4f85de10cf8577d885849041f4848a74c8847e797f8479c857845a15cb83cb685e83c8d699837590b2836e7970836c3f7c82e41c9182c28f3f82b16c3582771924825b8c1e824ee3cb824851608232c4c0820a4fa28208b7c08182b7598103242c80e86ade80a2987a805b184580383f3b7fda48b17fcd25657fca1c1d7fb95caf7fb76ace7dd02c097d58b3167d1d703d7d0413697ced81b67c6b304c7beb88da7bceeb037bb3936c7baeb68b7ba061757b113dd27aec6f237acc2fde7a9e70a17a05332c79f9780b
  | 6, 9 => 0xa0edb7bfa0a768979fe030f49fc2b68d9f4817279f2467fc9e271abd9dd91c739dccd3d09dc4f2209d70a9d49d0621409cdb96439c36e8f49c33cacc9c24a0c99b8bfdb19b0f4a7d9ac821149ac6fcda9a9c282a9a3c86029a104a2199b00c5c99760a0899349fce986c9a729778f0db977621a49679336096689a06953e36a69516b0fa948c78079401b7b193ec5d7293e301ee93b63be6933fd0109309a0c392f9ae4292d67fed928f27af9132dbff9101872b90e94d1690e8e5439060858b9057ccd6902d5b0c90285dab8f658bee8f2ab81f8e433bdb8e26e5f78d7f28bd8d3b326c8cbec0d68c55d73d8c0b847c8af03f038ad2b60a8a7a9db88a34afee
  | 6, 10 => 0xb3dd60ddb3a3d2d4b369e4f5b2e9e77ab2a179deb2a00218b2295fe2b2230bc7b194ccd3b0d1ba7dafedb434ae9c1bfaae9a8418ae7a07f8ae231e9eadefbcc3ad86a1eead75e7d7ad2b6ba4ac86d0f3ac10d15dabe64ae9ab94a992ab768fc9ab52f45caaf7ad3daab60831aa832b7eaa5b4a50aa2e5e7ba9b862a5a9791970a927b0e8a8fc3611a89a1b07a8974b3ea890f89aa889f1eca803be05a7ba86aca7b0e629a76b4f4da72cf05ca70aed3fa6e386d1a6d7c214a69cbe3ea6768364a62f8c7da5da4240a5a499dba55d764ba5067f7da47ecfbfa43fdfb3a4374f60a3a81e18a3a74f86a31461a9a2dee76ea2a9a9faa25be79ba1600f88a11cda7d
  | 6, 11 => 0xc7bfce93c7a3a542c75cace6c6b93702c5e7a398c5be59adc581eb3ac5454d8dc484c5f5c406c3f6c3aee0ffc355415fc2f89dbfc2b74169c2483132c2008871c1f7f2dcc1ba9ae2c0cb1ad5c0b000c2bfb4dfb5bf84ffa6bf729952bf04b412bebd2cbbbe698f08be620193be3bf042be3b4e52bd73b301bd4686eebcf80b4bbcf2e36dbce99221bcd754cbbc3e4c92bbf4d41bbb9554cdbb397887baaf657abaabe237baa417eaba680446b9b41d7cb946383cb8ab1332b828a78cb8003918b7beecdcb792a617b73f3a50b6e3fc28b6def638b62e8f91b6187b80b5ee6afab5dad976b57afcb1b52d4e24b482ffe8b46a907fb461e608b45c8f06b3f122f3
  | 6, 12 => 0xe361ba2ce2de9862e2bd3497e2616bd3e24bfe7be2360009e1204fb3df6952c0def00af3dee76addded3701ade3480bcdc43c788dc2811ccdc16eef6db341548db2c04c2db13f58fda41df7cd9a8cf76d97a66f1d96a2915d91afd92d8b14389d793b2d9d728e4ddd6f31665d6d828a2d6cee990d667e130d6587320d3d21400d3ca8f6fd2919a78d283abefd2355385d155307bd1106dbad104f82ed0fc73c3d056097bcfd1fae1cf58bf81cf2a4cb9ce785afdcd0030facb7bdcaacb17fcf8cb0fec2dcb0b3919cad7f953ca8e2e37c9aabb83c8f9b161c8bfffafc8bf4a13c8a7e1a1c896cc9fc8903703c880478bc85246a6c84a8f73c815fd0bc80c58dc
  | 6, 13 => 0xfe2c1ca4fe03d50efdff4cebfdb6fa3dfdaefc54fd03f230fcd95d27fcba23bafbb606f8fb562a33fb54abd6fad792e2f8fed2edf8f623f3f81e1882f7f87e67f78373aef779d19df760f6a9f74c661df7003c3cf6d63872f6981e4af52ebca3f447528af3d51d2df376a56cf2e0bb70f1e90876f1a27ad3f1a05ed2f18dea47f1454ba8f0d41a31f0c1c55befa703a7ef34ff6decf91ba1ec9c2465ebb31ed4eb73117deb25403feb0d46f0eac49d33eac35034eaa527b1ea4304a0e9a7df96e9827d08e8e661aee884d77ce854bc93e801d7ece7ae4b3fe7a3602be7810858e5a19da1e48488cae460b090e3e963c0e3e204cee3dc4bb3e3b0eed6
  | 7, 0 => 0x19728323196939d2196926bf194d07b4191e9ec318bc18ae18b98c2018572f9f17b1544816ed244d169ad4dc1658ec56159b56a615303b8814c25be714445611141a2b17140ddc3213ec0a3313b478a2122bc8a911c9fc5911b98b45108cbea2106602d20f88aeee0ef521b50ecd7e060eccb7400e62c7b30de1f81f0db6ae630d95e17e0d8a4f090d359d660d31a8270c11c00d0b8bbf6b0b8161930b5d6d290a5133e10a4a180909d69a7109c8d28f0801277907852a5a0766625a07540f080626d8910544cdf60499b2c1046cf47e0451cc9a0402104d03be3f610346c6ec02fbbdeb02f5fddb02b51b8801dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x33ac4949333c7658332ee49d331f83ef32ba0bc3327eb8fa31c32ec331c2f66d315f0dca30a941483092a0e2301873803015b40f2fd10e1f2f1086872eb1aa0b2dadaeb82d6782ad2cfda1512ceb381e2cbbaac62c9d909e2b5379482b3beed92ad2a9b42aa9504829bc3f2e2942259c28a5bcb42862de5627e4956727c93ad126c74c0626b609292564f23a2563fe1925029ba324f1d90e24c4815c23bebf21237a559e2315feea225227cd2214890021f40ce0212bd53220bd10b42029837b1eb180c41de01bef1db36f6a1d7d6fd81d0c61251cdca4e31c91f0b51c1160c61c1150261c02e4e51b9b06e31b92f38f1b7dd38d1ae554351a2efa0819b15e68
  | 7, 2 => 0x4fbdcc704f85907a4f2308104f1c75a54d2f3c8a4cfebf194cae6cf64c9baf514c95027a4c8d80f44c50a0f34c1adfbd49d837ae49c137dd48bfad1f48a30f484864ec2d481af57147e5621747c09368477294e646e757da46d9577146cd9c504541e848448b58424488eff64433319843cfd0224389e25842a809fe417604ab4133469f40fd5c89409f8ab4408d44064027bccd3ff9b6cd3f1911403eca17bc3e51fe3b3e22f7d83d4b1aee3cc117773c5cd0913c47b0303c394efb3c2d8a3e3c05e1c63bcc4b8e3ba453603b8c25f93b8834553b0612303a9cdd1a3a2919be38b81301386dc675384956683672a2a73661bf2535db2393358f846f34bd92e3
  | 7, 3 => 0x740114a17278be20721ea4eb71e530e771e3fb21717dd9f6711403f8703428a26f300be06f1f7e7a6ee55b736ed02f1b6e13b8366d7b8cdc6cb455396c96dad26bf88c416afb3f026a801d6969da4585690b0d3968f8c50e68bb602a686021f667e36ec2679e3ab8679b211f6722ad00665ac0586650e12d664a2e4d6608c4136540beb7644d152062125aeb60c081b7608a602b602cf47e6013f4555faaa4325dbd09885d017f515cfc81f05bfedc645b1760205a0f56b157c463485756509b56713ef9563d6c9d563a36375391b86c5310cae852fb438552e2f8d752c780f052b23514527d3daf5164663951529dc4512e3a10509f8ca3509cfade50429db5
  | 7, 4 => 0x9972845b98d247e0985000ef9839f57d97e41072967edfc8966e67f0956af0e495546bd0950e425494ea21509492ddb29477c98792560f7f9244de839242763790e8e543902d5b0c8f8b65ae8f3934cb8ed4acb68d8425078c0b847c8b3625d88b1d15ca8ae474e18ac1d328895dd9a188c8f860878389bf868841c1861a5c81857f377785203f7884fccbd184135e9583b8206d83b31a7d831991368302b3d6824f20f6824ee3cb8208b7c082017269813e6f728130b34b80b185228077f7197d0413697adb1b247ac3e1087a05332c79ff8fe9795af53878e4f5a277cbd18277b733fd772f6e95770282c076abcfae76a6ae13764d3db575a33707748eaaf1
  | 7, 5 => 0xcbd6d1cbcad7f953c9d81675c9ad816cc98e47ffc82a4e78c7abb727c762f157c58557c3c5825014c4cca2acc2b74169c169a7a0c11b76cfc0cf08e9c0a94172bebd2cbbbe769f18be620e8cbab4727ab9653685b7f96484b7794bf6b749d50ab62e8f91b4d5fc31b4552c9db40748eeb275c1e6b1838f47b158ad0fb0bd8805b0b62913b0b06ff8af359018af0a244eadf473f8aba7945fab768fc9ab7128a0aaf7ad3daabb0592a8fc3611a8845e94a83403ada64e8b36a5ef21d7a58567cea55b949ea467d71ea3c73aaaa3ac4ce7a32c9765a0e187959f57d0349e2954c09de491ff9d0621409cbc2a849c33cacc9bea8a5f9b4c7f429aa7bad899d4553f
  | 7, 6 => 0xff0a3806fee73185febb539efa359d84f9b6ab8bf8ec2452f899af3df8037aa5f72878aaf61649e1f46969daf3d51d2df3544d99eee8ad45eeca28f2edacebaced36436aeac35034ea4304a0e9877a69e884d77ce78c552be5f93c5de5f2c308e48488cae366f81ae2760958e010dfbadd5c7139dc06615adb7c6105db2c04c2dae1e332da1f7dc7da067d68d982c8fbd916e5cfd7fdd228d74f21ebd65b2656d6363344d5f72ec6d4b5a9d7d43a869fd35f5289d2c7c583d111535ad0e21cd5cc9e6016
  | 8, 0 => 0xf61649e1e5f2c308d43a869fc68acfd0c0a94172c02871deb749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959cbc2a849437159c8f8b65ae8302b3d677cbd18269904ec95dbd09885d017f51481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa8888888800000000ffaa0000ffaa00005555555555555555ffff0000ffff0000f000f000f000f000cccccccc00000000bbaabbaaffaaffaa
  | 0, 1 => 0xff00ff00ff00ff00f333f000fffff00033223322ffaaffaa33333333ffffffff0fff0fff0fff0fff8888888888888888fffa0000fffa0000ccddccdd00550055
  | 0, 2 => 0x33003300ff00ff00a5a5a5a5a5a5a5a533cc33ccff00ff00ffee0000ffaa0000f0f0f0f0f0f0f0f066666666aaaaaaaaff00cc00ff000000aaaa8888aaaa0000
  | 0, 3 => 0xffaaf000ffaaf000f00ff00ff00ff00fff00f000ff00f000cc88cc8800000000ffaacc88ffaa0000ffeeccccffaa00009999999955555555ffffccccffff0000
  | 0, 4 => 0xc3c3c3c30f0f0f0ffaaafaaafaaafaaafffff000fffff000f555f555f555f555ff00fc00ff00f000cc33cc3300ff00ff55aa55aa55aa55aaccffccff00ff00ff
  | 0, 5 => 0xffccffccff00ff0033330000ffff000000ff00ff00ff00ffccccc0c000000000cc00cc0000000000000033330000fffffffcfffcfff0fff0aa55aa55aa55aa55
  | 0, 6 => 0xf0c0f0c0f000f000ffff8888ffff0000ff00ff00ff0000000f0f0f0f0f0f0f0f55555555aaaaaaaa0000ffff0000ffffffffffff00000000cccccccccccccccc
  | 0, 7 => 0xbbbb0000ffff0000fffff0f0fffff0f0f0f0f000f0f0f0000f0f0f0f0f000f00ffaaffaaffaaffaa0f0f0fff0f0f0fffcc88cc88cc88cc88c3c3c3c3c3c3c3c3
  | 0, 8 => 0x4444444400000000f0fff0fff0fff0ff0555055505550555ffffc000ffffc0000033003300ff00ffeeeeeeeeaaaaaaaaf0f0f0c0f0f0f000f4f4f4f4f0f0f0f0
  | 0, 9 => 0xffff5050ffff50500f0c0f0c0f000f00ffffcc88ffff0000fa00fa00fa00fa005500550055005500bb00bb00ff00ff00f0a0f0a0f0a0f0a0dddddddd55555555
  | 0, 10 => 0xf5f0f5f0f5f0f5fffffeeeeffffaaaaf0fcf0fcf0fcf0fcaaaa8888aaaa88880f0a0f0a0f0a0f0aaaaaaaaa00aa00aaf0f3f0f3f0f3f0f3ff44ff44ff00ff00
  | 0, 11 => 0xaaaabbbbaaaabbbbaaaaaaaaaaaa0000fff0fff0fff0fff00055005500550055b0b0b0b0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0fff0f0f0ffffffcc00ffff0000
  | 0, 12 => 0x5555555555550000a0a0a0a0a0a0a0a00505050505050505ffff00ccffff0000aaaabbbbaaaafffff0f0f0f0f000f0000f000f000f000f00555577775555ffff
  | 0, 13 => 0xaa00aa00aa00aa00fffffc00fffff00033333333cccccccccc33cc33cc33cc33fcfcfcfcf0f0f0f0c0c0c0c000000000aaaaaaaaffaaffaafafafafafafafafa
  | 0, 14 => 0xff88ff88ff00ff00f000f000f0f0f0f0ff0cff0cff00ff00f0f0f0a0f0f0f0a0f0faf0faf0faf0faf0f0f0f0f0c0f0c0ccc0ccc000000000f0a0f0a0f000f000
  | 0, 15 => 0xf030f030f0f0f0f000003f3f0000ffff00f000f000f000f0f500f500f500f500ffffc0c0ffff0000aaffaaffaaffaafff0fcf0fcf0f0f0f0f3f30000ffff0000
  | 1, 0 => 0xffff4444ffff0000ff00fa00ff00fa00ffeeffeeffaaffaaffffff00ffffff00cccccc880000000033773377ffffffff00ff00ffff00ff00f0fff0fff0f0f0f0
  | 1, 1 => 0xfffff0c0fffff0000000ffaa0000ffaaf0f0f0f0f0a0f0a05555444455550000ff00ff0fff00ff0ff0f0f0f0f0f0f0003333333333333333ff330000ffff0000
  | 1, 2 => 0x88aa88aa00aa00aafffffcfcfffff0f0ff00aa00ff00aa00fffffcccfffff000bbbbbbbbffffffff22222222aaaaaaaaffff8800ffff0000ffffccc0ffff0000
  | 1, 3 => 0x33ff0000ffffcccc888800000000f5f5f5f5f5f5f5f55050505050505050ffffffccffffff00ffff0c0cffff0000aaaaa8a8aaaaa8a800aa00aa00aa00aa
  | 1, 4 => 0xf300f300ff00ff0033ff33ffffffffffaaaaa8a8aaaaa0a0f3f3f3f3ffffffff30303030f0f0f0f0f0f5f0f5f0f5f0f500000fff00000fffff33ff33ffffffff
  | 1, 5 => 0x555555555555ffff77777777ffffffffaaaaaaaa55555555ff88ff88ff88ff880f0f0f000f0f0f00000077770000ffffff0aff0aff0aff0afaaafaaaaaaaaaaa
  | 1, 6 => 0xccccc8c800000000f0f0f0f000000000f050f050f050f050ffff0000ffaa0000eeaaeeaaaaaaaaaa33ff0000ffff0000ffffc8c8ffff00000f3f0f3f0fff0fff
  | 1, 7 => 0xff00ff00ff00f00077770000ffff0000f0e0f0e0f0a0f0a0ffffaaaaffffaaaa0f3f0f3f0f3f0f3faaaaaaaaaaaaaa00aaaaaaaaaaaa88881111111155555555
  | 1, 8 => 0xffff8080ffff000055ff55ff55ff55ffccddccdd00000000aaaaaa88aaaaaa00fffafffafffafffa000f000f000f000f00cc00cc00000000f0f3f0f3f0fff0ff
  | 1, 9 => 0xccc8ccc800000000ffff0055ffff0055ff55ff55ff55ff55f080f080f000f00000ff0fff00ff0fffcccccccc33333333f0f0c0c0f0f00000030303030f0f0f0f
  | 1, 10 => 0xc0c0c0c0c0c0c0c0fffffcfcfffffcfceeeeeeeeeeeeeeeeffffffcc00000000fcfcfcfcfcfcfcfcfffffffff0f0f0f000ff00f000ff00f0cccccc0000000000
  | 1, 11 => 0xcccccc88cccccc88ccccccccffffffffeeaaeeaa0000000000000000ffffffffffffffffffccffccecececec00000000ffffccccffffccccffaaffaa00000000
  | 1, 12 => 0xff00ff00aa00aa00000000003333333300000000f0f0f0f0f0f00000eeeeeeee00000000000000ff000000ffcccccccccccc0000fcccfcccf000f000
  | 1, 13 => 0xc000c000c000c000ff00ff00cc00cc00ee00ee00ee00ee0055555555ffffffffcccccccceeeeeeeeffccffccffccffcc33ff33ff33ff33ffff00ff00ffffffff
  | 1, 14 => 0xffccffccffffaaaa00000000ffffffff22222222ffff00ffffff00fffc00fc00f000f0003333333333330000fffff0f0ffff0000fcfcfcfc00000000
  | 1, 15 => 0xffffffffccccccccdddddddd00000000fafafafa00000000ffc0ffc0ffc0ffc0a8a8a8a8a8a8a8a8cc00cc00cc00cc00f0f0f0f0c0c0c0c0cccccccccc00cc00
  | 2, 0 => 0xffffffff555555555555555500000000003300330033003300550055ffffffff8080808080808080ffffffccffffffcc55554444555544444444444444444444
  | 2, 1 => 0xeaeaeaeaaaaaaaaacccccccc888888883333333330303030fff0fff000000000fc00fc00fc00fc00ffffffff30303030ffffffff11111111cccccccccccc8888
  | 2, 2 => 0xffffffff33333333ffffffffaaaaaaaaaaaaaaaa0000000003030303ffffffffccc8ccc8ccc8ccc8ffccffcc00000000ffffffffff00ff00ff00ff0000000000
  | 2, 3 => 0x88aa88aa88aa88aaaaaaaaaaffffffff00000000aaaaaaaaaaaaaa00aaaaaa000000000055555555333333333333ffff0000555500005555aaa0aaa0aaa0aaa0
  | 2, 4 => 0xffffffff00ff00ff00ff00ff00000000fafafafaaaaaaaaafffffffffafafafaffffffffffff0000ccccccccffccffccffffffff00550055cccccc00cccccc00
  | 2, 5 => 0xffffaaaaffff0000aaaaaaaa88888888fcccfccc00000000f0f0f0f0f0fff0ff00000000ccccccccfcfcfcfccccccccc00cc00cc00cc00ccccccccccc0c0c0c0
  | 2, 6 => 0xfffff0f0000000003300330033003300fffffafafffffafaececececa0a0a0a03030303030303030cc88cc88cc00cc00ccffccff00000000faf0faf0faf0faf0
  | 2, 7 => 0xeeaaeeaaeeaaeeaa0303030303030303ffffffff030303030c0c0c0c00000000ffc0ffc0ff00ff00ccccccccccffccffffffffffcc00cc00ccccccccccccc0c0
  | 2, 8 => 0xcccccccc00cc00cc0f0f0f0f000000003333333322222222e0e0e0e0a0a0a0a000000f0f00000f0fffffaa00ffffaa0011111111ffffffff0000000000ff00ff
  | 2, 9 => 0xffffffff00003333ccffccffccffccffffffa0a0ffffa0a0f8f8f8f8f8f8f8f8eecceecc00000000f3f3f3f3f3f3f3f3fcf0fcf0f0f0f0f0ffff5555ffff5555
  | 2, 10 => 0x3322332233223322f8f8f8f8f0f0f0f0e0e0e0e0e0e0e0e0ffffffaaffffffaaffff3333ffffffffffeeffeeffeeffeeffffffffa0a0a0a0aaaaaaaaaaaaffff
  | 2, 11 => 0xeecceecceecceecca8a8a8a8a0a0a0a0aa88aa88aa88aa88fffffffff000f000eecceeccaa00aa00ffffffffeeeeeeeeffffffff888888880a0a0a0a0a0a0a0a
  | 2, 12 => 0xfefefefefafafafaffa0ffa0ffa0ffa0ccccccccccc0ccc00f0c0f0c0f0c0f0cf0f0f0f0ffffffff00000000f0f0f0f00000333300003333ffffffffffffaaaa
  | 2, 13 => 0xaa88aa88aa00aa00ee00ee00aa00aa00aaaaa0a0aaaaa0a0ffffffffffffccccccccccccc8c8c8c8ffffffff33003300fff0fff0f0f0f0f0f0f0a0a0f0f0a0a0
  | 2, 14 => 0x3333333333ff33ffcccccccccc88cc88ccccc8c8ccccc8c8c8c8c8c800000000bbbbbbbbbbbbbbbb8080808000000000fffffffffff0fff0ffffcc00ffffcc00
  | 2, 15 => 0xffffc0c0ffffc0c0c8c8c8c8c8c8c8c8ffffcccc0000000000000000333333338800880000000000fffffff0fffffff0fffffffffcfcfcfcffff3333ffff3333
  | 3, 0 => 0xcccc8888cccc8888fff0fff0ff00ff002222222222222222ffff0000ffffffffffffffffffffff00ccc0ccc0ccc0ccc0777777777777777700ff00ffffffffff
  | 3, 1 => 0xfffffffffffff0f0ff33ff33ff33ff33
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28080e0c40184c0e1540a008020740183c2612408808021040783802074018080e0d401808000c4028040e0b4028080207402808020a404808020740180810074028080206402808020440180802004
  | 4, 0, 1 => 0x2898040141283c480141184c021040184c440740184c022140c008400740f8080207401878020740e84c0210402808380740d80802074078380e0c40d008020740183c261940c0080e1740183c02164
  | 4, 0, 2 => 0x184c022840183c4e074
  | 5, 0, 0 => 0x1b03c040103a80c1e130e01146205010c00ea031a80802075078040e341528c40a02180294060f098c066a0f098101832518824043003a8141e13008294062f0101c18a13038305c2d50c03c262c03a83c262b038a940629010040ea180784c38075
  | 5, 0, 1 => 0x183c04420328601e410081d4060f1200802a0307900020450784c023f03a80c1e370383144a0f0101c18a3e078f4020750183c02071e280c04010385d47605010040ea03078040e3a518814043903a80c22020081d46203078e00ea0f1b8040e325
  | 5, 0, 2 => 0xc03c04010829341e130081d4063b2604c02a0f010040e2e501808020716a80c04010392d40613009280ea03248040e2d50183c264823a80c8c01038b54060f010048aa440784c020750c03c4c0200a80c5e021581d406020081c86a360784c02075
  | 5, 0, 3 => 0x1954020716a80c1e13000314060f01004a8a031784c560750183c020729a80c1e132101941e01020d064a0307890260150184c025216a80c1e510081d40650098040ea31028c00e0b52783c26010228941e13038314060f0081c9ca180781c18345
  | 5, 0, 4 => 0xc03c26012f280c1e020e01d4300f0980420a5d010040e3250180802072e280c1e04060d14060f248700ea0307804b607507968020719280c1e590081d4060f098048aa580784c020450183c02072ba83c0407060c94ac0f0980420a180789826015
  | 5, 0, 5 => 0x183c260133a80cba020383141e110980420a0f0981c1832501918040103a80c1e01331954c80f098040ea180784c026350183cb4070628601e620081d4300f0100408a030081cc22d50183c260706a8601e13009814060f09804bea130081c5a2a5
  | 5, 0, 6 => 0x14040103a00c1e62008114300f0980408a180784ce20750183ce00103a8602620038b547613009bc64a6e0784c020750183c260736a8c406133601d4300f359a80ea030784c380750183c260134a80cd001330b5406010382c5aa18078ac0e345
  | 5, 0, 7 => 0xc074260103a80cf201038b541e78098040ea13008105a325019dc262b03a80c1e760081d40675098040ea03079acd40450183ce80103a80c76020e01d4060f200040ea180981c182d50183ce60103a80c7613378314061d0081ccca03079c802075
  | 5, 0, 8 => 0x183c260741280c5e371581d4060f208040ea0f09810182e50184c080c16a80c263003a054280f098040ea0307a00020752783c260103a80c1e7f0081d41e130081cfca03230040e7d5019f026010229ec1e13038314b00f010040ea0301004f4075
  | 5, 0, 9 => 0xc04c560716a80c1e020084144a0f1e8040ea870784c0204501a18260103a80c04200081d406370081c5aa050784c0e0c512808020716a9601e130081d47c0f0980420a034280802075018742601022a103a130081d4060f09a0c0ea030789892015
  | 5, 0, 10 => 0xc0040e3416a80c04070605d4063b009bc68a0307898260150c03c260146280d16130081d4300f010040ea310183c601650c03c920103a8ec0a13009bd4060f450040ea18079180207518814040744a86046130081d5100f098040ea030781c18345
  | 5, 0, 11 => 0x18ec4c0200a80c1e020081146c0f0981c18a0307924020454883c260103aa401e130081d40401038b464a0307918020450784c7e0706280c1e130098141e130084054a8f0784c02075230040e2d19283c260103a394060f468040ea25098040e2d5
  | 5, 0, 12 => 0x183c7a070628601e010398541e02038305ca030101c182d501a54040103a8bc262b038c9406132501c18a032301c182d50784c026315283c2642030c94300f0981c2ea0300810682d54a03c040103a80c1e1349a494060f09804c6a180784c02075
  | 5, 0, 13 => 0x183c020430a8681e130081d4060f0980532a0309804f49850184c026f2e280c5e260100541e130081054a940784c020750c03cd00133280cf8130081d4303b010040ea03098052e2d50c03c020705aa581e130084140a0f0081c68a032d0040e2d5
  | 5, 0, 14 => 0x4383c260103a80c1e132a03141e020081d42a0f098700e32501a8026070ba80c7602008114060f0081016a0f098040e9f50c03c269e03a80c1e9d00a7146c0f098ac0ea9b0884c020750c03c2610062a681e130081d4060f2d81c18a030981c182d5
  | 5, 0, 15 => 0x18ec261c37a80d4e130081d4062f0100408a180784c0ea650784c020750a8601e13020314360f098040ea180784c02a550184c560721a80c1ea403a8d4f6130081c5aa030e804d40751b03c02071a280c1ea20081d4063b010040ca181780802075
  | 5, 1, 0 => 0xc03c02101a283c0207170d140601038d05aa035484c0207507808020715283cf013038314060f0980518a05098040e2d50183d501300a8601e370081d4060f230040ea03178ac0e3450183c84061a280c46130081d4300f098ac20a8f078dc02075
  | 5, 1, 1 => 0x1b03c26420328601e13158114060f1300818a0f03830683250183c264257280c1e012a0d14060f1b80408a2507808020450183c263056a80d58020081d4060f0081d56a0f098040eaa50183cfe070628c40a020081d41e260100464a030784c02525
  | 5, 1, 2 => 0xc03c02041a2ad01e130081d44a1d010040ea030784d660654403c260706283c260103ac946c130081c5aab10784c020750183c020758280c1e010398541e260980464a03078700e3450183c260157a9601e130383141e130081c54a050784c38075
  | 5, 1, 3 => 0x1887c043003a80c7a01038b54300f098800ea0f01004083250183c26065c28c4061e1801d4060f1304c18a030784d6e0750c03c040706280c3ab60081d4063b010040ea031d808020a50183d6a0102280c1e010382d44a0f0980408a050980802075
  | 5, 1, 4 => 0xc04c021016a80c5e020081d42601038b85aa310184c602155e03c26010828601e130383141e6b3501c64a0307808080c512874260103a80c2642030b54060f0984018a03078040ebb50183c26015d280cea01038d14060f0980572a182e80802075
  | 5, 1, 5 => 0x183c260406280c76010382d42607060b464a030784c02a553204c020716a8601e021581d40613009505aa58078040e34501afc260103a83c260103af94303b09804dea311283c483050183cf20103a80cba020081149a0f098700ea0307af402075
  | 5, 1, 6 => 0x19cc020716a80c5e010382d4060f0084068a310184c602850183c26c503a80c3a13038314300f098ac0ea3102898043050c04c020416a8601e1300b11406c3010040ea03010040ec250184c400760a80c1ec00081d4060f098ac20a03098700e2d5
  | 5, 1, 7 => 0x81c682d19280d4e13038314b02f098ac0ea050784c0204507924020719280c1e130080143011010040ea0f230040e325019dc040103a80c1e6a03b2158e0f098040ea0307ad4020751283c260103a8601e01038d14063b098058ca7b0784c02045
  | 5, 1, 8 => 0x183c26ca03a83c0e0c170d140607060d05aa030784c100750183c04070628c40a02180114b0130081c5aa03079240e0c50183c8c070628f81ec90081d44a3b010040ea050784c020650183c02041a28d81e130084140626010045aa03079a092015
  | 5, 1, 9 => 0x6703c260103a8945e020081d4300f1e8040ea036684c024b5078040e6119280c4c13008b5430020081c5aa030e8040e3450183d980103a80c7602009bd4063b24804dea18230040e2d5018bc260753280c1e1300a5d406130081d96a9a078040e345
  | 5, 1, 10 => 0x1808020416a80c7613009bd406020081096a0323004082d50183c0e0c30a83cd001330c9476020081c64a0f0081c163250c0bc262b03a80c2601080b541e130383054a840884c020750c03c26420328d81e13008114060f0981c18a030784d9e075
  | 5, 1, 11 => 0x178080207192a581ec90081d406130081da2a03359a80e2d50c03c26d003a80c5e131581140a0f010040ea7b0784c020750283c920103a80c1e68330314063b0101c18a032804c020450183c0e0c05a80c1e3d00811430130081c5aa031d9a004015
  | 5, 1, 12 => 0x90784c0207501aa402071a283c2601020b940613008105aa030784c02c45
  | 6, 0, 0 => 0x184c0207050b58060f0981cde0c60183c26b30081d9ac030784c020761880c1e13181a58620307809aa0a61880cd030330b586203079a0026666a00c1e131801d8060f6984c020460183c6007060d1862031801c162d61880c76020081d8060f0081d123460c03c26011581d9a40f5b0c00e326
  | 6, 0, 1 => 0x183dbc071a3718060f09b74600760184c020716b718060f09ad8020460183c4c13180059b6030784c020760183c26da1801d8300f010c0020760c03c2601038418060f098040e2a66c80c1e13009518623b098c0de3260183c260103b218063b6c008600760184c02d7038b5800050784c02075
  | 6, 0, 2 => 0x1880c3a30039998060f0138c60076000c40a021801d4062f098040e2d60784c60041937181e68098040e3260183c260103b898620307b840e3460183dc0020081d862030784dbe076018ec1e130e01d862030798860046188601e13180118060f358040e3460000c1e01038d15a40307ad80e896
  | 6, 0, 3 => 0x183c263000979806cd0784c020461880c1e731801d862180784c0e0c60183c26013d01d862031d84cde8960183c263000841806e8098c00ee760183c260103b998620307809bc0761880c1e1303b958060f098040e5460183c2601158118060f098040e6160183c26e40081d8060f098040eb86
  | 6, 0, 4 => 0x183c260444b718063b09808020760183c2601039f58060f35805ae0760183c26017781d8060f7704c020760184c8401038b5862030784daa0a61880c5e020081d8060f09bb4020760183c260103bb18060f09bac0edc60784c0207330c9862037504c0ee9618b641e137081d9a4030780802076
  | 6, 0, 5 => 0x1880c8c30039f5862033e04c600467a00c1e130081d8060f7984c020761880c1e1303bc986203010c0f407601ba81e020081d8060f310c0020760c03c26300081d86213180105a3267880c1e130081d92c030784c020760183c0430008118060f7804c600461883c2601020c98060f3404c0e0c6
  | 6, 0, 6 => 0x1880c1e13020318620307a00600761880c1e136f01d800360784c020750183c26f90081d8060f09be00edc60183c263003bdd84a0f010c00edc67b00c1e130081d8060f09b8c600760183c0401038318300f098040e046019741e01038d18060f0981ccc0c60183dc0130081d9ea030784c60076
  | 6, 0, 7 => 0x183c2630008119fe03098040e2d60183c26fe1801d80003230040e2d5098c00207168c9830030784c0e0c60183dfa130081d8060f09880020760c03c260103819806fc0784c020760183c260103bed9a4030784c020760183cd6303501d8062f09805f40761880c2604448b5806850784c02076
  | 6, 0, 8 => 0x8100c1e130081d8620309be00e2d60c03c26c90081d86225010c00e2d6188141e1303a258062f09808020761880c1e370081d862580784c60076188941e020081d862030784c6101601ba81e130081d8060f09804090061880c3a131801180003010040e2d51880d58137d01d862840e84c60076
  | 6, 0, 9 => 0x8500c1e1303a25862180784c560768480c1e131801d830bc0784c020760183c0207378d1862030784e100761880dd45a7d01d80003078f4020750183c264800811a0e030784c610660183c260103c15862034304c600760183c263003c1187c0307ad8020760183c260103c0d806d80784c38076
  | 6, 0, 10 => 0x1880c1e1303c35908030784c0e0c60183c2601030118060f0981c181760000c5e131581d4070c0784c020760000c1e13210194060f09b840edc61880c1e021817984a0f098c00edc60784c6007060b9806131801c182d60183c2601038318060f8584c020761880c1e07448d1862ea09be80e326
  | 6, 0, 11 => 0x1880c7630378d18000f098040e2e50000c2601038b541e021801c64dc60184dbc0716b71807120784c600460183c26070628d806130081c5a9861880d16131801d8621807808600760187426300081da22038804df00760183c270f0081d862030784e1c046188ec0a13181bd8060f098040ee96
  | 6, 0, 12 => 0x183c60041a3718060f340040e3468b03c26308a8c9978030784c020460183c263003c5184a0307808020760784c0207168c98620309b840e2d6188942630038b5800180784c021050183c04011581d8060f1300802076188941e130081d86218078040e3461880c1e138981d8066b098040e2d6
  | 6, 0, 13 => 0x1880c1e6b6b81d862021801c5a3261880c1e46180118060f78008600761883c0401038c98060f09c38020760000c1e13009514060f0101d12dc6189186007168c98620f098c00e8e60c00c1e131581d8060f098dc020768b80c1e1318011a220f098040e3261880c1e1318041936180784c02076
  | 6, 0, 14 => 0x1880c1e01020d181e136a8040e3268b00c1e138aa25862030784c0f1a60183cb43003b718060f8804c605e6188601e131801d862031d898043060183c2607060b58620307808600468b0601e130081d8060f098040f1960183d2a130081d8060f098040f1861880c1e49180118000f0981c18325
  | 6, 0, 15 => 0x1280c1e130081d8065d098040e2d60c00c1e01038d18060f0e84c020760183c26308f475800030784c380750183c26011581d8060f5204c0e0c61880c8c07448b58060f1304c020760183c260103c718620318010682d601a801e130081da22030784c0e0c601974043003b718060f098040f1b6
  | 6, 1, 0 => 0x183c260103b05800180784c020451880c1e3d03a258060f230c0020760784c02fa038c9862031784df40760c03c2601038d18060f09806400761880c26308f8b5806cd0784c020760c0ec1e130081d8060f0981c18e561880c0407448b58300f8804c600761880d2a021801d86203078080e0c6
  | 6, 1, 1 => 0x1880cf8131801da2c030784c020469200c1e130081da46030784c0e0c61880cba020081d8060f010c0020760183de0131801d8060f098040e1060183c260744b7186205078c00e3466c8601e130081d8060f248c0020760183c272203b718060f09b540e0c61880cb430038b5a42030784c60076
  | 6, 1, 2 => 0x4200c1e01038d18060f09be80e0c60c03c26016b81d86203098c0f49861880c26303797187c030784c0e0c60c03c260103829806130081c5b2960183c04010381181e13010040e3260183c27280081d9b00f098c00e326018c002071a0b58060f098040f1d69380c263003c998060f9284c02076
  | 6, 1, 3 => 0x1880dd4fa038d19a40307ad8020760183c2601020d18060f96808600761880c1f2c1801d81e131801c652b61880c1e30021858060f010040e0661880c2607448b58060f9504c020761880c1e13182658300f098040edc6018ec1e1300811862030784c0e0c61880c1e131c811806130081cde2d6
  | 6, 1, 4 => 0x1880c7602180118060f098040f0061880c1e300202da5e030784c020760183c26300081d8071207808600760183c2602038318620307a74609c601b601e1303a258060f098040f2e66c80c1e13008118063b0784c020660c0bc1e130081d8300f09b84020760183c26e3038299a4035b0c00e2d6
  | 6, 1, 5 => 0x183c2601038118060f09804140460c03c26420081d8060f09cc460076188602601038b59780307808020760183c26480081da22038804c0e8960183c260744cad8060f09968020761880c1e132a225862031d84c026f61883c043003a8581e13180040e2a60183c2601039958060f9804c02076
  | 6, 1, 6 => 0x189ec1e130081d8060f9684c600769a80c1e130081d8060f098040e066019a02601038b58000307898040150183c02071a0b58060f09cd002076018edb013181bd8060f0980408dc60003c02071a0c94060f180040e6160183c260103ccd862030784e640761880c1ea21801d8060f0980472076
  | 6, 1, 7 => 0x9380c1e130081d8060f09908020461880c2601020b58620f098c00ea160000c1e07060d14060f09b24020760183c26010211d8060f098040f3660784c026a038c9806130081ccc2d601c481e131801d8060f180040e0b68880c1e01038d18062f0784c02046001601e130081d62c03078c22a346
  | 6, 1, 8 => 0x183c02071a4f18073b0784c020760183c266a038318062f09804560761880c1e139d01d8000307898260154200c1e3d0081d8001807808020750183c264200819a4603078040e3469c80c1e130081d9fe180784c020760c00c2601038b5862030784e700769b80c1e130081d8060f6a8040e346
  | 6, 1, 9 => 0x1ab01e130081d9a40f098040e3261880c1ed703cf98060f358040e6660183c02fa038d1a46d90784c020763d80c1e130081d8620f09b780e3261f00c1e01038d186205098c00e2d69e80c1e131801d862050784c020760784dc630038c9a2c0307808020761880c1e627c01d862030791860076
  | 6, 1, 10 => 0x4200c2601038b5862030784dc25e601ba81e5a0081d8063b078080207601c40263003d018620f13008603261880c1e1318149862030780872076018ec1e490081d8620307924720766c0141e131801d800030784c021051880c60071a0b5862035484c600761880c1e01038d18060f09cfc02076
  | 6, 1, 11 => 0x1880c1e302a0d19a4030784c0e0c6188941e02180118060f09805a00760c03cd6130081d800030798802075000601e130081d5b20307808020761880d58021801d86203078c00eab60000c1e02008114060f098c00f4167f80c1e1300811806d8078c00e3460183c26e303a25936030784c02076
  | 6, 1, 12 => 0x183c260103a498060f010040edc61880c1e131c81d8060f09804380760000c1e6b3501d462030784c60af60183c260103d0d8620f098c00e2a60183c040103829a84030784c020761880c1e260122581e130081c183268b00c1e130081d8620f03a24683260183c60071a4ad862180784dc2076
  | 6, 1, 13 => 0x183c27440081d8060f3584c02046188943a021801d800030784c020450183c26011601d8060f09be002076018bc1e020081d8060f09b7808dc6188d81e130081d800130081c5a3258380c1e1300811806e80784c020761880c1e30039858063b0784c02076018ec1e13008298620f1304c60326
  | 6, 1, 14 => 0xa400c1e13008118305d0784c020761880c76021801d8620309d1c0e2d61880c8c01038b5862031d808600a60183c260103d198620307ad4600468880c2601038b5a2c030784c60ec61880c1e1370811862250784c600468b00c26308a8b58620509808600768b00c1e1300c55862030784c0f456
  | 6, 1, 15 => 0x1883cc430038c98060f09d2c600761880c7a30038b58620f010c0083261880c1e3d0081d81e135b0040e3260183c2601038298060fa504c020760003c2607060b9400030981c182d50183e92130081d8060f01108020761880c0401038b58060f0081c686161880c1e2609a25862030ead860076
  | 6, 2, 0 => 0x188943a131801d81e13008ac0e326018bc1e130081d862031784c560761880c1e132f225800030e84c020759180c2601038b5862030784c60ba61880c1e1321019a9e030784c600760184e9c01038b5a9a030784c020761880c1e13182e58060fa604c020760183c260103b71806136a8040e2d6
  | 6, 2, 1 => 0x183c2601022718060f09908020a61883c2601038b986203098040e2d61880c1e139f8298060f718c00e346188601e1303a25862030784c615060184c02fa038b58620307808088961f00c2601038b58300f098040e6f60183c26b6038318065d0784c020460183c26010391d86c030784c02076
  | 6, 2, 2 => 0x183cd00103999aa6030784c02076019182601038b58060f098ac0e0c67f80c1e020081d807520784c020766900c1e01038d1806a00784c0e0c6a880c1e130081d862180784c0210607bc02630038c98620317808600760183d3a130081181e1303a2464dc61880c1ede038d18060f0990802076
  | 6, 2, 3 => 0x184c600716cad8060f7804c0e8960183c260103d6186203098c0a82d68880e20130081d8060f098040f2b60183c263d0081d862035f84c600761880c1e1303d5d8060fab04c020760183c27550081d8060f098c0d2dc60184c0401038b5806d8098c00e2d6aa00c1e130081d862032e80860046
  | 6, 2, 4 => 0x2b0601e130081d9fe030784c020760000c1e490081d462030784c380760000c1e460081d406c30784c020766900c1eb6180118060f2d0c0020760183c260103b098060f0081c183460c03cd0130081d862030784c088960183c260137811862031d8c00e0b61884c0e89168c98620f0981c18326
  | 6, 2, 5 => 0x183cec3003b718060f09d6c020761880d86021801d800030081c682d5188601e1300811ab4030784c020760784c0207020c98060f69bc1ae0761880c043003b09ab2030784c020761880c1e027081d8060f35808020760c03c260103999830030784c021060000c1e020081d4060f013780edc6
  | 6, 2, 6 => 0x183c275f0081d8060f098040e9860183c260103d79a0e030784c020760183c260702031a240f098c00e3260184c026a038b586203398c00e2d60183c260103d7580613009e80e2d6ae00c1e020081d8060f3404c020460183e20137c01d862030e84c0e8960784c0207030c98060f098040ec66
  | 6, 2, 7 => 0x420601e130081d8060f098040f616a400c1e130081d9e803098040e2d60003c2601038a94065d0780802076b000c1e130081d86218078c00e3461880c7613183198060f0981c0c0c60c03c22130081d8060f3584c02076019dc1e130081d806130081c5a7d60183c26de03b718060f09804cc046
  | 6, 2, 8 => 0x18bc1e370081d862050784c600466900c2601038b5978030784c0e0c60183cd6013501d86203400c00e2d6ae00c1e130081d8620309b780e2d61880c1e13210298620f248c00e3260183e20137081d80613718c00e2d61883c8c30038c980003078040e6150c00c1e13008118060f008ac0e346
  | 6, 2, 9 => 0x1889476021801d86203078c0083461880c1e13b281d8620313008602d60183c26014981d8060f09804e20761880c1e2601005800031d808020751880c1e3003d9186230038d05a3260000c1e010382d4060fb18c00f6260183de030038d18620f0081c683260184c4001038b58060f03a2468dc6
  | 6, 2, 10 => 0x183c260103a71ad4030784c60076018ec1e13009bd807690784c020764200c1e13008118060f09da0020760183c26de03cad86203078080e8960183ece130081d8065d0784c020761880c1e4903a25862580784c020760183c0401039bd807660784c020761880c1e4603a2580003079a002665
  | 6, 2, 11 => 0x183c260103db5ad8030784c020761880c3a30038d1862031d808606f61880c1e13b581d8060f098c22b1b61880c7649181bd8060f098ac0e0661880c263003b2da22180784c020761880dd4137d01181e130081c182e60184c0207060b58620303a24682d60c03c2601038b58060f4e84c02076
  | 6, 2, 12 => 0x183cc43003b71862ce0784c600760183c0207020d18060f34008020760784c02071a0c98060f098040e6f61880d9a131812d8000317808020751883c6007308c98760f098040e3261f00c1e01039998060f098040f6f61880c4c13180b5800180784c0e0c50183c260103ca58060f09db802076
  | 6, 2, 13 => 0x1f0601e130081d862030781d12616018ec1e13038318060f0981c189268880c1e13008118060f09b55c60a6188ec0430038c9ae0030784c020761883c6007058c9862030784c025e60183c0207030d18063b079a0260160183c2601020b58060f09804084b60003c2601020c94b0030784c02076
  | 6, 2, 14 => 0x1880c1e3d18011862030781d120b60c00c1e020081d81e130081c64dc6188602630038b5800030784c080c51880c7668010c186203010c0082d61880c7613181bd86203010c0084b60784c0207050c980712078c00e3460183c2607060d18300f09805f40761880c8c30020b58620f340c0cc326
  | 6, 2, 15 => 0x184c020716b059083e0784c020761880c263003b458ac030784c020760000c1e370081d4060f0981c140c6000941e020081d462050780860076188141e491801d86203079a0cc8961783c2601038c98300f09808020760184c022b038b58060f3404c020761880c760203a2597803078040e346
  | 6, 3, 0 => 0x183c260103cf98062f0784c0e0c61880c2630020b586c0f098040e0660183c2601b981d81e13210040e326000601e131581d406f0098c00e2d60183c260103dc98060f09805f40460183c260103ab9ae2030784c020760184c0e8916b71806290784c020761f00c1e13008118060f0981c18dc6
  | 6, 3, 1 => 0x1880c1e13ba81daa6030784c0e0c61f00c3a130081d8060f098c0092b6000941e130081d4060f1a84c02076000601e01038d1462050784c600a60183c2642038318060f09806e80761880dd4027d01d8300f098040e2a60183c2602008118063b098040e6f64200c1e020081d86203548c00e346
  | 6, 3, 2 => 0x1880dd4137d01d92c180784c020760183c260103a8d862030784c0f776018ec1e01038d1862030784eec0760184c0207020b58060f010040e2d60003c0401038c94300f09804d40760183c8c01038b59fe0f098040e3261880c6a021801d8060f098040e1761d8141e130081d8060f0884c02076
  | 6, 3, 3 => 0x1880c1e24010c181e136f01c64dc6690601e130081d8060f0081c143460183c2601350118060f2604c02076bc00c1e130081d8062f0784c560760000c1e02038314060f098040e4360183c02071a5199fe030784c0e0c60184c0207030b5800030780408345188ec0a021801d8062f098040e6f6
  | 6, 3, 4 => 0x1880c04300392d86203248c00e2d60183c26014f01d86203230c00e2d60183d48130081d8060f01005f4076018bc1e01038d18620307808604561f00c1e020081da2e030784c020760183c2601038b5862360784c600760183c26010392d800032e808020755e00c2601038b581e6b098040e326
  | 6, 3, 5 => 0x183c2601039718060f098040f3c61880c1e300394d8060f09bf8600461883c60041a0c98620307890263060183c8401038d18624f0784c600460c03c2601038318b00f0980456076bd00c1e130081d8060f3584c0e0c61880c764c098c1800030784c0e0c5bc80c1e130081d86203010c00e2d6
  | 6, 3, 6 => 0x183c8c130081d8060f098040ea66188601e13180418625d010c00e3261880c0430039718060f098040f7b60183c2601020318060f09a4c0e0c61880c1e591801d8060f0081c695860183c26017d01d862030784c60456000602601038b5400031d84c026f52e83c2601038c98060f010c00f2b6
  | 6, 3, 7 => 0x6d80784c720760000c2601020b54060f099080e0661880c8c021801d86203078c0cc6560183c260103df181e130081cde3260184c02071a0b5862031801cc22d6018ec2601038b587c0307804d40767f80c1e01038d18065d0784c0e0c60183c26490081d8007b0784c02075
  | 7, 0, 0 => 0x1880c1e13184800ee3101b341e131801dc62030784c0e8972b8c44a030784c600771880cba131801c5ae310183c3a131801dc62032e83c260103b8c4060f098c0560771880c1e26098c00ee310183c263003c71d78030784c600103b8c4060f098c00f1b7888c4060f0981d12e00be80c1e131801d8620f09b546007193c5c62030784c0e897
  | 7, 0, 1 => 0x1880c1e021801c08e000183c26013501d8620f0980860071938c4060f098c2500771880c1e131801e3ae310183c6001038d1c00310183c260772b0c4060f9284c600778b0c4060f098c008f241880c1e131801de46310183c260744b8c4060f098c00e5e71880c1e136a81d12e030784c600737b71c00000183c02071a28c41e13183e80e327
  | 7, 0, 2 => 0x8b00c1e13180040ee03079a0263003b71c62030784c60079738c5b2030784c60047690c4060f5b0c00ee310183c2630020d1c00180784c600103b0c4060f9504c600771880c760f098c008e310184c6007378b5c62030784c020737b8c50803078c00e347000c4060f09b5414c310183c26fa03a25c623e0183c260744b8c406131801c5b297
  | 7, 0, 3 => 0x1880c1e13180e40ee310183c263003d01c62030784c60070238c4060f098c01404700348060f098040ec310183c2630bf01dc060f098c00e666e38c578030780860077000c4060f09b780ec310183c263003995c620307cc0263003b800060f09b8c600761880c1e131801e00e319780c1e131801dc620307c40260744b8c4060f098080e897
  | 7, 0, 4 => 0x888c4060f1801c68e0001ba81e130081da2c310183c270e03bb64060f098c00207718cd4060f098c00ee000183c263000811862030784c60070338c40668098c00e2d7000c4060f1300860c310183c60071a0b5c62030784c60046e380c1e13180040e3471880c1e68098040ee001883c60071a0c98063b0784c600103b8c4060f098c1ae047
  | 7, 0, 5 => 0x918c4060f1801c68f391880c1e131801dc62180183c260103b80c1e13180040edc718cdc060f098c00ee310183daa30038d1e4e310183c263003b8c4060f098c00f8070183c263000b5c0ee030784c600103829c637f0183c263003b800060f098040e0c6000c4060f03a2468c310183c263003cd9c6203098c00e6616b8c4060f098040e667
  | 7, 0, 6 => 0x183c2642180040ee310184c6001038b5c62030784e7e3003b8c406ac0784c600770183c26300081e2aed21883c2630038c9c6203078c1f4071a3c8c62d90784c60077188f8060f1801c68e310183c263002419e2c310183c043003b8000003098040e2d54200c1e131801db8e031783c26300081dc00310183c4c131830c50803078f460077
  | 7, 0, 7 => 0x690c4060f0981d12e001880c1e621801d800310c03c263003b0c5b2030780860077188f8060f1835c0ee001880c1e02180119fe310183c2630023800060f09ad80207618ba81e131801c64e314200c2630038b5c62030784c6007c0b8c406ea079686007718a10060f098040ee31018ec1e021801dc62031d83c923003b80062030784c605e6
  | 7, 0, 8 => 0x1880dd00f098c00ee000183c260744b71862031d83c263003bbfc060f098c0020771880c760f098c014e310183c043003b71f06310183c263003b8c4060f098c00f4371880c1e021801c14e3101ba81e1303a25c63420183c263003b800060f09804560761880c1e13186080ee030784c600716b71e2c310183c263003b8001e131801c64dc6
  | 7, 0, 9 => 0x183c26300081d12e310183c263003d19e46030784c60076e3c446203098c00e2d71880c760f098e40ef111880c1e130081de2c310183c26308ab80c1e136a8c00edc7000c4060f098c008c310183c26307c01dc62030784c020716b80062131801c5a326838c4060f098c008e000183c04300081d8000307bc0263003b000620f098040e326
  | 7, 0, 10 => 0x183cd613180040ee000183c26300081d8620309d38600716b8c69a030784c600771880c1f4c098c00ee310183da61303a25c62030784c60076e38c406136a8c00e2d71883c26b61801c64e310183c263003829c620307d28263003be10060f098c00edc7000c4061303a245ac001880c1e130383186203078c00e3430b8c690030784c60047
  | 7, 0, 11 => 0xc1e130081c0cc310183d3a1318011c62030784c843003b8c4060f098c0089c71880c26307d01c5ae030784c611e03b71c623e0184c600716b8c4060f09805f40770000c1e130081c08c31019741e1318011c62030784d6c0744b8c47c030784c020771880c5e0f098c00ee310183c26307081dc003101874263003b48c6203098c00e2d7
  | 7, 0, 12 => 0x1880c1e131801eb0f111880e20131801dc62030784c600795b80007120784c600761880c26021801c5ae310183e20130081dc060f8804c60078abc5c060f098c00e89718d50060f098c00ee310183c26020081dc6203079a060073338c40646098c00e2d77f8c4060f010c00ee3101d481e131801dda4310183c60071a3d4462030784c60077
  | 7, 0, 13 => 0xae0c4060f010c00ee310183cd01318011c62030784c600763380062031801c682d6ad0c4060f098c00ee001880c1e01038d18620f098c00e04193d6462030784c60077000c4060f010c00ecff1880c1e131801dc00310183c923003b000620307918600761880d860f098c00ee310183c263003b09c62030784c606f02380178030784c02076
  | 7, 0, 14 => 0x1880cba0f010c00ef601880c1e131801dc62180784c600103b8c4060f3584c600771880c2630038b4fae310183c263033011c01160183c260103b0c4060f09d7c600771880c1e131801d30e310183c260744ccde0e310183c263003b8c4060f0981c0889700000300f098040ea310183c26013501dc62030784c6007aeb8c40613181e80e2d7
  | 7, 0, 15 => 0xc4060f1801c16cd21880c2630038b5c00d90183c260103b34862030784c0207718af0060f0981d12e000000c1e13008116b8310183c263003b800060f098040e346000c4060f1801cc2c310183c26e31801dc62030784c0e899b3800063b0784c02076000c4060f098e40ec310183c263003d85c63480183c263003b8c5e803098c00e2d7
  | 7, 1, 0 => 0xc5e0f098040ec310183c260103831c620307a74263003b800060f098040edc61880c760f098c0dee3101da41e131801dc62840183c26300238c4065d0784c600770000c1e130081c14c310183c0430039bdc6203b303c263003b8c4060f0981d138571880dd40f098040ee001880c1e6818199862030784c600102380062031d80860076
  | 7, 1, 1 => 0x1880c1e131801096e310183da6130081dc00310784c60041930c4060f1801c083471880c1e68010c00ee310784c60071a0c9c060f09ad860076e38c4060f098c00e6f7188ec1e131801c64e000183c26420081d800310184c020716b0c47c03078c00e667918c4060f098c0bce310183c263003ca5c62030784c6007b6bdb062030784c60077
  | 7, 1, 2 => 0x60f010040ea007f80c1e130081d86203079a0263003b8c4060f098045607718af0060f1801c68e310784c600719371c00310183c260444b0c41e131801c143271880c26b61801c5ae3101e181e131801dc62030784c0e891a38c4063b0784c0e897888c4060f098c008e31b800c1e131801dc62031d83cd0131838c4060f098c0082d7
  | 7, 1, 3 => 0x18860060f098c00ee030784daa300081dc62840183c043003b8c4060f098c30e0771880c1e131801e7ce310183c2630b981dc62037503c26fa03b8c4060f098c1f4047b88c4060f098c00ee310183c04300081dc623e0183c26300238c4060f0981d12dc718a107c0f098c00ee00188941e021801d862030784c0e0a44b8c4060fa504c0e897
  | 7, 1, 4 => 0x1880c1e130081c08e001883c0430038c98620307918600716bbfc620f098c00e327188ec0a0f098c00ee310183c26300081dc623e01874263003b80062250784c600761880c1e35098c00ee000183cd6130081d800000183c260103a800060f09b780edc61880c1e1303c5512e310183c260218011e46030784c600103b8c4063b098c00e6f7
  | 7, 1, 5 => 0xc4065d010c00ec315e00c2630038b5c6203078c00e0a1a38c4060f2604c6007718de0060f098c00ee310183c60071a519c00310183c040744b0c407880784c0e8970000cba0f098040ecff1880c1e1303a25c00310183c60041a30c4060f098040e067888c4060f010c00ee31018ec1e30038d1c6203098c00e0416b8c4060f010c00e2d7
  | 7, 1, 6 => 0xc4063b098c0dec312e83c2630038c9c62030784c60072e3b4862030784c6004700348060f5b0c00ec31bd00c1e131801def2310183c263003b80062030784c0e8960000c1e130081cdec310183c04307d01dc623e0183c043003bc4462030784c600778b8c4060f098c00ee310183c60071a371c62030784c600716b8c4060f098c00e4b7
  | 7, 1, 7 => 0x183da6f0098c00ee001880c2630020b5862030784c6007be38c41e131801cde3271880c2630038d05ae31018ec2630038b5dfe310183c60071a3800060f098040e6661880cba0f0981d12f891880c1e131801dc620307918263003b800060f3404c020768b00c1e131801e2ae310183c60071a561e460307c40263003b8c4060f098c1f4077
  | 7, 1, 8 => 0x690c4060f010c00ee3101b341e1318011c62030784c607a03b8c4060f098c00ee671880c1e131801cc2e004200c1e130081d9b37d0183c263003b8c41e68098c00e3271880c1e131801dc4e03754481e131801dc00310183c60071a30c406131801c5adc76d8c4060f098c00ee310184c6007050b5c62030784c02d703b80030030784c02076
  | 7, 1, 9 => 0x60f0981c18a001880c0430038b59fe310184c600716b8006203230c00e2d61883c26300081c64e310183c263003bedda4310183c263003b800060f098040e2d6000001e130081c64a31019741e30038d1c62f40183c263003b8c4063b09808600771880c1eee098c00ee310183c26ed1801dc003101ba826fa03b0c41e131801ccc327
  | 7, 1, 10 => 0x1880c1e95098c00ee310183c263003c61c6203079a060071a3800060f098080207618af0060f098c008e311280c1e021801dc620f098c00e2d1938c4060f1300860077000c406131801c5ac310184c600716a61c00030784c02fa03b0007c030784c020761880c1e131801c18e310183e16131801dc6203078c00e6f1a38006203078f460076
  | 7, 1, 11 => 0xc4060f098c00f197
  | 8, 0, 0 => 0x1880c1e131801cdee31019741e131801dc00310183c263003b000620307808600767f8c4060f098c00ee000183c26300081d862030784c60076e38c4060f098c1ae0771880c1e131801c14e316c80c1e131801dc00310183c26300230c4060f098c00e3471880c760f098c00ef161880c1e131801dc62bc0183c263003b8c4060f098c00e047
  | 8, 0, 1 => 0x1880c2630038b59a4310183c263003b8006203078c00e3461880c1e13010c00ee310183c26307d01dc623e0183c263003b80062030784c0e896888c4060f098c00ee310183c2630038b5c00310784c60071930c508030784c600771880c1e13180040ee000000c1e130081d462030784c60073338c4060f3404c60077
  | 9, 0, 0 => 0x62030784c60076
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
  | 0, 0 => 0xa40ae5ce005ccede902810080100000fc000003800000016fd468c7fe8cc48fff00003ff8000039038100c0180000fe4f061380600002902bf738017ffb7
  | 0, 1 => 0xfc0ffc03807ff00396f8100dff800000000f9cc001ffedc06c3e7b1fe7ffff1bf1fbfcff9ffffe902810080170386ff800003f8000003fffc18cfff80048
  | 0, 2 => 0xf800001ff002f1ec774a1f0cfb00240fa10001ff003f900000e0000000e78e07e378600fe169178f7600f33b7fc0f040380600002902810080100000
  | 0, 3 => 0xfc0e04038060000391f8107c1f80007fc0e040380600003f03c100e0180000fc0f040380600003f93c184e0180000a5ba1c227fc33123fffc184fff80000
  | 0, 4 => 0xe63efe0f07fff01f903b973c01f33b7fffe0403ffe00003fffc78cfff8cc48fc0f040380600003f6fc17bfff803ff580519cd80233edffffc1fffff803ff
  | 0, 5 => 0xfe4ffe13807ff00006c00001fe0000003f003fc7f800ffff938180e0180000fc0f0403806000000003e7b0007ffffffcffff3f87fffe29feb98c9ff73048
  | 0, 6 => 0xe60e060300600003ffe8100fff00000fc0ffc038060000061c7e0721e7fc075bf51a31803ccedc003ffff001fffffffffffff80600003f93c184f99fc3c6
  | 0, 7 => 0xa5b000027f800003fff81f8fff803f8e78e04037860000061c7e072007fc00fc0ffdcf807ffedc61c7eff21e7fffffc0f0403807f0e1b98fbf83d8783fc1
  | 0, 8 => 0x5a450211802000039ff81ffdff803ff1bf11a30ff833123fff8100fff8000001b001ec7f800ffff93f9f7e01f33b7e78e060378600003ff3c1fcfe1803f8
  | 0, 9 => 0xfff40223ffa001206107e042007fc00ffff0403ffe00003903b900c01f30005805180180233002902bf008017fc00e40e05c300600ec3fffc78cfff8cc48
  | 0, 10 => 0x1bf1fa3cff9ff13fffff9f7ffff33b7e7ce07f37e600ffa9028100801703861801f80c801ff01e902b973801003b7e7be07ef79e00fe7f93ff84e01ffc00
  | 0, 11 => 0xa40afdee005cfefe902b97380100000ff8fffe3f87fffe00fc008c1fe00048a58a05e278400fe39838180d81803c0e78e07ff78600ffffffc100fff80000
  | 0, 12 => 0x5bf51a31ffa000029028170801003b01871181087833003ffc0084ffe00000a40afdee005fffff9e381f8c01800001801f800801ff0016fd7eff7fefffff
  | 0, 13 => 0xa40ae402005cc003fffc100fff8000001b0f9ec661f0f1bf6fc17be67fc039ffcf07f3f8600fe39838180c0180000a40ae5ce005ffedf9e3b9fbde1f33ff
  | 0, 14 => 0xfc0ffc03807ff0039038100de1803f8fc4ffc13807ff0039e38170de1803b0e78e07ef78600fff9e381f8d81803c0fe0f0603806000039038170c0180000
  | 0, 15 => 0xe58e05e378600fe00007e7f0007ffff038003e078000fe3f03c700e018cc00fffe0603ffe000029feb9ff9ff733ffe7ce07f378600fe39ec0000dfe00000
  | 1, 0 => 0xfff50213ffa00003f03b900e01f3000fe4fffdf807ffedffffff00fffffc00fe4f0403806000000fc3eff1fe7ffff03f003fc001ff0039ff81ffde1803f8
  | 1, 1 => 0xfffe0603ffe00000003ff73001fffb7e78e07e300600ec16fd40847fe80000fc0ffc1f807ff01f9e381f8de18000001b0f9ec1980f0e7f6c0000ffe00000
  | 1, 2 => 0xa40a05ce00400edffffc1fcfff803f8fc0ae403805cc003fffc184fff80000a5bafdee7fdffffc0003873000733b7fffa0403ffc00003fffc180fff80000
  | 1, 3 => 0xfbfc001ffffff928100e0100000ffff1ff3ffe33fe10e100885e080048fffffe13fffff003ffc4004ffe00000a40a05c2005c0ed80000073000003b7
  | 1, 4 => 0xe40efc03007ff0000fc3eff1fe7ffffa40a05c200400ec39efbffbdfffffff018001e078000fe39ff81fcdff803f80001fbfc001ffffff6fff7bffffffff
  | 1, 5 => 0x5bf51a31ffbffffd6fd7eff7fefffffa40ae5ce7fc33123f03ff00e01fff861871f800879ff0000017eff000ffffffc0ffc0f807ff01f903b973c01f33b7
  | 1, 6 => 0xfe4e0603806000039e381f8c0180000e78e062378600123ffc0000e0000000fc0fe5cf807ccedc0fc00001fe00000fffe0603ffe0000067c7e7f3fe7ffff
  | 1, 7 => 0xfc0ffc03806000016fc00007fe00000e60e07c300600ec3ffeb973fff733b719f1f9fc9f9ff0fe902b97380173000a40ae5ce005c0e1806c06081fe0cc48
  | 1, 8 => 0xfffa0403ffc000016fd46ff7fe8cfffffff063380600002902b90080173000ff8fffeff87ffffc01c000701e0000702400210000000039ef81fbdff803ff
  | 1, 9 => 0xfe0f060380600003ffc008cffe00048fffffe33fffff1239038100c018000003f1fbfc7f9ffffff93c184e6783c39e78e06037860000000c3e0301e7fc07
  | 1, 10 => 0xe60e060360600f03fffc1fcffffc3fefe4fe7dfe67fcfdffffff84e0180000ffcf07f3fe7f0ffbffffffffe1803f803f003e07f800fe3f93c100e0180000
  | 1, 11 => 0xfe4f0403e67f0e1bf93c184fffffffffc0fe5cf8060000000000001fe7ffffffffffffe67fff1bf93c1f4e0180000ffff0613ffff0f1bf03ff73e0180000
  | 1, 12 => 0x1ff002902b9008010000001b0f9ec000000039e381f8de180000fe4fe7df8060000000000ff000003fffe4f0613e6600003f93c184e0180000
  | 1, 13 => 0xe40e040300600003f03ff00e01fc000fc0fe403807fc0016fd468c7feffffffe4f0613e67fcfdff93ff84f99fffc603f0fbfc7f80fffff03ff00ffffffff
  | 1, 14 => 0x661fff1bffeb973e0100000ffffffff8060c0c7ffc00ffffe003fffc0f04038060000006c3e7b06600000fffe07e3ffe00003ff3c1fce0180000
  | 1, 15 => 0xffffffffe67f0f1bfffc78ce0180000e78ee7ef00600003f83ff80f81fffc0a40a05c2005c0edbf03c100e01fc000e78e07e360600f03f93c184e01fc000
  | 2, 0 => 0xffffffffffe331216fd468c6008000001b001ec198000e40fc008c1fe7ffffa40a040200400e03fffff84ffffffc65bf50211ffa3010169140847988c040
  | 2, 1 => 0xe60ee7cf007ccedff93c184e01f038601b0f9ec180000e3fe3fff8e0180000fc0f0403807f0003fffffffe6180038ffffffff99e03023f93c184f99f0386
  | 2, 2 => 0xffffffff99e0f0e7fffffffe01f33b7a40ae5ce0040000000c3e031fe7fffffe0f0603e07f0f1bf93ff84e0180000ffffffff807ff003f03ff00e0180000
  | 2, 3 => 0xa40a05ce005c0ede902b9739ff7ffff00000000001ccede902b90080173000000000007f83312006c3e7b0667ffff00051a3000233122902b970801733b0
  | 2, 4 => 0xffffffffffe00ffc0fc00ff00000000e78ee7ef007ccedfffffffffe1f33ffffffffffffe00003f93c184f99fffc6ffffffffffe00123f93c100f99fc000
  | 2, 5 => 0xfffae5cfffc00002902b97380170386fe4f0613806000039e381f8dff803ff00000000661f0f1bff3c1fcf99fc3c60240021066000f1bf93c184f81803c0
  | 2, 6 => 0xfffe07e3806000000003e0000003c00fffee7effffccffff93c1f4e01803b0018001e0180000e3f03c100e01fc000ffff07ff806000039e3b9f8de1f33f8
  | 2, 7 => 0xfc0fe5cf807fcedc00c3e0300603c01ffffffff81e0f004610400420000000fe0ffe03807ff003f93c184ffffc3ffffffffff807f0003f93c184f99803c0
  | 2, 8 => 0xfe4f0613e6600f1861c7e072000000001b0f9ec0000c0c798381f0c01803b00001f81c001ff01fffeb900fff7300001b018207f9ffffc00000001fe003ff
  | 2, 9 => 0xffffffff8060f0e7fffc1ffffffc3fffffa05c3ffc00ec39e381f8de1f03fefe4fe613806000039efbffbde783ff9ff8f07e3f8600fe3ffd468cffe8cc48
  | 2, 10 => 0xf9cc0000f0c79e381f8de1803f8e60e07c360600fc3fffff73ffffffb7fff0f9efff9ffffff93fff7f99ffff7ffffffff80600ec2902b9738017ffff
  | 2, 11 => 0xfe4fe613e67fcf1a9028170801003b0a40ae402005cce1bfffffffe0180000fe4fe613807cc003ffffffff99ff3f7ffffffff807c0e18000380300073007
  | 2, 12 => 0xffcfe7fff87ccffff03ff70e01fffb0fe4f0613e07f0f006107e042187fc06e78e07e37ffffffc00000001e0003f80000f9ec0000f0e7fffffffffff33b7
  | 2, 13 => 0xa40ae402005cc003f03f900e01f3000a40a05c200400ec3fffffffffffc3c6fe4f0613e07c0f1bfffffffe0183c00ff8fffe3f8600fe39e28170de1003b0
  | 2, 14 => 0x1b0f9ec7f80fffff93c184e01fc386fe4e0603e67c0f1b9838180c0180000a5bafdee19dcfefe902810080100000fffffffff87fffe3fffc100ffffc000
  | 2, 15 => 0xfffe0603ffe00f039838180d81f03c6ffff061380600000000000006603c39a40a040200400003ffffff8fffffff8fffffffffe7f0ffbffc3e7bffe03c39
  | 3, 0 => 0xfe4a0403e65c0e1bfe3fff8e01ffc000000e1cc0000c0c7ffc0000ffe7fffffffffffffffff003f83c180f81fc3c05bf5fbfdffa3f1e40fc00ff1fe7ffff
  | 3, 1 => 0xffffffffffe00fe3f6fff7be67ffc39
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6dbe7de2adccedcd90c99500040204fff0910bff8aa48d24906087548cc48fff0910bff8aa48f0431228d41954d83643265400100813fffffffffffffff
  | 0, 1 => 0xf92ff8a3d57ff36326f366afffbfdfbc9bcd9abffeff7ef26f366afffbfdfb3ef3b75caf9aac9cd90c99588970386fff0910bff8aa48cd90c99500040204
  | 0, 2 => 0xc92cd8a3d56ff3623aa15f0ab519bb0cf6cdef7d56ffb73ffc2442ffe2a923c78c4fe378655fe202630628ab331b3f923b003d51aa002db4e9d78aa62327
  | 0, 3 => 0xfffcd9abffeff7ef057122fd4b954dff92cd8a3d56ff360d90c99500040204fff3b75fff9aac9fffcedd7ffe6ab277f673e75d5333933ffcedd7ffe6ab27
  | 0, 4 => 0xe309648878aa80fdf7fbffdebf77fffffcd9abffeff7ef24b1628f559dcd8f92ff8a3d57ff360c24c8420aa401234ff41f7dffa33dbcdb4c9d70aa40327
  | 0, 5 => 0xff6ffef7d57ffb7326c2442ffe2a92306d0075c2a800c9cd9001900000020030032000001000000031228001954d8ffeffff7fd7ffff2c02f82080173090
  | 0, 6 => 0xc70c4ee350655b63ffcedd7ffe6ab27f92ff8a3d51aa000e1cec0721e6a807492418222accc6cc003dbbd001d56dcfffffffc00100810d90c995f99fc3c6
  | 0, 7 => 0xfff0910bff8aa48ffff37fafffbfffbc78c49a3786557e0e1cec072146a804fffffffffffffffce1ced9721e6aa0736432657e67f0f1838c2592d8796bc1
  | 0, 8 => 0x31f713ffdeb957ff0820100085022003ffc2442fffbe9e3009001082a80048edb6f9f78ab733b7c78c4fe378655fe31e313f8de1957f8
  | 0, 9 => 0xfff4992bffabb5ace18ec052146a804fff3b75fff9aac9fc43fa28d41f74d849241821d5233123e4bfe28f55ffcd8c78c4fe378655fe1fd9cf9d754cce4c
  | 0, 10 => 0x3873b01c879aa01fffefdf7fff7bbb7c7cc4ff77a655ffadb4e9d78ab723a73873b01c879aa01edb6f9f70aa40327c79c4feb78e55fe7e4bfe28f55ffcd8
  | 0, 11 => 0xb6dfeffe2adcdefedb6f9f78aa62327ffafffe3fd7fffe0000000000000000c78c4fe378655fe31c313b8dc1957d8c78c4ff778655ff3ffcec42ffe6a923
  | 0, 12 => 0x49241821d50220021a211f08a1113b00820100085022003ffc25d7ffe2ab27b6dfeffe2afddfff1e313f8d41956d83823b000851aa00124b16287559dcd8
  | 0, 13 => 0xb00be082005cc243ffffe6afffffdfbc9bcd9abe66f0708c24c842f33fc0e1f7cf6ff778755ff0180019000000200b6dbe7dfffffffffdf7fbffdebf77ff
  | 0, 14 => 0xff6ffef7d57ffb730431228de1955f8f96ff8b7d57ff3731e313f8de1957f8c7dc4fff7ae55fff1e313f8dc1957d836032640001008031e313f8d41956d8
  | 0, 15 => 0xc18c49a3786557e0003da2d001d54dc0680074028000c8324b1628f559dcd8fff0974bff8aac8edb6f9f78ab733b7c7cc4ff778655ff33ec2442ffe2a923
  | 1, 0 => 0xfff0910bff8aa48fe4bfe28f55ffcd8ffffffffffffffffffffe6afffffdfb364326540010081326f366afffbfdfb06d0075fd56ffb731f713ffde1957fc
  | 1, 1 => 0xfffcdfebffefffec003dbbd001d56dcc78c4fe378655fe1248040075408800f92ff8b7d57ff3731e313f8de1957f8c9bcd9a81980f0e7e6c2442ffe2a923
  | 1, 2 => 0x36d3275c2a900c9fffffffffffffffff92bf083d55ee243ffffffffffffffffffffffffffffffe02630628ab331b3fff3b10bff9aa48fffcedd2ffe6ab23
  | 1, 3 => 0xc4ef400655b70d90c99500040204cfac5fe3fd677fe1041020854084448ffffffffffffffffffcec47ffe6a927b6dbe7de2adccedc1b401d70aa00327
  | 1, 4 => 0xc92cd8a3d56ff3633ff37fffffbffffb6dbe7de2adccedf3ef37fafffbfffbc18c49a3786557e31e313f8de1957f80003265400100813e6ffe6afffffdfb
  | 1, 5 => 0x49241821d567736326f366afffbfdfbb6dbe7ddd5333933fdbffbdfddfffde3873b008879aa00c0031228001954d8f97ff8bfd7fff37fdf7fbff8ab733b7
  | 1, 6 => 0x36432654001008131e313f800000200c10c48a350655363ffc2442ffe2a923b6dbe7de2adccedf3fc2442ffe2a923fff3b75fff9aac9ce3cec472be6a927
  | 1, 7 => 0xf92ff8a3d57ff36326c2442ffe2a923c78c4fe378655fe3ffefdf7fff7bbb738f3b11c8f9aa09edb6f9f78ab733b7b6dbe7de2adc8e9d24906087548cc48
  | 1, 8 => 0xfff0974bff8aac8d3fd07df7fe8cf6f3643265400100812db6f9f78ab733b7fffffffffffffffc014000700a0000706400654000008131e713fadeb957fb
  | 1, 9 => 0x3643265400100813ffc2442ffe2a923f92ff8a3d57ff3631c313b8d41956d806d3275c2a900c9cd90c99506643e3dc780074378000c8020c240221e2a803
  | 1, 10 => 0x600064360650f03fffffffffffffffb6dbe7dfeeffcfdffffffff00040204f7cf6ff7fe7f5ffbfffffffde1d57fc06d007482a800c8cd90c80000040000
  | 1, 11 => 0x36432657e67f0f18d90c995ffffffffb6dbe7dc001008100000000fffbfdfbfffffffff77fff7adb2d9f500040204fff3b75fffffaf9ffffffff00040204
  | 1, 12 => 0x3d56ff362c02f82000040000c9bcd9a8000000031e313f8de000320b6dbe7dc0010081000001950000020436432657e61a0c1bdd3dbbdd41d56dc
  | 1, 13 => 0x340650303e4bfe28f11fc0c0b00be083c47fc3412490608fffbfdfb36432657eeffcfdffdbffbdfddfffdecffcdffc3b80fcffe4bfe28fffffdfb
  | 1, 14 => 0x3f76ff76bffefdf700040204fffffffc0890c8d7ffc25d7ffe2ab27f10f68a35075536326f366a06602821fffcdfebff8aac8fdf3dbfd00040204
  | 1, 15 => 0xffffffffe67f0f19fd9cf9d00040204f7dfeffc00100813fcbffb8fd5fffd8b6cb67d62a5c4ed8c00c800f11fc0c0c78c4fe360650f00d90c995f11fc2c4
  | 2, 0 => 0xfffffffdd533393124906080000000000900108088000840000000fffbfdfb0600064220440e03fffffffffffffff49201001d523210000000007108c040
  | 2, 1 => 0xb6dbe7de2adccedcd90c99588970386c9bcd9a8180050e3febfff800040200f10f68a3d47f5363fffffff0604163cfffffffc11103830d90c995f9978386
  | 2, 2 => 0xfffffffc1990f8f7fffffff8ab733b7b6dbe7dc0010081020c2402fffbfdfb36432657e67f0f1bfdbffbd00040204ffffffffd57ffb73e4bfe2800040000
  | 2, 3 => 0x36d3275e2adc0e9edb6f9f7ffffffff000000022accc6cedb6f8628ab731b300000001d523312326f366a06797cf90004082000211122da2f9f08a1733b0
  | 2, 4 => 0xfffffffc2a900c9c1b401d700000204f7dfeffe2adccedffffffffdebf77ffffffffffff9aac9cd90c995fddfffdefffffffc00100810d90c800f99fc1c2
  | 2, 5 => 0xfffbf7dfff9aac9edb6f9f788970386f74f6ef4001008131e313f8deb957fb00000003e66f070bdf3dbfdf99fc3c60640065422000c18d90c995d81d43c4
  | 2, 6 => 0xfffcdfe80000080324b362804403c18fffffffffffffffedb2d9f58a1513b4c18c49a0180050e0d90c995f11fc2c436d3275c00100813de3fbf8de1f77f8
  | 2, 7 => 0xb6dbe7dfeeffcfdc20c240200602801fffffffc0190a814c10c80500040004ff2ffee3d57ffb60d90c995fbbfc3e7ffffffffc47f0b10d90c995f99fc3c6
  | 2, 8 => 0x3643265422100c18e1cec0700040004c9bcd9a80880c0c61a211f08a1113b00003201400100013ffefc62fff7b9b349241823ffeff7ec00000000aa00123
  | 2, 9 => 0xfffffffc00105870db4c9d7fbbfc3e7fff8d7cbffceeecfdf3dbfdde9f57feb64be6d4001008133ef37fade797ff9f78f6fe378755fe3ffd264affeaed6b
  | 2, 10 => 0xc9bcd9a81980f0e7df3dbfdde1d57fc868847c368654fc3ffffffffffffffffffcd9abffeff7efffffffffffffffffffffffe28544ed2db6f9f78abf77ff
  | 2, 11 => 0xb64be6d7e67fcf5adb2d9f58a1513b4b64be6d6225cce5bfffffffd41d56dcb64be6d6005cca53ffffffffbbff3f7fffffffe225c0e18c14e80700a62007
  | 2, 12 => 0xf7dfefff7afddffffebfff8ff5ffff836432657e47f0f10e18ec0521c6a806c78c4fe3ffefffec0000000de1955f8000c48a000005063ffffffffff7bbb7
  | 2, 13 => 0xb64be6d6005cca52c02f82080173090b6d8c7ca2acccecffffffffffffebe736432657627d0f1bfffffff04443e1cffafffe378755fe31e211f0de1113b0
  | 2, 14 => 0xc9bcd9a83b80f4ecd90c995f99fc3c636432657e67f0f18d90c99500040204fffffffe3bdcfefc180019000000200fffffffffd7ffff3ffcec42ffffe9e3
  | 2, 15 => 0xfff0974bffefaf8cd90c995d89f43c6fff3b75c00100810000000006603c393003200000100003ffffffafffffffbfffffffffe7f5ffbfff366affe2bd3b
  | 3, 0 => 0x36432657e65e0e1bfebfff8f55ffed88098c1880880c0c7ffc2442fffbfdfbfffffffffffffffcd80c990f91fc3c0c9bcd9a9dda3f1e41b401d7fffbffff
  | 3, 1 => 0xffffffffffffffffe6ffe6af77ffcf9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 394 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 394 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 394 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 394 then wireAt i else 0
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
  | 4 => 2
  | 5 => 129
  | 6 => 284
  | 7 => 144
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe1c2062e95e02b91
  | 5, 0 => 0x7beb88da7ac4752c7a3a5b6c774ae32e76cdb9c7763e68d472cbfd80717dd9f670535ab8701843996fecf3326db546b16a3cf8b6670cecbb66685213658136fa64d3b4b462c8505862b44fd661acc09d619f788261071784600439965de3488e5cf5d4005acf501f5a58108d58faf97a5895365c587c685e580a1095566daa385430f455521b304b4f3d2be14e112ff04d594ec04b86bd1b4a588dad4414057443e6ca60420eff8a3bff68513986debf389f054834c5e9083370ff83332575d43022ec3129db62162943bd7e2942259c21d4ba4420621f251f6db3321ce971ad187b0ac51568447b139852d21333f2ce12939bc508fe91330766625a04446e89
  | 5, 1 => 0xfd2cf50dfa260fe7f65066bef0b7d883ec8a34aeec4ad341e7834a77e556fed6e3e204cee366f81ae318b60ce3127246e0ad879bdd777e19dd736b9fdbc5f653db5131cbd9c0cef6d9558eb8d793b2d9d73f2d05d731fed8d54000ecd1c1de9cce878daccaae716cca5c6b40c91734afc5e7a398c5baa8f8c581eb3ac4acaba0c49d5127c4270424c2965670befaf77cbeae1fa5b853bee3b828a78cb573a409b1e47b86ae0b5f46abae2090a9791970a96a352da8d7ae9da7b1e51aa37265d8a2364b6c9cbc2a8499fec40598b329709720d5639610c62695b13e6c94b8b354932e310691828d2b90e8e54390285dab8ef0866083d631d883bab8ec8089bb14
  | 5, 2 => 0xfd31fead
  | 6, 0 => 0x2cd85ddb2c81232c2baf016a2ab76cd3286ea39727e49567272c34d22608ac4425efb12c25c7d53c25508ca324de34da23a8da9421cf496120d5dedc20adddeb20954fb31f9210cd1f1fb9041eef54901e6c474a1df9ef811dd816c61c1150261c05c4e21b50c88e1ae6d1ba1ae554351960c388185ae1601838f4ae179512581783d36c162179a0146ef72f146dd67813492dac1246dfb811a82bf0112c6c6110e829b910baeea510943a760ffab6a40f3c20c30f39231c0ee323cf0e5391860d8a4f090cf2a6ea0b6304830a5a9dcf08d38c9606e534f1065b030405d4e6af0573298d0427716303b3b1a20206cbee01b709c80142d29e00f8abef00f128f1
  | 6, 1 => 0x62e4ea6b628562b16211d3f6600439966002554b5e6a7b7b5dbd09885cfc81f05bc4aaa55756509b54f9d623547db45350eb0a3450aa561d508edd31507c18da4fab41c94d5ddf594d54655a4cafcb164bbe22794b976b174ad0615b4aac03c049aa97d848bfad1f47a37985479f638347989971456ec1d04486777543a1de0c41c769554197cdb13fa021c53f26a70a3efd1c1a3e51fe3b3dd752973d277efd3cec67de3cc117773c2d8a3e39ff1b2f395f96ae38cc097535f3bd8134bd92e3344e3108341b2bc133e11100333c7658325fad0132555b3f320d292d31c2f66d31a7d8f9316c6b9a2f1983d92ecc80d72eb1aa0b2e80e4e22e4fb1822dcf7e87
  | 6, 2 => 0x9cbc2a849c6d2e439b5bb1f198d7870b97e6f62397b1bd88975c941897308f85972b5b0294dcaa489318db6d92bbc7dd929e73c6928ecd3d92560f7f9180cfe5917a56a59171756c90fb28698f875d3c8f6a7ab58de1876c8dbce6708ce6acb38cc3dc858bb2f9968b8016b28b34a47b8929a138860da0ad859109908527e32884fccbd183ed973883bab8ec819b4b0880463ebd7e6b005c7ced13987c894c787bc583277b8a6f167a8848dc78fdc95c783486df764d3db5763e5972740114a1721ea4eb71c71b6c70a6f9f570468a1d703428a2700ad3156f0a6fb16c39e43b6a880e4769904ec968ec3d0768a4a40966d2e84a6539ae466460e36163dd55d6
  | 6, 3 => 0xd7565c73d74f21ebd70814ffd6ea99b3d6830cf9d63092f0d43a869fd1cbb03dd11892cecf521588cc9e6016cc294b92cb7a0fdfca20f594ca0622f2ca011952c881f317c762f157c6fa342cc52bb8c2c447a71cc32546b1c3248b03c10631f4bd5ed979bb8fac16b9653685b9071e44b8fb36feb8cf97cab80af229b7fe9d30b7520170b749d50ab57a9931b4576ebcb454cfaeb379ca08b0efa37eb0b62913b03b1c5fafecda51afe6968baea86b6bad81abe0ad27e3b1aa4ba25eaa478fe4a8d3998ba89a1a98a8255610a7e07051a4db89e7a467d71ea413514aa406231da37295e4a10656559f5dd7f59e71b9079e4863729e2dbe589e2954c09e011e31
  | 6, 4 => 0xfff99a19fb615600f9b6ab8bf7679c20f6af865bf617e1c3f61649e1f3c043a5f3544d99f30425eced36436aec887f34ec51406bec41d777eb9456dfe9bd95f2e7ecfe64e7bc1f77e55ed9aae54f2f0ae366f81ae35d42dee23c68c0e0081713dd9ef57edd8e82ecdd8ac6c1dbe1a6e5
  | 7, 0 => 0x64bb1a686438425e6430b85d63ff7f4761b0ce8d5fecffb25eec2d245e4e7aea5ab5abb15a910ab558871ddb560409b255fdc57d54bb11625318e7e352652dd550c1bb7d508edd31502e2e444c86d5c94ad0615b49aa97d8470ecdb246f3f1d645d1eda144efaef63ef2c9303d7b1e3a3d084ce73b9517d9391c69b5375c328c3578c84e313507a630b17a1b2ee5f83b2c81232c242a74e02232fccd1dbf2e791c7f660e1bebd8d51a28899f19e4b4771983ef5b19570811189246be186b8f5c17c2485d17a485a017802805167ebc1d161ad833147be17a147387c8131d3b5411f546a60d83c2d00bd1405f0aab76dc06d33f7405a02dba02c7e1c60122554d
  | 7, 1 => 0xdc851221db27b5cbda5e734ed7c3a15ed2a90af4d11892ced0fb95a8cedaf033ce16f6e3ca94fea2c8357a45c68acfd0c5ca4838c43bc065c41fa15ac32546b1c09467eac08ae272c02871deb95ca379b8687b24b49043bcb03b1c5fb0316723afe37ca7acd99b96aa7319c3a54975f0a42a80b8a4234630a3dc3944a3bebdf8a396f37fa304b735a27129fc9e9fd4829cee05e098fd6fd796f519d99437159c91ffdd07911bcb618ff96af68863d05b85db428985cf5b4385a3bc0f8547b55084df166e84d2c175842625b5824ebd768128f3f3804dee4d7dc3c7c37b7c8fb07a5ac63379fc07f678ba6f2e6ad5427669904ec96941528867108e52655e0be1
  | 7, 2 => 0xfee14d72fb23d5c7faa3a2ccf7679c20f542c7dcf3c043a5ed6973f8ec663512ebf3dd49eb406b8feace13c6e50d18f3e45de151df1b03fdde7c5035dccedae9
  | 8, 0 => 0xc43bc0658ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5080001413208000000208200000000000100000460800000000840000000a0200c9321043006402c8218032104038c01aa6420860104058c830000182641000005040080000000a0202c84100230000128821000014041080302642086000035104200000a0201000008c410800008200440000410802000002c82100000c8410800008201c40000001041010020805100000c141080190a0208600c132104300
  | 1 => 0x8218040000324c8200001928210000101140800006400c40000205042000020a82100000c8038800006aa0840000255042000010a8210000016320800000000c2000050504200002080910000000100400000001c2000000012100002086210000104210800000020020000000000000020820100000c800880000001902000031504200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40
  | 5, 0 => 0x18410318938410d10a2493042ca1c51c62441081c61440c2
  | 5, 1 => 0x1891872c41092861441064441844d21ce1d108910e1d018f
  | 5, 2 => 0x5862871c62551c730410e380105507384144107184184186
  | 5, 3 => 0x1441031441841051061441840c71061851170c3104104103
  | 5, 4 => 0x18
  | 6, 0 => 0x7d975c74418771c70475c78411d75c71c6c6684103109652
  | 6, 1 => 0x91d71c11c71c4638a171c10674975c25d81c75c45f31a15d
  | 6, 2 => 0x1e870e19a19b86965da5966844f85c9dc11185d1a6965103
  | 6, 3 => 0x7290dd70385c85db1d75c86a16110476b75d76175d68772a
  | 6, 4 => 0x68519a16d67171d1c411c71c7647531307110a412fbad11d
  | 6, 5 => 0x7517c72470dc0f411c11c71fcf28476c826d74512d65d461
  | 6, 6 => 0x1ad0e10dd75c91c91da5d72111c7dc721869661704d6871d
  | 6, 7 => 0x15de5d1057c490e74991de2924471dddd71d744705276104
  | 6, 8 => 0x70411d6e4a5d75c84675a19c19d75c75d92110771c
  | 7, 0 => 0x91c91f764724a5971c724924724924928924b6186192491c
  | 7, 1 => 0x6ad91f91c72491a91c91c71ca6165975db5c71c924724724
  | 7, 2 => 0x66965ca1a91c92491ca6491d71c85f7e492472472491cb6d
  | 7, 3 => 0x71c71c86471f6a471c724a9d924921864924724719a64924
  | 7, 4 => 0x71c7dd71d91a91a92971c91c
  | 8, 0 => 0x24924924
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 453 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 453 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 895 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 895 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 433 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 433 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 31 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 31 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (4299310955334660096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_128536__k10_aux

theorem PEqualNP.Outside.V_meta_128536__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4299310955334660096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4299310955334660096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128536__k10_aux.upper, PEqualNP.Outside.V_meta_128536__k10_aux.lower⟩
