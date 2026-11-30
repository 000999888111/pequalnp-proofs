import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75908__k10_aux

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

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xe8e8e8e888888888e8e8e8e888888888e8e8e8e888888888e8e8e8e888888888
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeaa8c888eaa8c888eaa8c888eaa8c888eaa8c888eaa8c888eaa8c888eaa8c888
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8e8e8e8c888c888e8e8e8e8c888c888e8e8e8e8c888c888e8e8e8e8c888c888
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8e8e8a8a88888e8e8e8e8a8a88888e8e8e8e8a8a88888e8e8e8e8a8a88888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeae8e8e8eaa8c888eae8e8e8eaa8c888eae8e8e8eaa8c888eae8e8e8eaa8c888
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 38), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 33, 33, 34, 34, 36, 36]
def r2sG : List Nat := [3, 3, 7, 37, 7, 38, 35, 37, 35, 38, 37, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6619151082755]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdf005136
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000aa000000aa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 21), (6, 7), (6, 14), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 10, 12, 13, 13, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def r2sG : List Nat := [3, 3, 7, 21, 7, 14, 11, 25, 11, 14, 14, 15, 29, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [28643423486734, 18786658094595]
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
  | 0, 0 => 0x1ffe0000000000000000000000000000000000000000000000000000000000001f01fc000000000000000000000000000000000000000000000000000000000018e1c3c00000000000000000000000000000000000000000000000000000000006d0332000000000000000000000000000000000000000000000000000000000000f8cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fff0880000000000000000000000000000000000000000000000000000000001f89fe00000000000000000000000000000000000000000000000000000000001ce5e3c00000000000000000000000000000000000000000000000000000000016d2f770000000000000000000000000000000000000000000000000000000000b7f9df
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 37), (6, 7), (6, 14), (6, 38), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 45), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 6, 9, 10, 10, 12, 13, 13, 33, 33, 34, 34, 36, 36, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [3, 3, 7, 37, 7, 14, 38, 11, 11, 14, 14, 15, 45, 35, 37, 35, 38, 37, 38, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [46356322651651, 48434449351461, 46236013232910, 6786268859942, 48555310842661, 6619285753347]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8335ed57
  | 5, 0 => 0xd975ad84cec1e1d59d60b0d986a435237bde9db21f8672b6058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000f0f00000f0000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 1 => 0xffff00000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x6510c53610b53a5105659105365085735105365145
  | 6, 0, 0 => 0x365105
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
  | 0, 0 => 0x1ffff800000000000000000000000000000000000000000000000000000000001f81f800000000000000000000000000000000000000000000000000000000001861c7c0000000000000000000000000000000000000000000000000000000001e787720000000000000000000000000000000000000000000000000000000001ffe0000000000000000000000000000000000000000000000000000000000001861c000000000000000000000000000000000000000000000000000000000000618372000000000000000000000000000000000000000000000000000000000018788d
  | 0, 1 => 0x1fff000000000000000000000000000000000000000000000000000000000079e3830000000000000000000000000000000000000000000000000000000001f87f8d000000000000000000000000000000000000000000000000000000000186000000000000000000000000000000000000000000000000000000000000019e7c8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffffe80000000000000000000000000000000000000000000000000000000001f81fa00000000000000000000000000000000000000000000000000000000001d75e7c00000000000000000000000000000000000000000000000000000000014506600000000000000000000000000000000000000000000000000000000001fff0480000000000000000000000000000000000000000000000000000000001d75e6800000000000000000000000000000000000000000000000000000000016daff70000000000000000000000000000000000000000000000000000000000baf99f
  | 0, 1 => 0xfb7000000000000000000000000000000000000000000000000000000000028a1830000000000000000000000000000000000000000000000000000000001faffbf0000000000000000000000000000000000000000000000000000000001d750480000000000000000000000000000000000000000000000000000000000925008
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x49e5cb46
  | 5, 0 => 0xddfd62df8dc9fe8e3bc75c353b576e79
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc8100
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (6, 14), (6, 38), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (34, 38), (36, 37), (36, 38), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 6, 9, 9, 10, 10, 12, 13, 13, 13, 17, 17, 17, 18, 20, 22, 22, 22, 24, 26, 26, 28, 28, 33, 33, 34, 34, 36, 36, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [3, 3, 7, 21, 37, 7, 14, 38, 11, 25, 11, 14, 14, 15, 29, 45, 19, 21, 25, 19, 21, 23, 30, 54, 25, 27, 30, 29, 30, 35, 37, 35, 38, 37, 38, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [24447777571598, 18748223857941, 28644146029827, 54125547881241, 24447174381094, 54134742519317, 45338648773413, 6778282120462, 14551720788773, 28643827196686, 46236331546883, 66220629230350, 24245914108686, 45330092854787, 14543767539211, 18787196085507, 24447174378278, 6653913470211, 5593057078531]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 63
  | 6 => 642
  | 7 => 484
  | 8 => 35
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa317ec493b3c7ba0727c311
  | 5, 0 => 0xfb19cb81f71c1030f57380d1f5573c5ef00583dfecf195a3e91de7e5e7e199aee5fc05cee27d0a13e22d262adf181e21de56981fdd1a5b1cdbfe056bd5ef7bfed314d24aca6c600cc8373744c67cb4afc2a8d0b9c0043804b434601dabf0ed46ab025dfaa186541b99bd0b2a93c2511190276fb78fd84635866896f480ac885d78515d0a71e68dcf6edf2b426d4e18e35a1cfb7b59df37c556a707f8552ed3dd54f5dc3a53cccdda50e55d5b4c1417cf4a5e2b084886f7a64639f0e145bd16d2457a8313437c0e453941f00434da33003420ed1031a0c99b28272b931a077bf219106d0915176c4111febad70ca3b5de0af8fa63073c55f90432d445
  | 6, 0 => 0x17da74f3177a9dd217729eb21765f31f16e53d67167b58e8165c8824165bdebe164cdf4914ef6337146dd678131b153c1305faff12ded9d71182c6e910fafe6d108dfb00107ac0640efc98350ee45dff0eccb7400ea563de0df503da0d8147990d7a66490d58cc930ace5c210ac0be340a3edfed0a07784409c80e50097f42550979a5d3082a1dbb07f0940f073c55f90737ed1e071ebcc607183318070b6e2706e4120e06e0d96b06b2fc1b0670b57b060fc95905eca6a305636ce90524aa2c04e292420496165b03e841790334891e032dcf4702d338cd02ba592d027b432e026aed28023e59480209db4901e238270188baf80084b00c004a1d560010041b
  | 6, 1 => 0x329818b032008a2931f34f6830a120d930341d6c30218c363007fae52f7f7b3a2f364e4c2f16dd022ee1f1b52e43076c2d7eac952d6ecb4f2d3cb38d2cfd4cb22c5e54df2baf016a2adefa3b298caa25294072e428ebeb2e28c08ef92884112e282d84df2791efa126be558426b8bfe5266a57682668afb32608ac44254f9c34247f245e245a433323ed20eb23a8da9422cb4d0d21f40ce0212acd6b21203ea3204765262014b8841efa8cde1ed2190f1ec054711de8e6291dd7ef681d815c911d5b97f41cb356241c47a89d1b8989a61b7a5ef31b555faf1af080381ae5086319f58fc019e0bb9919876c8d18a1f77718917f94181b10ba17eb34b817e0b8df
  | 6, 2 => 0x4f5a6fd74ecd1a174e2ee3624dc3a9474d8edfa44d24cf014ce69ba94cd1cab54b0cf1054a56d0d4494735504926b51048948327484290cf47a969a6475821f24693772e468c48ae466a846245eb319d45dc9cc344e3171543a5743a437826e34359614842b0ef40421efd3341a9cd0c4181476140d65020409daf374090fe9340496947404296163fde26393ec0ecb33ec0ec5c3e51fe3b3d12fa423c9524c83bcc4b8e3bc2caa43b5ae4283a75cc833a4c49893a34dc6539f6d3fc39a6d15b394fcac639385a323837a20037ad6894372290a036e64155358231293508d2c834e1be4134b9efcf3456a4b4340c055d33f5467333bf6f823327dd4432998b1f
  | 6, 3 => 0x661766a56610a6ce650bbeb564ef0a7e6412729763b6134d635783f2632c34926327452262e69bc962a8e9786280cd086261cfa96242053b61c51f9f602bb2d3602b50d26002e81d5fb4db715f4b4c0b5f4a5e6d5f16df6a5e8b8a475e71f8f65e3446a55d915def5d319ff65d03b9ec5c7a379c5bfa05395ba056165b33ec8a5b141d745b0c25c35a85e4375a5c30c5599bd1b958dbfe4c58c2049758bcfd2358a5bb285823896557258dfa57201259571324fb563267f6559b0952558acbc4557784d6557159c5552853955518170654f6b5bf54f1735f549d984f542a3bbc542533df53fa7391531098e0528d190e514d96cf50fcb6f2509f321e4f8a3cb4
  | 6, 4 => 0x7deb91e97ddb12777da27d9b7d1d729b7cc86c177c9940f27bf891e37be78f457bdfce387bdd82ac7b54260d7b0126217acc2fde7a9238007a1a3cad7a028f367976ef167953340779422b207901513c7891b1e4787346327863c8f5784a37a478249e1f772d50a8768c834e764d3db5760f11d27602ecb774391d8f7361579772d87a3471e224f471ca993c71a8d4f0718e49e4711aed51706fc19e6f0092436efa09de6ef069c56ee8d5556df384186dda2e476d5d4dc16d19a2926c55d0e46c1c3b6c6b2ac9b66ab50f936a4cb0176a145e3369c083446974934769627b6268bd765a689eda7667b86005671865686700302366fae659669d1aca667b89e2
  | 6, 5 => 0x9679336095c0b75895840d709582637995225003942d0a4993bde836936a0d26934f2dc49309a0c392f6b093923784189223dc859129b3919112e78990defff590d037819081cf04903f194c8f58d8808ef463db8e8f081c8e26e5f78d7584e38c942b108c0b847c8bfbf3508bba63a28b047cde8af4dc708af32bff8ae435ad8a7a9db88a0a542789f2d53c89e9d6fb8912047a88fcfe55885c07c3881d533b87bae71d87347efa863595e3862496c98577c6ff855b4c0984ffe6e4849fcae684952cea83e13715835c35b982fda65e82e41c9182d256fe8287a333827719248239efe58103242c80f382ad80e86ade8073565a801009e77fefa5537f999b0d
  | 6, 6 => 0xaff5a17bafa1915caf5aa227ae7a07f8ae0ad301ade90eb5ade4d713adcd0863ad70d8e4ad2c0b55ac637b96ac451088ac207a85ac0d8531ab6b67d5ab5829a4aaf860f8aaeb2637aa9e82cdaa4ba25ea99d8786a8fc3611a8cc5a0fa76b4f4da7454648a6e386d1a6768364a5da4240a4bc745ba463c125a3e292d5a34fd1cea2dee76ea2aec48fa296fa28a204a732a1ea4d8da1b865c8a1755e4fa1554f4fa0fdb8f19f9abfdf9f6861d19f67cab99f6427a59ea165819e6e1c509dd91c739d6407ef9d00bb7c9cc395079c6f54319c4321e29c224ca49bcf074c9b52b2589b27740c9a006161997f147c99428cac993cbbb599179fc898b5e8a797ef9c39
  | 6, 7 => 0xc8a301e3c8897092c87d0e7ec85246a6c84bbe41c80f6476c803b5f7c7e9128dc7dbd7ccc75cace6c61d4f36c5e610b9c5c9a184c576664ec5342b32c4f09b0fc45ac750c409e391c406c3f6c3a85e1ec3248b03c2d474bfc15a378bc1438dfbc13d0596c116a77fc0aefa8cc060a091bfb4dfb5bf841f7dbf625b31bf3fcb31bea9175dbe9e9cacbd927faabcf80b4bbc0e880fbbc01f92bb9554cdbb2d697cba0cc29ab9a1b450b8fe78c3b853a286b827c90ab7de87c8b792a617b749d50ab73c469db6dc7f86b56049b5b4c8726fb4081b57b369e4f5b3667e10b2eeaacbb2c44ee3b2a179deb2a00218b28d777ab1faa173b19cb481b0499080b027f170
  | 6, 8 => 0xe9414483e7f1e0ade76ac327e6bd54c5e56c185ee54da7b3e542f83be53c6fd6e3c6f487e2ba5319e271cd96e23c15bbe1c1513be0c7af99e0b0c46fe0a3faeae0551cf8e032bb3fdf9bd708dea4ce9ede3eef08dcadea1cdc7c286adc74d112dc530cc6dc4f5ac1dc240b61dbf99c90dba5c180db3264eddaba50fad96a2915d881560bd8078597d6d828a2d59f3171d540a216d51552b6d43a869fd3ca8f6fd30ca07cd2b65212d1c4f305d1a51e2fd1292a87d1085540d02ede41d017e928d000bef7cfdf5c60cf6ae6fbcf16e621ce604b23ce20d3cacdb5173bcd949270cd4223a3cd029b64caf6f347cad9106dc9ac6cdec96844f6c91ee96ac8bf4a13
  | 6, 9 => 0xff4c35b5ff49e5b7ff3a2dc7ff2ee50eff0d80a2fe509454fe133e84fdb4af29fdaefc54fd93ab53fd895fc9fd6000eefd03f230fca0da56fc02cecffba0428cfb4be3ecfb2a5f25fad792e2fad3ffe0facfb439fac5e212fac0f34cf9e348d9f99e9bb1f9400c56f914bcf6f84ec1d4f8005957f794c018f6f9ec8ff6e7a37ff6b5bc52f64d0fc0f62b4b74f615496af5ece40cf4fbad49f421cbc3f3b571a2f38f40d4f38a0ecff2ab5983f1dfc445f0ffaaaef0792bf4efe872aaefa703a7ef9917deef0690bfeeb6c0aeee066d8fed1a4f51ed089abdec9c2465ec5ed828ebed4b1aeb9eebc7eb48bec5eb1a9bc8eafea8e1e9eb0a87e9b79b0ee9b112a9
  | 6, 10 => 0xff99db15ff6a265d
  | 7, 0 => 0x2232fccd21f40ce0216845b420bd10b41eb180c41d0c61251c1160c61b9b06e31ae554351a93f4c61a28899f19e4b47719c2d80519b15e6819728323196939d2196926bf194d07b418bc18ae18b98c2017c2485d16ed244d1658ec56159b56a615303b8814ef6337141f8fdd140ddc3213ec0a3313b478a2134220d911c9fc59108cbea2107ac064106602d21000623e0ecd7e060eccb7400de1f81f0dd0f89d0d7a66490d31a8270c11c00d0be24b780b8bbf6b0b5d6d290a5133e10a4a180909d69a7109c8d28f080127790737ed1e0700687906e4120e06c8af810670b57b0544cdf60499b2c10355f04501dd076b01c0cf2f0185e19d00f26ece002f4827
  | 7, 1 => 0x43cfd022435961484298d5fc419ad8b2417604ab409f8ab43fe16c1f3fd89f2f3f14e4603eca17bc3e51fe3b3e22f7d83d084ce73cc117773ca49d893c5cd0913c394efb3bcc4b8e3b8c25f93b41294f3a9cdd1a3a2919be395780d43913ae5c38f32a203889bf72386dc675376a4f693661bf25358f846f358af98e356e0b5e34bd92e333ac4949332ee49d32b9d019325683a631c32ec331701ec5315f0dca3092a0e2300c253e2ff00c9c2f55b7b22f474c872d6782ad2ceb381e2c9d909e2b3beed92ad2a9b42aa9504829f7564d29667be1292e66d928f2496d28a5bcb426f479f926c74c062668afb324f1d90e2326239722f2b39022d42c94225227cd
  | 7, 2 => 0x664a2e4d6640f86d6535248a644d152063d8096f62a89ff7626c61f960c081b7608a602b606aaea56013f4555fecffb25faaa4325db7a25f5d319ff65d017f515b69bf095b1760205a0f56b159d31add58bcfd23571071d556713ef9563a363755a96084555e780a55119db154bb116253fedf8752b2351452652dd55169512f51646639510cb0e1509f8ca3509cfade50429db54f85907a4f2308104f1c75a54eb1e7524cccf8674cae6cf64ca3de694c8d80f44c50a0f34c1021324b36c4a049d837ae49c137dd48a30f4847c09368479da6ee477294e6472d13a346f3f1d646e757da46cd9c5045d1eda14541e84844efaef644aae862448b58424488eff6
  | 7, 3 => 0x8b1d15ca8ae474e18ac1d328895dd9a188c8f860889ee77a888801688726336285b3ccb184fccbd184d2c17584135e9583f3378c83b31a7d83490ab0825e62e7824f20f6812fe8bb80cb920780b185228077f7197f2d59fd7db0481d7c3a52057b3302f57ac3e1087a98c0657a9238007a5ac63379e8d72b794886ac78e4f5a278ba6f2e78101b4377e48d25770282c076abcfae764d3db575a33707748bed827278be2071e3fb2171cfbe3471cfa26f71ca993c71a8d4f070f150466f36b6b86db5f55b6d7b8cdc6d5d4dc16cb455396c33a3606bbf6b7e6afb3f026a75398c69da45856941528868f8c50e684cac42679e3ab8679b211f6722ad0067103ec5
  | 7, 4 => 0xa99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca85bc329a837e8f9a77db8c7a64e8b36a5ef21d7a5d0888ea5cfa42ba4ae5f18a4a77657a3ac4ce7a32c9765a0c6aa12a039bc459f57d0349ee8d9bc9deb9d439ca6bdbc9c31e4e49c0a3ca09bea8a5f9b0e75849aa7bad89a385a6c9a31aaa69972845b9941b9169839f57d97e4107297942172976de83c967edfc895546bd09549597394ea215094dbd1b49492ddb29437159c935864a69353153f93494f8992a935379244de839242763790dec3a290943691902d5b0c8f8b65ae8f0950aa8ef463db8ed4acb68e9d72eb8e95d4808e6a85208d8425078cac4f718c0b847c8b9a7c8c8b3625d8
  | 7, 5 => 0xc8a2587dc8357a45c7abb727c724aea6c66c1ee5c629c73fc5ca4838c58557c3c5825014c3753fb4c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc060a091c026c9e4bf75efa6be769f18be620e8cbd4fdec7bc0e880fbbc01f92bab4727aba47a138ba427f45ba2b822dba11faf3b99fd817b9653685b8db3bf4b7f96484b7794bf6b749d50ab65b2236b6498d71b5f8321ab5e0fc76b4659c05b4505508b40e899fb40c0b47b3aa32ebb275c1e6b19e29acb1838f47b0b06ff8af99e6ccaf359018aeaf7316ae08364cadf62d26adf473f8adcd7c31ad7136f2ad70d8e4ac719787ac272790abb1a6e8aba7945fab7128a0aac32e09aabb0592aa6baa8b
  | 7, 6 => 0xea5d0618e9e3dfc4e9877a69e7baf5ffe78c552be72b167be6eaac2be666e665e6527f1ce604fcffe5f93c5de5f2c308e45de151e4386609e27a972be2760958e1f09bdde1edd638e1df1b87e183f5d5e0637ff5df1c1212df1b03fddea4ce9ede53bb01dd44ebefdc9a6785db3264eddb27b5cbdae1e332dabcacbbdab6ff36da5a94e6da067d68d8af2972d80e38fad7c3a15ed6363344d43a869fd35f5289d358ca24d2c7c583d1c77aa0d175aa0ed111535ad0774f61d03a22d3cff609b7cfa211b3ce8e225ccdef810bcd52d7cdcc3c097fcc2059facbd6d1cbcbcb9f73cb78c448cad7f953c9d81675c9ac6cdec98e47ffc972257ac90dcec6c8de18bc
  | 7, 7 => 0xff0a3806fee14d72febb539efeaa4057fdf4a2a0fd1304b1fc68aba3fc4e4806fbadfa39fab21684fa359d84f99e9bb1f92dd199f8ec2452f85d4df5f75ba0adf687dafdf542c7dcf38a0ecff2feec90f1dccc71f04782b3ef96d1c2ef2e9b0fee9b0dd6ee12c54ded95a377ecf9a39fece046c1ec7b5624ec58a0dbec4ae460ebed4b1aeb5f51f7eac36ef1ea7e1bbf
  | 8, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d8af2972d43a869fc02871debc1d1430ba47a138b749d50ab40748eeb03b1c5fa5d0888ea4234630a0e187959437159c8f8b65ae77cbd18269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaa8a8aaaa8888000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8
  | 0, 1 => 0xc3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000fafaf0f0aaaa0000000000000000000000000000000000000000000000000000fffffcfcffffcccc000000000000000000000000000000000000000000000000fff0fcf0ff00cc00000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 2 => 0xf000f00ff00ff000000000000000000000000000000000000000000000000ffffffffaaaa88880000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ffffeeee00000000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 3 => 0xf0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000fffff0f0ffff0000
  | 0, 4 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000005050f0f5555ffff
  | 0, 5 => 0xf0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000fafac8c8fafac8c80000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000fefefcfcaaaa0000000000000000000000000000000000000000000000000000ffa0cc80ffa0cc800000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000f3f3f0f033330000
  | 0, 6 => 0x9999999999999999000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa5555555500000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000f8f8f8f888888888000000000000000000000000000000000000000000000000aaaaaaaaaaaa888800000000000000000000000000000000000000000000000000000f0f0000ffff
  | 0, 7 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e00000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 0, 8 => 0xfafaf8f8aaaa8888000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000fffff0f0aaaa0000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fffaf0f0ffaa0000000000000000000000000000000000000000000000000000cccccccc33333333
  | 0, 9 => 0xffa00000ffa00000000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f00000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffffccccaaaa8888000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc
  | 0, 10 => 0x222200002222000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000003f3f00003f3f000000000000000000000000000000000000000000000000ff005500ff005500000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 0, 11 => 0xffff000fffff000f000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000fff0fff0ffa0ffa0000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 0, 12 => 0xcfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fffffcfc00000000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffaa0000ffaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 13 => 0xfffff0f000000000000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000ff00ff33ff00ff33000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000ff00c000ff00c000000000000000000000000000000000000000000000000000ffff5050ffff50500000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f0000000000000000000000000000000000000000000000003333000033330000
  | 0, 14 => 0xffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ffffffff0f0f0f0f
  | 0, 15 => 0xffccffccff00ff00000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000e0e0e0e0000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000ffffffff11111111
  | 1, 0 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000005555777755557777000000000000000000000000000000000000000000000000ffffcc88ffffcc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8
  | 1, 1 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000323232323232323200000000000000000000000000000000000000000000000000ff00cc00ff00cc000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000cc88cc88cc88cc880000000000000000000000000000000000000000000000000000ffff0000aaaa
  | 1, 2 => 0xeeee0000eeee000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000ffccffccff88ff88000000000000000000000000000000000000000000000000fffff0f0ffffc0c0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 1, 3 => 0xcccc8888cccc8888000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ffff0000ffffcccc0000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffddddffffdddd000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0
  | 1, 4 => 0xcf00cf00cf00cf00000000000000000000000000000000000000000000000000ffff0000333300000000000000000000000000000000000000000000000000000000fafa0000fafa000000000000000000000000000000000000000000000000ff30ff30ff30ff30000000000000000000000000000000000000000000000000fff0ccc0fff0ccc0000000000000000000000000000000000000000000000000fffff0f0fffff0f00000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ffffffff03030303
  | 1, 5 => 0xf0f0f0f0000000000000000000000000000000000000000000000001111333311113333000000000000000000000000000000000000000000000000000033330000ffff000000000000000000000000000000000000000000000000ffffffff0a0a0a0a000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000f3f3f3f300000000
  | 1, 6 => 0xfff0fff0fff0fff00000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea0000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000aaaa8080aaaa8080
  | 1, 7 => 0xf0f0f0f080808080000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000005f005f005f005f000000000000000000000000000000000000000000000000ccccc0c0ccccc0c000000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000ffffffff000f000f
  | 1, 8 => 0xffffccccffffc0c000000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000ffffffff00000f0f0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000ff00ffaaff00ffaa000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000f3f30000f3f30000
  | 1, 9 => 0x77007700770077000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ffffccc0ffffccc0000000000000000000000000000000000000000000000000ff80ff80ff80ff8000000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000000000000077777777
  | 1, 10 => 0xffff0055ffff0055000000000000000000000000000000000000000000000000eeeeccccaaaa0000000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffff8080ffff808000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000f5f5f5f5000000000000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f
  | 1, 11 => 0xffaacc88ffaacc880000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ff55ff55ff00ff00
  | 1, 12 => 0xbbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffff5555ffff0000000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000ffffccccffff8888000000000000000000000000000000000000000000000000f8f8f8f800000000000000000000000000000000000000000000000000000000afaf0000afaf000000000000000000000000000000000000000000000000000000ff00f000ff00f0
  | 1, 13 => 0xff330000ff330000000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444
  | 1, 14 => 0xfff0fff0000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f100000000000000000000000000000000000000000000000037373737373737370000000000000000000000000000000000000000000000000033003300ff00ff000000000000000000000000000000000000000000000000ffffc8c8ffffc8c8000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ff00ff00ff00cc00
  | 1, 15 => 0xf0f0f0f00000000000000000000000000000000000000000000000000000000f300f300f300f30000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff3333333300000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000bbbb0000bbbb0000
  | 2, 0 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ccccccccc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505
  | 2, 1 => 0xffffffffffffff0000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000fffffafafffffafa0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe
  | 2, 2 => 0xcccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 2, 3 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000000f000f000f000f
  | 2, 4 => 0xeeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffaaffaaff00ff00
  | 2, 5 => 0xfffffffffffff0f00000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 2, 6 => 0x555500005555000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50240a084038180a0440180802004
  | 5, 0, 0 => 0x10180a08102840041f02821404060f01422a030e8700a08501808281b0ca80c041a0a06543006028202ea16070180a0850184004050aa80c041402845406020304c22a12010180a11501840040f04280c1c0d028214040c0301410a0b038180a085
  | 5, 0, 1 => 0x38180a0818280c0406138014040c028205ea03010b80a245038300c050428600e06028b5406100101458a02158180a085018a80c050428081806040a5404280301410a10050180a08501808442704281c0c0504099406021286c48a230800844215
  | 5, 0, 2 => 0x1808780508a8600e06040a541c390481410a0308008103b501808741b0028080c39028114700a0301410a03080080c3751b0080c0518a8086a0602899404280302052a10010180a345060180a0819a8400432030854060e0301462a03010180a045
  | 5, 0, 3 => 0x12c040602929406102485032a0301120020850111c0c050428600e05040bd40602048148ca45010180a08501910860504280c044212891482020301410a100101880085018fc0c2704280c203e1289140610010187aa02060180a2d5
  | 6, 0, 0 => 0x872050406c5ec00018600c05040cd80003080080c55043000060203084361960000c040602820a8c00018409c05120cd800030814c0c0516b000060203084341960000ca0060282098c00081480405040bd8001801018720814b000040602820365160000ca04f0301410c00018409c3e0289180007030e40a080db0009a021c814104c6
  | 6, 0, 1 => 0xc20500302052c00018089c4202891800032e8080c0516b0000002060180a0850000c040602820b8c00268400439040a580010030e40a2d19b0000602240e8104c60008c20020301410c00010184e050416d80038290080c05043000065a010180a0860000c20590301410c002c0080c390282180003010180a082bb0000610010180a566
  | 6, 0, 2 => 0x400406168a4b6c00080087205040bd80023080fc0c05043000060613814103360000c20020308432c000184004221d021800631c0080c05043000063801018c408600040040602820a2c00308080c390282180002030e40a0830300004060f014101b60000cbe020301410c00010183c1a02821800032f0080c0814b0000406028b4985b6
  | 6, 0, 3 => 0xcd4020301410c001c0080c05041958005a01018720516b000065801018102960000c203f0308432c00018400405041a580003010185a2934300006020406c522f60000c0e060282098c001c0080c39028218000308008ce083330002c10010180a086000400405041945ec000197804481d02180003030145a332630002002320180a2d6
  | 6, 0, 4 => 0xc20070302052c00390400c71040cd8000301018102930300006100105010196001c020060282066c000b0080c050404580010360180a0819b0002002110e40a086001bc20020302052c00019b804060282180003368180a082e3000206c1f0180a0860000c2006168a466c00018e00405168bd800031c0087805043000065e358180a086
  | 6, 0, 5 => 0xe004390481410c00018e0f806028218001001050f605043000061001120107a60000c20790301410c00018400408148bd80078080080c05043000200e030e40a08600008d8420301410c003b8400406029d980018010e40a0817b00006610101810296001d420020301410c00080080c05041d180010039cc0c050430000610220180a2d6
  | 6, 0, 6 => 0xc20021102052c0001840048102821800031c1400c0504300006100101900086001c8207f0301410c00019680406168a5800031c0380c0516b0009a38010e40a0860004004390a01410c0001840fc0602821800061c814101b19b000065e01014102f60000c2050028205ec00018e00406040a58000308008fa05043000060211014104c6
  | 6, 0, 7 => 0xc04140282098c00018080c1a028b580038010180a2d2db000046403014101b6000080c080d8a4b6c00010187205041a1800101f0187205043000063801120740860000c20021282048c00018080c050421d80003010180a084330000685010180a086000400405168bcb6c003904004064202180003010180a830db001040203014944c6
  | 6, 0, 8 => 0xc2002030211cc00018080a08179818000303020362919b0000442030e40a0860000c7006028211ac00378400405040bd80003080145a2f19b0011803220180a086000400c050419466c0001a2c040602821800032c0080a0817b001041001018942960000c208a0322410c00018080c05042218000b01018720504300006100701810296
  | 6, 0, 9 => 0x1c00405040bc98c00081400c050416d80003082480c050430000658010880a0860000c70070301410c00018400406028b580003010180a081330000691010180a086000400406040a4b6c00019840405040bd8006f1c0080c050430000610480180a8f60000c2007028205ec0001018720814931800031c0180a2d19b00006100105010296
  | 6, 0, 10 => 0x926061c81410c00018080c05088b580003080fc0c0516b0009a101c814103360000cb402028b45ec0008008903a0416d80003080080c0523300004061c814105c60000c7002028205ec002d0080c390282180003080080c2516b000061d480180a0860000c203e0302052c000c0187205040cd80018038080c05043000bc0203014105b6
  | 6, 0, 11 => 0x400c05168ccb6c000184004980282180058010180a082db0000638010880a0860008c04060282098c0001014101b1796d8000308120740819b0000618010180a2d60004004061c88432c000192c04060282180003010180a084bb000060221018102960000cbc060282066c004b04004060282180003080092a054a3000e01001020522f6
  | 6, 0, 12 => 0xc04061086498c00410e00406029298000302820362f19b00c700203014100070000c20020282136c00018080c081497180023080080c0814b000065a0101810296000080c0504130a2c00090e0040602821800020301410602db0000e061c814104c60000d34020301422c00410400405250bd800034c8080c0516b000061007014102f6
  | 6, 0, 13 => 0xc0c05040ccc0c00018e00414028218000308008263a0430000602032740a086000400e061c82052c00290740406028218006f080180a0819b0002002028205e5b60000c208a0321010c0001a28040613821800021c814102f26300006020309c0a2d60000c70020304c10c00019600c05040cd80061010180a082db001380203014105b6
  | 6, 0, 14 => 0xc20a40301410c00018081806028218005a010180a2d2db00006a3010180a0860000d44022181410c0001840043a042858000301014106817b00006101f014102f6000400439040a45ec005004004060282180038010180a082db00004060f014104c6000400c392481410c00018e004064f8218009e01018720504300020020302052516
  | 6, 0, 15 => 0xc0442028205ec00018fc0c050406d800031c0081a05043000e41001018e22d60004004060f02052c00380400406028b580003081fc0c0516b0002002360180a2d600040042202820b6c00018e07c06028218003801018720814b000200254018102960000c20a7028205ec0001a980406040a580003010184a080db00006020301410a56
  | 6, 1, 0 => 0xc0406028215ac00018404405040cd80003011380a1b123000e410038180a086002b02002028205ec005586004060282180003510081205043000200e03014105b6001c07002028205ec0001808102917931800032d0180a2d19b0003a02030e40a0860008cb0020301410c005504004060282180003011200c2704300006a9010180a086
  | 6, 1, 1 => 0x20820060292866c00018080a081797180003010180a0808b00006101f8180a0860008c2002028205ec00019680405040bd80010010500a082db0000c050406c665b6000080c390286c5ac00018080c05042b9800032c0080c210cb00006100312410296018e00406028211ee0001840040612821800034f0080c0814b0002052010180a2d6
  | 6, 1, 2 => 0xc2002108645ec0001018720504099800035900812050430000c3902820664c60000c3a020302052c00018402805040cd800020301410682db000203e03014105b6000400405040bca2c000184004b10282180010038e40a0817b0000610011380a2460000c04060282160c00118e004060282180010010e40a0857b00006020301410306
  | 6, 1, 3 => 0xc70020308432c00010187208149a180003080080a085a30002002030145a6560000c20b30301410c001c0080c050414580023080084405043000061003014101760000c206d0301410c0001a6404060282180003010180a4a08b0007007030e40a0860000c20020301462c00080080c39028b580003080089c251230000602030040a086
  | 6, 1, 4 => 0x1c804063882036c000184004221086580070010180a080db000067f03014101b600008c8060282098c00011b00c050406d80003070180a082e30000406040a4985b60005870020301410c00080083c05040bd80003080096a05123000065d01018102960000c04060d8b452c00080187208148cd80002210180a082db00070021c814102f6
  | 6, 1, 5 => 0xc0c08148cc98c0001a780405040bd80010011900c0814b000063801019740860006004061c8145ac00080080c05042e58008c081fc0c050430000602170180a086018080c130282036e005c04004060282180003082dc3805043000e010028205e336000e004060f01410c00000600e06028214001022018720504300006020301410b66
  | 6, 1, 6 => 0xcbc02030145ac0001840a006028b5800380701872050430000638031240a086001c020020301410c0001af80406028218004d08008720516b00006103c814102f60000c70bd0301410c00018400406168a580052010180a080db000040602820b85b60000c20bc0301410c00018400c05042ed8005a010180a082db000061024814102f6
  | 6, 1, 7 => 0xc20440302052c0001b080c0504181800c1018380c05043000061d01014102f60000c2002240e85ac0001840044812821800030301410332e30004610030141033600040040610864b6c000800890641d021800032d0180a0819b0002002360184a0860000c04c00302052c000184004210a065800031c008102917b0002002032fc0a086
  | 6, 1, 8 => 0xc04050d8b45ec00080e40a08178cd8000203014101b32b00020020301410c860000818061c81410c004127804060292980003638080c050430000610030843233600040044e3601448c00080180a081994580002030e4340504300020020301410c660004004396281410c00620400406028218001001078280504300006100101410c36
  | 6, 1, 9 => 0x400c1e0282066c00018080c0504339800030812428050430000610480180acd60020820020301598c00018e01c06040a580038030e40a0819b00006cb010180a086001bc2002030145ac0001968a606028b580003083280c050430000405040bc985b60000d1602028205ec00018400c0504325800032c0080c0516b000065d01014102f6
  | 6, 1, 10 => 0xc04060d02052c001c0080c081496d80010013440c0516b0000610011380ad060004004061c89410c00018400405168bd800030800878050430000605040bc664c60000c2006028219ec0008008c805040bd8001001020522f2db0000661010180a2d6000400c4902820b6c00018400e06028b58009e010180a082db0000602030145a606
  | 6, 1, 11 => 0xc20b76281410c00010187205040c18001d010180a082db0000610040a45e336000080c390282022c00080fc0c390282180003082900c0814b0009a021c814101b60000c7002030145ac0001840043a0400180003080180a086930000602040a4d02f60008c20020308432c0041040040602a0d8006f081100c050430007002320180a086
  | 6, 1, 12 => 0x80c050d8b4b6c00018080cd60282180010010e412050430000602240e8101b60000c04061282098c00018408805040bd8000308008440516b000063803020523360000c7002030148cc000184004066a82180010010180a4a6a30002002270e40a2460000c04061382032c00608d804060282180003698080c05043000065003014101b6
  | 6, 1, 13 => 0xc700e028205ec0001018722702821800030309db205043000060227014484c60000cbc020301410c0001840a006028218001001018421e0cb000e010010e40a086002ac061d0301410c00018401c06028b580003083600c0516b000063f03014104c6000400c39028202ec00018e0880602821800036b8080c0504300006100101810296
  | 6, 1, 14 => 0xdba02030145ac000181c0c050406d80003080089c2414b001b810010180a0860000c200202b6db4c00080080c051696d80003010180a111230000c05040cc985b6000080c39028b498c000c0086a06028218000308008280516b000061001120740860000cba060282066c00018080c08088a580003080fc0c0814b00006060286c5a336
  | 6, 1, 15 => 0xc0406028b4d0c00018407c06028b580003081409c051230002006040a4665b60004004061c8b452c0001840044e0280180003080180a0846b00006020d014102f6000e00405040bcb6c00018400c0504381800020302052682db0002002190180a0860000c30020302052c00018400c2124865800036f8080c0504300006020301410de6
  | 6, 2, 0 => 0xc2002033a5d0c00018e00a08178cd80003080080ce773300006e5010180a2d6001c02002028b45ec00018181029340cd80003720080c0504300006e3010180a08600040880602820b6c00080183c49028218001001089c405043000065a298180a0860000cb0020301410c00460400e06028218000301015c20817b00020640301410336
  | 6, 2, 1 => 0xe01c0602820b6c00018400425040bd8007201018e208263000e00203014104c60000cfe060282098c00011b00c050413180003080080a0817b000061001019d40860000c04220282036c00018080c2d14931800032c0fc0c05043001541001014102f600230060e0301410c0001a7004060282180003011080c0516b00006020309c10296
  | 6, 2, 2 => 0xc04140282036c0001841d80602821800030106828050430000610010880a0860014804060282098c00380400406040a5800031c0080c25043000060202820222f60000c203f028205ec0001840fe06040a580010011b00c0814b0000602030145a5c60008c2002030145ac00019680406028b580082010180a4a0db000061001019d6086
  | 6, 2, 3 => 0xc70f00301410c000101872080d8a58000301018420508b00006101f8880a0860000c70022701448c00081480406040a580010028205e332db00020021c8145a2f60000dde020302052c00018600405040bd800030800844250430002002030145a516000080c1a02820b6c00018e07e06028218000308009dc0876b0002007030e40a2d6
  | 6, 2, 4 => 0xdba020301410c00010180a083293180003080080cb50cb000e00202820362f60000c1c060282022c00018084e05040bd80003350080c0516b000e41001019e20860000c20020a01410c000c0400e0602821800820c0080c050430002002030780a2d60000c706d0301410c00018e00406028c5800380301410332db0007002030e40a2d6
  | 6, 2, 5 => 0xc2002168a45ec00010180a080896d800101f8180a082db000200203020526560000c20020681410c00018400c49028b5800034f0080c0516b00006f2010184a0860000dec020301422c00080080c39040a58000308009ea05043000200203094105b60000c200203021e8c00018400c05043cd80003790080c050430000602028b45e4c6
  | 6, 2, 6 => 0x8c04060282036c00018e00406168a58007208008e20817b00006100101842f9600040044e02890b6c00018080cf8040a580010010180a087bb00006100309410336001c02002028205ec0001840fe05040bd80010011b00a0817b000bc02030e40a08600040a0061c81410c00018407c061282180003070181205043000060b010180a086
  | 6, 2, 7 => 0x1c87002031c410c00018080c050d80180003011080c25043000061001014110260004004060282202c00018180a08088cd800701c0080c0504300006383f8180a0860000c20020289200c00380400405043fd80038011b00c0504300006107f0181029600040040638821fac000800890391d02180003080080c197e3001f6100101810fa6
  | 6, 2, 8 => 0x30e8080c0516b0015810010180a086
  | 7, 0, 0 => 0x4600c20020302052e03080080c0504331c061001018420814b800060203014105c65580c20b70301410e001184004060282180610010147408123800065a010180a0860184206020301410e03080080c0814be9c0638010180a0812380c20020301410d475580c20020302052e0308229200602821c0602030840a08263bec06100101810297
  | 7, 0, 1 => 0x184004730301410e00080087205040bd80610480080c0516b80c700203014e208701c1c2002028205ee0001840040610865806a2080080c0814b80c040602820362d700040040602820a2c03080080c0583021c0610010180a0882b8002007030e40a086018400405388205ee03080086a0602821d0403080080c0516bc100610010180a087
  | 7, 0, 2 => 0x18400406028205ae03080080c050c8b5c0610010180a25043840040602820485b70184004068501410e03080080c0504401c0010010183c0504300c20020301410e8701c2420020301410e001c0080c390282180610014200c05043840044e03014105b70184004060282106e031c0400406028b5c07071c0080c0504380c2002030145a2f7
  | 7, 0, 3 => 0x2684004061c81410e00018400408148bd80602271080c0504380c200602820483375580c2002028205ee0386040040602821c0610270180a0819b80c2002030145a5b70000c0405040bc98c18080080c3902821c0610010180adb04380c20020301410ed7018409c3e0301410e03080080c051d0b5c0610010180a8904380c200203014110b7
  | 7, 0, 4 => 0x4600c70020301410e03510400405040bdc0610010180a2d3b3a08060203014101b7018e004061081410e030800890061d021c0610010180a08733c1c200203014105b70822804061c81410e8c018400405040bdc00031c0080c0814b00c200210814102f75580c70020301410e03080080c05250b5d446f080080c0504380cbc10010180a087
  | 7, 0, 5 => 0x80c0504130b6c4d018400406040a5c00032e8080c05043000060203014362d6000400c390282066c72018400406028b5c060203014101b17b80d140203014104c701840040602821f2e03480080c050406dc0658080080c05043a310410010180a08701a8870020301410e03080180a71040cdc06101f8080c05043934060203014104c7
  | 7, 0, 6 => 0x4004640301410c00080080c081496d8e410010180a7104380c040602820365b78780c20020301410e03080080c0504439c06020301474080db80d6e1d010180a087018080c050406c32eab080080c050416dc0610450080c0814b80c2002030145a29701840040602c3410e8201840040602821c06f61c0080c050438400448030e40a087
  | 7, 0, 7 => 0xc2006040a466c00018e00405040bd8060203014104a0db80006020302052686019682002030145ae8c080080c050416dd5610010180a0825380c044803014104c701ac870020301410e100101842050416dc0003080080c0516b00c20020301508087018400406028205ee00018180a0819931806100108428050439dc0610010180a2d7
  | 7, 0, 8 => 0x1840fe020301410e03080080c0531021d1803080180a0819b80e2210010180a087080086a061c81410e0308008440602821c0638010180a0808b80c20020319c0a0870184004480302052e03080184205040cdc0710080080a0817b80c04061c814104c7018400406028e810ea2080080c050416dc0610010180a080cb80c2002770180a087
  | 7, 0, 9 => 0x1840044e0282048e031c0080c0902821c06108a8080c05043934061001014102f78a00c20020301410e03080092a06028b5c06100101a260504380c2002030145a947559c820020301410e10011cc0c3902821c06a2080180a0819b80c203f0301410197018416e02030145ae03080080c39040a5e2403080080c0504380c20020301410667
  | 7, 0, 10 => 0x1c6870020301410e0308464040602821c0610010180a088c380c708a010180a087000400405040bcb6c03010180a080d8a5c0610010180a086d380c20020301411177080080c39028205ae03082280405040bdc9a031c0080c0504380c2002030500a0870000c700e0301410c038b040040602821ce003080080a0817b9c8060203014101b7
  | 7, 0, 11 => 0x18400406028219ae03080080c0504145c00031c0180a0819b00c2002270180a2d7018400448028205ee03080080c05040a5ce010010180a0817b8000610028205e3368e80c20020301410e9a080080c3902821c060203014102d26380c211c01014102f71180c20020301410e030846c040602821c0038010180a082db1c80610010180a087
  | 7, 0, 12 => 0x18e004061c81410e03080080c0504171c0003080080c2504300cb410010180a08701adc04060282036e030800890051d021e3e03080080c05043934200203014105b701840051e0301410e03080087205040bdc0610010180a2416b80c7002240180a087018400406040a5dae7701840040602821c061001018102d14b8400406108780a087
  | 7, 0, 13 => 0x184004069081410e00018600406028218209001018720504380c2050010180a087018400406040a5cce0001840044e0289180610010180a7116b80c2002030e8101972680c20060282066e034d0400406040a5d041001018720504380c2120010180a0870000c04060282022c00018407e060282180610030849205043841140203014105b7
  | 7, 0, 14 => 0x1a4004060282098e100101872051d021c2002030e40a080cb80c200203014112276080c20020301410e03080080ce9028b5c2002240180a082dba08060203014104c71c04004061c81410e03080092a0602821c00100301410332db0002002030e40a2d60184004060282128eab01841140602821c2002030e40a0817b80e0e10010180a2d7
  | 7, 0, 15 => 0x18400c390282066e030801c040602821c061001018102917b80c209001018102975580c2002030145ae03010180a080d891c0638010180a0816b80c20020348c0a0870184090060282066e00018080c05169318061001015b60817b80c2002028205a2f7018089c060282036e03010180a0817931d0403080080c0814b80006020309c0a086
  | 7, 1, 0 => 0x184004ee0302052e8c018400406028b5c200203014105b82b800e41001018e208601840044e0301410e03080080c21028b5c0070080080c0504300d341001014102f7018416e900301410e0001840fe060282180010011b00c0504300c040602820985b7018e020020302052e00018400406168a58060203014740826380c040602820324c7
  | 7, 1, 1 => 0x1840040602a7c10e03080080c0504285c0010290080c0504300cbc02030147408701840040602b9c10f2401840040602821c060203014e2080db80d4410010180a2d7018080c050412898e03080080c081496dc0610010180a0812380c2002270184a0870184004060981410e031c268040602821c061001018740814b80c20020302032297
  | 7, 1, 2 => 0x1a40c2020301410e03080080c05042bdd0403080080a0817b80d4410220180a087080080c390282052e10010180a081696dc06100101a4e0504380c2002930180a0870184004060e01410e03080080c08250a5c0610010180a0892ba30200203014e2087000080c390282036c03080080cb502821c065d080080c050439c82002030e40a087
  | 7, 1, 3 => 0x18e02002028205ee03010180a0814931c0003080080a2d17b268200203014105b70184250020301410eab018080c050406dc0010010180a0832b00c200203014107a701840040602821f8e03082400405040bdc061003014102d19b8002002030e40a086082dca4020301410e82018e0040602821c0658010180a080cb9c8060203014104c7
  | 7, 1, 4 => 0x18400405040645ee030101842050406de5603080080c0504380c0406108680a08701ca820020301410e8c55840040602821c0610010180a0894b8000638010180a2d64600d44020301410e031c0080c05040bdc000301018101b14b00c2002028205eff70184236020302052e031c240040602821ce403080080c0814b80c2002033a40a087
  | 7, 1, 5 => 0x9600c20020301410e00018400406040a580610011209c0504380cb40203014102d7018e0040602820b6e03080080a0817999c2002271b00c050438003002030e40a086018e00406028e810e105b8080c3902821c0638010180a080cbbec0610010180a087018400467028205ee03080080a081796dc069a080180a0819b80c2002028e8102f7
  | 7, 1, 6 => 0x8240040602820b6e03082280406028b5c06b7010180a0826380c200203014112e7018e004060282094e000197804060282180003081400c050431340610010180a2d70184004061081410e031c0401c0602821c06100101842050cba08200203014105b70184004220282032e00268400439028218061001014104a17b80e5a10010180a087
  | 7, 1, 7 => 0xc04050406c5ec03080080c0504341ce403080080a0817b8400e02030e40a08701bd820020301410e03080080c055d021c0610010198a0504380c20b701018102979780c20020301410e38080080c050416dc0010010180a2d2db20806100301410337080080c05040bcb6e82080080c0504129c061001014102f6d380006100112074086
  | 7, 1, 8 => 0xc20070301410c00018080c050418180610011200c0516b80c200202820522f7001bc20020301410c72018e0040602821c2002241900c05043840044e030e40a087018e020060282066e00018400c05168cd80610010180a087eb8000658010180a086018400c05040bc66e10010180a3a0416dc20020301410192db80c7036010180a087
  | 7, 1, 9 => 0x2680c04060282036e030840c0406028b5c00031c0080c0504300c200203014101170184004062181410e03011380c0504131c0003080080a0817b00c200602820665b70184004061c8145af3001840040602821c0638010180a0814b80c2006028e810337018400c050406466e1001018720504091ce482080080c0504380d6410010180a087
  | 7, 1, 10 => 0x184004060409052e03080080c0902821c4610010180a080cb9c8200203014105b78384004061c81410e03450080c050406dc0610011380c051238000610010880a0860186020020301410e03080089c06040a5c0638010180a082e3800065a010180a2d601c4020020301410e03010180a0812131c200203014105b8bb80c20060282094337
  | 7, 1, 11 => 0x18400406028b5d0e03080080c2104065ce403080180a0819b9c00610010180a087018080c053882098e10010180a081496dc06385b8080c0504380c205003014102470020820020301494c03084c8040602821c0610010180a080039340610010180a0870184004069881410e03080080ce7040a5c000203014101b2db00c20b701014102f7
  | 7, 1, 12 => 0x1c1c20020302052eab080080c3902821d82031c0080c0504380c200602820523370184004063882052e00080080c050416d80602240180a080db80c040602820526870184004060282268e000101872050413180610010180a0899b80e3410010180a0870000c20020a01410c8201a78040602821c200203014105b28b80006060282036336
  | 7, 1, 13 => 0xc0406040a498c03080080c0578821d44100101872050438416e0203014105b701ca820020302052eab018080c0504131c0610011380a0817b800e01001014102f60184004480301410e034d0400406028b5d181001018720504380c20020301411357080080c391081410e0308470040602821c001001018720814b00c04061c814101b7
  | 7, 1, 14 => 0x18400406028226ce03080080a08120bdc0610010180a0847b80c7002270180a087
  | 8, 0, 0 => 0x18416e020301410e000184004060282180610010180a0814b800060203014101b63900c20020301410e03080080c0504129c0610010180a082db80c200203014740870184004060282032e031c040040602821c0003080080c0516b00c200203014102f70184120020301410e8201840040602821c069a080080c0504380c200203014102d7
  | 8, 0, 1 => 0x40040602820b6c0308228040602821c9a03080080c050438000638010180a0860000c2002028205ec0351040040602821d1803080080c0504380c2002030840a0870000c20020302052cab01840040602821c0003010180a082630002002030e40a08601c1c20020301410e03080080c0538821c0610010180a0812380c2002270180a087
  | 8, 0, 2 => 0x3080080c3902821c0610011200c0504380006100301410336
  | 9, 0, 0 => 0x610010180a086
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
  | 0, 0 => 0x3f83fe1f00ff000000000000000000000000000000000000000000000000000031830618f0f0fc000000000000000000000000000000000000000000000000000c60c186e80ce200000000000000000000000000000000000000000000000000001c0000070000000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003e03f81f00ff0000000000000000000000000000000000000000000000000000001c0000e700e0000000000000000000000000000000000000000000000000000000000000e01c
  | 0, 1 => 0x21c3861e703e1000000000000000000000000000000000000000000000000003e00c01f000c000000000000000000000000000000000000000000000000000031830618f000e000000000000000000000000000000000000000000000000000319f0600070000000000000000000000000000000000000000000000000000003fffc79fff0ce2000000000000000000000000000000000000000000000000003f83c61f000c000000000000000000000000000000000000000000000000000031800018f000e000000000000000000000000000000000000000000000000000001c386007e31d
  | 0, 2 => 0x7c01e0ff00ff000000000000000000000000000000000000000000000000003fffffe007000000000000000000000000000000000000000000000000000000319f3e78f713e10000000000000000000000000000000000000000000000000000000000e0e0fc000000000000000000000000000000000000000000000000000c60c186e8ecfe000000000000000000000000000000000000000000000000003ffcf9e000000000000000000000000000000000000000000000000000000000001c0000070000000000000000000000000000000000000000000000000000003ffc001fff0000
  | 0, 3 => 0x318306070f0f03000000000000000000000000000000000000000000000000000c7cf9e0000000000000000000000000000000000000000000000000000000003f80001ff00000000000000000000000000000000000000000000000000000003183061800f00000000000000000000000000000000000000000000000000000001c0000070000000000000000000000000000000000000000000000000000000c7c0006ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fff061fff0000
  | 0, 4 => 0xc7cc186ef0ce200000000000000000000000000000000000000000000000000001c00000700000000000000000000000000000000000000000000000000000000000000e000e0000000000000000000000000000000000000000000000000000000000000e01c000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000000000000000000031830618f0f0fc000000000000000000000000000000000000000000000000000c7cf9e6efefff000000000000000000000000000000000000000000000000000e60f9fff8ffff
  | 0, 5 => 0xe7cf9e70f0f0300000000000000000000000000000000000000000000000000319c0018f700e0000000000000000000000000000000000000000000000000003fe3c79ff81ce2000000000000000000000000000000000000000000000000000e60c18708ec1e000000000000000000000000000000000000000000000000003dffc780070000000000000000000000000000000000000000000000000000003e00c01f000c0000000000000000000000000000000000000000000000000000339f3e7917f31d00000000000000000000000000000000000000000000000000339f0619170000
  | 0, 6 => 0x33830619101000000000000000000000000000000000000000000000000000003ffcc18000000000000000000000000000000000000000000000000000000000319f3e6007e31d00000000000000000000000000000000000000000000000000001c387ff81ce20000000000000000000000000000000000000000000000000001fc07e0ff00ff000000000000000000000000000000000000000000000000003183060000000000000000000000000000000000000000000000000000000000001c3860070000000000000000000000000000000000000000000000000000000000f9e000ffff
  | 0, 7 => 0x3e03f81f00ff00000000000000000000000000000000000000000000000000003003381800f300000000000000000000000000000000000000000000000000000c7cf9e6efefff0000000000000000000000000000000000000000000000000031800018f0e0fc000000000000000000000000000000000000000000000000003de3c79e18fc1e0000000000000000000000000000000000000000000000000000000000e000e00000000000000000000000000000000000000000000000000031830600000000000000000000000000000000000000000000000000000000003ffcc19fff0ce2
  | 0, 8 => 0x319f060007000000000000000000000000000000000000000000000000000000001c000007e01c000000000000000000000000000000000000000000000000003fff0600070000000000000000000000000000000000000000000000000000003e03001f00f0000000000000000000000000000000000000000000000000000031830618f0000000000000000000000000000000000000000000000000000000319c0018f70000000000000000000000000000000000000000000000000000003f9f061f070000000000000000000000000000000000000000000000000000000c60c19917f31d
  | 0, 9 => 0x3e00001f00000000000000000000000000000000000000000000000000000000319f3e78f7f3fd000000000000000000000000000000000000000000000000003ffffff8f0f0fc000000000000000000000000000000000000000000000000000003ffe000ffff000000000000000000000000000000000000000000000000003ffcc18007000000000000000000000000000000000000000000000000000000001c3860000000000000000000000000000000000000000000000000000000000c00f80600ef00000000000000000000000000000000000000000000000000003de3c79ef8fcfe
  | 0, 10 => 0x386000e31d000000000000000000000000000000000000000000000000000000380000e31c000000000000000000000000000000000000000000000000000e60c187e80ce2000000000000000000000000000000000000000000000000000003ffe000ff1f000000000000000000000000000000000000000000000000003e03c01f001c00000000000000000000000000000000000000000000000000003f83fe000000000000000000000000000000000000000000000000000000000000000018f0f0fc000000000000000000000000000000000000000000000000003e03f81f00ff1c
  | 0, 11 => 0x3ffc01ffff0003000000000000000000000000000000000000000000000000003ffc001fff00e0000000000000000000000000000000000000000000000000003ffcc19fff00000000000000000000000000000000000000000000000000000000033e6000f31d000000000000000000000000000000000000000000000000000000001fffffff000000000000000000000000000000000000000000000000003fffc79fff1ce2000000000000000000000000000000000000000000000000003f83fe1f00ff1c000000000000000000000000000000000000000000000000003ffc001fff0000
  | 0, 12 => 0xe7cf9e7ef0fe3000000000000000000000000000000000000000000000000000c60c186080c02000000000000000000000000000000000000000000000000000e7cf9ffffffff000000000000000000000000000000000000000000000000003de3c780000000000000000000000000000000000000000000000000000000003fffc780000000000000000000000000000000000000000000000000000000000c60c186e80000000000000000000000000000000000000000000000000000003e1c001f070000000000000000000000000000000000000000000000000000000000386000e31d
  | 0, 13 => 0x3fff0600000000000000000000000000000000000000000000000000000000003ffcc19fff0c00000000000000000000000000000000000000000000000000003e03fe7f00ff1d00000000000000000000000000000000000000000000000000319f3e60000000000000000000000000000000000000000000000000000000003e00001f000000000000000000000000000000000000000000000000000000003fff061fff10e0000000000000000000000000000000000000000000000000003fffffff1f1f0300000000000000000000000000000000000000000000000000339c0019170000
  | 0, 14 => 0x3ffffffff81ce2000000000000000000000000000000000000000000000000003fe3c780000000000000000000000000000000000000000000000000000000003fffffe00000000000000000000000000000000000000000000000000000000000000018f7f3fd000000000000000000000000000000000000000000000000003de3c786e80ce2000000000000000000000000000000000000000000000000003fffffe6e80ce2000000000000000000000000000000000000000000000000000c60c180000000000000000000000000000000000000000000000000000000003fffffe70f0f03
  | 0, 15 => 0x3e63f99f00ff00000000000000000000000000000000000000000000000000003e03f9ff00ff030000000000000000000000000000000000000000000000000031830618f0f000000000000000000000000000000000000000000000000000003e03c01f00fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffff1fff1f000000000000000000000000000000000000000000000000003e63f99f08ff02000000000000000000000000000000000000000000000000003ffffff9101000
  | 1, 0 => 0x3f86000ff1d000000000000000000000000000000000000000000000000003fe3fffff8ffff000000000000000000000000000000000000000000000000003ffcc01fff0c00000000000000000000000000000000000000000000000000000c60c186000c0000000000000000000000000000000000000000000000000000001c3860000000000000000000000000000000000000000000000000000000003fffffe007e31d000000000000000000000000000000000000000000000000003183061800f01c000000000000000000000000000000000000000000000000000c00c006e00ce0
  | 1, 1 => 0x380000e31c00000000000000000000000000000000000000000000000000319f3e7817f31d0000000000000000000000000000000000000000000000000001fc0180ff00e2000000000000000000000000000000000000000000000000003fffffffff0000000000000000000000000000000000000000000000000000003ffcc19fff0c02000000000000000000000000000000000000000000000000003e63f99fe8ffe2000000000000000000000000000000000000000000000000000c00c006000c00000000000000000000000000000000000000000000000000000003ffe000e31d
  | 1, 2 => 0xf9e000efff000000000000000000000000000000000000000000000000003fffffe6000c00000000000000000000000000000000000000000000000000003fe3c79ff8fcfe0000000000000000000000000000000000000000000000000031830618f010e000000000000000000000000000000000000000000000000000319c0000070000000000000000000000000000000000000000000000000000003e63f99f00ff00000000000000000000000000000000000000000000000000003fff061fff00e0000000000000000000000000000000000000000000000000003e1ff87f07ff1d
  | 1, 3 => 0xc600006e80000000000000000000000000000000000000000000000000000003ffc0000070000000000000000000000000000000000000000000000000000000c60f9e6e8efff000000000000000000000000000000000000000000000000003ffc001fff0ce2000000000000000000000000000000000000000000000000000e7cf9e70f0f03000000000000000000000000000000000000000000000000003ffc387fffe31d000000000000000000000000000000000000000000000000003fffc79fff1ce20000000000000000000000000000000000000000000000000030030018e0f0fc
  | 1, 4 => 0xe00f807000f00000000000000000000000000000000000000000000000000003ffc00191700000000000000000000000000000000000000000000000000000000033e6000f3fd000000000000000000000000000000000000000000000000003f83fe1f10ff1c000000000000000000000000000000000000000000000000003f80c01ff00ce0000000000000000000000000000000000000000000000000003fff061ffff0fc00000000000000000000000000000000000000000000000000021c3861070301000000000000000000000000000000000000000000000000003fffffe1070301
  | 1, 5 => 0x70f0f030000000000000000000000000000000000000000000000000033833e7910f31d0000000000000000000000000000000000000000000000000000033e6000ffff000000000000000000000000000000000000000000000000003fffffe0070301000000000000000000000000000000000000000000000000003fffffff00ff00000000000000000000000000000000000000000000000000003fffffe6080c02000000000000000000000000000000000000000000000000003fff061fff100000000000000000000000000000000000000000000000000000339f3e60000000
  | 1, 6 => 0x3f83fe1ff0fffc000000000000000000000000000000000000000000000000000003fe0000fffc00000000000000000000000000000000000000000000000000001c3860e7e3fd0000000000000000000000000000000000000000000000000031830618f0f0fc000000000000000000000000000000000000000000000000003f83fe1f10ff00000000000000000000000000000000000000000000000000003fffc79ffffcfe0000000000000000000000000000000000000000000000000031830600e0e0fc00000000000000000000000000000000000000000000000000001c0000070000
  | 1, 7 => 0x31830600000000000000000000000000000000000000000000000000000000003ffc001fff1ce2000000000000000000000000000000000000000000000000003e00f81f00ef00000000000000000000000000000000000000000000000000003e63f99f08ff020000000000000000000000000000000000000000000000000001fc07e0ff00e3000000000000000000000000000000000000000000000000000c600006e800e0000000000000000000000000000000000000000000000000000000001ef8fcfe000000000000000000000000000000000000000000000000003fffffe00f0003
  | 1, 8 => 0x3ffcc19fff00e0000000000000000000000000000000000000000000000000000000001ffff0fc000000000000000000000000000000000000000000000000003003001800f01c000000000000000000000000000000000000000000000000003fffffe0000f03000000000000000000000000000000000000000000000000000e7cf9e70f0f03000000000000000000000000000000000000000000000000003e03f87f00ff1d000000000000000000000000000000000000000000000000003fffffffff0ce200000000000000000000000000000000000000000000000000339c0019f70000
  | 1, 9 => 0x1fc07e0ff00ff00000000000000000000000000000000000000000000000000001c0000070000000000000000000000000000000000000000000000000000000000380000e30000000000000000000000000000000000000000000000000000001c3860070000000000000000000000000000000000000000000000000000003ffcc01fff0ce0000000000000000000000000000000000000000000000000003e03f81f00ff0000000000000000000000000000000000000000000000000000019c0660f700fd000000000000000000000000000000000000000000000000000000001fffffff
  | 1, 10 => 0x3ffc079fff00e2000000000000000000000000000000000000000000000000000c7cc180070000000000000000000000000000000000000000000000000000000c60c180e000e0000000000000000000000000000000000000000000000000000000001ff81ce2000000000000000000000000000000000000000000000000003ffc001fff000000000000000000000000000000000000000000000000000000007c01e0ef00ff000000000000000000000000000000000000000000000000003fe3c780000000000000000000000000000000000000000000000000000000003fffffffff1fe3
  | 1, 11 => 0x3e1cc01f070c00000000000000000000000000000000000000000000000000000003ffe000ffff000000000000000000000000000000000000000000000000003ffcc19fff0ce2000000000000000000000000000000000000000000000000003fffffe7080c02000000000000000000000000000000000000000000000000000e7cf9e70fef1f00000000000000000000000000000000000000000000000000001c3860070301000000000000000000000000000000000000000000000000000c00c006000c00000000000000000000000000000000000000000000000000003fe3ff9f00ff00
  | 1, 12 => 0x339f3e7917f31d00000000000000000000000000000000000000000000000000001c386007e31d000000000000000000000000000000000000000000000000003fffc79fff0000000000000000000000000000000000000000000000000000003ffcc19fff0c02000000000000000000000000000000000000000000000000003ffcc19fff00000000000000000000000000000000000000000000000000000031830600000000000000000000000000000000000000000000000000000000000e7c00070f00000000000000000000000000000000000000000000000000000001fc0600ff00fc
  | 1, 13 => 0x3f9c001f17000000000000000000000000000000000000000000000000000000339f3e79f7f3fd000000000000000000000000000000000000000000000000003183061810f01c000000000000000000000000000000000000000000000000003e03f81f00ff1c000000000000000000000000000000000000000000000000000c60c186000c00000000000000000000000000000000000000000000000000000c600006e800e0000000000000000000000000000000000000000000000000003fe3c79ff81ce2000000000000000000000000000000000000000000000000000c60c186e80ce2
  | 1, 14 => 0x1ff0fffc000000000000000000000000000000000000000000000000003ffcf9ffffefff0000000000000000000000000000000000000000000000000033830619f0f0fc000000000000000000000000000000000000000000000000003fffffff1fff1f00000000000000000000000000000000000000000000000000019c0660ff00ff000000000000000000000000000000000000000000000000003ffc001fff00e0000000000000000000000000000000000000000000000000000c60c180000000000000000000000000000000000000000000000000000000003e03f81f000c00
  | 1, 15 => 0xe7cf9e0000000000000000000000000000000000000000000000000000000003203381900f300000000000000000000000000000000000000000000000000000000001917f31d0000000000000000000000000000000000000000000000000033830619101000000000000000000000000000000000000000000000000000003ffffff917f31d00000000000000000000000000000000000000000000000000339f3e60000000000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000339c0019170000
  | 2, 0 => 0x3ffff81fffff00000000000000000000000000000000000000000000000000000c60c180e000e0000000000000000000000000000000000000000000000000000000000007e31d000000000000000000000000000000000000000000000000003ffffff8f7f3fd000000000000000000000000000000000000000000000000003fe3ff9ff8ffe2000000000000000000000000000000000000000000000000000c7cf9e60f0f030000000000000000000000000000000000000000000000000000000006efefff000000000000000000000000000000000000000000000000000e60c187080c02
  | 2, 1 => 0x3fffffffffff00000000000000000000000000000000000000000000000000000000f9e0000f03000000000000000000000000000000000000000000000000000c00c006e00ce0000000000000000000000000000000000000000000000000003fff3e7ffff3fd0000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000030030018e0f0e0000000000000000000000000000000000000000000000000003ffc387fff0000000000000000000000000000000000000000000000000000003dfffffeffffff
  | 2, 2 => 0x6e80ce2000000000000000000000000000000000000000000000000003ffff87fffff1d000000000000000000000000000000000000000000000000003e7ff9ffefffff000000000000000000000000000000000000000000000000003fffffe000e01c000000000000000000000000000000000000000000000000000c7cf9e007e31d000000000000000000000000000000000000000000000000003fffffe0e000e0000000000000000000000000000000000000000000000000003ffc001fffe01c000000000000000000000000000000000000000000000000003ffcf9ffff0f03
  | 2, 3 => 0x3fffffffffe31d000000000000000000000000000000000000000000000000003de3c798f0f0fc000000000000000000000000000000000000000000000000003fffffe6efefff000000000000000000000000000000000000000000000000003e7ff9ff0fff03000000000000000000000000000000000000000000000000003f9ffe7f17ff1d000000000000000000000000000000000000000000000000003ffff99fffffe2000000000000000000000000000000000000000000000000003f9ffe7ff7fffd00000000000000000000000000000000000000000000000000007c01e00f0003
  | 2, 4 => 0xc7cf9e6e80ce200000000000000000000000000000000000000000000000000319f3e78f0f0fc00000000000000000000000000000000000000000000000000001c386000e300000000000000000000000000000000000000000000000000003ffffffff0fffc000000000000000000000000000000000000000000000000003183060000e01c00000000000000000000000000000000000000000000000000001c000007e01c0000000000000000000000000000000000000000000000000031800018f0e01c000000000000000000000000000000000000000000000000003e1ff87f00ff00
  | 2, 5 => 0x3ffffffffff0fc0000000000000000000000000000000000000000000000000001e00780f800e2000000000000000000000000000000000000000000000000003ffffe1ffffffc000000000000000000000000000000000000000000000000003ffffffef8fcfe000000000000000000000000000000000000000000000000003fffffff07ff1d000000000000000000000000000000000000000000000000003fff3e7ffff31d000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000003fe3ff9ff8fffe
  | 2, 6 => 0x3c780001ce200000000000000000000000000000000000000000000000000001c386000e01c00000000000000000000000000000000000000000000000000019c066017001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e03f81fe0ffe00000000000000000000000000000000000000000000000000031830600e000e0000000000000000000000000000000000000000000000000003fffffffe8ffe2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fdbff5fc4ffd00000000000000000000000000000000000000000000000000039cb975cf2f8fc000000000000000000000000000000000000000000000000002d66cdb6e93de70000000000000000000000000000000000000000000000000016bd7aeb3fe73f000000000000000000000000000000000000000000000000003fffffe0808090000000000000000000000000000000000000000000000000003e13f81f44ff40000000000000000000000000000000000000000000000000003ffea51fff7aec0000000000000000000000000000000000000000000000000014ad5aea3be53f
  | 0, 1 => 0x2b52a515e43ae4000000000000000000000000000000000000000000000000003e12e81f447f400000000000000000000000000000000000000000000000000039cb975cf2f8fc000000000000000000000000000000000000000000000000003fffb74bbfc298000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fdbff5fc4ffd00000000000000000000000000000000000000000000000000039ca851cf278ec0000000000000000000000000000000000000000000000000016bd7aeb3fe73f
  | 0, 2 => 0x2400a03b002f000000000000000000000000000000000000000000000000003fffffebbfe7bf000000000000000000000000000000000000000000000000002f76edb7cd1fc30000000000000000000000000000000000000000000000000039cb975cf2f8fc000000000000000000000000000000000000000000000000003defdffefbfdff000000000000000000000000000000000000000000000000003fffffe08080900000000000000000000000000000000000000000000000000016bc68ab3f672f000000000000000000000000000000000000000000000000003ffc201fff4208
  | 0, 3 => 0x39cb97438d8793000000000000000000000000000000000000000000000000003fffffe0808090000000000000000000000000000000000000000000000000003fd8201ff642080000000000000000000000000000000000000000000000000039cb975cc0f8d00000000000000000000000000000000000000000000000000016bc200b3f4208000000000000000000000000000000000000000000000000003ffc201fff420800000000000000000000000000000000000000000000000000042448a2292527000000000000000000000000000000000000000000000000003fffb75fffc298
  | 0, 4 => 0x3ffeedbfff7fef0000000000000000000000000000000000000000000000000016bd324b3fc218000000000000000000000000000000000000000000000000002d66cdb6e93de7000000000000000000000000000000000000000000000000001089124832e03c000000000000000000000000000000000000000000000000003fffffe2a9a5b7000000000000000000000000000000000000000000000000003defdffefbfdff000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000000048b4403d67
  | 0, 5 => 0x63468a30d0703000000000000000000000000000000000000000000000000003ffeedbfff7fef0000000000000000000000000000000000000000000000000029428514c018c0000000000000000000000000000000000000000000000000001089124832e03c000000000000000000000000000000000000000000000000003fffffebbfc298000000000000000000000000000000000000000000000000003e9ae81f767f6c000000000000000000000000000000000000000000000000001299324916c218000000000000000000000000000000000000000000000000003bdbb74996c298
  | 0, 6 => 0x42448a2292527000000000000000000000000000000000000000000000000003ffeeda0800080000000000000000000000000000000000000000000000000003fffffebbfe7bf0000000000000000000000000000000000000000000000000016bd7af44098500000000000000000000000000000000000000000000000000001ec07e0bb00bf000000000000000000000000000000000000000000000000003defdfe2a9a5b70000000000000000000000000000000000000000000000000016bd7aeb3fe73f00000000000000000000000000000000000000000000000000000048a0003d67
  | 0, 7 => 0x3e37f8bf6dff67000000000000000000000000000000000000000000000000003e13f81f44ff40000000000000000000000000000000000000000000000000003bdbb75dd6dad80000000000000000000000000000000000000000000000000039cb975cf2f8fc0000000000000000000000000000000000000000000000000014ad5aea1bc51b0000000000000000000000000000000000000000000000000029428514e038e40000000000000000000000000000000000000000000000000039cb9740808090000000000000000000000000000000000000000000000000003ffeedbfff7fef
  | 0, 8 => 0x3fffffebbfe7bf0000000000000000000000000000000000000000000000000016bd7aeb3fe73f000000000000000000000000000000000000000000000000003fffb74bbfc298000000000000000000000000000000000000000000000000003e13b01f44fa400000000000000000000000000000000000000000000000000039cb975cf2c098000000000000000000000000000000000000000000000000003ffc201fff4208000000000000000000000000000000000000000000000000003fffb75fffc298000000000000000000000000000000000000000000000000002d66cda9964288
  | 0, 9 => 0x3e98201f764208000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffffcf2f8fc000000000000000000000000000000000000000000000000000003dfe000bdf7000000000000000000000000000000000000000000000000003ffeedabbf67af0000000000000000000000000000000000000000000000000016bd7ae0008010000000000000000000000000000000000000000000000000003e13f81f44ff40000000000000000000000000000000000000000000000000003defdffefbfdff
  | 0, 10 => 0x112400080100000000000000000000000000000000000000000000000000016bd7aeb3fe73f000000000000000000000000000000000000000000000000002d66cdb6e93de70000000000000000000000000000000000000000000000000000015ae0008513000000000000000000000000000000000000000000000000003e12a01f445a40000000000000000000000000000000000000000000000000003fdbff40808090000000000000000000000000000000000000000000000000000000001c72786c000000000000000000000000000000000000000000000000003e9bfa5f76ff7c
  | 0, 11 => 0x3ffc20bfff420b000000000000000000000000000000000000000000000000003ffea51fff7aec000000000000000000000000000000000000000000000000003ffeedbfff42880000000000000000000000000000000000000000000000000000011240008010000000000000000000000000000000000000000000000000000000001f7f7f6f000000000000000000000000000000000000000000000000003ffea51fff5ac8000000000000000000000000000000000000000000000000003fdbff5ff6fffc000000000000000000000000000000000000000000000000003ffc68bfff672f
  | 0, 12 => 0x2f76edb7ed3fe700000000000000000000000000000000000000000000000000042448a209050300000000000000000000000000000000000000000000000000063468bf7f7f6f000000000000000000000000000000000000000000000000003defdfe0808090000000000000000000000000000000000000000000000000003fffffe0808090000000000000000000000000000000000000000000000000002d66cdb6e90080000000000000000000000000000000000000000000000000003ebc201f7f42080000000000000000000000000000000000000000000000000000015ae000a537
  | 0, 13 => 0x3fffb740808090000000000000000000000000000000000000000000000000003ffeedbfff7fc8000000000000000000000000000000000000000000000000003e13fa5f44ff50000000000000000000000000000000000000000000000000003fffffe0808090000000000000000000000000000000000000000000000000003e12a01f447a40000000000000000000000000000000000000000000000000003ffea51fff5ac800000000000000000000000000000000000000000000000000063468a30d07030000000000000000000000000000000000000000000000000012982009164208
  | 0, 14 => 0x3ffffff4c098d00000000000000000000000000000000000000000000000000029428500800080000000000000000000000000000000000000000000000000003fffffe0a0a0b4000000000000000000000000000000000000000000000000000000001f7f7f6f000000000000000000000000000000000000000000000000003defdff6e9bdf7000000000000000000000000000000000000000000000000003ffffff6e9bdf7000000000000000000000000000000000000000000000000002d66cda0800080000000000000000000000000000000000000000000000000003fffffe38d8793
  | 0, 15 => 0x3f77fdbfc4ffc0000000000000000000000000000000000000000000000000003e13f8bf44ff430000000000000000000000000000000000000000000000000039cb975cf2f8d8000000000000000000000000000000000000000000000000003e13f81f44ff400000000000000000000000000000000000000000000000000039cb97408080900000000000000000000000000000000000000000000000000016bd7aeb1fc71b000000000000000000000000000000000000000000000000003e37f8bf4dff43000000000000000000000000000000000000000000000000003fffffe0808090
  | 1, 0 => 0x3dae000bd770000000000000000000000000000000000000000000000000029439754c098d0000000000000000000000000000000000000000000000000003ffee8bfff7f6f000000000000000000000000000000000000000000000000002d66cdb6c03dc00000000000000000000000000000000000000000000000000016bd7ae229a537000000000000000000000000000000000000000000000000003fffffebbfe7bf0000000000000000000000000000000000000000000000000039cb975cf2f8fc000000000000000000000000000000000000000000000000002d66cdb6e93de7
  | 1, 1 => 0x16997a4b36e73c000000000000000000000000000000000000000000000000001299324916c2180000000000000000000000000000000000000000000000000001ec05a0bb00af000000000000000000000000000000000000000000000000003fffffffffc298000000000000000000000000000000000000000000000000003ffc68bfff470b000000000000000000000000000000000000000000000000003f77fdbfedffe7000000000000000000000000000000000000000000000000002c26c8b6693d67000000000000000000000000000000000000000000000000000003dfe000a5b7
  | 1, 2 => 0x3dfe000bdf7000000000000000000000000000000000000000000000000003ffffff6e9bdf70000000000000000000000000000000000000000000000000039cb975cf2f8fc0000000000000000000000000000000000000000000000000029428514c018c0000000000000000000000000000000000000000000000000003ffc200bbf4208000000000000000000000000000000000000000000000000003f77fdbfedffe7000000000000000000000000000000000000000000000000003fffb75ffffafc000000000000000000000000000000000000000000000000003ebffaff7fff7f
  | 1, 3 => 0x2d6448b6e92527000000000000000000000000000000000000000000000000003ffc200bbf4208000000000000000000000000000000000000000000000000002d67dff6e9bdf7000000000000000000000000000000000000000000000000003ffc201fff7f6f00000000000000000000000000000000000000000000000000063468a32d2727000000000000000000000000000000000000000000000000003ffd7affffe73f000000000000000000000000000000000000000000000000003ffeedbfff7fef0000000000000000000000000000000000000000000000000039cb975cf2f8fc
  | 1, 4 => 0x2e12e817443f40000000000000000000000000000000000000000000000000003ffc2009964208000000000000000000000000000000000000000000000000000003dfe000bdf7000000000000000000000000000000000000000000000000003e9bfa5f56ff58000000000000000000000000000000000000000000000000003fdaed1ff67fec000000000000000000000000000000000000000000000000003fffb75ffffafc0000000000000000000000000000000000000000000000000002102001040200000000000000000000000000000000000000000000000000003fffffe1848290
  | 1, 5 => 0x30d07030000000000000000000000000000000000000000000000000000011240008010000000000000000000000000000000000000000000000000000001124000bd77000000000000000000000000000000000000000000000000003fffffe38d8793000000000000000000000000000000000000000000000000003fffffffc4ffd0000000000000000000000000000000000000000000000000003fffffe2898593000000000000000000000000000000000000000000000000003ffc201fff4208000000000000000000000000000000000000000000000000003bdbb740808090
  | 1, 6 => 0x3fdbff5ff6fffc000000000000000000000000000000000000000000000000000003df4000bdf4000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000039cb975cd2d8d8000000000000000000000000000000000000000000000000003e13f81f44ff40000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000039cb975cf2f8fc0000000000000000000000000000000000000000000000000016bc200b3f622c
  | 1, 7 => 0x39cb9740a0a0b4000000000000000000000000000000000000000000000000003ffc201fff5a48000000000000000000000000000000000000000000000000003e13f81f44ff40000000000000000000000000000000000000000000000000003e13f81f44ff4000000000000000000000000000000000000000000000000000016405a0890083000000000000000000000000000000000000000000000000002d668516e938e4000000000000000000000000000000000000000000000000000000001e7b7d6f000000000000000000000000000000000000000000000000003fffffe0898093
  | 1, 8 => 0x3ffeedbfff7aec000000000000000000000000000000000000000000000000000000001f7f7a6c00000000000000000000000000000000000000000000000000388b925c72f87c000000000000000000000000000000000000000000000000003fffffe08085930000000000000000000000000000000000000000000000000002102001040200000000000000000000000000000000000000000000000000003e13faff44ff77000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003bd8201df64208
  | 1, 9 => 0x1c807409200980000000000000000000000000000000000000000000000000016bc68ab3f420800000000000000000000000000000000000000000000000000163578ab2de7270000000000000000000000000000000000000000000000000016bd7aeb3fc218000000000000000000000000000000000000000000000000003ffeed1fff7fec000000000000000000000000000000000000000000000000003e13f81f64ff640000000000000000000000000000000000000000000000000001ec07e0bb00bf000000000000000000000000000000000000000000000000000000001d565a48
  | 1, 10 => 0x3ffc251fff4288000000000000000000000000000000000000000000000000003ffeedabbf4288000000000000000000000000000000000000000000000000002d66cdb6e93de70000000000000000000000000000000000000000000000000000000014401840000000000000000000000000000000000000000000000000003ffc201fff622c0000000000000000000000000000000000000000000000000001ec07e0bb00bf0000000000000000000000000000000000000000000000000039cb9740808090000000000000000000000000000000000000000000000000002f76edb7cd1fc3
  | 1, 11 => 0x3ebee8bf7f7f6f00000000000000000000000000000000000000000000000000000397400098d0000000000000000000000000000000000000000000000000003ffea51fff5ac8000000000000000000000000000000000000000000000000003fffffe08080900000000000000000000000000000000000000000000000000016bd7aeb3fe73f00000000000000000000000000000000000000000000000000063468a30d0703000000000000000000000000000000000000000000000000003e12e81f447f40000000000000000000000000000000000000000000000000003f53fd1fc4ffc0
  | 1, 12 => 0x16bd7aeb3fe73f000000000000000000000000000000000000000000000000001299324916c218000000000000000000000000000000000000000000000000003ffea51fff4288000000000000000000000000000000000000000000000000003ffc201fff4208000000000000000000000000000000000000000000000000003ffeedbfff67af000000000000000000000000000000000000000000000000003defdfe08080900000000000000000000000000000000000000000000000000016bc200b3f42080000000000000000000000000000000000000000000000000001ec0740bb00bc
  | 1, 13 => 0x3e98201f564208000000000000000000000000000000000000000000000000003bdbb75df6fafc000000000000000000000000000000000000000000000000001089124812c018000000000000000000000000000000000000000000000000003ebffaff7fff7f000000000000000000000000000000000000000000000000002d66cdb6e93de7000000000000000000000000000000000000000000000000002d66cdb6e93de7000000000000000000000000000000000000000000000000002d66cdb6e93de70000000000000000000000000000000000000000000000000029428514c018c0
  | 1, 14 => 0x1f767f6c000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000039cb975cf2f8fc000000000000000000000000000000000000000000000000001299324916c21800000000000000000000000000000000000000000000000000008802403b003f000000000000000000000000000000000000000000000000003ffeedbfff7fef000000000000000000000000000000000000000000000000002d66cda2a925a7000000000000000000000000000000000000000000000000003e13f81f44ff40
  | 1, 15 => 0x63468a0000000000000000000000000000000000000000000000000000000003a13b01d44fa4000000000000000000000000000000000000000000000000000000000091642080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe996c2980000000000000000000000000000000000000000000000000012993240008010000000000000000000000000000000000000000000000000003bdbb75dd6dad80000000000000000000000000000000000000000000000000016bc200b3f4208
  | 2, 0 => 0x3ffff81fffff48000000000000000000000000000000000000000000000000002d66cdb4e038e4000000000000000000000000000000000000000000000000000000000b3f672f000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003f53fd1fc4ffc000000000000000000000000000000000000000000000000000063468a30d0703000000000000000000000000000000000000000000000000000000001f7f7f6f0000000000000000000000000000000000000000000000000000000000000000
  | 2, 1 => 0x3fffffffffffd800000000000000000000000000000000000000000000000000000048a0000503000000000000000000000000000000000000000000000000002d42cd16e03de4000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000000000003b002f000000000000000000000000000000000000000000000000003943951ce0f8e4000000000000000000000000000000000000000000000000003ffd7affffc218000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 2 => 0x16693d67000000000000000000000000000000000000000000000000003ffffaffffff7f000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffe8b2e0bc000000000000000000000000000000000000000000000000003fffffebbfe7bf000000000000000000000000000000000000000000000000003ffffff4e0b8f4000000000000000000000000000000000000000000000000003ffd325fffe23c000000000000000000000000000000000000000000000000003ffc68bfff470b
  | 2, 3 => 0x3fffffffffe7bf000000000000000000000000000000000000000000000000003defdffcf2f8fc000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003e37f8bf4dff43000000000000000000000000000000000000000000000000003e9bfa5f56ff58000000000000000000000000000000000000000000000000003ffffdbfffffef000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000002400a0090003
  | 2, 4 => 0x3ffffff6e9bdf7000000000000000000000000000000000000000000000000003ffffffcf2f8fc0000000000000000000000000000000000000000000000000016bd7aeb04e710000000000000000000000000000000000000000000000000003ffffffff6fffc0000000000000000000000000000000000000000000000000039cb9748b2e0bc0000000000000000000000000000000000000000000000000016bd324b3fe23c0000000000000000000000000000000000000000000000000039c9125cf2e03c000000000000000000000000000000000000000000000000003ebffaff44ff50
  | 2, 5 => 0x3ffffffffffafc0000000000000000000000000000000000000000000000000001400500800080000000000000000000000000000000000000000000000000003fffff5ffffffc000000000000000000000000000000000000000000000000003ffffffefbfdff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffd325fffc2180000000000000000000000000000000000000000000000000000000000003d67000000000000000000000000000000000000000000000000003fffffffffffff
  | 2, 6 => 0x285000018c00000000000000000000000000000000000000000000000000016bd7ae832e03c00000000000000000000000000000000000000000000000000008802401200180000000000000000000000000000000000000000000000000000000000202024000000000000000000000000000000000000000000000000003f53fd1fe4ffe40000000000000000000000000000000000000000000000000039cb9754e0b8f4000000000000000000000000000000000000000000000000003fffffffedfff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 311 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 311 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 311 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 311 then wireAt i else 0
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
  | 5 => 5
  | 6 => 290
  | 7 => 295
  | 8 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc579d0bb296e02fa002bcf991c655dd02c31dfc
  | 6, 0 => 0x371fff31362b9f3c3628707535389f9734bd92e3332ee49d32b9d019325683a63037f61c2df8a9bb2ddc07642cd85ddb2c05dd8b2bf0eb492ba8843d29767d2f29676491282e90b827bf8f0326c8b869264570c0253f8be5244ab231241a1c8a21d6d258213fea012039fdd71fe205301fd503bc1f76f96f1f601c511e8569621de501eb1dd2e05f1d7550671bdc203c1b2a86891ae554351a6ff7b11a6217f219264f94185ae1601783d36c176c3e871658ec5614c746c714a1cfb514887efa13e889c513184b0412e6d7151274662d0f84eaa20ef87a470e6d86130ce919930c76b2fc0be24b780a533d6906b6b95905eb79380573298d0567fa510156fab7
  | 6, 1 => 0x7677049a736c3eab71fe05ed71c71b6c70d0c1256ff442ca6fa458616f6f1e626dd89c0e6cf1b3e06c95b5226c375dea69904ec96821124f66e4cb6d6539ae466535248a64f83f646317270862d8cb5d61e7c79560c081b75fae7b465e74b1945df820a75d3edab75b7c34e459cbf0e059919be1569ac1eb55e273725424883753fedf8753c061ca4bfbcd8a4b3060ba4a4adf6b499b52454798997145d63c984592709745701e22446a56444421a80f43cfd02243b89a5d433fa33f419ad8b24197cdb1417ae7e7413b63c63fa021c53df9b1483d4cb9023d3209773c3ea6853c394efb3b2a790d3a728eb63a5bb01c3a36cad539b36bea395f96ae38650d42
  | 6, 2 => 0xb4505508b324fe99b03b1c5fafedb434afa67aadaf58ea2faeb1faadad10faeaad0c5bd1abe61769abb1a6e8ab94a992ab52db62a99d6bb8a85bc329a8255610a70aed3fa5d0888ea51dfaf1a4e102aba406231da31bb4eaa24d3e86a190249a9ed629319e2dbe589d1ecbc39c029e899b5bb1f19ad4709f9a385a6c97942172960d6e4692f9ae4291d7069f9180cfe5902d5b0c9017ada48e95d4808e6a85208ce6acb38b34a47b88b703e688ad1ada87f329e787f051168604fe9385a4a1268577d88584fccbd18341e6cc825e62e7819b4b0880674d897e6b005c7de26d157d3586167bb6e20f7a98c0657a2be2bb7a2269da79bb57ff78101b437751c4e1
  | 6, 3 => 0xe9c4d5cfe83f8ab9e82f92fee6527f1ce4db98e8e2c64f63e27a972be2295a12e07885e0deea4cc4deb9fbbcde3480bcdd580b4fdcf7b9f8dcc9e4eedb8fa3d3db7af8fbdabbd5f9d8af2972d78489b0d5dcd35bd454066cd45296d2d23889ebcfd29977cfa211b3cf93d6a0cf104267ce8e225ccdef7705cd8a0110cc3c097fcb7a0fdfcad7f953cad60e45ca011952c9e6e84dc9706850c95d344bc8a2587dc89d7b8fc7e502ffc72b1105c6bcc5edc5627f99c1fd94bec0a3db5dbeb94159be8a4766bd2ead6dbc2067d6bbf07120bb8a5aaab9653685b95247afb92f5c87b8852f28b7b15b21b6db8fa3b6187b80b574c2ceb53b688ab533f09fb532e0c3
  | 6, 4 => 0xffe602bdfe6faf54fdf4a2a0fda5e45cfd56bc3dfc9291c7fc71951cfb6d2ecffafd6680fa9321d7f9963cc4f95590f2f943fd5ff7b797d3f760f6a9f6af865bf61649e1f55337a9f3f7bc57f3e15271f3c7c120f389f601f1deac57f14e522fef8bcdfbef6b2279ee12c54ded41d198ecf662d8ec7b5624ec6f887bec41d777ebb11d6beb9e1ad9
  | 7, 0 => 0x335a9b0e31b30d7c313507a630b17a1b30a941482fc81c1b2f57be142ee5f83b2e7627092cbbaac62b5379482ad82ba32563fe1925029ba3242a74e0241a19e72358f6eb212bd532207787b82039fdd71f601c511dbf2e791c91f0b51c7f660e1c02e4e51983ef5b19570811189246be186b8f5c17a485a017802805169ead13167ebc1d161ad83314c25be7147be17a147387c81444561113a260fd131d3b5412374acd122bc8a911f546a60f4142b50e62c7b30db6ae630db3a33c0d359d660d16e72c07852a5a07540f0806d33f740626d89105a02dba0451cc9a0402104d03edab4903490f6b0346c6ec02f5fddb02cb099502c7e1c60122554d007bfa2a
  | 7, 1 => 0x69904ec9690b0d396874221a67108e526608c413655e0be164bb1a6864a8dd9c6438425e6430b85d63ff7f4761b0ce8d5eec2d245e4e7aea5df820a75d3edab75bcd8fcd5ab5abb15a910ab55a24f22f59bf3e13595bb8d457c46348563d6c9d560409b255fdc57d55e7a0d6559741d653e4bf6552bef5e2526f455b51529dc450c1bb7d4f1d7d8f4e31041e4def43ed4cfebf194b8b4c2a4b0d465448bfad1f48be36e947e56217479295b9470ecdb246d95771452bb7f64433319842a809fe40fd5c89408d44063f1911403ef2c9303d7b1e3a3d628f123c05e1c63ba453603b9517d93a36cad5375c328c3627b04f35db239335a9aa79359581363578c84e
  | 7, 2 => 0xa6ea9da8a6d91c97a5dd0329a5c07eeda4234630a3bebdf8a304b735a0e18795a022680c9de491ff9dd97e959cee05e09c26fc249bca85189b4c7f429b2c66e99b0132a199d4553f98fd6fd7988b180e98440b2296f519d9966e67f0956af0e494ffe11f94e23c7191ffdd07911bcb618ff96af68c6c5e0d8a713de38875e2ba86c36049868acfaf861a5c8185db428985cf5b4385a3bc0f859d96c6857f377784013fe7831991368302b3d6824ebd768128f3f3804dee4d7dd7bdf57dc3c7c37b7c8fb079ff8fe979fc07f677d5519e77cbd182776a85b4773a3b4c739f2b3970d0c1256f1f7e7a6ee55b736c96dad26bf88c416bee9c076ad542766a801d69
  | 7, 3 => 0xe4e004dee3412cc1ddb2f137ddaadc85dd21c15add09d483dc5b1b28dc06615adb7c6105db4ac3addb2c04c2da5e734ed916e5cfd7fdd228d6912bf0d5f72ec6d2b37aa2d271ba71d15e3226d11892ced0bc3a17cedaf033ce16f6e3cc39a4bbc9ad816cc87c4895c82a4e78c708d5a6c68acfd0c5e70d4cc43bc065c3827a75c3101f35c0a94172c09467eac08ae272c088584ac02871debfb0bb14bf42ed9bbebd2cbbbd15572dbc1d1430bb70a784baf2a1aeb8b93da7b6e02c80b5111350b4f2b450b49043bcb40748eeb158ad0fb14a7c74b0bd8805b0b62913b084e60eb03b1c5fb0316723afe37ca7af0a244eacd99b96ac584a90aa7319c3a7de7870
  | 7, 4 => 0xff18459fff123350fee73185fe971ab2fd76da79fce97b37fcd4c3e5fba0a51cfb6d2ecffaa3a2ccf9554771f8037aa5f61649e1f46969daf3e15271f3c7c120f29bf981f2218e7ff071128bf05ab396efb5a3deeee8ad45eeca28f2ee18b783edacebaced98e6d4ed6973f8ec663512ec23b66cec01c0ebebf3dd49eb406b8feace13c6eab44034eaac3b0be8f3ed30e7311744e703cb5fe50d18f3
  | 8, 0 => 0xf9554771c708d5a6c68acfd0c43bc065c0a94172b158ad0f8ff96af68302b3d61957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x23108201000005210d200000003210820000000321082000000023108201
  | 6, 0 => 0x10000000000003000000000000000000000000000000000108101000000000a1010000000000003000000000000300000000000010000000002101000000000a1010000000108100000000000000300000000000030000000000002000000000000100000000000020000000000003000000010810100000000000000000000000000000000000210100000000000030000000000001000000000610000000000000030000000000001000000000a10100000000000030000000002100000000000e10000000000c5100
  | 6, 1 => 0x300000000000030000000000000000000001210000000000121010000000000003000000000210100000001081000000000108100000000000000000000000c5100000000000000100000000000000000000000003000000000000000000000c8102000000000a1000000000012101000000000a101000000000000300000000c0100000000000000100000000061010000000108100000000000e10000000000000000000000000000000000000000000000000c5100000000000000300000000000010000000000003
  | 6, 2 => 0xc510000000001081010000000000003000000000610000000000c5100000000000e1010000000002101000000000a100000000000210100000000000030000000000001000000000e100000000000610000000000000030000000012100000000000610100000000121010000000002100000000000a101000000000a1000000000000003000000000000300000000000010000000000003000000000000300000000000010000000000002000000010d10000000000000010000000000003000000000e101000000004c101
  | 6, 3 => 0x108101000000000000300000000c8100000000000000100000000000010000000000003000000000000300000000000030000000006101000000010810000000000c510000000001081000000000000000000000000a1000000000000002000000000610100000000c51000000000000003000000000e10100000000121000000000108101000000000a10000000000121000000000000001000000000000100000000000010000000000003000000000000300000000c5100000000000000300000000000030000000000003
  | 6, 4 => 0x1000000000a1000000000002101000000000a1010000000000003000000000000300000000000030000000000003000000000610100000000061010000000000000000000000000000000000000020000000006101000000000210100000000000020000000002100000000000210100000000000010000000000001000000000210100000000000020000000006100000000000000000000000000030000000000001000000001210000000001081010000000000000000000010810100000000000030000000000001
  | 6, 5 => 0x300000000c01000000000000001000000000210000000000000000000000000001000000000610000000001081010000000000001000000000000200000000061010000000000003000000000210100000000000010000000000003000000000a1010000000000003000000010810100000000c0100000000000a101000000000e1010000000000000000000000000000000000000030000000000003000000001210100000000000000000000012101000000000a100000000000000100000001081010000000108100
  | 6, 6 => 0x100000000021000000000000003000000000e101000000000000200000000061010000000006101000000000a10100000000000010000000000003000000010d100000000000e10100000000000000000000012101000000010810100000000121010000000006101000000000000300000000000030000000000003000000000000100000000000030000000000003000000000000000000000000030000000000003000000000000300000000021000000000000001000000000000000000000121000000000000003
  | 6, 7 => 0x2000000000000100000000000020000000000003000000000000300000000000030000000012101000000000000100000000000030000000000001000000010810000000000000030000000006100000000000000100000000000030000000000001000000000a10100000000000030000000000001000000000000100000000000030000000108100000000000000000000000021000000000000003000000000000300000000c010000000001081010000000000001000000000000000000000000030000000108101
  | 6, 8 => 0x61010000000000003000000000e101000000000000300000000c51000000000000001000000010810000000000061010000000000003000000010810100000000000030000000000000000000000e100000000008c10100000000000000000000012101000000000000000000000000010000000000000000000000000000000000c010000000001081010000000000003000000000000300000000121000000000000003000000010810000000001081010000000000003000000000210100000000000030000000006101
  | 6, 9 => 0x30000000006100
  | 7, 0 => 0x1000000000000100000000061000000000012101000000000000100000000061000000000000000000000000000100000000000000000000000003000000000610100000000c510000000000061000000000000000000000000e100000000000e10000000000000030000000012100000000000e10000000000000010000000000002000000000000100000000000000000000000000000000010d1000000000108100000000000000000000000000020000000108100000000000000100000000000030000000108101
  | 7, 1 => 0x1000000000a100000000000a1000000000000000000000000000000000000c51000000000000001000000000a10100000000000000000000000003000000000a100000000000000100000000000030000000000003000000000000100000000000000000000000001000000000000000000000c51000000000000000000000000000100000000000010000000000003000000000e101000000000a1000000000000000000000000000100000000000010000000000001000000000000000000000000010000000000003
  | 7, 2 => 0xe10100000000000010000000000003000000000000000000000000030000000012100000000001210000000000000000000000012101000000000000000000000000030000000006101000000000000300000000121000000000000003000000000a1000000000000003000000000000000000000000030000000000001000000000000100000000000030000000000003000000000000000000000000010000000000001000000000000100000000c5100000000001210000000000c510000000001081010000000000001
  | 7, 3 => 0x10000000006101000000000000000000000061000000000002101000000000000300000000061010000000000001000000000a101000000000000100000000000000000000000001000000000000100000000000010000000000003000000000000100000000021010000000000001000000000000300000000000010000000002100000000000000000000000000020000000000001000000000000300000001081010000000108100000000010810100000000000030000000000000
  | 7, 4 => 0xc510000000000000000000000002100000000000e1010000000000001000000000000100000000000010000000002100000000000a10100000000000030000000000000000000000a100000000000a10100000000000010000000012101000000000000100000000000010000000000000000000000e1000000000108101000000000000000000000c01000000000000000000000000000100000000000010000000000003000000000610000000000000000000000000000000000000000300000000000010000000000003
  | 7, 5 => 0x10000000000000000000000e10100000000c010000000000000000000000000001000000000e101000000000000300000000000000000000000000000000001210100000000121010000000012100000000000210000000000021000000000108100000000001210100000000000000000000002101000000000000100000000c010000000000000000000000000000000000000210000000000000030000000000001000000000000100000000000010000000000001000000000000000000000000030000000000001
  | 7, 6 => 0x3000000000000000000000000010000000000001000000000000300000000000010000000000003000000010810000000000000000000000000001000000000000100000000c010000000000c01000000000000000000000000000300000000c01000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000300000000000000000000000001000000000000300000000000000000000006101
  | 7, 7 => 0x30000000006101000000000000100000000000030000000000001000000000000000000000000000000000000000000000000000300000000000000000000000003000000000000000000000000000000000000001000000000000200000000000030000000012100000000000000100000000000010000000006100000000000a10100000000021010000000108101000000000e1000000000000003000000000000000000000000000000000000000000000000000300000000000010000000000001
  | 7, 8 => 0x10000000000001000000000a1010000000000001000000000e1000000000000000000000000000000000000000010000000000000000000000000100000000c5100000000000000300000000000030000000000000000000000000300000000000000000000002101000000000a10000000001081000000000000001000000000210000000000000030000000000000000000000000000000000021010000000000001000000000000000000000000010000000000003000000000000300000000000010000000000000
  | 7, 9 => 0x1000000000610000000000000000000000000003000000000000000000001081000000000000000
  | 8, 0 => 0x10000000000000000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 642 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 642 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 484 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 484 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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

def target (x : Fin 6 → Bool) : Bool := (16927035286538995848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75908__k10_aux

theorem PEqualNP.Outside.V_meta_75908__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035286538995848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035286538995848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75908__k10_aux.upper, PEqualNP.Outside.V_meta_75908__k10_aux.lower⟩
