import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126265__k10_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x7878787878787878787878787878787878787878787878787878787878787878
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x7788778877887788778877887788778877887788778877887788778877887788
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x7778777877787778777877787778777877787778777877787778777877787778
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7a7a78787a7a78787a7a78787a7a78787a7a78787a7a78787a7a78787a7a7878
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x7070707078787878707070707878787870707070787878787070707078787878
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x77aa778877aa778877aa778877aa778877aa778877aa778877aa778877aa7788
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x7700770077887788770077007788778877007700778877887700770077887788
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x777a7778777a7778777a7778777a7778777a7778777a7778777a7778777a7778
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x7770777077787778777077707778777877707770777877787770777077787778
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x707070707a7a7878707070707a7a7878707070707a7a7878707070707a7a7878
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x7700770077aa77887700770077aa77887700770077aa77887700770077aa7788
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x77707770777a777877707770777a777877707770777a777877707770777a7778
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (7, 3), (7, 5), (7, 6)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 7, 7, 7]
def r2sG : List Nat := [4, 3, 5, 3, 6, 3, 5, 6]
def mpG : Nat := 0xff
def pool6G : List Nat := [7726763869188]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x45e94b7a
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccaaf088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x42
  | 3, 0, 0 => 0x1e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8e6e0e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xba6ed52a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

def isoMv_11 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_11 : Lower dom_11 roots_11 goal_11 4 :=
  lower_iso isoMv_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 3), (1, 5), (1, 9), (2, 3), (2, 6), (2, 10), (7, 3), (11, 3), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (15, 14)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 2, 7, 11, 7, 7, 11, 11, 15, 15]
def r2sG : List Nat := [4, 8, 3, 5, 9, 3, 6, 10, 3, 3, 5, 6, 9, 10, 13, 14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [16557350847492]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x97a174164e1f3334
  | 3, 0 => 0xc73c34548ad3436851f3eee5273852e5247457c1
  | 4, 0 => 0xd5ebc126818eaf23612867f528491372
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa3333ff00f0f08888000ffff07777
  | 0, 1 => 0x5555cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x322102
  | 3, 0, 0 => 0x87231833013217635403
  | 4, 0, 0 => 0x54894018735483405433
  | 5, 0, 0 => 0x54874
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff1c001ff200cd00ff0000ffff0000ff
  | 0, 1 => 0xe3ffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x573c541bf092cc4903240324fcdbfcdb
  | 0, 1 => 0xa8c3abe4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 3 => 2
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xab92ee7a11441b3d
  | 4, 0 => 0x57e3d3b040dedb7b16bd3049
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x29
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (1, 5), (1, 17), (2, 3), (2, 6), (7, 3), (7, 5), (7, 6), (16, 17), (16, 20), (18, 19), (18, 22), (23, 19), (23, 21), (23, 22)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 2, 7, 7, 7, 16, 16, 18, 18, 23, 23, 23]
def r2sG : List Nat := [4, 3, 5, 17, 3, 6, 3, 5, 6, 17, 20, 19, 22, 19, 21, 22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [25387937825796]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 59
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaafdb53c
  | 3, 0 => 0xedca3b98de98c875ca01e4fbc9c4666fbe0c48f9b93a0677ac4e1d099fb99ae99b79a5d48e9b7fc47aeda0b5590d09ba31d21c6a265aecce23c1e46c
  | 4, 0 => 0xfe74e93bfadbc351ea68d6dfe89b402ee7eb2735e6ecabc6dfb1cdeed4cec84bcce452a2ca11eb99c57cd5f7c1fe05fcbe0c48f9b3206125b21e5f5faec6463ca7c90e05a628c35da44b68b7a22b9b53a1f2cdf0960c0cc2946a976d93ec3f5e8abfb65d8a1670c0896eeca6880b752d87f6a35c7d35afa379658418785844d076b7fa287638776c74982cc468b830545885da2753910b555332ada150e2f0cb4f46ccc44a8b6946479b6f5346ba73d94599c61d41ed9eeb39c38ac239a42a1b319304d227e5fe2b2475032920431f341c032a1f17eb013413e0678d1333706811c09a290a3360e608139382
  | 5, 0 => 0xe75ece4ed3bc31ecd0b7ba92c57cd5f7c2772336be8db99ab98739f5b9049c2fa7c90e05a628c35d9b50d43d9907ccfb8a1670c087f6a35c6874ab8064332150521f5dd5435130c239a42a1b155da4021475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550077f000f0c000c0aa0088aa00008800888a00880f000f
  | 0, 1 => 0xee0000aa00a0330033fa00f0ee00ccaa00a8fa0000cc00cc
  | 0, 2 => 0xff0000c800c80000ffff00cc550055cf00ccaa00aa770077
  | 0, 3 => 0x220022dd00ddff00a0ff00f0ff0088ee00eecc0088fc00fc
  | 0, 4 => 0xfa00fa0000330000aaff0055ff00c000000f0f0000ff00fc
  | 0, 5 => 0xff00aaa000a0330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x402
  | 3, 0, 0 => 0x12440318340c6102318f08c6204318e08c610d330608c62c2320400c620a324608c6207318510c30803
  | 4, 0, 0 => 0x1880c2450644245c6682418844e45062114191355450644d45c66514306211418b21145d8151421101545c659141884d5450844045062134
  | 4, 0, 1 => 0x5c645f45c621345c6793474621145d1340470844045c64cd4706213450620445c84c046c644240060c235c64504191095418844446c62114
  | 4, 0, 2 => 0x1910cd40062043188462470644245c679145c644d470621142110c041880d3450615145d1080470644d45c6093421102145c844048062114
  | 4, 0, 3 => 0x90621145e7229419136845c620445e7182418846641910c24188465490621348c621145c64424
  | 5, 0, 0 => 0x5d818845405c621145c621109405c644d401c188451718844d55c621101405c844040171884d179c62115517188456a5c62115006211550050621145c620545571884535
  | 5, 0, 1 => 0x1718846950062110d1c5c62115017191091719a2115
  | 6, 0, 0 => 0x5c62114
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e3fe1c0e1c0e1c0e000e1c0e1c01e3f
  | 0, 1 => 0xf800e1c0060fe1c0f9f0e1c0e000f9f0
  | 0, 2 => 0xfe00e1c001fffff01e31fff0e1ce1e3f
  | 0, 3 => 0xefff1ffc0ffc0ffc0f9fef9c0f9f0
  | 0, 4 => 0xe1ce000f01cefe31ffc0003f1e00fff0
  | 0, 5 => 0xffcee1c00600
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x95a5d5a591206a5a6a0828522a5a2a5a
  | 0, 1 => 0xfa086a8c468dffadfb7a6adefe08b972
  | 0, 2 => 0xfe08b97201f7ff7a9521bb7a6aded7ad
  | 0, 3 => 0x428cbd73fe8cffadfe5afbfeb852fdf7
  | 0, 4 => 0xffff008500d6ff29ff2800522a08ffff
  | 0, 5 => 0xfede40844608
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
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
  | 3 => 4
  | 4 => 14
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd00a313ac1a7fab5b22adad35332ada1
  | 4, 0 => 0xfc2702cfdfd5357fd9968e05d3bc31ecba307f92b98739f58d0f1e737dc1a4d66784440e4ba2125c4a4deaba435130c242317f0019cdaf84
  | 5, 0 => 0xfe4b2921bf0ce86e89d416e16de027f7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x208040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x4
  | 4, 0 => 0xaaa8aaa
  | 5, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 59 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 59 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (7, 3), (35, 3), (7, 5), (7, 6), (32, 36), (33, 37), (34, 38), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 7, 35, 7, 7, 32, 33, 34, 39, 39]
def r2sG : List Nat := [4, 3, 5, 3, 6, 3, 3, 5, 6, 36, 37, 38, 37, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111782404]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 3
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaaf61ad877e808142a1158a8
  | 4, 0 => 0xb6f5a4a59b5b931983e791e16ae674ae29f1a578
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aacc000000cc0f0000000fff000000f08800000088ff00000000f0000000f07700000077
  | 0, 1 => 0x5500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x235341332103
  | 4, 0, 0 => 0x2675421684416740213321634
  | 5, 0, 0 => 0x21674
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd79b9f8397ffe0c783e40c680e1f
  | 0, 1 => 0xa19
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x53ba97a01abf9501abe00fe57f95
  | 0, 1 => 0x2b11
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 3 => 3
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8dc613293fb6096f32979e28
  | 4, 0 => 0x76e5fe7b4bb5933c3e9727f5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x208040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x4
  | 4, 0 => 0x2a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

def isoMv_27 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_27 : Lower dom_27 roots_27 goal_27 7 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_43 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_27

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_43

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_23

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 3), (1, 5), (1, 9), (1, 17), (2, 3), (2, 6), (2, 10), (7, 3), (11, 3), (35, 3), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (15, 14), (16, 17), (16, 20), (16, 24), (49, 17), (18, 19), (18, 22), (18, 26), (23, 19), (27, 19), (51, 19), (23, 21), (23, 22), (27, 25), (27, 26), (31, 29), (31, 30), (32, 36), (32, 40), (33, 37), (33, 41), (34, 38), (34, 42), (39, 37), (39, 38), (43, 41), (43, 42), (47, 45), (47, 46), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (55, 53), (55, 54), (59, 57), (59, 58), (63, 61), (63, 62)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 1, 2, 2, 2, 7, 11, 35, 7, 7, 11, 11, 15, 15, 16, 16, 16, 49, 18, 18, 18, 23, 27, 51, 23, 23, 27, 27, 31, 31, 32, 32, 33, 33, 34, 34, 39, 39, 43, 43, 47, 47, 48, 48, 49, 49, 50, 50, 55, 55, 59, 59, 63, 63]
def r2sG : List Nat := [4, 8, 3, 5, 9, 17, 3, 6, 10, 3, 3, 3, 5, 6, 9, 10, 13, 14, 17, 20, 24, 17, 19, 22, 26, 19, 19, 19, 21, 22, 25, 26, 29, 30, 36, 40, 37, 41, 38, 42, 37, 38, 41, 42, 45, 46, 52, 56, 53, 57, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872717316]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 9
  | 4 => 170
  | 5 => 598
  | 6 => 424
  | 7 => 115
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbf0ca1e7b1dd6f48a659d6e299039c108b06c363889d5c11795761c55b9ae6f44cc0120f
  | 4, 0 => 0x6d9261006af35dc16a878bdf6a095d9269730dc56468673063b484956330134a63224f2a5fdb3cb65f68c7e35f37458a5dabad225d5859405bad637553dc54de51e9a0044da947ce4d84fe464d41a13b4cc2c2164ab72e644719e29e4618aeb941ecd02440db255740d569ed40ac9e4e404d85f23fef32513e4950a13df62274398c46e6361fda0d35aa744335607c703401120033fc26fe3307e3a72fc883752f2459862cbbb3d02c32dfcf2c2bf9472b501ca72a844a242845594426230a2d25de2f5125956ac8250e2031236290d420fac069206799e72039a7a3165b5ad011e762521172514e10f3ad570cebde210a2a7f2a0798cadd039c065d01411e29
  | 4, 1 => 0xc00d56c6bee6b431bca3d8efbb384455ba67515ab9741fc6b87a279ab471d8adb0dbd56bafed6922af9f6510add67366ada11c5bada0d910ad161ad2a9e5e7efa6dfb9f2a66e99faa622065ea3d1b696a3525761a2a7bd58a2516f6aa195db1fa1626001a0b73fc09e5fb9609c8251279bf4b1c2970c408796d8deca96b55ddc94e1f9b2942fcbdc940c5d1592eedca792e6211c92be8db69230ee519071183a8ecb69eb8c296d1e8bafa8b5895a2f6489233f2188afd892889d5c1187f692a28494f499848220068378936a82eaf4057ef9d9417e32cf317ce372d27bb75d3179fb34b877e5a8b7756b01067568e7e9754efa4d745a82597433e8d36eecd4e5
  | 4, 2 => 0xff881afafe38683bfd929deafc154e07f9f1efd8f8a036dbf79f6e30f631c7caf5850656f469144df194d264f0bf1aedee974ec2ee5f8417ec6e0459ea6564f8e999e68ae6d7b1a7e67694e3e360b02ee1cba029dfd62319de40c023dd280a0dd982267bd8f4bf26d83a0035d801a3bbd751a762d7309a97d4e148a4d449ca6cd3d85793d30e3013d09028cdce98503ccc00c647cb588d5ec7b21605c745b45fc6cb539ac0332b0d
  | 5, 0 => 0x1faed2cb1e3267581e24a3381c2be36c1b8912fe1b7b1df11b1c32b31b04e5c21a67bedd1a47755c1a35b8ef19175943190d4af81850768a163108e01609ced0155cc1b71509e8cd14edf7bd146c654613ecc1ba13b8036813b7844013589cdb13352da41317447112d5ebd010f43716109408f6102987ad101847d70fe351280e09b7240e018adf0da8ea400d1bd4e80b5626ae0acea0cd0ab22f820a2a7f2a0a11e77a095111be092754d108e6aa1408ab9bdc08950f28081fd546081401be073495b4071b662e0693c1aa067301e005b357e7058a132c04a4b5e903ef3358038d66bb0373590d035eef6302e2d24a02c9ab0e01914c620087e167003a0bb5
  | 5, 1 => 0x3e1a00013df622743de1a7563dabd8493ce072593c8087353bf7b0ea3bdd9d7c3b78f0123aeb50ad3ae2c6ee3aca8b613abc62a63a5d1b3938ed504a38a59ad33898f6aa3884c9913834835637c5e0913722a1e836f60eb235f1fb3e34dbeffa34d5195c349628da3424ff56340ea37f33728e933247a94431d394c730f1a87530b7a1f1302a028c2ffd09fe2feec6c72fe306772ef37d622e65ddfd2dd4c2a82dc939442d8bf9ff2d18c2fc2c30018d2b1720ed2a74c3392a4ae00e29adb929293ecf45289c26ca282f2f2f26e3cfa22528ccb721ddb3f721207684210019ff20ff84ed20e3d1e120b7518720a8b3fd209f4d1b208646db2058907c20384d4a
  | 5, 2 => 0x5819960a57c176e1578e40cc5784a535570a97ff56b63e5f53dc54de53cac93153aa01585304d41152644de4521dd1a651a2b467516baa4351585e9a50a6e325505c60d05022646b4fe44dc04fa785b44f881e854f60eda34ecd41594dc0e1c44db03a574d84fe464c8167e84c3229b84be680f94abd43594a025cf249948397493468a2474e14ef473e87ce4737606a46b96e7f46549cce46255e7c4585c5ea44f9004344d7c84e44878a08444707574420deaa42905a8d42872a7f425cba1b423047d44225aff7414b6b9c4123c59c403f0c073faab5d43fa2de193f87470d3f2b12483f1ccca23ed4993c3ebc94d03e7ae7783e6bd0b13e5594ff3e3977ae
  | 5, 3 => 0x75039c61732cfffd7265db5271d83bed715dd1e3713ed5fe7082600e6fa61ad56f5f2f386e3fac206e27b2016e1216bd6dc42dc16d4bd5616cc55a4e6c6d9d1f6c68b6866bde29796aa1fe626a9eaf9d6a99bd0a6a619e2969a9edc7697a004e68da8b0e68b35ebb681ec2e76816eb2c67e5c93867bed7c367a2b8b86730f37566b27d2a6608dbef65cbbab865a92fe7652c715b63c7011663aae20b6359a503633e288563224f2a631647f861851b5c608de701604258046039eda45ee6e0c95e7e33755e5c53bc5cd961f85c982f2d5c26a9a15bf5f27f5bd9d3745b68531a5b4c340f5ada4f055a62d0fe5a033da5591bc30859142e98587a62ee5857138a
  | 5, 4 => 0x8cdb2ddf8cd15d048bb706828b92310b8b80a8928b510d118b3fa7c38b1b993b8b0491a68a67189489a438508929043a88afd89288a2f40588997593884cdeaf8790b9ba86d5510486189f9385dd82ee85cf180b84fd107384ca080e83f2244783c6779c836707bd83210e8d82d6de1182cc915a81ed456881eaeb0b80dec9fb80a69552805c329c7f4862567eec15217eb4c2bc7eab2eb67dcf37547d6897ee7d20a5507cb7bef17c3572d87c0b549a7c0b12c57ac66f137aacbd967a171a0779f71b2979e56b0979dfb75678e899077820855a781b92c777d98a6b77b3e9d177464327773987a47732dc67772bc3847706728676dac65a75afe37375a1c47e
  | 5, 5 => 0xa8f168d7a8c38364a8084330a7a1435fa76b5550a6e281b3a645bef7a6441ea1a61f5e50a56cd9d0a54ab99ba52bcc04a4a010a8a439c232a41b20d3a3facaa3a2516f6aa1844f72a0fff04ea03d6d82a021b6599fa765dc9f6b43bd9f6a46029ed5d8cf9ec463a09e847f4f9dcb395f9d5f3fcf9d003f119c25fab69bef4a029afd00ce9a52e00299fae26599eea94999c7cf6b990ec749985b49139833bf0797e8ee51964ebbb6961b4b5095e04ef095c0e1209523ba3b94e83e5594c3859d92529b9f92008d9891d55fd0912e6501911f693991195cb090f773368fa500888ebe7ad08e85c1758e7c79138e2fa1498e1084218dfc61998d7b2b118d2797da
  | 5, 6 => 0xc2eac18fc29b1eebc2800640c229698ec10ed232c05030e3c048049ebfd70d5dbf2bf9d0bdf9e853bd624c4abce1ab55bc4340b7bc35c3c4bbf6ed72bbe5b466bb1d86c6bb1ce71eba43426bba2c183aba1ff49cb9c16fe3b996403eb97b0f73b94a0902b90ed796b835b41fb74ab307b6718f90b6563b13b609fcceb5e70dadb5894a17b52797b6b434601db3d7c621b39bc193b313c48fb2ce5b26b261ba31b256f7e4b1176e57b10a3697b07b0887b0051cdfafed6922af375860af1bf452ae9bb9deae862093ae69a559ae578d84ada4cf9aacf430deac740ca5ac46395dabc83345ab3ef5e1aab6a06faa047299aa040eb6a9e5e7efa9af78c0a921d95b
  | 5, 7 => 0xddb00eaadda00abfdd1a5b1cdcdd66fbdc4e9ca1dbb257efdba0d354db436d6ddb3b95b2d9c47121d9a22f37d94088f8d93a2ed3d8a9c66ed7deb798d6ddb26cd5edec2cd5e1fd83d5a21dc6d54a6b90d4ea9561d4e1d9d6d4ba4670d3a6cb90d36c5c4ad2eeaa2ad2df93edd2787facd1961c6ad15daeded0890a29d0471c36d03bf817cf8cd631cf7b4d4dcf47dfb6cedd7accce98503ccc2c4c5bcc02de54cbf59b66cb7bbe10cb614a6bcaa231e4ca638112c9fffd99c9f3c797c965eee8c73870b3c690ad53c624f5d3c5c4be01c5b789dcc5744c24c55dbe30c4847ce1c460d144c4586a22c4189ddec4009972c3ab1a23c39999a1c375c318c3757fcd
  | 5, 8 => 0xf4f9fcbcf4b2179cf32e4bd6f2e652aaf2d78e25f294cc96f276c141f20fdb6bf1634661f1222e1bf09c0ebeefe2b43fefdde225ef8ec62cee645855ed6a3723ed67ba1ced5fe261ed5f8816eca69c71ec95dbbaebadd003eb9496edeadd5ce6ea1e7129e9e8c72ce9c43a99e93838e1e91c19d6e8de2b51e879b2dae855ba2be7b468a6e6b58e4be67694e3e65270b5e62e2812e5cd6f50e582e4d9e55b5b95e555b868e541a7aee4ff5923e4f13b55e49db196e48692cbe46cf6f9e44d2824e3b7d54de3a0585ee39193d9e2fef6fde2a1c496e1255e3be11d8680e0729d01e0707fe7dfd84761deb832dede7e09e1de37f86ade12c130ddbe6790ddba9a17
  | 5, 9 => 0xfff07dd7ff881afaff28ae8bff08d758fec3bcd8fe567eddfdefbb73fd929deafd6489fcfd5dd63cfbdd7965fbd45bfdfbb19081fb856cc4f9e3ed80f8e3c933f84efdaaf80d1508f7412ee2f6c70e23f5fb8897f547d551
  | 6, 0 => 0x237d90fd231e8363220d5f942195a8ac212acd6b208625df1fd1841d1fb652d11ed91fb51e24a3381de8a87b1ce5295c1c47a89d1b2104cd1abdfa251a795ca61a1b65df1a0468d51947ffca18fc5f661882eb6d184044461765f31f17383ad716dc2782165c882415c52494155cc1b714f4ea4613b803681391d52413327cf9131da2b0115a1381114398701121ca1a10fa36b410a2cd7b109408f60edea8ec0eb86ff00d15d59f0b61a7a20b510aaa0acea3790ac0dcad095111be08fcb81e08b28e65084b67fe07e482280737ed1e0670b57b065422dc0639c5f505636ce9053f14bf037860f7033c60d90334891e02d09d97027b432e01d2c61701b43c68
  | 6, 1 => 0x5655717b56414462557f5c91557784d654f1735f542a3bbc53cac93152b5191652552df2514e0643514d96cf5149d911509f321e502956f4500af5444cf748a54c4a42e64ab096b74a90c7e24a5a38b14a3f4d9849e34a3c49b7a46b4947355048075adf468c48ae45b7ad3445269a5842ed69b9413bcb183e9b1f303e70cd873df20caf3cf15e1d39aa8b4138a281d236d42baa36a03322360cf407360cf15b34f96f373330be8e331d7a18324e7a7332008a2931586ce6314fc4ae30f1a8752f917a772f177e692eec00002ee1f1b52d682f602c6025f12bc631f52ba15dee2a66ff192a410c032a13432a292d439828ebeb2e27d31c4227863e922668afb3
  | 6, 2 => 0x799ba7d3797f88c87934a9ed7912cf4277bfb8767770855e76e66d3976d7a8b47636ddbf75617f1b752248aa74f7709d74def7ef7472b93073d6ee8072b35aab71fb505e71ca993c71ae7a3170aef5c26fe9ebd76f94b17c6f5f2f386f2825146ef069c56ee8d5556e469ea96e2bba476dee3cc76d6400856c89bc2a6b7d5c95697ea8156958b34067f2786367bed7c367759ae06737e5fe667b89e265b17651659b6bc76359a50362560ea560d728f1607ef8a15d22bbac5d132e8b5c8e153c5c0f54645bfa05395bf5f27f5b68531a5aadd8ee5a5c30c559f5856758ba60ff585218ee5819960a5805878a57ba277957a6e61f5720125956dfae7c5675a933
  | 6, 3 => 0x9ca88ff29bed46509bb229ab9a9eaecb99c7cf6b991110d798dacc5998218669981fcd3b979c322797424b629735483396b370b8967b3c0f9615dff195dd002b95d80d9894e83e55949703ce937ec6d092fc3fa492f54c0d920a199591f4363591a9120a91a0a9ea90017cc38fcbc1e68fba11c68fabf3118ed2cf9a8d586e528d0783248cdb19438caf6d178c9870788bed86f98b80a8928ae57d8a8a253157899aa44a871bbd4c86b67faa8533d5f5846842f683b8b37c82654ec0824243dc80dec9fb80aa390b8076a51f8073565a7f5abe307df369a47deb91e97d937e807d775f757d74a8cc7ca9fad17c7037c67bdd82ac7ba061757b16f7d27ad9616b
  | 6, 4 => 0xc64faf44c55dbe30c4f09b0fc45ac750c43e4c16c25029fac248b362c239923dc1abf2d8c19cda02bf841f7dbf16ce55be49cd71be2adb4fbdf9e853bda85c53bd978469bc84e420bbf2d3e3bbe437c4bb1f6058ba0e68efb9cf7160b8b97b9fb896bee0b4a23ec9b49bce31b4990a5db461940cb42690ddb3d7c621b3598a9db1faa173b1c3f0bfb1438ca5b104fd24b0977828afcf8922afba450caf1cd565aee36e06abb4f5adab9587ddab0950cbaaf860f8a9d168d5a90d87e2a8d8c034a72c7a79a6ee036da6554860a5eb0e24a51e07e4a456db70a4511fd0a34fd1cea1f07500a166d7c8a08d52a0a074e6b49efdaaf79e847f4f9e6e1c509dd58c2e
  | 6, 5 => 0xebb9f5ffeb1dc811eabf3c1ee93838e1e9359149e81ffbe3e76ac327e72269b9e65db0e6e61bc2f3e5d9537ce5d80531e54ff40ae46cf6f9e44d2824e37404ade3177d95e1d78511e1821677e1535906e06d71afdfc86e54dd4e7ebfdd0d1770dbf99c90dbe75620db3264eddb1ea91eda75a8eed95eb904d854acfdd7fe104bd724fce2d70683d3d6e378efd6920ae5d4885f5bd40f3907d3ce8f10d34693bed2b65212d25eb99ad1c0fc53d18cb38cd10c22ded017e928d000bef7cf6ae6fbce63bf4cce0a5adccdc197b0cc323b7fcc0130d3cbdea38bcb37f630cb2a3210cafe6b14ca672bf3ca02b42ec9ac6cdec9706850c8a301e3c83660eec6c5c0c8
  | 6, 6 => 0xffc6afe9ff5695b4ff0cdf9efefd12e6fef0c093fe2cfab8fe2a60e8fddfd1e5fd890f63fcd34892fc1bad56fc02cecffb7ae261fb2bde13fb2a5f25fad3ffe0fac5e212f8ffe83ef8f81083f8d39dbaf836ddb6f7fc51e0f67b4420f54ec7daf48cd99bf452b09ef38f40d4f38aa34bf374b17cf276c141f22c80bcf1c44850f1634661f11b12fbf09c0ebef0995352f068d115efde4408ef9917deecb25929
  | 7, 0 => 0x8f0950aa8d945f338cac4f718c0b847c8b3625d8888801688533d5f584fccbd18357e698825e62e77f2d59fd7d937e8076abcfae71e3fb2171ca993c6e8f07bc6dee3cc76d7b8cdc6cb455396c15eb1f6722ad00602edf6e6013f4555f8c4b285ddc019c571071d553c6b36c4cd3f93a4905654b482379ea472d13a34542b963443aaff4419ad8b2417604ab3be11e0938f32a20376a4f6935ff2d3b358af98e32b9d0193092a0e22ff00c9c2eb6b18529667be1291e227328f2496d287d577e26b932ef2668afb3208d1868194d07b4159b56a613b478a20ed48efb0eccb7400e55ce230dd0f89d084b67fe080127790737ed1e0670b57b0394800200f26ece
  | 7, 1 => 0xff0cdf9eff0a3806fdf4a2a0fcf71076fbadfa39f948ab6af8ec2452ecf9a39fecdb2a90ea5d0618e9e3dfc4e8e6ace1e4386609e3963e6ddfd75aebdc9a6785db3264edd80e38fad3ce8f10d2598addd1c77aa0ce8e225cc9ac6cdec66c1ee5c2da82b5bead66f1ba2b822db6498d71b3aa32ebb27d36afaee5b794aeaf7316adf62d26adf473f8ad70d8e4abb1a6e8aa6baa8ba9536d8da77db8c7a77550a7a4a77657a472fa7ba224bdc7a1752e4d9a6675a29839f57d96b370b8967edfc893494f8992b3eb6e9244de83
  | 8, 0 => 0xd8af2972ba47a138b749d50ab03b1c5f992c8d5562a89ff75df820a753bba80c448b58423ef2c9303e51fe3b242a74e0196926bf
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x7775777777757777ffffffff00000000fffffffffff0fff0888a8888888a8888000f000f000f000ffff0fff0fff0fff088888888888a888800000000000f000f
  | 0, 1 => 0xaaaa8888aaaa8888cccc8888cccc8888aaaaaaa0aaaaaaa0ccccccc0ccccccc0aaaaaaa8aaaaaaa8ffffffff11113333ffffffff555577778888888888888888
  | 0, 2 => 0xeeeeeeeceeeeeeecffff0000ffff0000555a555a555a555a5555777755557777fffafff8fffafff8aaa08880aaa08880fffa0000fffa0000cccccccccccccccc
  | 0, 3 => 0xffffffffffff5555ffffffff55555555aaaa0000aaaa0000ffffffff00003333ccc0ccc0ccc0ccc0aaaaaaaaaaaaaaaa00000000000f000cdddddddddddddddd
  | 0, 4 => 0x3330333033303330ffffffff00002222ffffffff00000003ffffccccfff0ccc0ffffffffccc0ccc0cccccccccccfccccaaaaaaaa000022225555555755555557
  | 0, 5 => 0xfff0fff0fffffff0ccc8ccc8ccc8ccc8cccfcccfcccfcccfeeeeeee0eeeeeee07777777777777777fffffff0fffffff0ccc3ccc3ccc3ccc3cccecccccccecccc
  | 0, 6 => 0xffffffffaaa0aaa0ffffffff11111111fffefffcfffefffcaaaaaaaaaaa0aaa03333333333333333cccfcccccccfccccffffffffaaa08880fffefff0fffefff0
  | 0, 7 => 0x3330333333303333eeee8888eeee8888fffaccc8fffaccc8fffffffffff0ccc05555555f5555555feeee0000eeee0000eeea0000eeea0000eeeaccc0eeeaccc0
  | 0, 8 => 0xffffffff00007777aaaabbbbaaaabbbbaaaa8880aaaa8880888f8888888f8888fffafff0fffafff0aaa0aaa0aaa0aaa0fffeccccfffecccc8880888088808880
  | 0, 9 => 0x333c333c333c333c0005000f0005000f9999999999999999000a0000000a000022222222222222220000ffff0000ffffeeeecccceeeeccccccccccccccc0ccc0
  | 0, 10 => 0x5555555555555555000f000c000f000cffff8888ffff888811113333111133332222000022220000fff8fff8fff8fff8333f333f333f333ffffa8888fffa8888
  | 0, 11 => 0xccccccc8ccccccc8ff00ff00ff00ff00f0f0f0f0f0f0f0f06666666666666666fffe0000fffe0000ffffffff88808880fffffffffffafff0ffffccccffffcccc
  | 0, 12 => 0xaaa5aaa5aaa5aaa5ffff5555ffff5555ffffffff00050005aaaa8888aaa08880fffffffffff0fff3fffffffffff5fff5888a888a888a888afffcfffcfffcfffc
  | 0, 13 => 0xffffccccffffccc00000333300003333000f0000000f00003333000033330000aaaaaaaaaaaaaaa8aaaaaaaaaaaaaaa000000000000a000affff0000fffa0000
  | 0, 14 => 0xa000a000a000afffafffafffafffa5555444455554444bbbabbbabbbabbbaaaaf0000aaaf00000000aaaa0000aaaafffefffefffefffefffffffcfffffffc
  | 0, 15 => 0xdddcdddcdddcdddc4444444444444444fffffff5fffffff5ffff0005ffff000500000000555f555fffffffff33303330fff5fff5fff5fff50000000f0000000f
  | 1, 0 => 0xfffffff8fffffff8ffffccc8ffffccc85550555055505550ffffeee0ffffeee000050005000500053333333033333330fffffffffffafffaffffffff55505550
  | 1, 1 => 0xffffddddffffdddd000000030000000355555555555f555fffffccc0ffffccc00000000a0000000a0000eeee0000eeeeffffaaa0ffffaaa0ffffeeecffffeeec
  | 1, 2 => 0x3000300030003cccceeeecccceeeeffff3330ffff3330eeeeeeeeeeeeeeeeffffffffffffccc0fffffffffffffff00000fffa0000fffaffffaaaaffffaaaa
  | 1, 3 => 0x3333222233332222ffffaaaafff0aaa0ffffaaa8ffffaaa8555f555f555f555ffff3fff3fff3fff3cccdcccdcccdcccdffff1111ffff1111ffff5550ffff5550
  | 1, 4 => 0x555f0000555ffff0fff3fff0fff3fff0aaa0fff0aaa0000c000c000c000cfff0fffafff0fffaffffffff00005555fff0ccc0fff0ccc07777000077770000
  | 1, 5 => 0xf0000eeeeeeeeeee0eee0fff3fff0fff3fff0bbbbbbbbbbbbbbbbffffaaaaffffaaa0333377773333777700000000333f333ffff30000fff30000
  | 1, 6 => 0xccccddddccccddddffff000cffff000c0000777700007777ffff8880ffff8880ffff4444ffff44443337333733373337888c888c888c888cffffffffeee0eee0
  | 1, 7 => 0xfffffffffff0aaa0ffffeeeeffffeeeefffffffafffffffacccf0000cccf0000ccccccccccc8ccc8ffffffff44444444cccccccfcccccccfffffffffffffaaa0
  | 1, 8 => 0xfffffffffffcfffcfffffffffffffffc1111111111111111aaafaaafaaafaaafbbbb0000bbbb0000000000000000000feeeaeeeaeeeaeeeaaaa8aaa8aaa8aaa8
  | 1, 9 => 0xeeeceeeceeeceeecffff3333ffff3333eee0eee0eee0eee0ffff000fffff000faaaaaaaa8880888033323332333233320000333f0000333f0000222200002222
  | 1, 10 => 0x555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa0208309020830602043050201306070330604033050204305040330201003
  | 4, 0, 0 => 0x602102041e02100d41f1e02084021d080041c021b1a402101a1940610140340602180f406021708406161015405021014406131012406110208402100f00406020e0d406020c0b4
  | 4, 0, 1 => 0x1e16022b405100f0341e2a020840616291a406281a03406100403406020f2741e16080341c021a0842602101a42502101a42402100f42302100f40502221a402101a2141e02100f4
  | 4, 0, 2 => 0x51d080340210340f41e16020841c021a33423021b0f406320403423021d0843102100f41e021d08406022e0f4063002084052f101a406022e0d4062d0f03406022c084060210144
  | 4, 0, 3 => 0x60208144061d2b0340a02101a406023908402341d084060238084061a040343702100f406100f03436160208406021b14406350208406022d0f40902101a405021d2b40502100f4
  | 4, 0, 4 => 0x61b0f03406434208405020f08405020d08437021d084063a080340502100b406410208406020f404061a3f03406023e084063d0208405021b0f43c02100f40602083b405023a084
  | 4, 0, 5 => 0x6020f4b41e02084a40502490841c02100f40502480f4060f08034060d080344702101a41c021046406100b034060214334060245084061a4403406021d2b400060403306023a2b4
  | 4, 0, 6 => 0x6021a44406022b53406521d40406020f51406490803406500208406021b0f405020f33406161a4f40602084e40616024d406020f2b406020d2b40613020840602040340608034c4
  | 4, 0, 7 => 0x47021a0845905020841e580208406325703406020853405321a034062d1a5640602084c4060f3303406020d08405521d0840902101441e55020840602085440602492b40602100b4
  | 4, 0, 8 => 0x6020c0f46302101a46216020840502321a40a5e5d0841c021057406586103406601b0f405430208406020f33406025f0d406021b0b4095e5d0840616025c4065b020845a021d084
  | 4, 0, 9 => 0x658026140902100f40616106740613104240611080341e66020840643022b465160208406321a03402100f6441c101a03406430803402221a00405110208406020b084060232574
  | 4, 0, 10 => 0x1c02101a40502106b406430208406601b0b405026a08416020869406020b3340611022b40568020842f101a004
  | 5, 0, 0 => 0x61602743350610731a035095e5d100f506021a337250670021057506167102085060218574a5057002101a5056f02101a51c02101a6e50611021a335061a08036d516101a340350655021a335060257336c51e665e5d085
  | 5, 0, 1 => 0x61a336c0357a16021a33506021a086c506167902085361602101a537160210575063502101a50006110208416021a080050602101a78506160803775065876020852a02101a3450616021b0f506022e1a1d506160210755
  | 5, 0, 2 => 0x1c5e5d101a50658601b1a502101a341d51e0210574a5067d02105750616022e1a5067c02101a5065802101450670101a0350666025733506021b1a6e51602101a7b50658021a335061602100b506161061035060238101a5
  | 5, 0, 3 => 0x602101a3b5372a02101a5062a101a03506023a10575811602103451e160257335801602101a50502101d08505023a101a50616027f5750658020c1a50602101d7e50602101a1453716101a0350616020d0850602100f425
  | 5, 0, 4 => 0x55802100f51e16021a08516021a33005061602087750686022e1a50616791085502101a4a005061a33036d506021a086e5063d02101a506167642085068402101a506021a086d5061602088350602101a8250666021a085
  | 5, 0, 5 => 0x602100f5750602100d5750643101a425068802101a50602181a4a50502101a0f50502101a0d5061602106152316021a0850687021a08506580218575065e5d180f5051602085753702101a1d506101d08035063a101a035
  | 5, 0, 6 => 0x5161a080350658100f0351602101a8d5067610424a50655020e1a516760210345238c02101a50616020f3350602101a4550602100f1250602101a8b50602101d2b50602101a8a50689761042506021d42085067002101a5
  | 5, 0, 7 => 0x5e5d101a215000602101449202101a00506101a0d0351e580210575061602574b51e5e5d100f50602101a915069002100f5069002100d51f1e5e5d085068f02105750516021a4b50616085703506021a087850602101a8e5
  | 5, 0, 8 => 0x6101a034c5050210574a50602491057506021d08405062a02085751e02101a4a5060294084a5050249101a5067d02101a506021a336e50616764233506021a336d5052a021a085932302101a50666021a33506101a0f035
  | 5, 0, 9 => 0x516025733506023a10085065502100f53c1602101a51e16021a33506161b1a9750658020e1a50616027f1a51c5e5d1a0852302101a4a5060296101a5069502101a50616022b575265e5d101a5061302101a50516021a2b5
  | 5, 0, 10 => 0x2316601b1a516021a34085062a021a4b505101a034a5069802105751e165e5d2b50649101a035062a1a080350602101b0f5001e160208406021d085750602101a4e52316021a33505021a1d08506161a4b0355802101a005
  | 5, 0, 11 => 0x61602085751e5e5d1d08562160210575062a021a2b506021a3378505161a33035000502100f4065e5d101450616022b4b5067611104250670021b1a50658021046506161a2b035061057034a581051602085069902101a5
  | 5, 0, 12 => 0x58c02101a5062a02573350616029a1a5052a021a33506021a1d4b50602101a0f50602100f0850602101a0d50602100d0850666021857506022e1a4a5061a1d080350602101a5450655029408506165733035065802181a5
  | 5, 0, 13 => 0x51652101a5068f02101a51c1602101a53716021a085068602101a506021a1d2b506021d082b51e165e5d0851e1602185750006100f0341c5e5d1a33506169b1a2750670021a085068c02105750658761042592050210575
  | 5, 0, 14 => 0x9205101a035062a1a330351e66021057506021d5733505580210575590502101a50689021057506021b1d08505021a1d335061676109c51e5802101a506580294085058902101a50616021a4b5061602084b502101a344a5
  | 5, 0, 15 => 0x658021a275095e5d101a5067602100f5067602100d50602100f035069d02101a51e1602108550005021d0840616021a2b516021a34335582402101a506021a33825068c101a035235802101a50516760208506024910085
  | 5, 1, 0 => 0x602100f33506021a4b535065810570350516601b1a5061a1d330350558101a035061610428350658021b0f55a1602101a5378902101a5065802107550689101a03506023a1a0850655020f08536165e5d0850611022e1a5
  | 5, 1, 1 => 0x60210466e50a5e5d101a5065802100b500061d080340670a1101a50670021a3350643021057506021b1a0f506021a2ba053702101a4a50616021a9f506167608035054302101a5069802101a50616601b5759e1602101a5
  | 5, 1, 2 => 0x62a025f1a5055502101a5066602181a50658020f085061676022b50602101a0b50602100f6e59202101a3453716021a335065e5d081450670601b1a50658022e1a5621602101a5062a760208506582d1a035000602100f4
  | 5, 1, 3 => 0x6162d1aa450616521a4050502101a72506021a0f085068c02101a50643101a035065e5d3e08506a302101a506021a0d08506110210575062aa1101a5a21602101a50006021d2b4051102101a5065502105750670020c1a5
  | 5, 1, 4 => 0x651602101a50695021a3350632101a0350602101aa7506a602101a506021a08a05051602185755802101a3452358021b1a5062aa5101a51e1602181a50676021d085062a601b1a50602491b1a50602105772506021d08035
  | 5, 1, 5 => 0x6101a0372506601b1a1d5060210ac1d5ab02101a345061676020850616021aaa5056602105751602101aa950611101a0350516521a0850655101a0351e6602101a506021d0833506023a1a335068902101a506a8021a335
  | 5, 1, 6 => 0x6021b0f4065e5d14335056802101a50616185703505ab02101a50658022d1a50616025f1a502101a00af51602ae101a5060208574a5065e5d1d2b5065e5d3a2b506ad021a33505021a084a50602491a0850006023a084
  | 5, 1, 7 => 0x64302100851c5e5d100f5061057036d5066610570350616601a5155a16021a085475e5d101a505101a036d5062a02185750502101a6a51f1e0210575375802101a51c5e5d10465061602101451602101a6950658020f335
  | 5, 1, 8 => 0x6b402101a506b3021057506021a4b4a50616021ab2506161ab10350655021a4050602100f145061a08034a50616020e575b01602101a5065e5d0f4b51e5e5d084a50516020e1a5000602100b406021a0f33506021a0d335
  | 5, 1, 9 => 0x61102100850616521b1a506165e5d4d5065502101a506021a335351e160210425060210576c50602181d575065e5d0f2b50616762e4250502101a6c50006020f0841e1610570350006020d084160210570050602101ab55
  | 5, 1, 10 => 0x5021a334a5068c021a0850602491a335061602187e5051602100f59205021a085061602ac4b50616021074506160e1a0350658021b575065502085750558021b1a50555021a0853c5802101a506021a2b4a51e2a0210575
  | 5, 1, 11 => 0x65e5d492b52a02101a005061602b71a51e02101d5750006024908406101a6c0357a1602101a5066002100f5062a020e1a506160218575060217101a5060257334a5065e5d2b535051602181a50658021a40506b6101a035
  | 5, 1, 12 => 0x658020857506581b1a035060210576e5060210576d506551a080350558021a085066602105750689021a0850502101a6e5067002100f5051676104250502101a6d5095e5d10145056602101a51e555e5d085065e5d08545
  | 5, 1, 13 => 0x65e5d08535051602bb1a50655021a2b5062a02100f502101a1d0050006020f33406101a03565ba160210575051602940850616181a0350616021ab150602b9101a5061a33034a5b83702101a51e1602107e50616100f035
  | 5, 1, 14 => 0x61302100f5475e5d1a08506bc101a0350655021b1a51c5802101a5055802481a506581a0803506101a036e537167610425231602105750666101a0351e585e5d085060294100f5062a02181a51f1e02101a5068f0218575
  | 5, 1, 15 => 0x68c601b1a50602181a1d506165e5d5c50602a1100f50502101a78506bd02100d50660021d0851e16101a0350616940803506b302101a506b602101a5062a7610425068c021a3350643021a0859205021a3350658021a4b5
  | 5, 2, 0 => 0x602101dc05052a02105750558021a335061602104650689021a3351e2a02101a5062a0294085067602084a52316101a035bf1602101a506021a08b550658021a2b506b4021a085060210577850516105703506be02100f5
  | 5, 2, 1 => 0x602ac1d3350516022e1a50006321a034232a02101a506160208c550658021a5150676101d425061610c4775065802573350611021a085061602942b50602c31a3350502101ac25061602c1085065e5d0f3350658021b1a5
  | 5, 2, 2 => 0x1e02101a1d50602941d085067002100b50602943a08506601b1a4a50502101aaf506101a037850652021d0851c5e5d105750602101a56506022c101a5061602181a506160218085066002100b50616022e57506021a08725
  | 5, 2, 3 => 0x66602085750602321a0350602101ac95062a105703506581a330352302101a1d50658021a08506021a6c4b50602101a6e5052a101a035066602101a50502101d575801602105750602101ac85c71602481a5c60502101a5
  | 5, 2, 4 => 0x68702101a50006430208405101a1d0351e160208575062a022e1a51602101acb506761102085068f02181a5065576020851e160210085062a02100b50616021aca5ba1602101a50643021a33506162e1a03516021034575
  | 5, 2, 5 => 0x60249100f5001c02101a406101d57035241602101a505021a336c5062a020d085
  | 6, 0, 0 => 0x62a02101b1a606585e5d1a086065e5d1a6c4b6065e5d101a6e606665e5d101a606705802101a6051602101a006065e5d101ac86061676022e1a606160210085761e5e5d101a1d6065e5d941d0860616101b1a036065e5d943a08606586002101a6051602101a086
  | 6, 0, 1 => 0x61602101a4b6068f5e5d181a6062a5802101a605160210481a60616101a0803600062a0210575000658021a33500052a02101a51e165e5d10086ba165e5d101a6065816101a03606169b021a33606665e5d085760006161057035000602101a785000516101a035
  | 6, 0, 2 => 0x6551602101a606167602105761c5e5d101a6e606160210570360616021a4208605167602101a606555e5d1a336051602101a036062a02101a086065e5d57336c6065e5d49100f6001c5e5d101a50602101b1a1d6000616022e1a506580294101a61e165e5d08576
  | 6, 0, 3 => 0x65e5d1a086c60602101a1d086061602101a516061602105733636165e5d101a6001602101a345051602101a33606be5802101a6065802a1101a600062a101a03506165e5d10756000602101d575065e5d1a33726000502101a1d5061602101a2b6065e5d18574a6
  | 6, 0, 4 => 0x602101a424a60616101a33036065e5d101d7e6065e5d101a146062a7602101a6062a02101a0360006021a336c506661602105760006101a1d0351e5e5d10574a6068902101a42606585e5d1014606665e5d573360616021a08406061676101a03606585e5d1a336
  | 6, 0, 5 => 0x69016021a08606cc16101a036067602101a1d60602101a1d036065e5d1a086e60616021a4233606665e5d1a08600371602101a5062a02101a3360616021a08576061602101a976061610c41a036065e5d3a10576065802101a0f61e165e5d5733600067002101a5
  | 6, 0, 6 => 0x51602101a34606165e5d0f336065816021b1a60616021a082b60602101a574a6065e5d101d2b6065516021a086065e5d101a8a6000602101d085065e5d100f576065e5d181a4a6061676021008606585e5d185760602101a1d336062a02100c1a61e165e5d1a086
  | 6, 0, 7 => 0x516021a08500065802100f51e5e5d101a4a6065e5d94084a6065e5d1a336e606665e5d1a33600065e5d101451e585e5d1057606165e5d574b60616021a5733606905e5d100f6061660101b1a6068f5e5d105760616021b1a08606160210c41a606555e5d0e1a6
  | 6, 0, 8 => 0x69016021a33606585e5d0e1a6000602101a0f5000602101a0d506cc1602101a6065e5d96101a606165e5d2b576065816021a086068c02101b1a60006160208575065802101a426062a02101a786061602101a6e6065e5d491057606661602101a6061602100c1a6
  | 6, 0, 9 => 0x6165e5d2b4b6061602181057606585e5d10466000616021a4b506166002105760602101b1a4a606995e5d101a605166002101a60006161a08035001e165e5d085065e5d1d085760616021a334b6061602101a9c6065e5d3a1008606555e5d100f61e165e5d1a336
  | 6, 0, 10 => 0x65e5d1a1d4b6065e5d101a0f6065e5d100f08606665e5d1857606706002101a6061602101a786000616021a2b500060210574a5065e5d101a54606555e5d940860616021b1a33606585e5d181a606165e5d08576000502101a4a500060249101a500062a021a085
  | 6, 0, 11 => 0x65e5d1a1d2b6065e5d1d082b606160294105761e165e5d185760006021a1d08505160294101a6062a160210576065816021a33600061602573350602101a084a6052a1602101a6061660101a036061676021a086000516021a3350616021a08036065802101a576
  | 6, 0, 12 => 0x602100f406160210ac1a61e665e5d10576065e5d1d5733606702a02101a61e585e5d101a606585e5d9408606165e5d1a4b606165e5d084b606589002101a60006101a034a50616021a08336068f5e5d101a61c165e5d101a60616021057856062a6002101a6
  | 6, 0, 13 => 0x6585e5d10756065e5d3a1a08606555e5d0f086062a0294101a6067602101a4a600068c02101a50602101a034a600920502101a500062a021a335066002101a1d6061694101a03606165e5d1a2b6062a16101a0360006161a33035061602100e1a6065e5d4910086
  | 6, 0, 14 => 0x55802101a500068902101a506160218101a60602101a334a6061676021a336065e5d1a2ba0606165e5d1a9f60616021a33036061602101ac56069016020e1a6061602c1101a6065e5d100f336065e5d1a4b536065802101b1a6065502101a0860616790210576
  | 6, 0, 15 => 0x6021d08406665e5d181a606585e5d0f086065e5d100f6e60006167602085061602181a576060294101a1d60602943a101a606ce1602101a6000658021057506bd2a02101a606701602101a600065e5d100f5065e5d10466e6061602cd101a60006021a1d335
  | 6, 1, 0 => 0x6761102101a6065e5d1a08a06061602101a856000616601b1a5000658101a03506160294100861e165e5d181a6065e5d105772606165202101a6065e5d1a0f0860616101a03a46066602101a576a2165e5d101a600065e5d1d2b506555e5d10576065802101a086
  | 6, 1, 1 => 0x65e5d491a08600065e5d3a085061602101a27606167102101a606be1602101a6065e5d10ac1d6061602a1101a606bd1602101a606165e5d1aaa61e665e5d101a6065e5d1d08336061602cf101a6065e5d3a1a336062a02101a0d600064302101a51e1602101a576
  | 6, 1, 2 => 0x6169b02101a606581602100f6065802101a336051602101a4261f1e5e5d1057606165e5d1014606585e5d0f336000602101a72506167902101a60616101a03776061602a5101a6065e5d08574a606587602101a6061660021b1a600065502101a5065802101a036
  | 6, 1, 3 => 0x65e5d0f0850006660210575065e5d101ab5606b35e5d10576065e5d1a4b4a6061660021a086065e5d100f146061602101a0f6061602101a0d606165e5d0e576065e5d1a0f336061602102e1a6061602101aa4606162d101a03600061602185750616021042576
  | 6, 1, 4 => 0x61602ac1a33606555e5d08576001e160210575061676101a426061602101a836065e5d1a2b4a6371602101a4260616101a42036231602101b1a6061602101ac060006021a084a506555e5d101a6065e5d1a33536065e5d10576c6065e5d181d576065802101a6e6
  | 6, 1, 5 => 0x602101a336c6000616020e1a500065e5d49085051602101a57606160210577e6061602941a08606165e5d185760006101a036d5065e5d57334a6061602101a776062a16021a086061652021a086062a02101a426065e5d491a33606165e5d187e606165e5dac4b6
  | 6, 1, 6 => 0x690160210576ba165e5d105760602101a036d605901602101a6061660021a3361e165e5d107e60602101a1d42606585e5d08576065e5d10576e60616022d101a606665e5d10576c7051602101a6001602101a005066002101a4a606165e5db71a61e5e5d101d576
  | 6, 1, 7 => 0x62a02101a576060294101a4a61c585e5d101a600061602181a5061602101ad060006021a334a5065e5d94100f600061602100f51f1e5e5d101a6068f5e5d1857606ce16021a3360616101a5703606555e5d1a2b600065e5d0f335000658021b1a5000655021a085
  | 6, 1, 8 => 0x65e5d1a08b5606585e5d1a2b606be5e5d100f6051602101b1a6065e5d181a1d6000658021a085061602941a336068c1602101a6000602101a6e5000616761042500066602101a5069016101a03692051602101a6062a16021a33606b35e5d101a606585e5d1a4b6
  | 6, 1, 9 => 0x65e5dac1d33681051602101a605581602101a606165e5d08c56000516021057506891602101a606585e5d5733606165e5d942b6065e5dc31a336001e1602101a5000616029408506165e5d10466061602101a4060602101a1d576062a9002101a6061602101b576
  | 6, 1, 10 => 0x61602101a7e6061676021042606165e5d181a60616021a3327606165e5d1808600231602101a5065e5d1a087260658160210576
  | 7, 0, 0 => 0x51602101a50006585e5d1a33600061602101b1a606165e5d100857706165e5d101a7e70658165e5d10577001e165e5d101a60006165e5d940860006901602101a6065e5d101a1d5770006585e5d1a08606165e5d941a33700065e5d101a6e60006665e5d101a600061602101a576065e5d94101a4a7
  | 7, 0, 1 => 0x61602101a03600065e5d1a336c60666165e5d105770000062a02101a5065e5d101a1d08706165e5d105733700000616101a03506be585e5d101a700065e5d101d57606165e5d101a2b70655165e5d101a700061602101a08606585e5d94101a70006581602101a606165e5d101a4b7000006160210575
  | 7, 0, 2 => 0x6165e5d0857606165e5d101a6e70666165e5d101a70006585e5d100f606165e5d1a5733706165e5d1a082b7065e5d101a574a70655165e5d1a08700065e5d101d086065e5d101a1d3370690165e5d1a08700061602101a33606165e5d1a0857700000602101a1d506585e5d101a0f70006167602101a6
  | 7, 0, 3 => 0x6165e5d941057700065e5d1a1d0860658165e5d1a3370006165e5d57336065e5d101a084a706585e5d101a5770006165e5d1a2b600065e5d10574a600000616021a08500065e5d49101a606165e5d18105770006165e5d1a4b606165e5d1a334b70690165e5d1a33700065e5d101a0f60658165e5d1a087
  | 7, 0, 4 => 0x65e5d1a1d33606165e5d18101a7065e5d101a334a706165e5d101ac570690165e5d0e1a706555e5d101a0870006160294101a600062a1602101a600000616021a33500000602101a4a506165e5d100e1a70000065e5d100f506165e5d10ac1a70658905e5d101a70006166002101a606165e5d1a08337
  | 7, 0, 5 => 0x658165e5d100f706585e5d101a33700065e5d101a7260006555e5d101a606be165e5d101a70000065802101a51e165e5d101a57706165e5d941008706665e5d101a57706585e5d101a0870000065e5d1d08506165e5d181a577065e5d94101a1d7065e5d943a101a706ce165e5d101a70006585e5d10576
  | 7, 0, 6 => 0x6165e5d100f606ce165e5d1a3370006555e5d1a0860690165e5d10577065e5d101a336c70006165e5d0e1a606165e5d10577e706165e5d941a08700061602101a42606165e5dac1a337001e165e5d1057600065e5d1a084a606585e5d101a6e70006665e5d1057606165e5d101a0f70006165e5d18576
  | 7, 0, 7 => 0x6165e5d181a606165e5d101ad0700065e5d1a334a6
  | 8, 0, 0 => 0x6585e5d101a606165e5d94101a70006165e5d1a33600065e5d101a4a60006165e5d1a08606165e5d101a33700065e5d101a1d60000061602101a506165e5d101a0870658165e5d101a70006165e5d105760690165e5d101a706165e5d101a577
  | 9, 0, 0 => 0x6165e5d101a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3303f0077007fffffffc08200800ffffffff88ff803f33f03fe23fe0003f03f027f027fff03f03f603f600fc0fc0ff80ff80000000001dc01ff
  | 0, 1 => 0xfccfc0ff88ff803fc3f03ffc3fe00fccfc0ff88fd803fc3f03ffc3f600fccfc0ff88ff803fffffc083c083fffffff027f027fff03f03fe03fe00
  | 0, 2 => 0xffcff0fff8fff03ffc003fffc000000c00c0208020f00cc0fc01dc01fffccfc0ff88ff803f03f03f603f600fcc000ff8800003fc3fc3ffc3ffc0
  | 0, 3 => 0xffffffffff0270ffffffc09fc09c3fcc000ff8800003fffffc0820083ffc0fc0fd80fd803f33f33fe23fe3c000000007700703fcffcfffdfffc3
  | 0, 4 => 0x3fffffc0820083cffffff0208020ffffffc3fe23fe00ffffffff88ff803fc3fc3ffdfffc0fccfcc0208020f00cc0fc01dc01ff
  | 0, 5 => 0xfc0fc0fdf7fd803f03f03fe03fe00fffffffffffffffff3f03ffe3f60003f03f007f007ffffff03fffff600fcffcffd8ffd8ffff3fc3ffe3ffc0
  | 0, 6 => 0xffffffff88ff803fffffc083c0803ffcff0fff8fff03f33f33fe23fe0000f00f000f000ffffffc3ffffffc0ffffffff88ff803ff3f03ffe3f600
  | 0, 7 => 0xf0000000ffff3f03ffe3fe00fccfc0ff88ff803fffffffe23fe0003303f0077027ffff0003ffe00000fcc000ff8800003f33f03fe23f600
  | 0, 8 => 0xffffff0208027fff33f3ffe23fe3ffccfc0ff88fd803ffff03fffffe00fccfc0ff88fd803f03f03f603f600ffcff0fff8fff03f03f03f603f600
  | 0, 9 => 0x300300270027000cc0fc01dc09fffc3fc3ff87ff80c0300000820000000c00c0008000f0003ffc0003ffffffcff0fff8fff03fc3fc3fe03fe00
  | 0, 10 => 0x3303300770070c0fc0c009fc09c0ffffc0ffffff80000c03c001c003f00c000000800003f03f03fe03fe0003f03f027f027fff33f03fe23fe00
  | 0, 11 => 0xff0fc0fff0ff803c03c03c403c400cc0cc0cc80cc8000f00f001e001fcffc000fff800003fffffffe23fe00ffffffff88ff803ffffc3ffffffc0
  | 0, 12 => 0xff3ff3fdf7fdf0fffc0cffffc01c3ffffff027f0270ff33f03fe23fe00ffffffff88ff8ffffffffffffffc3fccfccff88ff8f3fc3fc3ffc3ffc0
  | 0, 13 => 0xfffff0ffffff80000003c0000003f03f000027f0000003c000003c0000fccfccff88ff803f33f33fe23fe000000000000000f3ffc003fe200000
  | 0, 14 => 0xc00c0208020f3f33f33fe23fe3c033030007700703f33f33fe23fe3cfff000ffff00000003f300003fe3cffcffcfff8ffff3ffffc3ffffffc0
  | 0, 15 => 0xff0ff0fff0fff000c00c001c001c0fffff3fffffdf0fffc0cffffc01c30000000077007fffffffc08200800ff3ff3fdf7fdf0c0000fc000009ff
  | 1, 0 => 0xffffc0ffffff803ffff03fffffe00000000000000003ffff03fffff60003303300770070c03c000003c0000ffffffff88ff8f3fffffc08200800
  | 1, 1 => 0xfffff3fffffff0c00003c0000003f0330330077007ffffff03fffff60000000c0000020f0003ff00003fffcffffc0fffffd803ffffc3ffffffc0
  | 1, 2 => 0xf00f000f000fffc3ff3ffc3fffcfff000ffff00003ff3ff3ffe3fffcffffffffffff803fffffffffffe00000fcc0000ff8f3ffff33fffffe3c
  | 1, 3 => 0xf00c000f000f3ffff33fe23fe00ffffc0ffffff8000fc0fc09fc09fffcffcffd8ffd8fffcffcfffdfffc3fff003ffff0000fffc003fffc0000
  | 1, 4 => 0x3f0000027fff03f3ff603f63ffc0fc0fd80fd8000c00c009c009c0fc0fccfd80ff8f3fffffc082009c3fc0fc0fd80fd8000fc00001fc0000
  | 1, 5 => 0x7700003ff3ff3fe23fe00fcffc0fd8ffd803f3ff3ffe3ffe3fffffccffffff80003c0fc003c01ff0000000077007fff3c003f63c0000
  | 1, 6 => 0xff0ff3fff0fff0fffc0c3fffc09c000003f0000007ffffff03fffff600fff030ffff007000fc0fc01fc01ffff0ff0fff0fff03fffffffe23fe00
  | 1, 7 => 0xffffffff88ff803fffff3fffffffcffffccffffff8f3ffc003fffc0000ff0ff0ff80ff803fffffc09e009c0ff0ffffff0ffffffffffffffffe00
  | 1, 8 => 0xfffffffff8fff03ffffffffffffc000300300070000ffffffffffffffffcf000ff8f00000000000000001fffccfccff88ff8f3f03f03fe03fe00
  | 1, 9 => 0xff0ff0fff0fff03ffc03ffffc003ffc0fc0fd80fd803ffc0fffffc09fffccfccff88ff8000300300020003c00003f0000027fc0000300000003c
  | 1, 10 => 0xcc000001c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc66fc66ffffffc00000000fffffffc66fc66c0000000e640e64000000039903993fffffff19bf19b0000000399039900000000e640e64
  | 0, 1 => 0x54c000579903992ac0002afc00e4454c54c5799540e2ac2ac2afc2a18054c54c5799579f3fffffc0019501bffffffa866fc66c0000000e400e44
  | 0, 2 => 0xffcffcfff9ffff3ffc003fffc0020ab3ab3abffabf9eacfffea19bf19bffffffffffffffd53000150000000fff000ffff00082ac2ac2afc2afc4
  | 0, 3 => 0xffffffffffa868ffffffea19aa18354c000579900083fffffc0001501bab0ab0a860a86015315315e655e7c000000039903992aceaceafdaafc7
  | 0, 4 => 0x54f54f54065406ffffffc00015018ffffff000000003ffeac3f19aa180ffffffa860a8602ac2ac2afe6afe454c54c000054062aceacea19aa183
  | 0, 5 => 0xfffffffffffc6eeac2ac2afc2afc4ab0ab0abf9abf93ff3ff3ffe7f1b8fffffffc6ffc6effffffffffff1bbab0ab0a869a8682ac2ac2afe6afe4
  | 0, 6 => 0xffffff540054063fffffc00180003ffffffffffffffd5315315001501854f54f540f540eeac2ac2afe6afe4ffffff540000003fffffffffff1bb
  | 0, 7 => 0x54f54f54065406fff0003ffe40e64fffab0ffffabf93fffffff19aa180ab3ab3a866abf1fff0003ffe40020ffc000fff900083ff2ac3ffe6a1a0
  | 0, 8 => 0xffffff0000fc66d53153d5e655e7f54c0005799000800000000e640e64fffffffffffc6ed53153150015018fffab0ffffabf9000000000000000
  | 0, 9 => 0x54f54f57965797c00000000000e4400300303960391c0000000e64002054c54c5409540e0003ffc0003ffdfffcab0fff9abf92ac2ac2a182a180
  | 0, 10 => 0xab3ab3a866a860c0000000e640e64fff000ffff0399000d53c0019501b54c000540900083ffffffffdbffdf54f54f579f579ffffc003fffc0e64
  | 0, 11 => 0xab0ab0abf0abf13cabcabc113c112cd5cd5cc22cc227ff3ff3f1a7f1b8fff000ffff00083fffffc00000000fffffffffffc6efffeac3fffeafe4
  | 0, 12 => 0x54c54c540054063ffeacffffea1a3ffffff00000000153000150000000fffffffc66fc66ffffffff19bf19b000000039903993ffffffffdbffdf
  | 0, 13 => 0xfffab0ffffa868000153c0001501b00000003990008153c001503c002054c54c5799579f15315315e655038000000039903993ffc003fffc0020
  | 0, 14 => 0x39903993ffffffffffffffab3ab0a866a860153d53d5e7d5e7f54c00057990008000153000015e5cfffffffffffffffffffffffffffff
  | 0, 15 => 0xab3ab3abf6abf1eac2ac2a182a180fffffffffffc6efffc003fffc0020000000abffabf9ffffffd5019501bfffffffc66fc66c00000000000e44
  | 1, 0 => 0xfffffffffffffffffeac3fffeafe4ab3ab3a866a860ffffff3fffff1b800000000000000153d53d503d503bffffffffffffffffffffea19aa183
  | 1, 1 => 0xfffab3ffffabf9c00000000000000ab3ab3abffabf9fffeac3fffea1a0000000000003910003ff00003ffdcfff54cffff540e3fffff3fffffffc
  | 1, 2 => 0x900082ac3ff2afc3ffdcfff54fffff540efff3ff3ffe7fffcffffffffffa8683fffffffffff1bb000fff0000fff7fffd533fffd5e7c
  | 1, 3 => 0x54f54c540f540e3ffd533f1995018fff54cffff579f2aceaceaffeafe7fffffffc6ffc6eeac2ac2afc2afc4fff003ffff0008fffeacffffea1a3
  | 1, 4 => 0xab30000abf1ffffffff19bf19bfff54cfc66540600000000e400e44fffffffc66fff7ffffffc0002a183fffab0fc66a8603ffc003f1bc0020
  | 1, 5 => 0x39900083ff3ff3f183f198fffffffc6ffc6ed53d53d5e7d5e7ffff54cffff540e153fffd503ff1bb000000579f579ffffc003f1bc0020
  | 1, 6 => 0xab0ab3abf0abf1fffc003fffc0e64000fff0000fc66fffc003fffc0020fffab0ffffa868153d53d503d503b000000039003913fffffff183f198
  | 1, 7 => 0xfffffffc6654063fffff3fffffffcffffffffffffffeac0002afe40020ab0ab0abf0abf13fffffea182a180ab0ab0abf0abf13fffffffffd5038
  | 1, 8 => 0xfffffffff6fff7fffffffffffffff00300300060000d5315315e655e7c54f000579f0008000000000000e44ffcffcfff9ffff15315315e415e5c
  | 1, 9 => 0xffcffcfff0fff73ffd53ffffd503bffcffcfc60fc663ffc003fffc0e6454c54c00000000153d53d503d503b00054f00005797c00153000015018
  | 1, 10 => 0x2acc0002a183
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 209 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 209 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 209 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 209 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 3 => 6
  | 4 => 102
  | 5 => 506
  | 6 => 652
  | 7 => 299
  | 8 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd9d005028a9cb3b46ce038e32b1b5db614777f420d1fd295
  | 4, 0 => 0x80eb6cc480dec9fb78e73a207250b8146cc41dff6af90b676600ad626521a6cd64ee82c0632ef1f360fdc1ea5b2abf4f5a72736d593ade4357dda3c2579ad314531ac6c04dea32124ce8f5634be4c50349712d7f48b7e78f47e365ad47887ce547652bfc46c8327b459148b644a8d362444e76ed4382955a43041128414e45153f820b683c552bb83c0cc6533bc78c533b75635639b9cc903842829935c00b2034fd7f0b346fdfa62e685e732e2b929b2da767882c9415c827c96d3326d3e5ee225c502f2071c0861e151a631d581ba1172bf3ef1489fbc3111fe516108e732b0f2e82840d324f160cb8ed2c0ac638520561407f04330fb40429a5c2036e8ba5
  | 4, 1 => 0xff640463fc2a141afa8aac50f5a040f2f1fb9d34eefc725bedbbdd15ebe9294ee875ec86e7a4c5aee024cae3d6beb993d55e7f9ad3583c04d29ab25ccfff6244cab971b5c9d045a5c614a274c49783dec354b810c27898f8c10ed232b25f70a3b118e379b07b0887adfc2337adb79b9faad3358ea30c83f3a1c915cf9ca88ff29604a25b8eacf5ae896cc11b88f496888742bdfc8215146e
  | 5, 0 => 0x1db151691d0712651ce5295c1c6e28951c1ea8ab1bba43ce1b35e73c1ac043be1a6cac401a5f76af1a420a0d1a1bf76919fe4c7f19a5108c19838e97196ab4d91948cecf18472721183f07f7175acbc316bea8451584478a1574c77b1538ab2013c3c823135cbbc311febad710a3c2a310031f160f92d6ad0f6ae5280f27eff20ea9dbeb0e1d1ace0d49b0e40cc034500cb8ed2c0c912bfc0b267a2309e9fcac092eb72508c7617408841e02083b2a0008105b2e0808d91407d043f107a92ec806a5a94706933c980561407f04e12cb504bd104a0399dba7039083d20289750f02863aa30267800a0232e9c0021100f0015da88e012c71550006796900012911
  | 5, 1 => 0x3aa7721d38dd8b733863a6bf385a3ca53830f6ec37fe84de37a8fcac37661684367b89f33646674335ff2d3b34e7ab1333fbef2a33e9c120336c0f39332cc25e31e10fd831c5315531c3f2b43130a19130f9e71a30f82b1530a58343302084252fbdc9da2fb795cf2f048f4d2ee14b7f2df9a54b2dcd374f2d8ffe662d009aac2c6656bc2bc631f52b44c9f72a6d84a82a5ea28029f2c75a29dc987a29a07e682882b323287d577e282ea2cb26b932ef25d2560d25b43aaa25a1f29c250fd2df24d7e0ff246224182446050d237655582372f4bf2306f5d322a10b9d228d93e921b7235c212b067620c26186208625df202818602023fadb1e81a4271e4a45ef
  | 5, 2 => 0x5b65ef735afc1a685a98b9e65a231daa58d8b7e5584ead1e583e0f8657c90a425742b60956e9790f569acceb568378e95641446255dcd75f55871f2c5407fd6c53ff7cd353fe62a45229d275521936df51e49170514a0a135137e1614faa31de4f172ecf4e876deb4e852ab24e3dcbda4de39c774cddffa14c50603c4ad225c84a24f01549e034b449de489949d40b844967a352482379ea472f132f4709ff5c46826f39457b313244939ed04462bbb343f7b17d43f23bc0437c0e45427c5ed74268bc854245120a418db0c5405c203a3fb1e9523f0723b43e5353933e25ccd43db0b2ae3d9e13f03d3f9f973d3bf2233c86650a3c63213c3c212d293be11e09
  | 5, 3 => 0x751e854275125c1274eb84ba744ffa8373fa1f1472fc8cea72f110dd72a8d40e72463d927238369e721baa59720b0a59710db945709eeb9c706e1ee870471a2a703057d670274b557001d9256fa320426f4e27de6f0f85006e082d5f6dbaaf656db24a7f6d6f79d16ca272676c89bc2a6ba4e03d68ef6d7d68cf9ea868b9efad68a7c5986855e14267fb904e67f67b31679ac36a65e23b52657f7f506544f7b66526fe5163bed8cf6362d9c263084dc562e0a70462bd9c2062800368617d1e2460ecd7a360473c5a5fecc2a55f45d43c5f20b6ef5e8c8e4c5e27d2a35dca7a195db80c6a5d7e51e85ccb69dd5c9cd9385c93cd715c6569b75ba854e15b88fa57
  | 5, 4 => 0x969affde96851063952b34ef952543ff95167f7a93fa7e059399552d92d26a6c92c2e55b923433cd9184a5ec90654edf9034e7509019c07a8f4353318ebbe0dd8dd388428be955e68a9858f48a25315789df1e6789bbda998984359f8960e4b689196e0988cba3878863d8b98610f51485b80b1f84ffc9e284d233b484cd56748357e698833022928298c4bc81bdedad81494547809479b08006f98d7f70fa637f6978537ea952747e8ac6df7e5ad3b77e50e4727d7a87077d3d69927cf5362c7c7631ef7c025fe27bd5541f7bb5854a7ac3297d7a3e3b5379f1989a79c12ea178e73a2078c89592771205f676f937c576d268a775e5bce5759d897f755ffdbe
  | 5, 5 => 0xbe44762fbccbcba6bcb92e1dbc9acf0ebc095d23baeac150b8e93909b8b97b9fb83002c7b8001745b7a05526b79dbc8cb7897090b73f1f32b641224ab5741ef9b4577aafb3888d8eb27d36afb08ee53db048a879aee9759daca2e702abbe30d2aaf15344aa430dfca9fec669a90d87e2a8bf4c8da8b5a0a9a86a4693a7fc661ca7d9224ea71d5f87a6c3e8bca64b906aa5c0ae10a442326ca37458c0a2ea9e29a2a719bca1752e4da1679fe0a11b2aeaa0ca69a3a0876280a02bc36c9f9226999f3acf769e02d5969d76872c9d2d75349c7cf0ac9c6e2c279bb5f81a9b1f88879a6675a2996b2ba3983df3dc983a79ec97c6724b976413469737b51496b370b8
  | 5, 6 => 0xe37404ade35ece63e2c7cac8e21b6793e0786903dfeac99edfa4ec62df95cb3dde564c11de1ed520de0cabb4dd6438a4dc9c0c8edbe94931db8a3b97db5a6f5edac3bae6d9216010d89245f5d84d3fb5d70683d3d6e378efd5e9ba93d5c9741cd5815e8ad545f50bd545eb61d45c11cfd3f9c8bed3e17e10d392abbcd36b8f62d3497b2fd34693bed092e1e1cf06f22bce03dcd9cdc197b0cd678a61cc89d163cc568751cb889774cb6e55b1c93e76b6c8d30599c893e0f0c86cacf9c85a059bc8341760c6ed8a36c66b0ec6c64faf44c47fca8ec34fa97cc31e577cc2da82b5c25f7a21c0a7dc4bc098bb26c035e40fc0018d6bbfe5b4a4bebb86b0be750107
  | 5, 7 => 0xfc422efafb395269fb024845fab95443faa40260f923d38af8ffe83ef863df5bf7f0cfa7f77f06fcf75faefbf7577fc6f74d65eff70a0256f63e2b3cf5f971a0f4ec1777f432d187f3e1a5bcf3aa9b98f3a3239bf398faf4f35e9897f35e4fa5f1758ef8f16d28adf10c32aef1030e8ff0572d2defffd319efc960e5efb35459ef1d52abef03b97feef37850eee1d66eee73e447edbbdd15eda9a188ec414e47eb332657eb11a5adea1de24bea130222ea08d200ea019b24e9b9bcb8e8a9bb96e7d015b0e7aeb44ae742764be72269b9e6c3e500e6a335cde541362ce52fb4dfe3f3b93be3c4ce89
  | 6, 0 => 0x11b9d10d1183a7901182c6e9110df92610d6ef02108dfb0010770cab0ff5bd8c0f77b7b60f3209c90f10f8270ef87a470ee45dff0ed48efb0e3886180dc576640dc0f27f0d84502e0d1e0cd30cd63e110c6391500c12d1f90b8217cd0ac0be340a224b650a1979980a07784409b64c7909962958097f42550977ca58096da1b10932f66208f93be008211e3b07ea87bc07e053af07da5d1c06e0d96b06bd49f8062bd3ea05c66026059e07a20590bc2f0576563a04c81f0d04b67d2b045fb09e04488b0403b8f97e03948002039083d2037e484503733d060349be0d02ec2fb002bda0010215f50401fe62e1015da88e00aa156000844599007d1f410069f86f
  | 6, 1 => 0x26786960264098d325f7a4d125e3482e256c8292253f8be525268f58246a381a2462241823013af122a8c1b9228d93e92265d2b9224852e4219084bb218741e72130da6f20fb20e02092f2912081d35e20666eb21f9ebea71ee8ec261e8e0e9f1de501eb1d85f4511d6b46321d276e851ce48d851ca58c691bee88061be908e01bb9917d1b35e73c1affd72e1a9fe2901a420a0d1a1a5a4b19831757196e8264196e064f192a26b118917f94185e1bcc185ae160181b10ba181917b41807907d17e5a7ad17d76223173855ad173661f2165bdebe15db20261567481c14d4a98b14c67d2714adae3f1422af90135bf938134835e3131cdf401315e4f71216d5b7
  | 6, 2 => 0x3a36cad53a1aabca398a337c394afc1539385a32391d1ee337fe84de378bca1936ffad33368f5df836598884354588c13456a4b433a1281a3385f826334b40b3331e9fe033021ba432d07a7632caf5f432b9d01931f34f68318eea8b318bdf0c317940ed313a26f53094ea7b3083d59d304d1dac304653ec30341d6c2f79b7492f524e912f4019f72f09ce382edfaaee2e2b84782e1bcdde2e13aeb42dfee0f82d4f517e2cc42f3f2c934f022bfe9cd42be74a192bba3ca12ad3cf392abb494c2aa192662a6a88422a0c979629d5bdaf29986ee029705dc32931628028f570ff287d8cc6283f931a27cc1f5827a6777d276234ba26c7ae9b26a7344b268829d4
  | 6, 3 => 0x5205ff2951e2d62951c67a62513be795513b9808511f635950edc22b507c18da5008d4164ff030014f8c699d4f571c3e4eb4a5e64eb232304e639ba14e44af874e4076434e384d7c4e2ee3624cd3f93a4c41caf54ba6ad644b746ffc4ab5b96e4a8192c149d5fd7549d095e749a4e7824940b5f647b5b69547989971476a33fa475cf939467a2a00462687e245f52ae245dc9cc345927097458c3c8c44d9360a44c7a78f44bc63f844504b72443aaff4442c99cb43ea975643a1de0c42d32cdc423d9470419ad8b2411970b440291ec04012fa193fd44a1b3e78c6e63e74196b3e5759e03e51fe3b3d5d310b3d53bc333c46c9e63c212d293b94aa723b88e167
  | 6, 4 => 0x689f7e03689eda7667f89bed67eddd9c67a53b1067a1484c670c881e6665ab48664ccf8565a7e8f3657ed89b6459d16f6412729763f2e340637b013d636c9aa162b2a65e61cdae8661c5d6cb61c34a4260a0ef40605adc255ff996d25fce904a5fb4db715fa8b2415f9ea4c85f896f745f3c4a0f5df820a75dca847c5dc653205d8aa9d35d5812945d03b9ec5c5715f65b4487895afc1a685a68458d5a42dfdb5a3762705a310ca95a1f9c0d59cc583a59c9e3fe59832d9e5969d506594ad7bd58510594578562665746ae4d56f38cdc5630c6f75586900f553117e85526984555009bb954dbca715441748553fa739153bba80c532f565f531098e0529f7b5d
  | 6, 5 => 0x7e7c6c557dcb21ee7dbbec7d7daf15047c30b2087bb6e20f7b54260d7b199e737b0a1ce5797ec6d17976ef1679723c017961cf3e78dcf48278b54dc17854aa2577af7e4a7751c4e176e43df676c9172076ad33d27696a17f761be31775d8200474c0d01274a5f3e0743ff3ba740ecae873fc796073e796f1733256d573089c3172f59fd472a13bfd7268742e7212d0e571e224f4717cfb9e715da114711aed5170d0c12570877f866ffab4866fc8f0096fba70416fa10c416f43e6816e2353db6d7463f36d6923656d5066076d175cc66c6f73a86c15eb1f6bb17e1c6aa3505c6a2b6ed669dca42969d4239069d3096169b7177469904ec968c7754f68a4a5e5
  | 6, 6 => 0x945f6d9c94258b2f934f2dc49312104f92d844a7924ad8ac9209d1b391d7069f9115f6eb9112e78990c5170290bc202490aa9ed790654edf8fc63f578f95d55e8f6ea3338ed9b85b8ed3837f8ebbe0dd8e6de3708dea173b8dd7a62a8dbe53f68ce6acb38ccdde828cc5481c8bba63a28b34a47b8af32bff8ae702cf8a24a14089cec5d188d133a7888bf2a28863d8b9886209898816f686880cdd5b87f0511687dfb11686e260028615e3a28604fe9385f534cd85c1a73585b2efa48577c6ff8522ce9b84913b4683dcd41c838f56228328c91a82771924825e62e7817986fa8164a48b8093291b7f74b2b67f44c7347f0d95b47f072af77efd11177ebe36f5
  | 6, 7 => 0xb727a674b67e2b97b65c093db64bb33db5a56922b50f7633b4f845a4b4577aafb34b2de9b3392809b30971ffb2e62e31b242d2e4b18a9ed7b03b1c5fb025d5c5af47bc4baf1c039fae4afa9dae129a99adadd3b8ada098f7ad9b1908ad0c5bd1acffce02ac69ef90ac673b99ac451088aaeb2637aae36330a96dfbeaa8978c18a81de6b9a77b380aa7594ca9a740b070a6ae6ab0a64eff16a5ee6737a50f8eeca4eef371a42d9eb0a3a29397a10b85c3a06cffb1a0238b5d9fb3c5249f2140e59f1e0d939ea04a449d6407ef9d620ee99ca11b299ad4709f9aa6da719a5cc0669a2ff154994ea885992c8d559904c94f971dec04968c8fa594e65ed59493f83d
  | 6, 8 => 0xd3fd9d1bd3a7a043d35c3747d1b7ae6ed1566fbed146681fd12f24a2d11cdc94d0bf680dd014d325ceeddeb7cebddfc6ce8e225cce04a984cd74fbe3cd6c8604cd394b54cce2cceecca5f06ecbef9bbccba616b1cb37d692ca2c216cca266a61c9c52fe7c95d344bc900aae5c8bd2678c8863972c7bb413ac7352dc6c62a92a9c61d4f36c5c425e3c57ef711c46c46cbc2ab82d6c1d9506cc192d78fc12a8239c0c5fa01c0b8b968c0867f99c063948dc03e8a5dc017b4b9bed7a5bbbe93f34abe8a4766bdd10cd9bcc99208bc203727bb9554cdbb74b7a6bb5cd4dfbaa91f64ba90d4b6ba81a3bfba16d929b8425026b7e59616b76bf03ab749d50ab73c469d
  | 6, 9 => 0xf7f00e50f64d0fc0f56a71faf47c8d24f401f3b4f3e15271f3adf1bff270b34bf15ee254f12f161bf1030e8ff09861a3efdda5abeef606cdeec50c04ee9e9fbcecdb2a90eba7d751eb9e1ad9eb560547eb240532eb1a9bc8ea65ff4dea5aa16aea30b88ce9ce6f7be9b624cde9675279e940361fe8cf8b5de5c5e683e4db98e8e4278997e3963e6de323e6a4e31c0ee9e2ed9a8fe25e7820e15d3e31e142fc6edea7ac56de0cabb4de035834dcc752c4dc74d112da54714bd9ceba03d9c22b05d9245039d8f2fe39d8c66719d8af2972d8ae1c6bd898749dd84410c6d83420ded6c022f5d66d61e3d60a8accd5e4abffd5ba5b61d56bc4d2d52fd28ad4902d6d
  | 6, 10 => 0xffdd78bdfda4bc6dfcf71076fc443316fc209fe9fb15dce9fa9ef3ccfa2bbb81f9c85ff8f9997546f948ab6af9337520
  | 7, 0 => 0x24f1d90e2358f6eb2326239722f2b3902238380d21f40ce0207787b81fbaddb21dbf2e791daf03d91d0c61251c91f0b51bf4df671b9b06e31ae554351a507ec01a34575b19e4b47719b15e68196926bf18daafeb18c0d66d189246be167ebc1d1658ec5615dadce1158f019414c25be7147ef837147387c814445611141f8fdd134220d912a155e411f546a611c9fc5910739a89106602d21000623e0f4142b50e62c7b30de1f81f0db3a33c0d40c0c30d359d660b198ec00a5133e10a42f49509d69a7109bdaa1608165c6807540f0805b24c680544cdf60499b2c103d6c52b038261540365dd180355f04503343bea01c0cf2f00f8abef00aa1560002f4827
  | 7, 1 => 0x55fdc57d55e7a0d654bb1162545907f85169512f4fa888a84f85907a4f1d7d8f4f1c75a54ef1c5a04c8d80f44c2e2f4148f3469d4740c42c472cd894470ecdb24621c469461afaa94514c0b44488eff6435961484323f83b4298d5fc4004cdb53f14e4603eca17bc3e9a49c63d7b1e3a3c5cd0913c153f903bcc4b8e3b8834553b41294f3a36cad5395780d4386dc675385c5d6136f7f7a0363bc0433627b04f35a9aa793573656434bd92e3335a9b0e31c32ec331701ec5315f0dca3104b0b430d47deb30a33131300c253e3002663c2fc81c1b2f57be142e33593e2ceb381e2c9d909e2ba848fd2b3beed92aa950482a9b23e429f7564d28f185fd2506b086
  | 7, 2 => 0x8a7a9a9d8a149a77895dd9a188c8f8608875e2ba86c3604985cf5b43859d96c68575b2fe84135e9583b31a7d83490ab0824f20f68077f7197f7fc5137dcd42aa7c3a52057b7c8fb07b4724a47a5ac63379fc07f678e4f5a278ba6f2e776a85b47723946b76b2c08a767595fd75a33707748bed82739f2b3970d0c125701786986f1f7e7a6d7be4fe6ca48b736c62464a6c33a3606b4091ec6afb3f026ad5427669b269f969904ec96874221a679e3ab8679b211f67851a7467108e5267103ec5655e0be1652bc2fb64bb1a6864894ca36438425e62a89ff7608a602b5faaa4325d3edab75d319ff65c8776aa5a910ab55a24f22f59d31add59bf3e1357c46348
  | 7, 3 => 0xc58557c3c41fa15ac3827a75c3753fb4c2d474bfbf75efa6be769f18bd4fdec7bd15572dbb70a784baf2a1aeb6e02c80b5f8321ab4f2b450b29ef262b275c1e6b0316723b0049811af359018ae6719a8abf80939aac32e09aabb0592a99d0106a8fc3611a8fa3d0ba8aceb64a86f1acca7de7870a768100ea6ea9da8a690c6e1a6486d73a54349f0a4ae5f18a3bebdf8a3ac4ce7a392fab3a1eb8460a022680c9deb9d439bea8a5f9bca85189b4c7f4298fd6fd7978477cd9549597394e23c7194dbd1b49492ddb29242763791ebe8bb914b1dc690dec3a2902969688f46e2be8ed4acb68e96f8e18d8425078c9dbddd8b992cb38b0ce0d88adcf5568ac1d328
  | 7, 4 => 0xf9fc3054f6270e5cf3e15271f3d7fef1f29bf981ef96d1c2ee9b0dd6ee82c328ee18b783ec58a0dbebb952bceb406b8fe9d243d8e78c552be72b167be703cb5fe6eaac2be380a0b4e3412cc1e27a972bdf95cb3ddf1c1212dd09d483da860cd9d83e1e90d65b2656d4ac4c78d3bf84bcd15e3226d0bc3a17d07dc621d0657b73cff609b7ce16f6e3cd52d7cdcc2059facaccec61ca5f9173ca2c216cc9ad816cc90dcec6c8de18bcc8a2587d
  | 8, 0 => 0xf9554771f56a71faee12c54deab44034d43a869fc708d5a6c68acfd0c43bc065bc1d1430b40748eea4234630a0e187958302b3d677cbd18269904ec95d017f515b40b6ca55d974724e31041e46d9577144efaef63ddfa6723d084ce73ba45360358f846f1957081117a485a0167ebc1d0efe0b3a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x192200046045d46016325004006482c8298080000324022032099280080802c960105101004002002c6498170105058c940164b008a880802593250010100400c09922018100000048c9203001922000c605c0564c9415007b264a8082a00b2580414064010023264880605c0465453250048264a8082a00b24595010540164a30208808020032416100c09928ca8082a00f0119324404018e30264880803c432540415005928002c20200e54c940040401000000000000a00000c910080a002002c64a00e00553400a400
  | 1 => 0x200044020000016324808000028864901000c950105301002326480c6020036041100c100064a00201808019540040301000006480440200000c9008808008a82c649808004132440302001920100c60200654c0100c10000d19209180800c94540230100308a09926034132540415004006488001180800c910440302000080b19260400610c9100c08008c99202181000c905804302ae992a020a802c9069404150078264a0020200c04c9501054010018020014609c132540415007b264a0020200801803140a304
  | 2 => 0x28aa219260200164c0100c10008282c64980800000080e204000000b2124080041544324c040000280649008018132440301000006480840400001153248080064a0a01180801053244030100232a29926020000016324804000000020081000c94544030100232a019260200154c9400c04008002c20180800c91001230100282a020a6020046544324c04008ca826498080100058c9301002320b18a6080000816324c040064a0003180800c0058403040022a2000460c0001816324c040000192031010018031406304
  | 3 => 0x1920a00c6020060105018c0400c0992801808004132406301003008a9926020010016324c04008099201180800003000a20400192208246020006940314c18006482a03180800c00584030600082a020a60200154c9008c04002ca808298080115504c930100192a0a0a6020050416324c0400ca9802018300000058c92040020a6480c6020032414048c04008a992201808011810440301000000501c4080000016100808006480c091808004132440301003026480460200654c9400c04008ca80829808011532402301
  | 4 => 0x302a21926020032500008c04008c82c649808000010002202000348a99260200464c9008c04000022a6490080000500c9202000002001c4080006944324c04002c82c6498080019058c930100282a019260200654c9104c04000028a64901000c941441301000000b20a402000000000840c00c2a2a649808004140040301003008288060200464c9404c0400c022a201808011932440301001920b0806020032544404c04002ca00201808001a500c9301000002000c4040046016324c04008082c6498080000500c5204
  | 5 => 0x208804040032441400c040064a2820980800003500a20400232648826020032505404c0400001aa2010200041058c9301000006a00c40800104c9008c04008c9928298080115324413010022a200046080000115008810000c02c6498080105504c9301000b26008060c00564c9414c04000002c0210100000058c5204001928080c6020006940414c04008c28264980800c90081230100202a020a6020032514018c0400c0992031808001a500c530400192808806020036041100c18000000c071020018132412301
  | 6 => 0x101c40c00000020188040000288609020000000002102000002a98040c000014440480400002886490080000000000010000020a004020000014018818000022820900800000584020100000010244020000115008818000028a649008000015500201000006488040200000000104080000180201020000032505201000008008040200000000084100000280829008000030040206000000019220400000140188040000000070820000032441201000002088040c00000c500881000c0a2a649808001532406301
  | 7 => 0x600044080000006048804000008220100800000000a104000000000c20400000d4018818000020a011008000041440201000008a88040200000c9404804000018a20102000003540220400000a099240200000400488040000192031008000035402206000006000440c0000055008810000020003100800000500e204000006482440200000000000080000282649010000000806206000000000420200000c501881800001800310200000454022010000064a004020000040008818000002c2010300000500c5206
  | 8 => 0x19220200000003004180000000628820000000006106000000000c20200001054048040000082011008000010002204000008080c40200001140188040000288609030000035440206000008088040200000c91048080000200011008000015402206000006280440c0000014038818000020a209008000031406204000002080c40200000411008100000202011008000010412201000000a80c40200000550088040000282829008000000000004000006000c40c00001050188040000028091008000000006104
  | 9 => 0x6000000008220c000000010440400000000908080000000c01040000000200202000000010040400000002008300000000c11060000000182208000000040440400000008288080000000c5106000000008220800000000384180000000010830000000040104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x38102208080181e0e020201c060683016060502c14040481410070301408010200c0401
  | 4, 1 => 0x8803e1e0b078201805004141908074380b0804c2c0f0d82c34190c05c2c15020502612
  | 4, 2 => 0x20843c18160384c14158603c26098a85226010a02c020709c4c251208c0e07108784421
  | 4, 3 => 0xa2e0c0045a18
  | 5, 0 => 0x240ec8e461e114043e2210c6242209007e3c1f0f4783b1d0e470371b0d46833190c4602f
  | 5, 1 => 0x2b9586c3a2a808705429914a42f28940064f190f09c4a0100c764d260e49602251080449
  | 5, 2 => 0x24104c05f268d8bc5d1c970ac5b2d008b003018d804551c9347c38228e49e59290d40658
  | 5, 3 => 0x11acd4693314886401d1a0ce622a19804383297c6c3e1917478641b0f0aa632b008c461
  | 5, 4 => 0x348c0f4723c9e0ee031e1d8d42d3a9d0e672389c0bc0234808bc6f291a07c6a2e9b8da6c
  | 5, 5 => 0x42905083841874048201204ae7a40130a47f1e008706b3d1f86039201f4987c368f0f638
  | 5, 6 => 0x1c91c84503d00c78021b20cac0243214660318a1c068c411a078534590d1489272210e86
  | 5, 7 => 0x301c8043c328f1243e018dc82021e2442a7e1b16884902823c7272471a0ca031e1f8b48d
  | 5, 8 => 0x4b8f10a961c94c8e952c8c478582a1903a93300d8fc5a331587250012508254330752641
  | 5, 9 => 0x23251369a359293c9d1c97c043e3a0e48c9c4da6804992a1607c5d4c074da5821104c802
  | 5, 10 => 0x52975482d3228d44411aa853c4850008b02f320f86e954d1acae9f338d4042f1e1880640
  | 5, 11 => 0x4114ca47b5493150031e1b54ca74111090531b904889d5312078692b9c86a034f104046b
  | 5, 12 => 0x5a8f87cb459ac8ba3958808aeb01e2bc72ae56a1462510fa1878ac55aa878a60115472a4
  | 5, 13 => 0x5c951703c1e1ed54372b1056e9316a0c04501e15536aa011441e41392d904501c8e4043c
  | 5, 14 => 0x272f0ae881e2b87a4605008723c1e1fd54023d2c4d23e1f2ec784f3d809105d320645aba
  | 5, 15 => 0x7287540ccac36591390c932b2218246602fd7cbd43aa0727f018f0f452
  | 6, 0 => 0x64b49a2c74cb3da0cf670dd929966998a2cc65b1d94c964a5d900263b18a48062b1186c2
  | 6, 1 => 0x70b81bed469b79bac866b3d00dc6dac9a0da5cb1c6ed90136100d767b59aad46434d96c6
  | 6, 2 => 0x63b259e5229321c6cb70265d0e76e309ccbf6f381c0d172b9198371ba5dc6e22900900cb
  | 6, 3 => 0x28bade2cd71ba9e0ef63b59dcc97694942ec75945009963b3dd6d17531d32cd5cae46ee9
  | 6, 4 => 0x4cbd9e8cd7a325a09978b8ca2987aa01589770b7de8f37914996c4293c5b6c76dbb93237
  | 6, 5 => 0x751447cf9763c4a4ed65ac99ecd5cb219cfa67b212ea16e3e4a2f374105f05262009daf7
  | 6, 6 => 0x663256efd7a37192f9700d882fc5cb30a23d713edc8eb1bb75dcc26597172c76fb81c651
  | 6, 7 => 0x773586ef16240d42511b20190cf66408825659405ef005cbcdfec44bb3df0cc28bf9b803
  | 6, 8 => 0x1f24610c97ab1e02cc1fab1e70771385e8c4833747cd928bdd8ef6639446f05823d602c7
  | 6, 9 => 0x6ca859f024ca01c8eb5931d96f285ae5c0c764aca145267ba1ee3772419c4d984b958ee0
  | 6, 10 => 0x7ab31a08056351b4f4752646cc75633dac8f78964a45167201e4cc40319925177411c10a
  | 6, 11 => 0x65bddd08070ba992511baca14cf86145b4de75ba9c2cf6fb35a8c82cbd99edb64b8d3252
  | 6, 12 => 0x7f324a4e04c8ddcefb28b25e2dc66c39ff0d7bb2197061b3f9d4c92b165c6c863bada2f1
  | 6, 13 => 0x64be1fa8f7b39082dc75c30a4c41f31d96f71bb30b2514cb1dd6f17dbe1c08f7db920cc9
  | 6, 14 => 0x88330a2c72b33596d9403219af128b31f10f71a3dff0378ba9fac77b3d52ec965b1de2b7
  | 6, 15 => 0x4c959d4cc01bf598376c33d98f38133942e01bb3c04518933192ea1b949b2b78100a22cb
  | 6, 16 => 0x8b0fa20e54c949ef1567335989987419c7117dc08a43f7eb1e28cf6794a2636694314311
  | 6, 17 => 0x7195a20eb78b818ef379149c6d3753262cf678bc1c6c863b35ce5279bec825266a658eeb
  | 6, 18 => 0x75ac9a4c31f32ca2ce6480c040240270b2cc6d325e2ac78c606f17403622ccf7c8d8b2cb
  | 6, 19 => 0x64b25b03778add003f28bdc06c91bbe5e2cc28a65f706664658ef17bb2d965164b1ca4d8
  | 6, 20 => 0x6c324a2d120bf5eccc1fc6972f8
  | 7, 0 => 0x92485f6ca934864b248e402452362c85cf008db2a392273c8637208fc7a3ac58e3618f1b
  | 7, 1 => 0x91baa48e728c02491f754aa4ed89039d8b2992c1194ca94945d4c56c4a2411c93c8a0123
  | 7, 2 => 0x95baa591c8fc7253248ecaa5aea73cb2451f954923d21924ae412962c764ae773caca32a
  | 7, 3 => 0x96b62091c95c79952c6546d952a954a63efb971464d008ec6e571f8ecba52ea73cb63729
  | 7, 4 => 0x6c4a640ca964a64cea8ec11d50073c8a372e8e4a995257dc025d2a7549652dc75491b121
  | 7, 5 => 0x6c4aa392192c91d4ea953298b1b914963f2a96ba98f0491486091e93cb254e7903a9d525
  | 7, 6 => 0x8fb9e4aea96c6e453073c6e42ca6e48256ea96c6e011d6539e532a93cbe5b2a8e47e5300
  | 7, 7 => 0x80145d52573c858b257547a58d892cae531b7549a40c797c92371d654724d1e7dc825b2e
  | 7, 8 => 0x6e4ae5b1b754758ed895c7e3cea8fc7e4b2b94cb2392a95475b90092c9648e7914aa4b2c
  | 7, 9 => 0x4b640ea28baa4b1b8db9e092a
  | 8, 0 => 0xea6c362610498411d4d8984c1b13082411b1306c361b1049841260d86c4c1d530
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 6 => checkCutEntry dom_55 roots_55 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_160 : ∀ i, 160 ≤ i → i < 170 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 160 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 170 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160))))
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
private theorem z5_592 : ∀ i, 592 ≤ i → i < 598 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 592 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 598 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432)))) (range_split (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))))))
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
private theorem z6_416 : ∀ i, 416 ≤ i → i < 424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 424 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)))))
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
private theorem z7_112 : ∀ i, 112 ≤ i → i < 115 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 115 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (8606510212829575032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_126265__k10_aux

theorem PEqualNP.Outside.V_meta_126265__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8606510212829575032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8606510212829575032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126265__k10_aux.upper, PEqualNP.Outside.V_meta_126265__k10_aux.lower⟩
