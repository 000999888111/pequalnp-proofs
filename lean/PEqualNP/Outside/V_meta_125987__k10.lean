import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125987__k10_aux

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

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3cfc3cfc000000003cfc3cfc000000003cfc3cfc000000003cfc3cfc00000000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf0f0fcfca0a00000f0f0fcfca0a00000f0f0fcfca0a00000f0f0fcfca0a00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x30f03cfc0000000030f03cfc0000000030f03cfc0000000030f03cfc00000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x30f03cfc20a0000030f03cfc20a0000030f03cfc20a0000030f03cfc20a00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 34), (4, 36), (6, 38), (10, 42), (12, 44), (32, 34), (32, 36), (46, 38), (40, 42), (40, 44), (46, 42), (46, 44)]
def r1sG : List Nat := [2, 4, 6, 10, 12, 32, 32, 46, 40, 40, 46, 46]
def r2sG : List Nat := [34, 36, 38, 42, 44, 34, 36, 38, 42, 44, 42, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775877362210]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0f98c96c8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff18ad65ad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 36), (5, 21), (5, 37), (6, 38), (7, 23), (7, 39), (17, 21), (19, 23), (20, 21), (20, 52), (22, 23), (22, 54), (32, 34), (32, 36), (33, 35), (33, 37), (50, 34), (51, 35), (48, 52), (49, 53), (50, 54), (51, 55)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 7, 7, 17, 19, 20, 20, 22, 22, 32, 32, 33, 33, 50, 51, 48, 49, 50, 51]
def r2sG : List Nat := [34, 35, 36, 21, 37, 38, 23, 39, 21, 23, 21, 52, 23, 54, 34, 36, 35, 37, 34, 35, 52, 53, 54, 55]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [56294994223650]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fc3f00003cfccc32e3ab03da
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8b7f03f48f2bffccd72e3ab17da
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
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

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 34), (4, 36), (6, 38), (10, 42), (12, 44), (20, 52), (22, 54), (28, 60), (32, 34), (32, 36), (50, 34), (46, 38), (40, 42), (40, 44), (46, 42), (58, 42), (46, 44), (48, 52), (50, 54), (62, 54), (56, 60), (62, 60)]
def r1sG : List Nat := [2, 4, 6, 10, 12, 20, 22, 28, 32, 32, 50, 46, 40, 40, 46, 58, 46, 48, 50, 62, 56, 62]
def r2sG : List Nat := [34, 36, 38, 42, 44, 52, 54, 60, 34, 36, 34, 38, 42, 44, 42, 42, 44, 52, 54, 54, 60, 60]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [68437051318818]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 27
  | 5 => 143
  | 6 => 34
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffe1bfb8f1d6dd02e8eedef7d3626b4bca82d250c0307807be0561dab885be4aac2ae786a1bc4a2685233c4d750ae38267e63c8c619bf234548d85c3523accc64b856dae4094914a407601ba3b15e8c432f00ac32450bf531fac724d119d419c0d3e52f10785645104de7b76
  | 5, 0 => 0x80b00db8802e5d237dc0ceb27b5fe0e67b57183c7a398684787f814077754fde761d2a197310d2b971dddd59703c41496decd7ea6d3499896c89c30b6b6d2e206995bba8681247636526ca77619201265d624b6a5cd684815900de275520dbb952c5a8c2512dd5fe510f466e4c93db9b4baf2d784a70dfc0499dd5ac483c9053466c73ce44bac60c43ba822d43894f7741682c4a3eedd9b33ebb2c0a3dbc7a333bdb18913b0dd74534ea040733476a3b32f00ac331c95a622f2313882e345f442be3d90d2a695cf526465455226651e71f475cd01dd343ee1a3d9d91181ea90517b655ee107b046c0d4f12330b9e522109f49f6307a1e666027021b600ec874e
  | 5, 1 => 0xe3fbafffe01bad91defb12a0db1c1704da2bf89fda29c5d9d9b7d8f3d98acbffd84ed5efd5138bedd0c9bcbbcf78fdf7cf61b1a7cea8f292ce9ea68ecb9f2fc7cb7fe949cb18e574caeb808fcac8f024c6330426c0442667c018f42bbcec7df1bce09dd9bcda4e93bcc42c3aba626884ba459516b916002eb88e7d9fb6cffbabb548d958b4e09519b2043094ae20258dad54f17bad0b7792ac1fffb2a9ef322fa92b7524a73df6a2a62866bfa01542d79ec973069e7b792b9e6c2c229a8c29b49a44a59199d9844e985a3fee9739c82995bc8101944c8af893787a54915cd877906ff1eb8fdc2dbb8d23d72d8ba55a218a42ac8388c984eb8580329481a0d120
  | 5, 2 => 0xff16fbaafdf9cb9afddc0404fd04ad03fb2846fff9557e94f5fbaaeaf487864cf424b3c6f18e07f4ef7eb60ceed2f71fed1d6449ec84f775e8572463
  | 6, 0 => 0xfdf9cb9af9219bcdf438b0ceef945754e8572463e12e7098d98acbffd1229a47cb7fe949c872f5e8b9f5ec8eb88e7d9fb0c2758fad0b7792a92b7524a4e5cfac9e7b792b9c08994085d3f3cd7d2307bf616ad6cd5f32b75e4a86810843894f773ee011902e36920a2957f7c720b8053b1a3d9d911a38d81412ad22850c99170a02274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a8a8a80000000101010101010101028282828000000004444000044440000aaaa0000aaaa000154015401540154022222222000000000505050555555555
  | 0, 1 => 0xaaaa0000aaaaaaab11111111111111100002aaa800000005555505055555050a000a0000000000155555554000000022022202220222020505050505050505
  | 0, 2 => 0x888800000000000155544445555444468282828282828284400440044004400aaaa00000000000155554141555400028282828202020200055005500550055
  | 0, 3 => 0xa000a000a000a0000001111000011112222222220202020440044000000000022222222aaaaaaab55554140000000000002aaa80002aaac444444444440000
  | 0, 4 => 0xaaaaa000aaaaa00111111111555555542aa82aa82aa82aad50055005555555500000000aaaaaaaa4444444444444446aa82aa82aa82aa85500550000000000
  | 0, 5 => 0xaa0aaa0aaa0aaa0b55555555111111108aa88aa88aa88aad511551155115511aa008800aa0088015555414141414142a2a28282a2a28285454545454545454
  | 0, 6 => 0xaa00a000aa00a00111111111100110022222020222220200505050500000000aa00aa00aa0000014141414155555556aaaaaaaaaaa80000000050500000505
  | 0, 7 => 0xa800a800a800a8015401540140014000888888880000000004400440044004400aa00aa000000015555010155550102aaaaaaaaa802a805555444455554444
  | 0, 8 => 0xa0a0a0a0a000a001555555554141414282828282828000000500050005000500a0a00000a0a00010001000100010002aa22aa22aa22aa20055005555555555
  | 0, 9 => 0x2aaaaa802aaaaa805500550044004400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x140ca894041409741458a944260828142408281406088814061409041e0828e4041470d4060828141808281406145814140c4884060838640414084406080804
  | 4, 0, 1 => 0x68028140614f8141454a1e406140944060829d4061409c4060829b43408a81404140994061ca94406082984
  | 5, 0, 0 => 0x14481151ca281951c9545151c50ca8a04384195140c10502a0d2151c8d45032a38828a045408451408aa232a281a02a054503427c728a18547105144c1051ca289020a3945032a7c0a8a060888e5
  | 5, 0, 1 => 0x140d6151ca28a9f1c6541822a140a8a0608a815140d5951ca281952889452a0454728a04a4a8e5144ca8e20a281824421450c04540a8a06a0a945000c10502808a8e328d45272a7c728a0608aa65
  | 5, 0, 2 => 0x1408a8e60a2819f1c21451304540a8a04147195140ca9f44a281af1c2141951c511a83043842351480a8e32a281950241450f045472ae0608a8151408a8e1aa0c115448d45031c50428a065472d5
  | 5, 0, 3 => 0x1408a8e6aa281821cd145021c10428a06cca8e5060990e46a281820a8945022a04ba832a7c7235140d00e10a28115088945034854728a4e08a8e514681151ca28b022a3958830414728a0680aa25
  | 5, 0, 4 => 0x140db951ca281951c7145032a39da8a7408a8e5140c11530a0c1051c8d45151c40cab90680a8e514e019528a286022a8941151c111a8a18dca8e5140c1156ca281851c5141a02a391a8a2a382145
  | 5, 0, 5 => 0x140d0051ca281be2a3945030455ea8a4054704506083951ca281951c5145032a88828c04547235140c10e10a281853e3945032a39e28a2a7c7045140c1280ca281822a89450c2a38a28a18087085
  | 5, 0, 6 => 0x140ca9f1ca281951d09450c4054728a26087085065471046a281af2a3945130455128a041470451430a9f1ca281c12a5145022a04ca8a06547405140c10e00a281bf2a3941822a391a8a06384105
  | 5, 0, 7 => 0x140ca8128a28182022141820a380a8a0608a9d52608a8e46a0c1154c8d450c0414728a0680a8e5140d61544a28185163945032a04e28a06547445140c1321ca289951c5145030454da8a04384435
  | 5, 0, 8 => 0x28b022a89450c0454728a0720a8e51e08a8e46a289a02a3945032a2c728a061471051408a8e3ca281828e3963030414728304540a35145470420a289953e3945030514728a060828e5
  | 6, 0, 0 => 0x281151c65588a0608a8e6140c1151c4185034208a8e6140c1151c89800a0608a815140c1282a39800a2608a8e5140c1151c1985030480a8e600281951c41450c0608a8e6140c1153e39800a0608a8e58c281822a39970a0608a8e6
  | 6, 0, 1 => 0x140c1151c5185030454701600281820a39400a0454704500281a02a3945490608a8e600281953e3945038208a8e6140c1151c2180030454723572281822a39800a0654714500281821c2145030454723600281822a8945380608a8e6
  | 6, 0, 2 => 0x286022a394503045428e6
  | 7, 0, 0 => 0xa0608a8e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb7300294844a52002c8440fa13839f898b730016b7ff
  | 0, 1 => 0xfa13fedcc4d05ec03fccf6a52003fff00b730256b709
  | 0, 2 => 0xb21003eb7f2a523da9c808fa1003fcce0a5211060767
  | 0, 3 => 0xa522401480db731129c80048cffffcc0005ec7edcc40
  | 0, 4 => 0xff33c2dccff5addbf9f8ff0003fd233b2e7e3fb9f800
  | 0, 5 => 0xfffe67fff4d58dfdfbfbbae72223fccf6b733dadccff
  | 0, 6 => 0xe72242dcc08b731116b700e7e202948ffffff8003309
  | 0, 7 => 0xa722639f89048cc0040445181c03fcce4fffe63fcced
  | 0, 8 => 0xa52243ffff6a52380000665a100294800f7f374607ff
  | 0, 9 => 0xfff3e39f808
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffcc0844fcabd8c0040f803831f0983375340d509
  | 0, 1 => 0xf80380cdd4d07fc7ff2af6c48243fffff0354240d509
  | 0, 2 => 0x300103f22f2fcabd80d008f80383f2af6fcabd8e0f67
  | 0, 3 => 0xc482400dd0d3375340d008cc8acbf2af607fc7ccdd4d
  | 0, 4 => 0xfc83c0cdd4d3b7dbf1f098000003322b2ffebfb1f098
  | 0, 5 => 0xc7d667ffffffcbfdf3f2bac34223f2af6fcabdbfffff
  | 0, 6 => 0xc48240cdd4d3021100d509c7c263f2af6fffffc0d509
  | 0, 7 => 0xc7c2631f098cc8ac8c0d45383d9fe08e4ffffffedded
  | 0, 8 => 0xfcabdbffffffcabd8e0a6600000000000f7f774e0f67
  | 0, 9 => 0xffc3e31f098
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 74 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 74 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 74 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 74 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 18
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc854a28f4275665e276f2b0e12e7098ca011d10c492eaf1b26930b2a540dc1985d3f3cd7c4ebb704bb708f8418f48d32f0cd1ad2e36920a2c14d1472495b66f0c99170a045a4696
  | 6, 0 => 0xfd6d7d12e96adfeaa21300478159b5294a759e84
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
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 143 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 143 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 34 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 34 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 36), (5, 21), (5, 37), (6, 38), (7, 23), (7, 39), (10, 42), (11, 43), (12, 44), (13, 29), (13, 45), (17, 21), (19, 23), (20, 21), (20, 52), (22, 23), (22, 54), (31, 23), (25, 29), (28, 29), (28, 60), (31, 29), (32, 34), (32, 36), (33, 35), (33, 37), (50, 34), (51, 35), (46, 38), (47, 39), (40, 42), (40, 44), (41, 43), (41, 45), (46, 42), (58, 42), (47, 43), (59, 43), (46, 44), (47, 45), (48, 52), (49, 53), (50, 54), (51, 55), (62, 54), (63, 55), (56, 60), (57, 61), (62, 60), (63, 61)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 7, 7, 10, 11, 12, 13, 13, 17, 19, 20, 20, 22, 22, 31, 25, 28, 28, 31, 32, 32, 33, 33, 50, 51, 46, 47, 40, 40, 41, 41, 46, 58, 47, 59, 46, 47, 48, 49, 50, 51, 62, 63, 56, 57, 62, 63]
def r2sG : List Nat := [34, 35, 36, 21, 37, 38, 23, 39, 42, 43, 44, 29, 45, 21, 23, 21, 52, 23, 54, 23, 29, 29, 60, 29, 34, 36, 35, 37, 34, 35, 38, 39, 42, 44, 43, 45, 42, 42, 43, 43, 44, 45, 52, 53, 54, 55, 54, 55, 60, 61, 60, 61]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [69540874691106]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 13
  | 5 => 321
  | 6 => 783
  | 7 => 442
  | 8 => 33
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xddc43039dcbc8102b9a571aaa0e83d718782fd52486e680f3034b4bb25ba0c1d20955aa01cd8c57c0b9275470769b88d06620956
  | 5, 0 => 0x2e2cb8672dd909892dc47d902d5bfb302cd15a522cb113892ba4300528152c932633120b25c2a1a7252b62d42515a6e9237852232270a2ec202215df1f34188b1e8875261d9920ab1d80c5ef1cc83b581c68afd71c4b05bb1b43568419a47c0d1974f84c19587f5c17c6e7da16f1f3ff16e2ff441684f09216720d4415ea44c8157d415b157226dc15073d8d14b909b213b15a7b127a05ca11725693109ae0ee107644740fe384280f9331b70f6e953d0e6e88b00e406ac80d70654f0d38bb910d213aee0ca3b5de0a626fe80a2332c2091b838b083c2f8007dfff94078a0de80720508c07103e690667a66e053e3604043686cd030b8b3502e354b5007b553d
  | 5, 1 => 0x64a1f9cc63d4ae85639a4a95625e10a75fed757d5f0b960b5e9dd02d5ddf01dc5d9ae1c85cb1f9d65b88a5805a142d1759318902590c7de05829d9cb55e000fb55a71722555165695459059f5449b63253cd9ef553a5d60b53335cd151e5f5ac511b212050ab497c4cf898464bf899804bf0e90f4b7811394b1e3fe94b1d69fc4ac9bb1e49b658cb49ae801a4862ed3f480e84424706d50b46ca985f465682bf464c0a7c457a83134374b35d4336d55d41a72ca641a2cdf4409b1ebd3e52fe2b3c8b823e3c65c7673be9743b3bc147273b83d3073b7926bb377d550c377c4b0135d7d112343be8ae33ba97e73375a22732b2e8b0301d96122f6349d22e5b9a9b
  | 5, 2 => 0x903d5b908ffa79458fbfdebf8f4dedbf8f4176b68ef2ca0e8ee68c3c8daac7d98d5a1ee28c526fab8bc8ad518b6ece178ac0fe1a8abab4bd89de5061878e01b9868a916385970d36843a131f83c3fa2683b2456f822b4fff81183bb180ff969b80325cac7f6341887e632f467d9388a27d5b800f7d2de4357c49c1a17c2634fe7a8dbbfe791b11f4781362bd77d770c776cfc1907628127576223a9775b35efb735be11f72e14537728a376a721738db720ffd2771d996006fa0552f6db5c30b6d7cd1ef6cf92d3e6c7522b86c11f1276b0a41f06ae600106a83882a69de50d9697bd8f36910f7ba683ffde966cd51856688d0c365a7d48564f5a8aa64dc5dbc
  | 5, 3 => 0xc162a2fac1185b03c0402112bf98a9e2becd1b04be90faabbe8c39b1be77d6cbbddd94a7bd5ad3d5bc53249ebaad4f88ba346190b9d087a7b8f2d9e0b7eb2aa9b7210718b61957e1b5fcbdceb5e4a9c6b4dcfa8fb46090a1b422ce19b396baeab31b1ee2b1ac8548b18e34c6b1357f7db0ef554cafe7a615aeae4786ae61f0deac31d569ab49445dab23472daa9b796eaa8e3d2caa7f7c1ba9ca0c3da9868df5a8e61e5da8b95ee6a2ff1743a1f472a2a0a6f5219f9f45ea9ef854919e00a7aa9db8c5159b1945959ac92ff799484bf598655933976d7d4d975b4b5f974316829717169e96c64cfa94e7a19994c0b265948480a3941ddb899255ed50908e68e0
  | 5, 4 => 0xfc451cbffbfb53f7fbd15cfefb8c7e36fb7ca330fb3d6d88faf3a4c0fac9adc7fa84cefffa74f3f9f79a59def6c19fbdf694c540f58d1609f4b95fe9f3f39857f39bedbcf2d74561f2a8d165f2943e85f238398fef81c8d4e8572509e4914c27e336b311e22d262ae1a95f71e134fd19dfc744e9debf95b2de2625e9dbc7d113dba1d2a6da7ab51bda63f196d9e5b68bd97305e4d8de0754d88c9d87d82f7f7dd7c8fb13d7a5986dd727d046d6e82926d5dc59bbd1170f51ce24fca1cd1d4d6accc90ee3ccb9463ecc773cb0cba4dd75cae76a76ca952228c9dfbb3fc98d72f1c8436e43c8373744c73bbf0cc5fb0c9cc473b81cc45e3b2bc3568bf4c26a5231
  | 5, 5 => 0xfcacb1e4
  | 6, 0 => 0x1789bd0c1783d36c17744cf81746a36f16b942b415dbc2a715c3fd651536cb61146dd67813e6aabe13a7d65e12f1e78d12dc1a0212b7be21127484dd122abc151200c51c11bbe65411ac0b4e1149d8ca10fdcf4610adf8ef0fe26f070f8177000f47b66e0ee9c9e20d1f77070cc42d5e0c991db30c5be1980bf0773e0bcd61570b8dbacc0b7802c10b1419d90acc6a910a70538a0a0e5cb609cb55da090ca4c60906ad7f08a115d808683527086275190773d6a1071ebcc6070b6e2706b6b959064d359d0630c5f6061ec7a905576fdd054819710506ace10496165b0434951c038afb13033407fe030b8b350207ae470181d8bf010483300091daa40010041b
  | 6, 1 => 0x2b8ad2742b652f912ae871d02ae868082a4600842a0c77e829c07ba3294cfc67292d130828f8263928a96de827bf8f032791efa126f7b5b526ca490c26aab89b26a5ac922608ac4426057a5825eb7b9e25a5a00525999f732591c76d24a77ca4246fd2e623a8da9422e4e37422d3c4e022cb4d0d22b577c8229e4def21d6d2582199873d2191fc752142aef320a75a51208c122a208a4d3e20529ae01fa853fa1f511eb71f4a28031f1711b31ea0a4c31d6c22311ceeaed11cb356241c970e8c1c0018a91b6d9e221b59c8011b1813861af56c2119c8391c19af0e9619ab6e3419148df818d09d3218a3befd183d5a6b17c46af217c0f1eb17c0b7c217951258
  | 6, 2 => 0x3c5995c43c394efb3bae892e3b97b0ca3b768e893b43052f3a5020863a4ffc3c3a3b55f83a38fc6b3a0064ae39df606639d4ef2839cae74639a7ba41395f96ae3936b2b9389505f63888a82038650d42380a5a4737ba245537128ea336d9930836b2751e366e59d63641940935ab712835389f973500b48434fa509a34b7dd44347c4ac43467d5de33f5c3e6338dc01b32998b1f327a6dd931fe05c631e578e53176bc31310d147d310afcac309887f330918162305bb512305063bd30278ee22fd3e42b2f6a8dbe2f0f0a0f2ec4dfd82e9abc662e3e0f752e2d1f6d2e1a16992da924992d215c1d2cb458b02cb113892c7646a22c6cdec82c03ea872bf0eb49
  | 6, 3 => 0x51a88ed9517cc74f50ed8e3f4fb41f8c4f8a3cb44f780cbc4f4a6fee4e91b96f4e2f66ed4dc728b74db9c2c54d4c66a74cf01bbb4ce730054ce69ba94c44b1644bc4983a4b73b6ca4b3060ba4b1c67744a993d914a70c6a14a3702a149ea000549aef55f49a50a45499b524548b02b11482de420482ca65547e59a59476d8aaf47610a6f4663230645f7656045eb319d45d63c9845b3e4064592b1f04592286c44e3171544ac34cf449312854421a80f440871a743b89a5d42ed00d242db475a4197cdb140d19f57401a8ac93ff141983fc476753fa021c53f6a061b3ec6111f3e12c7723e0f27103da049b23d6144fb3d4cb9023d0777d93cf9b8fc3c627a29
  | 6, 4 => 0x68155dca67ed7c8967c38590676ecbc26724a55566dab19a6539ae466416efc763e1411163dad59c63d4ae856328006462d8cb5d62af288e628562b16261cfa96218be6a61ded86661d2dd3a61c5104061a039b760f9233c60e01a60602b50d25fdde8385fae7b465f54b1dc5f4a5e6d5f16df6a5ecd75065e3dec605e01afb45df3516a5dc250ec5d915def5cfa007d5cea777a5c9fad705c37300c5bbb23a85b45a6f85b1d545e5ad8fd485a520a1359e1e4e459a41b7b599cb52358ebe6a858a4fd8f58814a3c5867401e57d2361256d5872e56be1f1255eb47d255c348e9553bc600547ca7b2544fcdfd544b60a453b79f145320648552baea5c52847686
  | 6, 5 => 0x7e7658d47e6c2e5c7e6b005c7dffcae67dd43bfd7dbfe8187d75a7907d384bf87d19276c7c5a51ca7bdfce387b9a2c997b0bc5da7af261497ad161ea7a927d627a32935a7a2baed679af7627799527fc797f9a0b78101b4377e909c2779a8f9a76f1123b76d25c78761cdd9b76155b5475f2a47875300ff774b13bf6747f652874391d8f73615797733e19d2730cacef723f7ecc71bba27f715349d870f0ce1a70ed466970439535703bd3726f60f1206f45fdfc6efc35346ef5db166ed23e3b6e7d846d6e280cab6db5c30b6d9722a26d70ac7d6c39e43b6b80cd876b0bb80b69aa60c369627b6268f8286568cddbc8689eda7668523875683745516821124f
  | 6, 6 => 0x9180cfe5917016bd9167487390facad78fe017a68fc23b448f93f4a68f6a7ab58f4be6f88f4a7a128f468a9e8eeea8918ebfedf28ebe04488e06d8e58db83ebb8d7584e38ce6acb38ccae75c8c577a938c51a2b58c36af918c1152138bece6c98bc2efd08b6e36028b09a2dc8ac8737d8a7a9db88a58178c89f2d53c89ec122c89ea48e98947147c8910ad5588fcfe5588c0db50885bd500883d2e4d87b9eaef87b92c1987846d8786422e6185cfbd4d85bc2eb1857ae7078577a5ad83ac3a0d836fb0fb835d891082e41c91827719248241594581414c058115682e80b2f04880ab324480a2987a801b2c617fe89ad67f9e142e7f77153e7f3bfced7edbeb34
  | 6, 7 => 0xa26b989ca1f8156fa1de28c2a1c17aaaa19e3635a14374d4a11d0016a0b9cb73a06fa8c1a03bc59d9facc0799f9fff0e9f67cab99ed629319ea6c2f29e9ffbbc9e6c38869e626cf09e31fd9a9e2dbe589e1316ff9dc1a8b89cd00f1e9cce248b9c029e899bd4dce69bc675549b61e6769b5bb1f19b0322549af07c7b9ae95cc49ae116e29aa8ebcf9a5a373f9a42f02f9a201cbc9a14c59499d967ab99cb321b992c9f8b990056b9989e750f989146639877340096e3c84d96d5b934967933609660dc7a95ce09fd9592a9a694d036ef94ca9ff7949297649432f5d99427501193c2f0c0935d4c53934c35989309a0c392f9ae4292c42ceb92b07e8692027a0e
  | 6, 8 => 0xb8852f28b878f4a0b8239183b80a3c48b711908ab6eea301b6d65d3fb6bbe3b0b5a0a8acb533f09fb4c8bb29b3ed0442b387e3c3b369e4f5b356b780b34bd9ffb23f27e3b200474cb1a7c4f6b148adb3b0f89815b0af902baf81c9c5aef32ba3aeb1faadaea494a2ae809003ae7a07f8ae6a5622adfd644fade4d713ad467ebcad40cc1bad206845ad0b25d9acb66c0bac3c988dac1eb8eeab94a992ab1709b7aa4d43a7a9a2bde6a91c78f8a89a1b07a87daad0a82bb8c1a77472e5a76b4f4da757f10ea70aed3fa6e386d1a6768364a658c104a629e163a60eee3fa5d53e21a5c52577a59b2e7ea54674b0a4aa9c84a406231da3c7f93da3898700a2753f31
  | 6, 9 => 0xcd4223a3cca274cdcc7d1510cc1cd420cc1411e4cb975c33cb1a2b04ca523637c8e39c9dc8cb6a51c8bf4a13c87dfcc0c86c96d2c85246a6c803b5f7c7e502ffc7c3bb1ac794af50c75cace6c7581aaac71ebd6ac6cc845bc6ba65efc614d73bc605eb6dc5ee501dc5c9a184c5b2b6b8c56ce538c51c6a56c51047c4c4f23cc7c4653601c3b3cea5c3ac2ab9c393d79fc34137aac29c6e62c2613d87c1c565cdc1438dfbc0bda54ac0ab680cc06dce45c01d35b2bfb9dd08bfa3b8d5bee8c704be82db32be4dee63bdea2c50bdca9c5bbccc3fbdbcaf6157bc9d720ebc90b0a3bc4e9659bc43d74abbf07120bb61a7a0bab6ad22b9d087a7b95247afb93845de
  | 6, 10 => 0xe2ba5319e2765d23e1abb9bde164f719e116d294e0c97ef4e0c48a46e0b0c46fe0733226e054a0c7e01f8348df6071d3df4942a5df17d411def4a904deb61762de72d661de3480bcddf16cd4dd846967dd580b4fdcc2a8eedc95ac6fdc28f74adb8dfd38dae7f096daa2a6b5da8da349da3fbdddda383ba1d9a8cf76d96efa81d94fbfb6d899ba4fd80fde76d80419b9d7cba9b5d7a2db09d7773867d7666c40d6d828a2d6c3fa7ed6838953d675b0bcd66f8930d668ef51d5c81200d583480ed4f151f6d3e6769dd38a3bf3d3063d3ed2dec766d1fe627ed1fbc02bd0ceeee5d094225ecffe74cdcfc73faecf2241fece415cd8cd9985e8cd56adafcd506f36
  | 6, 11 => 0xfa8a4cfffa751afcf9c8911ff9683c1ef919a8dff911121ef8d39dbaf88e5610f86c146ef84619ccf7751f32f7646537f760f6a9f6af865bf65e2a99f5f6ad07f5ece40cf5b8745ff4938c9ef378519af33a2cc7f307fddef2f32f8ef2b9d874f26422c5f1f05dbcf1557b6df14ab11af0aa1d39f0666687f02fb1eaf02ec572f02bbb01f0151ea9eedcafc2ee5ee79bee58d852ee27f9cdee1f407bee0895d9ee07c0e6edf4eddbedde2a89edae615beb9e1ad9eb5aa787eb556a1aeb412c1eeb191113ea77d118e9a59627e9200cc7e807bb1ee7fc7670e7f376b7e65553bee60111a6e542f83be50d3a86e502bd0de4f9626fe45464bfe4002638e3fb0dd6
  | 6, 12 => 0xfe9be3d6fe6faf54fdbc5e20fda96cb5fd93ab53fd6e64c1fd6000eefd03f230fc9291c7fc89bda6fc0383f9fba0428cfb7bd62efad792e2fa9321d7
  | 7, 0 => 0x26b60929257200952563fe1925029ba3241a19e7235a193a225227cd2232fccd21f40ce021a76adf218c77bb2142aef32118b7fa20c3fe2c1eb180c41c7f660e1c02e4e51b96e8611ae5543519e4b4771983ef5b196939d217c2485d17802805168319a414c25be7147be17a1444561114352eb413a260fd12cc21d112895f39122bc8a9108cbea2104829730f52f7e70f407a3c0ecd7e060e62c7b30de1f81f0db6ae630db3a33c0d7862cc0d359d660d31a8270d16e72c0b8bbf6b0a3f153309d69a71093db680088c92c20766c93f07540f0806d33f740626d89105a02dba0499b2c1046cf47e0460bdd00451cc9a02c7e1c601c0cf2f0122554d002f4827
  | 7, 1 => 0x45d1eda14541e848452bb7f644aae8624488eff64448f3cd4433319843cfd0224341449642a809fe429c46e64299a56e419260b740fd5c89409f8ab4408d44063ff9d5ab3fd89f2f3f11611b3e9aa6353e22f7d83cc117773cb817103c394efb3c05e1c63bcc4b8e3b8c25f93a9cdd1a3a2919be3a0064ae3889bf72386dc67537c1649337c160c63661bf2535db239335d7bc18352ef43834bd92e333ac49493387c5c431b30d7c31b188cf315f0dca313507a630c2219f30b17a1b30a94148308358cd304644a52fdad6522f6a8dbe2df05a092d6782ad2cf45da32cc710002c9d909e2bcffa712b5379482ad2a9b4292e66d928a5bcb426c74c0626c5dee7
  | 7, 2 => 0x6a75398c69da458569415288690b0d3968b3dea46874221a679e3ab867108e526640f86d655e0be16438425e63ff7f4763d8096f61e08fb761d2dd3a60c081b75fecffb25ed2ab605dd532095db7a25f5bff01595be34c245bcd8fcd5b8b47325a7232805a0f56b159bf3e135901f2e358bcfd2357f3a3ab563d6c9d563a3637560409b255fdc57d55bf66c7555e780a543e8f2e5390ad195320648552652dd551f33a3851e678cd51726d4d509cfade4fddd8694de98c734d2885244cae6cf64c9baf514c50a0f34c11abda4c1021324b8b4c2a4b36c4a04b0d465449d837ae49c137dd48bfad1f48a30f48479295b9470ecdb246f3f1d646e757da45db6409
  | 7, 3 => 0x97941ecf95546bd0952bd6ec950b53529504611494ffe11f94acc9529492ddb292c42ceb92a935379242763791c994b791594c23902d5b0c8fcae3268e6f71098d8425078cac4f718c6c5e0d8b9a7c8c8b1d15ca8ae474e18ac1d32889e954c887aae0e1878389bf868acfaf85db428985b3ccb1859d96c68547b55084013fe783b31a7d83199136824ebd7681c952838130b34b8128f3f380e178188077f719804dee4d7dd7bdf57db0481d7a98c06579fc07f6795af53878101b43780e4084773a3b4c768bc93175f2a478740bdf8c739f2b397278be20711403f87011161a6f7a8d556f36b6b86ef5db166ef35e706ee55b736d7b8cdc6bee9c076bbf6b7e
  | 7, 4 => 0xb836d9f6b7f96484b7f0e2c8b7794bf6b772dcf2b6e02c80b5e0fc76b52d978cb275c1e6b2554b98b19e29acb1914e94b1838f47b1107f00b0b62913af99e6ccadf473f8ad7136f2ad052152acd99b96ac719787ac584a90ac0f0adeaba7945fab7128a0ab5d1858aabb0592aa8c938ba9bb98f1a99d0106a9536d8da888922ba837e8f9a831e22ca7de7870a6bea662a6251257a5dd0329a4ef5610a4e7f955a4aa9c84a3ac4ce7a304b735a2753f31a240ba31a1232981a0c6aa12a04f388b9f57d0349ef0436e9e626cf09e60f45a9dd97e959cee05e09ce2885c9c26fc249c0a3ca09b8d905f9b0d654a9b0132a19ae5ef729a6daa2d9972845b97e41072
  | 7, 5 => 0xe1edd638e183f5d5e173acfee0c63e71e0aae709defad26fdec06ac0de53bb01de355179ddb2f137dd3b2710dd21c15adce9ce0ddc851221db9c4d56db2c04c2db27b5cbdac958abdabcacbbda5e734ed8dedc62d7c3a15ed6dad02ad5f72ec6d51a3e9fd35f5289d2c7c583d271ba71d24ac501d175aa0ed0e21cd5cff609b7cf352890cedaf033cd52d7cdcbd6d1cbcb78c448c9d81675c98e47ffc972257ac7abb727c629c73fc5ee501dc58557c3c5825014c54d108ec52293c1c3753fb4c3254894c3101f35c28c98a4c18ac36bc182a07dc088584ac060a091bfb0bb14be769f18bdf4d4f6bd15572dbc327097bb0f25eabae78f97ba427f45b9653685
  | 7, 6 => 0xffb3f673ff123350feb99d2afe7f2f72fdf4a2a0fd76da79fc781827fc4e4806fc3079c4fbadfa39fb32252bfab21684faa3a2ccf8d80eccf85d4df5f8037aa5f64eeb66f542c7dcf3caa704f3181916f2c5148df1dccc71f0ef3257f071128bf05ab396f02ec572ef7f27d4ef2e9b0feee8ad45ee9b0dd6edfb11d3edbd0848ed6973f8ece046c1ec4ae460eace13c6eac36ef1eaacf0ecea3d5493ea15debbe9a59627e9a376e3e9877a69e8f3ed30e891754ae7baf5ffe78c552be72b167be6fe5703e6a7cccfe604fcffe59e6d1ae50d18f3e4e004dee45de151e2afe6ece2a22ed1e2760958
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187958ff96af677cbd18262a89ff75d017f515a785beb46d9577144efaef63ef2c9303d084ce71957081117a485a0167ebc1d0b486ca20566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc0ccc0ccc0ccc0c0f0f0f0f0f0f0f0fffff0000aaaa0000f0f0f0f0f0f0f0f0ffff0000ffff0000fcfcfcfc00000000f0f0f0f0a0a0a0a0cc00cc00cc00cc00
  | 0, 1 => 0xf0f0f0f5f5f5f5fff00ff00ff00ff00f0f0f0f0f0f00000cccccccccccc0000fefe0000aaaa0000afaf0000afaf0000ffffffff00000000eeae0000eeae0000
  | 0, 2 => 0xf0f0f0f0f0a0f0a0ffffffffffff0000ff00ff00aa00aa00aaaaaaaaaaaaaaaa0f0f0f0ff0f0f0f0cccccccccccccccc0000ffff0000ffffcc0ccc0ccc4ccc4c
  | 0, 3 => 0xff000000ff000000ffffccccffffcccc00000000ffffffff33333333333333330000ffff5555ffffffffffffcccccccceeee0000aaaa0000cccccccc00000000
  | 0, 4 => 0xff00ff00ff00ff00ff00ff55ff55ffff00ff00ff55ff550000ffff0000aaaafc00fc00fc00fc00cccc3333cccc3333c3c3c3c3c3c3c3c3ffffff00ffffff00
  | 0, 5 => 0xf000f000a000a00033ff33ff22aa22aaeeaeeeaeeeaeeeaeffff0000fafa0000ffffffffeeaa0000eeaaeeaaeeaaeeaaff0fff0fff0fff0f33ff33ff33ff33ff
  | 0, 6 => 0xcccccccc88888888f000f000f000f000ff00f000ff00f000ff0000ffff0000ffffffffffaaaaaaaafcfc0000ecec000003030303ffffffffff00ff00f000f000
  | 0, 7 => 0x33333333cccccccccc33cc33cc33cc33ff00f000fa00f000f0f0f0f0e0a0e0a0000000000000fffffcfcfcfcf0f0f0f0f0f0f0f000000000fffff0f0fffff0f0
  | 0, 8 => 0x3333333377777777cc0ccc0ccc00cc00f0f0f0f00f0f0f0fafafafafafafafaf5050ffff5050ffffffff0000ffffffffee00ee00aa00aa00ccccccccc0c0c0c0
  | 0, 9 => 0xffffccccaaaa8888cccc0000cccc000033f333f333f333f3f0f0f0f0e0e0e0e03333333322222222ffff0000ffaa0000afaf0000aaaa0000c000c000c000c000
  | 0, 10 => 0xffff0303ffff0303ffffffffff0000000f0f0f0f0a0a0a0ac0c0c0c080808080ff00ff00ff00aa00eeee0000eeaa0000cccccccccc00cc00fcfcfcfcecececec
  | 0, 11 => 0xff00ff00fa00fa00f0f0f0f0f5f5f5f5fcfcfcfca8a8a8a8aeae0000aeae0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0ffff0000ffff5555fffff0f0aaaa0000
  | 0, 12 => 0xfff0fff0fff0fff0ffff3333ffff0000ffff0000000000000000fcfc0000fcfcfff0fff0aaa0aaa0ff0fff0fff5fff5fccccccccddddddddff33ff33ff33ff33
  | 0, 13 => 0xfffff0f0aaaaa0a0f0f00000f0f000000000ffff00000000fffffcfc00000000ffff00000000fffffffff0f0ffffa0a0f0f00000a0a00000ccccccccc8c8c8c8
  | 0, 14 => 0xcc00cc00cc00ccfff0fff0ffa0ffa0ff00f000ff00a000fcfcfcfcfcfcfcfcc000c00080008000ffffffffcccc0000cc00cc0ccc00cc0cfffffffff0f0f0f0
  | 0, 15 => 0xffff0000eeee0000fefefefeaaaaaaaaf0f0f0f0f0f0a0a0fc00fc00ec00ec00f00ff00ff00ff00ffffcfffc00000000cc00cc0088008800f0f00f0ff0f00f0f
  | 1, 0 => 0xffffff00aaaaaa0000f000f000a000a0ff00ff0000ff00ffff00ff00ff000000ffffffffafaf0000ffccffccffccffcccccccccccc88cc88fffffffff0f00000
  | 1, 1 => 0xffffffffff00ff00ff00ff0000000000cf0fcf0fcf0fcf0f0c0c0c0c0c0c0c0cffff0000eeaa00003c3c3c3c3c3c3c3cffff0000f0f00000ff00cc00ff00cc00
  | 1, 2 => 0xcc00cc00dd55dd55ff00ff00ee00ee00ffff0000afaf00000fff0fff5fff5fffcccccccc33333333ffffcccceeeecccc00ff00ff00aa00aaff00cc00ee00cc00
  | 1, 3 => 0xf0f0f0f0f0f0000a0a0f0f0a0a0f0f0fcfcfcfccccccccceeeeeeeeaaaaaaaa0fff0fff0fff0fff00f000f000f000f0cccccccccccc8888ff00ff00cc00cc00
  | 1, 4 => 0xffffaaaaaaaaaaaafffff0f0fafaf0f0ffff0f0fffff0f0f0f0f00000f0f0000f0f0f0f0f0f0ffffcc00cc00ff00ff00fffff0f0ffff0000f030f030f030f030
  | 1, 5 => 0x1155115511551155ffeeffeeaaaaaaaaaaaaaaaaafafafaf0000000055555555ff00ff00ffffffff00000000ff00ff0000ff00ff00f000f0aaaaafafaaaaafaf
  | 1, 6 => 0xff00ff00ff00ffff30f030f030f030f0eaeaeaeaaaaaaaaaffffccccffff0000f0f0f0f0c0c0c0c0cfcfcfcfcfcfcfcfaaaaffffaaaaffff3333333333330000
  | 1, 7 => 0x33333333303030303f3f3f3f3f3f3f3fff0cff0cff0cff0cff33ff00ff33ff0033333333330033000000cccc0000ccccafafafafaaaaaaaaffffffffeeaaeeaa
  | 1, 8 => 0xff0fff0fff00ff00afaaafaaafaaafaa00c000c000c000c0fa00fa00aa00aa00fafafafaaaaaaaaaffffffaaaaaaaaaaff00ff0fff00ff0ff0f0f0f0f0f0f000
  | 1, 9 => 0xffccffccff00ff00ffffffffeeeeeeeebbbbbbbbaaaaaaaaf333f333f333f333ccccccccffffffffaaaaeeeeaaaaeeeef3f3f3f3f3f3f3f3333333333333ffff
  | 1, 10 => 0xffffcccc00000000cccccccccc000000ffffffffffffaaaa0f000f000f000f00ababababababababfcfcccccfcfcccccff33ff33ff00ff000ccc0ccc0ccc0ccc
  | 1, 11 => 0xccccccccccccc0c0ffffffffafafafaf333333333f3f3f3ffffffafaaaaaaaaaaaffaaffaaaaaaaa0505050555555555cc00cc00c000c000ff03ff03ff03ff03
  | 1, 12 => 0xcf00cf00cf00cf00ff30ff30ff30ff3003030303030303030000333300003333ffffffff03030303aeaeaeaeaeaeaeaeccccccccccffccffffffffffcc00cc00
  | 1, 13 => 0xf0f0f0f00000f0f0000ffff0f0f0f0f0f0fffff00ff00ff00ff0000ff3fff3fff3fff3fe0e0e0e0a0a0a0a00000000000ff00ff000000ff000000ff
  | 1, 14 => 0xaaaaaaaaaaaaffffeeeeeeeeeeaaeeaaffffffffc0c0c0c0ccfcccfcccfcccfcffffffff0f0f0000fffff0f000000000ff00ff33ff00ff33eeaa0000eeaa0000
  | 1, 15 => 0xffffeeeeaaaaaaaaf0a0f0a0a0a0a0a0ffff3333ffff33333333000033330000aaafaaafaaafaaaf00000000fcfcfcfcffffffffffaaffaa0055005555555555
  | 2, 0 => 0xaaaaffffaaaaaaaaaaaaaaffaaaaaaffe0a0e0a0e0a0e0a0cccc0000ffff0000000f000f000f000f00000f0f00000f0fccccccccc000c0000000000050505050
  | 2, 1 => 0x3333333300000000f0f0f0f0ffffffff00000000f0f0f0f0ffaaffaaaaaaaaaaccffccccccffccccccccccccccccffffffccffcc00000000fffcfffcfffcfffc
  | 2, 2 => 0xcccccccccfcfcfcfffffff00ffaaff00aaaafafaaaaafafa00000000ffff00003300330033003300ff00ff00ff33ff3300000000ccccccccccccccccccc0ccc0
  | 2, 3 => 0xff00cc00ff00cc00ff00f000ff00f0aaaaffaaaaaaffaaffffc0c0ffff0000afafaaaaafafaaaafffffcfcfffffcfcffff0000ffff0f0f0f0f0f0fffffffff
  | 2, 4 => 0x33333333ffffffff0033003300330033ffffffccffffffcc00fc00fc00fc00fc3333333333ff33ffff0fff00ff0fff00f000f000f00000000000ffff0000f0f0
  | 2, 5 => 0xffffccccccccccccfffafffaaaaaaaaaccccccccc0c00000fffffffffafafafacc00cc00cc00000000ff00ff00cc00cc3030303030303030ff00ff00ff0fff0f
  | 2, 6 => 0x333333331111111155555555ffffffff33333333aaaabbbbaaaabbbbcccccccccccccc00f0f0f0f0f0f0c0c0f000f000ff00ff00ff00f000ff000000
  | 2, 7 => 0xfffffffff000f000fffff0f0f0f0f0f0cccccc00cccccc00fffff000fffff000cfcfcccccfcfccccffffffff0f0f0f0f0f0f0f0f00000000f300f300f300f300
  | 2, 8 => 0xfcf0fcf0fcf0fcf0ffccffccccccccccffccff00ffccff0000ff00ff00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffff00ff00ff00f0c0f0c0f0c0f0c0
  | 2, 9 => 0xff000000ff00fff0fff0f0f0f0f0ffffff0000000000fff0ff00fff0ff00f0f0f000f0f0f000fcccfcccfcccfcccffffffffffffff00ccc0ccc0ccc0ccc0
  | 2, 10 => 0xfffffff0fffffff0fffffffffcfcfcfc0000f0f00000f0f0ffffff00ffff0000f0f0f0f0f000f000fffffffffff0fff0fff0fff0ff00ff00ffffffffffffcccc
  | 2, 11 => 0xffc0ffc0ffc0ffc000ff000000ff0000f0f0c0c0f0f0c0c0c0c0c0c000000000ffffffffffccffccffccccccffccccccccccc0c0ccccc0c0fffffffffffff0f0
  | 2, 12 => 0xfcfcf0f0fcfcf0f0fff0fff000000000fff0f0f0fff0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4814080740480c020740480c0210404810100740481c14064048140e0640480c200f4028381a0c40580808004048100e0a4048200e06402808080040180802004
  | 5, 0, 0 => 0x483808220a2824060e10851412200f80424a090f0140800504878060100282408190c00141c04090283aa0901838380f50485408120da8681c040c861412050705c24a1602854081250b00c2a010928240604038514060e0905026a09070481e115
  | 5, 0, 1 => 0x1838021c0ea8ac06040900140602020a800a09028a4081250480c52010928240a04090a1412030084850a090281024265048144a0409282408120509d41203008484ca0901894021250700424110ea8240a23020494120e0084848a090188c02125
  | 5, 0, 2 => 0x4814081c13a8cc06020200141203008704ea09070c80212501810001418a8240a3002049412031800424a09028045e1250480c0812172824062d03819412030a85c24a050700808125048b01c010928141c040e075412010909c22a030700802125
  | 5, 0, 3 => 0x483808190e28240a04000714063a1c80028a161c038021250480c02000e280c040400051412011b04822a09070106e1b50b0141c041ba82402120004542c03070046ea09020d8240a5048146a04092824063500849412340204828a0902048000a5
  | 5, 0, 4 => 0x48141c04202824081920849466030703418a0907028380650480c1c012028240a120309d4060e020507ea09018107c145048147a04092824063c0900141205020d838a05070480c1d50480c02360e283816020204940a0e0204876a0307004243b5
  | 5, 0, 5 => 0x4814240003282408070a045412050703424a030101090145048141c0423a824060e0091d412050700438a09018481e2750480c8c1403280c1c450905142c050703424a090181c880650483824430329080a0e02049484030700424a03070481e1d5
  | 5, 0, 6 => 0x480c240007a814081213875412032800400a03008484e1d5048a408120528249e0e0213941203020509aa09028389812504854021208a8240a3609019412050701096a09018045e3750480c1c0125a824940e008494120e091240ca090706424065
  | 5, 0, 7 => 0x281024000ea82406011784940601090003aa560183802125048141c122aa80c04040a0a1466090181c0ca0925054081250b00c022f092824060e28151412031b0481ea090294c08125048142a040e2824065300849412030a80438a0907010a4515
  | 5, 0, 8 => 0x48141c0428a82408190909d4120307004a2a0902810300050480c02180028680a0e0206140a041b0483aa1a0183802185018046c120ea838045b2d051412590700424a092c038081250b0380212272824ae040005141c040c8483aa09028105e125
  | 5, 0, 9 => 0x4848140613a8240a0e02031412030700418a090297c081250480cbe010928240a0e2f049412050a8480ca0901838ba5a501010001408a8580a0e0203141c12050183aa0907048b806504838023708a858060e0083141205070481ea090181c28065
  | 5, 0, 10 => 0xb1941c010928240a010909d41203071306ea0902000286450b038021208a82408360c84941203318d824a0901854240f50480cc4010928240a29090194120507010c2a0507004241d50480c1c0130a8240a6002049412040c84800a090198002125
  | 5, 0, 11 => 0x1838021236a8142a040907541236090280ca6c01810001453583808120a280c2a01090754126a071a424a0907010381b5048141c04342824060e009a142c050701038a090299c6c1250b00c1c010e2824cc040005141212000280ca030201c281d5
  | 5, 0, 12 => 0x480cea010928240a0e3a16941205008d824a0901804247350480c1c3c0929c8060e0084940602000500ca0901810e2145048141c370328243c0e00939412050084800a090189408615328381a0c0a29c00a0e1c8494045b0200028a0937838dc125
  | 5, 0, 13 => 0x48141c7d092824067c00849412033d84828a09070480c1b50481408373ca824022f090454067a0200028a09018046e79504838b6010928580a0e090194120e3c04828a09018386e0f50481408123ba8240601091dd412032e81000a09019d85e125
  | 5, 0, 14 => 0xb01508040928580684008495060e090280ca0902a08080050480d04010028240e1403045412050701102a1601838240f50480c1c0140aa00060e0084941203008bc38a093f838021250283808370ea80c1c011b87541203020b40ea033f00808005
  | 5, 0, 15 => 0x480c02123caa0c060e09019412050a80424a0902a20081254483872400a2824068800849412870f81024a0914848140650480c284d0328240a8402049412034200424a09018042486501a1408120a2824060e0903d41205020dc4ea09018046e275
  | 5, 1, 0 => 0x4a241c01092858de0e02049412040909c36a09458102400504814c0040e28580a040909d412033000438a160180424275048140837002824060e0a22941203008dc00a092780c0800507010241b0ea8240a7402001412033a00400a090281024795
  | 5, 1, 1 => 0x480c08460a28240a040924541203178481ea1602810240050480c021248a858060109001412030201c88a8f02a38081250481520040928241c010e04551e034700424a0e00848226d50480d1a144628241c040507141205020d86ea09018046c375
  | 5, 1, 2 => 0x48142a041ba8580a0e0084941295070480ca0901854023750181c28060ea82406010925140601178483aa093f838083750b1a81c0109280c1c0449851412041b04836a0902838023750b014083609285806011b049412920281000a0902048001b5
  | 5, 1, 3 => 0x481408124da8240a0409269412050204890a09028380899504815300409282406010926d412030084934a0901804244850480c1c014ca82406980084941203020492ea0901988240f5048152c040928240696008494120e0084836a330480c08075
  | 5, 1, 4 => 0x90283838065
  | 6, 0, 0 => 0x480c1c01348498060211810241460480c1ca309051812033a010901460181024a20a07581203070042454604a8408120a09d90003070e4241460480c083620051812030228024146000240604038514120307048289f60480c1c0409279812034e810001460480c089c0909d8e00e1c84828116
  | 6, 0, 1 => 0x480c08120a2a58000902854081250480c1c04092a18120306848001460002406150084942c330283808126198240615020dd8120307030280660b0cc060e00849812a701838081c619824700e3704981203022342414604a980a0e020498e003070e4281c604838e85a0a045812a50704828a46
  | 6, 0, 2 => 0x1982406040912186609018380899619824069802049812030701024af60480d5c0e0204981203068d8241460480c089c090018120314810244460480c1c04092b581203070106eac60480cc0120a0198660901a58081260481024143b845806ab0204828aa6198241c040906d86609070480c116
  | 6, 0, 3 => 0x183808b30c05182c6507048280660480d0804060518060e02144281d60480c1c0109019806040c000281d60480c08364e0498120302838240660480c1cb20a231812a102048001460480c08140e1dd8060e02049621d619824060e0e019812030701028b061982406040926d8660901810249a6
  | 6, 0, 4 => 0x480ce8040a0a182c3301854081260480c1c125c8199700901838081260480c08125889d812a1020d8241460480d6e04090518121e02838081260480c24070a019812030204828b6604878060e0084981203070116a1260483808190906181205070102406604878060415001812b4070109c146
  | 6, 0, 5 => 0x19824401f020498120507010241d60480c08120a269812030701028bb60b00c1c04092b18120307004241d6198243c03020018120507010245a604a241c39090518120302144282760480c1c01178498120307004245a60480c08000a2e98120e2d810281c60d00c08180a09d86609018382e126
  | 6, 0, 6 => 0x1982406250204981203073002414604838e85b2d05182c65420102414619838081208875812030701028bf604a9c060e090198660907010242461982406230204981203071d028be601838080c0a0758120e022c4381160480d7a0409051812035e010281c60480c1c040903d812820200028116
  | 6, 0, 7 => 0x4a2008120a045800090183802375198240629020498120302030282760480c0812002c582c030730c0812604b08060e02049812840204828116018a4241403075812030701c28066198240604090a18121e07138280660480d8204090518066002048281d61982406040909991e0347010a2146
  | 6, 0, 8 => 0x198240601178498121e0181000146018141c0409075812030204828c560480c0851000518060e091100c1d60480c523609051866091603808126198240812138458660307008081261980c1c040e0758000301010001450480d86c4020498000902838083750d00c0818000518060e0204828316
  | 6, 0, 9 => 0x480c08362885181204150480011604838081222029812030701028c860480d10040a07186609018c00812604a1c060e0204983403020d8301460480d8e120a01981203070e8b41460480c1c126301981203090500c776018380801090758120342010281c6049d008000a04581203020d824b16
  | 6, 0, 10 => 0x49bc060e020498120302004242760480d9804090518121e440109c1460181196000a0758340902838081260480c0a040909d8126002050381160d024060e00849812030701024ca60480c24440309d812a1071b8241460199c6c120a0758120364810001460480d1c0428851866090181038276
  | 6, 0, 11 => 0x480c1c01090718060e01010241460480c08000a2318120368810281c60480c082a0007199c0902838081260480c08120a34181203678100014667024060e008498120302030001460480c5204090518120e2d848280660480c600420051812030701024cd61982406350204982c650204828276
  | 6, 0, 12 => 0xf038084e0a0758128907010281c60480c0836060518000907010241b50483824b103045812031484828d465380c1c0409075812a10730c081260480c1c040934d8001602838081250480da404000518120507010241c6018387439090518001601838021251982408120004582c330183808376
  | 6, 0, 13 => 0xd00d30040c0518120302810240060480c1c046b0518e0031c848282760480d04000a0199aa0902838081261980c1c04090ed81203090008806601838e85a0a0759aa0901838021260b0cc700e0204991e8e0204828116198240604000718060e4e81030146382241c390905186609020d824116
  | 6, 0, 14 => 0x49641c04092b1812031b048880664780d1c040a0718121e01810901460480db004090518060409050ee1d604b5c06040005186609018106c1c63900c1c040c05186603070480c1d604878084e0a09d82c6502048001460480cc60e020498120e020493c1160480c080109001812a70181024276
  | 6, 0, 15 => 0x1982406120309d8120333838021260480c08a00a0718126a01838021260480d10120a019812dc0183808126049d0b6040005182c65020d8241460480cc0040005181203020046c1260480c1c040936d8120342048280660480c1c04093698120302101b21460480ce85a0a09d81203028106c126
  | 6, 1, 0 => 0x480c1c5e092b18120307011be1460480c54120001986642018380812604838081205019812a70181024006198241c01090459bc0901838240663800c721200051812030701028dd60480ce8000a0198120307048140660716c08120a0758120302000281c619824060e02101812053383808126
  | 6, 1, 1 => 0x480c08000a3918128907048280667180c1c04090518660901838021c60480c1c0409389812a7018106c1260480ce8002d0518125b02048282760480c1c04708518e0031c8d8241460480cc0140e019812031d010001467000c1c040c05182c33018381a1260701024b1088758121e0213800146
  | 6, 1, 2 => 0x480ce8362d0518120507010021260480c1c04200518121e01810282860481024b1138458660901848000660480c1c0430ab181203730102414619824060e068498068202000281d60480c0a0e008498123807034241460480c1c5a0a3958121e020d89c14619824060e0211d8660902838081c6
  | 6, 1, 3 => 0x19824060e260498120409051341160481024480a04581298020482811601a1008120a07586609018d824066048e01c6e0a071812040005022ba60480c1c50008498120307011d4126000240601178494660901838084b601a3808120a3a58660925038081260487c08120a3a1812037384828066
  | 6, 1, 4 => 0x480d30040a0718067402000281d60002406070a01959c09018380837604838081208ab18060e01010b41461980c0812138758125b02048001460480c1c01370498068802048281d619825420e0204981203758102414604838281c03045866090a810241160481024144d84591e034704828066
  | 6, 1, 5 => 0x183872120a3bd8120e0204828ee60480c2a0400849812034684828066018105412000758120302854081260480c1c120a3b58120409001621160496c083609051866090194c081260480c08120a3b18660901854081c60480c08140e26d8120302050389a60480c1c0d090518120302120281c6
  | 6, 1, 6 => 0x488c08120a0458120314848880660480c082a0c0018ac3301838081260480c08f009001812a107010241460480ce85a240519120e02048281d604839860409045812041b0496211619824060e091558121e02000281160480c6c120a0198125707010241460198008140e075812030701038ac6
  | 6, 1, 7 => 0x480c08f40a09d812040905050116048803e040a071812030730c081c604880060e0084982c3307010244e604a841c0d090519e603070482806604838081265045812f2071b8241460480de20409051812050701024186198240604178498660902838240661980c081200075812030700424186
  | 6, 1, 8 => 0x480c1c04093e18000907010240a50700808120a04581c040a070221d61982406040c0018120311810281c60d0cc060e0206186603020d8241d6048a408120a045812030701024f763800c1cc31c8498120307011ec12604a2408120a09d866092c838081267a80c1c040c051812200283808126
  | 6, 1, 9 => 0x4ad006040005186609070106e1160b0cc060e020318060e0204828fa67c8240a0e02049812030200028e56048c008120a0458120314810281c67c824060e0084981203070119a1c60480d98040a0718660901838240f6048380812220458120302050501c60480c040400051866090183808516
  | 6, 1, 10 => 0x480d7a120a019812fd0701028fc60480c1c04220718660901838bc12619824061509019812030905136066048141c040909d81203090500c9a60480c24480a019812034c048280660480c1c010909d812030701024fb604810281c13845812033a08cb41460183804040a071800090700424115
  | 6, 1, 11 => 0x4838dc120a40981203070480cac63800c6039090518000901838021c50480c08368085181203070102500604bfc060e020498123502048281160480c60040a0718660901838080c60480c1c047f049812890204800146478240a0e0204981203148100e14619824065f0204991e090183802126
  | 6, 1, 12 => 0x480c09050900182c0901838021261982406290901981289020d824146198141c04090758660901838086160480c1c04008dd81c0409410281d61980c1c01090758660901980081260483808120a1918060e3a008b41460480c6c120a40d8120307010a21460480c0a0e020dd8000902838081c5
  | 6, 1, 13 => 0x48e00a0e020498340307011381860480c1c01090018126607010241467c8240615020498121e0180028066048e0060e008498120400050381160496c4604090518120384010001460480c1c040941d8120e020a824116048381a12270518120307010250660b0240a0e02049812031a810281c6
  | 6, 1, 14 => 0x4bf40604000518120307010181460480c46120a0198ca0e02048283b60183808392005182c3332838081260480e1204000518660902810242761c038dc120a0758120302270300061982406010909d812050701024006048803e120a019812033b038021260480c1cc30901982c330701024116
  | 6, 1, 15 => 0x480c24141401982c3301838081c607008b604090518120507238081261982406671b04981205070106c12604c301c04090458120307238021260480c090b0a09d81203070046c126048106c140e0458120307010541c6070482806088758d80307010241460480c1c04850518120e0911014066
  | 6, 2, 0 => 0x480c08000a43d8060e87048290d60183804120a0198060e0a0700c1d60480c001403231866030a810241d60181024144d87582c0307010021260181024144d0758060409120281d601a6008120a075812031484828066048e0dc120a09d81203070341814619824060e021a1812033001024146
  | 6, 2, 1 => 0x480e240409051812030204800af60480c081824051812034c010301460480c60120a0198660902810240060183808cb0a445866090180424006380cc060e1c84981203023d0289a60480c1c047b1458120307012201460483808400a0458120386038081c61980c1c04091b5812120a0184e116
  | 6, 2, 2 => 0xb1941c0d0905186609028106c1263800c1c39200518660901838e85a61982406011b049812030701024b962103808120a4518000902838240650480cc0040a44d8e43301838081260480c1c5d02049812030a0700c2760480c081203851866090f038084e60480dcc040a07186609018386e066
  | 6, 2, 3 => 0xb3c81c040905181265070342414604c580a0e020498062302048281d60480c1c0409455970090181024006198240604091dd81212000500c116048381a120a0458401f02048281d60183986040907583c0302000281d60480c08cb00051812031a84828066048e0dc120005181203020484eac6
  | 6, 2, 4 => 0x18a408120a07581203070100e14601838fc02020498120300050380660480d86040909d8120307034281c6048d824140304581203070a824066019d00404000518060409050501d63800c1c120a46181203070122e14604838089c090458000901838240f5019e81c040905181238370d824146
  | 6, 2, 5 => 0x480d040e008498120302060282860480c6c140e0198060e02048881d60480c1c128d819812030204800ac619824060e3e8498120307011381c60204828270887586609018106e796380240a0e020498131a0181000146198241c5b0204981319070102414638024060e0084982c330183824066
  | 6, 2, 6 => 0xc1c01090754120307049c40660480c08120a4798120e0204a3a1161980c1c041b875812036381024146048141c15020498063002048281d604838089c0c84981203020482877604a841c040a07181203070540212604815040e02049812038603824066198240a0e008498131c0701024146
  | 6, 2, 7 => 0x18d408120a07581203020045e1260480c1c400a0198120361810240061982406820200181203020488827604a24600409051866090183808816400cc060e020498000507010241d50180808120a09d81203020d824ac619824fe0e02049806040a0704e1d60480c08120a47d8e0a1070e424146
  | 6, 2, 8 => 0x480e44120a01981205071d008126198240684020498120307004244e60480c1c740084981203618106c1260480ce80415001800090281024275020480014088758120302270821260002406010909d46609018106e2760480c1b2109051806041c860001460483808120a48182c3301a1008126
  | 6, 2, 9 => 0x48141c041c84986609018102479601808081200051812040c00028116048141c04090dd8060400050381d6198240a15020498120307004240f60d03808180a0458120307004243760480c08070a0198083609050221d6198240615008498060e020a8241d6198240688020498124f0183808126
  | 6, 2, 10 => 0x1982406041b80183403070102927601808083609051806041b050381d60480c08000a499813250181000146048141c04092b18120307011621c60480c1c01092b18120302048004460183808390605186609019d0080060480c08126d89d8120302048292460480c1c040a48d8120e0214428116
  | 6, 2, 11 => 0x4a841c120a0198120302032561460b1941c04060518120302048292a61982406600207181203020d8244460b0cc06040909d812030732429296000241c040c849412039401024146000240a04090014120302000292760483808128384580009018042400501c301c0409075812030727024066
  | 6, 2, 12 => 0x6f024060e0204981203070125a1460480ce804000518126002048281160480d080d090518126607010281c6018380404000518060e02100281d6000240a041b049406120a0184e1d604838080c0a045a580902838081260002406011b04946609018106c37619825120e02049a58090183802126
  | 6, 2, 13 => 0x4cbc06040005182c330181024006198241c040e04591e3301a38081260480c08400a09d812030701202146198380812089b5812039703808126000241c1205019412030a81024ac60480da2040905181292028380812604838084e0a391812890701080146048a424140304581203071f808126
  | 6, 2, 14 => 0x480c1d32090519c0030206000146018480014030758060e06848281d60181262120a0758120332838021260480c4a04092b18120e02004241160480c52140e0198120307011e81460480c1c1f00849812a19801024146198240604092458120e091100c1160480c1c01090458120330010281c6
  | 6, 2, 15 => 0x480c1c048284980636090500c1d60480c1c0400871812031481c280660480c1c12588198000902838021250480c1c04094d18060e02270241d6198240a0e020dd8120302838081c60480c1c440e0198660901838023760499c6c120a045812381a9b8241460480c1c049985182c33018106c126
  | 6, 3, 0 => 0x1203074ec280660480cce360a0718120e0204a2a1160480c084000051a740307048293960480c1c510a019812039c010281c60183808180a4dd9420e02048281d60480c1c04094d9812030c000280669a80c1c040a43d8120306848282760d00c1c180a01982c6507010281c6
  | 7, 0, 0 => 0xb024060e0205038e099f00c1c0409051c6609018383e040938cc120307010241170483808120005022e091c03808120a045c120307010253d0a3858126507010241470480c1c040a0721ee099e00c1c0409051c1203020d824140e3824066702048282770b0241c040905022e8f0480c1c040a071c12030701024148c3cd4120307010281c7
  | 7, 0, 1 => 0x38024060e1c84828e09018393a0409051c0033048141c04093024060e02048286d7000cc12030700424c091000c1c120a019c12030701000140e3824700307010281c70480c08120a09ceee090723808120a045c12031481024140338241c041b048281170480c1c040910028e0950838083909051c12030704830140338cc12033283808127
  | 7, 0, 2 => 0x480c1c120a0184ee09a080c1c0409051c000907048280608b024060e02048292970480cce041b04828e090183808120a3a5c12030701280120a38001238071b82414639024060e0204828e09018391c040a071c060e021b824140eb824060e020d8281c70d02406980204828e090199c081200051e7e09018106c120a3824060e0204888067
  | 7, 0, 3 => 0x70024060e0204828e0901d141c0409051c060e0204830140eb825e40307010241470480c08120a09e88e09a180c081200051c13420183808120a39c0060e020e42414700024060e0a0700cc0019824061502049800090181024144db000120302048289a60002406040912028c000480d30040905191e0901838241403382406043704828277
  | 7, 0, 4 => 0x480e8e040900028e000480c1cc302049866090f00c1c04093800121e018100014619824060e020480ce090181024180a09dc12030701024145d382407460701024147380241c040905022e0901810dc1200051c1203070480014033824700307048280670480c1c740216828e200183808120a075c2c0901838241403380012030701024ac6
  | 7, 0, 5 => 0x19824060e020483ae000480c08120a0a1812030701025480a380c1c04090504e1d719824060e02048b4e160480d080409051c000e0204828110eb1c0120307010281c70002406230204828c09018391c120a019c1203021b86c120a3825040e02048281170480c1c36090500ce800480c1c0409051c00091007c08120a302440030204828277
  | 7, 0, 6 => 0x488006040900028e09071d008120a045c0009018380812223024074a020d8241470480c1c040914428e0004810241413845812030204830000a3800060e01010241460480d560e0204828e000183808140e075834030701024180a3d24120307010241470480c1c040905204e000480c52040905191e030701024140eb824068207010281c7
  | 7, 0, 7 => 0x4a94060e090500ce090701072120a045c060e0204800140eb8e0060e02048281d70480c1cc90204828e00000240a0e02049484030701024140eb800120302050382760000012030700424a0901838241403351c00330480c1c041bb02406041b048301470002406300204828c090183808120a4e5c2c030701024140eba3c12030204828277
  | 7, 0, 8 => 0x480c1c040c00028e090183808390a071c000902048001408b3d412030701024147018391c04090503ae090183808120a231c060e020d824140eb82406cf07010241470480c1c040903028e000480c6a040905182c0901810241413b80c1c0465848281d70480c1c042705038e090183808b209051c1203071d008140e38244003020d824147
  | 7, 0, 9 => 0x480c1c04a584828e09070102414089b5d1e09018106c120a3824068207048280670005866030701024c330480c1c0409071c00090181000140e34e8120307048280670002408360905022c000480c1c041504999c330480c1c040939c0120307048280674782406040900028e1a19824060e02049c12030734808120a382470030204828277
  | 7, 0, 10 => 0x480c520e090500ce09071d0b60409051c2c09018106c120a382406600701024147048e006040900028ed519824060e02049c134d0183808120a3824074c070102414700024070c0701024c090183808120a40dc12d70183808120a38001203020d8281c60000c1c120a0183ac160480c081200051d1e0901a3808120a3824060e0204829117
  | 7, 0, 11 => 0x3800c1c04090503ae0901838740409051c1203070e424140338240604090504e9a71982406670701024e090f038081227051c120307010281c94b824066507010281c70480c1c04090521ae09018383e040a071c120307010281c08b824060e09138280670480c1c74090500ce091c00c083609051c00090183808400a30001203090500c276
  | 7, 0, 12 => 0x480d0404090504ee330480c0a0e02049c0009018d82414033000120307011381260483808120a04574e700480c08120a09de7e090183808120a38001203090002806638025120e0204828e034103808120a075c0009018381a120a30243c0307010b41470480c1c040a07226e090183808120a391c12030743808120a3824060e3a048b4147
  | 7, 0, 13 => 0x483808120a01822e030701072120a075c12030707c24140339c0120302048001470480c1c0409050eee0901838241403045c660901838086e093d4012030701024147048e01c043704828e0307010244e0a075c060e3a01024140eb8000604090504e1d60483808120a0469ee0901d381c0409051c00095083808120a30cc12030701002127
  | 7, 0, 14 => 0x483808120a0443ae090f00c1c040a071c1203410106c120a38241c0409168281170480c0839090504ee0901d441c0409051c120307010281c033800060409000281d63802406041b04828e09a180c1c0409051c12034101024000a3824060409138282770480ce804090504ee090f03808120a045c120307010304e0a382406650704828067
  | 7, 0, 15 => 0x480c1c040905288f520480c1c0409051c1203020489c000a38cc122001838081270480ce8040900028e0901838040409051c12030751c08120a3824060e02050381d700024060e0214428c0901838085a0a071c12030732408140e38cc120307010241870002406040c00028c000d00c1c040c05180003020d824140eb00012030701024b16
  | 7, 1, 0 => 0x48e006350204828ef919824060e02049c000901838080c0a3026a8030701024147019941c04090503ae030701024140ec51c12030752808120a380c1c1f02048281d70480c1c04a984828e090198008120a071c1203020d8244e0a380c1c0409050221d70480ce8041b04828e0901810721200051c12b40183808120a3824060e0204828e57
  | 7, 1, 1 => 0x480c1c04090517ce0019824060e020718120307010281c7e3824060e020482955704cf006041b04828e090199408120a09dd1e330480c1c04093824060e3a01000147000240629090500cc1a0483808120a045c120302048282708b8001203300102414619824060e020484ee00198241c04090458120307010241477b82406041c8d824147
  | 7, 1, 2 => 0x4bf4060e0204828e090183808120a0edc2c330480c1c040938002c6507010241460b024700e0204828e0901c241c0409051c0009018380801093024060e090500d3970480cc00e0205038e0901838089c09061c34090183808140e38001203028380812600024060e091100cc090f00c1c120a019c120e02048281c08b82407080701024147
  | 7, 1, 3 => 0x480c08360905022e09ab80c1c0409051c6609018391c04093d581203070102414719824060e020d824e090183808120a43dc1203070482806463824066502048001479a824060e0204828e090181024000a045c1203072c824140338cc120307010240070480c1c120a0183ae33048e0060e02049c00090199c6c120a3024060e0916828067
  | 7, 1, 4 => 0x480ce8230204828e090183808cb09051dc0090181024000a380c1c04090500c1d70b024060e0684828e035583808120a075c000901838e85a0a3024840307010241470499c1c040905022e700480c600409051c00090f038084e0a3024060e1c9b8241470480cca041b04828e0004a9c060e020498121e01a2008120a3800e003070e424146
  | 7, 1, 5 => 0x241c5b0204828c0901838241403291c120307048281c03380c1c740101024147048780604090504ee090183808120a4ddc120302048280613b80c1c0409168281d70d024060e090500ce09018380812ac851c00090181024143bb024066707010281c7ac024060e0204828e090183986041c849c00330480c1c12033078060e02048281d7
  | 7, 1, 6 => 0x4a94060e0204828e090f00c081200051c060e02048281d88b824060e0204ab81470480c0812000500ce0901838080d09051ce0330480c1c04093824060e0204828e87000241c04092c422c0901810241413875eb6090183808120a380c1c04090503aaa70480eb40e0204828e0901810245a0a09dc120307010305a0a382634030701024147
  | 7, 1, 7 => 0x480c1c04ae84828e1a0183808120a075cac090183808120a3824060409000b41470487806041b04828e001980c1c040907581203020d824140338254203070102414738024060e0210028e0901838086e0a071d1e090183808510a380c1c041c8483014719824060e0a81024e090183808120a269c660901a081c0409380012034101000146
  | 7, 1, 8 => 0xd0240604090504ee1a0480c1c040c051c1203020d824140ebce8120307010241470483808120c05022e030701024140e075c00330480c081213b02406041b048b41470480ebe0e0204828e1604838081227051c1203020482827af3800120344010241460480c1c045984828e090181024000a075c000901a1008120a302406670704828067
  | 7, 1, 9 => 0x19824060e020e424e090181024140e09dc120307010241493b824060e02060281c719824060e020486ee000480c082a090018120e020482811aab824060e020482926704c94060e0204828e091003808120a045c060e02048281d86b8243c03070100014719824060e020489ce330480c1c7402049c0009019d008000a302407600701024147
  | 7, 1, 10 => 0x960cc12030701024e8f0483808120a045c1203071b82414033868120302048001470b00c1c041c84828e0907010241413845c00330480c0812003024062907010241470480c1d620204828e0004a241c040905186609018380812563824400307010281c70b024060e0203028e030743808120a075c1203b083808120a3800120330010281c6
  | 7, 1, 11 => 0x132f0183808120a3824060e02050382770d02406041b04828e090181024000a071c000907010281c08b0011e0347010241460480c08122d12028e033383808120a075c00330480c0836093025fa0307010281c7
  | 8, 0, 0 => 0x4880060e0204828e090183808120c051c120307010dc120a3824066707010241470480c1c040905038e1a0480c1c0409051c00330480c1c04093024060e02048281d70480c1c040916828e090f00c1c0409051c1203070102414033824066507010241470480c1c1f0204828e090183808120a045c0009018106c120a300012030204800146
  | 8, 0, 1 => 0x480c1c040913828e0901838e80409051c000901810241413b000060e02048281d60480d040e0204828e700480c1c0409051c0009018382414033024060e47010241470480c1c041b04828e0901838081200051c12380183808120a38581203070102414700024060e0205038c8f0480c1c0409051c120307010241413b800120e0204828116
  | 8, 0, 2 => 0x24060e020e424147
  | 9, 0, 0 => 0x12030701024146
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
  | 0, 0 => 0xcf3f0f088430333caf3f106303ffca030986000cc350c0ef9cfcffca030ffe000cf3f0f0000000cc350c08818d8cc3f0c0880300
  | 0, 1 => 0x33caf3f77e727fc3ffc0f81f00cc350c0ef8000cf3f0f08e4000ef8a030986000bbca030986000fffffff000000ef8a030986000
  | 0, 2 => 0xcc350c0e81cd8fffffffffe000fc3ffc0981a00aaaccac987ada33caf3fef9cfccf3f0f08e43e30035fcf001fffcf3f0f08e4323
  | 0, 3 => 0xfc0a000f80000ffff0f0ffe3e30000000ffffff30c0f0f71bc1c0035fcf679ffffffffff8e43e3ef8a030986000cf3f0f0000000
  | 0, 4 => 0x3c003f07e0ff03c003f67e5fffc3ffc0ff9f250035fcf001adacc3f0c0e81f00cf0af3f8e5c1cfcf5fcf9e20e0ffffff0ffff00
  | 0, 5 => 0xcc350c088180033c0f3f1078daefbfcfc987bdbffca030ffe000fffffff986000eebfcec987bdaffffffff87f0333c0f3f77fcff
  | 0, 6 => 0xcf3f0f08842c2cc350c0e81c00fc3f0c0f81c00fc0a00ff800fffffffff987adacf0a0308e400030c0f0ffffffffc3ffc0e81c00
  | 0, 7 => 0x30c0f0f8e43e3ccff0cf89a31cfc3f0c0f81c00cc350c08818d80000000001fffcf3f0f0ef9cfccc350c0000000ffff0f0fffcfc
  | 0, 8 => 0x30c0f0f77bd3dcf3f0f0880300cc350c0106303bbeefbf987bdb4435fcf679fffffca030ffffffec3fcc0981a00cf3f0f08e00e0
  | 0, 9 => 0xffff0f09862c2cf0a0308e400030c0f0f77bcfccc350c08e18f830c0f0f103818ffca030f86000bbca030986000cc350c0880000
  | 0, 10 => 0xffcaf3fffe000ffffffff8000033caf3f106202cc350c08800c0fc3ffc0f81a00ef8a030986000cf3f0f0880300cf3f0f08e5bfb
  | 0, 11 => 0xfc3ffc0f81e00cc350c0ef9dfdcf3f0f0885adaab8a030986000cf0a030efc000cc350c08e00e0ffca030ffe525ffff0f0986000
  | 0, 12 => 0xfc3ffc0ff9ffcffcaf3fffe000ffca03000000000350c0001ffffc3ffc0981ad8fffffffffff27cf3f0f0efc7e7fcfffcff9bf1c
  | 0, 13 => 0xffff0f09878d8cc00000ef80000035fcf000000ffff0f0000000ffca030001fffffff0f0fff8d8cc00000880000cf3f0f08e42e2
  | 0, 14 => 0x3000300640e3fc3ffc0f81fd8fc3f0c0f81800cf3f0f0efdfffcc350c0880000fffffff8e4000cc3f0c0880303fffffffef9cfc
  | 0, 15 => 0xffca0309e6000efbfcfc987adacc350c0ef98d8cc3f0c0881b00cff50ffe87c03ff3fff0000000cc3f0c0880200cc00f0fef8303
  | 1, 0 => 0xffffff0987a0000000000000d8fc3ffc007e0fffc3ffc0f80000fffffff986000ff3fff0fe5fe3cf3f0f08843c2fffffffef8000
  | 1, 1 => 0xffffffff81f00fc3ffc0000000fffffff986303030a030004303ffca030986000030a03061df1fffca030ef8000fc3f0c0f80300
  | 1, 2 => 0xcc3f0c0ef8725fc3ffc0981b00ffca03098600033caf3f77e7ffcf3f0f071bc1cffff0f09e63e303c003f0060dafc3f0c0980300
  | 1, 3 => 0x33caf3f10600088350c0881cfccf3f0f08e43e3efbfcfc987ada33caf3f17e3ff00000000780fccf3f0f08e42c2fc3ffc0880300
  | 1, 4 => 0xffeecbc987adaffff0f0fffcfcffcaf3fffe30333ca030106000cc350c0ef9fffcc3f0c0f81f00ffff0f0ffe000cc350c0e99c1c
  | 1, 5 => 0x1140313678425ffbfffc987adaaaaccac987bdb0000000678525fc3ffc0ffffff0000000f81f0003c003f0780fcaaacfaf987bdb
  | 1, 6 => 0xfc3ffc0f81fff0000000679cfceebdcec987adaffff0f0ffe000cc350c08e00e0fffffff9e63e3aabdfef987fff30c0f0f71a000
  | 1, 7 => 0x30c0f0f619c1c33caf3f71ff1fff3fff0f85f03fcfffc0f9bf0030c0f0f701c0000350c00003e3bbeefbf987adafffffff987bda
  | 1, 8 => 0xffffffff81f00baaefac987bda00000000600e0ec3dcc0981a00eebdcec987adaffffffc987adafc3ffcff81f03cc350c0ef9c00
  | 1, 9 => 0xff3fff0f81f00fffffff9e7bfbbaecfaf987adafcf5fcff9bc1ccf3f0f0ffffffaabdcec987bfbfcf5fcfffbcfc30c0f0f71bfff
  | 1, 10 => 0xffff0f0000000cf3f0f0880000ffffffffffada300af00100300baecfaf987adacf3f0f0efc3e3fcfffcff81f00030a0300643e3
  | 1, 11 => 0xcf3f0f08e40e0fffffff987bdb30c0f0f71ff1fffffcfc987adaabeccbf987ada1142313678525cc3f0c0880000fcfffcff83f00
  | 1, 12 => 0xfc3ffc0980300fc3ffc0f99f1c30c0f0f1020000000f0f001c1cfffffff102000abaecbc987bdbcf3f0f08fe3fffffffff880300
  | 1, 13 => 0x1063030000f0f001fff33caf3f107fff03c003f07e000ffffffff9ff1fcc350c08818d8000000007e0ff000000f0000ff
  | 1, 14 => 0xaaaccac987fffefbfcfc987bdafffffff8e00e0cf3f0f08fc3fffffffff106000ffff0f0000000fc3ffcff81f1cee8a020986000
  | 1, 15 => 0xffffcfc987adacc350c08818d8ffcaf3ffffc1c30c000071a000abeccbf987adb0000000efdfffffffffff87fda0140013678525
  | 2, 0 => 0xaabdfef987adaaaaccaf987affcc350c08818d8cf0a030ffe00003c003f0060030000f0f000303cf3f0f08800000000000678424
  | 2, 1 => 0x30c0f0f000000cc350c0ffffff0000000ef9cfcfebffec987adacfff0f08fe3e3cf3f0f08e5fffff3fff0000000ff3fff0ffdfff
  | 2, 2 => 0xcf3f0f09e63e3ffffff0f87f00aabdcec987efe0000000ffe0003000f00701c00fc3ffc0f9bf1c00000008e43e3cf3f0f08e03e0
  | 2, 3 => 0x3c003007e0e303c003007e0fcaabdfec987fdaffff0f0ffe000bbeecbc987adaffff0f0ffffffffca030ffe30333caf3fffffff
  | 2, 4 => 0x30c0f0fffffff00c000f01a01cffffff0ffffe3030003007c0ff30c0f0f77fcffffffff0f87f00cc350c0e800000035fcf001cfc
  | 2, 5 => 0xffff0f08e43e3febffec987adacf3f0f08e0000ffffffffffefecc3f0c088000003c003f0640e30000000619c1cfc3ffc0f87f03
  | 2, 6 => 0x71bc1c1040303678525fffffff71bc1caaacfaf987edecf3f0f08e4300cc350c0ef80e0cc350c0f81f00fc3f0c0f80000
  | 2, 7 => 0xfffffffe81c00ffff0f0ef9cfccf3f0f08e4300ffff0f0fffc00ffff0f09e63e3fffffff10630333caf3f000000fc35fc0f81c00
  | 2, 8 => 0xcc3f0c0ef9ffcff3fff08e43e3ff3fff0fe5f0003c003f000000ffff0f0ffe300ffff0f0ffe0e0ffffff0f81f00cc350c0ee1ce0
  | 2, 9 => 0x35fc0001f00fc3ffc0ef9cfcffffff0000000fc3ffc0ff9f00cc350c0ef9c00cf3f0f0ee5fe3fffffffffff00cc3f0c08e03e0
  | 2, 10 => 0xffffff0fffffcfffffffefdfff00350c0001cfcffffff0ffe000cc350c0e81c00fffffffff9ffcfc3ffc0f81f00fffffffffe3e3
  | 2, 11 => 0xfc3ffc0fe1fe003c003007e000cc350c0ef80e0cc350c0000000ffffffffe5fe3ff3f0f0fe43e3cf3f0f08e40e0ffffffffffcfc
  | 2, 12 => 0xcf3f0f0efdcfcfc3ffc0000000fc3f0c0ff9cfc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf535000303000f535000303ffc0000ffe848fff0acafffcfcffc0000ffe848fffffff4517b7fff0acafffcfc000f500000300
  | 0, 1 => 0xf535000303f03ff00f01f00fff0acafffcfc0f0f5f50e43e3ffc0000ffe848aa80000bae848fffffff4517b7aa80000bae848
  | 0, 2 => 0xfff0acafffcfcffffffffffffff03ff00f01f00aaaccacbafada000f535baeb4b0f0f5f50e43e3003ffff0017b7000f535000303
  | 0, 3 => 0xf000000f00800ffcf5f5ffebeb0000000bae848f0f0a0af1bc1c003ffff0017b7fffffff4f57f7af80000bee8480f0f5f50403a3
  | 0, 4 => 0xfc00ff0fe0ff0fc00ff0fe0fff03ff00f01f00003ffff0017b7f03ff00f01f000f30a0a0e54540f000c00e40e0fffff00ffff48
  | 0, 5 => 0xf030a00f01c00fff0afffffcffaaafdbdbafbdbffc0000ffe848fffffffffffffaaafdacbafbdaf03ff35f01f03fff0afffffcff
  | 0, 6 => 0xf0f5f50e43e3f030a00f01c00f030a00f01c00f0000fff008b7fffffffffffffffc0000ffe8480000000bae848f03ff00f01f00
  | 0, 7 => 0xf0f0a0a4b545400cf50a01a31cf030a00f01c00fff0acafffcfc0000000000000ffffffffffffffff0aca4514b4fff0acafffcfc
  | 0, 8 => 0xf0f0a0af1bc1c000f535000303fff0aca4514b4aaafdbdbafbdb557ffff4517b7ffc0000ffe848a02fd00b01b000f0f5f50e43e3
  | 0, 9 => 0xffcf5f5ffebeb0f000000e4040fff0acafffcfcfff0acafffcfcf0f0a0af1bc1cffc0000ffe848aa80000bae8480000000000000
  | 0, 10 => 0xffc0000ffe848ffffffff51fb7000f5350003030f000c00e40e0f03ff00f01f00af80000bee8480f0f5f50403a3fffffffffffff
  | 0, 11 => 0xf03ff00f01f00fff0acafffcfcfffffffffffffaa80000bae848ffc0000ffe8480f000c00e40e0ffc0000ffe848fff0acafffcfc
  | 0, 12 => 0xfffffcafffffcfff0a0afffc5cffc0000450000003ffff0017b7fffffcafffffcf03ff35f01f030f0f5f50e43e3f0fff0af1bf1c
  | 0, 13 => 0xfff0acafffcfcffc0000ffe848003ffff0017b7fffffff4517b7ffc0000450000fff0acafffcfcffc0000ffe8480f0f5f50e43e3
  | 0, 14 => 0xf000f50e40e3fffffcafffffcf030a00f01c00fffffffffffff0000000000000fffffff4f57f7000f535000303fffffffffffff
  | 0, 15 => 0xffc0000ffe848ffffffffffffffff0acafffcfcf03ff00f01f00f030a35f01c03fffffff4517b7000f500000300ffcf535ffeb4b
  | 1, 0 => 0xfffff00ffff480fc00ca0fe0fcf03ff004af748f03ff00f01f00fffffffffffffff3fff5fe5fe30f0f5f50e43e3fffffffffffff
  | 1, 1 => 0xffffffff51fb7f03ff00401700000f535000303000f535000303ffc0000ffe848f0fff3ff1bf1fffc0000ffe848f00f500f00b00
  | 1, 2 => 0xf500000300f03ff00f01f00ffc0000ffe8480fcf5ff0fe3ff0f0f5f5b4ababffcf5f5ffebeb0fc00ff0fe0fff00f500f00b00
  | 1, 3 => 0xf535000303aab0acabafcfcfffffff4f57f7afafdfdbefbfb0fcf5ff0fe3ff0fc00ca0fe0fc0f0f5f50e43e3f03ff00401700
  | 1, 4 => 0xffeccacfffadafff0acafffcfcffcf535ffeb4b0000000000000fff0acafffcfc000f500b00b00fff0acafffcfcf0f0a0af1bc1c
  | 1, 5 => 0x5550253450425ffbfffdfefffbaaaccacbafada0000000000000f03ff00faff480000000b008000fc00ff0fe0ffaaafdbdbafbdb
  | 1, 6 => 0xf03ff00f01f00fff0acafffcfcafaccecbefafaffcf5f5ffebebfff0aca4f54f40f0f5f50e43e3aabffffbafffff0f0a0af1bc1c
  | 1, 7 => 0xf0f0a0af1bc1cf0fff3ff1bf1ff03ff35f01f03f0fff00f1bf08f0f0a0af11c14000f5f50003a3aaafdbdbafbdbfffffffffffff
  | 1, 8 => 0xf03ff35f01f03aaafdacbafbda0f000c00e40e0f03ce00f01e00fffceeefffefefffffacffffdaf03ff35f01f03fff0acafffcfc
  | 1, 9 => 0xff3fff5f41fa3ffffffffffffffafceaefbfedef0f0a0af1bc1c0f0f5f5beebebaaafdfdbafbfbfff0acafffcfcf0f0a0af1bc1c
  | 1, 10 => 0xffcf5f54503a30f0f5f50403a3fffffffffffff000f500000300aaaccacbafadaffcf5f5ffebebf0fff0af11f140f0f5f50e43e3
  | 1, 11 => 0xf0f5f50e43e3ffffffffffffff0f0a0af1bc1cfffceeefffefeafeccffbffaff0003111000101000f500000300f03ff00f01f00
  | 1, 12 => 0xf500000300f0fff0af1bf1c00000000000000030a0a001414fffffff4517b7aaafdbdbafbdb0f0f5f50ee3ebfffffff4517b7
  | 1, 13 => 0xf535000303000f5350003030fc00ff0fe0fff0fff3ff1bf1fafa08c8bef8f800000000ae04800000ff0000b7
  | 1, 14 => 0xaaaccacbafadaafafdfdbefbfbfffffff4f57f70fcf5ff0fe3fffffffff4517b7fff0aca4514b4f03ff0af01f14aa80000bae848
  | 1, 15 => 0xffefdfdfffbfbfab0a88fafcd8fff0a0afffc5cf0c0000f1a808aaaccbdbafadb0000000bae848fffffffffffff0540053050025
  | 2, 0 => 0xaabffffbaffffaaaccffbafaffaaa0888baf8d80f00000bee8480000035000003000f5350003030f0f5f50403a30000000000000
  | 2, 1 => 0xf0f0a0a411414fff0acafffcfc0000000bae848fabffacfaffda0fcf5f50fe3eb0f0f5f50e43e3ff3fff54417a3fffffffffffff
  | 2, 2 => 0xf0f5f50e43e3fffff00ffff48aabceeebafefe0000000bae848f030a00f01c00f03ff00f0bf0800000000a40400f0f5f50e43e3
  | 2, 3 => 0xfc00f50fe0eb0fc00ca0fe0fcaabffacbaffdaffc00c0ffe8e8aaaccacbafadafffffffffffffffc0000ffe848000f535baeb4b
  | 2, 4 => 0xf0f0a0afbfc5c00c000a01a01cffffff5ffffeb0fc00ff0fe0fff0f0a0afbfc5cf03ff00f01f00f030a00f01c00003ffff0017b7
  | 2, 5 => 0xffcf5f54f43e3fffffeefffffe0f0f5f50e43e3fffffffffffff000f5000003000fc00ff0f40f7f0f0a0af1bc1cf03ff00f01f00
  | 2, 6 => 0xb0a8085050202410404ffffffff5bfbfaabceaebafede0f0f5f50e43e3fff0acafffcfcf030a00f01c00f030a00f01c00
  | 2, 7 => 0xffffffff51fb7fff0acafffcfc0f0f5000e4340fff0a00fffc480f0f5f50e43e3fffffff4517b7000f535000303f030a00f01c00
  | 2, 8 => 0xfffffcafffffcff3fff54e57e3ff3ff00fe5f400fc00ff0500b7ffcf500ffeb48ffc00c0ffe8e8fffff00f51f00ff30ac0fe5ce0
  | 2, 9 => 0x3ff00001700fffffcafffffcfffff00451700fffff00ffff48fff0a00fffc48ff3fff5fe5fe3fffffffffffff0f0f5c00e43e0
  | 2, 10 => 0xfffffcafffffcfffffffffffff0030aca0014b4fffff00ffff48fff0acaf51cb4ffffffffffffffffffcaf51fb4fffffffffffff
  | 2, 11 => 0xff3ffc0fe5fe00fc00000fe048ffc00c0ffe8e80f000c00400a0fffffffff5ff7ff0f5f5fe4be30f000c00e40e0fffffffffffff
  | 2, 12 => 0xfff0acafffcfcfffffca4517b4fff0acafffcfc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 355 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 355 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 355 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 355 then wireAt i else 0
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
  | 4 => 1
  | 5 => 93
  | 6 => 537
  | 7 => 361
  | 8 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1c40da3
  | 5, 0 => 0xb2b4347faef32ba3ac455ca1a8ca4f67a88b4e77a505ea11a4bde303a2e8c10998752c8493982ca692027a0e91450ac790facad78ced589289ec122c87fe998f84d4ef0684110e0a835d8910829fd44d802411967c40b1d871bc696471aa1d6767573fdc63f974a46365bfde5e9a1cef5d7495e05d536cc8590c3d6f58b88e9154cbb7cf52fbbc42529b298451c1111050954b184dbcff244b5285f84967fa2e489de8ae459e941a4448f3cd434144964277727d3ff141983f7146933d0777d93be44fb539b774db36bccb8b33165e2330938a782fce4dfa2cac22d92b864aed278c36ec1b95e10315b881a00f7eb4e30c77bddb0a9b8557076d01050172c2fb
  | 5, 1 => 0xfe4b9513f766b4e5ef361c89ee07c0e6ed4a0c23e7f97a17e60111a6e4f9626fe0740813e01f8348df17d411d90bd45bd7cd3aa7d6fcf4d0d0ceeee5d07e8b95cfc73faece414082ce02d899cab2f422c8cb6a51c8971d21c7c3bb1ac1647ebcbd45615abce1ff16bbda4fdfb7bce1e0b45b5def
  | 6, 0 => 0x1df6b6081dbd9dd81d815c911d3ed48e1ca505a11bbefd001b7512a818c7c4a618c510ff18917f941654102915a8913a158dc6c7157dee6c156f69b214fea3931487069a14498cb91411bdaa13b13c8e125876031182c6e910fafe6d10ed953b108dfb00104494740ff03ee00fc1a4240fa4d98d0f5f2c3e0ec214200d8687440d1b505e0ce919930ce31f6e0ca4f57c0c8310380c247e450b486ca20ae66c630a0a894309edd585099008e7097f4255097d9de0096ee1fe08f4d4d4089027db084975360754e4d40712318e062f755a0573298d0566de440524aa2c042c3d300420f9b10336944e02f5b12501925d2d013b890c00ea61a6006237a80045c762
  | 6, 1 => 0x42a7b76542030925419260b74170ec1940710ef03ff4e9a93fbe63c13f313b653f11611b3ebf5c103e5344fd3ba2d1273935347638f97f9d37c160c636948cac35823129346fa32d341736583387c5c43342e2e6331278fa3231cd20322057b630fa9789304a722b2ddb3bc92dc3a2552d8e5c692d7eac952c03c04f2bb374cb2aef28452ae33e892abba3112a1cd32229f3938228a3a14127e213f727bf34902732a17926b4e9aa2678696024ad60e1243ee59c23ca24ee23259ed4228e5fda228dce742209884921a14174218c77bb217ea9052156a1062118b7fa20d35b4c20c3fe2c202745e320178aca1f859b9f1f118f3c1f062d621ec4c6df1e04fa62
  | 6, 2 => 0x64afc7f8648c929864744df6644c16fc63e8e7d06383c83262ef45bf623677e961b265a160956ca7605f770c5ff422a35fd8c3b25ec6a52c5eab043a5dfb91bc5dd275755d83daf25c9557ca5c4c40ed5c2fca875c04aede5ac04dda5a785beb5a2cc3f4599ef6f5589b9a1a583302f557d2f2fe57498f2857352be654a4a194538a35da5379c31852b0740e5266ed01518ce16f5185174c51539d88512328c8507c18da4f5a6fd74ed4afe64d8440ef4d0678c84cd1cab54b225d2b4ab453ea4ab096b748bfad1f487d7dca47527a7746f8474e46b6d1e4464506fd45e1f0ef4582993544d2c58c4448f3cd4423530e43b78a8843a5743a43a1de0c43414496
  | 6, 3 => 0x7efa2c0d7eb41dca7e8081947dcc80047d9e80da7d88ebb87d7f8f387d5028a17d0b23917c6b304c7bb3936c7b3139117acc2fde7a2269da796c4bf67846c68b7834c39577bb559077a5651f7736eea37603a2dd75985b98758c4baf7574ca91755c77a1754faab3754b623c752b753173241c6271faf6d871deedd171a877d97183ab2f715db15b711c160a70d24d4270b75d1f70a856497086eda070539c7b70259ab46ff306846fe5d5ef6fcecbca6fc30e8a6eb7b6436e89a2ed6c5e9d666c195fe56c05a0846aca05646ab20ffa6a74f2846a4ef8b069fdfe6a69db693d69904ec96939df3f67a1484c6785dc5d670fc654661afb9565ff165064ef0a7e
  | 6, 4 => 0xa0c6eeada0ad0112a05847449f439daf9f2bebe39eaf2e4f9e985eaa9d9ea90d9d51e9419c38c7239c070f9c9ba4cf5f9ba14a299aafff8f9a799d4d995be1e198cd9ff1984f4b6e97680ef19728674f958dbf9b957fb4a395225003935f6e7192890d2d91d7069f9121ff06910b504390fb28698f648a5d8f017dab8e6f71098e4e62f08e26e5f78d5a4cea8c851cd58c83f89b8c50b5c68bc8ed4a8b5be9dd8af75b37899002fd897d0b8e88e134bc88d6051288b703e68750ff158711109286eeafff8577d88584c9baf48478c23d844d313283baaf438341e6cc8317641382d742e782cc14a7819b4b08817986fa812f823480c5a2ed806137ac8041186a
  | 6, 5 => 0xb91fed18b8a8798eb81b07a4b7c5596ab7958c7bb763de43b755a9deb749d50ab72a27efb6125a89b57d0e0db53b688ab4adc2dab464d06fb45e0ea4b451dbfbb40a363cb334208fb31c0edcb2454cc9b194ccd3b1627b89b08c28c5b0502006b03b1c5fb02a2632afedb434afa67aadaefed6d6ae7c8046ada43efcad81abe0acc407ebac9a31b2ac638bfaac614bdbac0f0adeabd788ceabc2a71cab48556baab832bfaa9b79a9aa939139aa8c938ba9bb98f1a93fb57ca90c26a0a8ca7341a8919132a84c9b72a826a19ea7c38a13a6b8a354a634e156a5cc4276a452c6cea4333b0ba402fa5ba3f6d802a2b002d4a18855f8a182d887a120c0d3a0d6f80b
  | 6, 6 => 0xd40dec75d3116734d2b65212d2b4ad9dd2b2b562d23889ebd1878350d069c7e4cf352890cf32d20bce7e40e6cd9720e3cd58096eccd12704cc0a1f19cba5f4f2cb5b9707cb4b1321cb1fb958ca883986ca523962ca33ecfcca285eb4c996f330c8dbd08bc853f637c83f717cc802f5cdc7d9c888c79fb992c7451d52c6fa342cc6a522b7c58242c7c5627f99c55c48f3c4f074e4c3e39961c3b564d2c3822ec6c364193ac2d14f6bc2c2898fc126a9cfbfa0b469bf7aba95bf75bbb1bf2dac83be857965be674599be50368bbdfc9602bd8092a1bd31a824bce1ff16bc55608fbbcd9813bb6094a6bb37a523ba839583ba39020eb9a1b450b994adc6b9720104
  | 6, 7 => 0xf40fad15f3d8bf33f39e96a6f353e2dff3181916f25d2aa4f204dd80f1630055f1376121f0939f61efa703a7efa55f32ef0000a9ee8a242eee58be30ee12c54dedf20b3fedbd0848ec452a34ec41d777ea72c138ea48bb03e9c095dde9a128cee95e0499e92497e1e8ce8d80e82b998de7e42d54e7ba37fae6f82d98e59a4bdce563d517e50e62f6e4e004dee458c67ce3676c3be2cae4a0e2a22ed1e253cb3ae1672652e0e8ea72e054cacfdfd42396dfbcf95bdf7a7099df5a8175df1f25fcdeea4cc4de6c73e5dda90a90dd8b140bd978f317d901646ed8963bfbd851463bd848107fd732ea92d6bf3df6d69b579cd51a3e9fd4d98ad4d45fcf44d43a869f
  | 6, 8 => 0xffccaf82ffbc9c1dfe30dc64fc697111fc6939e5fc2a5059fc27dba3fba10950fa2d097df94426f2f8fd18b4f7b797d3f7a4645bf7602adcf6b5bc52f69a08d6f64e272df648c1fbf61649e1f6045e65f5da676cf586ed90f585ad9ef4468a17f43a3ad3
  | 7, 0 => 0x2b61f52928f2496d27ded5572538d78524f1d90e24c4815c24bad1af23ca24ee23bebf2123b78f4823a42b1a2358f6eb21da3c20212bd53220bd10b42075d0ad1ed943511dbf2e791d0c61251c91f0b51c4478291c1160c61b9b06e31a28899f19b15e6818b98c20186b8f5c169873f5167ebc1d161ad833161a6e1f147387c8141f8fdd140ddc3213ec0a3313b478a2131d3b5412a5f0cb11f546a611c9fc591038dfc10fb8102d0f8db40e0f88aeee0e43a0310dbed9ef0c11c00d0bacb27f0b5d6d290ae68dfb0ae213d90a4a180909c8d28f0801277907852a5a06d973590402104d0396e73d0346c6ec02fbbdeb02f5fddb00f26ece00e84b5e00a44afd
  | 7, 1 => 0x5a24f22f595bb8d458871ddb56713ef9561e30b354f67c9353cecfb7538ed0be537f76e65310cae852b2351451529dc450d632f750c1bb7d509f8ca34f2308104e26b9014def43ed4d2f3c8a4cfebf194cd3f7294c8d80f44c2b379c4b550f7148e4e5c048be36e948bd6fe847e5621746d9577146cd9c50469d1ebe461f18e845a5e830403d8a8a400015073fbcbaf63eca17bc3da2639c3d084ce73bb15d483b9517d93b5dde5d3a43de83376a4f6936de1e2235ef337535895b04358261573578c84e34d1c21a339b920633513a6032a7b16b31dfadd331c32ec33143838730fa978930ecf627300da5172fcf65772f55b7b22ee5f83b2eb1aa0b2cfda151
  | 7, 2 => 0x895dd9a188c8f860861a5c8184fccbd184fb275c84d2c17584135e9583490ab0824f20f6813e6f7280b1852280346e0e7f9e832d7e86f8c27e2b63ca7e1339017dc3c7c37c3a52057b7c8fb078e9908978e4f5a278c21ab17831aaa376abcfae75aa92f975a3370771e3fb216da70e656c96dad26bf88c416afb3f026ad542766aae48df6a48894c69904ec96986998d68e6a66068c0f37f67e36ec2673423ef6722ad00664a2e4d660e5a6c6608c41365f3de3e65870c2064bb1a686430b85d62df652162a89ff76271ccbe62615f4b608a602b603fd0126013f45560124fe06001d5a75eec2d245e4f53365e4e7aea5bffbf115b1760205ad80af15ab5abb1
  | 7, 3 => 0xb57d0e0db53fb63ab49043bcb37b151bb2383e46b158ad0fb14a7c74b0b06ff8b0316723afe37ca7af359018ae08364cac911da0aa7319c3a8ff6b76a8fc3611a8aceb64a6ea9da8a64e8b36a6079f5aa5ef21d7a59a5c9ea4b3dbc4a42a80b8a3dc3944a039bc45a022680c9f1d56679deb9d439de491ff9bea8a5f9bca85189b4c7f429b0e75849b0a60c19a7f96a99a31aaa698eb512998a6ec689738ceb896f519d9967edfc8966e67f09668f5c09613053595feb81b956af0e494ea215094dbd1b4947f4d459244de8391ffdd0791869cbe911bcb6190dec3a2909436918eda536f8ed4acb68e82677f8c97eb368c0b847c8b8c33598b3625d88adcb5ba
  | 7, 4 => 0xdccedae9dc95c869dc5b1b28dc06615adae1e332dab6ff36da288db6d982c8fbd97c8480d9791b38d916e5cfd80e38fad7fdd228d77ae2dbd747a248d71460e3d6a4388cd6363344d358ca24d2b37aa2d2598addd16613ead111535ad0bc3a17d07dc621ce16f6e3cdef810bcdc8ba32cad7f953ca94fea2c9ad816cc90dcec6c8d430ccc87c4895c82a4e78c75b6fd1c66da089c66c1ee5c5e292b9c4cca2acc483f80ec2d474bfc2157f87c11b76cfc09467eac08ae272c0701b3dc026c9e4c001045bbf75efa6be871248bc9c95ffbb5f66ffbb214498bab4727aba11faf3b9daa94fb97ac3e0b95ca379b8db3bf4b8b93da7b7eab95db7aa7e56b5c668b8
  | 7, 5 => 0xffcabaaeff33d146fee14d72febb539efcf71076fcd4c3e5fc327fb3fba0a51cfa359d84f7601a9af75ba0adf46969daf3b2e47ff303c3f4f29bf981f07125e4efe921f7efb5a3deeeca28f2ee18b783edbd194fedacebacec663512ec58a0dbebf3dd49eb406b8feaac3b0bea079399e643761be5f93c5de558f2b9e4386609e23ce90fe1f09bdde061e7bde010dfbae00a1c14df890945de7c5035dd5c7139dd44ebef
  | 8, 0 => 0xe92497e1c43bc065ba47a138b91fed189437159c8f8b65ae8302b3d669904ec94e31041e448b58423e51fe3b3ba45360358f846f242a74e0196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2080710041140414c000086210400003500620000290869000010c41080000a2a184000043084200001a882100000d440080000861004011810440300001aa821000010d430800008681c400004300a2000020a821000010c04880000820244018025406300001288210000140434801000a01c60000434c02000021803100001054308000086a08400005110d2000021801100000000000063020900601045010d300
  | 1 => 0x2282090000100200800006280c4000010440200002028010000095018800002a98040000304c02000002c40100000c402880000420244000003812200000004008000094104800006499040000200122000018240100000c4048800000102440000000000020000003080000852108030880a00600003150c2000020842100001042008000082014400d52000230082200401800000000000000862004000041002200
  | 2 => 0x29060900000c5028800004200440000314c42000010240100000c50488000000208200004500e2000010001100001140188000062804400002100e2000012a01100000004204000062108400002000e2000000c091000014c414800008698a4000035041200001aa42100001483148000062100400000080a200002908290000000430400002a024400000500a200001aa011000014041480000a0212400000280e200
  | 3 => 0x1282010000148404800006481c400000180e2000010a0710000105008800006080c400004140e2000018001100000d50488000000200200000010d100000820110000055008800000b18a4000015412200000820710000095048800000101c40000425082000010803100000c10088000062908400000500e2000010003100000c1038800000502440000314802000022862900000d51008000020900400000180a200
  | 4 => 0x8242100000c9048800008218840000000121000020a05100000850488000082824400003000a200001824210000100300800006a90040000434062000008205100000c0048800006480c40000104122000010a03100000c1028800008280c40000350122000000007080001444248000060824400000541220000180031000010d00880000648044000010406200000040310000085008800000b108400001500a200
  | 5 => 0x2088000000304400000018020000000c510000000620800000041440000000042000000109100000004208000000028400006281c40000310062000002c82100001403148000086908400003100220000288809000010d200800006490840000411002000019240100000852008000082908400004340a2000020a4010000055200800006481440000210c02000021a09100000d501880000428144000030080200
  | 6 => 0x190200000008110000000428800000040440000001922000000040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3140c13121102100f020e0d0c020b050a020902080202020706050504030201
  | 5, 1 => 0x2070118222114150210030220021f021e1d1c0c1b01071a0219021802171615
  | 5, 2 => 0x2928211c0c1e1827021526020c021002251d01020e160d000c121a2423
  | 6, 0 => 0x39022c3837363502222b2234302c0f33320222223130222f2e2d2c02222b222a
  | 6, 1 => 0xa4b4a2c2c22492c2248474645442c4342022c2c41403f3e2d3d3c3b02353a2c
  | 6, 2 => 0x2c2c5b5a595857565554382c3a2b46192c53522c02512c502c4f2c4e2c4d4c02
  | 6, 3 => 0x4e652c642c3c53022b2c6362610f2c42605f042c22201b5e222a225d5c4f1f2c
  | 6, 4 => 0x5c71702c6f02300238656e6d6c13026b6a2c0f69020268224467463d04226659
  | 6, 5 => 0x2355f222c0a781b3c027722222c305a22764c2c75025b222c7473082c72352c
  | 6, 6 => 0x83828180467f4c7e2c5c222c532c7d2c0f372a027c7b7a0d226179415c3e5e3b
  | 6, 7 => 0x2f2d2c02226d88876c862269222c3a5f1222345302858422116404220a12252c
  | 6, 8 => 0x8f0f2c2222403f2d613a8e46022c37278d2a4a22348c02328b8a1289262c0331
  | 6, 9 => 0x997f7e229897962c0795224f50447c942f4a93922c023c48913847222c90028b
  | 6, 10 => 0x229f2c9e599d4b9c22222c462b2c2c9b5d4f9a1b61024e02222c4c5783548180
  | 6, 11 => 0x224aa776a61b372d0e229c2c02a5a43422a3322c2c42a26034a15b2c2fa02c2c
  | 6, 12 => 0x2c6b2c2a53acab2c482f2c4767aa4b10046122a9652c46403f2da82c2c5f3a02
  | 6, 13 => 0x2226d57356c54b1022c152cb0309c502202afae220265ad2c4a22024e13432c
  | 6, 14 => 0x2c592c022c2c2c41423e60223bb23505022c023f30765d4f597013028b32184f
  | 6, 15 => 0x46132c550202538b02027c6731042c340a33b55c2cb443022c22701cb32c2c02
  | 6, 16 => 0x2220222122c342c652c222c13028322812c65807f6b7e473a
  | 7, 0 => 0xbf9c22be02bdb92b33bcbbb69c462274598b22ba22b99cb92cb82cb7228bb62c
  | 7, 1 => 0x332222522b2cb72b2cc12202022cb6753302bc2222b69c2bc09c02528b02b702
  | 7, 2 => 0xb63302bc9c9c2b740202c4b9b9b752ba0222b82c46c3c2b722b6338b742b2233
  | 7, 3 => 0x202022233332b2cc52cc12c02b6c475592c2c9cbbc3b702bd9cbf2c9cb652b7
  | 7, 4 => 0x2c4228b462c22c5b9228bb6b7babb022cb9c12cc2028b33022c0202b7c3b722
  | 7, 5 => 0xb9b8b68b332b2bb98b74222c222c592c028b8bbdc1bf2cb9b675b99c2c2c748b
  | 7, 6 => 0xb7222cbfc046bac502b92c9c8b4633bc8bc0b9022c02749c2c2bbe2bb9338bb7
  | 7, 7 => 0x9c33bc2cb9b62cb68b222bb8c2222c2b9c022bbbb622b72c222b2c2c9c2cb952
  | 7, 8 => 0x339cb6c39cbeb72cc09cb62b0222599c33c4be2b2cb7ba9c2c022c2b2c2c02bd
  | 7, 9 => 0x2cc22c2c8bb633b602bc22222c33b702028b599cbe33b6b975bdbf02b62c8b9c
  | 7, 10 => 0xc322b6c12c2275b7222c46bd2bc5222c8b0233b72259b9b9b9332cb7bb2cb7b9
  | 7, 11 => 0x8b2c2b22222cbc022b
  | 8, 0 => 0x222222222222222222222222222222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 321 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 321 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_768 : ∀ i, 768 ≤ i → i < 783 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 768 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 783 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 442 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 442 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 33 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 33 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (3526385561807880192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 12]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_125987__k10_aux

theorem PEqualNP.Outside.V_meta_125987__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526385561807880192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526385561807880192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125987__k10_aux.upper, PEqualNP.Outside.V_meta_125987__k10_aux.lower⟩
