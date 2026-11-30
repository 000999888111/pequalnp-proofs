import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75492__k10_aux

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
def goal_31 : Nat := 0xe8a0c800e8a0c800e8a0c800e8a0c800e8a0c800e8a0c800e8a0c800e8a0c800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe888e888c800c800e888e888c800c800e888e888c800c800e888e888c800c800
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8a8e888e8a0c800e8a8e888e8a0c800e8a8e888e8a0c800e8a8e888e8a0c800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (5, 21), (6, 14), (7, 15), (7, 23), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (17, 21), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 9, 10, 10, 12, 13, 13, 17, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [11, 21, 14, 15, 23, 11, 11, 14, 14, 15, 29, 21, 23, 27, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [28669277179403, 28617687239438, 28643608038923]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xccc4bc34
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x7e07e0000000000000000000000000000000000000000000000000000000000019b0dd00000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000000000061c71e00000000000000000000000000000000000000000000000000000000001800c00000000000000000000000000000000000000000000000000000000000063e3b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f27ed00000000000000000000000000000000000000000000000000000000005bb3fd00000000000000000000000000000000000000000000000000000000007ffc12000000000000000000000000000000000000000000000000000000000075df9e00000000000000000000000000000000000000000000000000000000005b23ed00000000000000000000000000000000000000000000000000000000002efe7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (6, 14), (7, 15), (7, 39), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 45), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 6, 7, 7, 9, 10, 10, 12, 13, 13, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [11, 35, 14, 15, 39, 11, 11, 14, 14, 15, 45, 35, 35, 39, 45, 39, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [14324339647243, 46236064091659]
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
  | 0, 0 => 0x7ff80000000000000000000000000000000000000000000000000000000000007e07e0000000000000000000000000000000000000000000000000000000000061e71c00000000000000000000000000000000000000000000000000000000001990df0000000000000000000000000000000000000000000000000000000000066e3b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffc1200000000000000000000000000000000000000000000000000000000007f47ed000000000000000000000000000000000000000000000000000000000075e79c00000000000000000000000000000000000000000000000000000000005bbbff00000000000000000000000000000000000000000000000000000000002efe7b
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (5, 21), (6, 14), (7, 15), (7, 23), (7, 39), (9, 11), (10, 11), (10, 14), (12, 14), (13, 15), (13, 29), (13, 45), (17, 21), (19, 23), (19, 27), (19, 51), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 6, 7, 7, 7, 9, 10, 10, 12, 13, 13, 13, 17, 19, 19, 19, 20, 22, 22, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44, 49, 49, 50, 52, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [11, 35, 21, 14, 15, 23, 39, 11, 11, 14, 14, 15, 29, 45, 21, 23, 27, 51, 21, 23, 30, 27, 29, 27, 30, 29, 30, 35, 35, 39, 45, 53, 39, 46, 43, 45, 43, 46, 45, 46, 51, 53, 51, 53, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [7941615586083, 64017496083979, 46209873679630, 66216484801325, 66203249615630, 14538785363245, 40737884539693, 24271836291861, 7946597764619, 46236281017614, 40940535615021, 62905066068757, 46236331545867, 21136157779723, 14551670265133, 62905099030051, 14324339647243, 40940602264365, 28644146556171]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 131
  | 6 => 910
  | 7 => 736
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc5567b9199c7d3ae56dffdf43f8e01da2decdbe6
  | 5, 0 => 0x8bd400eb8ab44a90881d8a71871d2eb87d4f84c87bddd5a078f95c1f7663ff7c702dbfb970129c356bef7e7c6b7874626b006ef06a59cc0e6a0153b26926e5bd686d9fcd6663bc585e9adde95def06025d97006859df37c558b4d596569759555679f8a7541f25c84f163d4c4886f7a64857abc546ddf64c4620119a459338a3457a8313438d50c842701d87411352af4072612238714ed837b9bc98377c4b01355d1cd4353f4a2a34da33003420ed102c79a9c228b1895925f8bb1b2318610122de8c0c202215df1df5a6631a077bf218cb2c6c18bfb0671444a2371415565612881a4c0d213aee0ca3b5de0a857853088aa09a042ef969024259c10097dd91
  | 5, 1 => 0xfac1002bf71c1030f55de45ef1314a2aef771ae6ed64ddc9ed3afeafe95553fee868a5dce6999794e5fc05cee594636fe498c4b8e22d262ae0a520e0e00b81fadff948f9df00e2f2de56981fdd1a5b1cd8a19c4cd7c182b5d622ac38d4489ad1d2b7ea94d214e2d1d09b9054cd22cdbfccf85c3acc4c8453cba49ca0c8373744c77a450ec6ff4b05c67cb4afc4f4d7a6c158c543be9a11bdba346190b5a82bdcb4e03a77b434601db30f7acfb0f56de8aeb3b4d0ab23472da9500f20a62c8ddda60f6fbda4bde303a2ff17439f36a4059c9d3fb79c593ae59c0c59cc9bb265fd9ac9f35e9a9aa77d99bd0b2a98f28dab923d16ee923a5f408f4176b68c842b46
  | 5, 2 => 0xff8847cdff63cf7efbb91832
  | 6, 0 => 0x152bd00a151b48d314a1cfb5149a449b146dd67813e889c513b734db13b13c8e1274662d126c23b31203045e1182c6e910fafe6d10d6ef02108dfb000f39231c0f323d150f0a2ca10ef87a470ed48efb0eccb7400ea563de0d8687440d8147990d15d59f0d15cbd90cdf040e0ca8e1120c76b2fc0baf1bc30ae213d90ac0be340a3edfed0a0d2c480a077844097f425508c0717608497536082a1dbb07f0940f071ebcc6070b6e2706b6b9590670b57b0630c5f60573298d0567fa510524aa2c03f54c9103e84179034974aa033c60d90334891e02d338cd02cb43c0027b432e022760e6016a1125012efadf0104b42a00be393e0084b00c004776160010041b
  | 6, 1 => 0x26288e0a2608ac4426057a5825c57df725b515bc255fb18b24a70702243a5fd623a8da9422b577c82286dbba21f40ce021d6d258219790b1213fea01212acd6b20e5fe2620c3fe2c20a75a5120476526203a263f2039fdd72014b8841fe205301f506f3c1f4a28031f04e6621ed2190f1e9e501c1df565bf1de8e6291de285f71d7550671d62fcac1d3ed48e1d21fe5f1ceeaed11cb356241c47a89d1c2458d31bdc203c1ba8fd461b8989a61af080381ae554351a10fa8319e0bb991932068f18fb427618e2799218a1f77718917f94185e1bcc185ae16017e5a7ad17da74f31783d36c1746a36f173fcca6170095b5167b58e8165bdebe153cb616153315f2
  | 6, 2 => 0x3a728eb63a6071293a4ffc3c39df606639a6d15b396b594f395f96ae394fcac639385a323899aedb3837a20037a5ab2f378bca193672ba24364134b4362870753582312935389f973506da8334d6594234bd92e334b9efcf34b63239347c4ac434269110340c055d33e1110033bf6f823387c5c432b9d019329818b0327f6bf232008a2931be31623176bc31314fc4ae30a120d930341d6c3020be7a2f55884f2f364e4c2f16dd022e3934a52e346ced2d82ca302d7eac952d6ecb4f2d47d4242d3cb38d2cfd4cb22c9221e72c05dd8b2baf016a2a410c0329cdbc9d298caa252967649128ebeb2e285367de282d806127ef97a227bf8f0326aab89b264570c0
  | 6, 3 => 0x4c17e98e4b3060ba4aa0170c4a993d914a974fec4a48324d49a5c57f499b52454950fce5494735504926b51048ef7a5e47f98a4a47a969a6479899714762397847610a6f471a6a2445eb319d45dc9cc345d63c984593995744e317154421a80f44097cfa43cfd02243a5743a433fa33f4323f83b431499bb42ed00d242d567a842a9adf842a5c751422b9234421efd334215e9814197cdb141814761417c5d42417ae7e740d19f57407b06a44072612240599961405380cd3fd51e4d3fd129013fa021c53f8b2cfe3ebf5c103eb501523e51fe3b3e12c7723cc117773c904c443c153f903bcc4b8e3bc2caa43bb597783b3a508c3aefc9ab3ae2a9193abe3cd4
  | 6, 4 => 0x5d6eca4c5d03b9ec5cfc81f05cfc72835cf2b5ff5c8e153c5c551e135bc4aaa55bbb23a85b59c6745b4dc5895b45a6f85b141d745b0f4bc15a85e4375a75721d5a68458d59e1e4e459cc583a5952bf5d58d7e68458bcfd23589b9a1a586d653b5745e0fb56c9312956c1f2db56b21c84562b742b559b0952557f5c91557784d65550261855285395549b1b32547c7bae542a3bbc541f25c853efd9e753b79f14531098e052e9a95a526c16ac51f858f9518ce16f516453ce50fcb6f250bb41045052d77b4fd63c634f852c6d4f5a6fd74ed591294ecd1a174e90018f4e7421054e4076434d24cf014d0203e74d0123ee4ce69ba94cad02654c3ac3c24c3100eb
  | 6, 5 => 0x6fa794de6f19fe846f0092436ef970426e7d846d6e13b8366df384186d5d4dc16d56a9426d19a2926ce2bb5c6cd3af3b6c5e9d666c1c3b6c6c1448fb6b9c0c386b6871146ab50f9369f351e06921b280689eda766821124f67b860056785dc5d676ecbc2670c881e670627f366e4cb6d667b89e2661766a565eefe6965c7f1e16539ae4664ef0a7e64818a936452eb0d641272976410c46763b2e826632c349262d8cb5d62c80e6c628d2c46628562b1627b8a1462615f4b61c51f9f61b265a1617feb5d6130f73c60c081b7602bb2d36014a9d05fb4db715fae7b465f3c4a0f5f1c43c95f16df6a5e71f8f65e656a0e5dd029f45dc250ec5d9e8de65d915def
  | 6, 6 => 0x8103242c80f8070b80f382ad80e86ade80861d008076a51f8073565a804c2f24803127a97fefa5537fa1e4517f9e142e7f9ad7a77f5d02fb7ef23c477eed42a27ee2a92a7ee26c7b7e6b005c7d9e80da7d73adbe7cc86c177c1287d67bb3936c7acc2fde7a98c0657a32935a7a2269da7a1a3cad79bc3e82798ab2f4797ec6d17976ef167910669b78f482777891b1e478734632784a37a477c76e4b779a8f9a776f5179772d50a876ec036776583ef0764d3db576158052760b20f2758c4baf7535c06e75300ff774e4160d74391d8f7370aa5872d87a3471fe05ed71b8b9ee71ad4054711aed5170dba5827086eda0706fc19e70259ab4701c39856ff14a9a
  | 6, 7 => 0x92c42ceb9291bd31924ad8ac923784189223dc8591fd9dd791d7069f9180cfe59129b3918f648a5d8e8f081c8e348ce58e26e5f78e14f3748d5a4cea8ce6acb38c8a602e8c4dc6a98c0b847c8bea21d78b866bf28b6e36028b34a47b8b047cde8afd75c28af32bff8ae435ad8a7a9db88a58178c8a519ddb8a0a542789f2d53c89cec5d1890cd2e588fcfe5588d133a7888a4536880cdd5b87f329e787f05116879289638779fbe087475200872bfec9862eae4f861497468604fe9385d6dadd85a4a126859f123d8577d8858523266884fccbd184bd5b55849fcae684952cea82f9f12e82e41c9182d256fe8277192481f06d12819b4b088182b75981414c05
  | 6, 8 => 0xa5c26085a5ac5fb9a54674b0a51dfaf1a4e102aba4c3d7bca4bc745ba406231da3f6d802a3e292d5a3bbbadca3a74f86a35a4b36a34fd1cea3257d31a2dee76ea2c78c72a2b12677a2aec48fa296fa28a264fc7ba1de28c2a14b3ead9f67cab99f6427a59f2064d99efdaaf79eca4b0d9ea165819e31fd9a9e2dbe589dd91c739dccd3d09d6407ef9d1ecbc39cd00f1e9c224ca49c029e899bd345fc9b5bb1f19b5a8a139b52b2589b5181319b27740c9aa6da719a3c860299f6f204992c9f8b98b5e8a79857e7cc977621a497680ef196bc370a958263799522500394759ec39460030e93d611bd934f2dc4934c35989309a0c392f9ae4292f6b09392db9ffa
  | 6, 9 => 0xb4576ebcb44ffd55b40a363cb4081b57b3ed3d8fb3b8f888b34b2de9b324fe99b2a179deb2a00218b244fabcb2295fe2b0b62913b06afc6db02b92c1b0167aacafedb434afecda51af7e4e4baf5aa227af197be6aeb1faadae7a07f8ae651889ae3841bcadce3011adcd0863adc5e519ad81abe0ad5bbfd9ad40cc1bad2c0b55ad1a0d32ad171ceeacbd3eedac9e215dac637b96ac4ae724ac142108ac12c789abe61769abb4f5adabb1a6e8ab42051eab3a3f82ab253e7aaaf860f8aab60831aa68810faa4ba25ea9bca928a940276aa8fc3611a8cc5a0fa8aa53eba89a1b07a8255610a7b2ffc7a76b4f4da6e386d1a6bf7766a677fb8ba6768364a5da4240
  | 6, 10 => 0xc52d6e65c4fd7d28c4a34fb4c484c5f5c45ac750c406c3f6c3a85e1ec3409628c3248b03c2d474bfc29d9c4ec25748e3c1fd94bec1f7f2dcc1438dfbc0c020cbc0aefa8cc060a091c00bab3abff60233bfb9dd08bfb4dfb5bf61e8f5bf3fcb31bebd2cbbbeb94159be93f34abe3bf042bd9c56e8bd31a824bcf80b4bbcecec10bc8b9d4cbc11166ebbe6ca6fbb9554cdbb2c83cfbab579b5ba39020eba31685fb9ce2fa6b9b91572b92f5c87b80a3c48b792a617b75e26bbb749d50ab73c469db6f1867ab6dc7f86b6c22164b6b24ed4b63bc650b6187b80b5ed3c51b5a0c1abb58fee69b53b688ab533f09fb4f26a23b4c8726fb4be85ccb45f1edeb45dd411
  | 6, 11 => 0xd8326b5dd8078597d800e118d7fe104bd7eecd68d72af889d6d828a2d67e68c5d666a11bd5e9551cd59bfc3bd51552b6d4d98ad4d45296d2d43a869fd3f3e417d3ca8f6fd2b65212d29d8d76d23889ebd214e2d1d1256833d03db7cad02ede41d000bef7cfa9f353cf93d6a0cf6ae6fbcf16e621cf0466b0cefa0b6acef233afce8e225cce6a62a9cdef7705cdb5173bcd9720e3cd56adafcd029b64cd0101bccc5529d5cc43ba15cb5b9707cb079048cad7f953ca2c216cca011952c9e6e84dc955416bc933bb65c92eff1fc91ee96ac8bf4a13c8a2587dc89b3aa8c8897092c85246a6c7e9128dc7d9c888c6fa342cc6c08787c6bcc5edc610ee06c576664e
  | 6, 12 => 0xec41d777ebf6128debed4b1aebd12c0feb9e1ad9eb813c55eb1a9bc8ea7e1bbfea70387aea3b5d21e9d243d8e9c4d5cfe9bd95f2e9b624cde9827d08e95e0499e918fde8e8d6a521e89ec6b2e82f92fee7d82b47e6163fdce5da922be542f83be3963e6de3879866e34e74c9e2c342a1e27a972be247ad99e219894fe1d78511e1c1513be19e1548e17ef874e164f719e12b8cdfe0e97a9be0b0c46fe05f7a46e0551cf8e017b384df9bd708df8e4de3defebfc0ddecd9b0dde79403dd8b140bdd580b4fdd4101c9dc33be76dc240b61dbe1a6e5db3264eddb2c04c2daba50fada383ba1d9a8cf76d97f6913d96efa81d96a2915d8db471fd8bdf00cd83420de
  | 6, 13 => 0xfd6e64c1fd03f230fc5ecb6afc02cecffbf1c7fdfba0428cfb964055fad792e2fad3ffe0facfb439fac5e212fa99b34efa9321d7fa8559f5fa0bebf0f9f5fb7ff9eddb67f9e348d9f99e0efaf9668c91f94426f2f93770f2f914bcf6f8dd8f70f794c018f760f6a9f7235527f6b5bc52f6a701aef65e2a99f61649e1f6019973f5ece40cf585ad9ef52ebca3f524d273f4fbad49f421cbc3f4121eaef3c7c120f3ad4233f361f2c7f35752b0f30425ecf2ab5983f2a43569f2962ebaf1dfc445f1deac57f1b74c4bf0ffaaaef0d41a31efa703a7ef9917deef6847e7eeb6c0aeee3b827cee108515edf3b601ed36436aed2e695fed14e65eec9c2465ec9aa4e8
  | 6, 14 => 0xff99db15ff7df0b5ff4ea4d4ff4be028ff49e5b7ff3a2dc7ff2ee50eff0d80a2fe777aaafe6faf54fe2c1ca4fdf4a2a0fdaefc54fd93ab53
  | 7, 0 => 0x168319a41658ec56159b56a615303b8814c25be7147be17a1444561114352eb4141f8fdd140ddc3213ec0a3313b478a2134220d911f546a611c9fc59108cbea2106602d20f88aeee0edcd7070ed48efb0ecd7e060eccb7400e62c7b30e56808d0de1f81f0dd0f89d0db6ae630db3a33c0d4e01930d359d660d31a8270cf973980c11c00d0b8bbf6b0b5d6d290ae213d90a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806fed3e006d33f7406c8af810670b57b0626d8910544cdf605152b6504b0d4b10499b2c1046cf47e0451cc9a0402104d03a5f4b302fbbdeb02f5fddb02c7e1c601dd076b01c0cf2f00f26ece002f4827
  | 7, 1 => 0x2ad2a9b42aa9504829f7564d29b5cb38292e66d928f2496d28a5bcb42880e0ed280c081527c93ad126c74c0626b6092925720095250869ae24f1d90e24c4815c24bad1af242a74e0241a19e722f2b39022ce1c66225227cd2232fccd21f40ce0216845b4213fea01212bd53220c3fe2c20bd10b42039fdd7201138cd1f601c511f18d2c61ed943511eb180c41de285f71da3c2791d26fbc01d0c61251c7f660e1c1160c61c02e4e51bd38e271bb0c3a11b9b06e31b96e8611b6588df1ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be17c2485d1780280516ed244d169ad4dc
  | 7, 2 => 0x3eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73cc117773ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93b41294f3aefec363a9cdd1a3a36cad53a2919be395780d43913ae5c38f32a203889bf72386dc67538495668381d549c37f14df1376a4f693661bf2535db2393358f846f35895b0434d1c21a34bd92e333ac49493387c5c4335a9b0e33513a60332ee49d32b9d01931c32ec331b30d7c31701ec5315f0dca313507a630c2219f30b17a1b30a941483092a0e2300c253e2ffd69612ff00c9c2f57be142f1086872ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482b3beed92ad82ba3
  | 7, 3 => 0x5264f3015169512f5166de985164663951529dc450c1bb7d509f8ca3509cfade50429db55015e3964fb0e21d4f85907a4f2308104f1c75a54eb1e7524def43ed4d2f3c8a4d2885244cd3f7294cae6cf64c9baf514c8d80f44c8364a34c50a0f34c1021324c02950f4b36c4a04b0d465449d837ae49c137dd48be36e948a30f48485c142b47f7376147e5621747c09368477294e6470ecdb246f3f1d646e757da46cd9c504621c46945d1eda14541e848452bb7f64514c0b444efaef644aae862448b58424488eff643cfd022432830454323f83b42a809fe4298d5fc417604ab409f8ab4408d4406407b06a44027bccd3ff9d5ab3fe16c1f3fd89f2f3ef2c930
  | 7, 4 => 0x6afb3f026ad542766a75398c69da458569904ec969415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206448c29f6438425e63ff7f4763d8096f62df652162a89ff762615f4b62125aeb6107040460c081b7608a602b6014a9d06013f4555fecffb25faaa4325ed2ab605df820a75db7a25f5d3edab75d017f515cfc81f05b8b47325b1760205a910ab55a0f56b158bcfd2357c46348571071d556713ef9563a3637560409b255fdc57d55bf66c7555e780a54bb1162545c920b5391b86c538ed0be537f76e65310cae852b2351452652dd5
  | 7, 5 => 0x842625b584135e9584013fe783f3378c83b31a7d83490ab08302b3d682843189824f20f6824ebd7681f06d128130b34b8128f3f380cebde180b185228077f719804dee4d7f2d59fd7dd7bdf57db0481d7c42909f7c3a52057b7c8fb07ac3e1087a98c0657a6d1da77a5ac63379ff8fe979fc07f6795af53878e4f5a278ba6f2e7858dcaa77cbd182776f5179776a85b4773a3b4c770282c076abcfae768e6365764d3db575a3370774e4160d748bed82742cc55d739f2b397278be2071e3fb2171cfa26f71cce639717e297e711403f870f150466f7a8d556f36b6b86ee55b736e13b8366d7b8cdc6d5d4dc16cb455396c96dad26c33a3606bf88c416bbf6b7e
  | 7, 6 => 0x9a7f96a99a31aaa699d4553f9972845b98fd6fd7988b180e9839f57d98210bea97e41072967edfc8966e67f095feb81b956af0e495546bd09549597394ea215094dbd1b494acc9529492ddb29460030e9437159c941af691935864a69353153f92c42ceb92a935379244de839242763790dec3a290943691906c6bd9902d5b0c8f8b65ae8f0950aa8ed4acb68e6a85208d8425078cac4f718c0b847c8b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a7a9a9d895dd9a188c8f86088ad1ada889ee77a8863d05b878389bf872e52158726336286b04c3f868acfaf861a5c8185db428985b3ccb1859d96c6857f3777852f6aa28507f4ca84fccbd184d2c175
  | 7, 7 => 0xb03b1c5fb0049811af99e6ccaf359018af0a244eaeaf7316ae3841bcae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96abb1a6e8aba7945fab7128a0aad9bca3aabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca837e8f9a7de7870a77db8c7a6bea662a64e8b36a6183f77a5ef21d7a5dd0329a5c07eeda54349f0a42a80b8a4234630a3ac4ce7a37ea8d1a32c9765a304b735a258df4ea1f4e361a185d949a10a5eb9a0c6aa12a039bc45a022680c9e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad8
  | 7, 8 => 0xc8a2587dc8357a45c82a4e78c7abb727c77e7691c68acfd0c66c1ee5c629c73fc5ca4838c58557c3c5825014c4cca2acc3753fb4c3254894c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0a94172c060a091c02871dec026c9e4bf75efa6bebd2cbbbebc9721bead66f1be769f18be620e8cbd15572dbc1d1430bb70a784bb5f66ffbaf2a1aebab4727aba47a138ba2b822dba11faf3b9653685b9534e08b8db3bf4b8b93da7b7f96484b7794bf6b749d50ab6498d71b63bc650b5e0fc76b5c668b8b58fee69b5111350b49043bcb4659c05b40748eeb34b2de9b275c1e6b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b084e60e
  | 7, 9 => 0xdf1c1212df1b03fdde53bb01ddb2f137ddaadc85dd44ebefdd3b2710dd09d483dcf66048dccedae9dc851221dc5b1b28dc06615adb7c6105db3264eddb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da5a94e6da067d68d98ea32ed982c8fbd80e38fad7fdd228d7fb8f7bd7c3a15ed6363344d5f72ec6d4b5a9d7d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed15e3226d11892ced111535ad0c9d227d0bc3a17d0657b73cff609b7cf352890cedaf033ce8e225cce16f6e3cdef810bcdef7705cd52d7cdcbd6d1cbcbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc98e47ffc972257ac90dcec6c8e27018
  | 7, 10 => 0xf3caa704f3c7c120f3181916f303c3f4f2feec90f1dccc71f0e79e0ef04782b3f0457ffeefb5a3deef2e9b0feeca28f2ee9b0dd6ee82c328ee18b783ee12c54dedacebaced95a377ed6973f8ed36436aece046c1ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aebc5bbfbeb5f51f7eb500845eb406b8feace13c6eac36ef1eab44034ea7e1bbfea5d0618e9e3dfc4e9d243d8e9a376e3e9877a69e9430aa7e8dba282e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e44ff14fe4386609e3963e6de27a972be2760958e1f09bdde1edd638e183f5d5e173acfee010dfbadfb8f64bdf8e4de3
  | 7, 11 => 0xffb3f673ff18459fff123350ff0a3806fee73185fee14d72febb539efe777aaafdf4a2a0fda9c5a0fd76da79fd2dc956fd1304b1fcd4c3e5fc4e4806fbc9cfcffbadfa39fb6d2ecffab21684faa3a2ccfa359d84f9a8b337f92dd199f8ec2452f8037aa5f75ba0adf61649e1f5b500def56a71faf542c7dcf4720bf3f46969da
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc000000000000000000000000000000000000000000000000fffcffccf0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000f0f0f000f0f0c000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0x8888888888888888000000000000000000000000000000000000000000000000ffaaff00aaaa0000000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000eeaaeeaacc00cc00
  | 0, 2 => 0xc3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffffccffff0000000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 0, 3 => 0xa8a8a8a8a8a8a8a80000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 4 => 0x7777777777777777000000000000000000000000000000000000000000000000aaaa8800aaaa88000000000000000000000000000000000000000000000000003333333333ff33ff000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff0000ff0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0
  | 0, 5 => 0x5757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000fcccfccc00000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000cc33cc33cc33cc330000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000f800f800f800f800000000000000000000000000000000000000000000000000eeee0000eeee0000
  | 0, 6 => 0xffccffcccc00cc00000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ff88ff88000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 7 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a0000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000eecceecc00000000000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000000000ff00ff00ff00ff
  | 0, 8 => 0xffffccccffffcc000000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000fafafafa0000000000000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000aa88aa88aa88aa88
  | 0, 9 => 0x33cc33cc33cc33cc000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000f0f0c000f0f0c000000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000fcf0cc00fcf0cc00000000000000000000000000000000000000000000000000ffff00000000ffff
  | 0, 10 => 0xffaaaaaaff0000000000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000aa88aa8800000000000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f
  | 0, 11 => 0xaa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000a8a8a8a800000000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000ff00ff0000ff00ff00000000000000000000000000000000000000000000000055aa55aa55aa55aa000000000000000000000000000000000000000000000000ffffff00ffffff00
  | 0, 12 => 0xcccccccc33333333000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000a0a00000a0a0000000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000a8a80000a8a80000000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000ffffff00ffffcc00
  | 0, 13 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000ffffcc00ffffcc0000000000000000000000000000000000000000000000000000330033ffffffff00000000000000000000000000000000000000000000000000ff00ff33ff33ff000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 0, 14 => 0xcdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000333333333333333300000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0
  | 0, 15 => 0xcccccc88cccccc88000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8
  | 1, 0 => 0x5555ffff5555ffff000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffff0f0fffff0000
  | 1, 1 => 0xcfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffffff00cc00000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a000000000000000000000000000000000000000000000000055555555ffffffff
  | 1, 2 => 0x555500005555000000000000000000000000000000000000000000000000ffff5050ffff5050000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ffff5500ffff5500
  | 1, 3 => 0xff00ee00ff00ee00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffffffffcccccccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ffffffff50505050000000000000000000000000000000000000000000000000fff0ff00f0f00000
  | 1, 4 => 0xaaaaaa00aaaa0000000000000000000000000000000000000000000000000000ffffffff1111111100000000000000000000000000000000000000000000000033333333330033000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000f0f05050f0f05050000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000000000000000fafafafa
  | 1, 5 => 0xfe00fe00fe00fe00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000000f0fffff0f0fffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000ff33ff00ff33ff00
  | 1, 6 => 0xffff0000aaaa000000000000000000000000000000000000000000000000ff0fff0fff00ff00000000000000000000000000000000000000000000000000aaffaaff000000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000ffaa0000ffaa000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000ffffffffaaaaaaaa0000000000000000000000000000000000000000000000003377337733773377
  | 1, 7 => 0xffccffccff00ff00000000000000000000000000000000000000000000000000afafafaf000000000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffff0c0cffff0c0c0000000000000000000000000000000000000000000000000fff0fff0fff0fff
  | 1, 8 => 0xff0fff0fff0fff0f000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000f5f55555f5f55555000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000aaaaaaaaaa000000
  | 1, 9 => 0xf5f5f5f5f5f5f5f500000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055000000000000000000000000000000000000000000000000ffff0000f0f00000
  | 1, 10 => 0xf5f50000f5f50000000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ffff0f00ffff0f000000000000000000000000000000000000000000000000005050f0f05050f0f00000000000000000000000000000000000000000000000000000eeee0000eeee
  | 1, 11 => 0x33ff000033ff000000000000000000000000000000000000000000000000ffff0a0affff0a0a000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfcccccf0f00000000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000000000000033ff33ff
  | 1, 12 => 0xffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc
  | 1, 13 => 0xffff1111ffff1111000000000000000000000000000000000000000000000000fafa0000f0f000000000000000000000000000000000000000000000000000000f0f0f000f0f0f00000000000000000000000000000000000000000000000000fffff0f0fffff0f00000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303
  | 1, 14 => 0xf0f00000ffffffff000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000afaf0f0fafaf0f0f000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000000033330000ffff
  | 1, 15 => 0xaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ee00ee00cc00cc00000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ffff0303ffff0303000000000000000000000000000000000000000000000000000000000f0f0f0f
  | 2, 0 => 0xaaff0000aaff00000000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 2, 1 => 0xffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000faaafaaafaaafaaa
  | 2, 2 => 0xf0fff0ff000000000000000000000000000000000000000000000000000000000000fcfc0000fcfc000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f3f30000f3f3000000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000fcccfcccfcccfccc
  | 2, 3 => 0xa0a00000a0a0000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000ffffffff0000555500000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000000000000f0fffff
  | 2, 4 => 0xff000000ff0000000000000000000000000000000000000000000000000000ff00ff00ff33ff3300000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ccccccccccc0ccc00000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa
  | 2, 5 => 0x55555555000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 2, 6 => 0x5500550055005500000000000000000000000000000000000000000000000000ffffffff55005500000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000f0a0f000f0a0f000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8
  | 2, 7 => 0x5454545454545454000000000000000000000000000000000000000000000000ffff0000ffff0f0f00000000000000000000000000000000000000000000000003ff03ff03ff03ff000000000000000000000000000000000000000000000000f0f0c0c0f0f00000000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000ffff0055ffff0055000000000000000000000000000000000000000000000000eeeeccccaaaa0000000000000000000000000000000000000000000000000000ff55ff55ff55ff55
  | 2, 8 => 0xffff0000f0f0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000afaf0000afaf0000000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 2, 9 => 0xffffff000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffff5555ffff0000000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 2, 10 => 0x303030303030303000000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000f0f0fff0f0f0fff00000000000000000000000000000000000000000000000000fc00fc00fc00fc000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f0ff0000f0ff0000000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 2, 11 => 0xfafaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000ccddccddccddccdd000000000000000000000000000000000000000000000000f0f0f000f0f0000000000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3
  | 2, 12 => 0xf0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0f000f0000000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000ffffffffc000c0000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000000333300003333
  | 2, 13 => 0x333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000bbbb0000bbbb0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ffff5f5fffff5f5f000000000000000000000000000000000000000000000000fc00fc00cc00cc00000000000000000000000000000000000000000000000000f0a00000f0a00000000000000000000000000000000000000000000000000000cccccccccccccc00
  | 2, 14 => 0xe0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333
  | 2, 15 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 3, 0 => 0xffffffffaaaa00000000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffffffcccc0000
  | 3, 1 => 0xffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 3, 2 => 0xcccccccc0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa00000000000000000000000000000000000000000000000000000000ff00ff00
  | 3, 3 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fffafffafffafffa
  | 3, 4 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0
  | 3, 5 => 0xfffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffffaa00aa0000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 3, 6 => 0xffffffffffccffcc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffff0fffffff0
  | 3, 7 => 0xff00ff00aa00aa00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000c000c000c000c000
  | 3, 8 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffffffccffffffcc
  | 3, 9 => 0xffffcccccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x70141a0040602c14040028281208038014000602810008000180802004
  | 5, 0, 0 => 0x900a0d000794000c118140e005088141408038018000c0c0440e225000602805020854000c088803e1e500030220a0e075400030282802005000440a1c0d8694000c08814320050003030110b801400160a0140800500054220506801400140282808005000302612038014000c08828200f5
  | 5, 0, 1 => 0x60222e038014000c088080e005060601605020018001816814080050003030110803d4001402810001a500030222c1007d4000c0c014560050003030110f8a94000c148280e0050003022100d03d4000c088a0200f50003030110809d400180181402215000440a070d899400181201400255
  | 5, 0, 2 => 0x300a281d03d400181c81c361d50003030200f8e14001808880361f5000606e05020014000c0c0440e365000306a051a0cd40018088803e325000606205020014000c0c044381d5000182205038014000c08870341d50000c0a0100069400181203400305000303011100bd4140903810001b6
  | 5, 0, 3 => 0x301409068014001402810001e50003030110e1194000c088401e1e500030300700115400110281c881a50006022430e075400180a0140042500060823f038cd4000c0281034405000607e070d8cd400110281c363e5000303011078f540018028f008005000302205038ed4000c028e8340f5
  | 5, 0, 4 => 0x1482212038014001808944401f5000302250038014000c0c014004f5001389a090380140024028281a00500030304c1007d4184b0481c0800600030221c0e8794000302804001e500060220503929400390281c361a5000309209038014000c08828401f50012022050380140047120141a005
  | 5, 0, 5 => 0x6022200f9754005c050240e0050003022200d07d40018088401e3250003030112d83d40018018040030500060b405038014000c0c0140e59500160ae05038014000c0c0440a56500060aa050680140018120141a215000602804000c14000c0c1500e00506044160a03801800180281000535
  | 5, 0, 6 => 0x60221c0d8754000c088703a6550003030390e0754000c0c0440a64500060221c0e8c94000c0c0443a635000440e1b1f0c14000c088803e625000303011308754000c0c044401f5000900a0d00069400600181402005000303010078e14001808840360f50003030050397d4000c0c044005e5
  | 5, 0, 7 => 0x300602038014000c0c0e8200f50013822120380140018018141a005000600a04001b54001802804006c500060226b0803d4180a04810000f60006012070d9a940069070140e0050003022680e0754000c028d03433500030303f1a0cd4001808814ce00500030301c0e8e14000c08840cc0f5
  | 5, 0, 8 => 0x3005048200e006000608639038754006e0a01408005
  | 6, 0, 0 => 0x300a0a001d070c000606022053b8018001102828001b3a3000ec110281c001a60003022053a8681ec0006060e2070e8e18004e088280e001830001811029d4500f60006022710386c3ac00061c80a07000e18000c089c40e1d32b000301102800e8736001c822050380036c0006060e2390387580018088140e1f2eb000e0113781c001e6
  | 6, 0, 1 => 0x3102110281c00c00062002207000c180011029ac50070030002205038843c326000303011029fc00c00060609805038858000c089c4d0070eb000187e088140e216001c0301137800e8c0006044fa20000798000c390440e003e3000187b088140e00600060a24c0281c00c0006160f405038858000c3c8140e330f30001818088140e786
  | 6, 0, 2 => 0x6022030280400c000c0140e00440e18000c088140e8710b000ec18088140e006000303011029d41ec00060602286100018000c0c2140a00213000188408815060060020830110281c00c00060440a070f9898000c0a8440a0710b0440a0a03810001b7000303079028cce8c00060440a4b038018000c0c0440a070fb00022053581c001a6
  | 6, 0, 3 => 0x3006050380034c00062402205038858000c028e80e000d3000b8110281c001e6000303011478011cc0006014503a038018001408814140700300018184681c008c6001a430030281c00c00060600a070022d8008a0c0440a07003000180503884701e60006022510281c42c00088140e1b1087980018088144274193000181808a240e006
  | 6, 0, 4 => 0x3130110281c00c00088280e00180c980018218e40a07003000181802884e8386001d830110281c36c00060440a070d25d800180881436213a30001896088140e0060025528110380060c000c0440a0d000c980018088140e0049b00124180281c00386000303011038007ac0006044001a3a0c18000c088140e2148b000a4180281c00386
  | 6, 0, 5 => 0x30309f0281c00c00060613c05020018000c0c2740a040030001811050fc0e00600030222c02800e8c004e0600a01000e18000c0881400744db0001811468280e00600030309a0281c00c002e0602205001d18000c0c044200007b00030430281c00386000302207000c03cc0c37014120702001c000c238440a070030013218088140e006
  | 6, 0, 6 => 0x301407000c070c00060600605038018000c0c0440a0052b0002243340140e0060004414070006c60c00060600a3a03801800760c0440a075230001818518140e0060003022055101c00c00060600a0d000e18000c508441207003000183508814007460006022050680036c000c0440e00181cd80018088140e005030001811050240e006
  | 6, 0, 7 => 0x3022050388556c000606022aa038018000c089f45820003000181802aa40e00600138301102800e8c00060440e001f0c18004e028280e001c3030300903810001d70003030113e80054c00060615005001d181805050240e04003800181808800e8306000310a05020003cc00060440a070029d8000c370440a070030014c18088140e006
  | 6, 0, 8 => 0x30220503ac834c00588440a070d8798000c0c0440a005830001818578140e0060003030115701c00c003b0440a0710879800690a8440a070030001818088155a006000303079038cc60c00061ec2205109d1800180a0440a0710b00022050386c343360003098050380034c000621022ac000c1800690c0900a0d00300018791a8140e336
  | 6, 0, 9 => 0x3022051401c42c0006060223f038858000c0c2d80e00183000ec18088144274600044a2050380034c0008814001a3a0c9800180281d6a001c300018110501c00b460003030110e0003ac00060440a07002cd8000c088141434003000181808a180e1d60003022050507000c000c0440e21180c98009c0c0440a0d003000187208800e8306
  | 6, 0, 10 => 0x303007108c070c000c2e81207000c98000c089e8240700300030110386c42306000440a070007864c00062e422050380180011388140e1b0d30001818028241a00600030220a0380170c005886022050d9d18000c088480e000f300018110281c00b7600030304c0281c00c00060440a070d0858000c088400e000f30001872088280e006
  | 6, 0, 11 => 0x307205038003cc000c0440a07003018000c0c2fc0a0400300018111601c0030600030301108000e8c000c0440ebe000c1800954a0140e001c300018180881400bd6000302207000c136c002e0602207000c18000c0280034741c300018180481c006a6000440a000d868e8c0006044e20a03875800bc0c0440a07003000181802aec0e006
  | 6, 0, 12 => 0x3030c70380168c002e0610a0502001800c60c0140e0062b0001811620140e2160003030110281c42c0006060220503b0d8000c0281c00380f300030ba0481c001b6000440a070006c3cc000c0440a003a0c98000c1a8440e001830001811610280e0060030430110281c00c00060602212001d18000c0c0440a200fb0000a0a0380070326
  | 6, 0, 13 => 0x440a0a0380110c00270602207000c18000c0881400653a3000181808814382160001414070006c70c00420440aac000c98000c0c0e40a003a300018180281d96ca6000303005038cd92c00063202205001d18000c088140e0048b000000c0c044200f50003120110281c00c00208440a07000798181808814081d07b80030050380070736
  | 6, 0, 14 => 0x27030030280400c0027210220503801800700c1bc0e001c3000187b0881c423060003030850200060c00060441207002ad80018089f44000193000d2240281c001e60000030140281000a00060600a003a0e18000c0c0440a0766300030790281c663260006022050006ce8c000611c2205068018007064044de0700300018180881468216
  | 6, 0, 15 => 0x35030110281c00c00348604805001d1800920881414070030001818698140e00600060f2050386c66c00063482205038018000c390440a0710b000188402ab00038600030220503801a2c00060440a07003418000c089a00a003a3001081102ab0001b60005022050380034c000606022cf03b398000c3d8440a0766b00030410881400746
  | 6, 1, 0 => 0x27022050500400c00060600a3a0003d8000c0c36812070030003005038847032600060f2410281c66c000606022d9038018001121814140700300030110281c00d86001d830110388460c000881c001a180c98000c08b5c0a0710b000181808815ac00600030307d1000070c000606022d50380180018089f440000db00018110282842746
  | 6, 1, 1 => 0x13822dd0281c00c000601c001a180e18000c26828120700300022070006c3430600030f61102800e8c000003030110e075400000c00c0a01002800222c0281c00326000440a070026c64c00060440a0a068018000c08b700a070030303011058140e0070003022050387c3cc00060447e0700069800b10c0440e1b183000181102b6c0e006
  | 6, 1, 2 => 0x440a070006d36c002e0602205008018001808815c2003a30001811248140e0060003030057001000c000c0440e00180c98000c0c0440a1f3a300018110281c00df600060220503a2042c0c028240e0400069c000c0c014080020300030050386c4238600031bc110380060c001a8440a07000c980076088140e000f30001811029d41e1e6
  | 6, 1, 3 => 0x14830110281c42c0008814d607000798000c0c0447e07003000a458088140e006000d422050380036c003b0602205001d18000c42044240700300018e5088280e0060003058050380070c0006045c80a038018000c0c044401d07b000181808815c6006000300a07000e136c00088b00a070006d8000c0c045c420003000b8180281c00386
  | 6, 1, 4 => 0x3030111f8d000c00208d42205038018000c0c01c00301c300018110281c00e960006022070006c60c003d8440a07108c9800184281408001930012418088140e2160003022070019460c00060602220003a18000c0c0e40e00183001ce92088140e1a60006022050401c00c00063202207000c18000c1a8140e001c3001cc18088140e006
  | 6, 1, 5 => 0x31d81105000e8c004e0602205008858004e0c0140e001c300030410881c0030600060220535800e8c00390440e00180c98004e268440a070030003011218140e21600060480503801d6c0c08814960702001c0018088140e00223000187a0281c00ea60003022051a00034c0c0c014120702001c000c0881438000d30001818089f4401f6
  | 6, 1, 6 => 0x1c822070006c60c0006044e2070d0758000c08b100a0700300018110501c423060003022003a0c03cc00348604807000c18000c3d8140e211c30001818088141a216000300605038003cc003d8440a070d885800184281408000db00018051d01c001e600031de110281c00c0006044d007000c180011770140e000db00018180881c00ed6
  | 6, 1, 7 => 0x17030050481c00c000604414f50380180005038003438193000186e088140074600030300302800e8c000606022051a0018000c0c01474003a30001818088143800600030220503bd000c00063cc2205001d18004e08814140710b00018180896c0e00600030300579001e2c00060440a07003c18000c3901c00301c300018110502400746
  | 6, 1, 8 => 0x302205038004cc00063e42205038018000c390440a0700300030113781c00f86000440a0a03800e6c00588600a070d8e18000c5d284120700300030110901c00326000440af70501c00c00061ec2207000c18000c5d02812070030001811160140e1f60006022100380064c002e060480503801800760c0140e211c3000181808bd80e006
  | 6, 1, 9 => 0x3030113a83c60c000c04424070006d800110281c006519300018a108814007460003030100380070c000c0e40a07000c980018088400e000db00190110281c0032600030220505000e8c000606022fc03801800110281c001a4430000a070006c343860003030113881c3ac000c015f6070006d800fa0c0440a0700300018180881c3e306
  | 6, 1, 10 => 0x30f2050501c66c00490440a07000698000c2c1e80a003a30001818088140f016000303011038803ec00060620005038018000c050240e0019b0001818088140eff60003030110281dfcc000c0140e001c0c98000c260140e000f300018187e8140e006000303011388703ac00060602407000e180070089bc1407003000ec180881c00306
  | 6, 1, 11 => 0x60226b0380060c00060140e00328e18000c0c04608070eb000187e088140074600030227d0508000c003b1ec2205038858000c0881434213a3000220503800366560004606050501c00c00089a00a07000c9800181c8140e000db00018c80281c003860003022050386880c0081060220503885800c8088140e000db0001818088140e2f6
  | 6, 1, 12 => 0x30d0390281c00c002e1b82205038018000c0c2e8120710b000b818018140e006000302205038843cc00060140f07000e18000c088140e00833001381102804001a6000440a0a0388464c00089440a070007980011218140e000d30002205001d03c326000600a070006c70c004aa502205038858000c0c0440b0507b00018182601400746
  | 6, 1, 13 => 0x440a000d9d03cc000606024070200180018088140e0086300030110281c370b60003030110280214c000c0440a07109cd8000c340140e001c30001811028010e7460006048050383400c000642422050380180011340140e000db000181102834001a60006082050380070c00060621005038cd8000c3d8440a070d300018150881400746
  | 6, 1, 14 => 0x25430110283400c00270441409038018000c0c0440a213a3000186e0881c003060003022103301c00c00060600607000c18000c738440a1a3a30001818868140e006000300a0a0388470c003d8440a07000c98000c0c0e80e001830001805001d0701e600030307d2608000c000881414070d8858000c798440e0018300030112881400746
  | 6, 1, 15 => 0x3030110283400c00380602314038018007b088140e000db0003011218143800600030231302800e8c0c0c01412040003dc000c420440aac10b00018110501c011260003030113a8401ec000c0440a070f8c98000c888440a07003000181102800e8916001c030113781c42c002e0440a0a038018000c0c4400a04003000190f08814010e6
  | 6, 2, 0 => 0x60226b0801c00c000881414070046180018088900a0d00300018180281c3e3860006022050386c3ec00062842207000c18000c0c044fa2010b0001818268240e00600030220a0380060c000c45c0a07000e18001808814ea0f19300018110281c0116600060227d2888000c00060601207004558000c3d8140e001c3000186e4281408006
  | 6, 2, 1 => 0x3030790281e34c00060440e1a108c18000c0c4640a0700300018180a01408006002c5e6110281c36c00760441407000c9800182b8440a0700300018583d01c00306001d830050380070c00060600a75078e18000c42814140400300030113890c0e1d60006022053a86c1ec000a0440a07000798000c3000c0a07003000182c260140e006
  | 6, 2, 2 => 0x302a110380060c002e0602205038858000c088140e008f300018181d0400e0060004414090380064c0008944580503801800180a0440a003a30002207000c03c3260003172110380060c00060440a003a2ad8011d0c0440a070030001811430280e0060003030050380238c00060609807000c180094088140e008db000187e0881c00306
  | 6, 2, 3 => 0x1b822050380064c00060440a070048580018018140e0019300018ba0481c001a60003022070021c60c000606022059001d80018028e80e0019300018ec0501c0038600030222c0281c42c00798440a07000c98007608814140710b00018111f81c001e6003b0220a0380036c00060440a0710a6d8000c088140e008fb00030053581c00386
  | 6, 2, 4 => 0x3014090380070c000606022710391980011050240e000db000181808814200f60003030110388460c00060602323038018000c468280e001c30001818088164400600031ce110386860c00088140e000d1cd8000c0380060380f300030112881c00306000440e000d8c03cc00588440a0a0386d8001808800e8301930001835088140e216
  | 6, 2, 5 => 0x1b822050380036c00348301409038018004e0c0440a0710b00030030281c001b6000303005038024ac002716022050380180018028e80e000db0001811050400e00600031e6050380070c003b1ec2205038018000c08814001a3a300030110281c01246003cc22050380036c00060440e00182458000c0881450003a30001818088fc00746
  | 6, 2, 6 => 0x3030850281042c00060625a090380180018088140e1b35300142110281c003260025658110281c00c00060625605004a98000c0c000e8301c300018180281c01296000440a0a0380064c000c044001b3a0c180070089bc0e000d3000186e0281c00386000325005038024ec0006044240a038018000c0c4980a07003000181808880001f6
  | 6, 2, 7 => 0x30b07a0901c00c00061c82207108c18000c0c0440a07993000181102870001e60003072050501c00c000c0440a070dcc580018088140e0039b00018790281c3433600030301102cc000c000c0440a070dcbd8000c088140e0097300018183c8fc0e3360003030ba0481c00c0c0881414040003dc000c070440a07003000181802c140e336
  | 6, 2, 8 => 0x30b0550281c00c00060440b3903801800d40c0440e0018300142110281c001b6000300a0a0380070c0006062700503cdd801360c0440a0710b00018181c81c001d6000440a0a0380036c00060626a0503801800583d0140e0019300018d20881c0030600030227d1000034c00060440a34000798000c088140f340d300018119981c001a6
  | 6, 2, 9 => 0x160f4050380036c00060440e00558c18000c0881678070030003011029d4d60f600030303f0380066c00060440a07000f98000c0c0140e0036300022050501c013b60010422050501c00c00060281207020018000c2c04c0a07003000304c0281c003260003274110281c00c00062840a07000e18000c0c0440a003a300022050386842326
  | 6, 2, 10 => 0x3030110801c42c0006060227d100018001808c0c0a07003000181808ccc0e006000327c110281c00c00061f80a07000e180018260140e000db000180503868423860003030790281c66c00088140e00438c9800110281c361a10b00030140881c00306001a448050501c00c00060600a07004f58000c089c40e1d0f3000181808814381d6
  | 6, 2, 11 => 0x610a140281000c00088140e00488c98000c0a8140e001c30001835088fc0e0060003286110281c42c000606022710e9d1801420c0440a0700300018183c8146833600030301103d0680c000c0440a07108c98000c390440a003a3000b8110281c001a60039c22050386864c00060602212038858000503800701e1930001818088140f3f6
  | 6, 2, 12 => 0x39c22050386c34c00060440a0732885800110281c00880f3000181103d100030600060a2050380070c00060440e000d0c1800050380036380f300018181c8140e216000600a003a0e064c00060445007000c18000c640440a0710b00018185d01c00b862e0600a090381000e00060140e00438e1800110281c001b43b0001818029d4740f6
  | 6, 2, 13 => 0x3022050380136c000c1042205038858005c0c0440a070030001949088140e0060003031480481c00c00060440a070051d80018029ac740700300018050380070916000440a070006d22c00060600a34000cd8000c0c0440a07a330001811028280e1f60003030050388470c000c0440a070d8858000c738140e1a1c30001884088168a006
  | 6, 2, 14 => 0x30301102d4000c00060440a213a07980018088140e00a7b000d218120140e216000001818088803ea00490440a0700079800180881400883a30001811340140e21600030301102d3a9ac000c014001b3a0e18000c4281408000d3000181808816994b60003294110281c42c000c0440a6f0680180076088141407003000181102828ea0f6
  | 6, 2, 15 => 0x6022050380230c0006060221c000c18000c0881de800183000ec110281c34216000303011a901c00c00065440a07000e18009c0881402000f30002205051ac0e00600148301102800e8c00088140e00558c98000c1a8440a3400300022430281c001e600030304c0281c3ec0034860aa05038018000c0c0440e0018300018150281c08006
  | 6, 3, 0 => 0x30300502002acc00088140e000daad800000c0900a0d0028003011218140074600030301103802aac00061ec2205038858000c0c2140a0400300162110281c361a600030300503802a8c000606022050009580095060442407003000181102834001e600030301102d4c00c000c0440ad60006d8000c0c044680018300124180881400746
  | 6, 3, 1 => 0x440a280380064c000604424070006980018088fc0e0019300018180281c01596004d830110281c00c000600c0a0a038018000c0c046b000abb0001805050e80e0060003022100380034c000c0500a07000e18000c088a0200700300018720881c003060601414070200066e00060140e00558e18000c0c0a40a070030003011288140e1f6
  | 6, 3, 2 => 0x440a280380036c000c0447e070006d8000c088240e0032b00018390281c001a600030301102b881ec00065742205038018004e0881414003a30003007000c070326001d830110281c42c00ae0602205001d18000c0c0440b5b0030001860088140e006000440a070006864c00060440b5a038018000c0882800741830010418088140e216
  | 6, 3, 3 => 0x31d8110501c42c00060602205308018000c0c04420070030001818088400e0f600030220556002c0c00063782205038018001808814d60710b0001805038003438600046be050501c00c00060600afb03801800110281c001b0d300018051401c003860003030118401c3ac00088140e1b0d03d8000c0c0fc0e001c30001818af0140e006
  | 6, 3, 4 => 0x1a448050380034c00b10602205038018000c0c0440a0031b00018180881c01616000302207108c03cc000650c220503801800180a0140e04003000181808816080f60c01412070200036e00208440a0700069800990c0440a0710b0001818088480e0060006022070022060c000c104223f038018000c4b0440a0710b00030070006c60386
  | 6, 3, 5 => 0x303011b381c00c00060600605038858000c0c046cc0700300124180881c003060003030051d01c42c00063cc2205038858000c08815440710b00018181c8140e0060003098050501c00c0006046ca0a03801800520c0440e0018300018180881c01646000303011b181c00c00060441409038858001808814680019300030110287000326
  | 6, 3, 6 => 0x6022051a00036c00060600a1c000e18000cb58440a07003000e4110281c0032600030316a0281c00c000c0440a1c0006d800180890c0e00183030220a0481c000f70003030390287000c00062e81207000798005c0c0440a0d003000181808884e830600030223fb481c00c00060602205b40018000c0c0140e001c3000186e088140e216
  | 6, 3, 7 => 0x3030110680060c000c0440a01005c9800112881414070030001818088141f716000440a0a001d064c00b80602205005bd80018088140e00b7300138180880400306000303011029d44ec000c044e2070e8c98000c08816da003a30001818028d00038600255281102800e8c004a0440a07005b180018088140e009db0002205038003c736
  | 6, 3, 8 => 0xc508440a0710b00018180881c381d60006006050380400c000c0502205020018000c088140e1a0fb0001811340143800600030301103802eec000c0440a07005d98000c08814140710b00018185d02400746000608211028d000c00060440a003a0798000c0c0440e1dbab002e8180881c01736
  | 7, 0, 0 => 0x3030110281e8a007000303138088140e0070003022050501c400070003022050501c000f700030301102800e96f700031ca18088140e0070003030ba0281c00387000303011720140e0070006174110281c001b7000303011840140e0070003030110281c013170025418110281c001e70003030110281c012f7001a4181808814007470003022053a81c001e7005c018180881400747
  | 7, 0, 1 => 0x3030110281c007370003030110380400307000303011bd0140e007000001818088140e1f6002c41818088140e217005e41818088140e00700254181808814007470003030110281c016c700032f018088140e007000303011029d400747000602205038006632700030220503810001e70003022050501c0032700031d8110281c001e700030301103880001d700000187b088140e006
  | 7, 0, 2 => 0x303079088140e2170003030050380066387000602205038003633700000ec18088140e00600030b0180881c0030700000181808814ea0f600030301102810007470003022050501c001b700031d818088140074700030220503800342170003030050380070f170003022240281c001e70003022dd028280e0070003022050481c001e70003030110281ef800700030237b028280e007
  | 7, 0, 3 => 0x6001818088140e007000003011029ac0e0060003030110281c014d700032fe18088140e00700030301112014007470006022050501c003270003030110282400747002701818018140e007000303011bf0140e0070006022710281c003270003030110281c00b27000310818088140e21700030b084088140e00700030301102800347470003030110281c42307000303011be8140e007
  | 7, 0, 4 => 0x3030110281e820070003030110281c015770003030711c8140e0070003030110281c402170003030ba028240e0070003030110281c680070003030110281c00eb70003030110281c002170003030110281c1e2170003030110281c38007000602205038003a32700031ce110281c001a700030301102bd40e0070000018ec088280e0060003030110281c017570003030116d0140e007
  | 7, 0, 5 => 0x302205038003a6570003030050381000337001a418180881c00307000001811050240e0060606022050481c08008002701811028280e007000330218088140e0070003030050501c003870003030710281c0038700030301103800603870006022050501c001b7000309a11028280e0070003030110281c42327000325818088140e0070006022710281c001b700000181103800601e6
  | 7, 0, 6 => 0x3030050481c0033700031ce18088140e0070003030050380070c570003030110281c362170003022050501c00747000330418088140e007001c03011029bc0e00700000181808800e8306000302271340140e00700000186e088140e0060003030110281c012a7000001818018140e006000303005038003a387000001818028e80e00600060220503800361d70000018f3088140e006
  | 7, 0, 7 => 0x31d8180881c003070003030110281c42a47002c418110281c001a7000001811028280e0060003030113e814400070003030110281c014b70016030110281c00327000602205c281c001b70006023840281c001b700030b018088480e0070025418180881c00307001701818088140e007000303183088140e0070017030110281c080070003030113a81c00307003181818088140e007
  | 7, 0, 8 => 0x3030110281c0027700030f2110281c001a70016030110281c001b7000331018088140e0070061c18110281c001a7000303079088fc0e0070003030110380034307000303005038040038700030301102c140e0070003030110281c0186700030309e088140e00700030309d088140e007001c018110281c001e70003030110381000307002541884088140e0070000018a1088140e006
  | 7, 0, 9 => 0x3030110281c009b7000002205038003c326001c018180881400747000001818260140e0060003108110281c001a70003030110281c0189700000187e088140e0060000018110281c34216002701818088140e2170003030111201c003070003022050380034307000310a110281c001e70003030110481c00307001381818088140e0070000018583d0140e00600030b0180281c00387
  | 7, 0, 10 => 0x6341818088140e0070000018110281c008760003030110281c0112700030220503880001a70003174a1088140e00700030220503800340f7001a430110281c003270003030850881400747000331818088140e007000001815088140e006000317411028280e0070003030110281c427470003030110281f160070006022050380070327002c41818088140e00700030318a088140e007
  | 7, 0, 11 => 0x6022053a81c00327000001818088140e2160003030110281c1a0070000018e7088140e1a600060220503800363870003030110281c0030700000180503800701e60003030113a8400e007001d81818088140e217000003011288140e00600000220503800361e600000301102800e8326000303079088140e0070027030110281c0200700030220503800343270061c1818088140e007
  | 7, 0, 12 => 0x3030110281c000f7000303011ac0140e00700000181802800e83860003022050501c0033700000301102800367460003030110380060b4700030220503800361a700030f618088140e2170025430110281c00327001a418180281c003870000018110281c00916000303079088146800700030b0180281c08007001a430110281c001b700030227d0281c001e7000310818088140e007
  | 7, 0, 13 => 0x30e4110281c003070025430110281c001b70003030057901c00387000331c18088140e007000303011430140e00700030301102ab00074700030301102a3c0e0070003030113e814007470003030053a81c003870006022053a81c001b700030e4180881c003070003022053781c001e700060220503810003270039d2418088140e0070003030110281c40007003b030110281c00327
  | 7, 0, 14 => 0x30300503810003870003030116e8140e007000303011bd8140e00700031d8180281c0038700030301102804080070003030ba088140e21700060220503810001b7000303011029bc007470063c1818088140e007003b030110281c001b70003030110281c008e70006022050481c003270003030bf088140e0070003030110281d0600700060220503800343270025418180281c00387
  | 7, 0, 15 => 0x6022050481c001b70027018110281c001a70000018110281c00ab60003030113881c001d700030308d0281c003870003030050380034387000303193088140e007001c018180881c00307006481818088140e00700060220503800361a7000302271028280e007000303011678140e21700030301102e440e0070003030110281c42ce7001a53818088140e0070003030110281c01907
  | 7, 1, 0 => 0x3030110281c6621700030220503800347470003030110281c014070003030110281c01977000303011028480e007000302205038003d967001a41818028240e0070003030850881c00307000303011028400e0070003022050501c001d7000003014088140e0060003030240281c00387000303195088140e0070003030050481c00387000332818088140e007005d018180881c00307
  | 7, 1, 1 => 0x6681818088140e007000003011038003630600030220503800421e70003030c70881c00307006641818088140e00700030227d160140e0070000018110281c001a600030312b088140e007000001811028a00e006002701818088140e007000001818088fc0e00600030304d088140e007000303198088140e0070003030110281c42cd70003030110281c011570000030110380060326
  | 7, 1, 2 => 0x3030110281c004070003030110281c019b700030300503b2c003870003030113d01400747000303011028280e217000303011388140e21700030b011028280e00700030301102800e81e700030301103ab0003070003030113e81c003070003030240281c080070003030110281c007470003030050481c080070003030110281c011a70003022050501c020070000018180380060386
  | 7, 1, 3 => 0x6741818088140e00700031ce110281c001e7001c030110281c00327000303011ce0140e007000001818088140e0060003030113781c0030700030300503800708c70003030110281c3a2170003108110281d5800700030301102b800e0070003030110281c00ca700030301102800e9577001d81818088140e007000303011028004274700030309408814007470006022053a9ac0e007
  | 7, 1, 4 => 0x30319f088140e007001c030110281c001b70003022050501c00387006781818088140e0070003030053a8e80e007001c018c8088140e007000610a110281c0032700030301102800e92a700000181808814680060003030110281c01607000001818088143800600030f618088140e0070003250180281c003870003174110281c001a70003030ba088240e0070003030113e81c40007
  | 7, 1, 5 => 0x30dc110281c080070003030ba088140e007000001811028280074600030220503800343370003030850281c0038700030312d088140e00700030301102800e94b7000610a110281c001b7000001818089c40e1d60003030110281c02217000001872088140e00600030301102880000f7001a41811028280e007000302205038003d867001c018180281c0038700031ce180881400747
  | 7, 1, 6 => 0x31d811028280e00700030301102d380e21700060220503ab00032700060227d0281c00327002541811028280e007002c418110281c001e7000302205038003c9b7000303011678140e0070000030050380070326000302205051d40e0070003030110281c00ce7000303079088140e337000302205038003d8970003031a1088140e00700030b018088140e21700030301102e800e007
  | 7, 1, 7 => 0x303011050240e00700030301103800423070003030940881c003070003022710281c001a700030220503800601e7002c4181808814007470003030110281c003370000030110281c0088600030f2110281c001e70003030113d01c0030700000300503800363860003030110281c00f1700030301103800601e70003022050501c080070003030110281c01a37006881818088140e007
  | 7, 1, 8 => 0x30220503800341d70003030110481c001d700030dc18088140e007000302224028280e00700030301102e900e007000302205050240e0070003030850281c080070003030110281c4238700030300503ab00038700030307d0281c003870003108110281c001e70003030110281c4337700060220503ab0001b700060227d0281c001b70000018110281c421e600030301103d0400307
  | 7, 1, 9 => 0x303011388140e007000303011029d40e21700031ce180881c00307000003011218140e006000302205038003c3270003108180881400747000001818088144274600030220503880001e7000302205038001e1e70003030053781c003870003031a5088140e00700030301102800e8307000012418088140e0060003030790881400747001a41818088140e21700000a418088140e006
  | 7, 1, 10 => 0x30220503800361e7000303011a40140e00700030301102800e83270000018110501c003060003030110281c001d70003030110281c3a0f7000303011388143800700030301102b880e007000001818088141a0060003030110288000747000303011028001e747000303011ac01400747002541818088140e2170006022050380064737002541858088140e0070000138180881402006
  | 7, 1, 11 => 0x3030113e8140e1f700030301102c100e0070003030790281c0033700030fc18088140e0070003030110281c3421700030b0110281c001a70003030110281f50007000009c11028280e0060003030110281c00e870003030110281e980070003030850881408007000334e18088140e0070003030110281c08217006981818088140e00700030220503804001a700031d818088140e217
  | 7, 1, 12 => 0x303011098140e007000302a18088140e00700060220503800423270003030112a8140e0070006022050380065a97000303011880140e00700030301102e140e007000303011c20140e00700060227a0281c0032700030301102d940e0070003030110280036747000303011120140e217000303011028240e2170003030110281c01347000602205038003c3270025430110281c02007
  | 7, 1, 13 => 0x30300503800423870003030940281c003870003022050380034387000602205038003621700030307a0281c0038700030b018088140e0070027018110281c001e700060227a0281c001b700030f235088140e00700030300503800701e700060220503800361e7006a81818088140e0070606022050481c000f8005fc30110281c001b70003030110281c00f87002c418180881c00307
  | 7, 1, 14 => 0x310a11028280e00700270181808814007470003030110281c01ac700030301102d380e0070003108180881c0030700030220503800e81e70000018180881c423060039c30110281c003270003031ab088140e007001a418110281c001a70003030110281c002a700030301102800e90e70003030110281c017170003030110281c009170003030790881c00307001c01811028280e007
  | 7, 1, 15 => 0x18110281c001e60039c30110281c001b70003030110388000307000303011038001e3070003030111c8140e0070003022053a81c001a70000022050501c00326006b41818088140e0070003022053a8a00e007000321e18088140e00700254d218088140e0070003030110281c011b7000012a94088140e0060000018110280034746000303011038006173700030312b0881400747
  | 7, 2, 0 => 0x30301102eb80e0070000022050501c001b600030220503810001a700031d8110281c001a7000602271218140e007001a41818088140e0070000030110281c00736005c01818088140e0070003030114781c0030700030301103800603270003030110281c003870031818180281c003870003030110281c013770000018185d0240e00600031ce180281c003870025418110281c001a7
  | 7, 2, 1 => 0x30301102bc80e0070003022050481c001a7001c01818088140e217000303011029d40e007000303011029d40e0f7002c430110281c0032700000e018089bc0e00600030227d028280e0070003030110380036307001a43011120140e007000336018088140e007006bc1818088140e007000001818088140074600030f6110281c002170000018050501c0038600030301103800608e7
  | 7, 2, 2 => 0x6022050380060327002c430110281c001b700030301103800614070003030110281c08007000001818089f44000600031d818088140e00700060f2110281c00327000303085088140e2170000018183c8140e336000302205378280e007001d830110281c002170003174110281c001e70003030110281c00c970000018840881558006002541818088140e0070003022240281c001a7
  | 7, 2, 3 => 0x181103800343060003030110281c004670003030790281c003870027018180881c0030700060f2110281c001b7000303011028240e007000336618088140e0070003030110281f64007000303011028fc0e0070003030ba0881400747006c41818088140e007000303011468140e0070021030110281c0032700030307d260140e0070000030110281c42326002c418180281c00387
  | 7, 2, 4 => 0x3030110281d582170003030113e8140e21700000b818088140e00600030301103800e830700060227d288140e00700060f241088140e0070003108180281c003870000018180281c423860021030110281c001b70000030110281c362160003030110281c0172700030220503800661e700030300503800603870006022050388000327000602205038001e3270006022050380036307
  | 7, 2, 5 => 0x3030050380070327000303011029bc0e217006dc1818088140e00700060220503800659070003031b6088140e00700030300503880003870003023b50281c001a7000001835088140e006000303005038001e38700060220503880001b7000303011028006674700060220503800360f7000336818088140e007000001811160140e00600030301103800607c70000018110281c009b6
  | 7, 2, 6 => 0x30e418088140e007000302205038003a1e700060220503800659770003030050380036387001c018110281c001a7000303138088140e2170003022050501c002170003030110281d960070003030110281c010b70003030110281c00b47000009c18088140e00600030301102c500e0070003022710281c001e70003030110281c00ea7000610a14088140e0070000018180881c00306
  | 7, 2, 7 => 0x310a110281c001a7000303011388140e1d7000337618088140e00700030301102828007470003374110281c001a70003030113881400747001a41818088141a007000302205dc81c001a7000303011da8140e0070003030110281c00b870003030110281c008c70003030110281f70007000303011018140e007000303011028e80e00700000187b088140e2160000018184281408006
  | 7, 2, 8 => 0x3030110281c001f7001c01818088140e007000303005038007127700030301102b080e00700031ce11028280e00700030301102d300074700000ec18088140e21600000220503800343260003030ba0881c00307000303011028003a74700030301102ef00e0070027030110281c00327001481818088140e007000325018088140e00700254e018088140e0070000018720881c00306
  | 7, 2, 9 => 0x60220503800659b7000303085088140e00700000180503800343860003030110281c434d7000303011029d4000f700000220503800361a60003031be088140e0070027018180281c003870003031ba088140e0070027030110281c001b700030301102ee40e007005d01818088140e00700030220503804001e700060220503800e8327000016218088140e1b60003031bd088140e007
  | 7, 2, 10 => 0x303011038006630700030227d0281c001a7000302205038003c917000001818088480e0060003030110281c015670003030113d0140e2170003030110281c01c17000338018088140e007000303011df8140e00700030b0113d0140e007000001818088400e0060606023480281c08008002c418f3088140e00706060220503810001d80003030110281c421e700030b0110281c001e7
  | 7, 2, 11 => 0x303011e18140e0070000018181c8140e0060000018c8088140e0060003030110281c004270003022053781c001a700030b0180881400747001381811028280e007001a43011029bc0e00700030301102810000f70003030110281c01c2700030300503800e8387000303011260140e00700030301102804007470006022050380036747000303094088140e2170000030110281c00326
  | 7, 2, 12 => 0x321e180881400747000001811340140e006001a418110281c001e70003030110501c003070003030113881c00307000003041088140e0060003030113e8140e00700031ce18088140e21700030220503800701e70003030110281c01c470000018180281c00386002c41811028280e0070000030110281c001b60003030c7088140e0070000018110281c006560003030050380070ca7
  | 7, 2, 13 => 0x339018088140e007000310811028280e00700030301102800e83870003030110281c00977000303011e38140e007000303011038003a3070003030110281c006a7000001811028280e21600000181102800e81e6000633e110281c001b700000d218120140e0060003022050501c003070003030110281f8c007000303011e28140e0070006174110281c0032700030f211028280e007
  | 8, 0, 0 => 0x4e03030110281c00e0c0c0440a070006dc1818088140e0019383030110281c40007060602205038001ee0c42060220503801c000c0c0440a0710b03030110281c0030706060f2110281c00eb106060220503801c000c088141407003031ce18088140e0070606022050380042e0c0c250220503801c1818089e80a0700383030110281c001e7
  | 8, 0, 1 => 0x4a83030110281c00e0c0c0440a7503801c000c0c0440a003a31a41818088140e0070606022050380070e00060440a0700079818580c0440a0700383030110281c02007060602205038003ae0c0c0440a0a03801c1818089c40a0700383030110281c003370606174110281c00e000606022050380181818088140e003a380018110281c001a6
  | 8, 0, 2 => 0x181808814de0700383030110281d5800706060227d0281c00e00060600a07000e180018088140e000db00030110281c00326060610a110281c00e7006060220503801c000c0c0440e001830303011120140e0070606022050481c00e0c0c0440a0700069c1818088140e04003831d818088140e007
  | 9, 0, 0 => 0x1818088140e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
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
  | 0, 0 => 0x33433119b837b000000000000000000000000000000000000000000000000000ffcff161c0000000000000000000000000000000000000000000000000000000c38c3e61c3c7c0000000000000000000000000000000000000000000000000003003001800300000000000000000000000000000000000000000000000000000fc0fc01800300000000000000000000000000000000000000000000000000000c38c0061c000000000000000000000000000000000000000000000000000000033433100000000000000000000000000000000000000000000000000000000000c30ce863f8f7
  | 0, 1 => 0x38073000000000000000000000000000000000000000000000000000fc3fc0063c0000000000000000000000000000000000000000000000000000003343311800300000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000c00c00603bc73000000000000000000000000000000000000000000000000000c3800061c0000000000000000000000000000000000000000000000000000000c00c006003c000000000000000000000000000000000000000000000000000003c33ce9800300
  | 0, 2 => 0xf30f087840f8000000000000000000000000000000000000000000000000000fffff17ffc000000000000000000000000000000000000000000000000000000ffffc07ffc000000000000000000000000000000000000000000000000000000ff4ff10000000000000000000000000000000000000000000000000000000000fc03007e00300000000000000000000000000000000000000000000000000000c38c0061c3c00000000000000000000000000000000000000000000000000000fc0fc07e03f8000000000000000000000000000000000000000000000000000003003e018387c
  | 0, 3 => 0xe003b877000000000000000000000000000000000000000000000000000000fff8003fff00000000000000000000000000000000000000000000000000000000e000387400000000000000000000000000000000000000000000000000003003001b807b0000000000000000000000000000000000000000000000000000c30ce80000000000000000000000000000000000000000000000000000000000c3000063c000000000000000000000000000000000000000000000000000000334cce99bbc84000000000000000000000000000000000000000000000000000fff0007ffc000
  | 0, 4 => 0xffffffffc7f8c0000000000000000000000000000000000000000000000000000c3000063c000000000000000000000000000000000000000000000000000000ccbccee7ffcff000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000fc003ffe0007f000000000000000000000000000000000000000000000000000cfbcf0e7fc48b000000000000000000000000000000000000000000000000000f3cf3179c07080000000000000000000000000000000000000000000000000000300300180078
  | 0, 5 => 0xfffff1ffc4788000000000000000000000000000000000000000000000000000c38c3e1e3c383000000000000000000000000000000000000000000000000000f34f310000000000000000000000000000000000000000000000000000000000f3c00079f800000000000000000000000000000000000000000000000000000030b30e9844304000000000000000000000000000000000000000000000000000fcffcffe7ff87000000000000000000000000000000000000000000000000000c00c006003c000000000000000000000000000000000000000000000000000003f70001fbc000
  | 0, 6 => 0xff4ff1180030000000000000000000000000000000000000000000000000000030430f1803b74000000000000000000000000000000000000000000000000000fc30007e3c00000000000000000000000000000000000000000000000000000030030018383730000000000000000000000000000000000000000000000000000c00c006038800000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000003c73c19e3c383
  | 0, 7 => 0xc00c0e6003c740000000000000000000000000000000000000000000000000000c30c0863c083000000000000000000000000000000000000000000000000000fcffc1fe7c7830000000000000000000000000000000000000000000000000003f43f100000000000000000000000000000000000000000000000000000000000c3f31063c7080000000000000000000000000000000000000000000000000003c03c01e03b80000000000000000000000000000000000000000000000000000cc0cc06603c8000000000000000000000000000000000000000000000000000003f03f81fc07f
  | 0, 8 => 0xfff3317ffc300000000000000000000000000000000000000000000000000000fffff1fffc78b0000000000000000000000000000000000000000000000000003f83fe1fc03fc0000000000000000000000000000000000000000000000000000c30ce8000000000000000000000000000000000000000000000000000000000cfbcfe8000000000000000000000000000000000000000000000000000000000cffcffe7ffcff000000000000000000000000000000000000000000000000000fc3fce80000000000000000000000000000000000000000000000000000000000c00c0063b8f3
  | 0, 9 => 0xcf4cf167bbcfb000000000000000000000000000000000000000000000000000ffffffe1c0000000000000000000000000000000000000000000000000000000ff8fc07fc3f80000000000000000000000000000000000000000000000000000f00f007803f00000000000000000000000000000000000000000000000000000c3800061c00000000000000000000000000000000000000000000000000000000c30cef9c0708000000000000000000000000000000000000000000000000000f3830079c0300000000000000000000000000000000000000000000000000000fff0000003fff
  | 0, 10 => 0xfc30cefe00000000000000000000000000000000000000000000000000000000c08c006078473000000000000000000000000000000000000000000000000000fc0fc07e00000000000000000000000000000000000000000000000000000000c07c01e03fc030000000000000000000000000000000000000000000000000000c00c00000000000000000000000000000000000000000000000000000000000fffffffe00000000000000000000000000000000000000000000000000000000f3cf3f0000000000000000000000000000000000000000000000000000000000c383c1e1c0383
  | 0, 11 => 0xfc0f107c3888000000000000000000000000000000000000000000000000000f0cf0f787bf0700000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000ffffff980030000000000000000000000000000000000000000000000000000000000e0003874000000000000000000000000000000000000000000000000000fc0fc001fc07f000000000000000000000000000000000000000000000000000f03f0ef83c777000000000000000000000000000000000000000000000000000ffffc07ffff80
  | 0, 12 => 0x3343316647c84000000000000000000000000000000000000000000000000000030000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f73ff9f87b8c000000000000000000000000000000000000000000000000000fcffcffe47f8400000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000038073000000000000000000000000000000000000000000000000000ffffc07ffc300
  | 0, 13 => 0xc38c3e0000000000000000000000000000000000000000000000000000000000fff3007ffc30000000000000000000000000000000000000000000000000000000b00efffffff00000000000000000000000000000000000000000000000000003f03fe7ffcff0000000000000000000000000000000000000000000000000003f73ff80000000000000000000000000000000000000000000000000000000000c00ce06038f4000000000000000000000000000000000000000000000000000fffffffe03f80000000000000000000000000000000000000000000000000000cfb00067fc000
  | 0, 14 => 0x33433119b837b000000000000000000000000000000000000000000000000000fffffff9c07080000000000000000000000000000000000000000000000000003f73ff9fbfbff000000000000000000000000000000000000000000000000000ccbccee647c84000000000000000000000000000000000000000000000000000000000063f8f7000000000000000000000000000000000000000000000000000fff3c1fffc383000000000000000000000000000000000000000000000000000cfbcfee7ffcff000000000000000000000000000000000000000000000000000ffffffe1c3c7c
  | 0, 15 => 0x33430019b8373000000000000000000000000000000000000000000000000000fff3317ffc000000000000000000000000000000000000000000000000000000f3cf3f79fbf7f0000000000000000000000000000000000000000000000000003c70001e3c000000000000000000000000000000000000000000000000000000ffff317ffc708000000000000000000000000000000000000000000000000000fc00007e00000000000000000000000000000000000000000000000000000000fc3fcefe3fff70000000000000000000000000000000000000000000000000000c00ce063b8f7
  | 1, 0 => 0xf3cffff9c3fff000000000000000000000000000000000000000000000000000c38c3e61fbc7f000000000000000000000000000000000000000000000000000ff4ff17fbbffb000000000000000000000000000000000000000000000000000fff3317ffc37b00000000000000000000000000000000000000000000000000033433119b8000000000000000000000000000000000000000000000000000000ffffff9980308000000000000000000000000000000000000000000000000000fff001fffc003000000000000000000000000000000000000000000000000000fff3c1fffc000
  | 1, 1 => 0x3f73f19fbc3fb0000000000000000000000000000000000000000000000000003043011838303000000000000000000000000000000000000000000000000000c3fc3fe1ffc7f00000000000000000000000000000000000000000000000000003803e01c007c00000000000000000000000000000000000000000000000000033f33f99fc37f000000000000000000000000000000000000000000000000000fffffffe00300000000000000000000000000000000000000000000000000000c38c0e61c3c74000000000000000000000000000000000000000000000000000f3cf317ffffff
  | 1, 2 => 0xf310000708000000000000000000000000000000000000000000000000000fffc307ffc408000000000000000000000000000000000000000000000000000fffffffffc000000000000000000000000000000000000000000000000000000fff00000000000000000000000000000000000000000000000000000000000000000007fbbffb000000000000000000000000000000000000000000000000000fff0ce8000000000000000000000000000000000000000000000000000000000000c3e0003c7c000000000000000000000000000000000000000000000000000ffff007ffc700
  | 1, 3 => 0xfc03c07e03b80000000000000000000000000000000000000000000000000000fc0fc07e3bff3000000000000000000000000000000000000000000000000000ff4ff119b837b000000000000000000000000000000000000000000000000000ffffff99b837b0000000000000000000000000000000000000000000000000000000ce80038f7000000000000000000000000000000000000000000000000000fc0fc01e03b80000000000000000000000000000000000000000000000000000ffffffe1c0408000000000000000000000000000000000000000000000000000ff8fc061c0000
  | 1, 4 => 0xc30c0063c000000000000000000000000000000000000000000000000000000ffffffe040400000000000000000000000000000000000000000000000000000ccbccee603c80000000000000000000000000000000000000000000000000000f3cf310000000000000000000000000000000000000000000000000000000000fc0cc07e03c80000000000000000000000000000000000000000000000000000c38c3061c0408000000000000000000000000000000000000000000000000000ff80007fc000000000000000000000000000000000000000000000000000000000000067ffcff
  | 1, 5 => 0xfc0fc07e03f80000000000000000000000000000000000000000000000000000c38c3e6003c7400000000000000000000000000000000000000000000000000033033019b837b00000000000000000000000000000000000000000000000000033400019b80000000000000000000000000000000000000000000000000000003c7fff9e3ffff000000000000000000000000000000000000000000000000000c38c3e61c3c000000000000000000000000000000000000000000000000000003003001803b00000000000000000000000000000000000000000000000000000fcbfc07e47f80
  | 1, 6 => 0xfff80038f7000000000000000000000000000000000000000000000000000fc7fc1fe03f800000000000000000000000000000000000000000000000000000ff0ff80000000000000000000000000000000000000000000000000000000003c03c01e00380000000000000000000000000000000000000000000000000000000fce8003ff70000000000000000000000000000000000000000000000000000c30ce8038073000000000000000000000000000000000000000000000000000ffffff863f8f7000000000000000000000000000000000000000000000000000cffcffe7c7c8c
  | 1, 7 => 0xff4ff17e03f800000000000000000000000000000000000000000000000000003c73cf8000000000000000000000000000000000000000000000000000000000ccbccee647c84000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000c00c00603880000000000000000000000000000000000000000000000000000ff8ffe7fc3ffc000000000000000000000000000000000000000000000000000fff3017ffc3030000000000000000000000000000000000000000000000000003ff3ff9ffc3ff
  | 1, 8 => 0xfc7fc1fe3ff83000000000000000000000000000000000000000000000000000ffffff81fc07f00000000000000000000000000000000000000000000000000003f03f8000000000000000000000000000000000000000000000000000000000f3cf3179c07080000000000000000000000000000000000000000000000000000c30ce863f8f7000000000000000000000000000000000000000000000000000c38c3e0180078000000000000000000000000000000000000000000000000000ffffff81c00080000000000000000000000000000000000000000000000000000c30ce8600000
  | 1, 9 => 0xf3cf3f79c3f7c000000000000000000000000000000000000000000000000000c38c3061c0408000000000000000000000000000000000000000000000000000f3c00079c00000000000000000000000000000000000000000000000000000000c300e063f8770000000000000000000000000000000000000000000000000000ff0ff87ff8ff00000000000000000000000000000000000000000000000000000300e803c07700000000000000000000000000000000000000000000000000003c03101c0008000000000000000000000000000000000000000000000000000fff00061c0000
  | 1, 10 => 0xf3c00079c00000000000000000000000000000000000000000000000000000003003001800300000000000000000000000000000000000000000000000000000c3cc3f61c3c7c000000000000000000000000000000000000000000000000000ffffff9e00380000000000000000000000000000000000000000000000000000fc3fc0fe07f80000000000000000000000000000000000000000000000000000fff3c07ffc380000000000000000000000000000000000000000000000000000c38c3e61c3c7c0000000000000000000000000000000000000000000000000000003ff8003bff
  | 1, 11 => 0xcff8003cff000000000000000000000000000000000000000000000000000fff0c0fffc083000000000000000000000000000000000000000000000000000f3c33179f837b000000000000000000000000000000000000000000000000000f3c33161c00000000000000000000000000000000000000000000000000000003c33001e3c300000000000000000000000000000000000000000000000000000cf8cfe67c3cfc000000000000000000000000000000000000000000000000000c30c3e6183c7c00000000000000000000000000000000000000000000000000000000067ffcff
  | 1, 12 => 0xfff0ceffff8f7000000000000000000000000000000000000000000000000000ffffff8604080000000000000000000000000000000000000000000000000000fffc007fffc00000000000000000000000000000000000000000000000000000fc0c007e03c0000000000000000000000000000000000000000000000000000033433119fc37f00000000000000000000000000000000000000000000000000033433f19bbb7f000000000000000000000000000000000000000000000000000ccbcce80000000000000000000000000000000000000000000000000000000003f43f11fbbbfb
  | 1, 13 => 0xfffc007ffc400000000000000000000000000000000000000000000000000000cfb00061c00000000000000000000000000000000000000000000000000000003c73c01e3c380000000000000000000000000000000000000000000000000000fffc3e7fffc7c00000000000000000000000000000000000000000000000000000000001fc07f00000000000000000000000000000000000000000000000000000003f800007f000000000000000000000000000000000000000000000000000000cfe8003cff0000000000000000000000000000000000000000000000000000c30c08604080
  | 1, 14 => 0xc380007ffffff000000000000000000000000000000000000000000000000000c38c3061c3c78000000000000000000000000000000000000000000000000000c30c306183c780000000000000000000000000000000000000000000000000003c73c19e3c383000000000000000000000000000000000000000000000000000fff000063c00000000000000000000000000000000000000000000000000000033f33f99fc37f00000000000000000000000000000000000000000000000000003403101b807b000000000000000000000000000000000000000000000000000000cce8003fff
  | 1, 15 => 0xc30ce863f8800000000000000000000000000000000000000000000000000000c30ce863c073000000000000000000000000000000000000000000000000000fc0fc07e00300000000000000000000000000000000000000000000000000000c38c3e018387c0000000000000000000000000000000000000000000000000003c03c01800300000000000000000000000000000000000000000000000000000ffffff8044004000000000000000000000000000000000000000000000000000fff0c0fffc0800000000000000000000000000000000000000000000000000000000001e3c383
  | 2, 0 => 0xff00007fc000000000000000000000000000000000000000000000000000000000ffe0003ffc0000000000000000000000000000000000000000000000000003c33ce9e3fbf70000000000000000000000000000000000000000000000000000f30fe87bf8ff000000000000000000000000000000000000000000000000000cfb0cee1c0000000000000000000000000000000000000000000000000000000fffffff9c00000000000000000000000000000000000000000000000000000000c30ce803b877000000000000000000000000000000000000000000000000000fc8fc07e43f80
  | 2, 1 => 0xfffcceffffc84000000000000000000000000000000000000000000000000000ccb0006644000000000000000000000000000000000000000000000000000000fc4fc17e03f8000000000000000000000000000000000000000000000000000000000079fbf7f0000000000000000000000000000000000000000000000000000c3000063c073000000000000000000000000000000000000000000000000000cc3ccee607c84000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000cc3ccee63fcf7
  | 2, 2 => 0xc3fc3f8000000000000000000000000000000000000000000000000000000000000f3f0003f7f000000000000000000000000000000000000000000000000000007001803c003000000000000000000000000000000000000000000000000000c38c3e61c0000000000000000000000000000000000000000000000000000000cfb00067c40000000000000000000000000000000000000000000000000000000003c18000383000000000000000000000000000000000000000000000000000fff0007ffc708000000000000000000000000000000000000000000000000000f34f3179bbf7b
  | 2, 3 => 0xe00038740000000000000000000000000000000000000000000000000000c3000063c000000000000000000000000000000000000000000000000000000ffffff800070800000000000000000000000000000000000000000000000000003b03e81fc07f0000000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000f3ff3ff9fc77f000000000000000000000000000000000000000000000000000fc0fc06603c800000000000000000000000000000000000000000000000000000000001e3ffff
  | 2, 4 => 0x3f00001fc000000000000000000000000000000000000000000000000000000fc0fc07e47f8400000000000000000000000000000000000000000000000000003703f81bc07f0000000000000000000000000000000000000000000000000000000007fff8f7000000000000000000000000000000000000000000000000000c3803e61c387c00000000000000000000000000000000000000000000000000033433119803780000000000000000000000000000000000000000000000000000c30ce863f8f70000000000000000000000000000000000000000000000000000c30ce863f8f7
  | 2, 5 => 0x79c070800000000000000000000000000000000000000000000000000000003f8003fff000000000000000000000000000000000000000000000000000fc0fce7e03ff4000000000000000000000000000000000000000000000000000ffffc07e03f80000000000000000000000000000000000000000000000000000fcbfcefe47f84000000000000000000000000000000000000000000000000000cc0cc06603c80000000000000000000000000000000000000000000000000000c3fc3fe1fc47f000000000000000000000000000000000000000000000000000fff03ffffc07f
  | 2, 6 => 0xf00f007800700000000000000000000000000000000000000000000000000000fffffff800700000000000000000000000000000000000000000000000000000fc0f007e03f000000000000000000000000000000000000000000000000000000c30ce8603880000000000000000000000000000000000000000000000000000c00c006003c000000000000000000000000000000000000000000000000000000c30ce86038f40000000000000000000000000000000000000000000000000000c30c0063f88000000000000000000000000000000000000000000000000000033433101b807b
  | 2, 7 => 0xf3cf3179c0708000000000000000000000000000000000000000000000000000fff0007ffc3830000000000000000000000000000000000000000000000000000ff0ff87fc0ff000000000000000000000000000000000000000000000000000c3803061c00000000000000000000000000000000000000000000000000000000c30ce8000000000000000000000000000000000000000000000000000000000fff0317ffc0080000000000000000000000000000000000000000000000000003f7331063c000000000000000000000000000000000000000000000000000000ffcff17fc3f88
  | 2, 8 => 0xfff8003c7c0000000000000000000000000000000000000000000000000000c30c0063f8f300000000000000000000000000000000000000000000000000033430019b83000000000000000000000000000000000000000000000000000003c70001e3c000000000000000000000000000000000000000000000000000000fff3317ffc308000000000000000000000000000000000000000000000000000ffffff98003000000000000000000000000000000000000000000000000000003c73cf9e3fbf70000000000000000000000000000000000000000000000000000c30c0863c083
  | 2, 9 => 0x1fffff000000000000000000000000000000000000000000000000000f3cf3179f877b0000000000000000000000000000000000000000000000000003343311980308000000000000000000000000000000000000000000000000000ccbccee67fcf70000000000000000000000000000000000000000000000000000c30ce8607884000000000000000000000000000000000000000000000000000ffff317ffc000000000000000000000000000000000000000000000000000000fff3017ffc300000000000000000000000000000000000000000000000000000f38f3e79c3f7c
  | 2, 10 => 0xc08c0e6043c0400000000000000000000000000000000000000000000000000000b00e80440040000000000000000000000000000000000000000000000000003c73ff9e3c3ff00000000000000000000000000000000000000000000000000003c03f01f807f0000000000000000000000000000000000000000000000000003343311838373000000000000000000000000000000000000000000000000000c38c3e61c3c7c000000000000000000000000000000000000000000000000000c3f00061fc00000000000000000000000000000000000000000000000000000033403019b807b
  | 2, 11 => 0xcfb0ce8000000000000000000000000000000000000000000000000000000000fc0fc07803f00000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000ffffffe64400000000000000000000000000000000000000000000000000000033c33119f837b000000000000000000000000000000000000000000000000000c38c0061c000000000000000000000000000000000000000000000000000000003f03f81b807b000000000000000000000000000000000000000000000000000cfbcfee7c7cfc
  | 2, 12 => 0xc38c3e61c0078000000000000000000000000000000000000000000000000000c38c3fe1c3c7f000000000000000000000000000000000000000000000000000c38c3e6003c000000000000000000000000000000000000000000000000000003ff3f19ffc38b000000000000000000000000000000000000000000000000000c38c3e61c3c7c000000000000000000000000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000003c33c09e3c383000000000000000000000000000000000000000000000000000000cce8003c84
  | 2, 13 => 0xccbcce80000000000000000000000000000000000000000000000000000000000000007e3fff7000000000000000000000000000000000000000000000000000ccb000667c0000000000000000000000000000000000000000000000000000000c30ce863c000000000000000000000000000000000000000000000000000000fffff1fffc78b000000000000000000000000000000000000000000000000000f00f001800300000000000000000000000000000000000000000000000000000c00000600000000000000000000000000000000000000000000000000000000033433119b8300
  | 2, 14 => 0x3c73c19e3c3830000000000000000000000000000000000000000000000000000000001fbfbff0000000000000000000000000000000000000000000000000003043011800300000000000000000000000000000000000000000000000000000ffffff9e3c3830000000000000000000000000000000000000000000000000003c73c180000000000000000000000000000000000000000000000000000000000000006647c84000000000000000000000000000000000000000000000000000c08c006040400000000000000000000000000000000000000000000000000000ffffffe647c84
  | 2, 15 => 0xfff0cefffc000000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000f3cf3f19b837b0000000000000000000000000000000000000000000000000003343310180078000000000000000000000000000000000000000000000000000cfb0cee7ff8f7000000000000000000000000000000000000000000000000000cfbcfe863f8f7000000000000000000000000000000000000000000000000000ffffffe7ffcff000000000000000000000000000000000000000000000000000fffc3e61c3c7c
  | 3, 0 => 0xffffff863c000000000000000000000000000000000000000000000000000000000331000037b0000000000000000000000000000000000000000000000000003f73ff99b837b000000000000000000000000000000000000000000000000000cfbcfee1c3c7c000000000000000000000000000000000000000000000000000ff4fc07fbbf80000000000000000000000000000000000000000000000000000fff0307ffc078000000000000000000000000000000000000000000000000000fffcfeffffcff000000000000000000000000000000000000000000000000000ffffff99b8000
  | 3, 1 => 0xffffff8180078000000000000000000000000000000000000000000000000000fff00e7fff874000000000000000000000000000000000000000000000000000fffffffffff80000000000000000000000000000000000000000000000000000fff0c07fff8800000000000000000000000000000000000000000000000000003303301980378000000000000000000000000000000000000000000000000000fc3fce863f8f7000000000000000000000000000000000000000000000000000000fc00003f80000000000000000000000000000000000000000000000000000fff0007ffc073
  | 3, 2 => 0x19b837b000000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000000fc30cefe3f8f7000000000000000000000000000000000000000000000000000ffffceffffff7000000000000000000000000000000000000000000000000000ff7fffffbffff000000000000000000000000000000000000000000000000000ffffff80038740000000000000000000000000000000000000000000000000003f73ff863f8f70000000000000000000000000000000000000000000000000000000007e03f80
  | 3, 3 => 0xfc3fcefe03f80000000000000000000000000000000000000000000000000000ffffffe003c00000000000000000000000000000000000000000000000000000ffffffffff8f7000000000000000000000000000000000000000000000000000f3cf3f61c3c7c00000000000000000000000000000000000000000000000000000000061c3c7c000000000000000000000000000000000000000000000000000ffffff9fbfbff000000000000000000000000000000000000000000000000000ffffff8038073000000000000000000000000000000000000000000000000000ffbffefffffff
  | 3, 4 => 0xfff0ce863f8f7000000000000000000000000000000000000000000000000000ffffffffc3ffc000000000000000000000000000000000000000000000000000ff8ffe7e03f80000000000000000000000000000000000000000000000000000c38c3e00038740000000000000000000000000000000000000000000000000000c300e063f874000000000000000000000000000000000000000000000000000fffffffffc37b000000000000000000000000000000000000000000000000000ff8ffe61c3c7c000000000000000000000000000000000000000000000000000c3800e61c3874
  | 3, 5 => 0xfffffff9fbf7f0000000000000000000000000000000000000000000000000003f70ce9fbf8f7000000000000000000000000000000000000000000000000000fffffffe3fff70000000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000ffcfff7ffbfff000000000000000000000000000000000000000000000000000ffffff86038800000000000000000000000000000000000000000000000000000000007ffc00000000000000000000000000000000000000000000000000000033400019b8073
  | 3, 6 => 0xffffffffbbffb000000000000000000000000000000000000000000000000000ff43317fb837b000000000000000000000000000000000000000000000000000cfbc3e67ffc7c000000000000000000000000000000000000000000000000000ffff3f7ffff7f000000000000000000000000000000000000000000000000000fff3ffffffbff00000000000000000000000000000000000000000000000000033403019b8078000000000000000000000000000000000000000000000000000ffffffffffc7c000000000000000000000000000000000000000000000000000fffffe7fffffc
  | 3, 7 => 0xfc0fc00603880000000000000000000000000000000000000000000000000000ff8c3e7fc3c7c000000000000000000000000000000000000000000000000000ff0ff07f83ff8000000000000000000000000000000000000000000000000000c3803061c0078000000000000000000000000000000000000000000000000000fffc3e7ffc000000000000000000000000000000000000000000000000000000fc3fc07e3ff800000000000000000000000000000000000000000000000000003f73311fbc37b0000000000000000000000000000000000000000000000000000000000000000
  | 3, 8 => 0xfc00c07e038800000000000000000000000000000000000000000000000000003343310038073000000000000000000000000000000000000000000000000000fc0fc06003c000000000000000000000000000000000000000000000000000000c30ce8003874000000000000000000000000000000000000000000000000000f3cc3e79fbc7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000fffff17fffffb
  | 3, 9 => 0xfff33119b837b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb75b73dbb8ffb000000000000000000000000000000000000000000000000000fffffff5ef066000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000b60b605b10f99000000000000000000000000000000000000000000000000000fe0fe45b12f99000000000000000000000000000000000000000000000000000ebaeac75cfe3c000000000000000000000000000000000000000000000000000b75b7380200420000000000000000000000000000000000000000000000000005df5dfaeff9f7
  | 0, 1 => 0x1551538ab89f3000000000000000000000000000000000000000000000000000ffffec2eff024000000000000000000000000000000000000000000000000000b75b73db30fdb000000000000000000000000000000000000000000000000000ffffff8022042000000000000000000000000000000000000000000000000000ff5ff7ffbbffb000000000000000000000000000000000000000000000000000eba00875cd024000000000000000000000000000000000000000000000000000ea0ea47503e18000000000000000000000000000000000000000000000000000ffffffdb32fdb
  | 0, 2 => 0xa30a325188e78000000000000000000000000000000000000000000000000000ffffffffff066000000000000000000000000000000000000000000000000000ffffec7fff024000000000000000000000000000000000000000000000000000ff5ff78022042000000000000000000000000000000000000000000000000000fe0b607f11f99000000000000000000000000000000000000000000000000000ebaeac75cfe3c000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000ebaebe75cfe7c
  | 0, 3 => 0x5df5dfaeff9f7000000000000000000000000000000000000000000000000000000ff78002fdb00000000000000000000000000000000000000000000000000049a49e24cf874000000000000000000000000000000000000000000000000000b75b73dbb8ffb0000000000000000000000000000000000000000000000000005df5df80220420000000000000000000000000000000000000000000000000005df0082efd024000000000000000000000000000000000000000000000000000b754845bba020000000000000000000000000000000000000000000000000000fff0087ffd024
  | 0, 4 => 0xeaaeac754760c0000000000000000000000000000000000000000000000000005df1482efd9b500000000000000000000000000000000000000000000000000048a48c24cf024000000000000000000000000000000000000000000000000000fe0fe40002000000000000000000000000000000000000000000000000000000fe0013ff11042000000000000000000000000000000000000000000000000000b65b61db3078b000000000000000000000000000000000000000000000000000a20a205100608000000000000000000000000000000000000000000000000000a30a325188e78
  | 0, 5 => 0xa20a205100608000000000000000000000000000000000000000000000000000ebaebe0a121c1000000000000000000000000000000000000000000000000000ff5ff78022042000000000000000000000000000000000000000000000000000fff0087ffd024000000000000000000000000000000000000000000000000000b6ab685b54f9d0000000000000000000000000000000000000000000000000005cf5cdae77187000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000fff0087ffd024
  | 0, 6 => 0xff5ff7db32fdb00000000000000000000000000000000000000000000000000049a49e24cf874000000000000000000000000000000000000000000000000000fff0087ffd024000000000000000000000000000000000000000000000000000b75b73dbb8ffb0000000000000000000000000000000000000000000000000005c05c42e139910000000000000000000000000000000000000000000000000000000007fddfbd000000000000000000000000000000000000000000000000000ff5ff780220420000000000000000000000000000000000000000000000000001451418a30183
  | 0, 7 => 0xebaebe75cfe7c0000000000000000000000000000000000000000000000000005df149aefd1a70000000000000000000000000000000000000000000000000001451418a30183000000000000000000000000000000000000000000000000000ff5ff780220420000000000000000000000000000000000000000000000000005dfa282efd62c000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000fe0fe47f13f9900000000000000000000000000000000000000000000000000001f01b80ec066
  | 0, 8 => 0xfffb7bfffdfff000000000000000000000000000000000000000000000000000b65b61db3078b00000000000000000000000000000000000000000000000000015a15a0adc1e50000000000000000000000000000000000000000000000000005df5df8a329d3000000000000000000000000000000000000000000000000000ffffff802204200000000000000000000000000000000000000000000000000049f49fa4ef066000000000000000000000000000000000000000000000000000ffffff80220420000000000000000000000000000000000000000000000000005d55d7aebb9f3
  | 0, 9 => 0x495497a4ab062000000000000000000000000000000000000000000000000000fffffff5ef066000000000000000000000000000000000000000000000000000ffafec7fdffbd000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000ebaa2875cde3c0000000000000000000000000000000000000000000000000005df5dfd12264a000000000000000000000000000000000000000000000000000ffab687fddfbd000000000000000000000000000000000000000000000000000fff0080020f99
  | 0, 10 => 0xfff5dfff330420000000000000000000000000000000000000000000000000001551538ab89f3000000000000000000000000000000000000000000000000000fe0fe47f13000000000000000000000000000000000000000000000000000000ea5ea5f523e1a0000000000000000000000000000000000000000000000000005d55d78022042000000000000000000000000000000000000000000000000000ffffffff33042000000000000000000000000000000000000000000000000000ffffff8022042000000000000000000000000000000000000000000000000000eba149f5cd1a7
  | 0, 11 => 0x5c05c42e139910000000000000000000000000000000000000000000000000005cf5cdae771870000000000000000000000000000000000000000000000000005df5df8022042000000000000000000000000000000000000000000000000000ffffffdb32fdb000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000fe0fe400ce024000000000000000000000000000000000000000000000000000a3fa3bd1ec66e000000000000000000000000000000000000000000000000000ffffec7ffffbd
  | 0, 12 => 0xb75b73a465046000000000000000000000000000000000000000000000000000eba00875cd02400000000000000000000000000000000000000000000000000049a00824cd024000000000000000000000000000000000000000000000000000eaaeac754760c00000000000000000000000000000000000000000000000000048a48c24470040000000000000000000000000000000000000000000000000005df0082efd024000000000000000000000000000000000000000000000000000b75b73dbb8ffb000000000000000000000000000000000000000000000000000ffffec7ffffbd
  | 0, 13 => 0xebaebe0002040000000000000000000000000000000000000000000000000000fffb687ffdfbd00000000000000000000000000000000000000000000000000000a0087fddfbd00000000000000000000000000000000000000000000000000001f01ba4ed066000000000000000000000000000000000000000000000000000ffffff80220420000000000000000000000000000000000000000000000000005da5de2edf9f5000000000000000000000000000000000000000000000000000ffffffff33fdb000000000000000000000000000000000000000000000000000fff0087ffd024
  | 0, 14 => 0xb75b73dbb8ffb000000000000000000000000000000000000000000000000000ffffffd12264a000000000000000000000000000000000000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000048a48c24470040000000000000000000000000000000000000000000000000000000002edd9b5000000000000000000000000000000000000000000000000000fff149fffd1a7000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffff5efe7e
  | 0, 15 => 0xb75b73dbb8ffb000000000000000000000000000000000000000000000000000fffb7bfffd066000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000001450000a30000000000000000000000000000000000000000000000000000000fffa287ffd62c000000000000000000000000000000000000000000000000000fe00007f11000000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005df5dfaeff9f7
  | 1, 0 => 0xa20ff7d102fdb000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ff5ff7ffbbffb000000000000000000000000000000000000000000000000000fffb7bfffdfff000000000000000000000000000000000000000000000000000b75b73dbb8062000000000000000000000000000000000000000000000000000ffffffd12264a000000000000000000000000000000000000000000000000000fff009fffd026000000000000000000000000000000000000000000000000000fff149fffd026
  | 1, 1 => 0xb75b73dbb8ffb0000000000000000000000000000000000000000000000000001451418a30183000000000000000000000000000000000000000000000000000ebfebff5efe7e00000000000000000000000000000000000000000000000000001a01a00cc06400000000000000000000000000000000000000000000000000001f01b80ec066000000000000000000000000000000000000000000000000000ffffffff33fdb000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000a20a207fddfbd
  | 1, 2 => 0xa200000608000000000000000000000000000000000000000000000000000fffa287ffd62c000000000000000000000000000000000000000000000000000ffffffffff066000000000000000000000000000000000000000000000000000fff00800200000000000000000000000000000000000000000000000000000000000007f99fb9000000000000000000000000000000000000000000000000000fff5df8022042000000000000000000000000000000000000000000000000000000eb60002e58000000000000000000000000000000000000000000000000000fffa287ffd62c
  | 1, 3 => 0xfe0fe47f13f99000000000000000000000000000000000000000000000000000ff5ff7ffbbffb000000000000000000000000000000000000000000000000000ff5ff7dbbaffb000000000000000000000000000000000000000000000000000ffffffdbbaffb0000000000000000000000000000000000000000000000000000005d780029d3000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000ffffffd12264a000000000000000000000000000000000000000000000000000ffafec75cf024
  | 1, 4 => 0x5df5cc2eff024000000000000000000000000000000000000000000000000000ffffff802204200000000000000000000000000000000000000000000000000048a48c2403000000000000000000000000000000000000000000000000000000a20a200000000000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000ebaa2875cd62c000000000000000000000000000000000000000000000000000ffa0087fdd0240000000000000000000000000000000000000000000000000000000007fddfbd
  | 1, 5 => 0xfe0fe47f13f99000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000b75b73dbb8ffb000000000000000000000000000000000000000000000000000b750005bb8020000000000000000000000000000000000000000000000000000145ff78a32fdb000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000feafec7f57f9d
  | 1, 6 => 0xff780029d3000000000000000000000000000000000000000000000000000fe5fe5ff33f9b0000000000000000000000000000000000000000000000000005df5df80220420000000000000000000000000000000000000000000000000001401400a10181000000000000000000000000000000000000000000000000000000ff78002fdb0000000000000000000000000000000000000000000000000005df5df8aba9f3000000000000000000000000000000000000000000000000000ffffffaeff9f700000000000000000000000000000000000000000000000000048a48c2447004
  | 1, 7 => 0xff5ff7ff33fdb0000000000000000000000000000000000000000000000000005df5df802204200000000000000000000000000000000000000000000000000048a48c2447004000000000000000000000000000000000000000000000000000ffffff8a329d3000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000ffaffe7fdfffd000000000000000000000000000000000000000000000000000fff149fffd1a700000000000000000000000000000000000000000000000000015f15b8afc1e7
  | 1, 8 => 0xfe5fe5ff33f9b000000000000000000000000000000000000000000000000000ffffff80ee06600000000000000000000000000000000000000000000000000001f01b8020042000000000000000000000000000000000000000000000000000ebaa2875cd62c0000000000000000000000000000000000000000000000000005df5dfaeff9f7000000000000000000000000000000000000000000000000000ebaebe518ae78000000000000000000000000000000000000000000000000000ffffff80220420000000000000000000000000000000000000000000000000005df5dfae33042
  | 1, 9 => 0xebaebe75cfe7c000000000000000000000000000000000000000000000000000a20a205100608000000000000000000000000000000000000000000000000000a2000051000000000000000000000000000000000000000000000000000000005df5dfaeff9f70000000000000000000000000000000000000000000000000005df5dfaeff9f700000000000000000000000000000000000000000000000000001f01b80ec0660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff00875ed024
  | 1, 10 => 0xeba00875cd024000000000000000000000000000000000000000000000000000b75b73db30fdb000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000ffffff8a321c3000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000fff1487ffd1a5000000000000000000000000000000000000000000000000000a20eb65102e58000000000000000000000000000000000000000000000000000000ff78002fdb
  | 1, 11 => 0x4978002042000000000000000000000000000000000000000000000000000fff149fffd1a7000000000000000000000000000000000000000000000000000fffb7bfffdfff000000000000000000000000000000000000000000000000000fffb7bf5ed066000000000000000000000000000000000000000000000000000fffb687ffdfbd000000000000000000000000000000000000000000000000000ffaffe7fdfffd000000000000000000000000000000000000000000000000000ebaebe75cfe7c00000000000000000000000000000000000000000000000000000000024cd024
  | 1, 12 => 0xfff5dfffff9f7000000000000000000000000000000000000000000000000000ffffff8022042000000000000000000000000000000000000000000000000000fffeac7fffe3c000000000000000000000000000000000000000000000000000fe0ea47f13e18000000000000000000000000000000000000000000000000000b75b73dbfcfff000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005df5df8022042000000000000000000000000000000000000000000000000000ff5ff7ffbbffb
  | 1, 13 => 0xfff0087ffd024000000000000000000000000000000000000000000000000000fff00875ed0240000000000000000000000000000000000000000000000000001451400a30181000000000000000000000000000000000000000000000000000fffebe7fffe7c00000000000000000000000000000000000000000000000000000000000cc0240000000000000000000000000000000000000000000000000000000138000042000000000000000000000000000000000000000000000000000000ff78002fdb0000000000000000000000000000000000000000000000000000000000000000
  | 1, 14 => 0xeba0087fddfbd000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000eb0eb6758be780000000000000000000000000000000000000000000000000005df149aefd1a7000000000000000000000000000000000000000000000000000fff0082efd024000000000000000000000000000000000000000000000000000b7fb7bdbfcfff00000000000000000000000000000000000000000000000000001501380a80620000000000000000000000000000000000000000000000000000004840002f99
  | 1, 15 => 0x5df5dfaeff9f70000000000000000000000000000000000000000000000000005df5dfaeff9f7000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000fe0fe45b12f99000000000000000000000000000000000000000000000000000ffffff8066046000000000000000000000000000000000000000000000000000fff0087ffd0240000000000000000000000000000000000000000000000000000000000a10181
  | 2, 0 => 0x5df0082efd024000000000000000000000000000000000000000000000000000000ff60002fd9000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fff5dff5ef066000000000000000000000000000000000000000000000000000ffffffd1220420000000000000000000000000000000000000000000000000005df5dfaeff9f7000000000000000000000000000000000000000000000000000fe0fe47f13f99
  | 2, 1 => 0xfff48c7fff02400000000000000000000000000000000000000000000000000048a0082445004000000000000000000000000000000000000000000000000000fe0fe47f13f990000000000000000000000000000000000000000000000000000000007fddfbd0000000000000000000000000000000000000000000000000005df15baefd9f700000000000000000000000000000000000000000000000000048a48c2447004000000000000000000000000000000000000000000000000000fff1487ffd9b5000000000000000000000000000000000000000000000000000fffffffffffff
  | 2, 2 => 0xebfebf8022042000000000000000000000000000000000000000000000000000000ff78002fdb0000000000000000000000000000000000000000000000000000050018020002000000000000000000000000000000000000000000000000000ebaebe75cf064000000000000000000000000000000000000000000000000000eba00875cd0240000000000000000000000000000000000000000000000000000001418000183000000000000000000000000000000000000000000000000000fff0087ffd62c000000000000000000000000000000000000000000000000000ff5ff7ffbbffb
  | 2, 3 => 0x49600028500000000000000000000000000000000000000000000000000005df15baefd066000000000000000000000000000000000000000000000000000ffffff802264a00000000000000000000000000000000000000000000000000001f01b80ec0660000000000000000000000000000000000000000000000000000000000000f99000000000000000000000000000000000000000000000000000a3fa3bd1ec66e000000000000000000000000000000000000000000000000000fe0fe47f13f990000000000000000000000000000000000000000000000000000000000a10f99
  | 2, 4 => 0x1f00800ec024000000000000000000000000000000000000000000000000000fe0fe47f57f9d00000000000000000000000000000000000000000000000000001f01b80ec0660000000000000000000000000000000000000000000000000000000007fdd9b5000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000b75b73dbb8ffb0000000000000000000000000000000000000000000000000001455d78a329d3000000000000000000000000000000000000000000000000000fffffffffffff
  | 2, 5 => 0x51006080000000000000000000000000000000000000000000000000000000138000fdb000000000000000000000000000000000000000000000000000ffaffe7fdfffd000000000000000000000000000000000000000000000000000ffffec7f33f99000000000000000000000000000000000000000000000000000feafec7f57f9d000000000000000000000000000000000000000000000000000480484240300000000000000000000000000000000000000000000000000000001f01b80ec066000000000000000000000000000000000000000000000000000fff01bfffd066
  | 2, 6 => 0xa20a205100608000000000000000000000000000000000000000000000000000ffffffd12264a000000000000000000000000000000000000000000000000000fe0fe47f13f990000000000000000000000000000000000000000000000000005df5dfae339d3000000000000000000000000000000000000000000000000000ebaeac75cfe3c0000000000000000000000000000000000000000000000000005df5dfaeff9f70000000000000000000000000000000000000000000000000005df5cc2eff9b5000000000000000000000000000000000000000000000000000b75b73dbb8ffb
  | 2, 7 => 0xa20a205100608000000000000000000000000000000000000000000000000000fff0087ffd1a500000000000000000000000000000000000000000000000000001f01b80ec066000000000000000000000000000000000000000000000000000ebaa3a75cd0640000000000000000000000000000000000000000000000000005df5dfa4ef066000000000000000000000000000000000000000000000000000fff0087ffd024000000000000000000000000000000000000000000000000000fffb7baefd066000000000000000000000000000000000000000000000000000fe0fe47f13f99
  | 2, 8 => 0xff78002e5a0000000000000000000000000000000000000000000000000005df5dfaeff9f7000000000000000000000000000000000000000000000000000b75b605bb8fb90000000000000000000000000000000000000000000000000005df0082efd024000000000000000000000000000000000000000000000000000fffa287ffd62c000000000000000000000000000000000000000000000000000ffffff80220420000000000000000000000000000000000000000000000000005df5dfaeff9f70000000000000000000000000000000000000000000000000001451418a30183
  | 2, 9 => 0xccfbd000000000000000000000000000000000000000000000000000b75b73dbb8ffb000000000000000000000000000000000000000000000000000a20a2051006080000000000000000000000000000000000000000000000000005df5dfaeff9f700000000000000000000000000000000000000000000000000048a48c2447004000000000000000000000000000000000000000000000000000fffa287ffd024000000000000000000000000000000000000000000000000000fff0087ffd024000000000000000000000000000000000000000000000000000ffaffe7fdfffd
  | 2, 10 => 0x48a48c244700400000000000000000000000000000000000000000000000000000a00800440040000000000000000000000000000000000000000000000000001451538a301c300000000000000000000000000000000000000000000000000001f01b80ec066000000000000000000000000000000000000000000000000000b75b73dbb8ffb000000000000000000000000000000000000000000000000000ffaffe7fdfffd000000000000000000000000000000000000000000000000000ebf00875ed024000000000000000000000000000000000000000000000000000b75b73dbb8ffb
  | 2, 11 => 0xfff5df8022042000000000000000000000000000000000000000000000000000fe0fe47f13f99000000000000000000000000000000000000000000000000000fffa287ffde3c000000000000000000000000000000000000000000000000000ffffffa467046000000000000000000000000000000000000000000000000000b75b73dbb8ffb000000000000000000000000000000000000000000000000000ebaeac75cf02400000000000000000000000000000000000000000000000000001f01b80a8062000000000000000000000000000000000000000000000000000ebaebe75cfe7c
  | 2, 12 => 0xebaebe75cfe7c000000000000000000000000000000000000000000000000000ebaebff5cfe7e000000000000000000000000000000000000000000000000000ebaebe7503e580000000000000000000000000000000000000000000000000001451418a30183000000000000000000000000000000000000000000000000000ebaebe75cfe7c000000000000000000000000000000000000000000000000000ffffffd122e5a0000000000000000000000000000000000000000000000000001451418a301830000000000000000000000000000000000000000000000000000004840002000
  | 2, 13 => 0x48a48c00020000000000000000000000000000000000000000000000000000000000007fddfbd0000000000000000000000000000000000000000000000000005df0082efd0240000000000000000000000000000000000000000000000000005df5dfaeff066000000000000000000000000000000000000000000000000000fffb69fffd7af000000000000000000000000000000000000000000000000000fe0fe45b12f99000000000000000000000000000000000000000000000000000eba00875cd024000000000000000000000000000000000000000000000000000b75b73dbb8ffb
  | 2, 14 => 0x1451418a301830000000000000000000000000000000000000000000000000000000007fddfbd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff8a321c3000000000000000000000000000000000000000000000000000145141802000200000000000000000000000000000000000000000000000000000000024450040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffa467046
  | 2, 15 => 0xfff5dfffff066000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffdbbaffb000000000000000000000000000000000000000000000000000b75b73d1a8e7a000000000000000000000000000000000000000000000000000fff5dfffff9f7000000000000000000000000000000000000000000000000000ffffffaeff9f7000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffebe75efe7c
  | 3, 0 => 0xffffffaeff066000000000000000000000000000000000000000000000000000000b738000fdb000000000000000000000000000000000000000000000000000ffffffdbbaffb000000000000000000000000000000000000000000000000000fffffff5efe7e000000000000000000000000000000000000000000000000000ff5fe47fbbfb9000000000000000000000000000000000000000000000000000fffa3a7ffde7c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffdbba062
  | 3, 1 => 0xffffffd1aae7a000000000000000000000000000000000000000000000000000fff49e7fff874000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fff5cc7fff9b5000000000000000000000000000000000000000000000000000b70b725b98ff9000000000000000000000000000000000000000000000000000ffffffaeff9f7000000000000000000000000000000000000000000000000000000fe40002f99000000000000000000000000000000000000000000000000000fff15bfffd9f7
  | 3, 2 => 0x5b98fb9000000000000000000000000000000000000000000000000000000ff78002042000000000000000000000000000000000000000000000000000fff5dfffff9f7000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffa4ef876000000000000000000000000000000000000000000000000000ffffffaeff9f70000000000000000000000000000000000000000000000000000000007f11f99
  | 3, 3 => 0xffffffff33fdb000000000000000000000000000000000000000000000000000fffffff523e5a000000000000000000000000000000000000000000000000000ffffffffff9f7000000000000000000000000000000000000000000000000000fffffff5efe7e00000000000000000000000000000000000000000000000000000000075cde3c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffff8aba9f3000000000000000000000000000000000000000000000000000fffffffffffff
  | 3, 4 => 0xfff5dfaeff9f7000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffaffe7f13fd9000000000000000000000000000000000000000000000000000ebaebe24cf8740000000000000000000000000000000000000000000000000005df49e2eff874000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffaffe75cfe7c000000000000000000000000000000000000000000000000000eba49e75cf874
  | 3, 5 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fff5dfffff9f7000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000004804842403810000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffae339d30000000000000000000000000000000000000000000000000000000007fdd024000000000000000000000000000000000000000000000000000b75153dbb89f3
  | 3, 6 => 0xffffffffbbffb000000000000000000000000000000000000000000000000000ff5b73ffb9ffb000000000000000000000000000000000000000000000000000fffebe7fffe7c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b75a325bb8e78000000000000000000000000000000000000000000000000000ffffffffffe7e000000000000000000000000000000000000000000000000000fffffe7fffffd
  | 3, 7 => 0xfe0fe42e13991000000000000000000000000000000000000000000000000000ffaebe7fdfe7c000000000000000000000000000000000000000000000000000ff0ff67f9bff9000000000000000000000000000000000000000000000000000ebaa3a75cde7c000000000000000000000000000000000000000000000000000fffebe7fff064000000000000000000000000000000000000000000000000000ffffec7ffffbd000000000000000000000000000000000000000000000000000fffb7bfffdfff000000000000000000000000000000000000000000000000000a20a205100e18
  | 3, 8 => 0xfe05c47f13991000000000000000000000000000000000000000000000000000b75b738ab89f3000000000000000000000000000000000000000000000000000fe0fe47503e180000000000000000000000000000000000000000000000000005df5dfa4ef876000000000000000000000000000000000000000000000000000fffebe7fffe7c0000000000000000000000000000000000000000000000000001401400a109910000000000000000000000000000000000000000000000000000100120088870000000000000000000000000000000000000000000000000000fffffffffffff
  | 3, 9 => 0xfffb7bdbb8ffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 457 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 457 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 457 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 457 then wireAt i else 0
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
  | 5 => 14
  | 6 => 216
  | 7 => 138
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc33be76aac0c449a87ec5a2a1f6ff979917a1fc9670b579741715f453efd9e744097cfa38e9a7f12c7002ad1d8e6fbb1d6738dc071fbfd2
  | 6, 0 => 0x4b8302974b225d2b4aa4fd7149ee7a4948d2974946f8474e46c1b2c8446a564443bcb8cd43b89a5d40fb2d0a3f313b653d7b1e3a3d4cb9023d3209773c394efb3b32e9643a36cad5381d549c371fff3134fa509a344e166f332ee49d30b17a1b2cd85ddb2bf0eb492bac739c2ad82ba32a6115a22a4abc0b29c9f84529b5cb3825c76fe922e7c9ee223769d3217ea90520f0ba561fbbaa661f601c511ea65d111b30be7f1b086a1c1a3d0b5f1a0db3c519b9c8681780280516a7fb441658ec5614498cb90e8434250ce919930c5be1980c12d1f90ad15a180a533d6909296fa1075016a506a5dad805ecc2ee05eb7938033ace870330b3530208f23601766d81
  | 6, 1 => 0xab94a992aa939139a99d6bb8a99125dda70aed3fa39ac362a1745b989ed6293198210bea960b40dc9570bdb9955a31f79347c939902d5b0c8e6a85208a7a9a9d8a26d9968990c85b88d6051288ad1ada85eb68b78341e6cc8284318981316cf4807da9b37d14ecb879e2078078b94480784054757603a2dd75d13e9273fbe2cc736c3eab71c71b6c6ff442ca6fa458616cd020406bc406c969f194fb69904ec96817ae0e66c490a26624a0836602341964f83f6462dd4ca5618359c860956ca7600b42b25ff2ebbb5ef5b1065e74b1945df820a75d3edab75a2cc3f459cbf0e055e27372540d75f75391b86c527c93565166de98509b8e214fce462c4e226b74
  | 6, 2 => 0xec6f887bebb11d6be8197b1de6527f1ce64c55b1e59a4bdce4db98e8e458c67cde3480bcdcf7b9f8dcc9e4eedb8fa3d3da14db38d9f6d83ad7fb8f7bd78489b0d69b579cd2e04dfdd11892cecfd29977cf57e870cf352890cf171212cec12179ce3e72c4cd9670cccd4d4423cc636159cc03e04ccb7a0fdfcb4b1321c8b74ff0c89d7b8fc802f5cdc658a012c4374b3ac3f777cdc16c8c4cbfd21f4abf0907cebd15572dbcd4bababc9fcb20bc2067d6bbf07120bb8a5aaabb3f33fab9c773bbb9720104b9653685b95247afb7b15b21b5b4c94fb574c2ceb187c3e5b03b1c5faf81c9c5af58ea2faf4f6175aef145b2ad209d4fad0c5bd1acd99b96acb66c0b
  | 6, 3 => 0xffe602bdff0a572afeff5658fe165c89fd76da79fc9e8bcffb6d2ecff9a8b337f9963cc4f837603df75143c9f6ad0987f56a71faf4720bf3f36d449cf3181916f2a008caf1582cd2f0939f61ef8bcdfbef502352ee12c54ded41d198ecde4c59
  | 7, 0 => 0x6a801d696986998d6724e6de64f109006430b85d61b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb563d6c9d55e7a0d652e2f8d7526f455b50d632f74f1d7d8f4e31041e4cfebf194c6505a34b8b4c2a4b550f71479295b946d957714433319840fd5c89400015073f1911403c05e1c63bbd9fd83b9517d9375c328c36c151b13578c84e2cbbaac62563fe1925029ba323bebf212358f6eb21da3c201dbf2e791c91f0b51adb282019570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a90f52f7e70dbed9ef0c0c577e0ae68dfb05a02dba0346c6ec0122554d
  | 7, 1 => 0xedbd194feaac3b0be8f3ed30e7311744e703cb5fe3412cc1de7c5035dd21c15adb4ac3adda5e734ed97c8480d916e5cfd7ca020fd71460e3d6a4388cd2b37aa2cdc8ba32ca94fea2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14bbc6218bb97ac3e0b7aa7e56b6e02c80b4f2b450b0316723afe37ca7ac584a90a86c13e6a6ea9da8a5937c4ea5312b42a3dc3944a3bebdf8a0e18795a07a6a939ea1cca49dd97e9598440b2297941ecf96f519d99595db7994ffe11f94e23c7191ffdd0791869cbe911bcb618ff96af68a713de385cf5b4385a3bc0f84613cd4831991367dc3c7c377cffac56f1f7e7a6bee9c07
  | 7, 2 => 0xff33d146fe971ab2fe64aba8fbba9448fba0a51cf9554771f29bf981f071128bf05ab396eee8ad45
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc410000000000c410000000000c4100000000004c10000000000c410000000000c410000000000c4100000000004c10000000000c410000000000c410000000000c4100000000004c10000000000c410000000000c4100
  | 6, 0 => 0x10000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000
  | 6, 1 => 0x100000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000000000000c410000000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000001
  | 6, 2 => 0x1000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001
  | 6, 3 => 0x1000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000100000000c41000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000
  | 6, 4 => 0x1000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000001000000004c100
  | 6, 5 => 0x100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000000
  | 6, 6 => 0x10000000000000000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001
  | 7, 0 => 0x10000000000000000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000100000000000010000000000001000000000000000000000000000000000000000
  | 7, 1 => 0x1000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000
  | 7, 2 => 0x10000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000
  | 7, 3 => 0x10000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001
  | 7, 4 => 0x1000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 131 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 131 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_896 : ∀ i, 896 ≤ i → i < 910 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 896 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 910 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 736 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16764905287602718720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75492__k10_aux

theorem PEqualNP.Outside.V_meta_75492__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764905287602718720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764905287602718720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75492__k10_aux.upper, PEqualNP.Outside.V_meta_75492__k10_aux.lower⟩
