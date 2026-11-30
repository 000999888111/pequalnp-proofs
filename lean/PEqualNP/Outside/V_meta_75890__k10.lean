import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75890__k10_aux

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
def goal_31 : Nat := 0xe8c8a888e8c8a888e8c8a888e8c8a888e8c8a888e8c8a888e8c8a888e8c8a888
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe888e888a888a888e888e888a888a888e888e888a888a888e888e888a888a888
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeac8e888e8c8a888eac8e888e8c8a888eac8e888e8c8a888eac8e888e8c8a888
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (6, 22), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 12, 14, 14, 17, 18, 18, 20, 21, 21, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [3, 3, 7, 13, 7, 22, 11, 13, 11, 13, 15, 30, 19, 19, 22, 22, 23, 29, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [27548391443715, 28677916918550, 27548357886733]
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
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000000000306d3200000000000000000000000000000000000000000000000000000000000f10cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8200000000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000ebcebc0000000000000000000000000000000000000000000000000000000000b5fd7700000000000000000000000000000000000000000000000000000000005f37df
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 46), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 12, 14, 14, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [3, 3, 7, 13, 7, 11, 13, 11, 13, 15, 46, 35, 35, 39, 45, 39, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [41941096860931, 40742700319501]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe99049c
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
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
  | 0, 0 => 0x7e07e0000000000000000000000000000000000000000000000000000000000061e71c00000000000000000000000000000000000000000000000000000000007ff80000000000000000000000000000000000000000000000000000000000006007000000000000000000000000000000000000000000000000000000000000199692000000000000000000000000000000000000000000000000000000000006686d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f47e8000000000000000000000000000000000000000000000000000000000075e75c00000000000000000000000000000000000000000000000000000000007ffc00000000000000000000000000000000000000000000000000000000000075474800000000000000000000000000000000000000000000000000000000005bbeb700000000000000000000000000000000000000000000000000000000002efbff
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
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (6, 22), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (14, 46), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 12, 14, 14, 14, 17, 18, 18, 20, 21, 21, 25, 25, 25, 26, 26, 28, 28, 33, 34, 37, 37, 38, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [3, 3, 7, 13, 7, 22, 11, 13, 11, 13, 15, 30, 46, 19, 19, 22, 22, 23, 29, 27, 29, 57, 27, 30, 29, 30, 35, 35, 39, 45, 39, 46, 54, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [27737906875651, 45187588822585, 42040029938478, 45141080806157, 27737136696633, 66220494488342, 45329321168185, 66220226052910, 66198971482893, 55203634940694, 42040030530862, 15621487657750, 27746463779597, 23150884107779, 5558696220163, 15621436605197]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 114
  | 6 => 782
  | 7 => 659
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x91c655dd8f4176b688d8677e876834037e766c0e7d4f84c87a068e4d78f95c1f74d912b86f2adc9b6a0153b26967517b687477ed686fdad0686d9fcd6857d697667357fc65b8d63463c28334618095e6601246b4600907095f62a7a15bbf0ea859df37c55519fd1b53ca2f5a5396973c532762f04f19a5434e8626c74ccc2cc0461d99e1457a831343074eec40bb09453f4ccf2a3f0ee13639097b19388432a6377c4b013420ed1033e68b6e315880cf2d5200682499d9ca225c1d95202215df1dffe7f81b4d64ea1a077bf21a06caa0133c6024133b263511906098106e178f0d213aee0ca3b5de0c54c3de0b82cc0608ec82fa0654c989030406ab02c31dfc
  | 5, 1 => 0xffbc93c6fe46edd9fe405efbf86413a0f71c1030ef7ae3d8ee315ae0edd0e987ed3afeafe8cd6980e844f9b8e5fc05cee22d262ae14fad66de56981fdd1a5b1cda40f4bbd4a29754cdb65a83cd25c312cc6287ebcba49ca0c8373744c7c325e0c77dfd96c53514b2c3113127c235b7cbc1286176c10efda3bd8f18f2ba346190b9680144b5a82bdcb434601db17c0975ad84e8dfab23472daaf99a0ba97894e9a73d5e7fa4c957ffa2ff1743a05316119f36a4059e8c9e8199bd0b2a968316db9396272592bd003a
  | 6, 0 => 0x1765f31f173fcca616e53d67167b58e816541029146dd67813e889c513b13c8e137eabf9131d12f712e6d71512a8bcce126c23b311a2fa931182c6e910ee9665108dfb000ffa615b0fb57c4d0f39231c0efc98350eccb7400ea563de0dfe87010da2053a0d8687440d2a11440c76b2fc0b8dbacc0b760dc10a839a020a5a9dcf0a3edfed0a077844097f425508eb11d108e5813108e5298e08c07176082a1dbb071ebcc6070b6e2706e4120e06e40dd106b6b95905ff187405810d2f0573298d0567fa510524aa2c04cef88a0462e1350438fa7d03fe10b503e8417902f2e5b202d338cd02a69759027b432e023e59480084b00c00412c3d001f23880010041b
  | 6, 1 => 0x2afc2a3f2a7a04d9298caa252967649129282edc2866bf56285367de27bf8f032791efa12709954426a6019926785010263e6c742620b9262608ac4425f4a3ac25b515bc254f9c3424ebf29024313815241a1c8a23a8da9423760ef322cb4d0d228dce7421f40ce021d6d25821bc88db212acd6b20d3d93220a99be120928fd82090380e204765262039fdd7201ddecc201d075f2014b8841fe205301f9748ee1f04e6621eef54901ec054711ea7e76f1de8e6291d815c911d7550671cb356241c37570e1c321cbe1bdc203c1b8989a61af080381ae554351a2bcba219f58fc019b7757918b1b33e18a1f77718917f94185ae1601841966d17b900e11783d36c
  | 6, 2 => 0x40d19f57405380cd3fa021c53ef14cd93ec0ecb33ebf5c103eb259673e51fe3b3e26d9273cc117773bd37f5f3bcc4b8e3b7a7d2d3b5893fa3b3a508c3aefc9ab3a7dbf433a728eb639aa4f6c39a6d15b395f96ae394fcac6394c3f4b390d0b543839ba7d371c7d3736e6415536a8270e364fd84c364134b43628707535e23bea35bd9f7035a264d3358231293571527635636ed435389f973506da8334bd92e334b9efcf3456a4b4344b14f13423d1bf340c055d33f5467333e111003376f899329818b032008a2930bf5dbd2fdad49c2f8a205c2f748e8a2f5852db2f3679eb2f364e4c2d7eac952d6929782d4599c22cfd4cb22ceb23a22c5e54df2c05dd8b
  | 6, 3 => 0x545b3fd851a3b229514d96cf512aa5c450fcb6f250c083ea4f852c6d4f5a6fd74efc1e434ed88a534ed591294ecd1a174eb45f814eb232304e2ee3624d8edfa44d71a1d84ce69ba94c272b804b6645494b3060ba4a5305234a4de9fd4a4282984a0e520d49b1cb3f499b5245494d6eaf494735504926b51048bfad1f4881c4db4856c31047a969a647a379854798997147623978466a84624644557045eb319d45d63c9845c4616d453591d244e3171544290d3c4421a80f43cfd02243a5743a43611f16433fa33f4303f2f442ed00d242e2380a42a5c751426d9733422d12f3421efd3341f44f354197cdb1419260b741814761417c5d42417ae7e741730c30
  | 6, 4 => 0x6821124f67a812d06700302366fae65966e4cb6d667b89e26650bc98661766a565ff6a2e65c7f1e165c050c6657276706539ae4664ef0a7e64818a936452eb0d641557546412729763c28334632c34926327452262d8cb5d62b51302628562b16280cd086226436761f0cf70618a08806186cf606136ff886131d9e860c081b7602bb2d35fd2e99f5fae7b465f16df6a5ec6a52c5e71f8f65dc250ec5db3e79c5d03b9ec5bfa05395bc4aaa55bb7c6685bb55b165b59c6745a85e437592a4abf58dbfe4c58d7e68458c2049758bcfd2358ac93265883ea5057d8b516577e281556a52ef1563267f655c688bf557784d6554f324854f6b5bf549d984f547db453
  | 6, 5 => 0x7e6b005c7de26d157dd29a7c7da27d9b7d9e80da7cc86c177c8d51b07bf891e37bc583277ba061757aff326e7ace9f557aa499317a98c0657a4876117a2be2bb7a1a3cad79c4775579bc3e827988050b7976ef167891b1e478734632784a37a4779a8f9a776a2b53772d50a876e41f85765ac9a9764d3db5760b20f275346f6c7452eaad74391d8f741f876772d87a3472410609720f427a71fe05ed71b8b9ee71a8d4f0718e49e4706fc19e6ff14a9a6fcecbca6f68b0726ee8d5556ee192206e6a04f06e3412e76e1aba406e02eec26df384186db1357f6d5d4dc16cb04ad66c5e9d666c55d0e46ba2e3c56b7905a66b437eae6b2ac9b66a9b66bd689eda76
  | 6, 6 => 0x9223dc8591d7069f9180cfe5916748739129b39190fb286990d9bb3a90bd79358fe4fa828f8cf8c18f7d1bab8f6a7ab58f4be6f88ed8ce4f8e26e5f78d7ea7078d7584e38ce6acb38c6185ee8c0b847c8b34a47b8b3305c98b047cde8ae435ad8a7a9db889aec08a897fd931891a900688b703e6883d2e4d87f329e787bf84e18779fbe087347efa86acf24a862eae4f8614974685a4a1268577d88584fccbd184ead95984e61796849fcae68490d644847b5ba08446c8f8840206a983e1371583b6318782e54302828bfb40827719248232a1da81dd580081aeace1819b4b08818d60468103242c80f382ad7fefa5537f9e142e7f5d02fb7f5b88137e78e3fe
  | 6, 7 => 0xa7b0e629a76b4f4da7454648a6768364a6661967a63d7091a60b524da4bc745ba4a14780a406231da2dee76ea296fa28a26028aca24d3e86a204a732a14b3eada133f4d3a0fdb8f1a0bf9eaaa01763469fb9dc6f9f6861d19f67cab99f6427a59f5dd7f59f2eb7e69ece09959ea165819e6e1c509e2dbe589dccd3d09d1ecbc39d1633789c8b5c7e9c7f14889c7675b69c6f54319c24f22d9c029e899b6995939b5bb1f19b52b2589b27740c9a3c860299b00c5c99428cac99179fc898f5ebb898b5e8a797ef9c3996dc14bf96793360958263799522500394759ec3942d0a4993962725936a0d26934f2dc4934b8bf092f9ae429291bd31927e36f292378418
  | 6, 8 => 0xba839583b8feb566b8a2345fb854ecfeb853a286b8459233b7e923a8b75e26bbb749d50ab6f74182b63ea31cb6187b80b5681dccb541d441b53b688ab533f09fb4ed1118b4cb0439b4576ebcb4081b57b3a676ceb369e4f5b3667e10b317d1a7b2a179deb2a00218b28503beb2454cc9b1cfb381b194ccd3b153004db0b62913b0499080b0167aacb0041179afedb434afb9bfd8afa67aadaf7ea0c3af5aa227aef48215aeb1faadae7a07f8ae651889adae2acaad81abe0ad818e10ad2c0b55ad245454acbd3eedac637b96ac3c988dac207a85ac0d8531abac5084ab81ec76ab6b67d5aaf860f8aac31883aa4ba25ea95c913da8fc3611a8cc5a0fa8255610
  | 6, 9 => 0xce5e6197cdb5173bcd95b740cd56adafcd4223a3cd27b1f8cd029b64cccc8a9ecc90497ccc724561cc562656cc3dbb03cbfdef38cb69fc21cb5b9707cb1a2b04cad7f953ca2828fbca0622f2ca011952c9ea613bc9ccce99c9ac6cdec8e88be6c8897092c88028c4c85246a6c80f6476c7e9128dc7d9c888c75cace6c6fa342cc614d73bc582e40ac576664ec52d6e65c512954ac4f09b0fc406c3f6c3a85e1ec36f2174c32e2226c3248b03c2d474bfc1fd94bec1f7f2dcc1c74be6c1438dfbc11e285ec0aefa8cc09e976cc060a091bfb9dd08bf8a4174bf625b31bebd2cbbbe3cedf8be3bf042bd542918bcf80b4bbce537febc9980eebbfbc9c3bb9554cd
  | 6, 10 => 0xe62ee863e579ce2be54da7b3e542f83be4bc10cde47e070fe3e26edde356c357e3259c4ce2923d9de271cd96e1c1513be17cf3aae0fc529ee0b0c46fe054a0c7e017b384dfddf97bdf9bd708deb9fbbcdea4ce9ede3eef08de29ad41dd889314dd580b4fdcf96d59dc530cc6dc240b61dbe1a6e5dba5c180db47ae8ddb2c04c2d8ec8c0ad8ec7b58d8326b5dd8078597d7eecd68d7c8ad1bd6d828a2d69581d4d5ba5b61d55324bed51552b6d500d448d4d9d53dd4a29754d43a869fd403029ad3ca8f6fd2b65212d23889ebd222218ed1ddd35fd1c4f305d1a51e2fd1a2bfbed1793065d0973915d02ede41d000bef7cfa8f22ecf89ee0ccf6ae6fbce6a62a9
  | 6, 11 => 0xfcae0856fc02cecffba0428cfb964055faeb22b7fad792e2fad3ffe0facfb439fac83e9afac0f34cfa9321d7f9f0e2f7f9e348d9f997bd61f914bcf6f879b5d9f86413a0f7f56088f7ca0dcff794c018f77c0b91f760f6a9f6b5bc52f6af865bf62b4b74f61649e1f6045146f5dd3d9ff5bd6269f59f4fabf549d645f52ebca3f528b1c9f4fbad49f3e2ab4ef3c7c120f2ab5983f1e83823f1dfc445f0ffaaaef09f3fd3f07657baefa703a7ef99e98eef12d323eeb6c0aeeeb213ebee39e296ee05fc0dedff4ae2ed36436aec5ed828ec5cb949ec41d777ebed4b1aeb9e1ad9eb6474eceb1a9bc8ea76f9e3e9c4d5cfe99a86a9e95e0499e6bd54c5e65219e7
  | 6, 12 => 0xffc21017ff99db15ff3a2dc7ff2ee50eff0d80a2fe6faf54fdfbf995fdf4a2a0fdaefc54fd93ab53fd6000eefd03f230fccebbc2fcbccfe5
  | 7, 0 => 0x1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147ef837147be17a14445611141f8fdd140ddc3213ec0a3313c64d7e13b478a211f546a611c9fc59108cbea2106602d20ffa615b0f88aeee0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c56f7340c23ba7d0c11c00d0b8bbf6b0b5d6d290a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806e4120e06d33f7406c8af810626d891058c8cb80544cdf60499b2c1046cf47e0451cc9a0402104d0306fda902fbbdeb02f5fddb02c7e1c60253480f01dd076b01c0cf2f0185e19d00f8abef00f26ece002f4827
  | 7, 1 => 0x30a941483092a0e2301873802ff00c9c2ee5f83b2d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2b5379482ad82ba32ad2a9b42aa95048292e66d928f2496d28dc699928a5bcb427c93ad126c74c0626b60929257200952538d78524f1d90e24c4815c24bad1af242a74e0241a19e722f2b39022d42c94225227cd2232fccd2222d26421f40ce0216845b4212bd53220bd10b42039fdd71ed943511eb180c41e1b1b781d0c61251c7f660e1c567a591c1160c61c02e4e51b9b06e31b96e8611b30b0d61ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b418bc18ae18b98c20189246be17c2485d
  | 7, 2 => 0x477294e6470ecdb246f3f1d646e757da46cd9c5045d1eda14541e848452bb7f644efaef644aae862448b58424488eff643cfd02243a4bde94303f2f442a809fe41ba41a0419260b7417604ab409f8ab4408d4406405648193fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d99f5103d7b1e3a3d084ce73cc117773ca49d893c5cd0913bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a4179283a3b4fbd3a2919be391c69b53913ae5c3889bf72386dc67538495668376a4f693661bf2535db2393358f846f35895b0434d1c21a34bd92e33423d1bf33ac494933513a6031c32ec331b30d7c317904b9315f0dca313507a630c2219f30bf5dbd30b17a1b
  | 7, 3 => 0x63ff7f4763d8096f62a89ff762125aeb61b3740a60c081b7608a602b6013f4555fecffb25faaa4325db7a25f5d3edab75d017f515b8b47325b1760205a910ab55a0f56b1592b668a58bcfd235883ea5057c4634856c7b29456713ef9563a3637560409b255fdc57d555e780a54bb11625391b86c538ed0be537f76e65310cae852b2351452652dd55164663951529dc450c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54def43ed4d2f3c8a4d2885244cd3f7294cae6cf64ca3de694c8d80f44c50a0f34c1021324b36c4a04b0d465449d837ae49c137dd49a1a3af493d4cfb48bfad1f48be36e948a30f4847f7376147e5621747c09368
  | 7, 4 => 0x7c7dc63b7c3a52057b7c8fb07ac3e1087a98c0657a5ac63379ff8fe979fc07f6795af53878e4f5a278ba6f2e77cbd182773a3b4c770282c076abcfae764d3db575a33707748bed82739f2b397278be2071e3fb2171cfa26f71a8d4f0711403f870f150466f7a8d556f36b6b86ee55b736e4243826dad8e6a6d7b8cdc6d5d4dc16cb455396c96dad26bfb0bf96bf88c416bbf6b7e6afb3f026ad542766a75398c6a2f9d676a04d46d69da458569904ec969415288690b0d3968f8c50e68c0f37f6874221a686021f667e36ec2679e3ab8679b211f675a94b06722ad0067108e5267103ec5664a2e4d6640f86d6608c413655e0be164bb1a68644d15206438425e
  | 7, 5 => 0x94dbd1b494acc95294ab5faf9492ddb2943d5a679437159c935864a69353153f93494f8992a935379244de839242763790dec3a290943691902d5b0c8f8b65ae8f0950aa8ed4acb68e6a85208d8425078cea63e38cac4f718c8fab938c6c5e0d8c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8ae474e18ac1d328895dd9a188c8f86087b4a88f878389bf87263362868acfaf861a5c8185db428985b3ccb1859d96c6857f377784fccbd184d2c17584689b4d842625b584135e9584013fe783b8206d83b31a7d83490ab08302b3d682e694cb824f20f6824ebd768130b34b8128f3f380b185228077f719804dee4d7f2d59fd7e0ce9f17dd7bdf57db0481d
  | 7, 6 => 0xae08364cadf62d26adf473f8ad7136f2acd99b96aba7945fab7128a0aabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8d53ae9a8aceb64a888922ba837e8f9a7de7870a77db8c7a6bea662a64e8b36a5ef21d7a5dd0329a5cfa42ba4a77657a42a80b8a4234630a3ac4ce7a312e913a304b735a1f4e361a0c6aa12a039bc45a022680c9f57d0349e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a31aaa699d4553f9972845b9941b91698fd6fd798e90a559839f57d97e4107297942172967edfc8966e67f095feb81b956af0e495546bd094ea2150
  | 7, 7 => 0xc68acfd0c66c1ee5c629c73fc5ca4838c58557c3c5825014c55b362bc4da6697c4cca2acc47d69b0c3753fb4c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0cf08e9c0a94172c060a091c02871dec026c9e4bf75efa6bef995f1bebd2cbbbe769f18be620e8cbdf4d4f6bdbc8780bd15572dbc1d1430bbfbc9c3bb5f66ffbab4727aba47a138ba2b822dba11faf3b99fd817b9653685b95ca379b8db3bf4b8b93da7b7f96484b7794bf6b749d50ab65b2236b60aa1c8b5e0fc76b5c668b8b4ed1118b4659c05b40748eeb275c1e6b19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b03b1c5faf99e6ccaf359018af0a244eaef48215
  | 7, 8 => 0xe17cf3aae173acfee010dfbadfb8f64bdf1b03fddea4ce9ede53bb01ddb2f137dd44ebefdcf66048dccedae9dc851221dc5b1b28dc06615adb7c6105db2c04c2db27b5cbdae1e332dabcacbbdab6ff36da067d68d982c8fbd8ec7b58d80e38fad7fdd228d7fb8f7bd7c3a15ed65b2656d6363344d5f72ec6d4b5a9d7d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed111535ad0bc3a17d03a22d3cff609b7cedaf033ce16f6e3cdef810bcd52d7cdcc724561cc3c097fcbfdef38cbbcb7cecb78c448cb3cc489caf82cfdcad7f953c9d81675c9ad816cc9ac6cdec98e47ffc972257ac90dcec6c8edb51ec8357a45c82a4e78c7abb727
  | 7, 9 => 0xfab21684faa3a2ccfa359d84f9a8b337f92dd199f8ec2452f80adb2cf8037aa5f77c0b91f75ba0adf61649e1f542c7dcf528b1c9f46969daf3caa704f3c7c120f3181916f303c3f4f1dccc71efb5a3deef6634edef2e9b0feeca28f2ee9b0dd6ee18b783ee12c54dedacebaced6973f8ed36436aece046c1ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aeb7c0bb4eb406b8feace13c6eac36ef1eab44034eaa4b7c1ea5d0618e9e3dfc4e9a9cac8e9a376e3e9877a69e9430aa7e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e4386609e2760958e1f09bdde1edd638e1df1b87e183f5d5
  | 7, 10 => 0xffb3f673ff89d50dff18459fff123350ff0a3806fee73185fee14d72febb539efe073c2afdf4a2a0fddfc652fd76da79fd1304b1fcd4c3e5fcbe9363fc4e4806fbadfa39fb6d2ecffac83e9a
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd1826e42438269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeecceecceecceecc0000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ff00f00000000000000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ff00ff00a000a000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 2 => 0xff000000ff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000ff00ff00a800a800000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 0, 3 => 0xffffcccc00000000000000000000000000000000000000000000000000000000cccc8888cccc88880000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ffffff0000000000
  | 0, 4 => 0xeeee0000eeee0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c000000000000000000000000000000000000000000000000000ff00ffffffffff000000000000000000000000000000000000000000000000aaaaaaaaaa88aa8800000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000ff0000ffff0000ff
  | 0, 5 => 0x5577557755775577000000000000000000000000000000000000000000000000ff00ff00f000a0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000cc33cc33cc33cc33
  | 0, 6 => 0xfff0ff00f0f00000000000000000000000000000000000000000000000000000ff00ff0030003000000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f
  | 0, 7 => 0xee00ee00ee00ee00000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffccff0000000000000000000000000000000000000000000000000000000000f0c0f000f0c0f000000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff88ff8888888888000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000ffaaffaa00000000
  | 0, 8 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000000ff00ff5fff5fff000000000000000000000000000000000000000000000000aaaa5555aaaa55550000000000000000000000000000000000000000000000000f0f0fff0f0f0fff
  | 0, 9 => 0xff00ff00f000f000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000cccccccc88888888
  | 0, 10 => 0x9999999999999999000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f000000000000000000000000000000000000000000000000fafafafafafafafa00000000000000000000000000000000000000000000000033cc33cc33cc33cc
  | 0, 11 => 0xf3f0f3f0f3f0f3f000000000000000000000000000000000000000000000000fff00000f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000f050f050f050f050000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000faf00000faf0000000000000000000000000000000000000000000000000000055aa55aa55aa55aa
  | 0, 12 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000ff88ff8800000000000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c
  | 0, 13 => 0xffcc0000ffcc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000005f5f00005f5f00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffc00000ffc00000
  | 0, 14 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ccffccffccffccff0000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 0, 15 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 1, 0 => 0xf0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000fa00fa0000000000000000000000000000000000000000000000000000000000ffff0033ffff003300000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000f0faf0faf0faf0fa00000000000000000000000000000000000000000000000000ff00ff00f000f0
  | 1, 1 => 0xffccffcc0000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000005ff05ff05ff05ff
  | 1, 2 => 0xcccccccc00000000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 1, 3 => 0xffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ffffffffcccccccc
  | 1, 4 => 0xff55ff00ff55ff000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 1, 5 => 0xff00ff00ffccffcc000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000fffffffff0f00000
  | 1, 6 => 0xff00ff00ff55ff55000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000ffccff88ffccff88000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000fe00fe00fe00fe00
  | 1, 7 => 0xffffffff00cc00cc0000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000fc00fc00fc00fc000000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ea00ea00ea00ea0000000000000000000000000000000000000000000000000000ff00ff55ff55ff
  | 1, 8 => 0xaaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ff0fff0fff0fff0f00000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000ffffffff00550055
  | 1, 9 => 0x5050505050505050000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ccff00ffccff00ff000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ffffffff00ff0000000000000000000000000000000000000000000000000000ff00ff0088008800
  | 1, 10 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000fffffffff0f0a0a00000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 1, 11 => 0xfffff000fffff000000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffff0000aaaa000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ff00ff00330033000000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f000000000000000000000000000000000000000000000000ffffffff00aa00aa000000000000000000000000000000000000000000000000aaaa8888aaaa8888
  | 1, 12 => 0xfa00fa00aa00aa000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffffffff00f000f00000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000ff00f000f000f000
  | 1, 13 => 0xff00ff0fff0fff00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000fa00fa00f000f0000000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffff0000ffffaaaa000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ffff1111ffff11110000000000000000000000000000000000000000000000000f0f0f000f0f0f00
  | 1, 14 => 0xff11ff11ff11ff11000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000cfcf0000cfcf0000000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0
  | 1, 15 => 0xff550000ff550000000000000000000000000000000000000000000000000000ff00ff00cc000000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff00ff00ff00aa0000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000007070707070707070000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8
  | 2, 0 => 0xff00ff00ff00f000000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ffffffff000f000f000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000ffcc0000cccc00000000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000ffff00aaffff00aa000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8
  | 2, 1 => 0xf000f000f000f000000000000000000000000000000000000000000000000f3f30000f3f3000000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000ffccff00cccc0000
  | 2, 2 => 0x5f5f5f5f0000000000000000000000000000000000000000000000000000000077777777000000000000000000000000000000000000000000000000ee00ee000000000000000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f0000000000000000000000000000000000000000000000000707070707070707000000000000000000000000000000000000000000000000ffffffffa8a8a8a8000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 2, 3 => 0xffff0000ffff333300000000000000000000000000000000000000000000000088ff88ff88ff88ff000000000000000000000000000000000000000000000000ff80ff80ff80ff8000000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ff00ff00fa00fa0000000000000000000000000000000000000000000000000000000000ffffff00
  | 2, 4 => 0xff000000ff0000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ffa0ffa0a0a0a0a00000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000077007700770077
  | 2, 5 => 0x3300ff003300ff000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000f300f300f300f300000000000000000000000000000000000000000000000000ff33ff33ff33ff3300000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 2, 6 => 0xffff0000ffff0f0f000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa0000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555
  | 2, 7 => 0xaaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000ff00f000ff00f0000000000000000000000000000000000000000000000000ee00ee00aa00aa000000000000000000000000000000000000000000000000000000777700007777000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000ffff000055550000
  | 2, 8 => 0xccccc8c8ccccc8c8000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ff33ff3300000000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffff0505ffff05050000000000000000000000000000000000000000000000000000ffff0000f0f0
  | 2, 9 => 0xf3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000ffff555500000000000000000000000000000000000000000000000000000000000000000f0fffff000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f000000000000000000000000000000000000000000000000000000000ffffcccc
  | 2, 10 => 0x3333ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ff0fff0f00000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ff00ff00f0000000
  | 2, 11 => 0xfff0fff0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f3
  | 2, 12 => 0xf0f0f0f0000000000000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000ffffa000ffffa0000000000000000000000000000000000000000000000000007777777777777777
  | 2, 13 => 0xfffff0f0f0f0f0f0000000000000000000000000000000000000000000000000aaaaaa00aaaaaa0000000000000000000000000000000000000000000000000000ff00ff00aa00aa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee000000000000000000000000000000000000000000000000ff55ff55000000000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f
  | 2, 14 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000ccccccccc0c0c0c000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000
  | 2, 15 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff00
  | 3, 0 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0
  | 3, 1 => 0xfffafffafffafffa00000000000000000000000000000000000000000000000000000000cccccccc0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000fcfcccccfcfccccc
  | 3, 2 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 3, 3 => 0xff00ff00ff00000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 3, 4 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000fffcfffcfffcfffc0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ffffff00ffff0000
  | 3, 5 => 0xc000c000c000c000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fffffffffffff0f0
  | 3, 6 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 3, 7 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008080808080808080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xf840101e00282410010d8754180a0800438a0a04864021b50d02432010028602e160080142a100405000a0a0982002005060401012002830141008801408100780400a0e068200200506008020005a828120803819406050100400a040180802005
  | 5, 0, 1 => 0x5024320010a82820300080141409040045ea0a170200200505024021b16a8243201000754122c1500400a0c158a802295060281028002830202713019414091280400a0a040043624505024100111a80c040100089414090406c42a0c1002002005
  | 5, 0, 2 => 0x1f0ec10010028287a3c008014182b1500400a321d82002005050e810011ca82870080086d414371500400a0a1b020020050602820011aa828320100091414091a00400a0c05058021b5060a8020019a8c8203100801418170b00452a0c0d05802005
  | 5, 0, 3 => 0x250ac5401002924200800801418030780400a3e08020900050485c2c0100283014010011d4182b008008ca0a08114884350600c040114a828100100109418100400482a1805020021b51582454010028302e010010141808138fc0ca0a0682002295
  | 5, 0, 4 => 0x602820082ba830562a00085414092b15400a0c05150020050502454440028286c08000854143b04004a6a09018080200506040a4010028281a510090d4180a04000a0a32279380200505040100126a83034082606d4140d0400400a0a0482096005
  | 5, 0, 5 => 0x502478010028281219008a5414620400436a0c0502002615060282000302978122a00801418170b00042a0a04804005f5061785401002854205d008014180a0417036a0c05064981b505024b60114a828b40800801418591500400a0c0502002585
  | 5, 0, 6 => 0x5034020016a8281219008014180a1f8980ca1a04820021b50513cce0100283006020008541410330980ca0a0496c02005158a80200112830202c2210d414100419400a0a068200021506028c84421a83014100418d41a08008003aa0a04820021b5
  | 5, 0, 7 => 0x18681500400a170b00400225
  | 6, 0, 0 => 0x61d010011c8758180a0802002736050241072008018181004004007163802820510090d8181004004006f6060282008370018181004004006d606028a201219b18200904000421d606040106b138198144a08004002d606028a2640090d8186a0803c02006080245808008018d21027004001d6
  | 6, 0, 1 => 0x61f8200800801820083309c020060802002290e889834100400400226051f41208008a58180304008020060602820083e00181810288b00243634828204e00085818103d954001d63d028200800801814791e82002006061e02001001dd818760802000216060287608008a5818750b82002296
  | 6, 0, 2 => 0x504010291088981409040a8020060504010010d8898180a0821c020063d0290c08008018180a08020d60660602820852a8018146442020020060620c2008008018180a3e82000826060282081008018180a3a02072216060281001002018fe0a0802000216061d414080086d8180a080d002006
  | 6, 0, 3 => 0x62402008000858141004004008f6060290c08358198180a08004008e6060289e08008a58180a08234008c6060204e3f008018180a45804008a6050401208358198120800800721d6020401001000759121004004001d6060281001002218200800800481d6060200229360758181a04004006c6
  | 6, 0, 4 => 0x4b0281208008018d4100480802006060292a08008018180a0809800066051141001001b181810008005a1d60502410001c8858080a08020002164482820080008581410040004224605114c808008018180a040a4426c60604010014a24d8141049004002d60602810010d9b19221508004002d6
  | 6, 0, 5 => 0x6028fa192600182045160200200606028103f008018180a040fc020660513c10014b80193e0a08020029e6060293a080080182009008005a1d6060ac202a008018180a4e0a8020064d8282008008019303e080212e006050401001002698180a0182002296060293208008019300a0425c006c6
  | 6, 0, 6 => 0x540282008000858181042804001d605024103f008018180a5382002296051281001001b18180a081ec00a66052941208008a58180a520200200606029462a008018180a08000422d6061f4104c000759440a0802000216508282008008018180a080202800606028fa082e001808a00802002006
  | 6, 0, 7 => 0x60295e080080183e100400556006060282008570018180a3a004722d60502002001c8918fe0a08004002d6052b42008008a5818ac082ac002d6060295408008018180a04004981b6050401200108b5814370802002006050241001001198181a040a8020060602820a9008018140904004008a6
  | 6, 0, 8 => 0x60404c0100075818100409c02296060287608008018180a5982002006158401208008018149c048200200619040104e008018180e08020002160602820440010d81410008a45a2260602812080086d9120a04004526c6590401001588758180a040a8021b6060282085000858180a5802002006
  | 6, 0, 9 => 0x60296e080080181410008005a246060280229169b18143b04820020063a8242e0800801814b61500400226060402e160080182008008003a226062d42008008018189008004002d61f040104e008018147d0482002006590282008588858180a3e82168006060402c0100075814100c80400226
  | 6, 0, 10 => 0xa84010015e8018186404004001d65f8281001001b18180a0809800216488541001001b18180a0802000be605128102a008019300a080217a006050257808008018140900800722d6020282001000b59120a08004002d6050241001002ed9740a08020020060602810b9008018180a0400400b86
  | 6, 0, 11 => 0x60c82008000858701004004001d6060298401003118180a3c82002296062402085008019120a0400400c36053081208008018180a0802002296380401001000758180800800d81d60802002000eb05814100400042226060283201001b19220a2782002006600282008008018180a0805800216
  | 6, 0, 12 => 0x648281001001b1814740400472226050401208008a58d232081380200605040100010b059500a08004002d605041900800801940100482002946060282008220a58d20a080c4020065604010ab000898180a278200200606028c808000858180a040058ec660602810011cb158120800800d81d6
  | 6, 0, 13 => 0x5025a208008018180a0834002cf60f840100100075818ce0802002cd6050e02008000858180a43020022960513c1208008018d20a27004006c606028fa4c000b58183e080200021638028200800085814103d954002260602810cc008019960904004001d6060281000109b18180a0802002ca6
  | 6, 0, 14 => 0x50240608008018180a3d954006c6060382001000b58180a0b00400396658281208000858180a0802002d5606028200800b518fe0a04004006c6698282008008018301004004001d6062b010ab001b18180a080209600606040100100349818101602000216060280608008018140904000426c6
  | 6, 0, 15 => 0x348287608008019b20a080200200606280200800b618180a0486402006590282001588b58300a080200021606029ae2a0080181408008a4d82263e868120800801814100682002006051d07008008e58180a08358020060529412080080183e0a0802000216480401001000898f41004004001d6
  | 6, 1, 0 => 0x250ac2008008018180a0401c98006020281001001b181410008005a22606029b608008019120a04004006c6050e01001000e58140800800486c6048205401000758189004004006c6051f412080086d81810041ac0c1d60fa802008008018180a0800400da63d0282008000859581f0802156006
  | 6, 1, 1 => 0x604010010038981410008005ac16051f4104c000898180a0815400e1606029c008008018180a32004002d6060c82001000b581409040a80021608020cc0100075818ac080203c0060637c2002008019bc1508020020066e8282008008018181001808020060602820dc2a8018181a0802002296
  | 6, 1, 2 => 0x602820562a80181410041980021600030562a00801414102282002296050410a0100089814090400400e66060f82001000b5818170400400e5605041c808000858e00a08004002d6080241027008018180a080a888006718281001001b18300a0400400396050241019008018180a008005a6c6
  | 6, 1, 3 => 0x658281201000b59d61004004002263d2402008008019d40a0802002006060207e0100075818e90802002006590c82008008018181016004002d6070401001000898180a0800400e8606029ce080080181409008005a6c6061a82002000859300a080212e296540281001001b18143808004002d6
  | 6, 1, 4 => 0x568682008008019120a048200200605218c408008018180e04004006c606028103f000858300a08004002d606028200822001814081500400246060281072003b98144a08020022960f8282001000b58180a7682002006590f82008008018180a42804006c6050241001003b181810000845a1d6
  | 6, 1, 5 => 0x79028200800801814102700400f1606028205b008a59640a04005626c60600c100155801814100482088006062d8562a00801814100b00400226060290c08008018f40a08004002d6050404c01000898180a083c002006060281001003bd8e00e080200200606240200835819814790482002006
  | 6, 1, 6 => 0x602820512210d8000c0b85802005060282c01001b18147d048640200606028206b030b58182b0802000216060284c01001b1814640400400226190401001000898183b04004001d60602820f500801818107a004002d6052181208008018180a081440243679828200800801814ad08020021b6
  | 6, 1, 7 => 0x61d42e08000858180a0400400fa60513c104e008018180a0800400f9606028200800be18180a7b820020061f0401001000898f40a08214020060602820010017d9ec0a08020020060504012510090d8fa0904004001d6050245401000b58140800800d8226380281a08008018d4040800802006
  | 6, 1, 8 => 0x60282019008a58190008020020060502454012a80182008000843a226063fc2008008a58147d04820002160502002003630592215080200229605041fc08008018141033004002d60602820fd0090d8202c0400400226060c81001001b19f80a080200229606029f608008018180a1d82000216
  | 6, 1, 9 => 0x6418200800801a0a0a08020020060c0282016008018143804004006c60602a0808008e58182c3202002006060296c2a008a58181004004521d6818401208008018180a3c8f002006060401001004098183e04004006c6064041001001b18180a080f002006380281001001b18180a08214d6066
  | 6, 1, 10 => 0x60294801000b58190b08020010a6020401002008018180a08020522160628020084a0858180a08020021b60602a1208008018180a1f804002d6060200021360758200904004521d6054202008008018341004820020060602a0e08008018184f04004001d6060b01001001b1814151d82002006
  | 6, 1, 11 => 0x60421c0800085818ac0802156296060400401004358d20a279380200606028206b13019818df0b82002006051f41001000918141004820522160504012080086d8300a04004006c659028200800c318180304004001d6060289e08000858bc10048200200634828204e008a583e0a04004006c6
  | 6, 1, 12 => 0x5040cc26008018180a0800401126888282008008018180a0182000216060ac2001000b58180a081ecaa2960602a202a008018180a081ec88006000281a08008014f40a04004006c605040106b030898180a43020021b60602854010043d8d20a0819c020063f8282008008a5814102282088006
  | 6, 1, 13 => 0x62800608008018180a04005683960504010010046181410040040117605040100100459814081fc5402006350400401000898180a1d804002d6061d42e01000b58180a041ac0c6c605040a2450090d95a1004004001d6060290201001b181410040040114689828200800801814ad0806402006
  | 6, 1, 14 => 0x502410011c8a58080a0802002296448282008008a58000c0180802005050401001148918180a8e8200200608004002d0e889818b508004002d606028205b008019120800800d81d6051f41201000b58180a04004011c6062402008008a582a1004004011b606028e80800c698180a8c82002006
  | 6, 1, 15 => 0x602820010048581801000b4d81d60602810010048181410000845a22606029b608000859120a04000426c60606820080086d814081f804002260647c2008008018186a01004006c605020cc01001b18180a1f898020066e8401001000758180a04004011e606028e8080086d814ad0802000216
  | 6, 2, 0 => 0x5f8282008008019500a0802002296060281001004958180a27804002d63d0282008358199640a08020025360500c0a08008018140904004011a602028060800801818100409c00216054902008008018180a0814403236053081201000b58180a08004522d606028212200801818a008005282d6
  | 6, 2, 1 => 0x64b42008008018180a044b002396060290c08008e58180a3e820982960502410010006d8180a9582002006052bc100100089856100400400226060282019008018180a9502000ec6060280021169b18180a0400401296050401201148b581928040040127659028760800ac58180a0815401266
  | 6, 2, 2 => 0x80241001000759640a2782002006061d42e16008018181004110001d6050401219008018180a01804002d6060282085008a58180a3e8580200606028200898801814100400563306060281001004bd8180a970a802006050241007008018180a04004000b6050241001003198180a5b0a802006
  | 6, 2, 3 => 0x9b028120800801a6a0a08020020060602a6808008e5814090400042ec60621810010007581876080200200606028f208000858182b04004006c6060282008000858152e048a802006060382008008a58180a5282003336052d8122a008018143b04004002260602a6408008018ea170400400226
  | 6, 2, 4 => 0xf8401002008018180a0809802296064e02008008a58180a081ecaa006064dc2008008018147d1c02002006060290c08000858180a3a020023960503410010010d814ad08004002d6054d01208008e58181028804861d6060282008038198143b0400400b160504012080008581410041accc066
  | 6, 2, 5 => 0x513c1001000898180a044f40200606028106b1f8198147d568209800605040127b2a8018181004004013c606028205121885a760a0802002006051d01208008e59120a008005a6c60602820019d4e58141004004522265004010014a0898180a08058022965604012085580181001001b03a226
  | 6, 2, 6 => 0x60281001149b18ea180b8200200606028562a00801818a004005286c605040100114b058181a0806402006062402008008018300a3e8200200606028c808008a582a100419c02006050200021360898180a0814403266060404e01000b5818320802002296060281001004f98180a5b00400466
  | 6, 2, 7 => 0x4804012080080181941080200200605024042a008018181004004014060500c10010008981409288a80200605020cc3f008018183e0802002296060ac102a008018140904004003960502410011c8198e00a0802002296448282008008019300a1d8200200606028200800cfd818322782002006
  | 6, 2, 8 => 0x60282008a380181810040a4421d6658281208008a58181a08020002160604010010d875818904302002006750282001000b586410040052e00606028205d008018180a08064021b6060405808008a58180a080228d456055102008000858140904004526c6060282008a1d09814380802002296
  | 6, 2, 9 => 0x602820080d8858141004804002d6050401001005298180a08110002d6060282149008018300a08020022964c04010970007587c10040052e0060f8282008008a5814100400401486081141001000759c60a080200200606028f201000b58000a04820021b5060282001000b59440a0802002006
  | 6, 2, 10 => 0x52b41001001b18147d0482098006060404e2600801814b6250a802006060282085008018941004004001d66c8281001001b1a980a080200200606028104c002ed8143a0802002006060290c01000b5814102282000216060282001001018f40a0802002296a58282008008a58180a3e82098006
  | 6, 2, 11 => 0x70401208008018140904548020060512820080008581401000b4d822605024102a008a58140904004015160602820080088d8141004a1402006063ac200800801818170405802006060282085220018200813804002260603820080080181410a80200200606028214f005398180aa682002006
  | 6, 2, 12 => 0x6028215800801814100400401576060282016008019300a0802090006060281a08008018186a08008022960602820260080181810042ac01566aa828120800801814100419802296060282025008018180813804006c6055502001000b58180aa982002006060290c8500801814092b02002006
  | 6, 2, 13 => 0x50401001003058180a040fc02296050241001005718180a320200200606028215b00801814100485802006050401044000898180a08020015a6050401226008018180aac820020060604002291687581810160a802006060682001000b58180a08021fa066051e41001000898180e0814402436
  | 6, 2, 14 => 0x28121900801419010802002006190401208008018180a320208800638028200800801818b615004001d6060282029108b58186a0180802006052181001000898180a04004006c6061f43408260018180a08004362d602040100155801818100c804001d6052b4102a008018180a0857402006
  | 6, 2, 15 => 0x60282019000858180a080200d656b202820080058d814100400401626065842008008019300a0825c002d606028200835d81814102880486226050241001001b18141004004015f648854200800085818a008020035e6060281044001b18180a08020022f6050408a01000b5814093202002006
  | 6, 3, 0 => 0x60281001005b58182b0802002296060405808220018180a08004016c6050401001005ad8180a5b0a800216055a82008008a58181004000421d606028200121da5ad00a08004016760602a560800085814100425c0166606028fa082606d87c100482002006
  | 7, 0, 0 => 0x3014a50802002007000301410040004363700031be0a08020020070003014b604004006c7000301410018200200700000300a0802002006000301410820200200700030141004004016e700244181004004001d700030ea0a040040039700030141004004013070032c180a080200021700030147d3a02002007000003e0a080200200600030200835804001d700590180a0802000217
  | 7, 0, 1 => 0x301410040040173700030141000a5c002d7000301410b902002007002c8180a0802002297005c4180a080200200700244180a0802000217000301410040040170700032de0a0802002007000301410041ac00217000282008008007222700030200800930001d700000f40a080200200600030d41004004001d7000301410009540043700030141004004b800700030fa1a0802002007
  | 7, 0, 2 => 0x301410040012821700030141004004522d7000301410ba820020070003014740802002297000001409040a80200600030140800800726c700030ea0a08004002d700000180a08020d6066000301410041300021700030d40a080200021700030140800800d8ee700030200904004001d700030200815004001d700030141004006e800700030147d08020021b7000301c100400400437
  | 7, 0, 3 => 0x186a080080200600030141004004016970003014106b82002007001fc180a08020020070000014100419802006000301410040040145700032ee0a0802002007000301410048200021700030d4a008020020070002820080100400227000301410040a800217000301410bb020020070002820510400400227000301410040040053700224141004004006c700031580a0802002297
  | 7, 0, 4 => 0x32f00a080200200700028200904004001d7000001810008005a1d6000301410040067400700030141004004014e7000301451320200200700030141004004aa2970003014b6040a80200700030141004005680070003014100400400e670003014100400400297000301410040040c2970003014100400488007000282008008008622700031401004004009470003014100406402007
  | 7, 0, 5 => 0x1a414100413802007001c01410040040043700000180a08000422d600030205116020020070003014100400400ec700030140800800866c700000180a040fc0200600030140800930003970032c180a08004002d7000282009040040029700032f20a080200200700030140801004006c70002820090b8200200700030145104004006c7000301410008005a6c70003014100400452227
  | 7, 0, 6 => 0x30141004004014270028014100482002007001d41410040040022700030ea0a080580200700244180a08004002d7005ec180a08020020070003014790802002007000301409040040039700030141035804002d700224180a0802002007000301408150040039700031400a080200200700030140800800d8c370003014100400562297001a8080a080200200700032f40a0802002007
  | 7, 0, 7 => 0x30ea0a04004006c7000301410040040160700030147d080640200700031200a080200200700030141000801282d700030140800a5c006c7000301410044b00200700030141004004017d7000301486080200200700030157c0802002007001a4181004004001d700030141000930002d700000182b080200200600030d40a08004002d700030141004004529e70003014103d820aa007
  | 7, 0, 8 => 0x28200800800d8227002c8180a0802002007000301534080200200700030141004004017f7000002008008003a22600000147d0482002006001a4180a080200021700030141004004017e700260180a080200229700030141004804002d70002af810048200200700030fa1004004001d700030141015004002d7002a0180a080200200700000180a1d820020060000018750b82002006
  | 7, 0, 9 => 0x27c180a080200229700000141004000422260003014740802002007002601410040052e0070060c180a080200200700608180a0802002007002c8141004820020070002a6810048200200700030141004004010d700030141015004aa007000316c2b08020020070032c1410040040022700030147d080200021700033020a080200200700030141004004522170003014100400700007
  | 7, 0, 10 => 0x28200904004002d700000180a2782002006000319c0a080200229700244141004004002270032c180a04004006c700028e810048200200700030207b04004001d700031580a0802002007000282008358040022700000180a08020022960003014100400708007001d4300a08020020070000018a0080200294600030141004004002d700000180800800d81d60003014103589802007
  | 7, 0, 11 => 0x3014104282002007000301410042ac0021700030141004234020070003014103d8200021700030140835804006c700030f00a08004002d700030200827004001d7000282008009300022700030141004004aa007001a8141004004002270003014100400400067000301410a78200200700000180a04000426c6002b0141004820020070000014100482002296000301410008005ac47
  | 7, 0, 12 => 0x30148604004000670003014b60802002297000301410041380021700618180a080200200700030141004004008c700028200815004002270003015850802002007000301410040057a00700028200904004aa007000282009040040006700000180a0182002006000282008008012822700244180a04004006c70024414100400400b1700030140839004006c7000301c0a0802002007
  | 7, 0, 13 => 0x33160a0802002007005a0180a08004002d7000301410288040043700030148b04004006c700030140800801286c700030158a0802002007001a4180a08004002d7001c0180a0802002007000301410680200229700030141004624020070003014100400452cf70003014100400400c1700030140800930006c7000301410c402002007000301410c38200200700030d40a04004006c7
  | 7, 0, 14 => 0x30141004004010f7001a5640a0802002007000001410008005a22600001120a04004006c6000301410040047229700245300a0802002007000301410040040139700030141004004018e70003014100405802007000302008008003b8d700030147d08004002d700030141004098020070000014ad080200200600030140904004006c700030158c080200200700030140815004006c7
  | 7, 0, 15 => 0x30141000aac002d70003014103d804002d7000301410040040021700030141004004011a7002601410048200200700000180a008005a6c600640180a080200200700030200800800521d70003014c208004002d7001e8180a080200200700030152a08020020070000018100409c0200600260180a0802002007000301510080200200700030158f08020020070003014100400452cd7
  | 7, 1, 0 => 0x31581004005560070003014100401c020070003014100400400c6700030141004000434e70027c180a0802002007000282009040040021700030141004000522170003014150802000217000282008359980200700030141004004001b7000301410040040191700030140800b1c006c70003014100b820002170003014100400802297000301410288200229700030141004000421d7
  | 7, 1, 1 => 0x319c0a080200200700032500a04004006c70003140100b820020070003014b6080a8020070003014103d804aa00700378180a080200200700031401004004001d7001a41410040040022700000180a3c8200200600030ea0a3e82002007000301410c90200200700000180a080200200600030141027004002d700030140800800d88a70003014100400486297000301409040a802007
  | 7, 1, 2 => 0x301410040052e2970003014100415400067000302008008003b7d7001a4180a04004006c700031400a0802000217000301593080200200700000180a4302002006004d8180a0802002007000301408358fc02007001a41832080200200700028fa1004004002270003014100400042ec700000141004820020060003140150802002007000301410040040156700000180a0802088006
  | 7, 1, 3 => 0x296c100482002007002c8181004004001d7000302008008003b7f7000301410680200200700000140800800d82260003014100400400cf70003014740802002397000302008008003b7e700030152e080200200700030ea0a08020022970003014100403c020070003014b6080200200700030147d04004006c70003015940802002007000301410040004342700000180a0814402436
  | 7, 1, 4 => 0x301410288a802007000302008008005a1d7002c8180a08020002170003014100400400397000301410040047206700030e81004004001d70003014100b804002d70003014100400400ee7000301410008005a1d700030141004004015e700654180a080200200700030d410040080200700030141004518022970002a5c10048200200700028200800aac0022700028207b0400400227
  | 7, 1, 5 => 0x32c180a08020022970002820090400400397000332c0a0802002007000301410040c40200700030147d040049800700030141004004526c700030140800aac006c700030147b04004006c700031581004004001d7000301410040045333700000181004004521d600030141000ce8002d700000181a0802002006000301410010a80200700030141000800522d700030141508004002d7
  | 7, 1, 6 => 0x301410041ac0229700031400a08004002d70000014102282002006000302008008003a22700030147d048200200700031580a0802000217002c81415080200200700030147d040a80200700000180a080205221600030200800954001d7000302008008000c1d700000180a08020021b600030140827004006c7000301597080200200700030141004000422d70003014740802000217
  | 7, 1, 7 => 0x30200800801621d7000301410cc020020070002820090400802007000301410040004222700028200928820020070003014100400400437000301410288208800700030141004370020070003158a008020020070003014100415400217000301410040000c217000301410a78200021700244180a0802002297000282008008004573700001300a080212e0060003014102882002007
  | 7, 1, 8 => 0x282008008003a227000301410043f402007000301474040040039700033360a0802002007002601410041380200700030141004005282970002820090400400437000301410040043c0070003014100400400e1700000144a0802002006000301410040068600700030147d080209800700033340a0802002007000301410040049829700664180a080200200700030d40a0802002297
  | 7, 1, 9 => 0x2c8180a08004002d7000301410d08200200700030d40a018200200700033400a08020020070002820080080052227000301410cf8200200700028200800800459e70003014102b020020070003014100467402007000301410ce020020070002820170400400227000301410045480200700030141004001622170003014100482002297000301410040a8022970003014100400401517
  | 7, 1, 10 => 0x3014100400400a6700030141004000430a700030141004004016570003014100400401a2700030147408004002d700030140800800526c700030141504004006c7000296c4a0802002007000312010040040006700030141704004006c700030ea0a080200200700260181004004001d7006801410048200200700030140800800d81d700554180a08020020070003014100400400f17
  | 7, 1, 11 => 0x690180a08020020070003020083589c0200700032160a080200200700030141004004011b70000122150802002006000301410008005b67700030152a080200021700260180a080200021700030141004004015c7000301410045180200700031580a08004002d700030200800800421d700000180a08004522d6001d41410048200200700280141004004002270003015a30802002007
  | 7, 1, 12 => 0x200904004001d600028205122820020070032c180a080200200700590180a080200200700030141046804002d7000301410008005a22700030141004004006c700224180a04004006c7000301410040040133700000180a5b0a80200600031400a04004006c700000181004004001d600030141000954002d7000301410008000c2d7000301410320200200700000180a0806402006
  | 7, 1, 13 => 0x1a4180a0802002297000301410041ac02007000301410041ac02067002c814100400400227000301410428040006700000d20a0813802006000301417040a80200700030141000801622d70032c14100482002007000334e0a080200200700698180a080200200700000180a08020002160003014103d9440200700028200904004006c7000301410008005a8c70003014100469402007
  | 7, 1, 14 => 0x24414100482002007000301410040049800700000180a081ecaa00600030d40a080200200700028e810040040022700030147d0802002297000282009041ac0200700000180a3a02002396000316c1004004001d70003014100400400c57001a4180a278200200700000fe0a08020020060000018ac080215600600244180a08020020070000014100482000216000301410041c802007
  | 7, 1, 15 => 0x301410040a80200700033560a08020020070003014100400754007000301410046a4020070003014b60802000217006a0180a08020020070002820090400498007001a8141004820020070003014104582002007001a41410040052e007002b0141004004002270000014100400452226002c8180a04004006c7000282008008005a227002c814100400400b17000301410008005b397
  | 7, 2, 0 => 0x1120a080200200600028e838080200200700031580a04004006c7000282009040a802007000001410040040024600000180a04004526c6000301410040040166700030200800800721d70000018900802002006000301408008005a6c70002820080095400227000282008008000c2270002820090400400947000301410040040123700030147404004006c700260180a08004002d7
  | 7, 2, 1 => 0x30140800800d8227000301410041380229700258180a08020020070002820080080044c170003015ad080200200700030140800954006c7000301408008000c6c7000301410040007221700261640a080200200700033580a0802002007000301410008005a77700030141004005562970003014103d8200229700030141000800422d7000001409040040039600000080a0802002006
  | 7, 2, 2 => 0x30f00a080200200700030200800800861d700028200800800458e700030140800801626c70003014a50802002297000301410040058e00700000141004804002d60003014100400400d870003014100400400c4700001500a08020020060003014100419c02007002b03e0a080200200700030205104004001d70003014100400400e5700028faad080200200700000180a08004002d6
  | 7, 2, 3 => 0x180e0802002006006c8180a080200200700032500a080200200700244d20a0802002007000301410288200243700000180a082140200600033620a080200200700030141004008002170003014102882000217000301410d802002007000301410040040046700030141004004008a7000301410040075e007000301410d702002007000301410040fc0200700000180a3e82098006
  | 7, 2, 4 => 0x301410046d402007005a0180a080200200700030200800a5c001d7000282008008004222700001640a0802002b1600030149c08020020070003014100400401267001a4180a080200200700030140800800d9277000301410046d0020070003014100450c002170003014b608004002d70003014100400086217000301410046cc02007001e8141004004000670026014100400400227
  | 7, 2, 5 => 0x336e0a08020020070003014101d8200200700030ea100b8200200700000180a080980200600260183e080200200700030141004004521d700030ea1004004001d7000282008008004591700030147d0802002007001a4141004820020070003014100400453457000301410041ac0006700030d41004005560070003014a3080200200700260180a04004006c70003015b60802002007
  | 7, 2, 6 => 0x18320802002006000301410040040082700030ea0a08020002170003014100400401b9700028fa10048200200700030140800800426c70003014105e020020070003014100425c002170003014150802002297000001410040040022600030141000800722d7000302008008003ba2700000180a08058020060003014100400400bb70003014100b820022970003014100400401b87
  | 7, 2, 7 => 0x32c181004004001d700030141001004002d700030141028804002d700000143808020020060003014103d8200200700031400a080200229700000183e080200200600030200800800d81d700000e00a080200200600030141004004010c700000180a04004006c60003014c208020020070000014100400400c1600030140800800d8c67000301410dd0200200700000180a3202002006
  | 7, 2, 8 => 0x30141004000426c70003014100400400937000301410688200200700030141000800862d70003014100400401bb7000282009040055600700000181004000421d60002820093d8200200700001960a048200200600030141004004900070003014102782002007002c8180a1d82002007000296c10040040022700032160a0802000217000001810160200200600000140904004006c6
  | 7, 2, 9 => 0x33780a080200200706280141004004aa0080003158100400802007
  | 8, 0, 0 => 0x602820080080042e9806028200800801c180a08020020058b830141004004002270602820080095400e0c05040100100019c18ac050401001003800180a0802002296060282008008005ae0c051d0200800801d640c050401001003831400a08020020070602820080080052e0c05054200800801c180a0805c1001003830141004004001d7
  | 8, 0, 1 => 0x61a814100400400e9106028200800801c180a08020d601003800180a08020002166583014100400400e0c050401001001b1c000c0802002000eb030ea0a080200200706028200800a5c00e0c0504010010010dc180a080200401003830141028820020070602820080080072e0c052d8200800801c000a080241001003000180a0802002006
  | 8, 0, 2 => 0x602820082700400e0c05040100155801c180a081ec1001003800180a04004006c60002820080080044c0c051f4200800801cd20c050401001003800180a08004002d60602820090400400e0c05040102a00801c180a0802002004a383014100400498007
  | 9, 0, 0 => 0x180a0802002006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0x30c3fc8f8ddf20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f80c000000000000000000000000000000000000000000000000000000000000fffc1f0000000000000000000000000000000000000000000000000000000000f80c003f81e00000000000000000000000000000000000000000000000000000c70000307000000000000000000000000000000000000000000000000000000030c31c8c0dd320000000000000000000000000000000000000000000000000000630e343e20cd
  | 0, 1 => 0xc70003307000c000000000000000000000000000000000000000000000000000fff0033ffe00c000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000ffffffc00000000000000000000000000000000000000000000000000000000007f3ffc07e1ff000000000000000000000000000000000000000000000000000fff0003ffe000000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000c70c1f3071e3c
  | 0, 2 => 0xf800003f80000000000000000000000000000000000000000000000000000000c70c003071e00000000000000000000000000000000000000000000000000000fff000000000000000000000000000000000000000000000000000000000000030c31c8c0c000000000000000000000000000000000000000000000000000000f80fe0000000000000000000000000000000000000000000000000000000000030cce34c0c2cd0000000000000000000000000000000000000000000000000000830fc4383cf1000000000000000000000000000000000000000000000000000f80fe03f81fc0
  | 0, 3 => 0xfff31c800000000000000000000000000000000000000000000000000000000030c0000c0c000000000000000000000000000000000000000000000000000000000fffc001fff000000000000000000000000000000000000000000000000000c13cfc7393ef10000000000000000000000000000000000000000000000000000000e003800c0000000000000000000000000000000000000000000000000000f8c0003f8c000000000000000000000000000000000000000000000000000000c00c1c3001e30000000000000000000000000000000000000000000000000000ffffe00000000
  | 0, 4 => 0x36f0000fee00000000000000000000000000000000000000000000000000000006001f0061c3c00000000000000000000000000000000000000000000000000000001c0001c3000000000000000000000000000000000000000000000000000007f01ffffffff0000000000000000000000000000000000000000000000000000630e343800c00000000000000000000000000000000000000000000000000000000003ffffff000000000000000000000000000000000000000000000000000cf3ce373f22cd000000000000000000000000000000000000000000000000000f8001fff8003f
  | 0, 5 => 0xffff1ffc7ff3f000000000000000000000000000000000000000000000000000f80fe0300000000000000000000000000000000000000000000000000000000038f3e0cf8e1c3000000000000000000000000000000000000000000000000000c7300033f2000000000000000000000000000000000000000000000000000000ff00003ff0000000000000000000000000000000000000000000000000000000c00c003001e00000000000000000000000000000000000000000000000000000f9cf1cbc1df320000000000000000000000000000000000000000000000000003733034c73d0d
  | 0, 6 => 0xff0fe03070000000000000000000000000000000000000000000000000000000f80fe030002000000000000000000000000000000000000000000000000000003ec3038c6c10e000000000000000000000000000000000000000000000000000c70c1f3001e3000000000000000000000000000000000000000000000000000000ffffc00ffff000000000000000000000000000000000000000000000000000fff0003070000000000000000000000000000000000000000000000000000000c70c1f006000c000000000000000000000000000000000000000000000000000c70c1f0f8e1c3
  | 0, 7 => 0x3003e00f81dc0000000000000000000000000000000000000000000000000000fff0000c0c000000000000000000000000000000000000000000000000000000f8cfe00000000000000000000000000000000000000000000000000000000000c00c003001e00000000000000000000000000000000000000000000000000000f80fe003800c0000000000000000000000000000000000000000000000000000f80fe000000000000000000000000000000000000000000000000000000000000000e003800c0000000000000000000000000000000000000000000000000000fe3fe34000000
  | 0, 8 => 0x3f03ff0ff01fc0000000000000000000000000000000000000000000000000003ff3ffcffe1ff000000000000000000000000000000000000000000000000000c73cff400000000000000000000000000000000000000000000000000000000000001c0001c30000000000000000000000000000000000000000000000000000060003006000c00000000000000000000000000000000000000000000000000007f01ffffffff000000000000000000000000000000000000000000000000000063f1c83e3f3200000000000000000000000000000000000000000000000000038f3ffcf8e1ff
  | 0, 9 => 0xf80fe03001e00000000000000000000000000000000000000000000000000000c70c1f00000000000000000000000000000000000000000000000000000000000630e37c1df320000000000000000000000000000000000000000000000000003003000c01d0000000000000000000000000000000000000000000000000000030c31c8c0dd32000000000000000000000000000000000000000000000000000ff0fff0000000000000000000000000000000000000000000000000000000000fff0000001fff00000000000000000000000000000000000000000000000000030c31c8000000
  | 0, 10 => 0xc90c003010200000000000000000000000000000000000000000000000000000f0cf1cbc0df3200000000000000000000000000000000000000000000000000000001c0001c30000000000000000000000000000000000000000000000000000c0fc00f00fe030000000000000000000000000000000000000000000000000000630e34000000000000000000000000000000000000000000000000000000000c703e0f0701c3000000000000000000000000000000000000000000000000000c73cff73f3efd000000000000000000000000000000000000000000000000000c8ccfcb38c2f2
  | 0, 11 => 0x3ff3e3cffe1cf000000000000000000000000000000000000000000000000000ff00003070000000000000000000000000000000000000000000000000000000c70c1f307000c00000000000000000000000000000000000000000000000000030c3000c0dd00000000000000000000000000000000000000000000000000000c10c1c3011e30000000000000000000000000000000000000000000000000000f80fe0007e03f000000000000000000000000000000000000000000000000000c7000033f0000000000000000000000000000000000000000000000000000000fe3f037c63f0d
  | 0, 12 => 0xc70c1f307000000000000000000000000000000000000000000000000000000036f3ffc00000000000000000000000000000000000000000000000000000000030c31cb3f22cd000000000000000000000000000000000000000000000000000c00ce03381ec000000000000000000000000000000000000000000000000000036f3ffcfefdff000000000000000000000000000000000000000000000000000f80fe0000000000000000000000000000000000000000000000000000000000001c0fc839c0f2000000000000000000000000000000000000000000000000000f7cf03bc7c30e
  | 0, 13 => 0xffc8001ff200000000000000000000000000000000000000000000000000038c31c8c0dd32000000000000000000000000000000000000000000000000000000ffcc001ff300000000000000000000000000000000000000000000000000007f01fc07e03f00000000000000000000000000000000000000000000000000036f3ffcfefdff000000000000000000000000000000000000000000000000000fffc1f3fffe3c000000000000000000000000000000000000000000000000000fffffff071e3c000000000000000000000000000000000000000000000000000f800003f80000
  | 0, 14 => 0x38f0000f8e000000000000000000000000000000000000000000000000000000fffc033ffe20c000000000000000000000000000000000000000000000000000ffffe03ffffc0000000000000000000000000000000000000000000000000000fe3fe37fe3fcd0000000000000000000000000000000000000000000000000000600e303e00cc00000000000000000000000000000000000000000000000000037f31fcc7fd3f000000000000000000000000000000000000000000000000000000fffc001d32000000000000000000000000000000000000000000000000000ffffffc06000c
  | 0, 15 => 0xffffffcc0c000000000000000000000000000000000000000000000000000000fff000fffe003000000000000000000000000000000000000000000000000000f8cffcbf8dff200000000000000000000000000000000000000000000000000030c3000c0dd00000000000000000000000000000000000000000000000000000f7cf1fbc7df3e000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000f8cfe03f8dfc0000000000000000000000000000000000000000000000000000fff3e0fffe1c3
  | 1, 0 => 0xc70c033071e0c000000000000000000000000000000000000000000000000000f80fe03f81fc0000000000000000000000000000000000000000000000000000c70c1f3071e3c000000000000000000000000000000000000000000000000000c00ce00000000000000000000000000000000000000000000000000000000000fff0037ffe00d000000000000000000000000000000000000000000000000000cffcfff3fe2ff000000000000000000000000000000000000000000000000000c73c1f7073e3d00000000000000000000000000000000000000000000000000007f01fc07003c
  | 1, 1 => 0x3f8dff2000000000000000000000000000000000000000000000000000f9ffe0ff9e3c300000000000000000000000000000000000000000000000000038f3fccf8fdf300000000000000000000000000000000000000000000000000030c3008c0c102000000000000000000000000000000000000000000000000000c7fc1ff07fe3f00000000000000000000000000000000000000000000000000007001f007003c000000000000000000000000000000000000000000000000000ffffffc07e03f0000000000000000000000000000000000000000000000000003ff31fcc7e13f
  | 1, 2 => 0x30c31c8000000000000000000000000000000000000000000000000000000000ffffffff8dff2000000000000000000000000000000000000000000000000000f80fe00f81dc000000000000000000000000000000000000000000000000000006300003e2000000000000000000000000000000000000000000000000000000000f1c8001f3200000000000000000000000000000000000000000000000000038f3fcc000000000000000000000000000000000000000000000000000000000fffffffffe000000000000000000000000000000000000000000000000000000fff0003ffe000
  | 1, 3 => 0xfffffffc1df32000000000000000000000000000000000000000000000000000f9cf1c8000000000000000000000000000000000000000000000000000000000f80ce03f81ec0000000000000000000000000000000000000000000000000000f80ffc3f81ff0000000000000000000000000000000000000000000000000000ffffffc00000000000000000000000000000000000000000000000000000000000000033f3efd000000000000000000000000000000000000000000000000000f803e03f81dc0000000000000000000000000000000000000000000000000000ffffffcc0dd32
  | 1, 4 => 0xf9cfe03f9dfc0000000000000000000000000000000000000000000000000000ffffe3fffe3cf000000000000000000000000000000000000000000000000000f9cffcbf9dff2000000000000000000000000000000000000000000000000000f8cfe0bf8dfc2000000000000000000000000000000000000000000000000000ff0c1f3ff1e3c000000000000000000000000000000000000000000000000000fffffff07020c000000000000000000000000000000000000000000000000000fffffff010200000000000000000000000000000000000000000000000000000fff0e37ffe0cd
  | 1, 5 => 0xf80fe03f8dff200000000000000000000000000000000000000000000000000030031c0c01d30000000000000000000000000000000000000000000000000000f8cffc8000000000000000000000000000000000000000000000000000000000fff31cbfffd3200000000000000000000000000000000000000000000000000030c0000c0c000000000000000000000000000000000000000000000000000000f80fe0ff81fc3000000000000000000000000000000000000000000000000000c70c1f3071e00000000000000000000000000000000000000000000000000000fffffff070000
  | 1, 6 => 0xf80fe03f9dff2000000000000000000000000000000000000000000000000000ff0fff3ff1ffc000000000000000000000000000000000000000000000000000fff300bffe1020000000000000000000000000000000000000000000000000003003000c01d00000000000000000000000000000000000000000000000000000f8cfe03f8dfc0000000000000000000000000000000000000000000000000000ffffffc3e20cd0000000000000000000000000000000000000000000000000000630e34000000000000000000000000000000000000000000000000000000000f00fe03f81fc0
  | 1, 7 => 0xffffffc00c032000000000000000000000000000000000000000000000000000c73ce373f22cd00000000000000000000000000000000000000000000000000030c31c8c0c000000000000000000000000000000000000000000000000000000f00f003c01f00000000000000000000000000000000000000000000000000000073003407200d000000000000000000000000000000000000000000000000000ffffffc0000000000000000000000000000000000000000000000000000000000000e00381cc000000000000000000000000000000000000000000000000000007f01ffc7ff3f
  | 1, 8 => 0x7f0ffc3fe0ff000000000000000000000000000000000000000000000000000063003406200d00000000000000000000000000000000000000000000000000001c01c801c0320000000000000000000000000000000000000000000000000003803e00f801c000000000000000000000000000000000000000000000000000007f01fc000000000000000000000000000000000000000000000000000000000f8ffe0ff8ffc30000000000000000000000000000000000000000000000000000000003f81fc0000000000000000000000000000000000000000000000000000ffffffc01c032
  | 1, 9 => 0xc10c1c3011e30000000000000000000000000000000000000000000000000000ffff1cbffff32000000000000000000000000000000000000000000000000000f9c0003c1c00000000000000000000000000000000000000000000000000000037f01fcc7e03f000000000000000000000000000000000000000000000000000ffffffff81fc000000000000000000000000000000000000000000000000000006300303e200c000000000000000000000000000000000000000000000000000ffffffc07e000000000000000000000000000000000000000000000000000000f80fe00000000
  | 1, 10 => 0xc70cff33f1efc000000000000000000000000000000000000000000000000000c60c1f3061e3c000000000000000000000000000000000000000000000000000f8cf1cbc0df320000000000000000000000000000000000000000000000000000730e343f20cd000000000000000000000000000000000000000000000000000fffffff07000c0000000000000000000000000000000000000000000000000000003ffc001dff000000000000000000000000000000000000000000000000000f800e03f800c0000000000000000000000000000000000000000000000000000ffcf1fbc7df3e
  | 1, 11 => 0xfffc003fffe00000000000000000000000000000000000000000000000000000fffffffffe0cd000000000000000000000000000000000000000000000000000ffffffc0000cd00000000000000000000000000000000000000000000000000036c31f8c6dd3e000000000000000000000000000000000000000000000000000f80fe033802c000000000000000000000000000000000000000000000000000038f3e0cf8e1c3000000000000000000000000000000000000000000000000000ffffffc06200d00000000000000000000000000000000000000000000000000006300003e2000
  | 1, 12 => 0xc00ce003800c0000000000000000000000000000000000000000000000000000000000007e03f00000000000000000000000000000000000000000000000000000001fc00003f000000000000000000000000000000000000000000000000000cf3cff4000000000000000000000000000000000000000000000000000000000ffffffc07003c000000000000000000000000000000000000000000000000000000cff4001efd0000000000000000000000000000000000000000000000000000830e043820c1000000000000000000000000000000000000000000000000000f80c003001e00
  | 1, 13 => 0x7f01fcffe1ff00000000000000000000000000000000000000000000000000000c01c800c032000000000000000000000000000000000000000000000000000c00ce03001e00000000000000000000000000000000000000000000000000000c80ce033802c0000000000000000000000000000000000000000000000000000fff0003ffe0cd000000000000000000000000000000000000000000000000000ffffffcc0c102000000000000000000000000000000000000000000000000000fffc003ffe20000000000000000000000000000000000000000000000000000038f3e00f8e1c0
  | 1, 14 => 0xf90fe03f91fc0000000000000000000000000000000000000000000000000000ffffffc0002cd000000000000000000000000000000000000000000000000000c70c1f0061c3c00000000000000000000000000000000000000000000000000038f0000f8e000000000000000000000000000000000000000000000000000000ffffffc07200d000000000000000000000000000000000000000000000000000ffffffc00003f0000000000000000000000000000000000000000000000000000000000f8e1c3000000000000000000000000000000000000000000000000000c70c1c3071e30
  | 1, 15 => 0xf9c0003f9c000000000000000000000000000000000000000000000000000000f80fe00c000000000000000000000000000000000000000000000000000000000630ff43e3cfd000000000000000000000000000000000000000000000000000fffffffc1c000000000000000000000000000000000000000000000000000000f80fe03f800c0000000000000000000000000000000000000000000000000000f80fe03f81fc0000000000000000000000000000000000000000000000000000c70c1f3071e3c0000000000000000000000000000000000000000000000000000630e3406000c
  | 2, 0 => 0xf80fe03f81e00000000000000000000000000000000000000000000000000000fff0003ffe000000000000000000000000000000000000000000000000000000ffffffc00e003000000000000000000000000000000000000000000000000000c63ce373e3ecd000000000000000000000000000000000000000000000000000f8c0000c0c000000000000000000000000000000000000000000000000000000000fff0001ffc000000000000000000000000000000000000000000000000000fff0037ffe00d000000000000000000000000000000000000000000000000000fff0033ffe00c
  | 2, 1 => 0xf000c00e003000000000000000000000000000000000000000000000000000cf300033f20000000000000000000000000000000000000000000000000000000003e0c0001c30000000000000000000000000000000000000000000000000000630e3406000c000000000000000000000000000000000000000000000000000fffce37ffe2cd000000000000000000000000000000000000000000000000000cf300033f2000000000000000000000000000000000000000000000000000000f8cfe0bf8dfc2000000000000000000000000000000000000000000000000000f8cfe00c0c000
  | 2, 2 => 0x3f9fff30000000000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000003003e000000000000000000000000000000000000000000000000000000000000000003fffe3c000000000000000000000000000000000000000000000000000ffffffc0001c300000000000000000000000000000000000000000000000000038f3e0cf8e1c3000000000000000000000000000000000000000000000000000ffffffc06000c000000000000000000000000000000000000000000000000000ff0fe03ff1fc0
  | 2, 3 => 0xfff0003ffe2cd00000000000000000000000000000000000000000000000000007f01fc07e03f000000000000000000000000000000000000000000000000000f80fe03f81fc000000000000000000000000000000000000000000000000000007301f407203d0000000000000000000000000000000000000000000000000000000000001fff000000000000000000000000000000000000000000000000000ffff1ffc7ff3f000000000000000000000000000000000000000000000000000f80fe03381ec00000000000000000000000000000000000000000000000000000000003ffffc0
  | 2, 4 => 0x7f000007e000000000000000000000000000000000000000000000000000000060003006000c00000000000000000000000000000000000000000000000000006f01fc06e03f000000000000000000000000000000000000000000000000000fe0fe3006000c000000000000000000000000000000000000000000000000000f9fffcff9fff3000000000000000000000000000000000000000000000000000c7001f3071c3c00000000000000000000000000000000000000000000000000038c3e08f8c1c200000000000000000000000000000000000000000000000000007f01fc07e03f
  | 2, 5 => 0x7301fc07203f000000000000000000000000000000000000000000000000000ff0fff3071e3c000000000000000000000000000000000000000000000000000fff0003ffe0000000000000000000000000000000000000000000000000000003633e34fe3dcd000000000000000000000000000000000000000000000000000c80ce03381ec0000000000000000000000000000000000000000000000000000ff3fe37ff3fcd000000000000000000000000000000000000000000000000000cffc1ff07e23f000000000000000000000000000000000000000000000000000fff01ffffe03f
  | 2, 6 => 0xfff0003ffe1c3000000000000000000000000000000000000000000000000000fffffff001e00000000000000000000000000000000000000000000000000000ffffffc000000000000000000000000000000000000000000000000000000000fe3fe343e20cd000000000000000000000000000000000000000000000000000f80f003c01f00000000000000000000000000000000000000000000000000000f80f003f81f0000000000000000000000000000000000000000000000000000030c31c8001c300000000000000000000000000000000000000000000000000000000003c1df32
  | 2, 7 => 0x630e003e20c000000000000000000000000000000000000000000000000000007f01f007e03c0000000000000000000000000000000000000000000000000003003e003800c0000000000000000000000000000000000000000000000000000000fffc001fff000000000000000000000000000000000000000000000000000ffffffcc0c1020000000000000000000000000000000000000000000000000003ef3e3cfee1cf0000000000000000000000000000000000000000000000000000030e043820c1000000000000000000000000000000000000000000000000000fff0003c1c000
  | 2, 8 => 0x30c01c0c0dc30000000000000000000000000000000000000000000000000000f9cf1cbc1df3200000000000000000000000000000000000000000000000000030c31c8c0dd32000000000000000000000000000000000000000000000000000ff3fe34000000000000000000000000000000000000000000000000000000000cf3ce373f22cd0000000000000000000000000000000000000000000000000000630e343e20cd000000000000000000000000000000000000000000000000000fff300bffe102000000000000000000000000000000000000000000000000000000fffc001e3c
  | 2, 9 => 0xcf3cff73f3efd000000000000000000000000000000000000000000000000000c70c03307020c000000000000000000000000000000000000000000000000000f80fe03f8ffc3000000000000000000000000000000000000000000000000000ffffffcc0c000000000000000000000000000000000000000000000000000000ffff1c80000000000000000000000000000000000000000000000000000000000000000f8ffff000000000000000000000000000000000000000000000000000c70c1f3071e3c0000000000000000000000000000000000000000000000000000000003fffd32
  | 2, 10 => 0x33f3fff000000000000000000000000000000000000000000000000000000ce340002cd000000000000000000000000000000000000000000000000000ffffffc3800c0000000000000000000000000000000000000000000000000000f8ffe0c000000000000000000000000000000000000000000000000000000000f80fe03c01f00000000000000000000000000000000000000000000000000000c70c1f3001e000000000000000000000000000000000000000000000000000000630e343800c0000000000000000000000000000000000000000000000000000f80fe03000000
  | 2, 11 => 0x3ff1ffc00000000000000000000000000000000000000000000000000006300303e200c000000000000000000000000000000000000000000000000000c70c1ff071e3f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf0c1f3071e3c000000000000000000000000000000000000000000000000000ffffe3fffe3cf000000000000000000000000000000000000000000000000000c00c003381e00000000000000000000000000000000000000000000000000000c73c1f7073e3d
  | 2, 12 => 0x38f3e0c00000000000000000000000000000000000000000000000000000000000000033f22cd000000000000000000000000000000000000000000000000000c90c003010200000000000000000000000000000000000000000000000000000fffffff3f22cd000000000000000000000000000000000000000000000000000cf3ce340000000000000000000000000000000000000000000000000000000000000003fe3fcd000000000000000000000000000000000000000000000000000fff0003ffe000000000000000000000000000000000000000000000000000000fffffffffffff
  | 2, 13 => 0xfffc1f3071e3c0000000000000000000000000000000000000000000000000000630e003e20c000000000000000000000000000000000000000000000000000007f01fc06200d00000000000000000000000000000000000000000000000000030f3e0cf8e1c30000000000000000000000000000000000000000000000000000000000fefdff000000000000000000000000000000000000000000000000000f9cffc800000000000000000000000000000000000000000000000000000000038c3008c0c102000000000000000000000000000000000000000000000000000ffffffcf8e1c3
  | 2, 14 => 0xfff0e37ffe000000000000000000000000000000000000000000000000000000f7fffffffffff000000000000000000000000000000000000000000000000000f7cf1f8c0dd3200000000000000000000000000000000000000000000000000030c31c8001c3000000000000000000000000000000000000000000000000000000000003e20cd000000000000000000000000000000000000000000000000000c73cff43e20cd000000000000000000000000000000000000000000000000000fffffff3f3efd0000000000000000000000000000000000000000000000000000630e343e2000
  | 2, 15 => 0xe340000cd000000000000000000000000000000000000000000000000000000fe00001fc000000000000000000000000000000000000000000000000000000031c8001d32000000000000000000000000000000000000000000000000000f8cffc8c0dd32000000000000000000000000000000000000000000000000000ffffffcc01d00000000000000000000000000000000000000000000000000000fff01c3fffc30000000000000000000000000000000000000000000000000000fffcff7fffefd000000000000000000000000000000000000000000000000000ffffe03f81fc0
  | 3, 0 => 0xc730e373f20cd000000000000000000000000000000000000000000000000000ffffffc001c30000000000000000000000000000000000000000000000000000f8cffcbf81fc000000000000000000000000000000000000000000000000000030c31c8c01d00000000000000000000000000000000000000000000000000000ffffffc3e2000000000000000000000000000000000000000000000000000000fffffffffffc0000000000000000000000000000000000000000000000000000fff0e03ffe0c000000000000000000000000000000000000000000000000000030031c0c01d30
  | 3, 1 => 0xff3fff7ff3ffd0000000000000000000000000000000000000000000000000000000000c0dd32000000000000000000000000000000000000000000000000000000fffc000000000000000000000000000000000000000000000000000000000fe30e37fe20cd000000000000000000000000000000000000000000000000000ffffe37ffffcd000000000000000000000000000000000000000000000000000feffffffeffff00000000000000000000000000000000000000000000000000036f3ffc3e20cd000000000000000000000000000000000000000000000000000f7c31cbc7dd32
  | 3, 2 => 0xff0fff3f81fc0000000000000000000000000000000000000000000000000000fff3003fffd00000000000000000000000000000000000000000000000000000ffffffffffd32000000000000000000000000000000000000000000000000000fe0fe33fe1fcc000000000000000000000000000000000000000000000000000fe3fe37f81fc0000000000000000000000000000000000000000000000000000f7cf1fb071e3c0000000000000000000000000000000000000000000000000000000003071e3c000000000000000000000000000000000000000000000000000ffffffcfefdff
  | 3, 3 => 0xf80fe03f800000000000000000000000000000000000000000000000000000000000003ffe00000000000000000000000000000000000000000000000000000036f3ffcc0dd32000000000000000000000000000000000000000000000000000c73cff7071e3c000000000000000000000000000000000000000000000000000fff31cbffe000000000000000000000000000000000000000000000000000000fff0e343e20cd000000000000000000000000000000000000000000000000000fffffffff1ffc000000000000000000000000000000000000000000000000000f70f1f3c71f3c
  | 3, 4 => 0xffffff3fffffc000000000000000000000000000000000000000000000000000fffffffc7df3e00000000000000000000000000000000000000000000000000036f0e34fee0cd000000000000000000000000000000000000000000000000000ffffffffe3fcd000000000000000000000000000000000000000000000000000ffcfffbffdffe000000000000000000000000000000000000000000000000000000c1f0001e3c000000000000000000000000000000000000000000000000000f803003f81d00000000000000000000000000000000000000000000000000000ffffe03ffe000
  | 3, 5 => 0x1c00000000000000000000000000000000000000000000000000000f80fe00c01d00000000000000000000000000000000000000000000000000000f8c31cbf8dd32000000000000000000000000000000000000000000000000000ffff1fbffff3e000000000000000000000000000000000000000000000000000fff3ffffffdff00000000000000000000000000000000000000000000000000030c01c0c0dc30000000000000000000000000000000000000000000000000000c60c033061e0c000000000000000000000000000000000000000000000000000ffffffffffe3c
  | 3, 6 => 0xfffffcbfffff2000000000000000000000000000000000000000000000000000fe3fe03fe3fc000000000000000000000000000000000000000000000000000036f31c8fefd32000000000000000000000000000000000000000000000000000c70c1f0001c30000000000000000000000000000000000000000000000000000c7001c3071c30000000000000000000000000000000000000000000000000000ffffffff80000000000000000000000000000000000000000000000000000000fffc1f3ffe000000000000000000000000000000000000000000000000000000c73c1f33f3e3c
  | 3, 7 => 0xfff31c8c0dd320000000000000000000000000000000000000000000000000000600e303e00cc000000000000000000000000000000000000000000000000000f7cc1f3c7de3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff000000000000000000000000000000000000000000000000000125125c4a6557000000000000000000000000000000000000000000000000000fc2eca0201000000000000000000000000000000000000000000000000000000fffedf0201000000000000000000000000000000000000000000000000000000fc2eca3fc1e88000000000000000000000000000000000000000000000000000e780103978820000000000000000000000000000000000000000000000000000b3db3decbfd770000000000000000000000000000000000000000000000000005e75e7d7e67df
  | 0, 1 => 0xe784573978ebc000000000000000000000000000000000000000000000000000fff4d73ffeebc000000000000000000000000000000000000000000000000000fc2fea1341688000000000000000000000000000000000000000000000000000ffffffc20100000000000000000000000000000000000000000000000000000003d135c03e177000000000000000000000000000000000000000000000000000fff0903ffe820000000000000000000000000000000000000000000000000000fc2fea0201000000000000000000000000000000000000000000000000000000e78e5f3979ebc
  | 0, 2 => 0xfc20803fc0800000000000000000000000000000000000000000000000000000e78e5a3979ea8000000000000000000000000000000000000000000000000000fff0900200000000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000fc2fea17c17c8000000000000000000000000000000000000000000000000000b3d4522cbeaa8000000000000000000000000000000000000000000000000000abaa9d2a39c34000000000000000000000000000000000000000000000000000fc2fea3fc1fc8
  | 0, 3 => 0xfffbbdc201000000000000000000000000000000000000000000000000000000b3d135ecbed77000000000000000000000000000000000000000000000000000000f6fc0017df000000000000000000000000000000000000000000000000000b9fbb8ee9f9630000000000000000000000000000000000000000000000000005e75e7d7e67df000000000000000000000000000000000000000000000000000fff0903ffe820000000000000000000000000000000000000000000000000000e78e5f3979ebc000000000000000000000000000000000000000000000000000fffffa0201000
  | 0, 4 => 0xfff0903ffe820000000000000000000000000000000000000000000000000000e78e5f3979ebc000000000000000000000000000000000000000000000000000e78e5f3979ebc00000000000000000000000000000000000000000000000000003d015fdfefff0000000000000000000000000000000000000000000000000005e75e7d7e67df0000000000000000000000000000000000000000000000000000000003dfefff0000000000000000000000000000000000000000000000000004c24c21340288000000000000000000000000000000000000000000000000000fc2085ffc0817
  | 0, 5 => 0xa18a182819820000000000000000000000000000000000000000000000000000fc2fea3b41e880000000000000000000000000000000000000000000000000001871a0c686143000000000000000000000000000000000000000000000000000fff0903ffe820000000000000000000000000000000000000000000000000000ffa0903ff8820000000000000000000000000000000000000000000000000000e40e4a3941e88000000000000000000000000000000000000000000000000000a18a182819820000000000000000000000000000000000000000000000000000b00b282c81d40
  | 0, 6 => 0xffaffa3b79820000000000000000000000000000000000000000000000000000fc2fea1341288000000000000000000000000000000000000000000000000000460447116069c000000000000000000000000000000000000000000000000000e78e5f3979ebc000000000000000000000000000000000000000000000000000005f6fc0077df000000000000000000000000000000000000000000000000000fff0903b78820000000000000000000000000000000000000000000000000000e78e5f116169c000000000000000000000000000000000000000000000000000e78e5f0487143
  | 0, 7 => 0xfc2fea3fc1fc8000000000000000000000000000000000000000000000000000fff0902ebe820000000000000000000000000000000000000000000000000000fffffa0201000000000000000000000000000000000000000000000000000000e78e5a3979ea8000000000000000000000000000000000000000000000000000fc2fea17c17c8000000000000000000000000000000000000000000000000000fe7fefc6a75570000000000000000000000000000000000000000000000000005c25e217c07c8000000000000000000000000000000000000000000000000000fe7fefc201000
  | 0, 8 => 0x1ba1b506b81740000000000000000000000000000000000000000000000000001bf1b5c6be177000000000000000000000000000000000000000000000000000ffffffc201000000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000460447116069c00000000000000000000000000000000000000000000000000003d015ecbe9770000000000000000000000000000000000000000000000000005e7a8817e70000000000000000000000000000000000000000000000000000001871a5c686157
  | 0, 9 => 0xfc2fea3b41e88000000000000000000000000000000000000000000000000000e78e5f00010000000000000000000000000000000000000000000000000000005e75e7ea18820000000000000000000000000000000000000000000000000000b00b282c81d40000000000000000000000000000000000000000000000000000f7df7ffdfffff000000000000000000000000000000000000000000000000000ffafff0201000000000000000000000000000000000000000000000000000000fff09002007df000000000000000000000000000000000000000000000000000b3db3dc4a7557
  | 0, 10 => 0x125125c4a6557000000000000000000000000000000000000000000000000000f7df7ffdfffff000000000000000000000000000000000000000000000000000a38a1d2839c34000000000000000000000000000000000000000000000000000e45e4af947e8b0000000000000000000000000000000000000000000000000005e75e7c6a6557000000000000000000000000000000000000000000000000000e78130f978963000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000004ff4d7d37e2bf
  | 0, 11 => 0x1871a0c686143000000000000000000000000000000000000000000000000000ffa0903b78820000000000000000000000000000000000000000000000000000e78e5f3979ebc000000000000000000000000000000000000000000000000000b3db382cbfd60000000000000000000000000000000000000000000000000000e58e5a3959ea8000000000000000000000000000000000000000000000000000fc2fea023f037000000000000000000000000000000000000000000000000000ffa0903ff8820000000000000000000000000000000000000000000000000000a25a0de827817
  | 0, 12 => 0xe78e5f3979820000000000000000000000000000000000000000000000000000ffffffc201000000000000000000000000000000000000000000000000000000b3db3dd141288000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000edaeda3b59aa8000000000000000000000000000000000000000000000000000fe7fefc2010000000000000000000000000000000000000000000000000000005da5f217d87e8000000000000000000000000000000000000000000000000000545562d5c63cb
  | 0, 13 => 0xf6fc0017df000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000000b28c00114300000000000000000000000000000000000000000000000000003d015c03e037000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffedf3fffebc000000000000000000000000000000000000000000000000000fffffffb79ebc000000000000000000000000000000000000000000000000000ffa0903ff8820
  | 0, 14 => 0x1870800686000000000000000000000000000000000000000000000000000000fff4d23ffeaa8000000000000000000000000000000000000000000000000000fffffa3ffffe8000000000000000000000000000000000000000000000000000fe7fefffe7fdf0000000000000000000000000000000000000000000000000005e75e7d7e67df000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000000f6fc001557000000000000000000000000000000000000000000000000000ffffffd36169c
  | 0, 15 => 0xffffffeebf820000000000000000000000000000000000000000000000000000fff090fffe823000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000f7df7ffdfffff000000000000000000000000000000000000000000000000000ffffffc6a7557000000000000000000000000000000000000000000000000000fffffa3ffffe8000000000000000000000000000000000000000000000000000fff1b0fffe963
  | 1, 0 => 0xe78e5f3979ebc000000000000000000000000000000000000000000000000000fe7fefffe7fdf000000000000000000000000000000000000000000000000000f7df7ffdfffff000000000000000000000000000000000000000000000000000fc2fea0201000000000000000000000000000000000000000000000000000000fff0903ffe8200000000000000000000000000000000000000000000000000004ff4d7d37e2bf000000000000000000000000000000000000000000000000000e7de5ff97febf00000000000000000000000000000000000000000000000000003d015c038034
  | 1, 1 => 0x3dfefff0000000000000000000000000000000000000000000000000001871a0c686143000000000000000000000000000000000000000000000000000bbfbbdeebfd77000000000000000000000000000000000000000000000000000105120c486143000000000000000000000000000000000000000000000000000e7de5ff97febf0000000000000000000000000000000000000000000000000000380150038034000000000000000000000000000000000000000000000000000ffffffc23f03700000000000000000000000000000000000000000000000000003d015c03e037
  | 1, 2 => 0xb3db3dc001000000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fc2fea3fc1fc80000000000000000000000000000000000000000000000000005e708017e6000000000000000000000000000000000000000000000000000000000a080001000000000000000000000000000000000000000000000000000000bbfbbdc201000000000000000000000000000000000000000000000000000000ffffffffff820000000000000000000000000000000000000000000000000000fff1b5fffed77
  | 1, 3 => 0xffffffea19820000000000000000000000000000000000000000000000000000a18a180001000000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000ffafff3ff9ffc000000000000000000000000000000000000000000000000000ffffffc2214140000000000000000000000000000000000000000000000000000000003dfefff000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000ffffffeebfd77
  | 1, 4 => 0xfdaffa3fd9fe80000000000000000000000000000000000000000000000000005c75e2d7c63cb000000000000000000000000000000000000000000000000000fdaffa3fd9fe8000000000000000000000000000000000000000000000000000fc7feaffc7fcb000000000000000000000000000000000000000000000000000ffaedf3ff9ebc000000000000000000000000000000000000000000000000000ffffffd341288000000000000000000000000000000000000000000000000000ffffffc201000000000000000000000000000000000000000000000000000000fff5f7fffefff
  | 1, 5 => 0xfc2fea3ffffff000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000ffffffc201000000000000000000000000000000000000000000000000000000fffbbdffffd77000000000000000000000000000000000000000000000000000b3d0102cbe820000000000000000000000000000000000000000000000000000fc2feaffc1fcb000000000000000000000000000000000000000000000000000e78e5f3979ea8000000000000000000000000000000000000000000000000000fffffffb79820
  | 1, 6 => 0xfc2fea3fd9fe8000000000000000000000000000000000000000000000000000ffafff3ff9ffc000000000000000000000000000000000000000000000000000fff1b0fffe963000000000000000000000000000000000000000000000000000b25b2deca7d57000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffd7e77df0000000000000000000000000000000000000000000000000005e75e7c200000000000000000000000000000000000000000000000000000000fc2fea3fc1fc8
  | 1, 7 => 0xffffffc23f0370000000000000000000000000000000000000000000000000004c24c21340288000000000000000000000000000000000000000000000000000b3db3decbf820000000000000000000000000000000000000000000000000000f40f6a3dc1fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffc681540000000000000000000000000000000000000000000000000000fc2fea3fc1fc800000000000000000000000000000000000000000000000000003d015e83e837
  | 1, 8 => 0x5ff5f7d7fe7ff000000000000000000000000000000000000000000000000000025005c02601700000000000000000000000000000000000000000000000000001801000180200000000000000000000000000000000000000000000000000001821a0068014000000000000000000000000000000000000000000000000000003d015c000000000000000000000000000000000000000000000000000000000fc7feaffc7fcb0000000000000000000000000000000000000000000000000000000003dc0fc8000000000000000000000000000000000000000000000000000ffffffc219020
  | 1, 9 => 0xa18a182819820000000000000000000000000000000000000000000000000000fffa983fff820000000000000000000000000000000000000000000000000000a180102818820000000000000000000000000000000000000000000000000000b3d015ecbe837000000000000000000000000000000000000000000000000000ffffffffc1fc80000000000000000000000000000000000000000000000000005e75e7d7e67df000000000000000000000000000000000000000000000000000ffffffc23f020000000000000000000000000000000000000000000000000000fc2fea0681540
  | 1, 10 => 0xffafff3ff9ffc000000000000000000000000000000000000000000000000000e78e5f3979ebc000000000000000000000000000000000000000000000000000a18a1828198200000000000000000000000000000000000000000000000000005e75e7d7e67df000000000000000000000000000000000000000000000000000fffffffb79ebc000000000000000000000000000000000000000000000000000000f6fc0017df000000000000000000000000000000000000000000000000000fc25e23fc0fc8000000000000000000000000000000000000000000000000000e78e5f3979ebc
  | 1, 11 => 0xfffeda3fffea8000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffc2017df000000000000000000000000000000000000000000000000000f7df7ffdfffff000000000000000000000000000000000000000000000000000fc2fea13412880000000000000000000000000000000000000000000000000001a71a5c6a6557000000000000000000000000000000000000000000000000000ffffffc2270170000000000000000000000000000000000000000000000000005e71a5d7e6557
  | 1, 12 => 0xfc2fea17c17c8000000000000000000000000000000000000000000000000000000000003e037000000000000000000000000000000000000000000000000000000005c000017000000000000000000000000000000000000000000000000000efaedf0201000000000000000000000000000000000000000000000000000000ffffffc239034000000000000000000000000000000000000000000000000000000f6fc0017df0000000000000000000000000000000000000000000000000000820800200000000000000000000000000000000000000000000000000000000fc2eca3b41e88
  | 1, 13 => 0x3d015c4be17700000000000000000000000000000000000000000000000000003d015c03e037000000000000000000000000000000000000000000000000000fc2fea3b41e880000000000000000000000000000000000000000000000000004c24c21340288000000000000000000000000000000000000000000000000000fff0903ffefff000000000000000000000000000000000000000000000000000ffffffc687143000000000000000000000000000000000000000000000000000fff0903ffe8200000000000000000000000000000000000000000000000000001871a00686140
  | 1, 14 => 0xfc2fea3fc1fc8000000000000000000000000000000000000000000000000000ffffffc201288000000000000000000000000000000000000000000000000000e78e5f3979ebc000000000000000000000000000000000000000000000000000bbf0902ebe820000000000000000000000000000000000000000000000000000ffffffc201000000000000000000000000000000000000000000000000000000ffffffc2010170000000000000000000000000000000000000000000000000000000000486143000000000000000000000000000000000000000000000000000e78e5f3979ebc
  | 1, 15 => 0xfda0903fd8820000000000000000000000000000000000000000000000000000fc2fea2e81800000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffea19820000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000ec2eca3b41a88000000000000000000000000000000000000000000000000000e58e5a3959aa80000000000000000000000000000000000000000000000000005e75e7d7e67df
  | 2, 0 => 0xfc2fea3fc1e88000000000000000000000000000000000000000000000000000fff1b03ffed60000000000000000000000000000000000000000000000000000ffffffc207003000000000000000000000000000000000000000000000000000fe7fefffe7fdf000000000000000000000000000000000000000000000000000fff0902ebe820000000000000000000000000000000000000000000000000000000f6f00017dc000000000000000000000000000000000000000000000000000fff095fffe837000000000000000000000000000000000000000000000000000fff5f7fffefff
  | 2, 1 => 0x5000c006003000000000000000000000000000000000000000000000000000efa0903b78820000000000000000000000000000000000000000000000000000000120c0001430000000000000000000000000000000000000000000000000005e75e7d36069c000000000000000000000000000000000000000000000000000fff4d23ffeaa80000000000000000000000000000000000000000000000000004c20801340000000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000fffffa2ebf820
  | 2, 2 => 0x2c9e9630000000000000000000000000000000000000000000000000000000003958aa8000000000000000000000000000000000000000000000000000fc2fea02010000000000000000000000000000000000000000000000000000000000003dfeebc000000000000000000000000000000000000000000000000000ffffffc2011430000000000000000000000000000000000000000000000000000820800200000000000000000000000000000000000000000000000000000000ffffffd7e77df000000000000000000000000000000000000000000000000000ffaffa3ff9fe8
  | 2, 3 => 0xfff0903ffeaa800000000000000000000000000000000000000000000000000013d135c4be577000000000000000000000000000000000000000000000000000fe2fef3fe1fdc00000000000000000000000000000000000000000000000000003d015c03e03700000000000000000000000000000000000000000000000000000000000007df000000000000000000000000000000000000000000000000000a3da1de83f837000000000000000000000000000000000000000000000000000fc2fea3fc1fc80000000000000000000000000000000000000000000000000000000003dfefe8
  | 2, 4 => 0x3d010003e020000000000000000000000000000000000000000000000000000565567d5e67df00000000000000000000000000000000000000000000000000003d015c03e037000000000000000000000000000000000000000000000000000fe2fef136169c000000000000000000000000000000000000000000000000000b9fbb8ee9f963000000000000000000000000000000000000000000000000000e78e5f3979ebc0000000000000000000000000000000000000000000000000001871a0c6861430000000000000000000000000000000000000000000000000000180100018020
  | 2, 5 => 0x5c000017000000000000000000000000000000000000000000000000000ffafff3b79ebc000000000000000000000000000000000000000000000000000fff0953ffec34000000000000000000000000000000000000000000000000000fe7fefffe7fdf000000000000000000000000000000000000000000000000000ec2eca3b41e88000000000000000000000000000000000000000000000000000fc2fea3fc1fc800000000000000000000000000000000000000000000000000003d015c03e037000000000000000000000000000000000000000000000000000fff095fffe837
  | 2, 6 => 0xfff0903ffe963000000000000000000000000000000000000000000000000000fffffffb41e88000000000000000000000000000000000000000000000000000ffffffd341688000000000000000000000000000000000000000000000000000fe7fefd7e77df000000000000000000000000000000000000000000000000000a00a082801800000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000b3db3decbfd770000000000000000000000000000000000000000000000000000000002818820
  | 2, 7 => 0x5e75e7d7e67df00000000000000000000000000000000000000000000000000003d015003e034000000000000000000000000000000000000000000000000000fc2fea17c17c8000000000000000000000000000000000000000000000000000000e4a0001288000000000000000000000000000000000000000000000000000ffffffc2010000000000000000000000000000000000000000000000000000005e75e7d7e67df0000000000000000000000000000000000000000000000000001871a0c686143000000000000000000000000000000000000000000000000000fff0902a18820
  | 2, 8 => 0xb3db3decbfd77000000000000000000000000000000000000000000000000000b3db3decbfd77000000000000000000000000000000000000000000000000000a18a182819820000000000000000000000000000000000000000000000000000fc2fea02010000000000000000000000000000000000000000000000000000005e75e7d7e67df0000000000000000000000000000000000000000000000000004c24c21340288000000000000000000000000000000000000000000000000000fff0903ffe820000000000000000000000000000000000000000000000000000000f6fc00169c
  | 2, 9 => 0xefaedf3b79ebc0000000000000000000000000000000000000000000000000004404421140288000000000000000000000000000000000000000000000000000fc2fea3fc7fcb000000000000000000000000000000000000000000000000000ffffffeebfd77000000000000000000000000000000000000000000000000000fffa98020100000000000000000000000000000000000000000000000000000000000004867df000000000000000000000000000000000000000000000000000f78f7f3df9ffc0000000000000000000000000000000000000000000000000000000003dfed77
  | 2, 10 => 0x11407df0000000000000000000000000000000000000000000000000000004420000288000000000000000000000000000000000000000000000000000ffffffd7c17c8000000000000000000000000000000000000000000000000000fc7feac201000000000000000000000000000000000000000000000000000000fc2fea3fc1fc8000000000000000000000000000000000000000000000000000e78e5f3941e880000000000000000000000000000000000000000000000000005e75e7d7c07c8000000000000000000000000000000000000000000000000000fc2fea3b41800
  | 2, 11 => 0x3df8ffc0000000000000000000000000000000000000000000000000005e74c717e669c000000000000000000000000000000000000000000000000000e78e5ff979ebf0000000000000000000000000000000000000000000000000004404421140688000000000000000000000000000000000000000000000000000e78e5f3979ebc0000000000000000000000000000000000000000000000000004c24c21340288000000000000000000000000000000000000000000000000000fc2eca3fc1e88000000000000000000000000000000000000000000000000000e78e5f3979ebc
  | 2, 12 => 0x1871a0c20000000000000000000000000000000000000000000000000000000000000011402880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffd3412880000000000000000000000000000000000000000000000000004c24c202000000000000000000000000000000000000000000000000000000000000003de6fdf000000000000000000000000000000000000000000000000000fff4d23ffeea8000000000000000000000000000000000000000000000000000edaeda3b59aa8
  | 2, 13 => 0xfffedf3b79ebc0000000000000000000000000000000000000000000000000005e75e217e67c800000000000000000000000000000000000000000000000000003d015c0260170000000000000000000000000000000000000000000000000001871a0c6861430000000000000000000000000000000000000000000000000000000003dfefff000000000000000000000000000000000000000000000000000fdaffa02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffc687143
  | 2, 14 => 0xfff5f7fffe820000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000f7df7fecbfd77000000000000000000000000000000000000000000000000000b3db3de839c3400000000000000000000000000000000000000000000000000000000015e67df000000000000000000000000000000000000000000000000000ffffffd7e77df000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005e75e7d7e6000
  | 2, 15 => 0x567c0007df000000000000000000000000000000000000000000000000000000f6a00017c8000000000000000000000000000000000000000000000000000000b2dc001557000000000000000000000000000000000000000000000000000ffffffeebfd77000000000000000000000000000000000000000000000000000ffffffee81d40000000000000000000000000000000000000000000000000000fffa9d3fffc34000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffa3fc1fc8
  | 3, 0 => 0xfff5f7fffefff000000000000000000000000000000000000000000000000000ffffffea39c34000000000000000000000000000000000000000000000000000ffffffffc1fc8000000000000000000000000000000000000000000000000000b3db3dec81d40000000000000000000000000000000000000000000000000000ffffffd7e7000000000000000000000000000000000000000000000000000000fffffffffffe8000000000000000000000000000000000000000000000000000fff5f23ffefe8000000000000000000000000000000000000000000000000000b38b3d2cb9d74
  | 3, 1 => 0xfffffffffffff0000000000000000000000000000000000000000000000000000000002cbed77000000000000000000000000000000000000000000000000000000f6fc001000000000000000000000000000000000000000000000000000000fe75e7ffe6fdf000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffffd7e77df000000000000000000000000000000000000000000000000000f7db3dfdffd77
  | 3, 2 => 0xffafff3fc1fc8000000000000000000000000000000000000000000000000000fffbb83fffd60000000000000000000000000000000000000000000000000000ffffffffffd77000000000000000000000000000000000000000000000000000fe2fef3fe1fdc000000000000000000000000000000000000000000000000000fe7fefffc1fc8000000000000000000000000000000000000000000000000000f7df7ff979ebc0000000000000000000000000000000000000000000000000000000003978ebc000000000000000000000000000000000000000000000000000fffffffffffff
  | 3, 3 => 0xfc2fea3fc18000000000000000000000000000000000000000000000000000000000003dfe820000000000000000000000000000000000000000000000000000ffffffeebfd77000000000000000000000000000000000000000000000000000fffffffb79ebc000000000000000000000000000000000000000000000000000fffbbdffff820000000000000000000000000000000000000000000000000000fff5f7d7e67df000000000000000000000000000000000000000000000000000fffffffff9ffc000000000000000000000000000000000000000000000000000f78f7f3df9ffc
  | 3, 4 => 0xffffff3fffffc000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fff5f7fffefff000000000000000000000000000000000000000000000000000ffffffffe7fdf000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000000e4f000169c000000000000000000000000000000000000000000000000000fc2ba83fc1d40000000000000000000000000000000000000000000000000000fffffa3fff820
  | 3, 5 => 0xa00a082801c00000000000000000000000000000000000000000000000000000fc2fea2e81d40000000000000000000000000000000000000000000000000000fffbbdffffd77000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b3da1d2cbfc34000000000000000000000000000000000000000000000000000e60e4f3961e9c000000000000000000000000000000000000000000000000000ffffffffffebc
  | 3, 6 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fe7fea3fe7fc8000000000000000000000000000000000000000000000000000fffbbdffffd77000000000000000000000000000000000000000000000000000e78e5f2839c34000000000000000000000000000000000000000000000000000e78a1d3979c34000000000000000000000000000000000000000000000000000ffffffffc1800000000000000000000000000000000000000000000000000000fffedf3fff820000000000000000000000000000000000000000000000000000fffedf3fffebc
  | 3, 7 => 0xfffbbdeebfd770000000000000000000000000000000000000000000000000005e25e717e07dc000000000000000000000000000000000000000000000000000f7de5f3dffebc00000000000000000000000000000000000000000000000000010012004805400000000000000000000000000000000000000000000000000000200050020414
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 445 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 445 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 445 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 445 then wireAt i else 0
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
  | 5 => 9
  | 6 => 183
  | 7 => 128
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf3a68e73e3dcb24ec7c876a6b61e5b53a017634679c4775547ce0de110d4fce30e82a3f8
  | 6, 0 => 0x6624a08366023419650679ec64f83f6464dc587461c4a062618359c860956ca75ff2ebbb5d3edab75a2cc3f45391b86c506d52fe4ccd68b54c3713e34bfbcd8a46f8474e45701e22446a564440fb2d0a40d79020405b72513f313b653d7b1e3a3d320977371fff313663445d344e166f32dfd22e30b17a1b2da362162ad82ba3293a4a2326290669253f8be5223769d3217ea9051fbbaa661ea65d111e8569621db48e521a3d0b5f19b9c868178028051658ec5615459a9614c746c711418fe410b459a00d7be6840ce919930c5be1980c39e7af088b9c37073fa10a06a5dad80685ff1b065b03040644bf330467551603b92f860306fda901766d8100f8abef
  | 6, 1 => 0xc463bb14c2582b12bdbc8780bdb4a5cbbd15572dbc2067d6bbf07120bb3f33fab9720104b9695cedb9653685b95247afb62fce1db574c2ceb2003480b187c3e5b0da6afdb03b1c5faf81c9c5ad975e97ad70f268ad227b27acd99b96ab94a992aa939139a70aed3fa1745b989ed629319e9842f797942172975ed5789347c939902d5b0c8f1d7bc08e6a85208a2f0bc18a26d99688d6051285eb68b78507e9eb84689b4d83c714aa8341e6cc81ef6bed807da9b38038e4a07ef04ed37dd6847079e20780792cb17478b944807751c4e17603a2dd744fee30736c3eab713237626ff442ca6fa458616e4243826dc9b1f96a2f9d6769904ec9684ea6b866c490a2
  | 6, 2 => 0xffe602bdfeff5658fd76da79fb6d2ecff9a8b337f9963cc4f943fd5ff80adb2cf705f1c8f49b75c0f414bef3f36d449cf3181916f1d10e6ff0939f61ef8bcdfbef6b2279ee12c54decde4c59ec6f887bebdce7faebb11d6be8197b1de6527f1ce64c55b1e59a4bdce57b431fe4db98e8e458c67ce1989ce6e0081713de3480bcdcf7b9f8dcc9e4eedcb029fdda14db38d9084f52d7fb8f7bd78489b0d64d8f7ad454066ccfd29977cf171212cf104267ccd7abf8cc7cf22ecc3c097fcb9f62becb7a0fdfcaf82cfdc8b74ff0c89d7b8fc802f5cdc731f1eac6d23c35
  | 7, 0 => 0x6bee9c076986998d6430b85d639e21dd61b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb563d6c9d55e7a0d6559741d652e2f8d7526f455b50d632f74e31041e4d8180284cfebf194b8b4c2a4b550f71479295b946d957714433319842d860fb4125de8a40fd5c89400015073f1911403c05e1c63b9517d9375c328c3578c84e2cbbaac62870b3da2563fe1925029ba323bebf212358f6eb21da3c201e08fcca1dbf2e791c91f0b519570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a90f52f7e70ae68dfb07f8bba505a02dba03490f6b0346c6ec0122554d
  | 7, 1 => 0xff33d146fe971ab2fe64aba8fba0a51cf9f4960ff9554771f7e1aeb9f29bf981f071128bf05ab396eee8ad45edbd194feaac3b0be8f3ed30e7311744e3412cc1de7c5035ddc8da88db4ac3adda5e734ed97c8480d916e5cfd7ca020fd71460e3d6a4388cd2b37aa2cf46f35bcdc8ba32ca94fea2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14b7aa7e56b6e02c80b0316723afe37ca7ac584a90a6ea9da8a5937c4ea3dc3944a3bebdf8a0e18795a07a6a939dd97e9597941ecf96f519d994ffe11f91ffdd0791869cbe911bcb618ff96af68a713de385cf5b4385a3bc0f84613cd4831991367dc3c7c36f1f7e7a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc810000000000c8100000000008c100000000008c10000000000c810000000000c810000000000c810000000000c8100000000008c100
  | 6, 0 => 0x100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000c810000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000010000000000001000000008c100000000000000100000000000000000000000000000000000000100000000000010000000000001
  | 6, 1 => 0x1000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000
  | 6, 2 => 0x10000000000001000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000000
  | 6, 3 => 0x1000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001
  | 6, 4 => 0x100000000000010000000000000000000000000100000000000010000000000000000000000000000000000c8100000000000000100000000000000000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000
  | 6, 5 => 0x10000000000001000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000
  | 7, 0 => 0x10000000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001
  | 7, 1 => 0x10000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000
  | 7, 2 => 0x1000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001
  | 7, 3 => 0x1000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000100000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 114 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 114 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_768 : ∀ i, 768 ≤ i → i < 782 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 768 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 782 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))))))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 659 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 659 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16918027674935928968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75890__k10_aux

theorem PEqualNP.Outside.V_meta_75890__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674935928968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674935928968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75890__k10_aux.upper, PEqualNP.Outside.V_meta_75890__k10_aux.lower⟩
