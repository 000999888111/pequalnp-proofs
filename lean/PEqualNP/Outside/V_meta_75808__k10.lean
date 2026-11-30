import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75808__k10_aux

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
def goal_31 : Nat := 0xc8888880c8888880c8888880c8888880c8888880c8888880c8888880c8888880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa880a88088808880a880a88088808880a880a88088808880a880a88088808880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe888a880c8888880e888a880c8888880e888a880c8888880e888a880c8888880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (22, 23), (22, 30), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 9, 10, 13, 14, 14, 17, 18, 21, 22, 22, 25, 26, 26, 28, 29]
def r2sG : List Nat := [7, 11, 19, 7, 7, 11, 11, 15, 15, 30, 19, 19, 23, 23, 30, 27, 27, 30, 30, 31]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [3359102601991]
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
  | 0, 0 => 0xffc0000000000000000000000000000000000000000000000000000000000000f83e000000000000000000000000000000000000000000000000000000000000c73980000000000000000000000000000000000000000000000000000000000036b5700000000000000000000000000000000000000000000000000000000000894af
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0400000000000000000000000000000000000000000000000000000000000fc3e200000000000000000000000000000000000000000000000000000000000e739900000000000000000000000000000000000000000000000000000000000fffff000000000000000000000000000000000000000000000000000000000009bdff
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (6, 7), (9, 11), (10, 11), (13, 15), (13, 45), (14, 15), (14, 30), (17, 19), (18, 19), (21, 23), (22, 23), (22, 30), (25, 27), (26, 27), (26, 30), (28, 30), (29, 31), (29, 61), (35, 39), (35, 43), (35, 51), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (50, 51), (53, 55), (53, 61), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 6, 9, 10, 13, 13, 14, 14, 17, 18, 21, 22, 22, 25, 26, 26, 28, 29, 29, 35, 35, 35, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 50, 53, 53, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 7, 11, 11, 15, 45, 15, 30, 19, 19, 23, 23, 30, 27, 27, 30, 30, 31, 61, 39, 43, 51, 39, 45, 39, 43, 45, 43, 45, 47, 62, 51, 51, 55, 61, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [38715608925971, 38728612251403, 3359102601991, 59571784846110, 59602270756359, 63897187715870, 38732923012875, 28682381633310, 63969831356190, 58472592705325, 3424048196359, 38715608926995, 66203518043934, 15518727548167, 3423981481227, 62900383975213, 38715609914899, 14492230295047, 50702677378846, 38715323713299, 3424048590087, 38728612254475, 62870706326317, 3423981086475, 50702677379870, 38715810253575]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 28
  | 5 => 362
  | 6 => 1049
  | 7 => 577
  | 8 => 37
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe5f9e105de2e329ed20129a5bff378c2aa65cbad9a09b7ee9131bcb09123f0ce8e8aa795871231c676e337c77053ff626421c8755213f11450a418db4b4d5bcd42dfb91140225e3539420a30308200102df84dfb2ca4ae9b2bd2132122f8e98921b04ef4102026760f7b39ef00cab967
  | 5, 0 => 0x1fe18a1e1fa861e81eeaea5f1ecdbdd01e339a701c8afbcf1bcee95a1b8f74b51b82746c1b1f48421abc43ca1aadea7b1a077bf21a03b9a1196b3c6e19104ff818bfb06717d3587a167814d3165568bb15db9ee315b6f24914e06db2145932b4130f2eb31212d724117fcc920f69b2430ef5be490eacd39f0ea8399e0e551c960e301d410d619f540d213aee0ca3b5de0be85b3d0b7ef68e0b27cca40b2310000aed73e009d3c089098fa875094c0f8a09422dad08ffcc11088f277c07ec96730784ed880769535006f3c1a405927612037e91320360ae430351d1ce030f7976030e64bf02ea2e9101ec36c401c3136100ea0e5600993710008aa07b002d40db
  | 5, 1 => 0x3dca10603d9e13f03d2ebea73d143e923c9edac6395eb0c939420a30392be70138b8e96137d75f2737b9bc9837898c24376ea42336dea15336d7baf636341f5c35f1a6ef35a502e8355d1cd43553c8a2352ad3bc3420ed10340569fa339357ef335ba3f632a7a3de328124fb32149d2431388a6630b702d03072d3e92f85b00d2dc7d5cc2da245cf2d6ccb562c79a9c22bf88d5b2ba0de4b2b39a7dd2a7332842823628427b6be8927a9d61a274cf252273429d527161fbe26e0fc5b26b91d21269687dd2670130c25bc8b51257282d725657399251ddb24243beda623beccdd2399b47a23346ccd22c988e52187b16c211b037e210c914120a805de202215df
  | 5, 2 => 0x5f78298c5e9adde95e8c8e4c5d1082fe5d022b565c61bfdf5c28fcc85bd6c9675bce231659df37c559da4c0e59a1f972598a49bb58b4d5965876b75258169da857492eb656f0177c56b952525677f86b541f25c853baaae8523e22c34faa99a74ea394974e6f668d4e028a724d84e5564c4ae1cf4b6dcc5f4b4847cf4ab887614a5a685949a5e5da499da0f04883b76c479d9f50479693904749a25f4620119a45b32952457a83134544be98452455db44e61160446c3fe5443ec5ce428ee8454250033a423dba2c422b56e54223d99b41e32bcd40a09088408a660f407261224005ba253fea10e93fc7a20c3f384b333efc0feb3ec073293e80f68f3e3605ed
  | 5, 3 => 0x8a5ea71289a91c9688d73e9f88abe238886e62ac886a15c788208d10881d8a71871d2eb8866aa9a8846c8a40840f077881ab4656815c3f3480612a1f7ef8fb767d4f84c87d06b4c27baaca577ae0e1f7797108987952717478f95c1f787236f377f666d775ed454475af0815753f44407472a362746c6be27439e04b73aa03e773723c2a7370e0ec722038166f0eebe86f03b41a6e88dbee6e59c6256e53391e6d39d47f6c6ae4ce6a45c1e26a05dca26a0153b269f3ba0c68c7bb0e6877c4ab681ee14466f8b976667a063766367a6f65ac33fa645aba9c63592b5262cffe74626b4bdc61726fea61270419611f605d60d7547060b95de3605f6e835fdc055b
  | 5, 4 => 0xbea5c2b1be2ed4fcbcb3eea1bcae51d6bc856972bc42622fbaf623e7b7eb041cb434601db0802a1dafaafb42aebee7baae77b883ad2834c0ad00fb3cac882e07ab23472da941cb2ea87a5460a673bcb6a5d37221a52c2341a51e87c5a4d65b8ca4317eaca3962094a20fd078a07d94ce9f8538589f36a4059e5ac9769da692079d1ba8f99cbf1b7a9c0c59cc9bf5d59b9be83b799a9e313599bd0b2a98720da2986541a09741feee95e16e8c9585c72995821654952469c7945f5b48927f0db5925a20fe9205f71b9174cafd916354f79158abf2910b77b290999339905f5f8d9035a3218f4176b68dfe28c78d18dfb18d13dd9c8bd72ff58b1180268aad867d
  | 5, 5 => 0xff618723fa7b49cdf9d5dc94f8c0a9caf71c1030ee371b0fed6ea4b3eba52a88e7286264e5f9e105e3db4e83e3a73ca3e2413579e22d262ae00e4f8bdf2e513edf100f36de56981fde1b18c2dd1a5b1cd9fd3848d93313c4d842a124d81f9893d73e8279d5e02e39d5235975d5155a58d43af766d3bcdb79d111c2afcff515a0ccf85c3aca9ad4e7ca9a965ac9feedb8c77a450ec680b330c4f4d7a6c41b4df5c1e69a8ac1110989
  | 6, 0 => 0xa0aa76c0a077844099be559098fa875097f4255095022a3092822d108ffcc1108eb11d108defe5008c0717608a714d308497536082a1dbb081616210807ec25076a3e3a071ebcc60718331807160721070b6e2706e4120e06b6b95906776bb80630c5f60609667005ff1874057fb2bf0573298d0567fa5105495b4e0524aa2c04ad5dac0462e13504547ac4043aed2d03fe10b503f1a14a03e8417903555a7802f2e5b202f0f7aa02d9ded002d338cd02a697590290636f027df589027b432e026dd442023e5948022760e602196a2601d045a501215bac011ce9dd010922c80104b42a0084b00c0047761600412c3d001f2388001492510012918d0010041b
  | 6, 1 => 0x1401a17513ffc75f13e889c513e23a6c13b13c8e137eabf9135be6a3132f83ee1324be7e1305faff12e8e9b512e6d71512a8bcce1274662d126c23b3122c61ce11d7ef0c11ba5b9911a58ee011a2fa931182c6e91178baad112f8fd310fafe6d10f7dc1910f5bbce10ee966510d6ef02108dfb00107ac064106d9edf1042be7e0feca8e60fd3d8060fc5ca4e0fb57c4d0f9408920f39231c0f0a2ca10ed48efb0eccb7400eaa99e30ea8399e0ea563de0e45f06f0e3592780dfe87010dc576640da2053a0d8687440d7a66490d5091710d1797570d15d59f0cd64ec30c76b2fc0c523e680b760dc10b7562550ae213d90ab5165e0a5a9dcf0a4b7ec00a18d2fd
  | 6, 2 => 0x1cb356241c7283ac1c321cbe1c26e3261be1da131bdc203c1ba8fd461b8989a61b7a5ef31af080381aed5d0e1ae554351aab4b721aa146f21a8a316f1a2a4da919f58fc019ecd0ff19e89c5919c39a4719b775791932068f190bab1118b4be7718b1b33e18a1f77718a1db0a18917f9418667dc9185e1bcc185ae16018491f3e181ff916181d4a4517fb637317e5a7ad17b900e117941e37178f9dc81787b5061783d36c1780a3cc176c3e87175f8857173fcca6170d28fa170095b516da1ef6167d5873167b58e8165c837a163ccd4b163ab96d15e6693515b6f2491576ce42156ea404152b19b514cd083e149e9d9f149a449b146dd678146a44261418b8d5
  | 6, 3 => 0x26929fdb2640d4382618d46626057a5825dda42d25cfafe525c57df72575f2e5254ee82f24fac72624f7ed0f24ebf29024c131742449978423ed20eb232a0c21231ff49b22c988e522a8dda422725c462270645421f40ce021447dac21390654212acd6b20d3d93220c3fe2c2090380e204765262039fdd7201ddecc2014b8841fbf3ceb1fa867461fa76a351f97a2cb1f9748ee1f8294af1f3b74a81f3289d01f263f661f165eb11f1339b11eef54901eebcae41ed2190f1ecfabd91ec054711eaa0ab31ea9381d1ea7e76f1e958f1d1e85a2da1e7df9bb1df565bf1de8e6291dbd2d6f1d7550671d491a0a1d3ed48e1d0b67b91ceeaed11ccae7f81cb4d318
  | 6, 4 => 0x334b791132db49ce32c3ca6c32b29c3232a7a3de329b14f2329818b0325683a632008a2931be3162315e430b315af5bb314fc4ae3134e2c231050b9e30d6f4ba30c5a1fa30656af83020be7a3014f8df3007fae53001770d2fc6181d2fa6f3ea2f4894ad2f364e4c2f16dd022ef431192eb2619a2ea6c05d2e346ced2df74cb82dc7d5cc2dbc46172d7eac952d6ecb4f2d581e152d4599c22cfd4cb22c9221e72c8856932c5b3a6b2c1701f52c05dd8b2bde99f52baf016a2a8549b02a57c6632a410c0329bf13b4298caa25291b6455288e38882866bf56284533b4283cac8827d6add127bf8f032732949c2709954426f8336326b91d2126b622e026a60199
  | 6, 5 => 0x3ebf5c103eaab5b23e51fe3b3e29b7e93e12c7723d86d6683d08d0923cb3b2033cafee803c904c443c73557f3c3bedf23c3a1fcd3c153f903c147d313bf920853bd37f5f3bcc4b8e3bc2caa43b7a7d2d3b3a508c3acea5463ab9c1273a728eb63a37c52c39b5118939b1313539aa4f6c39a6d15b39955ad5396e01d0394fcac6390d0b5438e7fdcc38d4e1af3899aedb3855e7e5384e102a3839ba7d37ad689437a5ab2f3727423436ed2d8536e64155368ed3933628707535c3171d3582312935636ed435389f9734f766ab34e1be4134d6594234bd92e334636cc3344b14f1340c055d33f951ae33ccd7aa339a2be73395cf303387c5c43385f8263376f899
  | 6, 6 => 0x499f2079496afadf494fd5c4494735504932a51249215d7348ef7a5e48c49fca4881c4db4856c31048501028484290cf47eb6a7f47b0d43a47a969a647989971477a04a74770bf934762397847610a6f475821f24741da754735e73c47305cc347224d9e45ec42b745eb319d45d63c9845d333c345c4616d44e31715445fe04743e02b9843c40c8d43a6d47543a5743a43611f16433fa33f4323f83b4307d9304303f2f442e2380a42cafe90426d9733422d12f3422b667c421efd334197cdb141814761417c5d42417ae7e741730c30415c5884409f53bf4072612240561737405380cd40496947401912e63fda45403fbc12573f8b2cfe3f4be5e43f0b3c83
  | 6, 7 => 0x5745e0fb5700cb7856c1f2db5697767c56882d2e5677f86b56738d6156413ac65630c6f7559b0952557f5c91557784d654e3a07254aaacd3549d984f541f25c853df214153b9ba09528ae1165284621c51f4736e51eea6ae51e8184051a3b229518ce16f50fcb6f250c3a09350b98cc05051ca7b4fff82024f852c6d4f7d46494ed591294e8809704e7c20104e6a9c174e4076434dbd4db74d8edfa44d704fb84d4b754a4d2663bc4cd068964cc5fa3c4cad02654c62c8f34c4ae1cf4c3ac3c24c272b804c17e98e4b7565ca4b60c7774b3334694ae5bac34ad4adef4acb11904ab887614a993d914a5305234a48324d4a45571649e928f349d48b0f49a00472
  | 6, 8 => 0x628d2c46628562b16280cd0862563a9961fa0c7661f0cf7061c65e3561b265a16186cf60617feb5d61726fea615b5c49613240f660d36edb60c081b7605add076014a9d06001a9845ff88ac55fd2e99f5f71edf25f3c4a0f5f16df6a5e71f8f65e656a0e5ddfd9db5dd029f45da62f275d9e8de65d915def5d5884a35d091eae5d0437f15d03b9ec5cfc81f05cf2b5ff5c8e153c5c7a379c5c321ee75c11fea25bbb23a85b4dc5895b3aef915b3a8c005b0b3ef55b0a17b25a75721d5a1ac1b159d95b0059cc583a592a4abf58d7e68458c2049758bcfd2358aad328589b9a1a5883ea5058017ea857febcd657d2593e57c264b057bff591579aeed857856266
  | 6, 9 => 0x76e41f8576b1ad37764d3db57615805275346f6c74ebd95c74c30ad37452eaad73bdd483737c6a247370e0ec72c5acef72592772722f2814720f427a718e49e4715da1147111845170cfd2d67086eda0706fc19e6ff14a9a6fd348336fc7ff896f5ef0786f4c16b66ee525036e88dbee6e7d846d6e6a04f06e3412e76d6184826d5d4dc16cb0550e6ca551256c854bde6c55d0e46bc331326a91e72b6a2c09ed6a20aca96a145e33689eda7667d3572567772902676ecbc266fae659667b89e265fdfdb165baa7e565b4e9b465727670654da4786539ae4664ef0a7e641557546412729763d9d96f63b6134d637d11e1632c349262d8cb5d62b5130262ad9431
  | 6, 10 => 0x8577d88584fccbd184ead9598408a2fd83e4fe5d83db0476833fcf3682e41c918297921f827719248268127e823e560d819b4b088182b75981414c058103242c80f382ad809e436d8094d00f803be9a37fbaa5987fa1e4517f7faf457f5d02fb7f5b88137f20d6ab7ef8fb767eed42a27e76a0da7e1c26677da329187d9e80da7d1d729b7d05f6f57cc86c177c8d51b07c433b4a7c355bb07bc583277baaca577b75cc587b725a9f7b6fff987b4daf147b3592ae7aff326e7acc2fde7a70f6017a32935a7a2be2bb7a2269da7a1a3cad79e27b8e797ec6d17976ef16792e645b78b734e578b54dc178734632784a37a478249e1f77d643fe77c76e4b77c42550
  | 6, 11 => 0x9522500394fb60b6946f1f6a93fca1ae93d611bd93cae5fb934f2dc4933784ad9309a0c392f9ae4292b57990927e36f292378418920a199591d7069f9199b1d99174cafd9129b39190bd793590584bd490304c028fe727818fd508d38f8431c68f1475508ef463db8e725f848e26e5f78e1f488b8cfcbcdf8ced8c018ce6acb38cdb19438c87dbf08c0b847c8bb1328c8b34a47b8b342d3f8ab32f768a8af92e8a4ae59e8a41daa189f3a60e89f2d53c89cec5d189aec08a899602ba897fd93188d133a788a51e9d880cdd5b87f14b6d87d94dc7879af346879289638785c8f48779fbe087347efa8697e97e868e67f0862eae4f862496c98614974685a4a126
  | 6, 12 => 0xaa97474aa9d0c5fca97755a4a95a76f5a8fc3611a8255610a7b0e629a78229f8a76b4f4da714d76aa6e386d1a6c7661ca6bf7766a6768364a5da4240a4d670c4a4c467f2a4a14780a37f1985a35a4b36a2f87581a2b12677a296fa28a0fdb8f1a07d94ce9ffc394e9fce969f9f6861d19f67cab99f18498f9f0d7f999efdaaf79ef536919ea165819e2dbe589dccd3d09dc7b8199d5fe66f9d58cf549cbf1b7a9c8b5c7e9c72a3fe9c6f54319c029e899bc6cc179b726d579b5bb1f19aa875a29aa6da719a92dd3b9a1c4f3499428cac993cbbb5992c9f8b98b5e8a7989f410498667ded986541a097c39c6c976f95b197680ef19741feee96dea6ab956a5a7b
  | 6, 13 => 0xc048911bbecb0a92be3bf042bd575833bce537febc9eab44bbff8fdcbbfbc9c3bbf13299bb9554cdbb25780fbb095904ba93e4dbb9aeb3f6b875bcc5b8031352b7c62c7eb7bc51e7b792a617b749d50ab62bf158b5ed3c51b5a0c1abb58ff299b58cdd66b570c9f2b5681dccb56049b5b4ed1118b4844d22b4081b57b3fbf387b34b2de9b312af53b301321bb2a179deb2a00218b28d777ab25b0c10b22ac669b0f756bdb0f45aa7b0b62913aee36e06aecae8e0aeb52edfaeb1faadae8a636eae7a07f8ae129a99add5ff5eadce3011acc12820ac6ef4bfac637b96ac227d08ac207a85ac0d8531ac058a73abd3209dab42051eaaf860f8aabce512aa9e82cd
  | 6, 14 => 0xd72af889d727fa7ed70860edd6d828a2d628a4f4d5e02e39d59bfc3bd578c17bd5547987d4f3c4e7d4cc7bacd43a869fd38af76bd37f8013d2b65212d27d8efbd205b6aad1dd1c13d1256833d0f95577d0e968f8d0ddbfbcd0973915d03db7cad000bef7cf89ee0ccf6ae6fbcf098f64cdef7705cd6e68d0cccc8a9ecc377310cc334abeca2c216cc9ea9cccc9ea613bc955416bc9515ec1c92eff1fc8c3d232c7e9128dc75fdaf8c74f6e12c6fa342cc6b0bde5c65e5153c5e610b9c5d3a1b6c4af04e0c48b39f0c430c904c2d474bfc2ade63fc1fd94bec1c74be6c19cda02c12a8239c1157a5cc0eb8503c0c5fa01c0aefa8cc0a8d512c072144bc060a091
  | 6, 15 => 0xf393490df27dee33f1dfc445f1b74c4bf13e2b22f12bd3c4f0e3bc15efb9afc6ee49d244edff4ae2edf882ededb8a424ed9ec393ecdb2a90ec9aa4e8ec5ed828ec55cda9ebf6128deb9e1ad9eb32daeeeb1a9bc8ea3b5d21ea012874e918fde8e7fc7670e693d23ae54da7b3e542f83be4a6d0f9e3a2e59be3963e6de2d0e57ee25b729ee1d78511e1d1ec39e1c1513be1559b8fe1478568e142fc6ee0cb2df4e06effd1e00e4f8bdfddf97bdeda826fdeb9fbbcde3eef08dd889314dccc86d3dc85c203dc5fc220dbc78eb0dbbbbc27dba5c180dae74a72da3781fdd9fd3848d9b480aad926a0b9d8fc9c9fd8bdf00cd854acfdd83420ded825bc9ed8078597
  | 6, 16 => 0xff8c10b4ff0d80a2fe9f3493fe6faf54fdf4a2a0fd4fe7fafd03f230fd00d8fdfc697111fc02cecffba0428cfb6b201bfaeb22b7fad3ffe0fac0f34cfa9321d7f9f5fb7ff94426f2f93770f2f88ed30ef7e9791bf760f6a9f6f5f7dbf54e52eff3ad7a56
  | 7, 0 => 0x141f8fdd140ddc3213ec0a3313c64d7e13b478a212766fe611f546a611c9fc59108cbea2107ac064106602d20feca8e60f88aeee0f741bf20edcd7070ed48efb0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d7a66490d359d660d31a8270c56f7340c23ba7d0c11c00d0b8bbf6b0b5d6d290ae213d90a5133e10a4a18090a18d2fd09d69a7109c8d28f093db6800801277907f908f707852a5a07540f0806e4120e06d33f7406c8af810626d89106259b00058c8cb80544cdf60499b2c1046cf47e0451cc9a043aed2d0402104d03a5f4b30306fda902fbbdeb02f5fddb02cb099502c7e1c601dd076b01c0cf2f00f26ece007bfa2a002f4827
  | 7, 1 => 0x26f479f926c74c0626b6092925720095250869ae24f1d90e24c4815c24bad1af242a74e0241a19e722f2b39022d42c9422c988e5225227cd2232fccd21f40ce0216845b420c3fe2c20bd10b42039fdd71f97a2cb1eebcae41eb180c41e1b1b781dad523a1d4bffee1d0c61251c7f660e1c567a591c1160c61c02e4e51bd38e271b9b06e31b6588df1b30b0d61b22957d1ae554351a93f4c61a28899f19e4b47719c2d80519b15e681983ef5b196939d2196926bf194d07b418bc18ae189246be17c2485d17941e371780280516ed244d169ad4dc168319a41658ec56163ab96d159b56a615303b8814c25be7147ef837147be17a144456111435991e14352eb4
  | 7, 2 => 0x3ecde4943eca17bc3e51fe3b3d7b1e3a3d32d0403d084ce73ca49d893c5cd0913c394efb3c153f903bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a4179283a3b4fbd3a2919be391c69b538d4e1af3889bf72386dc67538495668376a4f693661bf2535db239335958136358f846f356e0b5e34d1c21a34bd92e33387c5c433513a60325683a631c32ec331b30d7c317904b9315f0dca313507a630c2219f3092a0e2301873802ffd69612ff00c9c2ee5f83b2dbc46172cfda1512cf45da32ceb381e2c9d909e2c4612372b5379482ad2a9b42aa950482aa4095a2a360412292e66d928f2496d28f185fd28dc699928a5bcb42880e0ed2818739c280c0815
  | 7, 3 => 0x54f23f9c54bb116253e4bf65538ed0be52c6dafb52652dd55264f3015223ea5a51f4736e51d26b815164663951529dc450429db55015e3964f85907a4f2308104f1c75a54eb1e7524e14e5134def43ed4dabcdca4d2f3c8a4d2885244cd3f7294c8d80f44c8364a34c034b734b36c4a04b0d46544ae5bac349d837ae49c137dd49a1a3af493d4cfb48be36e947f7376147e5621747b0d43a470ecdb246f3f1d64621c46945db640945d1eda1452bb7f64514c0b444efaef6448b58424488eff643e02b9843a4bde94323f83b4303f2f442ea7fa942a809fe41ba41a0417604ab40c92568409f8ab4408d4406405648194027bccd4004728e3fe16c1f3ef2c930
  | 7, 4 => 0x6ee525036e7107e06e4243826e0cb12c6d7b8cdc6d5d4dc16cb455396bbf6b7e6afb3f026ad542766a498d1169904ec96874221a686021f667d35725679e3ab8679b211f675a94b06722ad0067108e5267103ec56689a5d1664a2e4d6608c413655e0be16525ac4a64bb1a686482b4d96438425e63ff7f4763d8096f63201c0762df652162a89ff762125aeb61b3740a61356e3460c081b7608a602b6014a9d06013f4555faaa4325f10dd595ee65ec95e199a5c5d3edab75d017f515cfc81f05b8b47325b53dfd65b1760205a910ab55a0f56b158bcfd235883ea5057c463485731eb8a571cea8356c7b29456713ef9564fc878563a363755fdc57d555e780a
  | 7, 5 => 0x8ef463db8ed4acb68e6a85208d8425078cac4f718c29f8e18c0b847c8b3625d88ac1d3288a7a9a9d895dd9a188c8f86087b4a88f872633628682d83b859d96c6855ede98852f6aa284fccbd184689b4d84135e9584013fe783b31a7d83490ab0833fcf368302b3d682e694cb82843189824f20f681c3b156812fe8bb8128f3f38077f719804dee4d7f2d59fd7f1e4fa97e0ce9f17dd7bdf57c7dc63b7c3a52057b7c8fb07a5ac63379ff8fe979fc07f6795af538794886ac78e4f5a278ba6f2e77e48d2577cbd18277b25d0876b0ffbe76abcfae768e6365764d3db575a33707748bed82739f2b3971e3fb2171cfa26f711403f871118451705ab05b6f36b6b8
  | 7, 6 => 0xad7136f2acd99b96ac840cc0abd3209daabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8d53ae9a8aceb64a888922ba85bc329a837e8f9a7de7870a77db8c7a77550a7a5cfa42ba54349f0a42a80b8a4234630a3ac4ce7a258df4ea185d949a14d2a6ca10a5eb9a039bc45a022680c9e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19972845b98fd6fd798e90a559839f57d97e4107297c39c6c97942172967edfc895feb81b956a5a7b95546bd094dbd1b494acc9529492ddb293ffe5d59311a7b392b579909244de839242763790dec3a290943691902d5b0c8f0950aa
  | 7, 7 => 0xcda49f1acd52d7cdcbd6d1cbcaccec61ca86cefdca62e07fca2c216cc9d81675c9ad816cc90dcec6c82a4e78c7abb727c6b0bde5c68acfd0c66c1ee5c58557c3c4da6697c4cca2acc3753fb4c2d474bfc2ade63fc169a7a0c11b76cfc0cf08e9c060a091bf75efa6bef995f1bed51344bead66f1be769f18bdbc8780bd15572dbc1d1430bbfbc9c3bb969c62bb25780fba47a138ba2b822dba11faf3b9653685b8db3bf4b7f96484b7c62c7eb7794bf6b749d50ab5c668b8b4ed1118b4659c05b413c523b40748eeb401a675b34b2de9b275c1e6b1838f47b1295a81b0b62913b03b1c5fb0049811af359018af0a244eae96a897adf62d26adf473f8ada97aa9
  | 7, 8 => 0xff0a3806febb539efdf4a2a0fd533e5bfd1304b1fc4e4806fbadfa39fb34fe8ff8f9194ef8ec2452f80adb2cf56a71faf54e52eff00c28baee9b0dd6ee82c328ee18b783ee12c54decdb2a90ec58a0dbeb7c0bb4eb406b8feab44034eaa4b7c1ea5d0618e9e3dfc4e8dba282e8a202a5e78c552be73de06ae72b167be6527f1ce59e6d1ae4386609e3c8fa22e3963e6de1df1b87e183f5d5e0cb2df4e00e4f8bdf47c1a2df35f6a6dcf66048dccedae9dc5b1b28dc06615adb27b5cbdabcacbbd99d6794d8fc9c9fd80e38fad7fdd228d43a869fd37f8013d271ba71d205b6aad11892ced0bc3a17d0657b73d03a22d3cff609b7cedaf033ce16f6e3cdef7705
  | 7, 9 => 0xffb3f673
  | 8, 0 => 0xf9554771f56a71faee12c54deab44034d43a869fc708d5a6c68acfd0c43bc065bc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959311a7b38302b3d677cbd1826e42438269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88aa8888888888000000000000000000000000000000000000000000000000ee00ee00cc00cc00000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000aa00aa0088008800
  | 0, 1 => 0xa8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000005577557777777777000000000000000000000000000000000000000000000000ffcc0000cccc0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | 0, 2 => 0xaa00aa00aa00aa000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000eeccaa00cccc00000000000000000000000000000000000000000000000000001f1f1f1f3f3f3f3f000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0
  | 0, 3 => 0xe0c0e0c0c0c0c0c0000000000000000000000000000000000000000000000000f0c0f0c0c0c0c0c0000000000000000000000000000000000000000000000000fcfc0000cccc0000000000000000000000000000000000000000000000000000fc00fc00cc00cc00000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000a888a88888888888000000000000000000000000000000000000000000000000e0e0e0e0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0c080c080
  | 0, 4 => 0x55555555ffffffff000000000000000000000000000000000000000000000000aa88aa88aa88aa8800000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000eeee0000cccc00000000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccc8880cccc8880
  | 0, 5 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000ffff0000ffff333300000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaa00000000
  | 0, 6 => 0xececececcccccccc000000000000000000000000000000000000000000000000aa00aa00000000000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000aaaa8888aaaa88880000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0
  | 0, 7 => 0x3333333333333333000000000000000000000000000000000000000000000000fcfcfcfccccccccc00000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000aaaaaaaa8a8a8a8a000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 0, 8 => 0xaaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000cccc3333cccc3333000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3
  | 0, 9 => 0x5a5a5a5a5a5a5a5a0000000000000000000000000000000000000000000000003333ffff3333ffff000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000cc880000cc880000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000f0f0e0e0c0c0c0c0000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ffffffff88888888
  | 0, 10 => 0xfa00fa00f800f800000000000000000000000000000000000000000000000000fffff0f0ccccc0c0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000000000005555555577777777000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0
  | 0, 11 => 0xffff0000cccc00000000000000000000000000000000000000000000000000000f0f0f0f3f3f3f3f0000000000000000000000000000000000000000000000000000cccc0000cccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000ff00ff00ff33ff33000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ff0000ffff0000ff
  | 0, 12 => 0xf0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000aaaaaaaa88aa88aa000000000000000000000000000000000000000000000000fe00fe00cc00cc00000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000f0f0f0f0c0c08080000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000ffff0000fcfc0000
  | 0, 13 => 0xffaa0000eeaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000ff00ff00ff00cc0000000000000000000000000000000000000000000000000000ff00ff33ff33ff000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 0, 14 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000a0a0a0a080808080000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000ffffa0a0cccc80800000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0
  | 0, 15 => 0xeeeeaaaa00000000000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000ffffa0a0ffff80800000000000000000000000000000000000000000000000000000ffff3333ffff000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c00000000000000000000000000000000000000000000000005555555544444444000000000000000000000000000000000000000000000000ffff3333cccc0000
  | 1, 0 => 0xf0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000cc888888cc8888880000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa000000000000000000000000000000000000000000000000001111111133333333000000000000000000000000000000000000000000000000ff00ff00cf00cf00
  | 1, 1 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000f000f000c000c000000000000000000000000000000000000000000000000000f0f0f0f0c0f0c0f0000000000000000000000000000000000000000000000000ffffffffc8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f050f050f0000000000000000000000000000000000000000000000000fa00fa00c800c800
  | 1, 2 => 0x3ff03ff33ff33ff000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffccffcc000000000000000000000000000000000000000000000000000000000000ffff0000cccc000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000ff00ff00fc00fc00000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 1, 3 => 0xc888c888c888c888000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ff00ff00c800c800000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000aaaaaa8888888888000000000000000000000000000000000000000000000000aaaa5555aaaa5555000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0
  | 1, 4 => 0xffffaaaaffff8888000000000000000000000000000000000000000000000000aaaa0000888800000000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000e0e0e0e000000000000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fafafafac8c8c8c8
  | 1, 5 => 0xf8f8f8f8888888880000000000000000000000000000000000000000000000003333ffff0000cccc000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000ff00fc00cc00cc000000000000000000000000000000000000000000000000000033003333333333000000000000000000000000000000000000000000000000fafafafaf8f8f8f80000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000011ff11ff33ff33ff
  | 1, 6 => 0xffffaaaaffffaaaa00000000000000000000000000000000000000000000000000ff00ff00cc00cc000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ffffaaaacccc8888000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00aa00cc008800000000000000000000000000000000000000000000000000ffff00000000ffff
  | 1, 7 => 0xf00ff00ff00ff00f000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000f0f0f0f0d0d0d0d0000000000000000000000000000000000000000000000000ececa0a0cccc0000000000000000000000000000000000000000000000000000ff00aa00ff00880000000000000000000000000000000000000000000000000033cc33cc33cc33cc000000000000000000000000000000000000000000000000ffffaa00ffff8800000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88
  | 1, 8 => 0xa8a8a8a800000000000000000000000000000000000000000000000000000000cccc0000ffff3333000000000000000000000000000000000000000000000000ffffff00ffffcc00000000000000000000000000000000000000000000000000ff000000cc00000000000000000000000000000000000000000000000000000099999999999999990000000000000000000000000000000000000000000000003377337733773377000000000000000000000000000000000000000000000000fafa0000f8f80000000000000000000000000000000000000000000000000000aaa8aaa888888888
  | 1, 9 => 0xfffffffff0f0f0f0000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffffaaa0ffffaaa0000000000000000000000000000000000000000000000000cccccccc333333330000000000000000000000000000000000000000000000006666666666666666000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0a0f0a0e0a0e0a0
  | 1, 10 => 0xffcc0000ffcc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000005f5f00005f5f000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000c8c80000c8c80000000000000000000000000000000000000000000000000000f0f0f0f05050505000000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 1, 11 => 0xff00aa00ff00aa000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffccffccffccffcc
  | 1, 12 => 0xffff2222ffff2222000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cccccc88cccccc88
  | 1, 13 => 0xf080f080f080f080000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000fa00fa0000000000000000000000000000000000000000000000000000000000ffff0033ffff003300000000000000000000000000000000000000000000000000000000f0f0f0f0
  | 1, 14 => 0xffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffffff00ff0000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000fefefefecccccccc00000000000000000000000000000000000000000000000000ff00ffffffffff000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0
  | 1, 15 => 0xffffffffccc0ccc000000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000ff00ff000f000f000000000000000000000000000000000000000000000000000f0f0f0fffffffff000000000000000000000000000000000000000000000000fffff0f000000000
  | 2, 0 => 0x33333333000000000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffffffffccffccff000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000003030303000000000
  | 2, 1 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff505050500000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000003333ffff00000000000000000000000000000000000000000000000000000000ffccffcc
  | 2, 2 => 0x33333333000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0
  | 2, 3 => 0xf0f0f0f0c0c00000000000000000000000000000000000000000000000000000ff55ff5555555555000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffffffff0000cccc000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cccccccccccc88880000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ccccccccffffffff
  | 2, 4 => 0xaa00aaaaaaaaaa000000000000000000000000000000000000000000000000ffffffffccccc0c0000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ec00ec00ec00ec00
  | 2, 5 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffffa0a000000000000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000aaffaaff00000000000000000000000000000000000000000000000000000000ffccff00000000000000000000000000000000000000000000000000000000000000ffaa0000ffaa
  | 2, 6 => 0xffffffff00550055000000000000000000000000000000000000000000000000ffff333300000000000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffff00cc00cc000000000000000000000000000000000000000000000000000000003f3f3f3f00000000000000000000000000000000000000000000000032323232323232320000000000000000000000000000000000000000000000000303030333333333000000000000000000000000000000000000000000000000cccccc00cccccc00
  | 2, 7 => 0xff00ff0088008800000000000000000000000000000000000000000000000000f0f0f0f000f000f0000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000afafafaf0f0f0f0f
  | 2, 8 => 0x5050505050505050000000000000000000000000000000000000000000000000ffff5555ffff55550000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000cccc0000ffffffff000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000ffffffff00ff0000
  | 2, 9 => 0x5544554455445544000000000000000000000000000000000000000000000000ffff0f00ffff0f00000000000000000000000000000000000000000000000000ffff00f0ffff00f000000000000000000000000000000000000000000000000000000000303030300000000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5
  | 2, 10 => 0xffffffff00aa00aa000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000ff0fff0f0f0f0f0f000000000000000000000000000000000000000000000000dddd0000dddd0000000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5000000000000000000000000000000000000000000000000ffffffff0f000f00000000000000000000000000000000000000000000000000ff03ff03ff03ff03
  | 2, 11 => 0xf0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000aaffaaff00ff00ff000000000000000000000000000000000000000000000000bbbbbbbb00000000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000ffffffff55ff55ff000000000000000000000000000000000000000000000000f0fff0ff00ff00ff000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3
  | 2, 12 => 0xf3f3f3f300000000000000000000000000000000000000000000000000000000ffffffff00f000f0000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000f0f0f5f5f0f0f5f50000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000fffff0f0ffffc0c0
  | 2, 13 => 0xffffffff0a0a0a0a000000000000000000000000000000000000000000000000ffffffff0c0c0c0c000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fcccfcccfcccfccc00000000000000000000000000000000000000000000000000f000f0f0f0f0f00000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000000000ff000000ff
  | 2, 14 => 0xff11ff11ff11ff110000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f000000000000000000000000000000000000000000000000fffcfffccccccccc00000000000000000000000000000000000000000000000088888888aaaaaaaa000000000000000000000000000000000000000000000000fcf0fcf0cc00cc00000000000000000000000000000000000000000000000000cfcf0000cfcf0000000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0
  | 2, 15 => 0xfaaafaaafaaafaaa000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00c000c000000000000000000000000000000000000000000000000000ffffffffdddddddd000000000000000000000000000000000000000000000000ffffffcccccccccc
  | 3, 0 => 0xf000f000f000f0000000000000000000000000000000000000000000000003333222233332222000000000000000000000000000000000000000000000000f0f00000c0c000000000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f0000000000000000000000000000000000000000000000000ffccff00cccc0000000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ffffffff000f000f
  | 3, 1 => 0xeeccaa00eeccaa0000000000000000000000000000000000000000000000000000fa00fa00fa00fa000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000ffffff00cccccc00000000000000000000000000000000000000000000000000000000007777777700000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000f0fff0ff00000000
  | 3, 2 => 0xee00ee00ee00ee00000000000000000000000000000000000000000000000000000000ffffaaaa000000000000000000000000000000000000000000000000f5f5f5f5000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000f0c0f0c000000000000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ffffffff00005555
  | 3, 3 => 0xffffffff55005500000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000ccccccccc8c8c8c800000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000003333777733337777000000000000000000000000000000000000000000000000ff33ff33ff33ff330000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 3, 4 => 0xf0ff0000f0ff0000000000000000000000000000000000000000000000000000ffffffff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0fff00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000000000000022222222000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa00000000000000000000000000000000000000000000000002222222200000000000000000000000000000000000000000000000000000000ffff0055ffff0055
  | 3, 5 => 0x55005500ff00ff00000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000f0f0a0a000000000000000000000000000000000000000000000000000000000fffffff0fffffff00000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffff3333ffff0000000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ccccddddccccdddd
  | 3, 6 => 0xff55ff55ff55ff55000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ff00f000ff00f00000000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffa000ffffa00000000000000000000000000000000000000000000000000000000000fff0fff0
  | 3, 7 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000fefefefefefefefe00000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 3, 8 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000afafafafafafafaf00000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000000505050505050505
  | 3, 9 => 0xffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa00000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 3, 10 => 0xcccccccc0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ccffccffccffccff0000000000000000000000000000000000000000000000000f000f000f000f00
  | 3, 11 => 0xf0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a
  | 3, 12 => 0xff00ff00ff00000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 3, 13 => 0xfafaf0f0fafaf0f0000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ffffff00ffff0000
  | 3, 14 => 0xffffcccccccccccc0000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000eeeecccceeeecccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18200e16401860021740181808164098082a0440184c08144010200e0c40184c2012401844200f4018381a04401018080c4018080e0b4010141007401808100a40480810074010180a0440180802004
  | 4, 0, 1 => 0x18080c044010900c044018080c2340184c201a4018380217411084401b40e014201b40184c3e04401878100740e870201b4098080a1a40181832044
  | 5, 0, 0 => 0xc04081409940003088a46a1650004c0405140d140003098a456335000441c290286d4000319008101b5000886230148bd40003098b808165000b422021486d4002201808082c50000c222915859400030e00852125000a8260e1486d4000301034500450004c04050209d40003010204c255
  | 5, 0, 1 => 0x882602218114000308908521b50008826022086d400220184c801b5000a82602158fd400031f040363d50000c38290d8594003c01020360c50000c260e1d86d4443a10814360460004c0429028ad40003098a4721650000c26021c0ad4000309808520750000c26370806d40003010042e365
  | 5, 0, 2 => 0x882610078314002201004981750004c1c4b1486d4004601808102650000c264a1486d4000308808363f50000c2602248ad4000309840361250000c38290806d40048018081a0450000c22021491d40046018081a04500088060204115400031f070201b50004404290d8314000309910200f5
  | 5, 0, 3 => 0xcae02148ad4000909808520750015826551486d4000308950201b50000c26102981140013010a4a40c50000c0c191486d40013070a40a2b50014422020286d4002d09808522b50000ca0211486d4002201014021750008806131493d40011010a4364e50008862021493540003010b80c045
  | 5, 0, 4 => 0xc260e3086d4006008808521b50017c2202148ad4000309908522b50004c52050d97940011010a4365d500088b8050806d400032d808522b50000c2602290fd4000308808b42b50000c260e1486d40003011641a0450004404050d81140013070a40a355000441c290d831400222c008521b5
  | 5, 0, 5 => 0xc2602158fd4001134808521b50000c04440085d400220184cd02350004c043b028a14005f0999c521b50017c2202148d54000309808526650000cca021486d4000308838363f50000c32290d8f54000309838021b50000c7421148ad4006409808c42f50000c26633106d40013010a4560c5
  | 5, 0, 6 => 0x1cc22021486d4007209808521b5000880613079c5400220188452705001bc22021486d400220992cd00450000c260e149b940051098080a2b50000cda0e1486d40003088a4361650004c04290281d40013010a4564e50000c26021482940003010a4566c5001ac22021486d4006a08808521b5
  | 5, 0, 7 => 0x17c1c290d8f5400130112c500450004c0429159754000309838527950000c261f1486d4007809808363f5000000613080490001301014560450004c1c291583140022010042e0c50008826690803d44403108a4ee0460000c2676149d54000309950202b50000c260e149d140003010a46a6c5
  | 5, 0, 8 => 0xd00021486d40013011fc0a0450004c3a0e1486d4001301090500450000c26023f0114007d09838521b50000c262929059400220184cd00450004404290d9f14007b08808521b50000c260e158fd4001101014363f50008806133d01140022018080c045001802602148ad40013070a46a0c5
  | 5, 0, 9 => 0xc22681486d4000344008521b50000c261b1f9794006b09808522b500088d4871485d4006a09808522b50008806024305d400220184c208550004cd202148ad4000309a10521b50000c260e1a8fd4000309a0cd0045000882602312094000309838522650000c260202205400131486cbc0c5
  | 5, 0, 10 => 0x4c0405158fd4000341808100750000c2602038fd4005f08808521b500088061330a2940003098f8203550008806020401d40013010a40e0c5000a8260e0d8fd40003460a4363d5001cc2602148ad4008b0184cc28a50004c1c290286d4000309a24521b50000c22023106d40003098a456165
  | 5, 0, 11 => 0x4c04051408d40022018401e3d50004c0459258114000308878521b50000d228d1486d400110106c7e0c50004452050d85940022018042e1650024006130803d400220184c528f5000451c021486d4002235808021750000c748d1486d4002235008021750000c26020c81140013010a4567c5
  | 5, 0, 12 => 0xc04290da5d4009608808521b50000cb60e1486d4000301018523550000d2a02040994005f09808525250000c2602310ad40011010a4369450000c2668148ad40003010a4366c51108452050d9dd8002209808401b50004c0405498114000301018522b500088d25c0806d4000349008522b5
  | 5, 0, 13 => 0xc1c290d9b14001301014500450000d3a023086d40022018093e1750000c269e149d54005f09808522b50000c22301486d400034e808521b50000c22024e011400030999c522b50000d3602148ad4000309808529a500088260214a6540022099a00a0450000c22981486d4005f08838521b5
  | 5, 0, 14 => 0x8806290da954000301004501750008806020409940013010a4569450000d060206811400111486c2c0c50000c26a430a2940003099a1460450000d440e1485d400a108954521b50000c04010b895400030e008523550004c042b1f8314000309a80528a50004c52051585940003098a40e165
  | 5, 0, 15 => 0x17c26290d9794000212018521b50000d58021486d400030102036ab50004cd20e1486d400031486cbc3d50000c26aa149d5400220184cc2a950008826680203140003098c0522b50000c26021708d4000309838521250000c04290daa1400a70980852a650000c221b1f85940003098f8201b5
  | 5, 1, 0 => 0xd6402148ad4001301188502f50000c04061486d40013148ac2c0c50000c04061481140013190080a1b50004c042e120114000309910c28a50000d62021486d400b009808521b5002842655148ad4000309abc201b50000c2202149494004601808021750004c04290dab940022018095a045
  | 5, 1, 1 => 0xc260e14ae140003088085235500088065c0803d40013010a0084e5002dc2202148bd40003070a436b650000c260214ad540003098ac7e1650000c2602170114000308808522b50000c26021b81140003010a40e3d50004c045a028ad4002201809680450004c045902811400b309808522f5
  | 5, 1, 2 => 0x8806bf1486d4000308838522b50004c7c050806d40003098097c0450000c26bd148d54002201014102650004c04bc1486d40003010a4100750017c22020d8fd400030998c521b50000c260208049400030e008521b50000d7602148ad400220180836ba50004c7c1d0806d400b909808522b5
  | 5, 1, 3 => 0x8804b4028114002a09808522b50031588021486d400031e0081007500024261e1486d4005f09808563f5000080c290286d4000301110102650008806130130d4005f09808526e50008806020bb094000308838523550004d8202148ad400030980852c050000d360e1486d40022098c0c42f5
  | 5, 1, 4 => 0x4c0405298114000359038521b50188592290d9dd800130112c522b50000c26bd1486d40013012f80a045000880668020f54000308b20521b50000c0406140114001c010a40a1b50000c261007b1d40013010a58c1b50000c2668020954000309838520f50004c042e02811400030101836045
  | 5, 1, 5 => 0xc2602308ad4002266084521b50000c263e0d9c54000309809961b50000c2602148ad4000301018363f50004c042e020314002201a6cc28a50004c0a2802059400220184c04ca50000c220e1486d4005f098a4561650004c0424148ad40002030a4360c50000c522b0b0f5400030980852525
  | 5, 1, 6 => 0x4c0429029494005f09808b42b50008806216706d4000309808521a500088060d34011400030e008363f50008842056686d4007809808521b50007004290d83140000018080c044
  | 6, 0, 0 => 0x4d06290286c2cc0001b4c26290d8598000309a7852284530008c11010a4360c60004c04290d8ac18c001104c04616906d8000309809a2291ab0004413010142e0460000c26020d8fda0c001100d3c9b14a298000309808520f63b00044a1098c0521b60004d068e010a436c00110a8261b1f8598000309838521b12b0019e13220a4360c6
  | 6, 0, 1 => 0x89b0020282036c001104c04290da5180022098c0521b17b0008c0309808521b60008826021486daec000184c04191486d800220184c04d60db000061341878521b60008826021486daac000980888290d9758440309808528202380044034f0a5143d60004d06020d8fc18c006a00c22021486d800460980852051ab00044130127096046
  | 6, 0, 2 => 0xc260e1486c50c006780c26440d8fd800030111052351eb000061301110521260008826540806c18c002400c26021486d800226f04c521b6eb000061301154522b60000db85c010a436c000184d3c02148ad800226d84c041b1fb00006131f008363f600089a8da010a46ac001128804290b831800900184c1c290db00044030980852d96
  | 6, 0, 3 => 0x88be13070a436c0009808b24b1486d8000309809c4290db0000013010a40a2b50004c04291a8304ac001104c041b270fd8004601844041b1fb000000309808520750038426021486c4ac000184c041b158fd800220184c04e00db0004403010a436df600088065c010a46ac001104d3c8e14a298002201838521b1eb0008c0309808c21b6
  | 6, 0, 4 => 0x89d213010a436c001100db0020d82d8000309808521b74300044e709808521b6003982602148146ac007280c26021486d80003010a436361eb0004403510082e3f60004c04290286d26c007200c26020d8fd800133480888290db000440309808520f60000c2602148ad14c001100c26981486d800220184c04e30230000683010a4101b6
  | 6, 0, 5 => 0x880613180a436c007704c0429028a18000308808521b1eb0000613010a44c2560000c2683010a41ec001100c26ed1486d80003010a436271eb001cc0309808521b60008806130127008c000184c041e1486d8000008808521b062800440309bb0201b6001ac2602220a436c00113ac26021486d800034dba804290db000c80309808c41b6
  | 6, 0, 6 => 0x1180613798a436c002f84c22021486d8000309bc804290db00026021486de20c60008804291a8f418c2209bc042290286dc0003099d81c290db00006136e008523560011806134f0a514c001100c26ef1486d8002270808521b1eb0002602148a06a0c60000c26021a8fc4ac000184c88290d859800480184c0429143001c213010a436286
  | 6, 0, 7 => 0x3fc0613010a436c000184c7c440806d800220112c1a290db0004403010a436fe60008806fd1486df8c000184d06024e0118000309808521b7db00006137d008521b60000c2602170a456c000184c521b7c85980003098c804290db001f013010a4360c6003dc26021486c18c007b00c22021486d8002201808521b7ab00006131486de8166
  | 6, 0, 8 => 0xc261b1fc1c2cc001100c26290dc198002209808c4050db00006130116452046001180613070a436c008280c22021486d8000001844041b1fa8008c0309808526e60008826681481436c008200c04290d8f580046019b404290db0000613418c0521b60040c26021486c18c001100c27020dc058002209808363f2eb00006130106c7f006
  | 6, 0, 9 => 0x184c04211486c56e00018081c290d8f58000309c3088290db0000613010a06a3f6000880602148987ac000980852050d895800225b8c4042917b000065f09838521b60042e14131486c2cc000980852050dc25800036c00888080db0000613010a4b42b60000c26021486e10c000184c0429140998006401808521b1eb001c8130101436046
  | 6, 0, 10 => 0x3e006130106c7ec001504c041b1f895800038804404290db0021e0309838521b6003dc06130106c7ec008700c26021486d80003098f80429093000061101270521b60000c26020d8fde2c0001a9136021486d80003098085c291ab0004403010d47e3d6000880631010a46ac007300c2602148a18002209808522f86b0008c030980852746
  | 6, 0, 11 => 0x11806022d06c7ac00110a82602148d5800a109a0caa290db000060214820363660000c260e1486c7ec001100d64021486d801030184c041b1fb0004403099a0360460044406021486c7ac0001a9004290d8f580003098a4201b7cb00044131486c2c0c6000f026021486c18c006a00c2602148ad8010b0184404290db0008c13010a4560c6
  | 6, 0, 12 => 0x4c04290286e28c000184c88290dc05800462f84c045a0db001420308808521b6001180613010a4f2c001100c26021491580003098a436166830000613010a437136001ec2602220a436c001100e24021486d800224d80852050db00044031e008101b60004c04440286c7ec001104cd2020d8fd800900980852050db0000613010a4366c6
  | 6, 0, 13 => 0x88d6130106c7ec220980842050d811c0046098085235063000440214814363d60004d06290d85818c004800c26441486d800462f808521b1eb000061301460371760000c26aa010a456c000184404290406d800467084c04290db00044038b084521b60004c04290286c50c00111a826020d8fd80013010a40a280230022a0309808521b6
  | 6, 0, 14 => 0x44426290286c2cc000000c260e1486d4000308808521b17b0023813010a4360c60000c263e1486c2cc001100c261b1f8598002a0980836281fb0008c0309808563f60046c0613010a436c001100c26028d06d800220184404290db00044036c108101b60004d488e010a436c001100c040d1486d80022018081a29023001cc030980853196
  | 6, 0, 15 => 0xc2202468a436c001104c521b270598004601844521b0b300044132a1a4201b6001180613010a44cc000184c521b15859800220180a40290db000061141808521b60000c2602080a008c000184c051f1486d800030880842290db000068301034521b60000e3c13010a46ac004180852050d8f580003099a146290db0023a13010a40a1b6
  | 6, 1, 0 => 0x3982602148d418c002300c26290d8cd800220184c05220db000061301110c41b60008826029081436c007200c26290d8598000308808521b8bb088260214814367770000c2602148ac7ac001114426050d8598002235a8804290bb0004403010a410266003d906021481436c000004c042915831400460184c04351fb00006134186c7e166
  | 6, 1, 1 => 0x613010ac7ea002304c04290286d80003098a46a1612b0008c0309808701b60008826050d8102cc007b80c04291a8f5800ee09808522806300044030980836c260049426021481436c000184c04d11486d800221504c04050db000440392008521b60000c26021494c6ac001100c27231486d800f60184c042915b00006131f0a4201b6
  | 6, 1, 2 => 0xc26024e0a456c002404c04290286d80003010a6541b1eb0008c2a09808363f60000d3602220a436c001100c260206811801290980852050db0002602648a40a1b600088d4021486c2ec001100c26610da298002209808521b9430000613010a437276004980613010a436c001100c260214949800220184dd8294530020a0309808522b6
  | 6, 1, 3 => 0xe5c13010a436c000184c04291ac1d80022018441c290db000072d41808521b60000006111486c2ca008580c2602148ad80022099a0521b0630000602220a4363d6000882602258a46ac001100c2687148d58007b9604c04290db00044131486c2c5d6003980613010d47ec009580c22021486d800031d04c1c290db000c803098c0521b6
  | 6, 1, 4 => 0x35106da010a436c00018e842290d895800e4098080a1b1fb00006021486df23d60000c2629140d42cc0009808521b060958002209808520507b000be1301110521b6003b80613010a07ec001128462021486d8002209809c605023001060214814101b6000880613978a514c001100cb8021486d8002209808c41b0630000613210a436256
  | 6, 1, 5 => 0x11806130112436c008e04c04290d975800220184c042915b0020603098a4361660039826021481436c001104c049c02811800034197004290db000268e01110521b60008806211486ceec000184c0429040ad800220184c0408133001f003098a4361660000c26021486e62c001100c04ad1486d844030980a601b0238004403148d42c3d6
  | 6, 1, 6 => 0x4c04290d83228c000184c041b1f895800223504c521b0b30004403210a4363d6004dc0613010a436c000184c84290d8a18000309808522b17b000449b010a4360c6000aa6c13010a436c0001a0c04080d811801350184c1c290db0026803010a4363d60008806133406c7ec000184c04290dccd80022098c052050db00044030980837326
  | 6, 1, 7 => 0x3dc06021486e74c00018f026290d859800220184c04291ab0008c03098a456166000880613010a672c000184d0602148ad8000309808422915b000061314ce03616600088d6131486c2cc00018e842290d8a18000341808521b05b0000613070a436176000a826021486e0ec0009808521b1403180013010b848290db0002602148a0080c6
  | 6, 1, 8 => 0x88069b0106c7ec001100c04299ecf1800220180852179db00106021486c7a0c60000c26021b8a436c001100c04b41486d800001100c26680228000613010a4571760047426021486c18c008884c521b0b03180013010a4364e12b00026022c8a40a1b600118260e1481436c008180db0020406d800461684c04290db00006130146052356
  | 6, 1, 9 => 0xc2602170a436c000184c042e14811800460184c52350b3000440309808534160050006021486c7ac0001a8804290b895800030980836281fb0000613010a0083f60000c2683010a46ac000184c041b1fc5180003088081c290db00006139f808521b6002dc2683010a45ec000180a7c290d8f5800220184c04611ab000a2130101436256
  | 6, 1, 10 => 0xc7c1c010a436c0009808521b14139800038e84c041b1fb0008c0308808b41b60044406130d8fc2cc000184c0429a20a180013010a686050db00026020286c082560000c2602220a41ec001100e84290d8f5800cf01910521b1eb00044036c020361660000c2602148d62ec001117c26020d8fd8000309950201b12b0019e0308808521b6
  | 6, 1, 11 => 0x1180613210a436c001153404290d8f58000309808521ba630004413010a4374b60000c260e2a8a436c0001b6022021486d80051098080a1b14300006134f038521b60000d06020d8fc7ac0001a0c62021486d8000309808521ba53002920309808521b600118065b010a436c00110a826021486d800220184e9029a3b00045460980853456
  | 6, 1, 12 => 0x88f6131486c2cc00a880c26021486d8002209814363f0b30008c031d084521b60004c04290d9744ac002304c04290d831800220184c1c2915b0004403210a4101b6000000613148ac2ca001100ea0021486d800220184c0429a7b000454e09808521b60008822021481436c002317c22021486d8000308808521b003000be13010a4362b6
  | 6, 1, 13 => 0xd451d010a42ec00098080a1b14011800130147c52050db00044130154c52356003980613148d42cc002300c26021491d8004809808521b0630000613070a4368a60000c7421648a436c000184c04290d8498001301324521b063002920309808021b6000880613a90a436c001504d06021486d800000983852050da80006132a04036286
  | 6, 1, 14 => 0xc26026486c7ec001100c27581486d80013010a436282eb000061308808522b60011806130106c7ec000184c04be1486d800e4098a40a1b0b3002ae0309808521b60008826021483c18c007700c26291405980083010a4101b063002ac0309808521b6000880613070a46ac0001c7826021486d8002201d5442290db0000754098a436166
  | 6, 1, 15 => 0xc26021489c6ac000184c0429298118002201808101b1330004413180a4360c6001ac26021486c4ac000017c22021486d4000309d6404290db0008c13010a4364e60008826020286c68c003504c04290d895800e609808521b063000441301270080c60011806021486cd8c001100c26290d979800480184c041b1fb00000220184cc28a5
  | 6, 2, 0 => 0xc260214d7836c000184c055d0d8fd800227084c04291ab000440301570101b6003e006021486c7ac000184c521b0b0958002209808535b0db0004403098081e3f6003dc06021486c7ac000184c2202148d58015a0184c04290db000068301020363f60000c22021481436c002314426020286d800030895004290db00044030998836166
  | 6, 2, 1 => 0xc2202220a436c0009808b2290d831800220184d0e290db000d413010a4362860039806130106c7ec0001808880d1486d8000309808522b3ab002c00309838521b600088d2021486c7ac001100c2610450118000309d60521b8bb000440309d7c521b60011806132a04036c001139c26020d8fd8010301808521b1eb0000613070a4b41b6
  | 6, 2, 2 => 0xc26290d8a02cc002404c04050d81180003098a450040b300006131486c2d1460011806130116856c003200c2602148d5800220184c201bb1b00044034d8a436166002dcc813010a45ec003584c04290d8a1800030980ac4290db0004403098c0363f600088d4021486c7ac00b080c26021486d80046098080a1b023000445c010a40a1b6
  | 6, 2, 3 => 0xc26021486ed2c001136804290dda18000309d9c041b1fb0004413010a40a2b600118be13010a456c0009a0c044b1486d800220184c042903b000440309950200f60059806021486c7ac001100c26870086d8000001808521b3628008c13010a4365d60000db013010a456c00b280c26023106d80022018a436161eb000440309d90521b6
  | 6, 2, 4 => 0x1100c26026686c08e0009b7004290286d8000309c30881b1fb00006831486c2c3d60004c04050d8fc4ac001128426550d8fd800460184c045a1ab000440309db0201b60000c26022c86c7ec000184d3c294514d801110184c04291ab0000613010a4376b60000c26a4010a46ac0001a0c04290dda9800222f84c521b0b30008c6009808521b6
  | 6, 2, 5 => 0x8806130118436c00231ac26021486d800130101436281fb0002683010a40a3560000da613010a46ac00231a826021486d8000309838521b1eb000442a098086a3f60008804b41481436c00b780c26290d859800220986c7e160630004413010a40a35600118be13010a46ac001104404290d8318016e0184c04290db000456d09808521b6
  | 6, 2, 6 => 0xc26023106c4ac000184c04290dc5d8000309b24521b0b3000441334808520f60000c26681486c4ac001100c27701486d8000309808520515b000065c01110521b60000c2602468a436c001100c42296686d800460184c521b0b3000005f09808522b50008806110106c7ec004ab8426021486d800f701a0c04290db0002602170a40a1b6
  | 6, 2, 7 => 0x8827721486c2cc000184c1c290d979800220184d3c294530000602030a4362860000d2a13010a44cc000184404290d83180003418a4101b0b3002e20309808521b600088d602108a436c000184c042e0d81180000098080a28022800061341808021b60000c22021486c56c00231cc26021486d8000309a0c04610db0009003098a436166
  | 6, 2, 8 => 0x88b8021486c18c0050be026551486d80022019b404290db000440309a78c28a60000c260e1482036c007300c26290d859800220184d38040b3001660309808521b60000c26c91484036c000184c04620d8a180022019a0521b1eb000069b010a4362560000c26290d859d0c000184404290d8d580003099a0521b143000070a08808521b6
  | 6, 2, 9 => 0xc2602148d5f2c000184c042e140118002201ddc04290db000be13010a4362560011826021486cf8c00112dc260214a09800220184c521bbb3000002201808102650011826020286c7ec0001dd426021486d80013012f852050db0000613010a4377460008826021d81436c000184d069e14a29800220184c04293730000613b9808521b6
  | 6, 2, 10 => 0x880613be8a514c000980852050d94d80003098086a3f83b0000613010a4565260000c78130102036c0001a6c04290d8a18002209808522b063002f803098085235600088077b010a436c000184ef4021486d800000184c7c100da800440309808528560000c2602148ad4cc00bc80c2602148d5801780184c04290db00044030980852746
  | 6, 2, 11 => 0x88063a108a46ac001104c04291a8318000909a0c04290db0008c0349008521b60017c26021486c50c001100c2602149e5800030984404290db00026dc010a4360c6002dc0611010a436c0009808363f060958000309808520413b00026290286c2c2560042e1413010a46ac001100c2602bf0118002201970041b1fb00006132c8a436166
  | 6, 2, 12 => 0xc2602148a068c008200c26021486d80003098085235683000553609808363f600088f613180a436c000980852050dc1d800034180852380db0008c0309808c41b60008b0213010a436c00c000c26021486d800460184cd0290db000440309808563f60000e3a021486c7ac008880c521b0b0f58002201dfc04290bb000448e4d808521b6
  | 6, 2, 13 => 0x8826022586c08c000184c7c02148d5800220184c04351fb088063a108a436047000896e13010bc7ec00018f022021486d8004601844042915b0002602170a4360c60000c260214e0c36c00110a40a1b0b0f58002a09808363f83b00006136e008363f60004c041b140fc18c0009a0c04291a831800131481436280b3000078209808521b6
  | 6, 2, 14 => 0x602030a436a001100c269c340118000309a0c04351fb0004413010a46a4e6001180611010a46ac000184c0429158d5800038504c042915b00044da010a4368260008806131486c66c008880c26021486d8004601a6c04290db0019e0309910523560000c260ec28a436c000184c0429158318000309808521b3ab000442a0980837846
  | 6, 2, 15 => 0x8806132a0406ac000184c0544140fd80003098c0521b12b001dc0308808521b60000f10021486c7ac000980a30290286d8000309809380412b0004403098c0c41b60000c26546e04036c001100c42290de1d800462f84c04290db001c80309808523560000c26a40118436c001100c26020de19800222884c04051ab0000613010b8363f6
  | 6, 3, 0 => 0xc26024e0a008c000980852050dc5d8002a09a0c041b1fb0000613010a4378960000c2644438a436c00111a4b8021486d8000309964d0290db0008c130106c7e0c60011826290286c2cc000000c260217011400134180852050db000441301014083560008806021483c7ac000000c2202148ad40022098080a610db000442a09808363f6
  | 6, 3, 1 => 0x882602c78a436c001100c04290de398010a09808521bc6b000440351008538c60004c04290d94c18c002880c22021486d8018b0184c04290db00000030880852355000880602148042ec001100c60290d8f58000309808521bc5300142132a8a4362560000c26301486c50c001104c04291a975800226a368521b0b30016e0309808522b6
  | 6, 3, 2 => 0x4c04290dc1c18c00110b426021486d800220184c522b0b300142132a8a4362860000c22021486c08c008180c2602148d58002201834d0290db001f003098085235600000061c010a436a000184c85921486d8002209a7852054530004403c8808521b60004c521b0b0304ac00111ec26551486d8004609808521b4a3003200309808521b6
  | 6, 3, 3 => 0x1180613180a436c009b00c26020d8fd800460184c049c023002f20309808521b6000880613148d42cc00112dc262917859800220184c521bca30000613010a436f4600088521b0b0f418c001104c04050de4d8000309b70521b0b3000446b09808523560004c521b1405818c000184c363f0b095800223504c04291ab00006130106ca63f6
  | 6, 3, 4 => 0x88061b1f8587ac001166026020286d8000309808523b14300006130d8a07e1660004c22021481436c001100c26020085d8002201808521bcbb0005a13010a4371760012006130127008c007700c2602148ad80013010a40a1b13b00006130106c7f0760000c26021486f2cc001104c044b0d8fd800226604c04290db0000613ca80852356
  | 6, 3, 5 => 0xc26021486da0c001100c26021491d801820980852050db00044030980b3a1b60000c2602148a338c000184d3c4414a29800221504c521b0b30008ca109954521b60000c26021486ca4c000980a30290d83180022018e842290db000440309808379b60000c26dc1484036c001104c04050d88d8002201e68041bccb0000613170a436166
  | 6, 3, 6 => 0xc263e010a436c0009808521b0645d80022d004c04290db000440309808363f6004d4be13010a436c00cf80c2602148d58002201a6c521b4530008c131486c2c0c6000882602028d47ec002880c2602148ad800031d20c42290db000061322678521b60004d06021486c18c001104c04056686d8002209808c21b063000c813010a40a1b6
  | 6, 3, 7 => 0x4d06021486c9cc000184c041b1fc5d800034a84c521b0b30000613010a4562560008806130157008c002300c261b1f859800e40980852051ab000061341808363f60000c26020d8ff42c000184c049c2c8118000309808521b15b0000613010a4560460000c26021491e2ec002304c045a0286d801110980852050db000061301460363f6
  | 6, 3, 8 => 0xc2602148ac50c00018085c061486d800220184c04860db0000613010a46a2560008826020286c08c005b84c0429178958005109a0c04050db000440309808c435600089a8130118836c006984c04290286d800220184c04ce0db00044b709808c42f6000880613340a46ac007084c04441486d80003d120c04290db000440309950201b6
  | 6, 3, 9 => 0xa826021486c4ac000184c0429140d58001308808521b0630000613010a46b146002dc2602148a05ec002300c26021494980013010a4362706300006131486e0e16600088264b1486c2cc0009a0c04050d811800222f84c042915b00044031d0a437a560008826021486cbac000184c0429146918000309abc04290db0000613010a437a36
  | 6, 3, 10 => 0x88d613010a436c000980852050dbe58006409808521b063000061308808363f6110e826020286c08e000184db40e1486d800220184c842913300006130106c4e3f60008806130148748c0001a0c04291a8f5800220184c0544c9b000f613010a4365360040c0613010a436c002300c220e1486d800222f84c04291ab00044130101450046
  | 6, 3, 11 => 0x8b4e021486c7ac00098f83a021486d8010f0184c042915b0008c1301168360c6001200613010a456c000000c260214949400223504c04010db0034c0309808521b60004c04050d8fe0ec000184e30290d859800032f84c042915b0004403098a436166000a826021486c50c002300c2602148ad80022098086a3f0630004413148146a166
  | 6, 3, 12 => 0x6a826020d8fe0ec000184c05a91486d8011c0184c04290db00006131486c2d176001200613010a46ac000184c04c9148d5800221d08452050db000000308838521b50000c2602028a008c000184c0429158fd800460184c04291ab00044030980436166000880613016a036c003200c26020d8fd800465b84c042917b00044030998436166
  | 6, 3, 13 => 0x1185413010a436c007280c2602148d5800032804c04290db0002602258a4362560000c2602148a046c00098f804290286d8002209808c41b17b000441301014363f600118be130106c7ec000000c2602148ad400036c20c04080db0000683010a4103560000c74d3108a436c006984c04290d831801650184c04290db00026021481436d06
  | 6, 3, 14 => 0x4c0429028d44ac001100c26024f86d80022098080a1bd5b00044130106c084e60000c26022c8a46ac001100c04061486d80022018c460290db0002602258a4362860008b54130106c7ec2201884521b0ba29c00036984c041b1fb00006290d8587a2560004c04290286c56c0001808521b298f5800e60184c04291ab0000613010a436936
  | 6, 3, 15 => 0x29c0613010a456c0009808363f838318000309808c21b12b0035c0309808521b60000c2630d68a436c001100c26021701180022d600c42290db0000613010a4368160000c7413010a456c000184c04290dc258000308a7804290db00026023f8a40a1b60004c04241486c50c001100c26023106d800031486c50161eb0008c0309808761b6
  | 6, 4, 0 => 0x8806130101366c00d900c26020dc1d80046018a436161eb00045b109808521b60008806130127046c000184c04290dec18010b8504c041b1fb00026021486c18d0600088061c010a436c000184c04610d8a18000309808521bd7b0008c130112c521b60008874211486c18c009a80c2602148ad8000309808522802300026021481450356
  | 6, 4, 1 => 0xbe13010a4371760000c26021486f68c220184c04293b811c0022018e8421b1fb00044130106c7e0c6000882602908146ac000184c045a0dc5d8004609808520515b00044030980852706
  | 7, 0, 0 => 0x8806130106c7f0770008b6c0309808521b700088063a010a4363d7000008c0309808521b6000880613da808521b70000c7413010a436287000024a0309808521b6000880613bf808521b7000880613010a4368270000c260222084521b70042c4413010a4360c7000880613010a4379c7003d8440309808363f70008826024e0a4360c70000c2602220a4362f7006c8440309808363f7
  | 7, 0, 1 => 0x6e8440309808521b7000000683010a4101b60042c440309808363f7000880613010a437b970008b700309808521b700088061301270363f70008942136d008521b70000c26021486c2e25700088260214820360c700000900309808521b6000894213010a4360c700088061314840368a7000880613010a6601b700000061301324521b600089b0e109808521b70008807b709808521b7
  | 7, 0, 2 => 0x89a803098a436167000004403098093804600088061301020363f700089420309808363f70008806021486c7bbd7000882683010a4360c7000000613010a436e86000882602108a4360c7000880613010a7781b70008806d8098085226700088f613010a4368a7000880613010a436d070008806131496836167000880613dd808521b700000440309808520f6003b844030980852357
  | 7, 0, 3 => 0x880613df008521b70000c269e010a436257000880613010a4362b7003dc0613010a4363d700088a203098085235700118063a09808521b70008806130106c5e3f7000880613010a46a1670008806131f008521b7000000613220a4361660008806a20980852357000004403098c0521b60008806021486c2e3d70033c4413010a40a1b70000c26021486c5017700001cc0309808521b6
  | 7, 0, 4 => 0x88061301108521b700000260214814362560000044a109954521b6000880613010a437c07000880613aa808521b700390440309808521b700000061301164521b6000008c0309838521b6000880613010a437a470008b7e0309808521b700088061341808363f70008942b709808521b70000c26022a8a43625700088061301084363f700089b013010a40a1b700118440308808521b7
  | 7, 0, 5 => 0x880613010a46a2570000c269e010a4362870000c2683010a4360c7004d48c0309808521b70000044131486c2c0c60070c061301110521b7000880613010a7841b7000880613010a437c1700088069e4d808521b7000880613010a42035700088063a01084521b7000880613010a4376a7000880613010a436357000880613010a408357000880613010a4c21b7000896e13010a4362f7
  | 7, 0, 6 => 0x88269e47008521b700000440308808521b60008806021486d143d700000440301034521b600000440214814363d60000026021481436286003d84403098a4361670000c2683010a436357001180613010a4361770008826f0010a40a1b70008b880309808521b70008806022a8a4363d70000c26836d008521b700088069e010a4363d70008806131486c2c3d70000c26022a8a436287
  | 7, 0, 7 => 0xdb01301110521b70042c4403098a4361670040c440309808521b70008807c609808521b70040c0613010a4101b70008806134e0a436167003dc440309808521b7000880602108a436177000896e0309808521b70008806021486c7b3a7000880613010a45035700285f00309808521b700000000309838521b50008b8a0309808521b70033c061301110521b70000044030986c7e166
  | 7, 0, 8 => 0x8807c809808521b70033c4413010a4360c700118440309808522b70008806131482036167000894203098a436167000880613010a46b19700118061301154521b70011806134f008521b70008806132a008201b7000880613010a4379370008806130101436047002dc061341808521b7003500613010a4362570000c2602170a436287000882602220a40a1b70000c27c7010a436287
  | 7, 0, 9 => 0x880613010a437ca7000000602220a4363d60011844030980852357000880613418a4361670000c781341808521b700089b013010a4360c7000880613108a43616700724440309808521b7000880613010a4362370008806d809908521b7003500613010a4362870008b300309808521b70008806131486c5e167000008c13010a40a1b6000880613015f8521b7000880613010a4365d7
  | 7, 0, 10 => 0xf9a1341808521b7000880613010a437cc7000880613108a4201b700000440309808522b6003d80613010a4362570008806d809808363f700088d60309808521b7000880613010a46a3f7000880613010a59a1b70000c26021486c7a2570000c2602220a40a1b7003b8440309808521b70000c265401110521b7000880613010a437cb70000026021486c182560000044032e008521b6
  | 7, 0, 11 => 0x119a80309808521b70000c26024e0a43625700000440309808523560000044b709808522f60000c26021486c503d7000880613010a4361670008806134e1a0521b700398440309808523570000006136e008521b60000026021486c500c60000006130106c7e2560008806a209808521b7001180613010a4b41b70073c440309808521b700738440309808521b7003b8061341808521b7
  | 7, 0, 12 => 0x613010b8521b600144061341808521b70000006130106c503f6000000613418085235600088260214814363570008806131486c2dd070000c2683010a4361670008a8c030980852357000885413010a4363f70042c0613010a436257003d84403010a4363d70000d441341808521b70008806a209808021b7003904413010a40a1b7003d80613010a43628700088a20309808521b7
  | 7, 0, 13 => 0xc2683010a4201b70000c2683010a4360470000c26021486c5e2570042c0613010a436287000880602e88a4363d700000442a09808521b600088061301014363f700088061301408521b70000c26024e0a43628700089a80301084521b700089bc03098a4361670000c26021482036257002dcc80309808521b7000880613010a4201b7000880613010a43604700088061386008521b7
  | 7, 0, 14 => 0x880613010a46b477003d88c0309808521b7000880613010a450047000880613010a437147000896e13010a40a1b700088060214820363d7000880613e9808521b700088061397808521b700088063a09808523570000c26021482036287001180613010a4363d7000880613010a4370170000c2602108a436257000008c13010a4360c60008807d209808521b7000880613010a4921b7
  | 7, 0, 15 => 0x118061301270521b7000880613011a0521b70000c26da01110521b7000880683010a4363d71100c7413010a436048004444403098a4361670000c2602108a436287004148c0309808521b7000008c0309808363f60008806132a8a4368a70008806134f0a4368a70008806fd010a4363d700754440309808521b70000c26021486c502f7000880613a40085235700088061301750521b7
  | 7, 1, 0 => 0x8807da09808521b7001180613010a4101b70008807d909808521b7000880613010a46b457000880613010a4378770000006131486c2c25600001ee03010a4363d6000880613010a42e3570000c26021486c7f077000000613010a4365360042c8c0309808521b7000880613010a437d871100c2602108a40a1b8000880613010a437d770008826021486c19d670008806d8098a436167
  | 7, 1, 1 => 0x880683010a4101b7000880613010a4363f7000880613010a4378c700118061341808521b700118061301084521b70000044031486c2c3d60043c440309808521b70000006131486c501660008826021486c6a0c700120440309808521b7003b84413010a40a1b7001180613010a4362f7000000613010a4370760000044130112c521b600118440309808521b700000440309a1c521b6
  | 7, 1, 2 => 0x398440309808521b70000c2683010a4363f70008806130106c6a3f700088070a09808363f70000c26024e164521b70008826021481436167000880613010a43626700088060214cf4363d70008806136d008363f7000894413010a40a1b70008806130115452357001180613010a4371770008806130106c7e0c700088061314814361670008806132a0a4361670000c260210b24521b7
  | 7, 1, 3 => 0x8c03098a43616600088260214814201b700000061341808521b60008826021481436047000880613010a437ab700000440309808c21b60008a8c0309808521b70008806132a0a4201b70076c440309808521b7000896e13010a4360c700000061301460521b600000440309808521b600088a213010a40a1b700088061301570521b7000004413010a40a3560008806130106c7fc17
  | 7, 1, 4 => 0xd441301110521b700088063a09808521b7000882602148143628700118061308808521b70008806130106c7f9370000db013010a43628700000440309a78528a6000880613010a4b435700088061301040360470008826021486c185d7000896e0309808363f70008807dd09808521b700770440309808521b7000000613010a43717600088260214814362570000db013010a436257
  | 7, 1, 5 => 0x4d4440309808521b700089421301154521b70008806130148452357113500613010a4360480000fbc1341808521b70000c260214814362570000c741341808521b7003b84413010a4360c70008826021486c19cb7000880613010a4374770008806a209808521770008826021486c19ca70008807de09808521b70000c2602220a43616700089a8030980852357000880613010c0521b7
  | 7, 1, 6 => 0x11806d809808521b70000c26021481436287000004413010a46a0c60000044e109808521b60008806131486c6a16700088070a098a4361670008826021486c2c0c7003b8440309808363f700000061308808521b6000880613010a436177000880613010a42e047000000613010a436276000894413010a4360c70000c26021486d145370000c2602220a4201b70008806131486c2c0c7
  | 7, 1, 7 => 0x2220309808521b6000896e03098a43616700000061352008521b60008826021486c1825700088a20309808363f700088260214814363f7000004403098086a3f60008826021486c080c70008806130106c7e16700000c80309808521b60008806a209808363f7003d8440309808523570000c2683010a4361770008806130177c521b7001184413010a40a1b700088a213010a4360c7
  | 7, 1, 8 => 0x880613010a6881b70008bc40309808521b700000442a09808363f600784440309808521b70008826021486c500c7000880613f0008521b70008806130106c7e257001180613010a40a1b7000004413010a40a1b6000008c5f09808521b60008806130106c083f700088061386008363f70042c440309808523570000c26021486c4ad07000008c0309808b41b60008806130127052357
  | 7, 1, 9 => 0xc26021486c4be67000880613b6008521b7000880613010b8521b700088061301794521b70008806130106c503f700088061341808523570008806130108452357000880613010a437e470000c26021486c182570008bc60309808521b7000880613010a45e3570000c2683010a4368a7000880613010a4c41b7000880613010a437637000002683010a40a1b60000006d309808521b6
  | 7, 1, 10 => 0x880613010a437b37000896e0309808c41b70000c74d309808521b70000c26021486c503570008806da010a4363d700089a80309808521b7001184413010a4360c70000c26021486c500c71100c2602108a436048000887413010a40a1b7006fc0613010a436287003b84403098a436167000880613f4808521b70008bd00309808521b70000c26021486c6a257000880613f3808521b7
  | 7, 1, 11 => 0x880613010a4378d700002170a09808521b600088260214814361770000006130106c7f07600118440309808363f7000880613010a437eb700088061301484521b700088a203098a4361670008826021486c7e0c7000004403098a46a16600350061341808521b7002dc0613010a4362570008807ea09808521b7000000613010a436f96000880613010a4367170008806130106c7f847
  | 7, 1, 12 => 0x1180613010a436357003d8440309808521b700118070a09808521b7000000613010a436d06006c8440309808521b70008806131486c2c257001180613010a4360c70000044031d084521b6000004413010a4360c6002dc0613010a4362870008806131486c081670008806134d808521b7001180613010a4362b70008826024e12c521b700088540309808521b71100c26021486c2e8a8
  | 7, 1, 13 => 0x42c440309808521b700000061341808363f6000004413010a4364e6000000613010a4362b600088061301270521b70008806130127052047003b80613010a436257000019e0309910521b60008806131486c501670008b580309808521b70000006131f008521b600414440309808521b700000440309808363f60008806130138c521b7000002683010a4360c60000c269e52008521b7
  | 7, 1, 14 => 0x284061341808521b70008806137e808521b7001440613010a436257000000613010a46a2560000044130101436046003b80613010a4362870008806131486c2dd870042c061341808521b700000440309950201b60008806d809808523570000c268301270521b7001196e0309808521b7003980613010a436357000887413010a4360c700001c80309808521b6000004451098080a1b6
  | 7, 1, 15 => 0x89a813010a40a1b70008806131486c7e1670000c26546e008521b7001440613010a436287000896e03098c0521b7000882602149680a1b7000000613010a450356000880613010a4371770008826021486c2e0c70000c26021486c082570008806a2010a4363d7001184403098a436167000004413010a4365d600088061301084521b70008bd80309808521b700088063a09808363f7
  | 7, 2, 0 => 0x118a20309808521b7000008c030980852356000880613010a436347000880613010a437d07000004403098a436166000008c0309808522b60000c26021486c4b14700000446b09808521b600000446a09808521b60008806130106c2e3f70000c26021486c5004700119dc0309808521b70008bda0309808521b70008806131486c2cdd7000880613010a40a35700002060309808521b6
  | 7, 2, 1 => 0x42c4413010a40a1b700088061301510363f70008826024e0a40a1b700001cc030980852356001200613010a436047001180613010a43625700000441301014363f600000000309808522b5000882602718a40a1b7001180613010a436047000880613f7808521b7000880613010a437a57000880613010a7dc1b700088061308808521b700089bc0309808521b70000c26021486c4bd77
  | 7, 2, 2 => 0x88070a0980852357000000613010a43625600000440309808c41b6000880613010a437f1700118445f09808521b7000880613010a46a0c70008806d809808521b70033c061341808521b7000880613010a46ba470008806130127036047001180613010a436287000880613017c0521b700088260214968360c700001c813010a40a1b60000c26021486c7e25700001dc030980852286
  | 7, 2, 3 => 0x880613010a4370d7000880613010a4367770000044130106c7e0c6001180613010a4363f7000880613010a4761b70000c7413010a43625700088540309808363f70043c8c0309808521b700118065f09808521b7000896e03098085235700000445f09808521b6000000613010a436286000000613010a450046000882602108a40a1b700088061301168363f70000c26021486c503f7
  | 7, 2, 4 => 0x8be40309808521b7
  | 8, 0, 0 => 0x230880613010a436e220184c04290d8a1c440309808521b12b8880613010a4201b71100c26021486c08e222880c26021486dc00220184c04291ab0880613010a4361671100d4413010a436eee1100c26021486dc44b70184c04290db8880613010a4363571100e1413010a436e220184db4021486dc440309808521b0638008c0309808521b6
  | 8, 0, 1 => 0x1100c2683010a436e220184c04211486dc440309808521b17bc2c440309808521b71100c26024e0a436e001100c26020d8fd9ec220184c04290db8004413010a4360c6113500613010a436e220184c04292d06dc00220980852050db0880613010a4361771100c7413010a436e000184d06021486d800220184c04290db0880613010a4363f7
  | 8, 0, 2 => 0x880613010a40a1b70000c26021486c50c000184c04290d895844036c04c04290db8004403098a436166
  | 9, 0, 0 => 0x440309808521b6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x30031c0000700000000000000000000000000000000000000000000000000000f037006064000000000000000000000000000000000000000000000000000000cc80006d0000000000000000000000000000000000000000000000000000000000001c0000700000000000000000000000000000000000000000000000000003ffc003ff800000000000000000000000000000000000000000000000000000030f38e38e79800000000000000000000000000000000000000000000000000000c0341c606470000000000000000000000000000000000000000000000000000030030000000
  | 0, 1 => 0x3007f0218f000000000000000000000000000000000000000000000000000030f38e00c61000000000000000000000000000000000000000000000000000000f03703707e000000000000000000000000000000000000000000000000000000003ffc007ff000000000000000000000000000000000000000000000000000033fcbff9f9bf00000000000000000000000000000000000000000000000000003cffce3ffff800000000000000000000000000000000000000000000000000003fc80006d00000000000000000000000000000000000000000000000000000000c0340060640
  | 0, 2 => 0x300303101a000000000000000000000000000000000000000000000000000000f0c71c7186700000000000000000000000000000000000000000000000000000fc83006d00000000000000000000000000000000000000000000000000000003f0cf1ff39ef00000000000000000000000000000000000000000000000000003f03f03f07e00000000000000000000000000000000000000000000000000000003007c0000700000000000000000000000000000000000000000000000000003f03f0060640000000000000000000000000000000000000000000000000000000c30800c610
  | 0, 3 => 0xc30800c610000000000000000000000000000000000000000000000000000030c38800c61000000000000000000000000000000000000000000000000000003cf80006d00000000000000000000000000000000000000000000000000000003c03c00606400000000000000000000000000000000000000000000000000000033437f129af0000000000000000000000000000000000000000000000000000000001c00007000000000000000000000000000000000000000000000000000000f30e00c610000000000000000000000000000000000000000000000000000030f38e000600
  | 0, 4 => 0x3ccbc83fffff0000000000000000000000000000000000000000000000000000030031f101a700000000000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000ffc0006d00000000000000000000000000000000000000000000000000000003ffffe3ffff800000000000000000000000000000000000000000000000000003fffffc00000000000000000000000000000000000000000000000000000000030038038078000000000000000000000000000000000000000000000000000000cc80006d000
  | 0, 5 => 0x3340031280000000000000000000000000000000000000000000000000000000fff7fc6d65700000000000000000000000000000000000000000000000000003ffc003ff9a8000000000000000000000000000000000000000000000000000030fc8fc8f81f0000000000000000000000000000000000000000000000000000033437c0000700000000000000000000000000000000000000000000000000003ffcb63ff9a800000000000000000000000000000000000000000000000000000ccb49c6d6570000000000000000000000000000000000000000000000000000033437c00000
  | 0, 6 => 0xcfb4fc6d657000000000000000000000000000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000003ccbc80ed6500000000000000000000000000000000000000000000000000000033401f1280700000000000000000000000000000000000000000000000000000f0c71c6104700000000000000000000000000000000000000000000000000003ccbc9c6d65700000000000000000000000000000000000000000000000000003f00303f01a0000000000000000000000000000000000000000000000000000030f00638e188
  | 0, 7 => 0x3334b63929a800000000000000000000000000000000000000000000000000003cfbcfc6d657000000000000000000000000000000000000000000000000000000fc0fc0f81f00000000000000000000000000000000000000000000000000003fcbf9c6d65700000000000000000000000000000000000000000000000000000ccb49c0000700000000000000000000000000000000000000000000000000003ff3fe3fe7f80000000000000000000000000000000000000000000000000000033437c1082700000000000000000000000000000000000000000000000000000ccb49c60640
  | 0, 8 => 0x33437f929af00000000000000000000000000000000000000000000000000003fffffc6d6570000000000000000000000000000000000000000000000000000000001f00187000000000000000000000000000000000000000000000000000030f38e00000000000000000000000000000000000000000000000000000000000cf80636f188000000000000000000000000000000000000000000000000000030c38838c79000000000000000000000000000000000000000000000000000000cc8b606d1a8000000000000000000000000000000000000000000000000000003c73801ce30
  | 0, 9 => 0x33c7b9c9ce3700000000000000000000000000000000000000000000000000003337fff92fff000000000000000000000000000000000000000000000000000003340631298800000000000000000000000000000000000000000000000000000c000006000000000000000000000000000000000000000000000000000000000ffc0037f800000000000000000000000000000000000000000000000000000030f30e00c61000000000000000000000000000000000000000000000000000000ccb49c6d00000000000000000000000000000000000000000000000000000003fffffc00007
  | 0, 10 => 0x3303b038078000000000000000000000000000000000000000000000000000003fff8e06d610000000000000000000000000000000000000000000000000000030f00038e00000000000000000000000000000000000000000000000000000003cfbcffef7df000000000000000000000000000000000000000000000000000000300600000000000000000000000000000000000000000000000000000000003ccbc83ffff800000000000000000000000000000000000000000000000000003fff49fffe5700000000000000000000000000000000000000000000000000003ff3fe06c650
  | 0, 11 => 0x3ffc0006d00000000000000000000000000000000000000000000000000000000f0c71ff39ef0000000000000000000000000000000000000000000000000000000349c0065700000000000000000000000000000000000000000000000000003c03c03e07c000000000000000000000000000000000000000000000000000003f03f03f2fe800000000000000000000000000000000000000000000000000000ccb49c0000000000000000000000000000000000000000000000000000000000fff7fc0000000000000000000000000000000000000000000000000000000003f000fff001f
  | 0, 12 => 0x30f38e38e6100000000000000000000000000000000000000000000000000000033437c0280f00000000000000000000000000000000000000000000000000003f03f006064000000000000000000000000000000000000000000000000000003ffc37c00000000000000000000000000000000000000000000000000000000030f38e00c00000000000000000000000000000000000000000000000000000000cc801c6d007000000000000000000000000000000000000000000000000000000c309c0c61700000000000000000000000000000000000000000000000000003ffc003ef000
  | 0, 13 => 0x3f34003728000000000000000000000000000000000000000000000000000000033437f1280700000000000000000000000000000000000000000000000000003f03f03f0640000000000000000000000000000000000000000000000000000000fc0ff9f9bf00000000000000000000000000000000000000000000000000003ffc303ff9a000000000000000000000000000000000000000000000000000003f34003f280000000000000000000000000000000000000000000000000000003cf8003ef000000000000000000000000000000000000000000000000000000000f30e30e798
  | 0, 14 => 0x330363121a8000000000000000000000000000000000000000000000000000033f7bff1efbf00000000000000000000000000000000000000000000000000000030060000000000000000000000000000000000000000000000000000000000033437f0218f00000000000000000000000000000000000000000000000000003ffc0037f80000000000000000000000000000000000000000000000000000003ffc0606d00000000000000000000000000000000000000000000000000000003f3cf7ff39ef00000000000000000000000000000000000000000000000000000334363129a8
  | 0, 15 => 0xffc37c00000000000000000000000000000000000000000000000000000000003f73fc0c61000000000000000000000000000000000000000000000000000003ffc063ff80000000000000000000000000000000000000000000000000000000003fff92fff00000000000000000000000000000000000000000000000000003ffc063ff988000000000000000000000000000000000000000000000000000000c30830c79000000000000000000000000000000000000000000000000000003ccbc806d65000000000000000000000000000000000000000000000000000003ffcb606d000
  | 1, 0 => 0x30338638278800000000000000000000000000000000000000000000000000000c0001c6000700000000000000000000000000000000000000000000000000003fcff80fde70000000000000000000000000000000000000000000000000000030f38e07186700000000000000000000000000000000000000000000000000003f03f000000000000000000000000000000000000000000000000000000000000334303129a000000000000000000000000000000000000000000000000000003000803929a800000000000000000000000000000000000000000000000000003f03f0070660
  | 1, 1 => 0xc38463631c8000000000000000000000000000000000000000000000000000033f40039e8000000000000000000000000000000000000000000000000000000300380000600000000000000000000000000000000000000000000000000000030f38e00e61800000000000000000000000000000000000000000000000000003fffffc0c6170000000000000000000000000000000000000000000000000000003006302188000000000000000000000000000000000000000000000000000030f38e08e61800000000000000000000000000000000000000000000000000003303b0000600
  | 1, 2 => 0x3fc3ff9f9bf00000000000000000000000000000000000000000000000000003ffc003fd00000000000000000000000000000000000000000000000000000003fcbf9c0000000000000000000000000000000000000000000000000000000000003ffc006570000000000000000000000000000000000000000000000000000033437c0000000000000000000000000000000000000000000000000000000003f03f03e07c000000000000000000000000000000000000000000000000000003ff3fe3fc7f000000000000000000000000000000000000000000000000000003fffffc0c610
  | 1, 3 => 0x301c00607000000000000000000000000000000000000000000000000000033f7bff9efbf00000000000000000000000000000000000000000000000000003f03f000060000000000000000000000000000000000000000000000000000000fff7ff7ffff00000000000000000000000000000000000000000000000000003303b03907a00000000000000000000000000000000000000000000000000000033431c0000700000000000000000000000000000000000000000000000000000337c8312e50000000000000000000000000000000000000000000000000000030f38e38c790
  | 1, 4 => 0x3ffc37fff807000000000000000000000000000000000000000000000000000003340000000000000000000000000000000000000000000000000000000000000ff07e07e078000000000000000000000000000000000000000000000000000033f7bfc00000000000000000000000000000000000000000000000000000000000f30e00000000000000000000000000000000000000000000000000000000003f37f7ff2fef00000000000000000000000000000000000000000000000000003fff8e3fff98000000000000000000000000000000000000000000000000000033f7bfc0c617
  | 1, 5 => 0x30f38fc0000700000000000000000000000000000000000000000000000000003337ffc0065700000000000000000000000000000000000000000000000000000303303107a000000000000000000000000000000000000000000000000000003f03c006064000000000000000000000000000000000000000000000000000000034063929a8000000000000000000000000000000000000000000000000000033f7bff8e79f00000000000000000000000000000000000000000000000000003fcff9cfde77000000000000000000000000000000000000000000000000000030fc8ff9f9bf
  | 1, 6 => 0x3ffc37fff9af000000000000000000000000000000000000000000000000000000fc0fc0d0170000000000000000000000000000000000000000000000000000033437ced65000000000000000000000000000000000000000000000000000000f00303701a000000000000000000000000000000000000000000000000000003ffc37c6d00700000000000000000000000000000000000000000000000000003f03f03707e000000000000000000000000000000000000000000000000000003f003006000000000000000000000000000000000000000000000000000000003ffc000007ff
  | 1, 7 => 0x300f81f81f8700000000000000000000000000000000000000000000000000000ffc37c6d000000000000000000000000000000000000000000000000000000030f38e08c61000000000000000000000000000000000000000000000000000000cf80606d00000000000000000000000000000000000000000000000000000003f00303f0000000000000000000000000000000000000000000000000000000033c8b9f9d1b700000000000000000000000000000000000000000000000000003ffc303ff8000000000000000000000000000000000000000000000000000000033437f101a7
  | 1, 8 => 0x3007c0000000000000000000000000000000000000000000000000000000000cc8003ff9a800000000000000000000000000000000000000000000000000003ffff03ffe4000000000000000000000000000000000000000000000000000003f00000600000000000000000000000000000000000000000000000000000000300081c80007000000000000000000000000000000000000000000000000000033fcbe39f9b8000000000000000000000000000000000000000000000000000033f40038e0000000000000000000000000000000000000000000000000000000033037c00007
  | 1, 9 => 0x3ffffff8e79800000000000000000000000000000000000000000000000000000ccb4806d65000000000000000000000000000000000000000000000000000000cc34806c65000000000000000000000000000000000000000000000000000003ffc363ff9a800000000000000000000000000000000000000000000000000000ccb49f929a800000000000000000000000000000000000000000000000000000fff7e37fff800000000000000000000000000000000000000000000000000003003800000000000000000000000000000000000000000000000000000000000303386302788
  | 1, 10 => 0x3f9c007f700000000000000000000000000000000000000000000000000000ccb49c6d65700000000000000000000000000000000000000000000000000000003f9c0067700000000000000000000000000000000000000000000000000003ffff03fffe000000000000000000000000000000000000000000000000000003ff3fe000000000000000000000000000000000000000000000000000000000000c00000c000000000000000000000000000000000000000000000000000000030f38e08c61000000000000000000000000000000000000000000000000000000000003129af
  | 1, 11 => 0xfc07c0f80f00000000000000000000000000000000000000000000000000003ffc71fff86700000000000000000000000000000000000000000000000000000f0c0007180000000000000000000000000000000000000000000000000000003cfbcfc0000000000000000000000000000000000000000000000000000000003ffc863ff98800000000000000000000000000000000000000000000000000003f00003f00000000000000000000000000000000000000000000000000000000033037f121af00000000000000000000000000000000000000000000000000003fcbf9ffd7f7
  | 1, 12 => 0x3ffc363ff9a800000000000000000000000000000000000000000000000000003fffffced65000000000000000000000000000000000000000000000000000003fffffc6d65000000000000000000000000000000000000000000000000000003fffffc6d00000000000000000000000000000000000000000000000000000000ffc37f7f9af00000000000000000000000000000000000000000000000000000ccb49ffd7f700000000000000000000000000000000000000000000000000003fc8003fd00000000000000000000000000000000000000000000000000000000ccb41c6d647
  | 1, 13 => 0x30038038078000000000000000000000000000000000000000000000000000003ffffff129af000000000000000000000000000000000000000000000000000030f38638e788000000000000000000000000000000000000000000000000000030f38ff8e79f00000000000000000000000000000000000000000000000000003ffcb03ff9a000000000000000000000000000000000000000000000000000003303b000000000000000000000000000000000000000000000000000000000003ffc063ff808000000000000000000000000000000000000000000000000000000000038e798
  | 1, 14 => 0x3fffffc0f81f00000000000000000000000000000000000000000000000000003fffffff07e000000000000000000000000000000000000000000000000000000cfc4fc6f85f0000000000000000000000000000000000000000000000000000033437c10827000000000000000000000000000000000000000000000000000030f38e30e79800000000000000000000000000000000000000000000000000003fffffc6d657000000000000000000000000000000000000000000000000000000fc0fffffff00000000000000000000000000000000000000000000000000003cfb8e3ef798
  | 1, 15 => 0x3fffffc6c650000000000000000000000000000000000000000000000000000000ffcfc0fe5f000000000000000000000000000000000000000000000000000030ff8ff8ff9f000000000000000000000000000000000000000000000000000000f00e00e018000000000000000000000000000000000000000000000000000000000030218800000000000000000000000000000000000000000000000000003f03f007006000000000000000000000000000000000000000000000000000000f0c71ffffff00000000000000000000000000000000000000000000000000003fff8e000000
  | 2, 0 => 0x3334b600000000000000000000000000000000000000000000000000000000003f0cf1cf186700000000000000000000000000000000000000000000000000003ffffffef7df00000000000000000000000000000000000000000000000000003fffffc6fe5f00000000000000000000000000000000000000000000000000003fffffc6064000000000000000000000000000000000000000000000000000000fcf79c7de7700000000000000000000000000000000000000000000000000000c0841c610470000000000000000000000000000000000000000000000000000303086000000
  | 2, 1 => 0x3ffffff7ffff00000000000000000000000000000000000000000000000000003fffffc8c61000000000000000000000000000000000000000000000000000000003c8000650000000000000000000000000000000000000000000000000000033f7be39efb800000000000000000000000000000000000000000000000000003ffffffff80000000000000000000000000000000000000000000000000000003ffc000000000000000000000000000000000000000000000000000000000000000000392fff00000000000000000000000000000000000000000000000000000000003fd7f7
  | 2, 2 => 0x3929a800000000000000000000000000000000000000000000000000003fc3f83fc7f000000000000000000000000000000000000000000000000000003fffffc0000000000000000000000000000000000000000000000000000000000000003f07e0000000000000000000000000000000000000000000000000000000000039efbf00000000000000000000000000000000000000000000000000003f03703f07e000000000000000000000000000000000000000000000000000003fffffc7186700000000000000000000000000000000000000000000000000003ff3fe3ee7d8
  | 2, 3 => 0x30f38e00c00000000000000000000000000000000000000000000000000000003fcbf80ed65000000000000000000000000000000000000000000000000000003f37f7c0000000000000000000000000000000000000000000000000000000003fffffc0065700000000000000000000000000000000000000000000000000003fffffc8000000000000000000000000000000000000000000000000000000000ccb49c6d00700000000000000000000000000000000000000000000000000003ccbc800000000000000000000000000000000000000000000000000000000000ccb49ffffff
  | 2, 4 => 0x3407f129af00000000000000000000000000000000000000000000000000003fffffc6d61000000000000000000000000000000000000000000000000000003ffff000000000000000000000000000000000000000000000000000000000003f03f03f07e0000000000000000000000000000000000000000000000000000030f38e38278800000000000000000000000000000000000000000000000000000cc349c6c65700000000000000000000000000000000000000000000000000003ccbc9ced65700000000000000000000000000000000000000000000000000000c03403607c0
  | 2, 5 => 0x33f437f9e9af00000000000000000000000000000000000000000000000000003f37f7c6064700000000000000000000000000000000000000000000000000003f37f03f2fe000000000000000000000000000000000000000000000000000003ffc0600000000000000000000000000000000000000000000000000000000003fffffffd7f7000000000000000000000000000000000000000000000000000003fc3fc0000000000000000000000000000000000000000000000000000000003fcbf000000000000000000000000000000000000000000000000000000000000003f7c007ef
  | 2, 6 => 0x3fffffc0d01000000000000000000000000000000000000000000000000000003ffcb600000000000000000000000000000000000000000000000000000000003ffffffffe5700000000000000000000000000000000000000000000000000003fffffc0d01700000000000000000000000000000000000000000000000000000000003f39ef00000000000000000000000000000000000000000000000000003334b63929a800000000000000000000000000000000000000000000000000000304303929a800000000000000000000000000000000000000000000000000000ccb4006d640
  | 2, 7 => 0x3f03f0000000000000000000000000000000000000000000000000000000000030f38e00e018000000000000000000000000000000000000000000000000000003fc3ff1f9bf0000000000000000000000000000000000000000000000000000003407c0280f000000000000000000000000000000000000000000000000000000c80800d010000000000000000000000000000000000000000000000000000000fc0fc000000000000000000000000000000000000000000000000000000000033437f129af00000000000000000000000000000000000000000000000000000f3c77c71867
  | 2, 8 => 0x30c38808c61000000000000000000000000000000000000000000000000000003fffc83ffe5000000000000000000000000000000000000000000000000000003cc8000ed00000000000000000000000000000000000000000000000000000003334b7f929af00000000000000000000000000000000000000000000000000000cc8003fffff000000000000000000000000000000000000000000000000000030ff8e38ff980000000000000000000000000000000000000000000000000000033407f1298f00000000000000000000000000000000000000000000000000003fffffc0f800
  | 2, 9 => 0x3ccbc80ed65000000000000000000000000000000000000000000000000000003ffc703ff86000000000000000000000000000000000000000000000000000003ffc0e3ff8180000000000000000000000000000000000000000000000000000000000382188000000000000000000000000000000000000000000000000000000037fc007ff000000000000000000000000000000000000000000000000000000000038078000000000000000000000000000000000000000000000000000003fffffc6064700000000000000000000000000000000000000000000000000003cfbce3ef7d8
  | 2, 10 => 0x3fffffc0280f00000000000000000000000000000000000000000000000000003fff7fc6d657000000000000000000000000000000000000000000000000000033f3be39e7b800000000000000000000000000000000000000000000000000003f0ff1c7186700000000000000000000000000000000000000000000000000003cc8000ed000000000000000000000000000000000000000000000000000000030fb8e38f79800000000000000000000000000000000000000000000000000003fffffc7006000000000000000000000000000000000000000000000000000003f07f03f0fe0
  | 2, 11 => 0x303006382188000000000000000000000000000000000000000000000000000003fc3fc0f81f00000000000000000000000000000000000000000000000000003334b7c0000000000000000000000000000000000000000000000000000000000fcb79f7d7f700000000000000000000000000000000000000000000000000000cc80006d00000000000000000000000000000000000000000000000000000003fffffcefe5f000000000000000000000000000000000000000000000000000030ff8fc0f81f000000000000000000000000000000000000000000000000000030f38e39efb8
  | 2, 12 => 0x33f7be00000000000000000000000000000000000000000000000000000000003fffffc0e01800000000000000000000000000000000000000000000000000003fffffc6d007000000000000000000000000000000000000000000000000000030f3ce38e7d8000000000000000000000000000000000000000000000000000003043001082000000000000000000000000000000000000000000000000000000f3777c6064000000000000000000000000000000000000000000000000000003fffffc1082000000000000000000000000000000000000000000000000000003fff8e3ffe10
  | 2, 13 => 0x3fffffc1082700000000000000000000000000000000000000000000000000003fffffc6104700000000000000000000000000000000000000000000000000003ffc803ff80000000000000000000000000000000000000000000000000000003ccbc9fed7d7000000000000000000000000000000000000000000000000000000f00e38e798000000000000000000000000000000000000000000000000000000000000f81f0000000000000000000000000000000000000000000000000000033437c00000000000000000000000000000000000000000000000000000000000000fc0001f
  | 2, 14 => 0x3f03f03f07e000000000000000000000000000000000000000000000000000000f3c77c7386f00000000000000000000000000000000000000000000000000003ffbffc6d6570000000000000000000000000000000000000000000000000000000001f129af00000000000000000000000000000000000000000000000000003cf3ce06064000000000000000000000000000000000000000000000000000000fcc0007d80000000000000000000000000000000000000000000000000000003fffffc0001f000000000000000000000000000000000000000000000000000030f38838e790
  | 2, 15 => 0x3337b7f92faf00000000000000000000000000000000000000000000000000000f3777f72fef000000000000000000000000000000000000000000000000000003f73ff1efbf00000000000000000000000000000000000000000000000000003fffffced00000000000000000000000000000000000000000000000000000003f03f03f01a000000000000000000000000000000000000000000000000000003f03f000060000000000000000000000000000000000000000000000000000003fffffced65700000000000000000000000000000000000000000000000000003ffff9c6d657
  | 3, 0 => 0xc01c0180700000000000000000000000000000000000000000000000000003334363929a8000000000000000000000000000000000000000000000000000030f00000c0000000000000000000000000000000000000000000000000000000333400392800000000000000000000000000000000000000000000000000000000c30838e79800000000000000000000000000000000000000000000000000003fcbf006d00000000000000000000000000000000000000000000000000000003ffc003ff80000000000000000000000000000000000000000000000000000003fffffc01807
  | 3, 1 => 0xfc83037d1a0000000000000000000000000000000000000000000000000000000f40fc0e81f00000000000000000000000000000000000000000000000000000000000007ff00000000000000000000000000000000000000000000000000003cffcfcefe5f00000000000000000000000000000000000000000000000000003ffff006d64000000000000000000000000000000000000000000000000000000000003ffff800000000000000000000000000000000000000000000000000000000003fff98000000000000000000000000000000000000000000000000000030ff8fc00000
  | 3, 2 => 0xfc0fc0f81f00000000000000000000000000000000000000000000000000000000003ff9af00000000000000000000000000000000000000000000000000003cfbce00000000000000000000000000000000000000000000000000000000000f0871c7106700000000000000000000000000000000000000000000000000000334363129a8000000000000000000000000000000000000000000000000000030c38800000000000000000000000000000000000000000000000000000000003f03f03f07e000000000000000000000000000000000000000000000000000003fffffc00650
  | 3, 3 => 0x3fffffce0640000000000000000000000000000000000000000000000000000030f30838e61000000000000000000000000000000000000000000000000000000ccb49c0c61700000000000000000000000000000000000000000000000000000000000ed65000000000000000000000000000000000000000000000000000003337fe392ff800000000000000000000000000000000000000000000000000003f37f63f2fe800000000000000000000000000000000000000000000000000003300b03901a000000000000000000000000000000000000000000000000000003ffc01fff807
  | 3, 4 => 0x30fc0038f80000000000000000000000000000000000000000000000000000003fffffc7f87f00000000000000000000000000000000000000000000000000000ffc7fc7f87f00000000000000000000000000000000000000000000000000000ccb4806d65000000000000000000000000000000000000000000000000000000000003129a800000000000000000000000000000000000000000000000000003f33f63f27e8000000000000000000000000000000000000000000000000000003343600000000000000000000000000000000000000000000000000000000003ffc083ff810
  | 3, 5 => 0x3c03c03f07e000000000000000000000000000000000000000000000000000003fffffc00600000000000000000000000000000000000000000000000000000030f00600000000000000000000000000000000000000000000000000000000003ffffe3ffff800000000000000000000000000000000000000000000000000000000b60001a800000000000000000000000000000000000000000000000000003ffcb63ff80000000000000000000000000000000000000000000000000000000ccb49f7ffff00000000000000000000000000000000000000000000000000000ccbc9c6d657
  | 3, 6 => 0x3fcbf83fd7f000000000000000000000000000000000000000000000000000003fff803fff8000000000000000000000000000000000000000000000000000003f03803f0780000000000000000000000000000000000000000000000000000000000037ffff000000000000000000000000000000000000000000000000000030008008000000000000000000000000000000000000000000000000000000003ffffff929a800000000000000000000000000000000000000000000000000003ffc003ff98000000000000000000000000000000000000000000000000000000000003fe7f8
  | 3, 7 => 0x3ffc37fff80000000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000000c809c0d01700000000000000000000000000000000000000000000000000000ccb49c0c610000000000000000000000000000000000000000000000000000033f7bff129af00000000000000000000000000000000000000000000000000003ffffff9efbf0000000000000000000000000000000000000000000000000000033437f1280000000000000000000000000000000000000000000000000000003fff8e38e798
  | 3, 8 => 0x33f7bff8e79800000000000000000000000000000000000000000000000000003fcbf03fd7e000000000000000000000000000000000000000000000000000003fff083ffe1000000000000000000000000000000000000000000000000000003fffbfffffbf00000000000000000000000000000000000000000000000000003fff8e3ff80000000000000000000000000000000000000000000000000000000f3c77f739ef000000000000000000000000000000000000000000000000000030308638218800000000000000000000000000000000000000000000000000000c0840061040
  | 3, 9 => 0x3ffffff1280000000000000000000000000000000000000000000000000000003fffffffffe000000000000000000000000000000000000000000000000000003f37f7f129af0000000000000000000000000000000000000000000000000000000071c000670000000000000000000000000000000000000000000000000000000037c001af00000000000000000000000000000000000000000000000000000003f00007e000000000000000000000000000000000000000000000000000003ffffff8e00000000000000000000000000000000000000000000000000000003f03f1ff07e7
  | 3, 10 => 0x6d65700000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000003ffffff0218800000000000000000000000000000000000000000000000000000fff7ff129af00000000000000000000000000000000000000000000000000003cfb49fef65700000000000000000000000000000000000000000000000000003fcbf9ff07e000000000000000000000000000000000000000000000000000000cff4fc6fe5f00000000000000000000000000000000000000000000000000000f0070070060
  | 3, 11 => 0x30f38e30218800000000000000000000000000000000000000000000000000003ff3fe38e79800000000000000000000000000000000000000000000000000003f37f7ff07e000000000000000000000000000000000000000000000000000003ffffff8078000000000000000000000000000000000000000000000000000003ffffffff9af00000000000000000000000000000000000000000000000000003ff3f03fe7e000000000000000000000000000000000000000000000000000003ff7ffffefff0000000000000000000000000000000000000000000000000000030431c10827
  | 3, 12 => 0x3f03f03f000000000000000000000000000000000000000000000000000000000000003ff800000000000000000000000000000000000000000000000000000030f38e3807800000000000000000000000000000000000000000000000000000033437f101a000000000000000000000000000000000000000000000000000003fff49fff80000000000000000000000000000000000000000000000000000003ffc37f129af00000000000000000000000000000000000000000000000000003fffffffe7f800000000000000000000000000000000000000000000000000003cf3ce3ee7d8
  | 3, 13 => 0x33f78e39ef98000000000000000000000000000000000000000000000000000000030000060000000000000000000000000000000000000000000000000000003fffcfffffdf00000000000000000000000000000000000000000000000000003fff7fffffff000000000000000000000000000000000000000000000000000000000030018000000000000000000000000000000000000000000000000000003ffbfffff7ff00000000000000000000000000000000000000000000000000003f03403f064000000000000000000000000000000000000000000000000000003ffff03ff800
  | 3, 14 => 0x3fff49c6d657000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff49f7fe57
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x177dfff37bff00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000002dde011ffc040000000000000000000000000000000000000000000000000000055d5bd37aff00000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000001721f4b303e2
  | 0, 1 => 0x177dfff37bff00000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000000001fec003fb0000000000000000000000000000000000000000000000000000127caf60791d00000000000000000000000000000000000000000000000000002882000c840000000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000002d83509f86e2
  | 0, 2 => 0x1721f4b303e20000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000003ffff5bffd040000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000003fa3f4bf87e20000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003fa3f4bf87e2000000000000000000000000000000000000000000000000000028d30a5ce699
  | 0, 3 => 0x3af3ae7ce79900000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003fa3f4bf87e20000000000000000000000000000000000000000000000000000177dfff37bff0000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003af3ae7ce799
  | 0, 4 => 0x2882001ffeff0000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000000000001ffeff00000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003aa2a42c850000000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003aa3a43c878000000000000000000000000000000000000000000000000000002ddf5bdffeff
  | 0, 5 => 0x177c0133780400000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffe013ffc040000000000000000000000000000000000000000000000000000005c0b40781d0000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003ffea53ffd0400000000000000000000000000000000000000000000000000002ddf5bdffeff0000000000000000000000000000000000000000000000000000177dffe00100
  | 0, 6 => 0x3fffffffffff00000000000000000000000000000000000000000000000000001721f4a0010000000000000000000000000000000000000000000000000000002882000c84000000000000000000000000000000000000000000000000000000177d5bf37aff0000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003af3ae7ce799
  | 0, 7 => 0x1220a420010000000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000005c0b40781d00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002ddf5bd37aff00000000000000000000000000000000000000000000000000003ff3feffe7fb0000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000002ddf5bdf86e2
  | 0, 8 => 0x177dfff37bff00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003af3ae60010000000000000000000000000000000000000000000000000000003fffaf7fff9d00000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000002ddea51ffd04000000000000000000000000000000000000000000000000000028d30a5ce699
  | 0, 9 => 0x2d8e518f9c6600000000000000000000000000000000000000000000000000001221fee003fb0000000000000000000000000000000000000000000000000000177daf737b9d00000000000000000000000000000000000000000000000000002dde011ffc0400000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000002ddf5bdffc0400000000000000000000000000000000000000000000000000003ffffff37bff
  | 0, 10 => 0x3fa3f4bf87e200000000000000000000000000000000000000000000000000003fffaf7fff9d00000000000000000000000000000000000000000000000000003af2003ce40000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001271ae60010000000000000000000000000000000000000000000000000000002882000c840000000000000000000000000000000000000000000000000000003fff5bfffeff00000000000000000000000000000000000000000000000000003ff3feffe7fb
  | 0, 11 => 0x3ffe013ffc040000000000000000000000000000000000000000000000000000050c51831866000000000000000000000000000000000000000000000000000000015ac002fb00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000002ddf5bc0000000000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003fa20a7f8419
  | 0, 12 => 0x3af3ae7ce7990000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000003ffe013ffc04
  | 0, 13 => 0x3ffe013ffc040000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003fa3f4bf87e20000000000000000000000000000000000000000000000000000005c0b40781d00000000000000000000000000000000000000000000000000003ffff5bfffe600000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003af3ae7ce799
  | 0, 14 => 0x1771fef363fb00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001271ae7063990000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003fffaf7fff9d0000000000000000000000000000000000000000000000000000172cf5a319660000000000000000000000000000000000000000000000000000177dfff37bff
  | 0, 15 => 0x3fffffe0010000000000000000000000000000000000000000000000000000003ffffffce79900000000000000000000000000000000000000000000000000003fffaf7fff9d00000000000000000000000000000000000000000000000000000001fec003fb00000000000000000000000000000000000000000000000000003fffaf7fff9d00000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000002882000c840000000000000000000000000000000000000000000000000000003ffea53ffd04
  | 1, 0 => 0x3af3ae7ce79900000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000002882000c840000000000000000000000000000000000000000000000000000003af3ae63196600000000000000000000000000000000000000000000000000003fa3f4a001000000000000000000000000000000000000000000000000000000177df5b37be6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fa3f4bf87e2
  | 1, 1 => 0x1271ae70639900000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003aa3a43c878000000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001271ae70639900000000000000000000000000000000000000000000000000003af3ae6ce51900000000000000000000000000000000000000000000000000003fa3f4bf87e2
  | 1, 2 => 0x5c0b40781d00000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000000001fec003fb0000000000000000000000000000000000000000000000000000177dfff3790400000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003ff3feffe7fb00000000000000000000000000000000000000000000000000003ffffffce799
  | 1, 3 => 0x2ddf5bdffeff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fa3f4bf87e20000000000000000000000000000000000000000000000000000177dfff37bff0000000000000000000000000000000000000000000000000000177c0133780400000000000000000000000000000000000000000000000000003af3ae7ce799
  | 1, 4 => 0x3fffffffffff0000000000000000000000000000000000000000000000000000177c01337804000000000000000000000000000000000000000000000000000005505ac3607b00000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003af3ae60010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffaf7fff9d00000000000000000000000000000000000000000000000000003fffffffffff
  | 1, 5 => 0x3ffffff37bff00000000000000000000000000000000000000000000000000001221fee003fb00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fa3f4bf87e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002d8e518f9c660000000000000000000000000000000000000000000000000000005c0b40781d
  | 1, 6 => 0x3fffffffffff0000000000000000000000000000000000000000000000000000005c0b40781d0000000000000000000000000000000000000000000000000000177dffec850000000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003ffe012002fb
  | 1, 7 => 0x3aafa53c9f8400000000000000000000000000000000000000000000000000003ffffffffd0400000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003fffaf7ffd0400000000000000000000000000000000000000000000000000003fa3f4bf87e20000000000000000000000000000000000000000000000000000127caf60791d00000000000000000000000000000000000000000000000000003ffff5bfffe60000000000000000000000000000000000000000000000000000177dfff37bff
  | 1, 8 => 0x177dffe0010000000000000000000000000000000000000000000000000000002dde011ffc0400000000000000000000000000000000000000000000000000003ffff5bfffe600000000000000000000000000000000000000000000000000003fa2003f84000000000000000000000000000000000000000000000000000000055d5bd37aff00000000000000000000000000000000000000000000000000001220a420010000000000000000000000000000000000000000000000000000003ffe013ffc040000000000000000000000000000000000000000000000000000177dfff37bff
  | 1, 9 => 0x3ffffffce79900000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000002dd35adfe6fb00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002ddf5bc0000000000000000000000000000000000000000000000000000000003aa2a42c850000000000000000000000000000000000000000000000000000003aa3a420010000000000000000000000000000000000000000000000000000003af3ae7ce799
  | 1, 10 => 0x1fec003fb00000000000000000000000000000000000000000000000000002ddf5bdffeff000000000000000000000000000000000000000000000000000000005080006200000000000000000000000000000000000000000000000000003ffff5bfffe600000000000000000000000000000000000000000000000000003ff3fee0010000000000000000000000000000000000000000000000000000002dde011ffc0400000000000000000000000000000000000000000000000000003af3ae6c85000000000000000000000000000000000000000000000000000000000000137aff
  | 1, 11 => 0x5c0b40781d00000000000000000000000000000000000000000000000000003ffe51bffc660000000000000000000000000000000000000000000000000000050c0103180400000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003ffea53ffd0400000000000000000000000000000000000000000000000000003fa2003f84000000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003fffffffffff
  | 1, 12 => 0x3ffea53ffd0400000000000000000000000000000000000000000000000000003fffffec850000000000000000000000000000000000000000000000000000003fffffec850000000000000000000000000000000000000000000000000000003ffffffffd0400000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000002ddf5bdffeff
  | 1, 13 => 0x3af3ae7ce79900000000000000000000000000000000000000000000000000003ffffff37bff00000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffea53ffd0400000000000000000000000000000000000000000000000000003fa3f4a0010000000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000000000001ce699
  | 1, 14 => 0x3fffffe0791d00000000000000000000000000000000000000000000000000003fffffff87e20000000000000000000000000000000000000000000000000000005c0b40781d0000000000000000000000000000000000000000000000000000177dffe3196600000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000005c0b5ffeff00000000000000000000000000000000000000000000000000003fffaf7fff9d
  | 1, 15 => 0x3fffffffe7fb0000000000000000000000000000000000000000000000000000005c0b40781d00000000000000000000000000000000000000000000000000003affaf7cff9d000000000000000000000000000000000000000000000000000000500a406019000000000000000000000000000000000000000000000000000000000010629900000000000000000000000000000000000000000000000000003fa3f4a301620000000000000000000000000000000000000000000000000000050c519ffeff00000000000000000000000000000000000000000000000000003fffaf600100
  | 2, 0 => 0x1220a42001000000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffff87e200000000000000000000000000000000000000000000000000002ddf5bdffeff0000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000001220a4200100
  | 2, 1 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffffec8500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003ffffffffd0400000000000000000000000000000000000000000000000000003ffe0120000000000000000000000000000000000000000000000000000000000000000002fb00000000000000000000000000000000000000000000000000000000001ffeff
  | 2, 2 => 0x3ff3feffe7fb00000000000000000000000000000000000000000000000000003ffffff0639900000000000000000000000000000000000000000000000000000000001f86e200000000000000000000000000000000000000000000000000000000001ffeff00000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fffffe3196600000000000000000000000000000000000000000000000000003ff3feffe7fb
  | 2, 3 => 0x3af3ae7ce50000000000000000000000000000000000000000000000000000003fa3f4ac850000000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003fffffe003fb00000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000002ddf5bdffeff000000000000000000000000000000000000000000000000000028820000000000000000000000000000000000000000000000000000000000002ddf5bdffeff
  | 2, 4 => 0x5c0b537aff00000000000000000000000000000000000000000000000000003fffffffff9d00000000000000000000000000000000000000000000000000003ffff5a0010000000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000003fa3f4bf87e2
  | 2, 5 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ffff5bfffe600000000000000000000000000000000000000000000000000003fffaf60010000000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000177dffe0010000000000000000000000000000000000000000000000000000003ffff5a0010000000000000000000000000000000000000000000000000000000001fec003fb
  | 2, 6 => 0x3fffffe0010000000000000000000000000000000000000000000000000000003ffea520010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffe0791d000000000000000000000000000000000000000000000000000000000003186600000000000000000000000000000000000000000000000000001220a4200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ddf519ffee6
  | 2, 7 => 0x3fa3f4b303e200000000000000000000000000000000000000000000000000003af3ae6061190000000000000000000000000000000000000000000000000000177dfff37bff0000000000000000000000000000000000000000000000000000005c0b40781d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c0b4000000000000000000000000000000000000000000000000000000000177dfff37bff0000000000000000000000000000000000000000000000000000177dffe31966
  | 2, 8 => 0x2882000c840000000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000002882000c84000000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000002dde011ffeff00000000000000000000000000000000000000000000000000003affaf7cff9d0000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000003fffffe07904
  | 2, 9 => 0x2882000c840000000000000000000000000000000000000000000000000000003ffe51bffc6600000000000000000000000000000000000000000000000000003ffe0b7ffc1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fec003fb00000000000000000000000000000000000000000000000000000000001c868000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003af3ae7ce799
  | 2, 10 => 0x3fffffe0791d00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ff3feffe7fb00000000000000000000000000000000000000000000000000003faff5a3196600000000000000000000000000000000000000000000000000002dde011ffc0400000000000000000000000000000000000000000000000000003af3ae7ce79900000000000000000000000000000000000000000000000000003fffffe3016200000000000000000000000000000000000000000000000000003fa3f4bf87e2
  | 2, 11 => 0x3af3ae7ce7990000000000000000000000000000000000000000000000000000177dffe0791d0000000000000000000000000000000000000000000000000000177dffe0010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000002ddf0b5ffe9d00000000000000000000000000000000000000000000000000003fffffecfd1d00000000000000000000000000000000000000000000000000003affaf60791d00000000000000000000000000000000000000000000000000003af3ae7ce799
  | 2, 12 => 0x3af3ae60010000000000000000000000000000000000000000000000000000003fffffe0611900000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003af3ae7ce799000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffff87e200000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003fffaf7fff9d
  | 2, 13 => 0x3fffffe3196600000000000000000000000000000000000000000000000000003fffffe3196600000000000000000000000000000000000000000000000000003ffe013ffc0400000000000000000000000000000000000000000000000000003fffffffffff000000000000000000000000000000000000000000000000000000500a5ce699000000000000000000000000000000000000000000000000000000000000781d0000000000000000000000000000000000000000000000000000177dfff303e2000000000000000000000000000000000000000000000000000000000a400019
  | 2, 14 => 0x3fa3f4bf87e20000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000055d5bd37aff00000000000000000000000000000000000000000000000000003ff3feff87e200000000000000000000000000000000000000000000000000002dde011ffc0400000000000000000000000000000000000000000000000000003fffffe0011900000000000000000000000000000000000000000000000000003af3ae7ce799
  | 2, 15 => 0x3fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffec850000000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000003fa3f4bc878000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff
  | 3, 0 => 0xc0100180400000000000000000000000000000000000000000000000000001220a420010000000000000000000000000000000000000000000000000000003af2003ce4000000000000000000000000000000000000000000000000000000122000200000000000000000000000000000000000000000000000000000000028d30a5ce69900000000000000000000000000000000000000000000000000003ffff5bffd0400000000000000000000000000000000000000000000000000003fff51bffee600000000000000000000000000000000000000000000000000003fffffe01904
  | 3, 1 => 0x3ffff5bfffe60000000000000000000000000000000000000000000000000000005c0b40781d00000000000000000000000000000000000000000000000000000000000002fb000000000000000000000000000000000000000000000000000028de0b4cfc1d00000000000000000000000000000000000000000000000000003ffff5bfffe600000000000000000000000000000000000000000000000000000000000c840000000000000000000000000000000000000000000000000000000000001ffe9d00000000000000000000000000000000000000000000000000003affaf600100
  | 3, 2 => 0x5c0b40781d00000000000000000000000000000000000000000000000000000000001ffeff00000000000000000000000000000000000000000000000000003af3ae6001000000000000000000000000000000000000000000000000000000050c5183186600000000000000000000000000000000000000000000000000001220a420010000000000000000000000000000000000000000000000000000003af3ae60010000000000000000000000000000000000000000000000000000003ff3feffe7fb00000000000000000000000000000000000000000000000000003fffffe00100
  | 3, 3 => 0x3fffffec850000000000000000000000000000000000000000000000000000003af30a7ce69900000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000000000000c840000000000000000000000000000000000000000000000000000001220a420010000000000000000000000000000000000000000000000000000003fa3f4bf87e200000000000000000000000000000000000000000000000000001220a420010000000000000000000000000000000000000000000000000000003fff5bfffeff
  | 3, 4 => 0x3afe013cfc0400000000000000000000000000000000000000000000000000003fffffe3797f0000000000000000000000000000000000000000000000000000055c5bc3787f00000000000000000000000000000000000000000000000000002882000c8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff3feffe7fb00000000000000000000000000000000000000000000000000001220a420010000000000000000000000000000000000000000000000000000003ffe013ffc04
  | 3, 5 => 0x2882001f86e200000000000000000000000000000000000000000000000000003ffffffc878000000000000000000000000000000000000000000000000000003af3ae60010000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000000000a400010000000000000000000000000000000000000000000000000000003ffea53ffd0400000000000000000000000000000000000000000000000000002ddf5bdffeff00000000000000000000000000000000000000000000000000002ddf5bdffeff
  | 3, 6 => 0x3fa3f4bf87e200000000000000000000000000000000000000000000000000003fffa53fff8400000000000000000000000000000000000000000000000000003fa3a43f878000000000000000000000000000000000000000000000000000000000001ffeff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffe0010000000000000000000000000000000000000000000000000000003fffa53fff8400000000000000000000000000000000000000000000000000000000001fe6fb
  | 3, 7 => 0x3ffffffffd0400000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000005c0b40781d00000000000000000000000000000000000000000000000000002ddf5bdce69900000000000000000000000000000000000000000000000000003ffffff37bff00000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000177dfff3790400000000000000000000000000000000000000000000000000003fffaf7ce799
  | 3, 8 => 0x3ffffffce79900000000000000000000000000000000000000000000000000003ffff5bfffe600000000000000000000000000000000000000000000000000003fff0b7ffe9d00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffaf7ffd040000000000000000000000000000000000000000000000000000177dfff37bff00000000000000000000000000000000000000000000000000001220a42001000000000000000000000000000000000000000000000000000000000000000000
  | 3, 9 => 0x3ffffff3790400000000000000000000000000000000000000000000000000003fffffffffe600000000000000000000000000000000000000000000000000003ffffff37bff000000000000000000000000000000000000000000000000000000005080006200000000000000000000000000000000000000000000000000000001fec003fb00000000000000000000000000000000000000000000000000000001f48003e200000000000000000000000000000000000000000000000000003ffffffce50000000000000000000000000000000000000000000000000000003fffffffffff
  | 3, 10 => 0x1ffeff00000000000000000000000000000000000000000000000000000001fec0010000000000000000000000000000000000000000000000000000003ffffff0639900000000000000000000000000000000000000000000000000003ffffff37bff00000000000000000000000000000000000000000000000000003fff5bfffeff00000000000000000000000000000000000000000000000000003fffffff87e200000000000000000000000000000000000000000000000000002ddf5bdffeff0000000000000000000000000000000000000000000000000000050050830062
  | 3, 11 => 0x3af3ae70639900000000000000000000000000000000000000000000000000003ff3fefce79900000000000000000000000000000000000000000000000000003fffffff87e200000000000000000000000000000000000000000000000000003ffffffc878000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003ff3f4bfe7e200000000000000000000000000000000000000000000000000003fffffffffff0000000000000000000000000000000000000000000000000000050c51831866
  | 3, 12 => 0x3fa3f4bf850000000000000000000000000000000000000000000000000000000000001ffc0400000000000000000000000000000000000000000000000000003af3ae7c87800000000000000000000000000000000000000000000000000000177dfff303e200000000000000000000000000000000000000000000000000003fff5bfffc0400000000000000000000000000000000000000000000000000003ffffff37bff00000000000000000000000000000000000000000000000000003fffffffe7fb00000000000000000000000000000000000000000000000000003ff3feffe7fb
  | 3, 13 => 0x3fffaf7fff9d00000000000000000000000000000000000000000000000000002883001c868000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000001221a430038000000000000000000000000000000000000000000000000000003fffffffffff00000000000000000000000000000000000000000000000000003fa350bf86e200000000000000000000000000000000000000000000000000003ffff5bffd04
  | 3, 14 => 0x3fff5bfffeff000000000000000000000000000000000000000000000000000000510a50629900000000000000000000000000000000000000000000000000003fff5bfffeff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 499 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 499 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 499 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 499 then wireAt i else 0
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
  | 6 => 170
  | 7 => 105
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x4bfbcd8a4b8302974b225d2b4aa4fd7149ee7a494817ca0d46f8474e46c1b2c845701e2243b89a5d424e8253408a0596405b72513f313b653da13db43d7b1e3a3d4cb9023d3209773c3ea6853c394efb3b305b4839b36bea371fff31344e166f2ea773e12da362162bf0eb49293a4a2326290669223769d320f0ba561fbbaa661e8569621e377bea1dd2e05f1db48e521b30be7f19b9c868178028051658ec56155c3de514c746c714498cb911418fe4110c69a7105e17d50fc2d5190d7be6840ce919930c5be1980c39e7af0c12d1f9088b9c37075016a5073fa10a06a5dad80644bf3306259b0005ecc2ee05eb7938046755160330b3530306fda901766d81
  | 6, 1 => 0xad209d4facd99b96ab94a992ab16eba0a85bc329a62bfff7a54335f0a39ac362a190249aa1745b989c9ea1b1998f8026979421729311a7b3903715b2902d5b0c8f1d7bc08ecc3bc28e6a85208e2278f18a7a9a9d8990c85b88d6051284689b4d83c714aa828431898038e4a07dd684707d35861679a8eca578b944807854385f7603a2dd744fee3073fbe2cc736c3eab6ff442ca6fa458616e4243826e37ac586c375dea6a498d1169904ec9684ea6b86817ae0e66c490a26624a08366030d44650679ec64f83f6461c4a062600d32ae5ef5b1065e199a5c5d3edab75c173fbb5a2cc3f4571cea8355e27372527c9356509b8e21506d52fe4ccd68b54c3713e3
  | 6, 2 => 0xffe602bdfd774b2ef943fd5ff80adb2cf56a71faf36d449cf1d10e6fef6b2279ee12c54de73de06ae6527f1ce59a4bdce4db98e8e458c67ce41fa419e1989ce6de3480bcdcc9e4eed78489b0d39be04fd11892cecfd29977cf2c69f5cf171212ce3e72c4cc7cf22ecb7a0fdfc8b74ff0c4374b3abdbc8780bd15572dbcd4bababc2067d6bb969c62b9653685b95247afb574c2ceb25bf2acb0cbf90fb03b1c5faf81c9c5ae7d00e3
  | 7, 0 => 0x6f1f7e7a6986998d6724e6de639e21dd603fd0126001d5a75eec2d245e4f53365e4e7aea5ab5abb15a24f22f59bf3e1358871ddb55e7a0d652e2f8d7526f455b50d632f74e31041e4d8180284cfebf194c6505a34b8b4c2a4b5b950a4b550f71479295b946d957714433319842d860fb4125de8a40fd5c89400015073f1911403c05e1c63bbd9fd83b9517d9375c328c3578c84e2cbbaac62870b3da2563fe192521fe0625029ba32358f6eb21da3c201e08fcca1dbf2e791c91f0b51c1d526b19570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a90f52f7e70c0c577e0ae68dfb07f8bba505a02dba03490f6b0346c6ec0122554d
  | 7, 1 => 0xfba0a51cf9554771f29bf981f05ab396eee8ad45edbd194fea15c0d4e8f3ed30e3412cc1de7c5035ddc8da88db4ac3add71460e3d2b37aa2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14b6e02c80b0316723afe37ca7a86c13e6a6ea9da8a5937c4ea5312b42a3bebdf8a0e18795a07a6a939dd97e9594ffe11f91869cbe911bcb6185cf5b4385a3bc0f7dc3c7c377d5519e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001
  | 6, 1 => 0x10000000000001000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001
  | 6, 2 => 0x1000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000
  | 6, 3 => 0x10000000000000000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000
  | 6, 4 => 0x10000000000000000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000
  | 6, 5 => 0x1000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000010000000000000
  | 7, 0 => 0x10000000000001000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000001
  | 7, 1 => 0x10000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000001
  | 7, 2 => 0x1000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001
  | 7, 3 => 0x100000000000010000000000000000000000000000000000000010000000000001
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_352 : ∀ i, 352 ≤ i → i < 362 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 352 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 362 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352)))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1049 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1049 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 577 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 577 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 37 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 37 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (16755827684705601664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75808__k10_aux

theorem PEqualNP.Outside.V_meta_75808__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827684705601664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827684705601664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75808__k10_aux.upper, PEqualNP.Outside.V_meta_75808__k10_aux.lower⟩
