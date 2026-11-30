import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75850__k10_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe888e888e888e888e888e888e888e888e888e888e888e888e888e888e888e888
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888e8a8e888e8a8e888e8a8e888e8a8e888
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8a8a8a8a88888e8e8a8a8a8a88888e8e8a8a8a8a88888e8e8a8a8a8a88888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8a8e8a8e888e888e8a8e8a8e888e888e8a8e8a8e888e888e8a8e8a8e888e888
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8e8e8a8e8a8e888e8e8e8a8e8a8e888e8e8e8a8e8a8e888e8e8e8a8e8a8e888
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [3, 3, 7, 13, 7, 14, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [6618746850563]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x77b9f7fe
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12, 17, 17, 18, 20, 22, 22, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [3, 3, 7, 13, 21, 7, 14, 11, 13, 11, 14, 13, 14, 19, 21, 19, 21, 23, 30, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [28695147187459, 5618187701773, 27582717100821, 30880899597070, 30898415010574, 6619016336643]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf1c009c8
  | 5, 0 => 0xfbf04f5dea902df292b4184b723d966c599be9b234c45f9314e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffcccc00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f00000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | 0, 1 => 0xffffff000000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000003333333300000000000000000000000000000000000000000000000000000000f000f000000000000000000000000000000000000000000000000000000000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc351056510b56350a5659105631085735105635145
  | 6, 0, 0 => 0x635105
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
  | 0, 0 => 0x1ffe6620000000000000000000000000000000000000000000000000000000001ffe000000000000000000000000000000000000000000000000000000000000187187c0000000000000000000000000000000000000000000000000000000001e79e620000000000000000000000000000000000000000000000000000000001f81f8000000000000000000000000000000000000000000000000000000000018718000000000000000000000000000000000000000000000000000000000000668662000000000000000000000000000000000000000000000000000000000018619d
  | 0, 1 => 0x1ffff80000000000000000000000000000000000000000000000000000000000007e07f000000000000000000000000000000000000000000000000000000000199799d0000000000000000000000000000000000000000000000000000000001801800000000000000000000000000000000000000000000000000000000000078e783
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fff6f70000000000000000000000000000000000000000000000000000000001ffe0100000000000000000000000000000000000000000000000000000000001d75d7c00000000000000000000000000000000000000000000000000000000014414400000000000000000000000000000000000000000000000000000000001fc1fc80000000000000000000000000000000000000000000000000000000001d75d5800000000000000000000000000000000000000000000000000000000016eb6e70000000000000000000000000000000000000000000000000000000000bbebbf
  | 0, 1 => 0x1ffffd8000000000000000000000000000000000000000000000000000000000003e03700000000000000000000000000000000000000000000000000000000009149180000000000000000000000000000000000000000000000000000000001d41d48000000000000000000000000000000000000000000000000000000000028a283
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
  | 4, 0 => 0x8a047872
  | 5, 0 => 0xe0fa09f4b41bdfa3338dc3b71f16380d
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
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 54), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 54), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 6, 17, 17, 18, 20, 22, 22, 33, 33, 34, 36, 38, 38, 49, 49, 50, 50, 52, 52]
def r2sG : List Nat := [3, 3, 7, 21, 37, 7, 19, 21, 19, 21, 23, 54, 35, 37, 35, 37, 39, 54, 51, 53, 51, 54, 53, 54]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [53971435001091]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa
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
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38e3c0000000000000000000000000000000000000000000000000000000000334d2200000000000000000000000000000000000000000000000000000000000c30dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8100000000000000000000000000000000000000000000000000000000000fe0fc80000000000000000000000000000000000000000000000000000000000ebaebc0000000000000000000000000000000000000000000000000000000000b75d6700000000000000000000000000000000000000000000000000000000005df7ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (5, 7), (5, 13), (5, 21), (5, 37), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 2, 5, 5, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12, 17, 17, 18, 20, 22, 22, 22, 25, 25, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 38, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 52, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [3, 3, 7, 13, 21, 37, 7, 14, 11, 13, 11, 14, 13, 14, 19, 21, 19, 21, 23, 30, 54, 27, 29, 27, 30, 29, 30, 35, 37, 35, 37, 39, 46, 54, 43, 45, 43, 46, 45, 46, 51, 53, 51, 54, 53, 54, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [41876017452342, 64017495100675, 5755628815141, 5592688493333, 42027228988197, 5755896139277, 66220763448118, 24447038587662, 42039225156406, 5755626655245, 24447040160566, 24435042943765, 5755897259285, 5755628819749, 48555580330765, 5661139534629, 27583289632003, 6619553207555]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 23
  | 5 => 174
  | 6 => 598
  | 7 => 394
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc88d24f31d2272e1f75ab3dcd23f4da5639c31a42cb8e2943dd472929cfeab7a254ba368ff83e45edc82445eb26d8f4b2fbd9e4a633f2e40835204312532a62fec73d5273d2bc523d46ae312a3f13b0ef5f19a0d6c1b3b07e4ddbb
  | 5, 0 => 0x3671f01e36608d36355d1cd4354922fb34b5f1c13420ed103378e17931124e6930c608c02e8b1ac72d71776d2cb1695c2ca5b4fd2c79a9c22c6f9e462bb5ac472b2db6bd286e7d71284468bc27ea39ed2769226a27215bbb262e6ec725f5c56324f78b78248ce78722a8cc722250dfd41e299f821a077bf219f67f98198a13bc18d0541618bfb067159f70551584172414d9d24214c1b8cb1444a23713f8cb9413b89ff9137dcdf210ec63b210cbcbb10e551c960e3162790ca3b5de0bc9be3a0ba73bef0b8384bf099e6fd4098ec2dd061c15c1057798b803f1e7d903b16bd50292d83a01be5b6801ba3c95015041f40102f5e50097dd9100775bb90054ed20
  | 5, 1 => 0x9a9b60a396c8e0f8965fe41d943dd47291c655dd90d8a69d90a3f5728fc0c4308cee421d8b905fab881d8a71871d2eb8810a9a317cfebfce7ae3434d796f328878f95c1f787236f3781aaa3d73e7f50873cd00aa73a20c006f5d10156b1a6d816b006ef06aa815b867811580674fc9e76665c40f655a8c7563fdae8162d27305614f854a60f754c960a5ff5f5e9adde959df37c55856fbb75762b991541f25c85390033251a6a3564f8037a04cfe2b4f4cbccb9b4b894da6490f5ab7488ae74946b3d9ac4620119a45cce36344bbf5e540726122401abdfb3fb0e2863f4191693f2e76493ea503d63c629f853c537e7c39f94a7737b9bc983780fed3377c4b01
  | 5, 2 => 0xfc4e4c73f71c1030f6aaa796f5d743a1ec99e2cfe9622b1ae6d9769be22a7efbe0a520e0dff69398df5d9adedef7e31bde56981fdd1a5b1cd7c182b5d214e2d1ced0cbd9ceab1076ccf85c3acba49ca0cb1dfd0dc8373744c4b596dac2073186bf90bd4dbc9a4d45b99aefc4b52467a7b434601db3b9928db1de40ecb16d020cb15e1182b0feb3c3adad0850ab748586ab23472da6643a7aa62193dba5e14c89a5639c31a22b36a9a08e7f379c0c59cc9bbdc10e9ac9f35e
  | 6, 0 => 0x10e4350d108dfb001088a6a4101ba3370f39231c0f156b9a0efc98350eccb7400ec214200ea563de0e5c2def0e4fbc570db35a570d8f57470c95bc360c76b2fc0c6533990c1948dd0baf1bc30b8dbacc0b8a1e830ae213d90a3edfed099bd7f7097f42550961a6f20953cdac090a790208d38c9608c0717608497536082a1dbb07bf15ee07ae22d6074d754407183318070b6e2706e4120e06df922f06a5db4f06920b5d066d3a66063a013b0630c5f605f49ab205eca6a30567fa510524aa2c051cab0704f262f50451bde503f54c9103eb2e1503e84179036926eb034befb902d338cd027b432e023e594801b7dd26016a112500b05d430084b00c007d1f41
  | 6, 1 => 0x20e5fe261fbf3ceb1fbb18e01ec054711e740a581e674cef1df000af1de8e6291db008ce1d8297301d5f696b1d21fe5f1ceeaed11c8893a41c4a55d91c08b2661bd7fe101bce87a81ba8fd461b8989a61af080381ae508631acdc3aa19f58fc019bf75cb19276f52190d0e0418e2799218a1f77718917f94181f27cb18055b8e180559ee17b9144517930225176c3e871765f31f170095b516e53d6716df3153169c33e61690267c167b58e816541029164ec6c815f66fb2153cb616151b48d314eb442114a3220b149a449b146dd67813e889c513a474e1138f3c1d1344de6f131b153c12ffce6912f316f412a155e41182c6e9116bace11110845210fafe6d
  | 6, 2 => 0x35389f97350fd96034bb215934b9efcf3456a4b433f5467333bf6f82332ff082329818b0327f779e3237d4a2322b6ea532008a2931ce515f3187e139315a664f3022a2f93007fae52f364e4c2f1f133d2eec87a22ee7d15c2e717f782e43076c2e346ced2e2d1f6d2dc3a2552d82ca302d7eac952d6ecb4f2d5debb72d514a8c2d47d4242c5e54df2c32b8762bb5ac472b4cdf8429b30458298caa2529767d2f2972f74d29676491292d1308282d84df2791efa1276fbc2e26b4e9aa265444dd262e6ec72608ac4426057a58254f9c3424afc7832426964e2426833b241a1c8a23ed20eb23a8da9422cb4d0d22abcb4421f40ce021d6d2582142aef3212acd6b
  | 6, 3 => 0x4ab453ea4a9c955e4a993d914a41fc2149b025ac49a5c57f494735504926b510490f5ab747c5a96347a969a647224d9e46706d70466a84624661afdc460a95cc45f82c9945d63c98455a399645542bf244753e7a44606dc343cfd02243a5743a43a3a2394343aa7c43012db5421efd3341aca56a41814761417ae7e740726122404969473ffd045e3ff33be73fc2fda43fa021c53ec0ecb33eb076c03e6100763e12c7723dc213db3d79f0353cafee803c94dd643ae2a9193adaf9513abe3cd43ab7b46f3a728eb63a34dc653a0064ae39df606639a6d15b394fcac6394c3f4b3899aedb388da0e237be753f36e641553672ba24361820e735fdbf9935823129
  | 6, 4 => 0x6163f70960c1662e60c081b7606dc522605adc255ffff2a65ff1df4a5f3c4a0f5f16df6a5e71f8f65e3446a55dccb1805d915def5d82e8b85d8023c65d6f91905cedb5f35c7a379c5bfa05395bef18b95bbb23a85b4dc5895b33ec8a5a85e4375a6aa1ca5a22bfbc598e58135952bf5d5901f2e358c20497589b9a1a57adeed456d8587356882d2e56803d4a563267f6562b742b557784d654f6b5bf54b147db542533df541f25c8538b28a752fc13d8518ce16f514d96cf50f2e4264ff05f954fad0b724f48b4be4f19e04a4eef42b84ee18fa94ecd1a174e7421054d8edfa44d400b3e4d28a2c64d089c294d0203e74cee62974ce69ba94c3100eb4b0cf105
  | 6, 5 => 0x7cbb40697c5260b47c46650c7a32935a7a2b0c1c7a1a3cad7976ef16796c4bf678f9f42d78c8b0537891b1e47873463278249e1f773f037d772d50a876c496da76ad33d2764d3db576409e7375f2a478758c4baf74e4160d744dab457442e07872eb043271fe05ed71a8d4f070ed466970dba5827086eda06fc7ff896fb38f086f45fdfc6efc35346ee8d5556e5862ef6df427586df384186d65fc736d5d4dc16d19a2926c55d0e46c1448fb6b648ab76b2ac9b66921b280691fb97a689eda766837455167ed7c896700302366e4cb6d661766a56606f8156515d9bc64d018f3641272976343bb84632c349262b9dcc96280cd086242053b6218be6a61b265a1
  | 6, 6 => 0x97ef9c3997680ef196ffc54d96b5f5cb95a58287952e26659522500394aff83a942d0a4992f9ae429237841891a4149d917887cd9129b391911e36ef900f773b8f4be6f88e8f081c8da568f38d7584e38c720e858c36af918c0b847c8bece6c98b992cb38b96f96f8b7904328b047cde8ae435ad8a7a9db88a58178c8a0a5427892039e7891e422e88fcfe55883d2e4d87b9eaef8685307186106b0f8577d885849fcae6847c3e6b83e1371582f9f12e82892dfe8277192481cda28c81466bbc81414c058103242c80f382ad80c8241d80ab324480861d00805cec777ff693ae7ef500eb7eed42a27ee2a92a7da27d9b7d73adbe7d4b8dba7d4994b47cc86c17
  | 6, 7 => 0xb44ffd55b4081b57b3af8b3eb3667e10b2f42647b2a179deb1a4c6bfb084d519affe63c8afedb434af328422aeb1faadae7a07f8ae77e55fad2c0b55ac9a31b2ac637b96ac3c988dab6b67d5aabd1be4aa4ba25ea9f5de47a940276aa8fc3611a889de48a76b4f4da7454648a683c8d2a62193dba5c4ec06a4aa9c84a2dee76ea2b12677a296fa28a26ace1ca204a732a1d5ecdba0fdb8f1a08b6128a011c84c9facc0799f6861d19f67cab99f6427a59f2750fc9ef472189ee05c8e9ea8900c9ea165819e8c2bf29e6e1c509e31fd9a9c6f54319b52b2589a9b60a39a48c22a9a482b1f9a3da7c69a3a46499a00616199795ef099428cac99179fc898b5e8a7
  | 6, 8 => 0xea6aa6c1e7d82b47e6bd54c5e5125ac8e271cd96e0b0c46fe00a1c14df8e4de3df316b82def7e31bded73cb3dea4ce9edd8521ffdd580b4fdc530cc6da383ba1d872ee43d8078597d76f0307d675b0bcd59f3171d4d98ad4d43a869fd214e2d1d0a03cd3d000bef7cf6ae6fbcdedf35acb1a9116cb17fcf8caf6f347cae5ce5acad7f953c8897092c80f6476c6da70acc576664ec504fdb4c47e1d1bc406c3f6c3ac2ab9c3a85e1ec3248b03c29d9c4ec2073186c1438dfbc0c020cbc0aefa8cc060a091c03ca2c3bf625b31bf5b7fb1be811ee8bcf80b4bbcecec10bc9d720ebb5cd4dfba0abab5b8bd25c9b853a286b8110a2fb6187b80b4f26a23b45973bd
  | 6, 9 => 0xff7df0b5ff2ee50efe6faf54fdaefc54fd6000eefc02cecffad3ffe0f9e348d9f794c018f6b5bc52f64e272df6045e65f5719cb0f4fbad49f2ab5983f27c0015f26422c5f0ffaaaeeeb6c0aeebed4b1aebd12c0feb813c55
  | 7, 0 => 0x196939d2196926bf194d07b4193f069f18daafeb18bc18ae18b98c20184d71d417c2485d16ed244d169ad4dc159b56a614445611141f8fdd140ddc3213ec0a3313b478a2134220d912cc21d112a155e411c9fc591157a490107ac06410739a89106602d20ff3ab090eec34c30ecd7e060eccb7400e62c7b30de1f81f0db6ae630d7a66490d7862cc0d359d660d31a8270b486ca20b19a1d30b198ec00ae213d90a5133e10a4a180909dedc1809d69a710801277907852a5a07540f0806e4120e06c8af810626d8910544cdf605152b6504b0d4b1046cf47e0460bdd00451cc9a02fbbdeb02f5fddb02cb099501dd076b01c0cf2f0185e19d00f26ece002f4827
  | 7, 1 => 0x3ba453603a9cdd1a3a2919be3a0064ae3913ae5c386dc6753849566837f14df1376a4f6936f7f7a03661bf2535ef337535db2393356e0b5e34bd92e33387c5c43357dd27325683a6321de2bd315f0dca31438387313507a630a9414830a331313092a0e22ff00c9c2fd35fd92f900e732cfda1512ceb381e2c9d909e2b5379482ad2a9b42a53615b292e66d928f2496d28a5bcb4273fec7027018cbd26f479f926c74c0626b6092924f1d90e22d42c9422ce1c66225227cd21f40ce0218c77bb216845b42142aef3213fea0120bd10b42039fdd71d26fbc01c1160c61c02e4e51b6633391ae554351a28899f19e4b47719c2d80519b15e681983ef5b19728323
  | 7, 2 => 0x61e08fb760c081b7608a602b606aaea56013f4555fecffb25ed2ab605dd532095db7a25f5bffbf115b1760205a0f56b15901f2e357c4634856713ef9560409b255a96084555e780a54bb116254b147db545c920b52b2351451f33a3851646639509f8ca34fb0e21d4f85907a4f1c75a54cae6cf64ca3de694c8d80f44c1b292b4b36c4a0492e513d48a30f48485c142b47c093684788a667477294e646f3f1d646e757da46cd9c5045db640945d1eda14514c0b444efaef6448b58424488eff643cfd0224343aa7c4328304542a809fe419260b73ff9d5ab3fe172993fd89f2f3e9aa6353e51fe3b3ddfa6723d084ce73cc117773ca49d893c5cd0913bcc4b8e
  | 7, 3 => 0x895dd9a18856a0978704d3d1868acfaf861a5c8185b3ccb1857f377784fccbd184d2c17584135e9583b31a7d824f20f68130b34b80cebde180b185228077f7197f2d59fd7ec979357c3a52057ac3e1087a9238007a6d1da77a5ac633794886ac78e4f5a278ba6f2e77e48d2577cbd182776f5179773a3b4c770282c076abcfae764d3db575f2a47874e4160d748bed82744dab45742cc55d71e3fb2171a8d4f0717e297e70f150466fb38f086ee55b736d7b8cdc6d5d4dc16bbf6b7e6afb3f0269999003690b0d3968f8c50e68866d45686021f667e36ec2679e3ab8679b211f6722ad0067103ec5664a2e4d65f604fd644d152063dabd5763d8096f62a89ff7
  | 7, 4 => 0xb65b2236b5e0fc76b1d8d9dfb19e29acb0b62913b0b06ff8af99e6ccaf359018ae3841bcadf473f8ab7128a0aa6baa8ba99d0106a9536d8da8fc3611a889de48a888922ba837e8f9a77db8c7a64e8b36a6183f77a5ef21d7a4b3dbc4a4aa9c84a4a77657a3ac4ce7a1eb84609f57d0349ce2885c9b4c7f429ae5ef729a7f96a99a31aaa699d4553f9839f57d97e41072967edfc8956af0e495546bd094ea215094acc9529477c9879437159c941af691935864a69353153f93494f8992a935379244de839242763790dec3a2906c6bd98f8b65ae8f0950aa8ed4acb68e96f8e18cbedd858cac4f718c6c5e0d8c0b847c8b9a7c8c8b992cb38b3625d88ac1d328
  | 7, 5 => 0xedacebacece046c1ec58a0dbebed4b1aeab44034ea5d0618e9e3dfc4e6a7cccfe643761be604fcffe5f93c5de4386609e2760958e1f09bdde1edd638e0aae709e00a1c14df97c44bdf8e4de3df1b03fddec06ac0dea4ce9edd5c7139dd44ebefdc851221db2c04c2db27b5cbda067d68d9b635edd43a869fd2c7c583d175aa0ed111535ad0bc3a17cdef810bcd7d2942cd52d7cdcd143d69cb78c448cad7f953ca65a18ac98e47ffc8357a45c82a4e78c5e292b9c5ca4838c58557c3c5825014c3254894c11b76cfc09a3c09c060a091bf75efa6bf0397ddbebd2cbbbe769f18be620e8cbb214498baf4e799ba47a138ba2b822db99fd817b7794bf6b749d50a
  | 7, 6 => 0xff123350fee14d72febb539efa359d84f92dd199f61649e1f542c7dcf46969daf3c7c120ef2e9b0f
  | 8, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab158ad0fb03b1c5fa42346309437159c8f8b65ae8302b3d677cbd18269904ec962a89ff744efaef6448b58423ef2c9303e51fe3b3ddfa6723d084ce73ba4536029b5cb38242a74e0196926bf0b486ca2
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcfcfcfc00fc00000000000000000000000000000000000000000000000000fcf0cc00fcf0cc00000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000f0f0f0f0fff0fff
  | 0, 1 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000f0f0f0a0f0f0f000000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000ffffff00f0f0f000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000e888e888e888e888000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 0, 2 => 0x5555555555555555000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000ffffff00ffffff000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000f0f0f0f0c000c000000000000000000000000000000000000000000000000000000f000f00ff00ff
  | 0, 3 => 0xcccccc00cccccc00000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000e8e8e8e8e8e8e8e80000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000fff0fff0ff00ff00
  | 0, 4 => 0xfff0fff0fff0fff0000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000ffffffaaff00ff000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 0, 5 => 0xc3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000ffffff00ffaaff00000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000f000f000f000f000
  | 0, 6 => 0xeeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffffffcc00cc000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000000000f0000000f00000000000000000000000000000000000000000000000000f0f0fff0f0f0fff000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000f0f0f0f000000000
  | 0, 7 => 0xf0a0f0a0f0a0f0a000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000ffffffffffaaff00000000000000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000fffff0f0ff00f000000000000000000000000000000000000000000000000000fffff000fffff0000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0
  | 0, 8 => 0x3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000fffaff00fffaff00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa00000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000ffffcc00ffffcc00
  | 0, 9 => 0xf0f0f0f0f0a0f0a000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000fcfcfc00fcfcfc00000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000ffffffffff0fff0f000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000ffffff33ff00ff00
  | 0, 10 => 0xffeeff00ffeeff00000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff5500ffff5500000000000000000000000000000000000000000000000000ffffff0fffffff0f0000000000000000000000000000000000000000000000005757575757575757000000000000000000000000000000000000000000000000ffffffffff88ff88000000000000000000000000000000000000000000000000ffffff88ffffff88
  | 0, 11 => 0x1f1f1f1f1f1f1f1f0000000000000000000000000000000000000000000000000000000033ff33ff000000000000000000000000000000000000000000000000fffff000faaaf000000000000000000000000000000000000000000000000000000f00ff000f00ff000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5
  | 0, 12 => 0xfc00fc00fc00fc00000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000e0e0e0e000000000
  | 0, 13 => 0xe000e000e000e0000000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000ffff8888ffff8888
  | 0, 14 => 0xfa00fa00fa00fa0000000000000000000000000000000000000000000000000066666666666666660000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ffffaaaaff00aa00
  | 0, 15 => 0xaaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ee00ee00ee00ee00
  | 1, 0 => 0xff00ff00f000f0000000000000000000000000000000000000000000000000ffff000fffff000f000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaaaaaa00000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000aa00aa00aa00aa00
  | 1, 1 => 0xc0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000f500f500f500f500000000000000000000000000000000000000000000000000ffffffffaaaa8888000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000f0f08080f0f08080000000000000000000000000000000000000000000000000f0f0c000f0f0c000
  | 1, 2 => 0xfaaafaaafaaafaaa000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000fafafa00fafafa000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ff00fff0ff00fff0000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 3 => 0xffffff00ff00ff00000000000000000000000000000000000000000000000000ff0cff0cff0cff0c000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000ffffaa00ffffaa000000000000000000000000000000000000000000000000000000000000f000f0000000000000000000000000000000000000000000000000ffffffff8080808000000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000f0000000f00000
  | 1, 4 => 0xcc88cc88cc88cc88000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffcc88ffffcc88000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000f0f0a000f0f0a000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ff00ff0fff00ff0f
  | 1, 5 => 0xf000f000f000f00000000000000000000000000000000000000000000000000ffaaffaaff88ff88000000000000000000000000000000000000000000000000abababababababab0000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000ffff0c0cffff0c0c0000000000000000000000000000000000000000000000000000ffff0000aaaa000000000000000000000000000000000000000000000000ffffffffaaaaaaaa
  | 1, 6 => 0xeeee0000eeee000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000faf0aa00faf0aa00000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a80000000000000000000000000000000000000000000000000055005500550055
  | 1, 7 => 0x8f8f8f8f8f8f8f8f00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000f800f800f800f800000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000f5f50000f5f50000000000000000000000000000000000000000000000000000ff03ff03ff03ff03
  | 1, 8 => 0x303030303030303000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000ffff3300ffff3300000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000ffff0a0affff0a0a
  | 1, 9 => 0x7070707070707070000000000000000000000000000000000000000000000000ff11ff11ff11ff11000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffff000033330000000000000000000000000000000000000000000000000000ff0aff0aff0aff0a
  | 1, 10 => 0x707070707070707000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000ffff0000ffff5555000000000000000000000000000000000000000000000000ff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc0000000000000000000000000000000000000000000000000000fff00000fff0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 1, 11 => 0x55ff000055ff00000000000000000000000000000000000000000000000000fa00fa00fa00fa0000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000000000007777777700000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000000000000000000000000000000000f8f88888f8f8888800000000000000000000000000000000000000000000000000000000fffff0f0000000000000000000000000000000000000000000000000ffffffff00000f0f
  | 1, 12 => 0xccccccccc8c8c8c8000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000ff00f000ff00f0000000000000000000000000000000000000000000000000000077007700770077000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ff80ff80ff80ff80
  | 1, 13 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000f080f080f080f080000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ffff0f00ffff0f00
  | 1, 14 => 0x3300330033003300000000000000000000000000000000000000000000000000fc00fc00fc00fc000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000f8f8f8f800000000
  | 1, 15 => 0xe0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000f300f300f300f3000000000000000000000000000000000000000000000000001111111111111111000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030000000000000000000000000000000000000000000000000ffffffffffccffcc
  | 2, 0 => 0xf0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000fffffffffafafafa0000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ffffffff33333333
  | 2, 1 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000ffffffff5555555500000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0
  | 2, 2 => 0xfcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000eecceecceecceecc00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 2, 3 => 0xaaa0aaa0aaa0aaa00000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5828320840280c041740c00c041740784c2c1540780c041440784c101240880c04014018080210407838040140680c04014060140401405828120840380c04014030140401402008020040180802004
  | 4, 0, 1 => 0x58283c1d40280c021c40c00c021c40784c361440280c040140d014040140c00c04014
  | 5, 0, 0 => 0x5014060200a8800401168b14162b1000438a1315080040151484c40020ba894422001005416221400828a0b02014040150c010400200a84c4e0501005426201300802a13100440401512828040112282c46220404941e04100082ea0f108803e015
  | 5, 0, 1 => 0x1b080040116a82c461b0a0d541e131000828a0f100080234507880040119a82c26230404941623110582aa0f1900c04015020800a0200a83c262018805446300180438a0f01004482d50508c601b0a28800a03010054160a118bc02a0f1700c04015
  | 5, 0, 2 => 0xc088500200a82c26230b055416230180828a0b018fc0401509880021c1628144402008f941e200180802a3d098800401507868400200a8e84002008f14263b1000802a0f1d080021c50981404010aa82c1423010e541e131c00802a0f098806e125
  | 5, 0, 3 => 0x2888044900a9201420008714160a118508ea46110a0040151b04c40010e282c46450404941e441000802a1310014041750784c860200a900302001005416041f80802a0f0980438245051080a0200a82c14230410541e40100082ea0f0208004015
  | 5, 0, 4 => 0x2594c400200a82c14230d9494a2501000802a0b0993c0401505828460809288c980501005480200280802a0f1d0080224507828403100a82c06020093941e4d1000802a05110a0040151d080040116282c464c0d851496131000802a0b0508094015
  | 5, 0, 5 => 0x2c84c400200a82c1419100dd446050180802a0b0506c283e50582846022c283cae2001005416560180802a0b0508c2c155078887e0200a8d8260200891430230180802a0f2a80c0401507940400200a83ca8200105d41e13100082ea0b0507810125
  | 5, 0, 6 => 0x508cc2160aa82846083004941e131005802a0f1000c021c505828501b0a28c044280105d44605110082ea2505080041750582846122fa8942620010054262001004bca0b2e88004015148e840020ba83c4002009714b6230280802a5a1180c04015
  | 5, 0, 7 => 0x11814440200a83c26200b87141e040100448a000c00c0401432998500200a83c0602008914ca221400802a0f03080040150788004013228800602008b14160a11858c6a0b11820243550784cc4020aa8604002008b541e200105c5aa0f02080021c5
  | 5, 0, 8 => 0x118c0040119a9b00a2201005496530100448a0b05078d6375079a8401f00a8e83020010054160a3480802a0b0988c3614507880040116a82c14230b05140005018080284b0980802245059a0460809282c14670d8514cc230280802a0b118582a355
  | 5, 0, 9 => 0x582846153aa82c14230d851426180180802a0b0508c3a1250582810121f282c1420011d141e132a86c02a0b0508c027353904c400238a83c262000871426701000802a3a100140401505828106f0928c04402009b94160a11880daa0f098082e245
  | 5, 0, 10 => 0x523a0100448a0b051e0101250784c100200a82c14280b055460221400438a0f099ac0401509834400200a82c1428040494160a0b0547ca130280c04015148e840010e283c2602008914160a3b8582aa0b0508c40765
  | 6, 0, 0 => 0x508c0a02008558fc7911808022460784c46200105d8162011004383e60784caa20010058160a11880fa016118800a220100584002008f8f87b605828c4020a8f981623100dc8a126051944602008918167a1008804016059e44002008f985220140080235605828c4770105581e0a118806e126
  | 6, 0, 1 => 0x1482840280087184030110a0040161188004011a8b181420180082e3e60588caa1b008d59040a11880040160506046200105d8262018008023e6059b0400301005826181188004016408284605010058144633880040160588c9a20010058d023100c004016059b04002400d58160a11880047f6
  | 6, 0, 2 => 0x78284002008b58160436080040160588c4088010058160a1000802876058800449008b58160a118800414605a184620010058760a11880040161188004171a9ed8143014008021564288c402201005908131188004016058e84602008918160a118806201605828ce200105d816233120c04156
  | 6, 0, 3 => 0x784c40020f805814231005c387b60988c8c20010058262310004387b6058284638010058160a100a02c016410283c20010058160a118806e12605828ac200105d8160a119ac360160508c40010e0b1816132b080040160784c400200a298162310224040160788c0401120d58160a36081001c6
  | 6, 0, 4 => 0x5a444620010058163a100a0041761b08c4002008d58160a11a40028f6058808a780100581e0a11804382460508c40020ba398160a4688004176460284620010058161336080048a6078284002009398161311880041760588004171f0d58162014008022d607a2c462001005814232308004176
  | 6, 0, 5 => 0x508c40050105d81e0a1190c040160988c40050100581495100c092016059a04620008719280a10008023e6058283c201b849816234988004016059e4402801005816232a80c040160582846020097d8160a3d08004176059404620010058262018008920160588c40020ba49816541188004176
  | 6, 0, 6 => 0x98806028010058f22318008022461b0284620008718160a1182002126051844002008f981423358c0040160782c26200087192c0a11880021c62d04c46200100581620110a0021c605080021c1f2398462201004487b605184ee20010058160a1005c383e60584c40010e0f98160a310a004156
  | 6, 0, 7 => 0x58880401120f98169c11880021c60508c400200a6d9340a118800401625828462001005816500f080040164282846200105d81423100080299605880040127261816532b0800401607828464f0100581623110fc040160588c98200087181e6611880040160508060280105d816134b88004016
  | 6, 0, 8 => 0x3c4003010054160a1190c040160588caa4c0d8058162335808023561482850020089181e1310008022c60784c40020085d8146510008023e60508c1060010058160a1195402476058293c20010058742310008027b60582846010e0918169510124023560582840020093993a0a1188004016
  | 6, 0, 9 => 0x59e446010e0918160a119ac021c64a0284028010058000f02080040150508c0401120b181623102880401605828462050805814231800c040160584cd8200105d8160a3600900246051580401121ed814231802004016058294020010058161310124021c60588050020b8d581e134f88004016
  | 6, 0, 10 => 0x518440280100581477100c004016058284616008558520a36080040160588c40020097181e1353080040160788004011f0d5816a5118800401605828466b010558160a2b0a0040160582840280b87181623100882c0160508c0417121ed9480a11881460160782c74200100581613100a0021c6
  | 6, 0, 11 => 0x509c5002009ed8161301004483e642028462001005816aa1188004016059a04602008918160a4a8814e0160588c400200aa59500a11880047160588c1002008d581613100094e016079b040220100581e2310008029260588c40450105d8161e10088040160208c403001005800290988004015
  | 6, 0, 12 => 0x1188060220105d8167710008023561188060010e0d58160a2b080040160588c9802008918160a11820021c605828462000ab181465100a0040161b028460200891816ab11880040160782c26020089192c0a11808022460588cc422010558162214008022460500802241f2398160a0105c483e6
  | 6, 0, 13 => 0x3f08c0401120d58162310004387c6098284002008b186c0b098800401605828ac0200abd81668119ac0401605828d820012298160a5708004016058284620012b581e2001124023560588c4003008718169c11808022460782840020f8058160a1188036146078e814200100584022010047c7b6
  | 6, 0, 14 => 0x584c3c20010058160a4a924022465903c262001005816792b080040160588c40020b8b58161301124022460582840010e0f98160a1188004b16078805002008d5814231001404016058104620008718160a118802c1760584c46200b0058160a3b880021c6058284002402c18000b0508c10125
  | 6, 0, 15 => 0x582850020b891816131198804156058297020010058161314008022460784c4220010058167911880041760588c400200add8162341880021c60003c26200105d41e1310008022460582846b6012d581423100c0041460588d6820010058160a0f080041760784cd8200100581613102cc04016
  | 6, 1, 0 => 0x784c40020d80581e1310008021263f08c40220100581e2310114040160988c40300105d8160a11aec040160508c4002009799042310008023561b04c14200100581420010047c2c65d04c462001005816235c88004176050805002008f18160a2a86c023e60588c40220b87181423100c06e126
  | 6, 1, 1 => 0x608284605010059382310008027b60588c4002009918166810008023e605b0046020089181623100dc2435605828460200afd8161336080040161188004011aaf98000b0508c2c1550588004171f1f18160a35af4040160588c40020a0d5816a61188004bc612a981420010058402214008027b6
  | 6, 1, 2 => 0x588c0401121f181420181e00401605884462062005816c311880021c6059304002008f98160a1186c2a1260508c40010e2f98160a11b08360160588c06020089184630110a00401625828ac02008918162303080040160582840280087192c0a10008023e60582846200a0718000f2008004015
  | 6, 1, 3 => 0x788c4002008b581e131000c04016058280401120f98160a64080040160584c46200b87190a0a3608004016058104602008919280a118800417605828461b00b1d8160a3b808022460508c60010e0918142018008026e6630284620010058142018008024e62008c40300100581ec50988004016
  | 6, 1, 4 => 0x58800401370d581620010049c356411a0462001005816203c008023560588d0602008918520a11880021c605828106f010058165611008022460508c40cb008718fc1311880040160508cc2200105d8262330880040160508d942000871816c911880021c605828aa280d8058160a1195436146
  | 6, 1, 5 => 0x582840010e1b98160a10004384e6059a046201b84981455180a0040164b0284028010058160a101e0021c60784c4002008718160a118802c01605a2c462000871814651188004176059e40401120f981668100a00401605828d602008f981623110082e2460788c402200871816230087048356
  | 6, 1, 6 => 0x788c40020b8d58160a1198804156051584030010058160a14008022460582846020a0918167911880040160003c2620010054462001808027b6058e846200105d81627330a004016058283c20010058164c100a0040160589c4428010058162326080041460519c4030010058162310008022d6
  | 6, 1, 7 => 0x11880600200a498163a4b88004016058800602008f9816671000802356148804428010058160a119882c156058284637090918160a2b0082e2460584cac0200891830231000802356059984620008718160a04008023e60508c0401122f98166a118803e0160582846cd01005816136608004016
  | 6, 1, 8 => 0x5828ce20008718142365808022460582846d0010558462011008022c6059584002008d5816232a8883601605828d628010058160a119ac041460782c4003010058160a1188004526059b04022012018160a1180802cf60582846020d85181613118082e2460784c4620008718160a6708004016
  | 6, 1, 9 => 0x7b141420010058960a11808022460508c400200b498167a100080235605828ac20008718166c10008022d60788c4402008918160a138a0041760588c400200b4581e0b020800401605828466b1b84984620110082e7b60784c4e200100584620008706a7b6058104002008f9816791400802246
  | 6, 1, 10 => 0x5828f42000871816d41188004016058285008010058160a4f00802246078284003010058160a01004dc2460582846200b8718160a01004484e60584c4620008718162001808920161008804011f2398160a698800401605828f0020089181620008707c35605828aa670d8058168b1180802246
  | 6, 1, 11 => 0x5828460200b5d8160a10008283e6058104028010058160a0c880040160588c40d601005816271180c040160582846550d85d8161311954360160582846550b0058160a1400802d560508cc2200b005800291d08004015058800628010058160a118dc1012605810400224805816132108004016
  | 6, 1, 12 => 0x5828400200b7981613100082edd6059a046200105d8160a33808022460508c400200b718160a100dc243e60008c0a220100541e1331080040163f1e4462001005816131000802db60784c46020089181420010047cbe60588db42001005814231000802d966c028462001005814236582004016
  | 6, 1, 13 => 0x1b02846200105d8160a3c020040160584cd820008718160a3608004e160782c26200105d92c0a118800417609a584620010059020f09880040160588050010e0d58160a70080040161180802241a9ed816aa11808022460584c40020b8f981e131000802156000c0442801005416231000802df6
  | 6, 1, 14 => 0x5828400200b918160a3d008022464b029c62001005816c511880048a60582846620118d8162001004f84e6058284620040498160a118082e2460584c46020089181602008907c35605828400200b898e00a11880040160003c4002008b541423100080200605828ac02008918142065808023e6
  | 6, 1, 15 => 0x59e446020b891816231005802356118806022008718160a119ac041760584c466b010058160a11881ce01605829cc28010058160a100a06e126059e4ac02008918160a4a8809217605080500200af98160a6608002e5605828021c120f981613100089217605828461b008518160a100a004146
  | 6, 2, 0 => 0x582846550d805816131182004016058283c20008718161336008022460582840ea0100581623310082a3560582846200b055816280100448356079a04620010059488b1188004016079b04002008d58161e10008023560508050cb010058160a7488004dd605ba046020089181613100a004176
  | 6, 2, 1 => 0x582840020b8f98160a3b88004176058284662010519de0f09880040160582840373c04981e13100dc040160584d9820008718160a119882a1c60582850010e0919dc0a118800401605828460276bb18167911880021c60003c26200087144002008f86a7b6058284620013ad8160a1182004176
  | 6, 2, 2 => 0x1488c4022010058160a11858022460584c400200ac184028010046a7b63f08c4002008d58160a3388004146058284602008918000b0508c36145118c04402008918160a11881eaf4605828462079bc98fc131180802246078284620788058160a64008022460508cd6f00100581e131908004016
  | 6, 2, 3 => 0x1482c7420010058160a1188184126058283c6b0100581e23028880401605828466b0b0058160a11be802f960582840280105d8167911808022460584c4620010518000f09808022450584c403f010058160a119ac040167c03c2620010058160a1012402f76058283c02008918160a1000802f66
  | 6, 2, 4 => 0x582846201b9058160a10058023e605828ee200b0058160a1185c382460582840020b9b98160a100082e4e60784d2a20010058160a101e0041760582846fb010058403011008023e605828ac010e0918160a1188002756058284620680498160a118200401605828460801049816c01188004016
  | 6, 2, 5 => 0x582846020b0558160a1180802ff6058284e28008718160a118082afe605829fa20008718160a1188024fc6
  | 7, 0, 0 => 0x2c14230106c021570002c1423100083e0170002c14e911880040170002c462011008360170002c462011008021270002c740a11880040170002c142014008021c70002c142710008023e70002c14234b880040170002c142310008028a7000284620180a0040170002c142310008030170003c160a11880021c70002c149536080040170002c46201b8080235700400160a11880021c7
  | 7, 0, 1 => 0x14231000802be60002c145610008022470002c462014008023570002c14231000a0601700000160a100a0040160003c142310008022c70003c1423100080217700000160a1188004146002a0160a118800417700408160a1188004017002a016131188004017003bc160a11880021c70002c1423100dc021c700028462001005007b70002c4620011240235700001040a1188004016
  | 7, 0, 2 => 0x2c420a11880041770002c26211188004017000a4160a100a00401700000161311880041760002c1423100082e2470002c262310008022470000014231800802246003bc16a611880040170002c146c11880041770002c266c1188004017002c8161311880040170002c260a118080224700000160a118806e1260002c142310124021c70002c640a11880021c70002c1420010047cdb7
  | 7, 0, 3 => 0x2c142310008022c70002c142310008021770002c142310008241770002c262310008360170002c262310008021270002c1423100082c017000284620010042a7b700000520a11880040160002c14231041c040170002c14231000802fe70002c142383080040170002c14231000802f470002c1423100a0021c70002c1423828800401700028466210008027b70002c14231000803047
  | 7, 0, 4 => 0x2c4662418800401700000160a10008024e600000164011880040160002c1420010042a3e700000160a101e00401600290162310088040170002c146210008023e70002c142301004483e7000001e23100880401600000162301004483560002c142310009da0170002c14231000802f970002c14623b880040170002c142310008361770002c1427100a0040170002c1423100094e017
  | 7, 0, 5 => 0x2c640a11808022470002c26231000c040170002c14232a880360170002c14231000802f270004c142310008027b70003d500a11880040170002d8a131188004017000292a23100c004017003bc160a1180802247000d8160a11880040170002c14231b80802247000c92c0a11880040170002c462011008021c70002e100a118800401700000160a118043824600000160a10008026e6
  | 7, 0, 6 => 0x3c1613050800401700000142018008023e600000141811880040160002d2a2310008023570002c1462100a0040170002c142314008022470002c260a10008023e70003c420a11880040170002c142310008024170002cd00a11880040170003c14231000946017000001e1311880040160002c1423102cc040170002c141e118800401700304162310008023570002c14230112402247
  | 7, 0, 7 => 0x2c146c1188004017002c8160a11880040170002c142310008030a700000160a2b080040160002c4e6611880040170002c149511880021c70002d380a11880040170002c4e2310088040170002c1423100082e1c70002c262310008021c70002c14231000a120170002c14201400802157000284620010047c7b7000284655100c004017000004620010046a7b600000160a3388004016
  | 7, 0, 8 => 0x160a10004383e600000142310014040160002c462011008028070002c14230100448af700000160a3d080040160002c260a100089201700000163a100a0040160002c465510008023570002c150c100a00401700000160a118800417600000161311880040160002c14231000802247000001620010047c3560002c14231b820040170042c160a118800417700000142310004387b6
  | 7, 0, 9 => 0x2c142310008028f7000010a0a1188004016003bc160a10008023e70002cf22310008022470002e1a0a1188004017000001420180a0040160002c142335880040170002c142310240040170002c14232a880021c70002c14201b808023e70002c260a100a0040170002cf20a118080224700299280a11880040170002c142310008360170002c142310008021270002c14237d08004017
  | 7, 0, 10 => 0x28462018008021770002c149511808022470002c1423100200401700000161336080040160002c462011008021570002d8a0a118800401700000162014008023560002c142331008021570002c150e11880040170002c466210088040170002c14235b080041770002c1423100082eb570002c640a10008023e70002c141e10008021270002c142711880041770002c26271188004017
  | 7, 0, 11 => 0x2c640a100a00401700000160a01004483e600440160a1188004017002981423100c0040170002c4620010042e3570002c145611808022470002c46552608004017003bc160a100a0040170002c14cc11880040170002c1420140dc040170002c150f11880040170002c14231000802d5700000160a100a0021c60002c142310009001770002c14231000802ec70002c14231000c04017
  | 7, 0, 12 => 0x5884142310008021580002c1420010047c4e70002c1423100082a1770002c262310008021570002c142310448040170002c142310008031170002c14231000438f970042c160a11880040170002c1423100042e1c70002846201bb2c040170002c14231000802e1700000462018088040160002c142331080041770002c262331080040170002c14232a808022470002c142310008021c7
  | 7, 0, 13 => 0x160a119880415600000160a140080224600000167911880040160002c14231006c0212700000000f09880040150003c162310088040170002d4c0a11880021c700000160a0f080040160002c462011008023e70002c14201b9e00401700000162310008022d60002c14231000438e570002c1423100080314700000160a118802c0160002c14232a808360170044c160a1188004017
  | 7, 0, 14 => 0x2c1423103d404177000001620010047c7c6002a0162310008023570002c14235b08004017000001423100c0041760002c4620110dc040170002c14231000802b5700028462018008022470002c260a11880041770002c1423103980401700028d823100c0040170002c1427118800401700000162310088021c60002c149510008023e70002c144211880040170002c14231000438f27
  | 7, 0, 15 => 0x2c146c11880021c70003c16131188004017002041e0a11880040170002c149510008920170002c1423100082e3e70002c145510008023e70002c1423100082edd7000001623100082e3560002c1423013b4022470002c1423010042e2470002c462001004483570002cd82310008023570002c14231000802db70002c462011008920170002c1423100080316700454160a1188004017
  | 7, 1, 0 => 0x2c142310004241c70002c14237d080021c7003bc160a1188004177003bc161311880040170002c142331080040170002c1423100dc041770002d4c0a11808022470002c2623100dc040170003c142310008027170002c420a11880021c70002c1495100a00401700000160a118802e1c60002c46200106c0235700000161311880021c60002c462001004243570002c14231000438247
  | 7, 1, 1 => 0x2c142310340040170002c146c10008028070002c142310009880170002c14231000802c770002c142310009e60170002c1423100089217700204160a11880040170002c640a11880041770002c14238b880040170002c263211880040170002c142310008021570002c1423100082a1270002c1423310802c0170002c142310308040170002c42a611880040170002c14231006c021c7
  | 7, 1, 2 => 0x2c151811880040170002c142310008024770002c14231000802fc70002c146c118080224700304162310088040170002c1420010042e3e70002c1497100a00401700000160a2b008022460002cd02310008021270029016231000802357000001e2310008023560002c640a71880040170002c142386080040170002c1423100a0041770002c1455100a0040170002c14232a88004147
  | 7, 1, 3 => 0x2c14232a988040170002c142301004488f70003c640a11880040170002c1423480080224700000160a138a0040160002d4c0a10008023e70002c14230106c022470002c1423010042424700000462011008027b60002e320a11880040170002c14cc11880021c70002c1423103d4040170002c420a11808022470002c4620010043835700000160a118082e2460000016131180802246
  | 7, 1, 4 => 0x2c145533880040170002c14230100448ec70002cd413118800401700000160a11954360160002c149511880041770002c2695118800401700000160a36080048060002c4e2310008023570002c14231000802b070002c142014008021770002c260a36080040170002c1423100dc040170002c1423100dc041270002c1423358080212700468160a118800401700000160a11880021c6
  | 7, 1, 5 => 0x2c142001004243e70002c142310005001c70002c14232a880041770002c26232a880040170002c14230100438247000001e0b09880040160002c420a10008023e700000160a100082e3e600000161310008023e60002c142001004483e70002c142310008026370002c146c10008023e70002d4c0a100a0040170002c1423100fc040170002c142711880021c70046c160a1188004017
  | 7, 1, 6 => 0x160a100a004176000001613100a00401600000167911808022460002c142331080041570002c1420140080224700000160a119ac040160002c146c100a0040170002c142331080021c70002c142310008024e700000160a4a880920160002cf20a11880040170002c14e91188004177000001613100089201600000160a1180802246003e0160a11880040170002c14200106c023e7
  | 7, 1, 7 => 0x2c142301005002470002c14231000802f770002c142310008031e700000160a11820040160002c149511880040170002c1423100082ef470002c1423100dc021270002c142014008360170002c142014008021270002c151d11880040170002c142310008021470002c1423103cc021c70002c142711808022470002c1423100042a1c70002c142310470040170002c420a100a004017
  | 7, 1, 8 => 0x2c142310004383e70002c1423010042a2470002c142310008031f70002c142331008022470002c14232a8800401700000160a10008023e60002c145611880040170002c1420010047d11700000160a3b880040160002c142001004383e7
  | 8, 0, 0 => 0x582846621000802e0b0508c400200a01c160a1388c400200b800160a11880040160582846200100438e0b0508c40020d805c160a11880040109382c420a11880040170002c1423100082ec000584c4620010058160a11880040112382c146c11880040170002c46201100802c0b53028462001005c160a1188004010bb800160a100a004016
  | 8, 0, 1 => 0x160a11954400200b800160a10008023e6058292a231000802e00058284602008918160a11880500200b82c14231000892017058c814231000802eef05828462001005c160a118806e0200b800160a11880021c6058284620010047ce000588c4002008d5816130508c400200b82c14231000802157
  | 9, 0, 0 => 0x160a1188004016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0xf3cf3e7803c00000000000000000000000000000000000000000000000000000f3030079e0c00000000000000000000000000000000000000000000000000000c30c3c6003000000000000000000000000000000000000000000000000000000ff0fc07fe3f00000000000000000000000000000000000000000000000000000c30c0061e300000000000000000000000000000000000000000000000000000030c33a19d0cc20000000000000000000000000000000000000000000000000000c30c1860c33d0000000000000000000000000000000000000000000000000003cf3c39ffcfff
  | 0, 1 => 0xfffffffe03f00000000000000000000000000000000000000000000000000000c30c0061e3000000000000000000000000000000000000000000000000000000ffcffe7e03f00000000000000000000000000000000000000000000000000000ffffc061e3000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000fff0007ffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003801c00fc
  | 0, 2 => 0xf3cf3e79f3cc200000000000000000000000000000000000000000000000000000003801c00c0000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000ffffc07ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30c3c000000000000000000000000000000000000000000000000000000000000f00381fc0ff
  | 0, 3 => 0x30c30019d0c00000000000000000000000000000000000000000000000000000fc0fc07e03f0000000000000000000000000000000000000000000000000000000003801c00fc000000000000000000000000000000000000000000000000000cf3cc5e62f33d00000000000000000000000000000000000000000000000000000003801c00c0000000000000000000000000000000000000000000000000000ffffc07fe3f00000000000000000000000000000000000000000000000000000c00c006003000000000000000000000000000000000000000000000000000000ff0ffc7e03f00
  | 0, 4 => 0xff0ffc7fe3ffc0000000000000000000000000000000000000000000000000003cf3fb9e00f00000000000000000000000000000000000000000000000000000ffffc1fe03f000000000000000000000000000000000000000000000000000003cf3c39e1cf03000000000000000000000000000000000000000000000000000fc0fc07e03f00000000000000000000000000000000000000000000000000000c3000061e0000000000000000000000000000000000000000000000000000000fff33a7ffccc2000000000000000000000000000000000000000000000000000c30c3c61e30fc
  | 0, 5 => 0xc30f987cc3c1000000000000000000000000000000000000000000000000000fffffc7fffffc00000000000000000000000000000000000000000000000000000003f80000ff00000000000000000000000000000000000000000000000000000000001fc0ff000000000000000000000000000000000000000000000000000ffffc07e0ff00000000000000000000000000000000000000000000000000000cf3cfde603300000000000000000000000000000000000000000000000000000ffffffe003000000000000000000000000000000000000000000000000000000c00c006003000
  | 0, 6 => 0x3cf3fb9fdcfff000000000000000000000000000000000000000000000000000ffffff9800c00000000000000000000000000000000000000000000000000000000fff8003fff00000000000000000000000000000000000000000000000000000003c00000fc0000000000000000000000000000000000000000000000000003cf3ff9e1cfff000000000000000000000000000000000000000000000000000fffc3c7fff0fc00000000000000000000000000000000000000000000000000030c30019d0c00000000000000000000000000000000000000000000000000000c30c3c0000000
  | 0, 7 => 0xc00c00600303c00000000000000000000000000000000000000000000000000003f03f81fc0ff000000000000000000000000000000000000000000000000000fffffffe0ff000000000000000000000000000000000000000000000000000000000001ffcfff000000000000000000000000000000000000000000000000000fffc3c7e03000000000000000000000000000000000000000000000000000000fffc007fff000000000000000000000000000000000000000000000000000000cf3cfde7ef3c1000000000000000000000000000000000000000000000000000c30c0061e303c
  | 0, 8 => 0xffffc7fe3ff3f000000000000000000000000000000000000000000000000000f3cf3e00000000000000000000000000000000000000000000000000000000003cf0001fdc000000000000000000000000000000000000000000000000000000ff3fc07feff00000000000000000000000000000000000000000000000000000c30c3c61e3000000000000000000000000000000000000000000000000000000fc0fc07e03f3c000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fff3007ffcc00
  | 0, 9 => 0xc30c3c600303c00000000000000000000000000000000000000000000000000003003c01e00fc000000000000000000000000000000000000000000000000000f3cf0079f3c00000000000000000000000000000000000000000000000000000f3c00079f0000000000000000000000000000000000000000000000000000000fffffffe1ff03000000000000000000000000000000000000000000000000000333305982cc3d0000000000000000000000000000000000000000000000000003003001800c00000000000000000000000000000000000000000000000000000ffffc5fe03f00
  | 0, 10 => 0xfcffc07fdff00000000000000000000000000000000000000000000000000000fcffc3fe1ff03000000000000000000000000000000000000000000000000000f3cf3e79f3cfe000000000000000000000000000000000000000000000000000ffff007fffc00000000000000000000000000000000000000000000000000000ffffc3fffff03000000000000000000000000000000000000000000000000000fffffffffffc3000000000000000000000000000000000000000000000000000fffffffe03f00000000000000000000000000000000000000000000000000000ffffc07ffff00
  | 0, 11 => 0xffffc7fe3ff0300000000000000000000000000000000000000000000000000000000067ff3ff000000000000000000000000000000000000000000000000000fffc00660f00000000000000000000000000000000000000000000000000000000f03f801c0ff000000000000000000000000000000000000000000000000000fff00061e0000000000000000000000000000000000000000000000000000000fffffc0000000000000000000000000000000000000000000000000000000000ffffff9800c0000000000000000000000000000000000000000000000000000030c3021810c3e
  | 0, 12 => 0xf00f007803c00000000000000000000000000000000000000000000000000000ff00007fe0000000000000000000000000000000000000000000000000000000ff0ffc00000000000000000000000000000000000000000000000000000000000003ff8000fff000000000000000000000000000000000000000000000000000fffffffffffc3000000000000000000000000000000000000000000000000000cf3cfde7ef3fd000000000000000000000000000000000000000000000000000cf3cfd80000000000000000000000000000000000000000000000000000000000000380000000
  | 0, 13 => 0x3ff3ff9ffcfff000000000000000000000000000000000000000000000000000c30c046023000000000000000000000000000000000000000000000000000000fc3fc1fe0ff3d000000000000000000000000000000000000000000000000000c30c3c61e30fc000000000000000000000000000000000000000000000000000fffffa7ffffc2000000000000000000000000000000000000000000000000000c0fc03e01f003000000000000000000000000000000000000000000000000000fff0007ffc000
  | 0, 14 => 0xcc0cc066033000000000000000000000000000000000000000000000000000003cf3fb9fdcfff000000000000000000000000000000000000000000000000000ffffc7fe3ff3f0000000000000000000000000000000000000000000000000000fc0fe07f03c2000000000000000000000000000000000000000000000000000f3cf067833c3e000000000000000000000000000000000000000000000000000fffffffe0ff3d0000000000000000000000000000000000000000000000000000c30c18600300000000000000000000000000000000000000000000000000000fff0c1fe00300
  | 0, 15 => 0xc00c0060033c000000000000000000000000000000000000000000000000000ffffff9e1cf0300000000000000000000000000000000000000000000000000030c33a19d0cc200000000000000000000000000000000000000000000000000003f00001fc0000000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000fc0fc06003000000000000000000000000000000000000000000000000000000fff3c3fffcf030000000000000000000000000000000000000000000000000003c03c01e00f00
  | 1, 0 => 0x3f03f81e00fc000000000000000000000000000000000000000000000000000fff003fffc003000000000000000000000000000000000000000000000000000ffffff8600300000000000000000000000000000000000000000000000000000ffffff860c300000000000000000000000000000000000000000000000000000cf300067ec000000000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000ffffffffe3ffc0000000000000000000000000000000000000000000000000000c00c00600300
  | 1, 1 => 0x30c3021810c0200000000000000000000000000000000000000000000000000003f03f8000000000000000000000000000000000000000000000000000000000f00f007803c00000000000000000000000000000000000000000000000000000ffffff860c000000000000000000000000000000000000000000000000000000fff000060c0000000000000000000000000000000000000000000000000000000c30c0060c300000000000000000000000000000000000000000000000000000c3000061e0000000000000000000000000000000000000000000000000000000c3000061e0000
  | 1, 2 => 0xcc3cc1e60f33d000000000000000000000000000000000000000000000000000fffc3c0000000000000000000000000000000000000000000000000000000000fccffa7fd3fc2000000000000000000000000000000000000000000000000000fff0c18000000000000000000000000000000000000000000000000000000000cf3cc067ef300000000000000000000000000000000000000000000000000000000c3c00030fc000000000000000000000000000000000000000000000000000fc0ffc7e03ffc0000000000000000000000000000000000000000000000000003cf3fb9fdcfc3
  | 1, 3 => 0xffffc07e03f00000000000000000000000000000000000000000000000000000fccfc27e13f02000000000000000000000000000000000000000000000000000ffffffe023000000000000000000000000000000000000000000000000000000fff0c07ffc30000000000000000000000000000000000000000000000000000000000001e00fc000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000067ef3fd00000000000000000000000000000000000000000000000000003000001e0000
  | 1, 4 => 0x3003001800c00000000000000000000000000000000000000000000000000000fff0c1fffc33d000000000000000000000000000000000000000000000000000fff3007ffcc00000000000000000000000000000000000000000000000000000ffffff99d0cc200000000000000000000000000000000000000000000000000030c33a1800c00000000000000000000000000000000000000000000000000000c3000061e000000000000000000000000000000000000000000000000000000030033819c0cc0000000000000000000000000000000000000000000000000000fc0fc3fe03f03
  | 1, 5 => 0x3c03c01e00f00000000000000000000000000000000000000000000000000000fc3fc1fe03f000000000000000000000000000000000000000000000000000000c30c1860c33d000000000000000000000000000000000000000000000000000cf3cc5e62f33d000000000000000000000000000000000000000000000000000fff0c07ffc300000000000000000000000000000000000000000000000000000fff3027ffcc02000000000000000000000000000000000000000000000000000000fff800033d000000000000000000000000000000000000000000000000000ffffff860c33d
  | 1, 6 => 0x3fb8000fff000000000000000000000000000000000000000000000000000f3cf3e79f3cfe000000000000000000000000000000000000000000000000000c30c3c61e30c0000000000000000000000000000000000000000000000000000cf00c067e03000000000000000000000000000000000000000000000000000003c33c19e0cf3d000000000000000000000000000000000000000000000000000fffffffffff000000000000000000000000000000000000000000000000000000c3000060c03c00000000000000000000000000000000000000000000000000003c03e01f00c2
  | 1, 7 => 0x3cf3c39e1cf0300000000000000000000000000000000000000000000000000000000061e30fc000000000000000000000000000000000000000000000000000c00c0060030000000000000000000000000000000000000000000000000000000c3000060c000000000000000000000000000000000000000000000000000000c00c3861c30fc000000000000000000000000000000000000000000000000000ffffc18000000000000000000000000000000000000000000000000000000000f3c00079f0000000000000000000000000000000000000000000000000000000fc3fc1fe0ff01
  | 1, 8 => 0xc30c1860c301000000000000000000000000000000000000000000000000000ffffff860c301000000000000000000000000000000000000000000000000000ffffc1fffff3d00000000000000000000000000000000000000000000000000030c00019d0000000000000000000000000000000000000000000000000000000fffcc07fff30000000000000000000000000000000000000000000000000000030c33a19d0cfe000000000000000000000000000000000000000000000000000ffffffe1e30fc000000000000000000000000000000000000000000000000000fff0c1fffc301
  | 1, 9 => 0xc30c3c61e30fc000000000000000000000000000000000000000000000000000ff0fc47e23f00000000000000000000000000000000000000000000000000000c30c3c01c00fc000000000000000000000000000000000000000000000000000ff3fc5fe2ff3d0000000000000000000000000000000000000000000000000003cf3fb8000000000000000000000000000000000000000000000000000000000cf3cfd8000000000000000000000000000000000000000000000000000000000fff000662c000000000000000000000000000000000000000000000000000000fc3fc1fe0ff01
  | 1, 10 => 0x3cf3c39e1cf030000000000000000000000000000000000000000000000000003cf3c01fdcf0000000000000000000000000000000000000000000000000000000f003801c003000000000000000000000000000000000000000000000000000fff0007fffcc2000000000000000000000000000000000000000000000000000fccfc27e13f0200000000000000000000000000000000000000000000000000000000079f3cfe000000000000000000000000000000000000000000000000000000ffc0003ffc0000000000000000000000000000000000000000000000000000c30f987cc3fd
  | 1, 11 => 0xf3f8003cff00000000000000000000000000000000000000000000000000003303d81ec0fd000000000000000000000000000000000000000000000000000f00f007803c000000000000000000000000000000000000000000000000000000000007ffffff00000000000000000000000000000000000000000000000000000c03a01d00c2000000000000000000000000000000000000000000000000000c3000061e00000000000000000000000000000000000000000000000000000000000007fff0fc000000000000000000000000000000000000000000000000000ffffff8000f03
  | 1, 12 => 0x30c33a01c00c0000000000000000000000000000000000000000000000000000c3000061e003c000000000000000000000000000000000000000000000000000cc0cc0660330000000000000000000000000000000000000000000000000000000f03b81dc0ff000000000000000000000000000000000000000000000000000fc0c007e0300000000000000000000000000000000000000000000000000000003f03f81fc0ff0000000000000000000000000000000000000000000000000000c00c00600300000000000000000000000000000000000000000000000000000fc0fc07e03f00
  | 1, 13 => 0xfffffffffc000000000000000000000000000000000000000000000000000000ffffff9810c020000000000000000000000000000000000000000000000000003cf3c39e1cf3f0000000000000000000000000000000000000000000000000000c30c1860c301000000000000000000000000000000000000000000000000000f3cf3e79f3cc2000000000000000000000000000000000000000000000000000c00c006003000000000000000000000000000000000000000000000000000000ffcffe7ff3fc2000000000000000000000000000000000000000000000000000fff3c07ffcf00
  | 1, 14 => 0x33005802c03d00000000000000000000000000000000000000000000000000003c03e01f00fe000000000000000000000000000000000000000000000000000f3cf3e79f3cc200000000000000000000000000000000000000000000000000030c33a19d0cc2000000000000000000000000000000000000000000000000000cf3cc5e62f33d0000000000000000000000000000000000000000000000000000c30c1860c33d00000000000000000000000000000000000000000000000000030c33a1800c00000000000000000000000000000000000000000000000000000c30c3c0000000
  | 1, 15 => 0x3cf3c39e1cf0300000000000000000000000000000000000000000000000000030c3021810c02000000000000000000000000000000000000000000000000000cc0cc06603300000000000000000000000000000000000000000000000000000c30c046023000000000000000000000000000000000000000000000000000000c30c3c61e30fc000000000000000000000000000000000000000000000000000cf3cfde7ef3fd000000000000000000000000000000000000000000000000000c30c04602303c000000000000000000000000000000000000000000000000000ffffffffd3fc2
  | 2, 0 => 0xc00c3861c30c0000000000000000000000000000000000000000000000000000cf0cfc67e33fc000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000c30c1800000000000000000000000000000000000000000000000000000000030c33a01c00c0000000000000000000000000000000000000000000000000000ffffffe7ef3fd00000000000000000000000000000000000000000000000000000000079f3cc2000000000000000000000000000000000000000000000000000ffffffe62f33d
  | 2, 1 => 0xff3ffdffefffd000000000000000000000000000000000000000000000000000fcfffbffdffff000000000000000000000000000000000000000000000000000fff0007ffc03c000000000000000000000000000000000000000000000000000f0cf3a79d3cc2000000000000000000000000000000000000000000000000000fffffff9f3cc20000000000000000000000000000000000000000000000000000003c38000f0300000000000000000000000000000000000000000000000000030033819c0cc0000000000000000000000000000000000000000000000000000fff0387ffc0c0
  | 2, 2 => 0xf30f3c79e3cfc0000000000000000000000000000000000000000000000000000c3000060c03c000000000000000000000000000000000000000000000000000fffffffffccc2000000000000000000000000000000000000000000000000000000cc5800333d000000000000000000000000000000000000000000000000000fffffffffc33d0000000000000000000000000000000000000000000000000003cc3fa1fd0fc2000000000000000000000000000000000000000000000000000003001800c03d000000000000000000000000000000000000000000000000000ffffff9fdcfff
  | 2, 3 => 0xc00c0060033c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0ff87fc3fc0000000000000000000000000000000000000000000000000000c3003861e00c0000000000000000000000000000000000000000000000000000ffffffffff0fc000000000000000000000000000000000000000000000000000fffffff9f3cfe000000000000000000000000000000000000000000000000000fffcc5ffff33d000000000000000000000000000000000000000000000000000ffcffe7ff3ffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff83fa8000000000000000000000000000000000000000000000000000ffab707fead90000000000000000000000000000000000000000000000000000ebaebd7583aa8000000000000000000000000000000000000000000000000000ffaff07febf98000000000000000000000000000000000000000000000000000ebaeb075eba98000000000000000000000000000000000000000000000000000b6db7adbd6dc70000000000000000000000000000000000000000000000000005d75cfae7d77f0000000000000000000000000000000000000000000000000001451428a7c557
  | 0, 1 => 0xffffffff83fa8000000000000000000000000000000000000000000000000000ebaebd75ebab8000000000000000000000000000000000000000000000000000ffffffff83fa8000000000000000000000000000000000000000000000000000fffff075eba98000000000000000000000000000000000000000000000000000ffffff8100020000000000000000000000000000000000000000000000000000fff0207ffc010000000000000000000000000000000000000000000000000000fc5fdafed7fcf000000000000000000000000000000000000000000000000000ebaebd75ebafc
  | 0, 2 => 0xa28a305182880000000000000000000000000000000000000000000000000000b6db7adbd6dc700000000000000000000000000000000000000000000000000049248d246927c0000000000000000000000000000000000000000000000000005d75cfae7d77f000000000000000000000000000000000000000000000000000fffff07ffff9800000000000000000000000000000000000000000000000000014514a8a54547000000000000000000000000000000000000000000000000000ebaebd51828a0000000000000000000000000000000000000000000000000000005002807c057
  | 0, 3 => 0xb6db705bd6d80000000000000000000000000000000000000000000000000000fc5fdafed7fcf000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000004924852429238000000000000000000000000000000000000000000000000000a28a3851c28c4000000000000000000000000000000000000000000000000000fffff07febf98000000000000000000000000000000000000000000000000000fc5fdafed7fcf000000000000000000000000000000000000000000000000000ffaffd7f83fa8
  | 0, 4 => 0xffaffd7febffc000000000000000000000000000000000000000000000000000ffffffff83fa8000000000000000000000000000000000000000000000000000ffffffff83fa80000000000000000000000000000000000000000000000000001451428a14503000000000000000000000000000000000000000000000000000fc0fd07e83f88000000000000000000000000000000000000000000000000000eba02075e8010000000000000000000000000000000000000000000000000000fffb7afffedd7000000000000000000000000000000000000000000000000000ebaebd75ebafc
  | 0, 5 => 0xa28a3851c28c4000000000000000000000000000000000000000000000000000fffffd7fffffc00000000000000000000000000000000000000000000000000000000f8000067000000000000000000000000000000000000000000000000000000000007c057000000000000000000000000000000000000000000000000000fffff07ffff98000000000000000000000000000000000000000000000000000ffffffff83fa8000000000000000000000000000000000000000000000000000fffffff583aa8000000000000000000000000000000000000000000000000000e80e907483a88
  | 0, 6 => 0xfffffffffffff000000000000000000000000000000000000000000000000000ffffffdb82da0000000000000000000000000000000000000000000000000000000fdf8003fef00000000000000000000000000000000000000000000000000000000d000006400000000000000000000000000000000000000000000000000014514f8a14567000000000000000000000000000000000000000000000000000fffebd7fffafc000000000000000000000000000000000000000000000000000b6db7adbd6dc7000000000000000000000000000000000000000000000000000ebaebd0100020
  | 0, 7 => 0xe92e9d74ebafc00000000000000000000000000000000000000000000000000003f02f817c077000000000000000000000000000000000000000000000000000fffffffffffb80000000000000000000000000000000000000000000000000000000000a7c557000000000000000000000000000000000000000000000000000fffebd7f83aa8000000000000000000000000000000000000000000000000000fffeb07fffa98000000000000000000000000000000000000000000000000000b6db72db96d83000000000000000000000000000000000000000000000000000ebaebd75ebafc
  | 0, 8 => 0x5d75c7ae3d73b000000000000000000000000000000000000000000000000000ffffff8100020000000000000000000000000000000000000000000000000000fff0207ffc010000000000000000000000000000000000000000000000000000fffff07ffff98000000000000000000000000000000000000000000000000000ebaebd75ebab8000000000000000000000000000000000000000000000000000fd2fdd7eebffc000000000000000000000000000000000000000000000000000ebaeb575abab8000000000000000000000000000000000000000000000000000fffb707ffed90
  | 0, 9 => 0xebaebd75ebafc00000000000000000000000000000000000000000000000000003a02d0168074000000000000000000000000000000000000000000000000000fffff07ffff98000000000000000000000000000000000000000000000000000fff0207ffc010000000000000000000000000000000000000000000000000000ffffffff97fab000000000000000000000000000000000000000000000000000b52b555aaadb0000000000000000000000000000000000000000000000000000b40b505a82d80000000000000000000000000000000000000000000000000000fffff57f83fa8
  | 0, 10 => 0xfffff07ffff98000000000000000000000000000000000000000000000000000fc5fd2fe97f8b000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffa307ffe890000000000000000000000000000000000000000000000000000fffff2fffff9b000000000000000000000000000000000000000000000000000a28a305182880000000000000000000000000000000000000000000000000000ffffffffd7fef000000000000000000000000000000000000000000000000000fffffafffffdf
  | 0, 11 => 0x1451428a14503000000000000000000000000000000000000000000000000000000000247d25f000000000000000000000000000000000000000000000000000fffeb07fffa9800000000000000000000000000000000000000000000000000000500f8014067000000000000000000000000000000000000000000000000000fff02075e8010000000000000000000000000000000000000000000000000000fffffd0100020000000000000000000000000000000000000000000000000000ffffffdbd6de700000000000000000000000000000000000000000000000000049248d246927c
  | 0, 12 => 0xfc0fd07e83f88000000000000000000000000000000000000000000000000000ffa0207fe8010000000000000000000000000000000000000000000000000000ffaffd010002000000000000000000000000000000000000000000000000000000014f8000567000000000000000000000000000000000000000000000000000b6db72db96d83000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000ffffff8100020000000000000000000000000000000000000000000000000000ebaebd0100020
  | 0, 13 => 0xe80e907483a8800000000000000000000000000000000000000000000000000017f16f8b7c57700000000000000000000000000000000000000000000000000014514a8a54547000000000000000000000000000000000000000000000000000fd7fdffefffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffafffffdf000000000000000000000000000000000000000000000000000e85e92f497a8b000000000000000000000000000000000000000000000000000fff16afffc557
  | 0, 14 => 0xfc0fd07e83f88000000000000000000000000000000000000000000000000000ebaeb575abab800000000000000000000000000000000000000000000000000049248524292380000000000000000000000000000000000000000000000000005e85e02f017080000000000000000000000000000000000000000000000000005d75c7ae3d73b000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005d75cfae01728000000000000000000000000000000000000000000000000000fff5efff81728
  | 0, 15 => 0x5d75cfae7d77f000000000000000000000000000000000000000000000000000ffffff8b14523000000000000000000000000000000000000000000000000000b6db7adbd6dc700000000000000000000000000000000000000000000000000003f020017c0100000000000000000000000000000000000000000000000000000000007efffdf000000000000000000000000000000000000000000000000000fc0fd07483a88000000000000000000000000000000000000000000000000000fff162fffc513000000000000000000000000000000000000000000000000000fc0fd07e83f88
  | 1, 0 => 0x3f02f8168074000000000000000000000000000000000000000000000000000fff022fffc013000000000000000000000000000000000000000000000000000ffffffaf01728000000000000000000000000000000000000000000000000000ffffffaf7d738000000000000000000000000000000000000000000000000000fff0207ffc010000000000000000000000000000000000000000000000000000ffffff8b54567000000000000000000000000000000000000000000000000000ffffffffebffc0000000000000000000000000000000000000000000000000005c05c02e01708
  | 1, 1 => 0x1451428a1450300000000000000000000000000000000000000000000000000003f02f8100020000000000000000000000000000000000000000000000000000e80e907483a88000000000000000000000000000000000000000000000000000ffffffaf7c577000000000000000000000000000000000000000000000000000fff0202f7c0100000000000000000000000000000000000000000000000000005d75c02e7d718000000000000000000000000000000000000000000000000000eba02875e8054000000000000000000000000000000000000000000000000000ebaa3075ea890
  | 1, 2 => 0xfd7fdffefffff000000000000000000000000000000000000000000000000000fffebd0100020000000000000000000000000000000000000000000000000000fedffaffd7fcf000000000000000000000000000000000000000000000000000fff5ef8100020000000000000000000000000000000000000000000000000000fffff07ffff98000000000000000000000000000000000000000000000000000000e9d0003aec000000000000000000000000000000000000000000000000000fc0fdd7e83fec000000000000000000000000000000000000000000000000000b6db7adbd6dc7
  | 1, 3 => 0xfffff07f83f88000000000000000000000000000000000000000000000000000fc5fd2fe97f8b000000000000000000000000000000000000000000000000000ffffff8100020000000000000000000000000000000000000000000000000000fff5e07ffd7180000000000000000000000000000000000000000000000000000000000068054000000000000000000000000000000000000000000000000000ffffff81400640000000000000000000000000000000000000000000000000000000007efffdf00000000000000000000000000000000000000000000000000003a0200168010
  | 1, 4 => 0xb45b5adad6dc7000000000000000000000000000000000000000000000000000fff5effffd77f000000000000000000000000000000000000000000000000000fffb7afffedd7000000000000000000000000000000000000000000000000000ffffffdbd6de7000000000000000000000000000000000000000000000000000b6db7adb82d80000000000000000000000000000000000000000000000000000eba4a075e9218000000000000000000000000000000000000000000000000000b6db7adbd6dc7000000000000000000000000000000000000000000000000000fc0fd2fe83f8b
  | 1, 5 => 0x1401400a00500000000000000000000000000000000000000000000000000000fd7fdffed7fef0000000000000000000000000000000000000000000000000005d75cfae7d77f0000000000000000000000000000000000000000000000000004924852429238000000000000000000000000000000000000000000000000000fff5eafffd75f000000000000000000000000000000000000000000000000000fff162fffc513000000000000000000000000000000000000000000000000000000fdf800176f000000000000000000000000000000000000000000000000000ffffffaf7d77f
  | 1, 6 => 0xfdf8003fef000000000000000000000000000000000000000000000000000ebaebd75ebafc000000000000000000000000000000000000000000000000000a28a305182880000000000000000000000000000000000000000000000000000ffa5e07fe9718000000000000000000000000000000000000000000000000000fd7fdffefffff000000000000000000000000000000000000000000000000000fffffffffffb80000000000000000000000000000000000000000000000000005d75cfae7d77f0000000000000000000000000000000000000000000000000000280200100000
  | 1, 7 => 0x14514a8a5454700000000000000000000000000000000000000000000000000000000074ebadc000000000000000000000000000000000000000000000000000fc0fd07e83f880000000000000000000000000000000000000000000000000005d714aae7c557000000000000000000000000000000000000000000000000000ebaebd75ebafc000000000000000000000000000000000000000000000000000ffffff8100020000000000000000000000000000000000000000000000000000eba02075e8010000000000000000000000000000000000000000000000000000fc0fd07e83f88
  | 1, 8 => 0xffffff8100020000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000b6d16adbd4547000000000000000000000000000000000000000000000000000fff4a07ffd218000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fffffff5ebafc000000000000000000000000000000000000000000000000000fff162fffc513
  | 1, 9 => 0xebaeb575abab8000000000000000000000000000000000000000000000000000fc0fd07e83f88000000000000000000000000000000000000000000000000000ebaebd75ebafc000000000000000000000000000000000000000000000000000fd2fd57eabfb8000000000000000000000000000000000000000000000000000ffffff8100020000000000000000000000000000000000000000000000000000ebaebd0100020000000000000000000000000000000000000000000000000000fff0202528010000000000000000000000000000000000000000000000000000fc5fd2fe97f8b
  | 1, 10 => 0xfffff07ffff980000000000000000000000000000000000000000000000000000050028014003000000000000000000000000000000000000000000000000000fff0207ffe890000000000000000000000000000000000000000000000000000fc0fd07e83f880000000000000000000000000000000000000000000000000000000007efffdf000000000000000000000000000000000000000000000000000000fdd0003fec000000000000000000000000000000000000000000000000000fffffffffffff
  | 1, 11 => 0xa1f80028e700000000000000000000000000000000000000000000000000003f02f817c077000000000000000000000000000000000000000000000000000a00a10508288000000000000000000000000000000000000000000000000000000000074aba9800000000000000000000000000000000000000000000000000002d02a8154047000000000000000000000000000000000000000000000000000fff16afffc5570000000000000000000000000000000000000000000000000000000007effadc000000000000000000000000000000000000000000000000000ffffff8100523
  | 1, 12 => 0xb6db7adbd6dc7000000000000000000000000000000000000000000000000000eba4ad75e927c000000000000000000000000000000000000000000000000000480480240120800000000000000000000000000000000000000000000000000003f02f817c077000000000000000000000000000000000000000000000000000fc0e907e83a8800000000000000000000000000000000000000000000000000003a02501280300000000000000000000000000000000000000000000000000005c55caae5574f000000000000000000000000000000000000000000000000000fc0fd87ec3fcc
  | 1, 13 => 0xfffffffffc030000000000000000000000000000000000000000000000000000ffffff81000200000000000000000000000000000000000000000000000000005d75cfae7d77f0000000000000000000000000000000000000000000000000001451428a14503000000000000000000000000000000000000000000000000000a28a305182880000000000000000000000000000000000000000000000000000e80e9874c3acc000000000000000000000000000000000000000000000000000fe8ff07f83f88000000000000000000000000000000000000000000000000000fff1607ffc510
  | 1, 14 => 0x12005002803000000000000000000000000000000000000000000000000000003f02f817c077000000000000000000000000000000000000000000000000000b6db7adbd6dc7000000000000000000000000000000000000000000000000000a28a3051828800000000000000000000000000000000000000000000000000005d75cfae7d77f0000000000000000000000000000000000000000000000000004924852429238000000000000000000000000000000000000000000000000000b6db7adbd6dc7000000000000000000000000000000000000000000000000000ffffff8100020
  | 1, 15 => 0x1451428a145030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80e907483a880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebaebd75ebafc000000000000000000000000000000000000000000000000000ebaebd75ebafc0000000000000000000000000000000000000000000000000004924852429238000000000000000000000000000000000000000000000000000ffffffffd7fef
  | 2, 0 => 0xea8eb875c3acc000000000000000000000000000000000000000000000000000ffaffd7febffc000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000005d75cf8a54567000000000000000000000000000000000000000000000000000b6db7ad1c28c4000000000000000000000000000000000000000000000000000fffffffffffff0000000000000000000000000000000000000000000000000000000005082880000000000000000000000000000000000000000000000000000ffffffa529238
  | 2, 1 => 0xfffffffffffff000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fff4ad7ffd27c000000000000000000000000000000000000000000000000000fedffaffd7fcf000000000000000000000000000000000000000000000000000ffffffd1828a00000000000000000000000000000000000000000000000000000001428000503000000000000000000000000000000000000000000000000000b68b785bc2dc4000000000000000000000000000000000000000000000000000fffa387ffe8d4
  | 2, 2 => 0xffaffd7febffc0000000000000000000000000000000000000000000000000005d748d2e7d27c000000000000000000000000000000000000000000000000000fffffffffedf70000000000000000000000000000000000000000000000000000004850001228000000000000000000000000000000000000000000000000000fffffffffd77f000000000000000000000000000000000000000000000000000fedffaffd7fcf00000000000000000000000000000000000000000000000000001700f807c077000000000000000000000000000000000000000000000000000fffffffffffff
  | 2, 3 => 0x5d25cd2e6977c0000000000000000000000000000000000000000000000000000000080040044000000000000000000000000000000000000000000000000000fe8ff87fc3fcc000000000000000000000000000000000000000000000000000ebaa3875ea8d4000000000000000000000000000000000000000000000000000ffffffffffafc000000000000000000000000000000000000000000000000000fffffffffffff000000000000000000000000000000000000000000000000000fff4a57ffd238000000000000000000000000000000000000000000000000000fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 288 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 288 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 288 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 288 then wireAt i else 0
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
  | 5 => 19
  | 6 => 264
  | 7 => 193
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5dc2b0cc
  | 5, 0 => 0xf3d718b8d52a50a3c24c7403a16b97299658be0f744dab457256e1a26e8b596f6842aa6c57adeed4450c6d053cd1845238a719e6315a664f2944a05b19ebf4dc16c533aa138903cc02c31dfc
  | 6, 0 => 0x2261e21c218c77bb213fea01213c189920d834af204765262039fdd72014b8841fe205301e8569621d7da8e61d0f04c81cb356241c2ec0801bdc203c1b6633391ae5543519264f9418a99743185ae160184d71d41840c5c117f426001783d36c167ee48d1658ec5615e1b860156f69b214c746c714887efa13b13c8e133cdfbc1305faff12f0520212c91ffb1274662d126c23b311ea65d8110c69a710adf8ef107ac0640ff0cdce0d8687440d7a66490ce919930c10b86f0b7562550b486ca20a0778440954772e093d384d0930900609296fa108e5298e07d71d6d071ebcc606b6b95905eb79380573298d0523fc4c0412a3ed024fff2200df00610010041b
  | 6, 1 => 0x4e91b96f4de987784b3060ba4ae1d1054a13e102492e513d4788a66745eb319d45701e2244bbf29f4421a80f43438c644317469942ed00d24197cdb1419260b7417c5d423fe172993f8b2cfe3ecd8cab3e832efd3e51fe3b3e155e293ddfa6723d3209773cc117773c46c9e63c394efb3bcc4b8e39ffe43b395f96ae382f5c61381d549c37ad68943628707534e1be4134a3dcdc340c055d3387c5c4327f6bf2325683a6321de2bd31e578e53191da9a30f8d5e32f900e732f2b863b2f27ccae2e83b7e22e00a7792cfd4cb22c05dd8b2bb374cb2b5964802ad82ba32aaf4fd829ea1d3829b5cb38281d34a227bf8f032732949c26288e0a25c57df72414648d
  | 6, 2 => 0x807da9b37fefa5537ec979357de26d157d58b3167a92380079bb57ff7975fb4078405475776f51797751c4e176c5f4a174391d8f73fbe2cc73bdd48372d87a347273e69971c71b6c7194125671347e7f7079e1366ff442ca6fcecbca6fc54aba6fbfb8a06fa794de6ddc46256cf1b3e06c5e9d6669904ec968813f986821124f67851a7465fda8a464ef0a7e647cb2b5628562b1605485335f734c1e5e8bb1c25e656a0e5d03b9ec5b1d545e5a75721d5935827558ee609a58dbfe4c58d7e68457b99de156257db255e2737255b1bdf15406b71753c061ca53b79f145266ed01521ec87451f33a38519eb4645166de9850fcb6f2506927075052d77b4f852c6d
  | 6, 3 => 0xdde79403dcf7b9f8db2c04c2d9b635edd78489b0d6906cdfd5e9551cd1482c4ccd9720e3cd143d69cb669deeca65a18ac9ca7c80c89d7b8fc81718c9c6fa342cbebd2cbbbd31a824bc16098bb9719e2ab749d50ab6f1867ab574c2ceb53b688ab0b62913b06a0cc9b03b1c5fb0167aacafe6968bafa67aadaf7b5c6baf5aa227aeec9bcaae651889ad84fd33a99d6bb8a99125dda90c26a0a364cc11a24d3e86a1eb8460a1de28c29f2064d99ed629319dccd3d0997f147c955a31f7930c84649167487390fb28698fd9bcc18f6a7ab58e6a85208e26e5f78dc010528d5a4cea8ce6acb388b703e6880a9cf586149746850580bc84fccbd183083064819b4b08
  | 6, 4 => 0xfa9321d7f61649e1f3c7c120ee9e95a4eb9e1ad9e2b8dd6be2923d9ddf97c44b
  | 7, 0 => 0x3889bf72375c328c359581363578c84e31b30d7c31b188cf30b17a1b2ee5f83b2d6782ad2ad82ba32aa9504829b5cb38250869ae25029ba324c4815c24bad1af242a74e0241a19e72358f6eb22f2b39022805bc72232fccd212bd5321f601c511ed943511dbf2e791c91f0b51c7f660e1bb0c3a11b9b06e31adb28201a93f4c619570811189246be17a485a017802805169ead13167ebc1d1658ec56161ad83314c25be7147be17a147387c8122bc8a911f546a60f88aeee0db3a33c0d4e01930cf973980b8bbf6b0b07701209c8d28f0954eda1082f241e07cb403406fed3e006d33f7405a02dba0499b2c10402104d0346c6ec02c7e1c600a44afd007bfa2a
  | 7, 1 => 0x7c42909f7b7c8fb079ff8fe979fc07f677d5519e75a337077547f2db7530df3e739f2b3971cfbe346f1f7e7a6c96dad26bf88c416ad5427669904ec96941528868c0f37f67851a7467108e526608c41365f3de3e64bb1a686448c29f6438425e62a0b64a62615f4b62125aeb61b0ce8d5eec2d245ab5abb15a24f22f59bf3e1358871ddb57520b7f563d6c9d55fdc57d55e7a0d653e4bf65538ed0be5310cae85166de9851529dc450c1bb7d4e31041e4d2f3c8a4cfebf194c50a0f34c2b379c49c137dd48be36e947e56217470ecdb2443331984299a56e40fd5c893fe16c1f3f1911403ef2c9303ecd8cab3d7b1e3a3d628f123c394efb3b8c25f93a0bdc63
  | 7, 2 => 0xefb5a3deeeca28f2ee18b783ec01c0ebeac36ef1dccedae9dc5b1b28db7c6105da5e734ed982c8fbd7fdd228d7c3a15ecc3c097fc68acfd0c4cca2acc0a94172c02871debebc9721bc1d1430bb5f66ffbb0f25eab8b93da7b836d9f6b158ad0fb0bd8805b03b1c5faf0a244ead7136f2acd99b96ac584a90aba7945faa7319c3a5dd0329a4234630a3dc3944a304b735a0e18795a022680c9de491ff9bca85189b2c66e99ada27799aa7bad89941b916966e67f094f8991b9291ef9691ffdd07911bcb61902d5b0c8ff96af68e6a85208d8425078875e2ba85a804b885a3bc0f859d96c684013fe78302b3d681a9d2f78128f3f37e86f8c27e1339017dd7bdf5
  | 7, 3 => 0xf303c3f4
  | 8, 0 => 0xa0e187958ff96af64e31041e1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5210d200
  | 5, 0 => 0x4208c201000005210d200000003210820100000000000010000000000002000000010d100000000000000100000420c82010000000000002000005210d201000003210820100000535002010000000000002000005210d201000005210d200000005210d200000005210d200000004208c200
  | 6, 0 => 0xa10100000000000020000000000002000000000000200000000000020000000000002000000000000000000000c8103000000000a10100000000000020000000000002000000000000100000000000000000000000002000000000000300000000000020000000000003000000010d10100000000c8100000000010d1000000000000000000000008c10000000000000020000000006101000000000a1000000000000001000000000210000000420c8200000000010d1000000000000000000005210d2000000000012101
  | 6, 1 => 0x10d10000000000000020000000000002000000010d100000000010d1000000000000003000000000000200000000021010000000000002000000000000100000000000020000000000002000000000e10100000000000020000000000002000000010d100000000000a1000000000000000000000000e1000000000002100000000000000200000000000000000000000002000000000a10000000000000020000000000001000000000000200000000000020000000000001000000000000000000000000020000000000002
  | 6, 2 => 0x100000000000030000000000002000000000e101000000000000000000000061010000000000002000000000a100000000000e101000000000000100000000c8101000000000000200000000061010000000000002000000010d100000000000000000000000000030000000000000000000001210100000000000020000000000002000000010d1000000000000000000000000000200000000121010000000000000000000010d100000000000a100000000000000200000000021000000000000002000000010d100
  | 6, 3 => 0xc8100000000000a1010000000006101000000000000100000000c8101000000000000200000000c8101000000000e1010000000000001000000000000200000000121010000000000002000000010d1000000000108101000000001210000000000c8101000000000000200000000000020000000000002000000000000100000000000020000000002100000000000000200000000000000000000000000000000000e1000000000002100000000000000100000000061010000000000002000000000e1000000000000002
  | 6, 4 => 0x2101000000010d101000000000e1000000000000000000000000000200000000000020000000100100000000000000300000000c81010000000000002000000010d100000000010d10100000000000030000000000002000000000000300000000000020000000000001000000000000200000000000020000000108100000000000000300000000c8101000000010d10000000000c810000000000c81000000000000000000000000a101000000000000000000001081010000000000002
  | 6, 5 => 0x3000000000e1000000000000002000000000000200000000021010000000108100000000000e1010000000000000000000000610000000000000000000000000003000000000a10100000000000010000000000002000000000e1010000000000001000000000000000000000000000000000105100000000000000200000000000010000000000002000000000e1010000000000002000000000000200000000000020000000108100000000000000200000000000000000000108101000000000a101
  | 6, 6 => 0x10000000000002000000000000200000000000000000000000000000000000000200000001081010000000000002000000010d1000000000000003000000000610000000000000010000000000002000000000000300000000000010000000000002000000008c10100000000c81000000000000002000000008c10000000000000010000000002101000000000000200000000000020000000006100000000000000200000000c810100000000000020000000000002000000000210000000000000030000000002100
  | 6, 7 => 0x200000000000000000000000002000000000000200000000000000000000000002000000001210000000000000020000000000002000000010d101000000000000200000000000020000000000002000000000000000000000000020000000000002000000000000200000000000020000000000002000000000000100000000061010000000000002000000000000000000000000020000000000002000000010d100000000000000000000000000020000000000000000000000000200000000000020000000000003
  | 6, 8 => 0x61000000000000002000000000000200000000000020000000006100000000000000200000000c81000000000000002
  | 7, 0 => 0x1000000000000000000000000010000000000000000000000610100000000121000000000000000000000000000100000000061000000000000002000000001210100000000000000000000000000000000000a101000000010d1000000000000003000000010d100000000010d100000000010d100000000010810100000000000000000000000000000000000610100000000000020000000000001000000000000000000000c81010000000108100
  | 7, 1 => 0x1000000000000000000001081000000000000000000000000a10100000000c81000000000000000000000000a100000000000e10100000000000000000000002101000000000000000000000000020000000000001000000000000200000000000020000000000000000000000e10100000000000000000000002101000000010d101000000000000100000000000020000000000000000000000000200000000000000000000000001000000000e1000000000000000000000000210100000000000000000000000001
  | 7, 2 => 0x20000000000001000000000000000000000000010000000108100000000000e101000000000000200000000000000000000000002000000000e100000000000000100000000000020000000000001000000000610100000000000020000000000003000000001210000000000000020000000006100000000000000100000000c81010000000000001000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000000000010000000000002
  | 7, 3 => 0x20000000000000000000010810000000000021010000000000002000000010d1010000000000000000000000000100000000000010000000000002000000000000200000000000000000000000000000000000a10100000000c810100000000000000000000006100000000000000200000000c810000000000021000000000000000000000000610000000000000020000000000002000000000000200000000000000000000000001000000000000000000000000000000000000001
  | 7, 4 => 0xe10000000000000000000000000000000000000e100000000000000100000000000020000000000002000000000210100000000000010000000000002000000000000100000000000010000000000002000000000000200000000000010000000000000000000000000000000000000010000000000000000000000000100000000121010000000000000000000000000200000000000000000000000000000000000a1000000000000002000000010d100000000000a100000000000000200000000000020000000012100
  | 7, 5 => 0x2000000000000200000000021000000000000002000000000000100000000000020000000000002000000000000200000000000010000000000002000000000000200000000000030000000000001000000000000200000000000020000000000002000000000000000000001081010000000000000000000000000200000000c8100000000000000100000000c81000000000000002000000000000200000000000000000000000002000000000000300000000000000000000000001000000000a1010000000000002
  | 7, 6 => 0x2
  | 8, 0 => 0x100000000000000000000000001000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 174 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 174 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 598 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 598 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 394 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 394 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 6 → Bool) : Bool := (16782919823551686792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [7, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75850__k10_aux

theorem PEqualNP.Outside.V_meta_75850__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782919823551686792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782919823551686792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75850__k10_aux.upper, PEqualNP.Outside.V_meta_75850__k10_aux.lower⟩
