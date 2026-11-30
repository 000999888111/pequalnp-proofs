import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75891__k10_aux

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
def goal_31 : Nat := 0xeac0a000eac0a000eac0a000eac0a000eac0a000eac0a000eac0a000eac0a000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe888e888a000a000e888e888a000a000e888e888a000a000e888e888a000a000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeac8e888eac0a000eac8e888eac0a000eac8e888eac0a000eac8e888eac0a000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 13), (6, 22), (7, 15), (7, 23), (9, 13), (9, 25), (11, 15), (11, 27), (12, 13), (14, 15), (14, 30), (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [5, 6, 7, 7, 9, 9, 11, 11, 12, 14, 14, 17, 18, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28]
def r2sG : List Nat := [13, 22, 15, 23, 13, 25, 15, 27, 13, 15, 30, 25, 22, 23, 27, 22, 23, 29, 25, 27, 30, 29, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [12125013087757, 20938084453657, 15440845280781]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xadd06527
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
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
  | 0, 0 => 0x7c07f000000000000000000000000000000000000000000000000000000000000368fd00000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000000000063870f00000000000000000000000000000000000000000000000000000000001876ce00000000000000000000000000000000000000000000000000000000000000f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e4ff500000000000000000000000000000000000000000000000000000000002f6bfd00000000000000000000000000000000000000000000000000000000007ffcaa000000000000000000000000000000000000000000000000000000000073b75f000000000000000000000000000000000000000000000000000000000059f6ce00000000000000000000000000000000000000000000000000000000002e4bf5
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
def pairsG : List (Nat × Nat) := [(3, 35), (5, 13), (7, 15), (7, 39), (9, 13), (11, 15), (11, 43), (12, 13), (14, 15), (14, 46), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 5, 7, 7, 9, 11, 11, 12, 14, 14, 33, 34, 37, 37, 38, 38, 41, 41, 42, 42, 44, 44]
def r2sG : List Nat := [35, 13, 15, 39, 13, 15, 43, 13, 15, 46, 35, 35, 39, 45, 39, 46, 43, 45, 43, 46, 45, 46]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [15423868117773, 15441115095821]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2d95c3a0
  | 4, 0 => 0x6a542d7d
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | 5, 0, 0 => 0x68e85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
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
  | 0, 0 => 0x3ffc0000000000000000000000000000000000000000000000000000000000000ccb6d00000000000000000000000000000000000000000000000000000000003f03f0000000000000000000000000000000000000000000000000000000000030f38e000000000000000000000000000000000000000000000000000000000030038000000000000000000000000000000000000000000000000000000000000cc800000000000000000000000000000000000000000000000000000000000003347f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe4900000000000000000000000000000000000000000000000000000000002ddf6d00000000000000000000000000000000000000000000000000000000003fa3f600000000000000000000000000000000000000000000000000000000003af3be00000000000000000000000000000000000000000000000000000000003aa3b600000000000000000000000000000000000000000000000000000000002dde490000000000000000000000000000000000000000000000000000000000177dff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(3, 35), (5, 13), (6, 22), (7, 15), (7, 23), (7, 39), (9, 13), (9, 25), (11, 15), (11, 27), (11, 43), (12, 13), (14, 15), (14, 30), (14, 46), (17, 25), (18, 22), (19, 23), (19, 27), (19, 51), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (34, 35), (37, 39), (37, 45), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 57), (50, 51), (50, 54), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 7, 9, 9, 11, 11, 11, 12, 14, 14, 14, 17, 18, 19, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28, 33, 34, 37, 37, 38, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def r2sG : List Nat := [35, 13, 22, 15, 23, 39, 13, 25, 15, 27, 43, 13, 15, 30, 46, 25, 22, 23, 27, 51, 22, 23, 29, 25, 27, 30, 29, 30, 35, 35, 39, 45, 39, 46, 54, 43, 45, 57, 43, 46, 45, 46, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [12353302042893, 15423868117773, 23120500564758, 15642591958574, 12343972334873, 64000317328675, 12322380057881, 42040030530862, 66198971492109, 15651550992662, 7945875688726, 63999997840662, 41841758244142, 12125013087757, 7924905351446, 15642457738542, 9956710294285]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 83
  | 6 => 597
  | 7 => 628
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x301a6236186a3941
  | 5, 0 => 0xc8373744c77dfd96c36c5a28c10efda3ba346190b9680144b6533de6b5a82bdcb434601db17c0975ab23472daa0ffb40a56ce1c4a2ff1743a2d483c19f36a4059c02d9039b7a827399bd0b2a968316db91b13ef48f4176b68be2c47889beb4337ea209ee7d4f84c87cc18c927a068e4d74d912b8741116616a0153b2686fdad0686d9fcd6802bfa66672ee6665169e1263c283345bd133a759df37c5584f1dfd572064cc532762f05011ac214e8626c74c2c90404bd0294b457a8313424d29dc3f65c36a388432a6377c4b013420ed102f3bdeab282d26002499d9ca223c33ee202215df1e373a0c1da2d59e1a077bf20d213aee0ca3b5de08ec82fa07093d2d
  | 5, 1 => 0xffbc93c6fe46edd9fc5b76cafa56e3ddf71c1030ee7d22bfedd0e987e91b0d74e844f9b8e76bc468e6a53697e5fc05cee22d262ae0429ae4de56981fdd1a5b1ccf573c07cba49ca0ca7b12d3
  | 6, 0 => 0x18a1f77718917f94185ae1601841966d17b900e1179512581789bd0c1783d36c173fcca6167b58e8153315f2146dd678145e7f4913e889c513b13c8e12b7be21126c23b31212edd91182c6e910fafe6d10ee9665108dfb000fb57c4d0f97bb250f4a04650f3c20c30f39231c0eccb7400ea563de0db0d3410da2053a0d8687440c76b2fc0a5a9dcf0a3edfed0a077844097f42550966de8b0962d24b090ca4c608eb11d108e5298e08c07176082a1dbb071ebcc6070b6e2706b6b95906a21a9605ff187405810d2f0573298d0567fa510524aa2c04a185c903fe10b503e841790345785702d338cd027b432e0142d29e00cc52f70084b00c007eb3880010041b
  | 6, 1 => 0x35bd9f703582312935389f973506da8334bd92e3340c055d33eeb11b33e11100338dc01b3376f89932a284ca329818b032008a29310d147d30bf5dbd2f364e4c2e70df342d7eac952cfd4cb22c05dd8b2ae868082aa184d62a3c9021298caa2529676491285367de27bf8f032791efa1274a53c7270995442608ac4425b515bc25999f732431381523a8da9422e4e37422a81639228dce74225a76ca21f40ce021d6d25821bc88db212acd6b20d3d9322090380e204765262039fdd7201ddecc2014b8841fe205301f04e6621eef54901de8e6291d815c911d7550671cdca4e31cd5a6831cb356241c05c4e21bdc203c1b8989a61b4bbe1f1af080381ae55435
  | 6, 2 => 0x4f5a6fd74ed591294ecd1a174eb232304d1090324ce69ba94cdd3a234c7d48184be7f4694b6645494b3060ba4b2d2a544a5305234a4de9fd49aef55f499b5245494d6eaf494735504926b51048bfad1f47ac8bfa47a969a647a37985479899714762397845eb319d45d63c9844e317154479c3844421a80f441e71a943cfd02243a5743a439c6158433fa33f42a5c751421efd334197cdb141814761417c5d42417ae7e7405d83e2405380cd3fa021c53f4b285f3ebf5c103e51fe3b3d1009e13cc117773bcc4b8e3bc9815f3b7a7d2d3b3a508c3aefc9ab3a728eb639f48b3c39a6d15b395f96ae3952b44c394fcac63803efc036948cac3628707535e23bea
  | 6, 3 => 0x6e6a04f06df384186d5d4dc16c5e9d666c4845706c39e43b6ba2e3c56b4274146ae3ca936a962b2469bdac71698d9ae0689eda766821124f681ddbe966e4cb6d667b89e2661766a565e5e77e65c7f1e165c050c66539ae4664ef0a7e64818a936452eb0d641557546412729763c2833463877279632c349262f341f562d8cb5d628562b16218058a61d2dd3a60c081b7602bb2d35fe924465fae7b465f16df6a5e71f8f65dd275755d915def5d6eca4c5d03b9ec5bc4aaa55b99107d5b59c6745a85e43759af2fc2592a4abf58e311ca58d7e68458bcfd2358814a3c57d8b516557784d654d7e45d547db453547ca7b253ddd8b052b7de0e50fcb6f24f852c6d
  | 6, 4 => 0x8c0b847c8b34a47b8b3305c98b047cde8ae435ad8a7a9db889f99f2b89f2d53c88fcfe5588b703e687f329e78786dcb9862eae4f8614974685a4a1268577d88584fccbd184caa251849fcae68446c8f883b6318782e41c9182771924819b4b088103242c80f382ad7fefa5537f5d02fb7f5b88137f3bfced7e78e3fe7e6b005c7ced13987cc86c177cc18c927c2a65757bc583277bb3936c7ba061757a98c0657a8848dc7a1fcd917a1a3cad79c4775579bc3e827976ef167891b1e478734632784a37a4781b8ab1776a2b53772d50a876e41f85764d3db5760b20f275346f6c74391d8f73241c6272d87a347241060971fe05ed71b8b9ee706fc19e6ff14a9a
  | 6, 5 => 0xa6e386d1a6768364a655fa48a63ffba9a60b524da4bc745ba40d8ab2a406231da2dee76ea296fa28a14b3eada059fd58a01763469f67cab99eeb47399ea6c2f29ea165819e81f3a89e626cf09e2dbe589e1316ff9dccd3d09d47d3639d1ecbc39cc4bb989c8b5c7e9c029e899b9ffdd59b8bfdb19b6995939b5bb1f19b52b2589b27740c9a3c860298f5ebb898b5e8a7988f9e29972b5b029679336095d47bb2958263799522500394759ec3934f2dc49309a0c392f9ae429291bd319237841891d7069f91b13ef4918defbe9180cfe5917a56a59129b39190fb28699012d4f18f6a7ab58f40cfbb8ec5c3078e26e5f78d7f28bd8d7ea7078d50cdea8ce6acb3
  | 6, 6 => 0xc1fe4f0bc1fd94bec1f7f2dcc1438dfbc0aefa8cc060a091bff74d00bec65847bebd2cbbbe3bf042bcf80b4bbce537febc9980eebb9554cdbb61a7a0bb514704b9bd8043b9b6ab6ab9071e44b8feb566b8a2345fb8459233b75e26bbb749d50ab64a478cb6187b80b541d441b53b688ab533f09fb4576ebcb40a363cb4081b57b369e4f5b2c52d47b2a179deb2a00218b1a7c4f6b194ccd3b0b62913b0167aacb0041179afedb434af5aa227aef48215aeb1faadae7a07f8ae651889ad81abe0ad818e10ad75e7d7ad2c0b55acbd3eedac637b96aaf860f8aa4ba25ea9629ffba8fc3611a8cc5a0fa89a1b07a87daad0a8255610a7b0e629a76b4f4da768b603
  | 6, 7 => 0xdc7f4948dc240b61dbe1a6e5db63c4b4db2c04c2d9f7d577d8ec8c0ad8cca263d85bd01cd8326b5dd8078597d6d828a2d666a11bd5ba5b61d5881eb6d55324bed51552b6d4a0f089d45296d2d43a869fd403029ad3ca8f6fd2b65212d29d8d76d25267c8d23889ebd2355385d222218ed1ddd35fd1793065d0973915d02ede41d000bef7cf6ae6fbce6a62a9cdb5173bcd4223a3cd029b64cc90497ccc7d1510cbc0ea12cb65d138cb5b9707cad7f953ca77f1c2ca0622f2ca011952c9ccce99c8bf4a13c8897092c85246a6c7e9128dc75cace6c6fa342cc622b061c582e40ac576664ec52d6e65c4a941b9c4596798c406c3f6c3a85e1ec3248b03c2d474bf
  | 6, 8 => 0xfacfb439fa9321d7f9e348d9f997bd61f96ffaddf955a2faf914bcf6f794c018f760f6a9f6b5bc52f6af865bf65e2a99f61fb900f61649e1f60aceadf6045146f5dd3d9ff59f4fabf52ebca3f4fbad49f4e87bcaf3c7c120f35752b0f2ab5983f1dfc445f0ffaaaef0c1c55bf07657baefa703a7ef12d323eeb6c0aeee58d852ee138399ee05fc0ded575de8ed36436aec41d777ebed4b1aeb9e1ad9eb6474eceb1a9bc8ea77d118ea76f9e3e9c4d5cfe65553bee6352adae5a19da1e542f83be50d3a86e4ca0567e47e070fe3e26edde3dba162e3879866e2c5c287e2923d9de1c1513be1abb9bde182586ae0b0c46fe017b384df9bd708dd580b4fdccce8b7
  | 6, 9 => 0xffc21017ff99db15ff3a2dc7ff2ee50eff0d80a2fec4a47ffe6faf54fdf4a2a0fdaefc54fd93ab53fd73a413fd03f230fccebbc2fcae0856fc02cecffba0428cfb964055fb2f6e18faeb22b7fad792e2fad3ffe0
  | 7, 0 => 0x18bc18ae18b98c20189246be17c2485d1780280516ed244d169ad4dc168319a41658ec56159b56a615303b8814c25be7147be17a14445611141f8fdd141a2b17140ddc3213ec0a3313b478a211f546a611c9fc59108cbea2106602d20f88aeee0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c56f7340c11c00d0b8bbf6b0b5d6d290a6e47250a5133e10a4a180909d69a7109c8d28f093db6800801277907852a5a07540f0806d33f7406c8af810626d891058c8cb80544cdf60499b2c1046cf47e0451cc9a0402104d02fbbdeb02f5fddb02c7e1c602b51b880253480f01dd076b01c0cf2f00f8abef00f26ece002f4827
  | 7, 1 => 0x30b17a1b30a941483092a0e2301873802ff00c9c2ee5f83b2dadaeb82d6782ad2cfda1512cf45da32ceb381e2cc710002c9d909e2c81232c2b5379482ad82ba32ad2a9b42aa95048292e66d928f2496d28a5bcb42862de5627c93ad126c74c0626b60929257200952538d78524f1d90e24c4815c24bad1af242a74e0241a19e7237a559e2315feea22f2b390225227cd2232fccd21f40ce0216845b4212bd53220bd10b42039fdd71ed943511eb180c41d7d6fd81d0c61251cdca4e31c7f660e1c1160c61c02e4e51b9b06e31b96e8611b92f38f1ae554351a2efa081a28899f19e4b47719c2d80519b15e681983ef5b19728323196939d2196926bf194d07b4
  | 7, 2 => 0x48bfad1f48be36e948a30f484864ec2d481af57147f7376147e5621747c09368477294e6470ecdb246f3f1d646e757da46cd9c5045d1eda14541e848452bb7f644efaef644aae862448b58424488eff643cfd02242a809fe417604ab4133469f409f8ab4408d44063fd89f2f3ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d084ce73cc117773ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93aefec363a9cdd1a3a2919be391c69b53913ae5c3889bf72386dc67538495668376a4f693661bf2535db2393358f846f35895b0434d1c21a34bd92e333ac494933513a6032ba0bc331c32ec331b30d7c315f0dca313507a630c2219f30bf5dbd
  | 7, 3 => 0x664a2e4d6640f86d6608c413655e0be164bb1a68644d15206438425e63ff7f4763d8096f62a89ff762125aeb61d2dd3a618d5a7e60c081b7608a602b6013f4555fecffb25faaa4325e6214035db7a25f5d3edab75d017f515b8b47325b1760205a910ab55a0f56b159af2fc258bcfd2357c4634856713ef95656782a563a3637560409b255fdc57d555e780a54bb11625391b86c538ed0be537f76e65310cae852c780f052b2351452652dd55164663951529dc450c1bb7d509f8ca3509cfade50429db54f85907a4f2308104f1c75a54def43ed4d2f3c8a4d2885244cd3f7294cae6cf64c8d80f44c50a0f34c1021324b36c4a04b0d465449d837ae49c137dd
  | 7, 4 => 0x82e694cb82adecd8824f20f6824ebd768130b34b8128f3f380b185228077f719804dee4d7f2d59fd7dd7bdf57db0481d7c3a52057b7c8fb07ac3e1087a98c0657a5ac63379ff8fe979fc07f6795af53878e4f5a278ba6f2e781b8ab177fd2b0377cbd182773a3b4c770282c076abcfae764d3db575a33707748bed82739f2b3972c1bc447278be2071e3fb2171cfa26f711403f870f150466f36b6b86ee55b736e84119e6e160c566d7b8cdc6d5d4dc16cb455396c96dad26bf88c416bbf6b7e6afb3f026ad542766a75398c69da458569904ec969415288690b0d3968f8c50e6874221a686021f667e36ec2679e3ab8679b211f6722ad0067108e5267103ec5
  | 7, 5 => 0x99d4553f9972845b98fd6fd798d247e09839f57d97e41072967edfc8966e67f096221b2195feb81b95d47bb2956af0e495546bd094ea215094dbd1b494acc9529492ddb29437159c935864a69353153f92a935379291ef969244de839242763790dec3a290943691902d5b0c8fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078e6a85208d8425078cac4f718c8c40a78c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8ae474e18ac1d328895dd9a188c8f86088ad1ada878389bf87263362868acfaf861a5c8185db428985b3ccb1859d96c6857f37778547b55084fccbd184d2c17584689b4d842625b584135e9584013fe783b31a7d83490ab08302b3d6
  | 7, 6 => 0xb158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b03b1c5faf99e6ccaf359018af0a244eaef48215ae08364cadf62d26adf473f8adcd7c31ad7136f2acd99b96aba7945fab7128a0aabb0592aa7319c3aa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba837e8f9a7de7870a77db8c7a768b603a6bea662a64e8b36a5ef21d7a5dd0329a5157678a42a80b8a4234630a3ac4ce7a304b735a2c6670da1f4e361a0c6aa12a039bc45a022680c9f57d0349f33e81a9eb318869e626cf09e60f45a9deb9d439de491ff9cee05e09ce2885c9ca6bdbc9c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad89a31aaa6
  | 7, 7 => 0xd0bc3a17cff609b7cedaf033ce16f6e3cdef810bcd52d7cdcbd6d1cbcbbcb7cecb78c448cad7f953c9d81675c9ad816cc98e47ffc972257ac93ee6dcc90dcec6c8357a45c82a4e78c7abb727c68acfd0c66c1ee5c629c73fc5ca4838c58557c3c5825014c4cca2acc47d69b0c3753fb4c2d474bfc2157f87c18ac36bc169a7a0c11b76cfc0a94172c060a091c02871dec026c9e4bff74d00bf75efa6bebd2cbbbe769f18be620e8cbd15572dbc1d1430bb5f66ffbab4727aba47a138ba2b822dba11faf3b9653685b95ca379b8db3bf4b8b93da7b7f96484b7794bf6b749d50ab5e0fc76b5c668b8b4659c05b40748eeb2c52d47b275c1e6b19e29acb1838f47
  | 7, 8 => 0xeac36ef1eab44034ea5d0618e9e3dfc4e9a9cac8e9a376e3e9877a69e9430aa7e8a202a5e7baf5ffe78c552be72b167be6527f1ce604fcffe5f93c5de5f2c308e50d18f3e45de151e4386609e2760958e1f09bdde1edd638e183f5d5e173acfee010dfbadfb8f64bdf1b03fdde53bb01de355179ddb2f137dd44ebefdcf66048dccedae9dc851221dc5b1b28dc06615adb7c6105db2c04c2db27b5cbdae1e332dabcacbbdab6ff36da067d68d982c8fbd80e38fad7fdd228d7fb8f7bd7dfee19d7c3a15ed7b87841d65b2656d6363344d5f72ec6d4b5a9d7d4a0f089d43a869fd35f5289d358ca24d2c7c583d271ba71d24ac501d175aa0ed111535ad0e21cd5
  | 7, 9 => 0xffb3f673ff123350ff0a3806fee73185fee14d72febb539efdf4a2a0fd76da79fd73a413fd1304b1fcd4c3e5fcbe9363fc4e4806fbadfa39fb6d2ecffab21684faa3a2ccfa359d84f9a8b337f92dd199f8ec2452f8037aa5f7f3cd67f75ba0adf62f2c48f61649e1f542c7dcf50962c5f46969daf3caa704f3c7c120f303c3f4f1dccc71f0ef3257efb5a3deef2e9b0feeca28f2ee9b0dd6ee18b783ee12c54dedacebaced6973f8ed36436aece046c1ec663512ec58a0dbec4ae460ec01c0ebebf3dd49ebed4b1aeb406b8feace13c6
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ccccccccccc00000000000000000000000000000000000000000000000000000ffccccccff000000000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff0000ffff0000000000000000000000000000000000000000000000000000c3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000000ff0fff00ff0fff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000
  | 0, 2 => 0xff0000ffff0000ff000000000000000000000000000000000000000000000000ccccccccc0c0000000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccc3333cccc3333
  | 0, 3 => 0x3333333333333333000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ff00f000ff00f00000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000005555555555ff55ff
  | 0, 4 => 0xaa00aa00aa00aa00000000000000000000000000000000000000000000000000f0f0f0f00f0f0f0f000000000000000000000000000000000000000000000000cfcf0000cfcf00000000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000cc33cc33cc33cc33000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000008888888888888888
  | 0, 5 => 0xffaaffaa0000000000000000000000000000000000000000000000000000000055ff55ff55ff55ff000000000000000000000000000000000000000000000000a5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000faaafaaa00000000
  | 0, 6 => 0xeeaaeeaa000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000fff0fff0fff0fff000000000000000000000000000000000000000000000000aaaa5555aaaa55550000000000000000000000000000000000000000000000000f0f0fff0f0f0fff000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000333333333f3fffff000000000000000000000000000000000000000000000000cc88cc8800000000
  | 0, 7 => 0xeecc0000eecc0000000000000000000000000000000000000000000000000000aaaaaaaa55555555000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000ffff00000000ffff000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000cccccccccccc0000
  | 0, 8 => 0xc0c00000c0c0000000000000000000000000000000000000000000000000000055aa55aa55aa55aa0000000000000000000000000000000000000000000000009999999999999999000000000000000000000000000000000000000000000000f00ff00ff00ff00f000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0f00000000000000000000000000000000000000000000000000550055ffffffff00000000000000000000000000000000000000000000000033cc33cc33cc33cc
  | 0, 9 => 0x6666666666666666000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000aa55aa55aa55aa550000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ff00ff0000ff00ff000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000fffff0f0fffff0f0
  | 0, 10 => 0xfffffffffff00000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000ff88ff880000000000000000000000000000000000000000000000000000000000ff00ff55ff55ff000000000000000000000000000000000000000000000000cccccccc33333333000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8
  | 0, 11 => 0xffcc0000ffcc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000033333333ffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000ffc00000ffc00000
  | 0, 12 => 0xeeeeeeee00000000000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000000ffff3030ffff3030000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8
  | 0, 13 => 0xfcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffff0033ffff0033000000000000000000000000000000000000000000000000ffccffccffccffcc00000000000000000000000000000000000000000000000033ff33ff33ff33ff000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000ffff000fffff000f
  | 0, 14 => 0xc0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000ffffffff22222222000000000000000000000000000000000000000000000000f0fff0fff0fff0ff00000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000333333333333000000000000000000000000000000000000000000000000000005ff05ff05ff05ff000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000fcfcfcfc00000000
  | 0, 15 => 0xffffccccffff0000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000ffccffcc0000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf
  | 1, 0 => 0xfafafafa000000000000000000000000000000000000000000000000ff00ee00ff00ee00000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000cfcfcfcf00000000
  | 1, 1 => 0xfff0f0f0fff0f0f0000000000000000000000000000000000000000000000000ffffffff30303030000000000000000000000000000000000000000000000000ffffffff11111111000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0
  | 1, 2 => 0xffccffcc00000000000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ff00ff0fff00ff0f000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000fffffffff0f000000000000000000000000000000000000000000000000000003333333330303030000000000000000000000000000000000000000000000000ff55ff00ff55ff000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f
  | 1, 3 => 0xea00ea00ea00ea00000000000000000000000000000000000000000000000000ff00ff00ff55ff55000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000333333333333ffff0000000000000000000000000000000000000000000000005555555555005500000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8
  | 1, 4 => 0xff0fff0fff0fff0f0000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000ffffffff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000cccccc00cccccc000000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000ccccccccc0c0c0c0
  | 1, 5 => 0x5555000055550000000000000000000000000000000000000000000000000000ffffffffff00ff0000000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000f3f3f0f0f3f3f0f0000000000000000000000000000000000000000000000000aaffaaffaaffaaff00000000000000000000000000000000000000000000000000aa00aa00aa00aa0000000000000000000000000000000000000000000000000055005500550055
  | 1, 6 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000eccceccceccceccc0000000000000000000000000000000000000000000000000000eeee0000eeee000000000000000000000000000000000000000000000000c8c8c8c800000000000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f50000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 1, 7 => 0xccccccccccccc0c0000000000000000000000000000000000000000000000000333333333f3f3f3f000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000aabbaabbaabbaabb
  | 1, 8 => 0xfafa0000fafa000000000000000000000000000000000000000000000000fcfcccccf0f000000000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000ffffffff03030303000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000eecceecceecceecc
  | 1, 9 => 0xc8c8c8c8c0c0c0c0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ffff1111ffff11110000000000000000000000000000000000000000000000000f0f0f000f0f0f00000000000000000000000000000000000000000000000000fa00fa00aa00aa00000000000000000000000000000000000000000000000000fcccfcccfcccfccc0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000ff000000ff
  | 1, 10 => 0xaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffffff00003333000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000ffffffff00330033000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ccffccffccffccff00000000000000000000000000000000000000000000000000cc00cc00cc00cc
  | 1, 11 => 0xfff00000fff0000000000000000000000000000000000000000000000000f0c0f000f0c0f000000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffffffff55550000000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ff11ff11ff11ff110000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f
  | 1, 12 => 0xffff0000cccc0000000000000000000000000000000000000000000000000000ffff3333ffff33330000000000000000000000000000000000000000000000003333000033330000000000000000000000000000000000000000000000000000ff05ff05ff05ff0500000000000000000000000000000000000000000000000000000000fcfcfcfc000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000aa88aa88aa00aa00
  | 1, 13 => 0xffff000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000f0f0f0f0f0f0000000000000000000000000000000000000000000000000000000000f0f00000f0f
  | 1, 14 => 0x5f5f5f5f5f5f5f5f000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000ccccccccccc0ccc00000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000ee00ee00aa00aa00000000000000000000000000000000000000000000000000ccccccccccccffff00000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 1, 15 => 0xff33ff33ff33ff33000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000ffff00ffffff00ff00000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000000000ffffffff33003300000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a800000000000000000000000000000000000000000000000000ee00ee00ee00ee
  | 2, 0 => 0xff55ff55ff55ff550000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000ff00fc00ff00fc00000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000ccccccccc8c8c8c80000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000ff88ff88ff88ff88
  | 2, 1 => 0xaaaaaa88aaaaaa8800000000000000000000000000000000000000000000000000ff00f000ff00f0000000000000000000000000000000000000000000000000ffffffff05050505000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa
  | 2, 2 => 0xffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 2, 3 => 0xaaaaaaaaaa88aa88000000000000000000000000000000000000000000000000ffffffff33330000000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000ccffccff00000000000000000000000000000000000000000000000000000000000000000f0fffff00000000000000000000000000000000000000000000000000000000ffffcccc000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 2, 4 => 0xf0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f10000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000dddddddd00000000000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f30000000000000000000000000000000000000000000000000000333300003333
  | 2, 5 => 0x1111111111111111000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000000000000ffaaffaa000000000000000000000000000000000000000000000000ffffa000ffffa00000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005577557755775577000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccccccccccccc00
  | 2, 6 => 0xaaaaaa00aaaaaa0000000000000000000000000000000000000000000000000000ff00ff00aa00aa0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ffffffff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000000000033333333
  | 2, 7 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000fcfcfcfccccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 2, 8 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffaaaaffff0000
  | 2, 9 => 0xffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffaa00ffffaa000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa0000000000000000000000000000000000000000000000000000cccc0000cccc
  | 2, 10 => 0xffffffaaffffffaa000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffffffffa0a0a0a000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 2, 11 => 0xfffffffff000f000000000000000000000000000000000000000000000000000ffffffffffffaaaa00000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000fffafffafffafffa0000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 2, 12 => 0xfff0fff0ff00ff00000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 2, 13 => 0xffffff00ffff000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 2, 14 => 0xfffffff0fffffff0000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000a000a000a000a000000000000000000000000000000000000000000000000000fffcfffcfffcfffc0000000000000000000000000000000000000000000000000000f0f00000f0f0000000000000000000000000000000000000000000000000ff00cc00ff00cc00
  | 2, 15 => 0xff00ff00cc00cc00000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000fffffffffffff0f0
  | 3, 0 => 0x8080808080808080000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000c000c000c000c000
  | 3, 1 => 0xff00aa00ff00aa00000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f00000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000fc00fc00fc00fc00
  | 3, 2 => 0xffffcccccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3014080040180802004
  | 5, 0, 0 => 0x50444a130028340c050089141a0f0888c00a0d050884220507878221d0fa87822010e8714360c0080034a0f0c844021850685c220100283c22160005541e0a0a04c00a0d07828021250682822100028341e0a0700141a0c0080016a0a0482002075
  | 5, 0, 1 => 0x6844443210283c1411000c541e0a0885848a0f0880460275068180a0100283c5e11008b941a0f050045aa2a010042600507864222b0fa8340a01000b143211008ac38a0d150080224507878021d14a83c50110089d41e0a1300400a060280426005
  | 5, 0, 2 => 0x7828223815a828223f0980141e0a088047ca0d1e844783b50782822160028e81411008014720a088e000a0f088dc022750d83002130028341e01000d941e2f088044ea0d03004003550686c180112283c3201158a541a0a0880468a0d1500400335
  | 5, 0, 3 => 0x683c140026283454020007d45e110089c38a0d0792c783b50792822010028349205008014900a0991c00a0d07844024650683c141122a8340c050007d41a0f2200400a0a1284c002950d844264300283414420080141e110089c82a0d0784400405
  | 5, 0, 4 => 0x2b8180a010028341e321088141e1b0995800a0d0d830001f507954220113a8180a010006941e2f0089c52a0f088043a54506828105003a83c14112980141e520880456a0d07944a00750683c141127a93806110080141a0f088049aa0f178444e1f5
  | 5, 0, 5 => 0x34b00500801454020080034a0f0505800295
  | 6, 0, 0 => 0x34c40a088003ec000683c3c11008918000d270a822011230001a61088044e1c6000341e0a08804c0c00078442656000558000d0504402002fb0001a0f05044bc006078440a01098004ee000683cb601038558000d05044ba221030001e0a0884c862460003c14010017052c000683cb6510081d8000f0504c001f14b000b40a2c804001c6
  | 6, 0, 1 => 0x341e610889c3ec000683c1469008018000d340282201003000141133888020060002822011207034c000003c3211008ad400060504402130030001a0f050e000296000f414110080034c000686c220c008018000d0782822660030001a0a2d82002076001681e0a2c8003ec0006828ca56000718000d32028020031b0001a0a08804561c6
  | 6, 0, 2 => 0x341e1100800e4c003883c14000f8a58000d0880448150e30001e0a3804402246000347a11008002ac000782822240f8698000f05044023b0d30001e0a3784cac0060003c3c110084c00c00270a82201098018000d07828dc010030001a0f05044ba206000341e0a3695800c000683c14111587d8000d3602822010030001a0f35844006a6
  | 6, 0, 3 => 0x3c12510880400c000683c22240f8558000d05044028240b0001e0a4000400296000341e11008ec2ac00069fc1411218018000f05044fc13003000fa7c05004002960003c141100800f6c000683c1401001e9800790784402000ab0001a0f051e000776001d81e0a0880400c00068444432008018000d079d402003a30001a0f0504400736
  | 6, 0, 4 => 0x22c1e0a0880514c000683d1211008018000d030280a010030001a0f44014020060003c1411008010ec000683c3611008918000d07a1822010030001e0a08804262460012014110990c00c004283c221300055800840504402134130001a0f4184402006000341e0a1080040c000880426000a8718000f0484402000ab0001a0a00800521c6
  | 6, 0, 5 => 0x341e0a0880124c000683d2211008918000d07828ca004830001e0a088e0001a60003c2201001702ac000683d1e05008018000f0884c001f0ab0001a0f050003e29600034d6111e00038c004703c14110007d8008d0782822010030001a0f0504518006000341e6b258f000c00050241011008018000d0784464010030001a0f088c802206
  | 6, 0, 6 => 0x1c41e0a0880448c00078280224148698009a05044021d0e30001a0f4c84402006000341e111c0002ac000683c1401158a58000f0504470000eb0001a0f0504530006000341e610089c52c0007a5c1411008918000d4b028860014b0001a0f4a844020060003c36110084c00c000683c22011e0ed8000d078292801003001260f05044001f6
  | 6, 0, 7 => 0x341e9e0880400c000683c0224148558000f4e81402000d30001a0a15008020060002822010007034c004d03c14110e87d8007107844001f0ab0001a0a01004001c6000341e0a0880138c00078289601000698000d0782822014db0001a0a10804001c60003414111100448c000683c146f2b0018000d0787822010030001a0f0514000076
  | 6, 0, 8 => 0x3422010005438c000782822000f8698000a0888802130030001a0f25804001560028c1e0a0880400c000683c14020007d8000d2884402000e30001e0a0995800076000341e0a108003ec003e9f02201000558000f0504426a20030001a0f0504400a160003c5e0a088044ec000683c1411500918000d078453e010030001a0f0880400546
  | 6, 0, 9 => 0x341e0a0880558c000683c14ab0007d8000f3084402270d3001260f0500400296000341e0a0894048c004b0282243000698000d0794422000fb0001a0f0880554a96000341e110089d50c000782822a0098018002f0504402000e30001a0f5380400a660003c0213000a42ac005283c2201002918000d0782822011230001e0a088042c006
  | 6, 0, 10 => 0x341e0a08ad800c00068282201002d58000d0502022000fb0001a0f0d844020060003c1411282d000c000683c14b300ac9800b10504402000e30001ab00504402af60003c5e0a088003ec002d03cb201000558000d079ac780014b0001e0a32958001a60003c1411008ac34c00570642201000718000a08804001c56b0001a0f088003e156
  | 6, 0, 11 => 0x3c22011205434c00079845e110089d8000d078297601003001620f05044001f60003c14110980174c000683cca56000558000f0504426561230001a0f08804561560003c14110994000c000683c04010009d800ae0786422000fb0001e0a088003ead6000341e0a0880572c000683c141100ae1800b70782822130030001a960890c00156
  | 6, 0, 12 => 0x341e0a6095800c003883c1411008018000d1e8282201123001260f050442c006000341e11600f000c00078280200148698000d0782822bf0030001e2f08804002760003414112e88038c0007828b6010981d800965882822430030001a0f0504400be6002b81e190880456c005e83c1411008758009a07828021d14b0001a0f5e01402006
  | 6, 0, 13 => 0x3454110080190c003b03c14110007d8000d0782822a00030001a0f0080052156000341411008018ec00078298c11008018000f3584478000d30001a0f0515800c56000341e510080052c000683c141100b11800c3078282201003000f20f05044022460002822670080038c0006b08140c008018007d0782822a00030001a0a0d83002006
  | 6, 0, 14 => 0x359a0a0880400c00068281001000a5800480782826560030001a0f0500400cc6000341ecb0880400c0006920140c0007d80085078282213123001260f08804001560003c5e0a0080052c000683c14ca2b0018000f05044ce000fb000000d03014020050002822010989038c00078281211008918003d0504402130030001e190880400c96
  | 6, 0, 15 => 0x25c7a0a0880400c000683c22320007d8000d0782822500030001a0f08b4400d060003c14050995800c0007828e0112b001800b107828020014b0001a0f050459e0060003c141100890b8c000782822131207d8000f0504402131db0001e0a0884d9c0060003414000f8a438c005703c3201000a58000f05004002956b0001a1119004001c6
  | 6, 1, 0 => 0x3ca2110080034c000782822132b0018000d0f04402000e30001a0f05354020060003414250080052c000683c145b0081d800d40782822010030001e9705044023b60003c145900801a6c000683c14111c0918009a07844021d0ab0001a1b0880486006000353a060280400c00078280401000698000f0508402000d30001a0f0534802006
  | 6, 1, 1 => 0x3c14111c04c00c000683db2110080180000078bc220113a800e20f05044481f6000341e0a00801b0c000683c141100b5d800d60782822010030001e11008002a1a60003c141121800b8c00078282278098018000d07828b65003b000000d1500802005000341e02008002ac000683c145d100a58000d0302822000fb0001a0f1080400156
  | 6, 1, 2 => 0x3414110089038c0007828220109b818000d0504402006fb0001a0f0537802006000341e0a2580448c00051c02201000718000a088003e1c0d3000fa7c05044022460003c14670080052c000683c14dd0081d8000a0404402000d3001b80f0504402246000341edb0880400c006d03c1411098018000d0787822000fb0001a4e15044001f6
  | 6, 1, 3 => 0x341e0a088903ec0006a1014114107d8000d0782822011db0001a0f7204402006000341e320080052c0006844001f0a8718000f08804001556b0001e0a38044001f60003c141100801c6c000683dc411008018000d0404402000ab0001e0a0084c482960003c5e11008002ac000683dc2110089d8000d0414422010030001a0f4e81402246
  | 6, 1, 4 => 0x352c0a0890c48c000003c14110b00141e0a0884cac0013b8001a0a0600400e860003dce0a0884c00c000683c145d108818000d610a822010030015c0f05044700060003436110080038c0007a740a01098018000a0880426000e3000b40f05164022460003c144b0084c00c005883c2201000558000f05044260072b0001ae60504400e56
  | 6, 1, 5 => 0x3c145b048040ec004b8282201000718000f4b82896010030001e0a33884020060003c141100bb000c00078282643000a58000d0786c22000fb0001e0a0884c001f6000340c0a0080052c000683c14652b0918000d07bac0a010030001e0a08974401a60003c14653815800c000683c0a01003a98005a07829d2010030001e0a04844a0006
  | 6, 1, 6 => 0x341e1100801e0c00078282201098ad8000d078282238003000f80a0880400ef60003c14112ca8000c000683cc211008b98000f30844021313b0001a0f77044020060003c141e088043ac000683c22017689d800480503002000d30012c0a0884c860060003c14116004c00c000683c3c01000a58000d270a8020014b0001a0f0897440156
  | 6, 1, 7 => 0x3c14700080052c0007828001f148698000d07828220179b0001a0f0504402e06000347a0a0880476c00078446401000698000f08bc802130030001a4806004001560003c2267008002ac000683c6421008018000f4b82822000fb000e20a08804001c6000001a1b0600400a000500400290e0698000f0519426560030001a0f05045e2006
  | 6, 1, 8 => 0x2681e1e088043ac007d03c1411008018000d07828ac007cb001260f0504402246000341e1100801f0c000682822220007d8000d07828b6017bb0001e110084c48156000341e0a0089052c000683c14f6008018000d0782822f50030001a0a08a80001c600035080a00a0852c000683c1401003d18000d0080052150e3000e20f05044001f6
  | 6, 1, 9 => 0x341e1b0080052c00078280213000a58000d0782823030030001e0a088043b026001681e0a2ca8000c000683c22010002d8000d07a740a010030001a0f08c0402276000341f00088044ec000683cd6111e091800060504402000d30001a0f0512c02006000341eff08801fcc000683c001f148558000d0784402007eb0001afc0880400fb6
  | 6, 1, 10 => 0x1f41e0a0880456c00079ac22131e0018000f0884c86000ab002120f0504402006000341f08088044ec00069881411008018000d0304402000ab0001a0f05044001f60003c060a0880400c000683e0e1100c198000f0f04402000d30001a0f82844020060013854110080034c00069385402008018000d0782822018230001a0a08940001c6
  | 6, 1, 11 => 0x1681e0a088e000c00420282201410698000d078280401123000220100054381a6000341e0a1080448c000683c14652b0018000d07828220115b000141109958001c6000341e61088044ec0007a5c1401000a58000d0516c02070e30001a0f05045802060003c3c11008003ac0007828225d338818000d07828230a0030001a0f0d804ac006
  | 6, 1, 12 => 0x3ce011008002ac000683ca211008918000f088003e150d30001a0a1100400296000341e11008021cc000683d3a01000d58000f05044ac002e30001a0f08bc802006000341e112e8c840c00079ad2e111e0018000f05064220115b000e20f0500400296000341e0a2d81c3ec008683c1411008018000d07828030c85b0001e0a08804481a6
  | 6, 1, 13 => 0x341e0a08c5628c000683c141189c498000f1782822011230001b1105044020060003c36110080034c0007844ce32008018000d030440a010030001a0f05280002960003c14020084c00c00078282213880018000d07828220187b0001a0f08804481560003c14210084c00c000683c0c05008018000d4204402820ab0001a3d0512c02006
  | 6, 1, 14 => 0x2812110080038c0007844021300055800ae0794822010030001a0f0500400296002381e0a0880400c000683c14118c0018000d05044481f0e30001e0a08804011760003ca2110084c00c005703c3211008918000f05044022456b0001a3d05044001f6000341411008ec38c000683c1516008018000d0782896011db0001a0a0404402246
  | 6, 1, 15 => 0x2822130007c38c000782812110007d8000d07828020019b0001e0a0884c00906000341e6b088f000c00050202201098018000d07828223b0fb0001a0f05044021860003c231b008002ac00078282201004698000d07828a00014b0010a0a0884c001c6001e41e0a088003ec005883c1411008918000d078bc220113b0001e0a0880401196
  | 6, 2, 0 => 0x3414111c00038c0007828f013000a58000f0c844020015b0001a0f05044031f60003c1411001703ec008f03c14110007d8000f0504cac0014b0001a2a08808020060002822220080034c003e9f014111c001800000787822010ea8001a0f0547400ba60003d2e11008002ac00068284421008018000d0784478008e3000141100800b81c6
  | 6, 2, 1 => 0x1c414110007c38c000683c1521008018000f05044ba131030001a0f050080200600034900a0600448c000683c1421008018000d0504486009030017a0f0c844020060003c14113380448c000683c14110b0018000d0782828010030001a1111004001560003c14115000034c003883c220100055800710782822130030001e01000a42a1a6
  | 6, 2, 2 => 0x341e0a008ec52c00068289601000718000d0782a4e010030001a0f088c802246000341f26088044ec000683ca211008018007907828020014b0001a0f05494020060003c14112800034c000683c1411004918000f0504646011230001a0f9104402006000341401120a438c00068f41401000a58000d0782822dd1030001a0f08a8000156
  | 6, 2, 3 => 0x3c145b0081c34c003e9f014110007d8000d07844a0000ab0001a0f05044032a6000280213000a438c00078282213948018000f05024020014b0001a0f28844a0006000353a050080038c000683c14240f8a58000d2406c18010030001a0f0504650006001fc14110990c00c000683c220100055800480503002130030001a6b1e84478006
  | 6, 2, 4 => 0x3c22320084c00c000683d3a050007d8000d05044001f0e30001a0f050040f336004c81e0a0080262c00078282201002b58000f0504426009830001a0f35844783b6000341e0a258003ec000683c1411104bd800710782822009730001e0a08804012d6003e81e0a088003ec0006cb01411008018008507828260014b0001a0f05044bb2b6
  | 6, 2, 5 => 0x1a0f0880401366000340c0a0880448c00068281011280018000d0782802009ab0001e0a0880401346
  | 7, 0, 0 => 0x34d63d0504402007000341f070504402007000341e0a088003f2e700035840f0504402007000341e9d0880400157000341e0a0d84402007000341e0a7084402007000341e0a0880401377001f41a0a08804001c7002101e0a0880426007000349c0f0880400277000341e0a0880401027002b81a0f05044001f700001620f05044020060003414112e804001c7001c41a0f05044001f7
  | 7, 0, 1 => 0x341e6b05044023b7000341e0a08804013c7000341e0a0084c00297000341e0a9d84402007002b81a0f05044022b7002681a0f0504402247004e81a0f0504402007001f41a0f05044001f7000341e0a088040139700036700f0504402007000341e0a08974001f70003c1411008004e1a7000341411008f0001c700034900a08804001c7000341e0a0095800077000341e0a0880544007
  | 7, 0, 2 => 0x3c145b08804001a7000341e0a08804013e7000352c0f0504402247000341e0a08801041f7000341e0a0880448297000341e0a9e84402007000341e610504402247000341e11008004e157000349c0f0500400297000001a0f05044ba206000341e0a088f0001f700034900f05044001f7000341e11008002ad0700034141908804001c700034141102804001c7000341e0a0880540007
  | 7, 0, 3 => 0x341e0a08804a00070003c1411008000e1a700035080a0880400827000341e0a0892c02007000001a480503002006000341e0a0880401337000341e0a5e04402007002dc1a0f0504402007000001e0a0899c02006000341e0a088040114700036800f0504402007000341e0a0c844001f70003c141106004001a7000341e0a08814001f7000341e0a9f84402007002681e0a0880426007
  | 7, 0, 4 => 0x341e5b0880400157000341e0a0080052157000341e0a08804481a700036820f05044020070003c14110084c00297000001a0a00800521c60003cc20a0880426007000341e0a0880618007000341e0a0880400ba7000341e5b2884402007000341e0a08804ac247000341e9d0881402007000341e0a08805da007000341e0a0880400c97000341e0a0880400247000341e0a0880440247
  | 7, 0, 5 => 0x3c14110084cac0070003c14110084c00207000341e0a088043a24700036860f0504402007001681e0a0896402007000001a0f050003e29600034145b0404402007000341e0a0880400fe7000341e11008000e157000001a0f088c802006000341e11008f000277002b81a0f0500400297002581e0a088042600700036840f0504402007000001e0a0880426246000341e110600400157
  | 7, 0, 6 => 0x34900f0500400297000341e0a08804488a7000341e0a32844ac007000341e0a0880401127001381e0a08804001a70003e8c0a0880426007000349c0f0500802007001f41a0f0500400297005141a0f0504402007000341f440504402007000341e190880400277000341e0a2e80400297002941a0f0504402007000341e11028040027700035080f0504402007000341e11008002aa47
  | 7, 0, 7 => 0x1a4e1504402006000349c0f0880400157000341e0a08804012b7000341e6b0512c0200700036940f0504402007000341e0a00801042970003c1411a480426007000341e110084c00157000341e0a08c0402007000341e0a0880401487000341f000504402007000341f470504402007001681a0a08804001c7000001e0a0884c86006000341e0a008f000297000001a060504402006
  | 7, 0, 8 => 0x341e0a08804481f7000341e0a088059c0070003c1411008002a1a7002681a0f0504402007000341f080504402007000341e0a08804014c700000141100800381a6001681a0f05044001f7000341e0a08804014b700034900f05004ac007002141a0f0504402247000341e0a0c8040029700034d60a08804001c7000341e0a02804002970024c1a0f0504402007000001a0f0f04402006
  | 7, 0, 9 => 0x341e0a0880400297000001a11008002a1c6000341e0a2e884020070022c1a0f0504402247000001e0a3804402006000001e0a088003e1a6000341e610504402007002141e0a08804260070053c1a0f0504402007005381a0f0504402007000341e0a0880400e87000341e0a02804ac007000353a060504402007002b81e0a08804001a7000341e6b05044001f7000369a0f0504402007
  | 7, 0, 10 => 0x341e0a08804ac007001201e0a08804001a7000341e0a0880400207000341e0a8e84402007000001a0f088003e156000341e0a0080052a6700035600f05044022470003c14110084c001f7001f41e0a08804001a7002b81a0f088040015700034146508804001c7000352c0f05044020070003c14112e804001a7000001a0f0504402246000341e0a08806a0007000001a840504402826
  | 7, 0, 11 => 0x1a0f0d844020060003c141100801041a7001f41a0f08804001570003c146f0880426007000001e0a0880426006001f41e0a08804001d7000341e11688040015700036a20f0504402007000341e0a3684402007000341e0a0890c001f7000341e0a089e002007000341e0a32844001f7000341e112e8040015700034c80f05004002970003414112c804001c70003c1411008f0001a7
  | 7, 0, 12 => 0x5541a0f0504402007000341e0a5984402247000341e0a08d2402007000341e0a0880448b27000341e0a0880401547000341e11008f000157000341e0aa984402007000341e0aa90440200700034900f0880400157000341e9d0504402247000341e0a08964001f7003681a0f0504402007000341e0a08804007770003c141102804001a7000341f460504402007000341e0a0880470007
  | 7, 0, 13 => 0x341e0a08808020070003414110080039597000341e6b0500400297000341e0a0888402007000001e970504402006000341e190880400157000341f580504402007000341e110280400157001c41e0a08804001f700036ae0f0504402007004c81a0f0500400297000341e0a2d80400077000341e750880400157000341e110080104157000341f560504402007001681a0f0500400297
  | 7, 0, 14 => 0x341ea705004002970056c1a0f05044020070683c14110095800278000341eff0504402007000001a0a0888802006002141a0f0504402007000341eeb0504402007000341f5a0504402007000341e0a0880448af7000341e0a0880400ea700000e20f0504402006000001e0a00800521a6000341e0a088044e247000341e0a08804010b70003d3a0a0880426007000341e0a0880400ad7
  | 7, 0, 15 => 0x341e0a08804003b7000341e0a08804015d7000341e1100aa800157000341e0a15044001f7000341e0a0883002247000341e0a2d84402247000341e0a088003e1c7000341e0a0090c00297000341e0a3280400297000341e0a08804001f7000341e0a08804002e7000001a0f05045400060003c14110084c00277000001a0f0080052156005701a0f050440200700034141100800481c7
  | 7, 1, 0 => 0x5781a0f050440200700035080a08804001c7001681e0a08804001a7000341e0a3784402007000001a0f0504402006000341e0a2c80400297000341e11008002a747000341e0a088040e247000352c0a0880486007000341e0a08b0002007000341e0a0880400a97000341e0a088003eba70022c1a0f0504402007000341e0a08800481f7000341e7c05044001f70003c14112e99c02007
  | 7, 1, 1 => 0x3c14110084c00077001681a0f088040015700035080f05044001f7000341f2605044020070057c1a0f0504402007000341e112e8c8020070003cd60a08804001a7000341e0a088003efe70003c141106004260070003c145b0880426007000341e0a0880401207000001a0f05044a000600035600f050440200700035f80f0880400157000341e9d0501402007000341e0a32804ac007
  | 7, 1, 2 => 0x341e0a0880400b27000341e61050440227700034141100800394b7000341f620504402007000349c0f0504402247000341e0a08d8402007000001e0a0884cac006001fc1e0a0880426007000341e9d0504402007000341e6b0880400157000341f600504402007000341e0a088003f127000001a0f0516c02076000341e0a0880426247000341e0a08958002070003414110080039487
  | 7, 1, 3 => 0x341e0a088044e207001381e0a088042600700034c20a08804001c7000341e0a1500400297000341e0a0880400d07000341e0a00800521c7000341e0a08804016470058c1a0f050440200700034900a0883002007000341e0a08c54022470003c14110090c001a70003c146508804001a7002681a0a08804001c700034141100800394c7000341e0a5984402007000001e11008002a1a6
  | 7, 1, 4 => 0x341e6b0880478007000341e0a0880448157000341e110090c00157000341e650880400157000352c0a08804001c7000341e0a0880449067000341e0a0884c86007000001a0a08804481c6000341e0a00c3000297000001a3d0504402006000341e0a0601402007000341e0a0080048297000341e7c050040029700034141100800521c7002681a0f05044001f7000341e0a0880400277
  | 7, 1, 5 => 0x1e0a048440200600034141100800381a7000352c0f05044001f7000341e0a088043a277000001a0f05044481f600034141100958001c700034141100800401c7000001a0f05044023b6000341e112c80400157000341f670504402007000341e0a088003e297000341e6105044001f7002b81a0f050440224700000f20f050440200600036cc0f0504402007000341e0a08d9402007
  | 7, 1, 6 => 0x341e0a088003e1a7000341e0a0880400077000341e0a2d844a0007000341e0a08b0402007000341e0a08958001f7002b81e0a0880426007000341e0a08800401f7000341e0a8e844001f7001f41a0f05044022470003c141100800353c7000010a0f05044260060003c14110084c00157000341e0a2d84402007000341e0a089740224700035080f05004002970000014110084c001c6
  | 7, 1, 7 => 0x341e61088040027700034fe0f0504402007000341e0a08805042470003c14112e80426007000341e0a0880620007000341e0a0880400c57000341e0a0880626007000341e6b0504478007000001e0a08804005c600036d40f0504402007000001e0a0884c001f6000341e0a0880478247005a41a0f050440200700034900f0504402247000341411008003a1c7000341e0ab404402007
  | 7, 1, 8 => 0x36de0f05044020070003c141100800481a7000341e0a29044020070003c141100800356e7000341e0a6504402007000341e0a08db402007000341e0ab6044020070003c142a08804001a7000341e0a08dac02007000341e0a088003a1f7000341e0a0c84402247000341e0a0881402247000341e0a08804002b70003c141100800381a7001f41e0a0880426007000341e0a08b7402007
  | 7, 1, 9 => 0x341e110080048157000341e7c08804001570003c14110280426007000341e2a0880400157000349c0f0504402007002141a0a08804001c7000341e11008002a1c70003c14110084c00827002f41a0f0504402007000341e0a0880400d37002681a0f0500400297000341e0ab80440200700034900f0d844020070003c14110084c78007001201e0a0880426007000001a0f0504470006
  | 7, 1, 10 => 0x341e0a0080053317000341eff05044001f7002141a0f05044001f7000341e0a0880401737000341e0a08c5402007000352c0f0500400297000341411008003e1c7000001a0f0500448296002101e0a08804001a7000341f720504402007000341e0a0880400907000341e0a088003ee57000341e0a08804012f700000e20f05044001f6000341e0a0880401717000341e610500400297
  | 7, 1, 11 => 0x341e0a0880400157002941a0f0880400157000341e0a0880401067000001a0f4e8140200600035080f0880400157000001a0a08804001c6000341e0a0095800297000341e0a0080040297000341e0a2884402007000001a0f0512c02006005d01a0f05044020070003414112e8880200700035cc0f0504402007001f55c0f0504402007000341e0a0880400ef700000fa7c0504402006
  | 7, 1, 12 => 0x2681e0a08804001a700000b40f0516402006000341e2a0881402007000341e0a008003a297002b81e0a0c8440200700036ee0f0504402007005d81a0f0504402007000001a0f05044001f6000341e0a0080052777000341e0a08dd4020070003c145b0484402007002b81a0f0504402007000001e0a0084c00296001c41a0f0504402007000341e0a3c00400297000341e0a00800521a7
  | 7, 1, 13 => 0x341e0a00800530b7000341e0a0880478007000001a0f05194ac00600034900f05044020070003cc20a08804001a7000001a0f05044022b6000341e6b0504402247000001a0f3084402276000353a0a08804001c7000341e0a0880400a87000001a960504486006001f41a0f0504402007000341e0a08b4402007001681a0f0504402247000341e0a0897402007000341e0a0897402207
  | 7, 1, 14 => 0x341e0a0880400f77000341e610880400157002141a0f0500400297000341e0a088140200700036f40f0504402007000341e0a0880652007000341e0a08de402007000341e9d05044001f7005e01a0f0504402007000341e0a3a84402007001681e0a0880426007002581e0a08804001a7000001e0a08804481a6002681a0f08804001570003c141100800521a7002681e0a08804001d7
  | 7, 1, 15 => 0x341e0a088004e1f700036f60f0504402007000341e0a0080052637000341e0a0880486247000341e0a3284402247000341e0a008003e2970003c146538044020070003cc22f0504402007000352c0f0880400157000001a0f0880448156000341e0a0880401307000341411008004e1c7000341e1100800521570003c141100958001a70003cd60a08804260070003c141100800401a7
  | 7, 2, 0 => 0x341e0a08ba4020070003c1465088042600700259620f050440200700034145b08804001c7000341e0a0880400c870003cd6970504402007000001e110084c00156000001a0f0500400296000341e11008002a1a7000341e0a0896402247005f41a0f05044020070003c14110080035547000341f7c0504402007000341e110095800157000341e110080040157000341e0a0884cac007
  | 7, 2, 1 => 0x341e0a0880400357000341e0a0880400747000341e0a0880700007000341e0abf84402007000341e0a088c802007000001a0f358447800600034c80f0504402007000341411008000e1c70003c14110080034ad7000341e11008003a157000341f070504402247000341e0a0880554007000341e0a08804017e7000341e0a0880400a6700001260f05044020060003c14110084c86007
  | 7, 2, 2 => 0x341e11008002afb7000341e0a089f802007000341e0a08c4c001f7000341e9d0500400297000341e0a088000e1f7000341e0a08e0c02007002141e0a08804001a7001e41a0f050440200700035f80f0504402007001f4b40f0504402007000341e0a2d8440207700037040f0504402007001681a0f0504540007000341e0a08830001f7000341e0a2d844001f7000341e0ac084402007
  | 7, 2, 3 => 0x3c141100800355d7000341e6b0504402007000341e0a0880449147000341e0a089740020700034900a0880486007000341e8f0504402007002141a0f0880400157000341f850504402007000341e0a08e1002007004c81a0f05044020070003414110084c001c70003c1411008003e1a700001340f05044021d6000341e880504402007000341e0a0880400f97001681a0f0504402007
  | 7, 2, 4 => 0x341e0ac404402007000341e0a0884c001f7000341e7c0504402247000001e0a08804001a6000341e0a008004e2970003414110080039717000001a0f0500802006000341e0a08804011c7000341e0a1504402247000341e0a0880401877000370c0f0504402007000341e0a0f04402007000349c0a1504402007000001a0f0508402006000341e0a08804481c7000349c0a08804001c7
  | 7, 2, 5 => 0x35080f0504402247000341411008002a1c70003c14110084c00247000341e0a08804018b70003c142a0880426007000001a0f0880400156000341ea705044020070003c14110084c001c7000341e11008002aa97000341e0ac504402007000001a0f2884402006000341e0a08804006a7000349c0f05044001f7001f41a0f0504470007000341e0a0880401897000341e11008003e157
  | 7, 2, 6 => 0x341e0a008000e297000341e0a08804018e7000001a0a088003e1c6000015c0f0c84402006000001e0a0880400ad6000341e0a088071a007000341e0ac604402007002681a0f0f044020070003d3a0a08804001a700035cc0f05044001f7000001a0a0404402006002b81a0a08804001c7000341e0a0600400297000341e0a2d80400297000001e2f0504402006000341e0a3284402007
  | 7, 2, 7 => 0x37200f0504402007000341e0a088003e157000341e0a0880400817000341e0ac784402007
  | 8, 0, 0 => 0x428341e0a0880400e0d07828220100075c000f0504402130030341e0a08804001a70683c14110095800e0d07828220100081c1a960782822010038001a0f05044022460683c14110080052e0d07984141100801d340d078282201003835080f05044020070683c14110080048e0d079f0141100801c1a0f050a822010038341e0a08804001c7
  | 8, 0, 1 => 0x69201e0a0880400e7d0683c141100801c1a0f05044ba010038001a0f05044001f6570341e0a0880400e0d07828220100055c000d0504402000e30349c0f05044020070683c14110084c00e0d0782822010001dc1a0f0504418010038341e0a2d844020070683c1411008004ee0d07a74141100801c000d0782822010030341e0a08804001f7
  | 8, 0, 2 => 0x683c14112c80400e0d07828220121801c1a0f0519422010038001a0f08804001560003c14110080034c0d079ac141100801cb40d0782822010038001a0f05004002960683c14190880400e0d07828220500801c1a0f0504402004138341e0a0880478007
  | 9, 0, 0 => 0x1a0f0504402006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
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
  | 0, 0 => 0x18000c060003a000000000000000000000000000000000000000000000000003fc0000ff00000000000000000000000000000000000000000000000000000003003000c007800000000000000000000000000000000000000000000000000000c30c723000000000000000000000000000000000000000000000000000000003e30c72f8000000000000000000000000000000000000000000000000000000031c3000c707800000000000000000000000000000000000000000000000000000c30c7230f773d00000000000000000000000000000000000000000000000000018c38d06e87fb
  | 0, 1 => 0x3ffc000fff800000000000000000000000000000000000000000000000000000020c3f1080f0fc000000000000000000000000000000000000000000000000003ffffff00000000000000000000000000000000000000000000000000000000031c0000c7000000000000000000000000000000000000000000000000000000001fcfff07f87ff000000000000000000000000000000000000000000000000003e03f80f807fc00000000000000000000000000000000000000000000000000031cf3fd00000000000000000000000000000000000000000000000000000000031cc000c7e8000
  | 0, 2 => 0x3e0007ff80003f000000000000000000000000000000000000000000000000000c30c7200000000000000000000000000000000000000000000000000000000001fc07f07f803f000000000000000000000000000000000000000000000000000000070000703c000000000000000000000000000000000000000000000000000c30c72000000000000000000000000000000000000000000000000000000000304f3f1c1effc50000000000000000000000000000000000000000000000000031c307cc70783e000000000000000000000000000000000000000000000000000c3338d30f08c2
  | 0, 3 => 0x33cf38dcf088c2000000000000000000000000000000000000000000000000003e03f8000007c000000000000000000000000000000000000000000000000000018c38d0000000000000000000000000000000000000000000000000000000000003fff0007fff000000000000000000000000000000000000000000000000003e03000f807800000000000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000003e03f800000000000000000000000000000000000000000000000000000000003e73c72ffff83f
  | 0, 4 => 0x38000007c00000000000000000000000000000000000000000000000000031c307c38f87c1000000000000000000000000000000000000000000000000000e3c00038f8000000000000000000000000000000000000000000000000000003e73c72f917804000000000000000000000000000000000000000000000000000dccc0d370f702000000000000000000000000000000000000000000000000000dbc00036f800000000000000000000000000000000000000000000000000000018007c060703e00000000000000000000000000000000000000000000000000000000000e0739
  | 0, 5 => 0x3f8ff8d0000000000000000000000000000000000000000000000000000000003fffc7fffff83f000000000000000000000000000000000000000000000000000fb0c0e3e1003a00000000000000000000000000000000000000000000000000003ffff00fffff00000000000000000000000000000000000000000000000000018c38d00007c0000000000000000000000000000000000000000000000000003e00000f800000000000000000000000000000000000000000000000000000000e3cf8338f87c100000000000000000000000000000000000000000000000000318f38d0000000
  | 0, 6 => 0xd8cf8d0000000000000000000000000000000000000000000000000000000000fc0ffc3f007fe000000000000000000000000000000000000000000000000000ffcfff3ff87ff00000000000000000000000000000000000000000000000000018fc7206ef804000000000000000000000000000000000000000000000000000e3cfff38f87ff000000000000000000000000000000000000000000000000000c00f8030077c00000000000000000000000000000000000000000000000000033cf38dfffffff000000000000000000000000000000000000000000000000000c00c000000000
  | 0, 7 => 0xc3000030f000000000000000000000000000000000000000000000000000000018c38df917804000000000000000000000000000000000000000000000000003e30000f8f0000000000000000000000000000000000000000000000000000000c00c00300770000000000000000000000000000000000000000000000000000000038000e07f9000000000000000000000000000000000000000000000000003ffc0000007fff000000000000000000000000000000000000000000000000003ffc000f800000000000000000000000000000000000000000000000000000000c30c7230f0000
  | 0, 8 => 0x3f8fc0dfeef83b000000000000000000000000000000000000000000000000003243000c9e0f3900000000000000000000000000000000000000000000000000303f003c0ff801000000000000000000000000000000000000000000000000000c3000030f00000000000000000000000000000000000000000000000000000031c0f83c7007c1000000000000000000000000000000000000000000000000000070072fffffff0000000000000000000000000000000000000000000000000032333f2c8f08fd
  | 0, 9 => 0xdbcfff361f0c6000000000000000000000000000000000000000000000000003ffff80fffffc00000000000000000000000000000000000000000000000000000703f201107c4000000000000000000000000000000000000000000000000003df3c0ef7f0f03000000000000000000000000000000000000000000000000003003070c00783c000000000000000000000000000000000000000000000000003e03f8007f803f0000000000000000000000000000000000000000000000000031c0000c700000000000000000000000000000000000000000000000000000003fff07cffff83e
  | 0, 10 => 0x3ffffffff00000000000000000000000000000000000000000000000000000000000070000703c000000000000000000000000000000000000000000000000003e03f8000000000000000000000000000000000000000000000000000000000001fc07fffff83f000000000000000000000000000000000000000000000000000c30c72cf088c2000000000000000000000000000000000000000000000000003e03f80f800000000000000000000000000000000000000000000000000000003003380c007fc000000000000000000000000000000000000000000000000000000007000e773d
  | 0, 11 => 0x3ff20007ffd000000000000000000000000000000000000000000000000000e30c7238f773d000000000000000000000000000000000000000000000000000dbcfff36ff7ff0000000000000000000000000000000000000000000000000033cf38dfffffff0000000000000000000000000000000000000000000000000031cf3fdc7effff000000000000000000000000000000000000000000000000003ffffffc70783e0000000000000000000000000000000000000000000000000031c307c0000000000000000000000000000000000000000000000000000000003e00000f800000
  | 0, 12 => 0xdbcfff0000000000000000000000000000000000000000000000000000000000c30c0030f7739000000000000000000000000000000000000000000000000003df3c7ef7f7f3f000000000000000000000000000000000000000000000000003ffcf83fff87c1000000000000000000000000000000000000000000000000000e3c00038f8000000000000000000000000000000000000000000000000000003fff00cfff8802000000000000000000000000000000000000000000000000003f8ff8dfeefffb00000000000000000000000000000000000000000000000000018038c06e07fb
  | 0, 13 => 0x3df3c7ec70783e0000000000000000000000000000000000000000000000000031c300cc70783a0000000000000000000000000000000000000000000000000031c307cc7e7f3f000000000000000000000000000000000000000000000000003ffc00dfff8002000000000000000000000000000000000000000000000000003e33ff2f8f7ffd0000000000000000000000000000000000000000000000000033ff3ffcff88ff0000000000000000000000000000000000000000000000000031c307cc00783c000000000000000000000000000000000000000000000000003ffc003fff8001
  | 0, 14 => 0xc30c0230f0701000000000000000000000000000000000000000000000000003ffffff06080c20000000000000000000000000000000000000000000000000031ff07fc7ff83f0000000000000000000000000000000000000000000000000001c007c070003e0000000000000000000000000000000000000000000000000033cf38dcf08000000000000000000000000000000000000000000000000000000ffcc7f3ff803f000000000000000000000000000000000000000000000000003ffffffcf088c2000000000000000000000000000000000000000000000000003df3c7e0000000
  | 0, 15 => 0x3ffcc72fff80000000000000000000000000000000000000000000000000000031c307c000703c000000000000000000000000000000000000000000000000003fffffffff8000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000000000000f8f7ffd000000000000000000000000000000000000000000000000003e7ff83f9f8fc1000000000000000000000000000000000000000000000000003fffffff800000000000000000000000000000000000000000000000000000000e3cff338ff7fd
  | 1, 0 => 0xc7effff000000000000000000000000000000000000000000000000003e00f80f8077c0000000000000000000000000000000000000000000000000003ffffff30f773d000000000000000000000000000000000000000000000000003ffc38dfff87fb000000000000000000000000000000000000000000000000003e03f8030077c000000000000000000000000000000000000000000000000000018c00006e8000000000000000000000000000000000000000000000000000000003c720007804000000000000000000000000000000000000000000000000000e3cff30000000
  | 1, 1 => 0x3fc307cff0783e000000000000000000000000000000000000000000000000003ffffffc700802000000000000000000000000000000000000000000000000003ffffffc900800000000000000000000000000000000000000000000000000000c30c7230f0739000000000000000000000000000000000000000000000000003fffffff917804000000000000000000000000000000000000000000000000003e73c720000000000000000000000000000000000000000000000000000000003e03380f807fc0000000000000000000000000000000000000000000000000003e03ff0f807ffc
  | 1, 2 => 0x3e33ff20000000000000000000000000000000000000000000000000000000003ffcc72ffff73d000000000000000000000000000000000000000000000000003e03f83f807fc10000000000000000000000000000000000000000000000000031c307cc707800000000000000000000000000000000000000000000000000003ffffffc7000000000000000000000000000000000000000000000000000000033cf38dc700802000000000000000000000000000000000000000000000000003e73f80f917fc0000000000000000000000000000000000000000000000000003ffff8ffff8fc3
  | 1, 3 => 0x38000077c0000000000000000000000000000000000000000000000000003e03f80f917fc4000000000000000000000000000000000000000000000000003fc3ffcff07ffe0000000000000000000000000000000000000000000000000033cf38dcf0ffff000000000000000000000000000000000000000000000000003e73c72f807800000000000000000000000000000000000000000000000000003ffffff06e87fb000000000000000000000000000000000000000000000000003c03f80f007fc0000000000000000000000000000000000000000000000000000c00c7030e773d
  | 1, 4 => 0x3e3ff83f8fffc1000000000000000000000000000000000000000000000000000e00f8038007c0000000000000000000000000000000000000000000000000003ffffff07f803f0000000000000000000000000000000000000000000000000001fc07f0000000000000000000000000000000000000000000000000000000003ffffff0110004000000000000000000000000000000000000000000000000000c30c0030f77000000000000000000000000000000000000000000000000000031cf38dc7088c2000000000000000000000000000000000000000000000000000c30c72000703c
  | 1, 5 => 0x3e70000f910000000000000000000000000000000000000000000000000000003fffffff807fc000000000000000000000000000000000000000000000000000000000030f773d00000000000000000000000000000000000000000000000000018c00c06e873b0000000000000000000000000000000000000000000000000033cf07ccf0f83e0000000000000000000000000000000000000000000000000001fc3ff07f87ff00000000000000000000000000000000000000000000000000018c00d06e803b0000000000000000000000000000000000000000000000000000700720110004
  | 1, 6 => 0x3ffffff30f0000000000000000000000000000000000000000000000000000000c30c7230f773d000000000000000000000000000000000000000000000000000000fff00077ff0000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000003ff3c7eff1783e000000000000000000000000000000000000000000000000003043070c107804000000000000000000000000000000000000000000000000003ffcc720000000000000000000000000000000000000000000000000000000003fffc72ffff804
  | 1, 7 => 0xc30c7230f703c0000000000000000000000000000000000000000000000000033cf38dfff8fc3000000000000000000000000000000000000000000000000003ffffff00007c00000000000000000000000000000000000000000000000000031c33fcc707ffe00000000000000000000000000000000000000000000000000318307cc60783e0000000000000000000000000000000000000000000000000031c300cc700802000000000000000000000000000000000000000000000000003e33c72f8178040000000000000000000000000000000000000000000000000001cc38d07e87fb
  | 1, 8 => 0x33fd0007fff000000000000000000000000000000000000000000000000003df0c72c70000000000000000000000000000000000000000000000000000000020c38108080c000000000000000000000000000000000000000000000000000018c38d06e803a000000000000000000000000000000000000000000000000003ffffff08080c0000000000000000000000000000000000000000000000000003fff000ffff800000000000000000000000000000000000000000000000000000db0c7e36f773f000000000000000000000000000000000000000000000000000c30ff230f77fd
  | 1, 9 => 0x70000703c000000000000000000000000000000000000000000000000000c00c70300773c000000000000000000000000000000000000000000000000003fff000fff8800000000000000000000000000000000000000000000000000000e3cf8038f87c000000000000000000000000000000000000000000000000000300338000007c0000000000000000000000000000000000000000000000000003c33c72f0f7f3d00000000000000000000000000000000000000000000000000000000007f803f00000000000000000000000000000000000000000000000000000007f000003f
  | 1, 10 => 0x18c38d06e87c0000000000000000000000000000000000000000000000000003ffffff00008c20000000000000000000000000000000000000000000000000031c307c060703e000000000000000000000000000000000000000000000000003ffffff070800200000000000000000000000000000000000000000000000000000000038f87c10000000000000000000000000000000000000000000000000031c3070c70783c000000000000000000000000000000000000000000000000000dfcc7f37ff73f00000000000000000000000000000000000000000000000000003007200f003d
  | 1, 11 => 0x3ffc0007ffe000000000000000000000000000000000000000000000000003003000c00780000000000000000000000000000000000000000000000000000018c3fd06ef7ff000000000000000000000000000000000000000000000000003fffffff910000000000000000000000000000000000000000000000000000003e03f80f8007c0000000000000000000000000000000000000000000000000003ffffff000703c000000000000000000000000000000000000000000000000003e43f80f907fc0000000000000000000000000000000000000000000000000000ffcf8f3ff87c3
  | 1, 12 => 0x3ffc00030f0000000000000000000000000000000000000000000000000000003fff38dfff88c20000000000000000000000000000000000000000000000000033cc000cf08000000000000000000000000000000000000000000000000000003e33f82f817fc0000000000000000000000000000000000000000000000000000000000f7f7f3f000000000000000000000000000000000000000000000000003e03f80f80780000000000000000000000000000000000000000000000000000318f38dc6efffb00000000000000000000000000000000000000000000000000000038000007c0
  | 1, 13 => 0x7fff000000000000000000000000000000000000000000000000003e03f80c007fc0000000000000000000000000000000000000000000000000000c00c0030e7739000000000000000000000000000000000000000000000000000c30c723000000000000000000000000000000000000000000000000000000003fc3f80ff07fc000000000000000000000000000000000000000000000000000003c00300f80010000000000000000000000000000000000000000000000000031c307cc700000000000000000000000000000000000000000000000000000000000f8300007c1
  | 1, 14 => 0x3e7fff3f9fffc50000000000000000000000000000000000000000000000000031c007cc70703e000000000000000000000000000000000000000000000000000c30c72300773c000000000000000000000000000000000000000000000000000e30f8238f07c100000000000000000000000000000000000000000000000000018c38d07f87ff000000000000000000000000000000000000000000000000000c00f8000007c0000000000000000000000000000000000000000000000000000c30c7230f7fff0000000000000000000000000000000000000000000000000001cc07d07e803f
  | 1, 15 => 0x3fcff8dff0ffc2000000000000000000000000000000000000000000000000003203380c8008c00000000000000000000000000000000000000000000000000033ff07fcff883f000000000000000000000000000000000000000000000000003ffc07ffff803f0000000000000000000000000000000000000000000000000001fc00007f8000000000000000000000000000000000000000000000000000003ffffffc8008c000000000000000000000000000000000000000000000000000018000c06e073b0000000000000000000000000000000000000000000000000001bc07f06f803f
  | 2, 0 => 0x3e73ff2f917fc4000000000000000000000000000000000000000000000000003e03c00f807800000000000000000000000000000000000000000000000000003e03c00f807f0000000000000000000000000000000000000000000000000000018c38d06007fa000000000000000000000000000000000000000000000000000c30c7200e773d000000000000000000000000000000000000000000000000000000000f917804000000000000000000000000000000000000000000000000000d8cf8d36ef7fb000000000000000000000000000000000000000000000000003e03f80f8e7ff9
  | 2, 1 => 0x18c38006e87f90000000000000000000000000000000000000000000000000001fc07c07f803e000000000000000000000000000000000000000000000000003ffffff3810000000000000000000000000000000000000000000000000000000fbcf8f3ef87fb00000000000000000000000000000000000000000000000000000c38100e87c1000000000000000000000000000000000000000000000000000c30c7238ff7fd000000000000000000000000000000000000000000000000003ffffff0000000000000000000000000000000000000000000000000000000003f8ff8d06e87fb
  | 2, 2 => 0x7fffff0000000000000000000000000000000000000000000000000031c307cc70003a000000000000000000000000000000000000000000000000003e73c72f9f7f3d000000000000000000000000000000000000000000000000000c30c7230170040000000000000000000000000000000000000000000000000033cf38dcfe8ffb00000000000000000000000000000000000000000000000000018c38d06080c2000000000000000000000000000000000000000000000000003ffcc02fff8000000000000000000000000000000000000000000000000000000c3000030f0739
  | 2, 3 => 0x18c38d00e07f9000000000000000000000000000000000000000000000000003ffffffcf080000000000000000000000000000000000000000000000000000033cf3fdcf0f8fe0000000000000000000000000000000000000000000000000001cc00d0708002000000000000000000000000000000000000000000000000000dfcc7f000000000000000000000000000000000000000000000000000000000000000038fffff000000000000000000000000000000000000000000000000000000000ffff73d000000000000000000000000000000000000000000000000000c3007030f773d
  | 2, 4 => 0x31c307fc70783f000000000000000000000000000000000000000000000000003f8ff8df807fc00000000000000000000000000000000000000000000000000033c307ccf0783e000000000000000000000000000000000000000000000000003ffff8fff188c2000000000000000000000000000000000000000000000000003e73c720000000000000000000000000000000000000000000000000000000003003000c0078000000000000000000000000000000000000000000000000000031cf07dc70f83e00000000000000000000000000000000000000000000000000000338d00008c2
  | 2, 5 => 0x3243000c9008000000000000000000000000000000000000000000000000000033cf38d0000000000000000000000000000000000000000000000000000000000000000feefffb000000000000000000000000000000000000000000000000003ffc000fff8000000000000000000000000000000000000000000000000000003ffffffff1f8c6000000000000000000000000000000000000000000000000003fffc7fff1f806000000000000000000000000000000000000000000000000000c3007030f703c000000000000000000000000000000000000000000000000000c30c7230f7700
  | 2, 6 => 0x18c38006e87c00000000000000000000000000000000000000000000000000001fc07f06e803b000000000000000000000000000000000000000000000000000c3cf8330f87c100000000000000000000000000000000000000000000000000000000036ff7ff000000000000000000000000000000000000000000000000000e30c023810000000000000000000000000000000000000000000000000000003ffffff38f87c1000000000000000000000000000000000000000000000000000e3cf830000000000000000000000000000000000000000000000000000000000000000cf088c2
  | 2, 7 => 0x3dffffff7fffff00000000000000000000000000000000000000000000000000018c38d00e0739000000000000000000000000000000000000000000000000003df3c7e30f773d00000000000000000000000000000000000000000000000000000000006e87fb0000000000000000000000000000000000000000000000000031cf3fd06e87fb000000000000000000000000000000000000000000000000003ffffffc7effff00000000000000000000000000000000000000000000000000018c38d06e8000000000000000000000000000000000000000000000000000003fff07cc70783e
  | 2, 8 => 0x3e33ff230f773d000000000000000000000000000000000000000000000000003e33ff2f807fc0000000000000000000000000000000000000000000000000003ffffff3007700000000000000000000000000000000000000000000000000003e33f80f8f7fc0000000000000000000000000000000000000000000000000003ffc070ffff03c000000000000000000000000000000000000000000000000003fff3fdfffffff000000000000000000000000000000000000000000000000003ffff80f807fc0000000000000000000000000000000000000000000000000003ffc38dfff8000
  | 2, 9 => 0x3ffffff06e8000000000000000000000000000000000000000000000000000003fffffffffffc0000000000000000000000000000000000000000000000000003ffc380fff87c000000000000000000000000000000000000000000000000000000038d00007fb000000000000000000000000000000000000000000000000000003f800007fc0000000000000000000000000000000000000000000000000003ffc000fff8739000000000000000000000000000000000000000000000000000dbcfff06e87fb000000000000000000000000000000000000000000000000000000c72000773d
  | 2, 10 => 0x3ffff8dffffffb000000000000000000000000000000000000000000000000003fbfffffefffff000000000000000000000000000000000000000000000000003ffffff060003a000000000000000000000000000000000000000000000000000000000f807fc0000000000000000000000000000000000000000000000000003df0c72f7f773d0000000000000000000000000000000000000000000000000031cc38dc7e87fb000000000000000000000000000000000000000000000000003ffc00cfff803a000000000000000000000000000000000000000000000000000c30c723007700
  | 2, 11 => 0x3ffffffc007800000000000000000000000000000000000000000000000000003fffffffff87fb000000000000000000000000000000000000000000000000000000000c70783e000000000000000000000000000000000000000000000000003ffffff36ff7ff000000000000000000000000000000000000000000000000003ffffff00e0739000000000000000000000000000000000000000000000000003fcfffdffeffff000000000000000000000000000000000000000000000000000003fff0000000000000000000000000000000000000000000000000000000003f8c38dfee87fb
  | 2, 12 => 0x3fc3ffcf807fc0000000000000000000000000000000000000000000000000003ffcc00ffff7000000000000000000000000000000000000000000000000000031c307c060003a00000000000000000000000000000000000000000000000000018c00c06e803a000000000000000000000000000000000000000000000000003ffffffffff73d000000000000000000000000000000000000000000000000003fc3ffcc70783e0000000000000000000000000000000000000000000000000031c000cc70003a000000000000000000000000000000000000000000000000003f83f8cfe07ffa
  | 2, 13 => 0x3ffff80fff8000000000000000000000000000000000000000000000000000000000000fff8000000000000000000000000000000000000000000000000000000dbcfff30f773d0000000000000000000000000000000000000000000000000031cf3fdc70783e0000000000000000000000000000000000000000000000000031c307cc007800000000000000000000000000000000000000000000000000003ffc38d06e87fb000000000000000000000000000000000000000000000000003ffffffff07ffe000000000000000000000000000000000000000000000000003dc3c7cf707f3e
  | 2, 14 => 0x3fffffcffffffe000000000000000000000000000000000000000000000000003fffffff7f7f3f000000000000000000000000000000000000000000000000000dbc38d36f87fb000000000000000000000000000000000000000000000000003fffffffeefffb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff3ffefff7fff00000000000000000000000000000000000000000000000000000307c000783e000000000000000000000000000000000000000000000000003e00c00f807700
  | 2, 15 => 0x3e03f80300770000000000000000000000000000000000000000000000000000018c00006e8739000000000000000000000000000000000000000000000000003fffffff8f7ffd000000000000000000000000000000000000000000000000003e30c72f8f773d000000000000000000000000000000000000000000000000003fffc7efffff3f000000000000000000000000000000000000000000000000003ffcfffffff7ff00000000000000000000000000000000000000000000000000318300cc60783a000000000000000000000000000000000000000000000000003ffffffffff83e
  | 3, 0 => 0x38000000000000000000000000000000000000000000000000003fffff2ffffffd000000000000000000000000000000000000000000000000003f8ff80feeffc0000000000000000000000000000000000000000000000000000dbcc7236ff73d0000000000000000000000000000000000000000000000000031c0070c70703c000000000000000000000000000000000000000000000000003fff07cfff80000000000000000000000000000000000000000000000000000031cf07cc7ef83e0000000000000000000000000000000000000000000000000000000000007000
  | 3, 1 => 0x3e00380f8007c000000000000000000000000000000000000000000000000000018038c06007fa000000000000000000000000000000000000000000000000000c30c7200e0739000000000000000000000000000000000000000000000000003e03f80c00780000000000000000000000000000000000000000000000000000018c38d060003a000000000000000000000000000000000000000000000000003df307cf7f783e0000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000003c03c00f007f00
  | 3, 2 => 0x3ffcc7230f773d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x118111c462197a000000000000000000000000000000000000000000000000003fe8240ff7a294000000000000000000000000000000000000000000000000003903928e40794a000000000000000000000000000000000000000000000000002cf6cf7b3f6635000000000000000000000000000000000000000000000000003ffeef7fcce6a10000000000000000000000000000000000000000000000000039e3968e73795e000000000000000000000000000000000000000000000000002cf6cf7b3f773d00000000000000000000000000000000000000000000000000179d79f5ee9ffb
  | 0, 1 => 0x3ffc240fffa294000000000000000000000000000000000000000000000000002aeaa74ab3f1bc000000000000000000000000000000000000000000000000003ffffff00844210000000000000000000000000000000000000000000000000039e0040e7320140000000000000000000000000000000000000000000000000000f44d703b0435000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000003ffffff0084421000000000000000000000000000000000000000000000000003ffc240fffa294
  | 0, 2 => 0x3f08217fc4a2a1000000000000000000000000000000000000000000000000002cf6cf7a3b64350000000000000000000000000000000000000000000000000000f405703b00350000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000002cf6cf70084421000000000000000000000000000000000000000000000000002e7eee3b9de6850000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000002cf5148b3f2a56
  | 0, 3 => 0x13093084c088c2000000000000000000000000000000000000000000000000003f0bfa85c4dfca00000000000000000000000000000000000000000000000000179d79f0080421000000000000000000000000000000000000000000000000000003dbf0005d6b000000000000000000000000000000000000000000000000003f0bb28fc4fbca000000000000000000000000000000000000000000000000000000000ff7bbde000000000000000000000000000000000000000000000000003f0bfa80004400000000000000000000000000000000000000000000000000002862860a336014
  | 0, 4 => 0x17097885c49fca0000000000000000000000000000000000000000000000000039e397c184c2a0000000000000000000000000000000000000000000000000002efc240bbfa294000000000000000000000000000000000000000000000000002862860a116004000000000000000000000000000000000000000000000000002c02ca0b047708000000000000000000000000000000000000000000000000003ffc240fffa2940000000000000000000000000000000000000000000000000039e397ce73797e00000000000000000000000000000000000000000000000000049449712e1739
  | 0, 5 => 0x3f9ffbf00844210000000000000000000000000000000000000000000000000028f6877a3b603500000000000000000000000000000000000000000000000000118111c462197a000000000000000000000000000000000000000000000000000017dbf0085d6b00000000000000000000000000000000000000000000000000179d79f5cc9feb000000000000000000000000000000000000000000000000003f08200fc4a28000000000000000000000000000000000000000000000000000061c68318c8681000000000000000000000000000000000000000000000000003f9ffbf0084421
  | 0, 6 => 0x3f9ffbf00844210000000000000000000000000000000000000000000000000006e86d41b786b40000000000000000000000000000000000000000000000000006fc6d71bf86b500000000000000000000000000000000000000000000000000179ea205eec29000000000000000000000000000000000000000000000000000061c69718c86a1000000000000000000000000000000000000000000000000003f0bfa8fc4ffca0000000000000000000000000000000000000000000000000013093085c49bca000000000000000000000000000000000000000000000000002c96cb70084421
  | 0, 7 => 0x3ffc240fffa29400000000000000000000000000000000000000000000000000179d79fa192425000000000000000000000000000000000000000000000000003ffc240fffa294000000000000000000000000000000000000000000000000002c02ca0b04770800000000000000000000000000000000000000000000000000179d79f5ee9ffb000000000000000000000000000000000000000000000000003ffc240008194a000000000000000000000000000000000000000000000000003ffc240fcca280000000000000000000000000000000000000000000000000002cf6cf7b3f6635
  | 0, 8 => 0x28e0040a332014000000000000000000000000000000000000000000000000002896837a2a603100000000000000000000000000000000000000000000000000049449712e173900000000000000000000000000000000000000000000000000391792be48794b000000000000000000000000000000000000000000000000002cf4040b3f22140000000000000000000000000000000000000000000000000039e04c3e732415000000000000000000000000000000000000000000000000000060040ff7bbde0000000000000000000000000000000000000000000000000013fd35f4fb88f7
  | 0, 9 => 0x3b6bb68ed1e8c6000000000000000000000000000000000000000000000000003ffffe8fffffde0000000000000000000000000000000000000000000000000017697c85d59fce00000000000000000000000000000000000000000000000000151558b54c0e430000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000003f0bfa80334414000000000000000000000000000000000000000000000000003fe8240ff7a294000000000000000000000000000000000000000000000000003fffb7cffffbfe
  | 0, 10 => 0x3fffffffffe6b50000000000000000000000000000000000000000000000000028e2874a33713c000000000000000000000000000000000000000000000000003f9ffbf00844210000000000000000000000000000000000000000000000000000f4057a3b2035000000000000000000000000000000000000000000000000002cf6cf74c8cce3000000000000000000000000000000000000000000000000003f0bfa8fc4e680000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000002cf6cf7b3f773d
  | 0, 11 => 0x3dbf0005d6b000000000000000000000000000000000000000000000000002cf6cf7b3f773d000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000001309308ff7bbde000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffffe7b7d7f0000000000000000000000000000000000000000000000000039e397c0004020000000000000000000000000000000000000000000000000003fe8240ff7a294
  | 0, 12 => 0x3ffffff0084421000000000000000000000000000000000000000000000000002cf6cf7b3f773d000000000000000000000000000000000000000000000000003df7dfff7f7f7f000000000000000000000000000000000000000000000000003ffc6c3fffa69500000000000000000000000000000000000000000000000000061c20018c8280000000000000000000000000000000000000000000000000003ffd348fffaad6000000000000000000000000000000000000000000000000003f9ffbffeefffb00000000000000000000000000000000000000000000000000179d79f5ee9ffb
  | 0, 13 => 0x3df7dffe7b7d7f0000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000003df7dfff7f7f7f000000000000000000000000000000000000000000000000003ffc240fffa294000000000000000000000000000000000000000000000000003fffffffffffff0000000000000000000000000000000000000000000000000013fd35f4fb88f70000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000003ffc243fffa295
  | 0, 14 => 0x41448310c0601000000000000000000000000000000000000000000000000003ffffff4c8cce30000000000000000000000000000000000000000000000000039f797fe7b797f0000000000000000000000000000000000000000000000000000e005403300340000000000000000000000000000000000000000000000000013093084c080800000000000000000000000000000000000000000000000000000f405703b0035000000000000000000000000000000000000000000000000003ffffff4c8cce3000000000000000000000000000000000000000000000000003df7dff0084421
  | 0, 15 => 0x3ffeef7fffe6b50000000000000000000000000000000000000000000000000039e397ca33713c000000000000000000000000000000000000000000000000003fffffffffe6b5000000000000000000000000000000000000000000000000003ffc2400080000000000000000000000000000000000000000000000000000000000000ff7bbde00000000000000000000000000000000000000000000000000061c68318c8681000000000000000000000000000000000000000000000000003fffffffcce6a1000000000000000000000000000000000000000000000000002efeef7bbff7bd
  | 1, 0 => 0xff7bbde000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000003ffffffb3f773d000000000000000000000000000000000000000000000000003ffd7dffffbfff000000000000000000000000000000000000000000000000003f0bfa8fc4ffca00000000000000000000000000000000000000000000000000179c2005ee82900000000000000000000000000000000000000000000000000000028200004000000000000000000000000000000000000000000000000000002efeef70084421
  | 1, 1 => 0x3febb7cff7fbfe000000000000000000000000000000000000000000000000003ffffff4484c63000000000000000000000000000000000000000000000000003ffffff0084421000000000000000000000000000000000000000000000000002cf6cf7b3f773d000000000000000000000000000000000000000000000000003ffffffa1964250000000000000000000000000000000000000000000000000028628600004000000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000003febffcff7fffe
  | 1, 2 => 0x3ffffff0084421000000000000000000000000000000000000000000000000003ffeef7ffff7bd000000000000000000000000000000000000000000000000003f0bfabfc4ffcb0000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000003ffffffe7b64350000000000000000000000000000000000000000000000000013093084400842000000000000000000000000000000000000000000000000003f6bfe8fd5ffce00000000000000000000000000000000000000000000000000171d78b5cc8ec3
  | 1, 3 => 0x3f0bfa8fc4ffca000000000000000000000000000000000000000000000000003f0bfa8fd5ffce000000000000000000000000000000000000000000000000003febffcff7fffe0000000000000000000000000000000000000000000000000013093084c099ca000000000000000000000000000000000000000000000000002862860a006000000000000000000000000000000000000000000000000000003ffffff5eedffb000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000002cf6cf7b3f773d
  | 1, 4 => 0x3f1ffabfccffcb0000000000000000000000000000000000000000000000000006086801848680000000000000000000000000000000000000000000000000003ffffff03b44350000000000000000000000000000000000000000000000000000f40570080021000000000000000000000000000000000000000000000000003ffffff0194425000000000000000000000000000000000000000000000000002cf6ce0b3f771c0000000000000000000000000000000000000000000000000013093084c088c2000000000000000000000000000000000000000000000000002cf6cf7a3b753d
  | 1, 5 => 0x2860040a112004000000000000000000000000000000000000000000000000003fffffffccffeb000000000000000000000000000000000000000000000000000000000b37331c00000000000000000000000000000000000000000000000000179d79f5ee9ffb000000000000000000000000000000000000000000000000003bebb7cef3f9fe0000000000000000000000000000000000000000000000000017fd7df5ff9fff00000000000000000000000000000000000000000000000000009401702a00310000000000000000000000000000000000000000000000000000600400110004
  | 1, 6 => 0x3ffffffb3f6635000000000000000000000000000000000000000000000000003df7dfff7f7f7f000000000000000000000000000000000000000000000000000003dbf0005d6b000000000000000000000000000000000000000000000000002cf6cf700844210000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000002862860a116004000000000000000000000000000000000000000000000000003ffeef70084421000000000000000000000000000000000000000000000000003ffea60fffe294
  | 1, 7 => 0x2cf6cf7b3f773d0000000000000000000000000000000000000000000000000013093085c48ac2000000000000000000000000000000000000000000000000003ffffff5ccdfeb000000000000000000000000000000000000000000000000003febffcff7fffe0000000000000000000000000000000000000000000000000039e397ce73797e0000000000000000000000000000000000000000000000000011011084400842000000000000000000000000000000000000000000000000002862860a11600400000000000000000000000000000000000000000000000000179d79f5ee9ffb
  | 1, 8 => 0x3dbf0005d6b000000000000000000000000000000000000000000000000003df6cf7e7b6435000000000000000000000000000000000000000000000000000208200080808000000000000000000000000000000000000000000000000000179d79f5ee9ffb000000000000000000000000000000000000000000000000003ffffff088c4a1000000000000000000000000000000000000000000000000003fffb68ffffbde000000000000000000000000000000000000000000000000003df7dfff7f7f7f000000000000000000000000000000000000000000000000003fffffffffffff
  | 1, 9 => 0x2cf6cf7a3b753d000000000000000000000000000000000000000000000000002ce2cf4b37773c000000000000000000000000000000000000000000000000003ffc240fffa29400000000000000000000000000000000000000000000000000061c68018c8680000000000000000000000000000000000000000000000000003f0bfa85c4dfca000000000000000000000000000000000000000000000000003df7dfff7f7f7f00000000000000000000000000000000000000000000000000000000003300140000000000000000000000000000000000000000000000000000000170000021
  | 1, 10 => 0x179d79f5ee9ffb000000000000000000000000000000000000000000000000003ffffff0084c630000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000003ffffff008442100000000000000000000000000000000000000000000000000000000018482800000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000002cf6cf7b3f773d0000000000000000000000000000000000000000000000000000f405703b0035
  | 1, 11 => 0x3dbc0005d6a0000000000000000000000000000000000000000000000000039e3968e73795e000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffffa196425000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000003ffffffa3b753d000000000000000000000000000000000000000000000000003f0bfa8fc4ffca00000000000000000000000000000000000000000000000000061c68318c8681
  | 1, 12 => 0x3ffc240b3f2214000000000000000000000000000000000000000000000000003ffd348fffaad60000000000000000000000000000000000000000000000000013082004c08080000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000000000000f773b5e000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000003f9ffbffeefffb00000000000000000000000000000000000000000000000000179d79f5cc9feb
  | 1, 13 => 0x194a000000000000000000000000000000000000000000000000003f0bfa8fc4ffca000000000000000000000000000000000000000000000000002c96cb7b2e7739000000000000000000000000000000000000000000000000002cf6cf7b0c6621000000000000000000000000000000000000000000000000003febfe8ff7ffde00000000000000000000000000000000000000000000000000001400300800010000000000000000000000000000000000000000000000000039e397ce7360340000000000000000000000000000000000000000000000000000004830000401
  | 1, 14 => 0x2e7eee3b9de6850000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000002cf6cf7b3f773d00000000000000000000000000000000000000000000000000061c68318c868100000000000000000000000000000000000000000000000000179d79f5ff9fff000000000000000000000000000000000000000000000000003f0bfa85c4dfca000000000000000000000000000000000000000000000000002cf6cf7b3f7f7f0000000000000000000000000000000000000000000000000000f405703b0035
  | 1, 15 => 0x3f0bfa8fc4ffca0000000000000000000000000000000000000000000000000013093084c088c20000000000000000000000000000000000000000000000000000f405703b0035000000000000000000000000000000000000000000000000003ffc257fffa2b50000000000000000000000000000000000000000000000000000f404003b0014000000000000000000000000000000000000000000000000003ffffff4c8cce300000000000000000000000000000000000000000000000000159559f56e1f7b0000000000000000000000000000000000000000000000000000f405703b0035
  | 2, 0 => 0x3f6bfe8fd5ffce000000000000000000000000000000000000000000000000002802820a006000000000000000000000000000000000000000000000000000003f0bfa8fc4ffca00000000000000000000000000000000000000000000000000179d79f5ee9ffb000000000000000000000000000000000000000000000000002cf6cf7b3f773d000000000000000000000000000000000000000000000000000000000a112004000000000000000000000000000000000000000000000000003f9ffbffeefffb000000000000000000000000000000000000000000000000003f9ffbffeefffb
  | 2, 1 => 0x179d79f5ee9ffb0000000000000000000000000000000000000000000000000000f405403b0034000000000000000000000000000000000000000000000000003ffffff008442100000000000000000000000000000000000000000000000000179d79f5ee9ffb00000000000000000000000000000000000000000000000000061c68318c8681000000000000000000000000000000000000000000000000002cf6cf7bbff7bd000000000000000000000000000000000000000000000000003ffffff4485d6b000000000000000000000000000000000000000000000000003f9ffbf5eedffb
  | 2, 2 => 0x33195e0000000000000000000000000000000000000000000000000039e397ce73797e000000000000000000000000000000000000000000000000002cf6cf7b3f773d000000000000000000000000000000000000000000000000002862860a11600400000000000000000000000000000000000000000000000000179d79f5ee9ffb0000000000000000000000000000000000000000000000000013093084c088c2000000000000000000000000000000000000000000000000003ffc240fffa294000000000000000000000000000000000000000000000000002cf44d7b3f373d
  | 2, 3 => 0x179d79f5ee9ffb000000000000000000000000000000000000000000000000003ffffff4c8c4a1000000000000000000000000000000000000000000000000003bebb7cef3f9fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf6cf700844210000000000000000000000000000000000000000000000000000000001849bca000000000000000000000000000000000000000000000000000000000ff7b39c000000000000000000000000000000000000000000000000002cf6cf7b3f773d
  | 2, 4 => 0x39e397fe73797f000000000000000000000000000000000000000000000000003f9ffbffccffeb0000000000000000000000000000000000000000000000000039e397ce73797e0000000000000000000000000000000000000000000000000013093084c088c2000000000000000000000000000000000000000000000000002cf6cf70084421000000000000000000000000000000000000000000000000003f0bb28fc4fbca0000000000000000000000000000000000000000000000000039e397ce73797e0000000000000000000000000000000000000000000000000000011080000842
  | 2, 5 => 0x13093080000000000000000000000000000000000000000000000000000000000000000fe6bbda000000000000000000000000000000000000000000000000003ffd348fffbbde000000000000000000000000000000000000000000000000003b6bb68ed1e8c6000000000000000000000000000000000000000000000000002862860a116004000000000000000000000000000000000000000000000000002cf6874b3f733c000000000000000000000000000000000000000000000000002cf6cf7b3f773d
  | 2, 6 => 0x179d7885ee9fda0000000000000000000000000000000000000000000000000000f405702a003100000000000000000000000000000000000000000000000000061c68318c8681000000000000000000000000000000000000000000000000000000000ff7bbde0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffff18cc6a100000000000000000000000000000000000000000000000000061c68300804010000000000000000000000000000000000000000000000000000000004c088c2
  | 2, 7 => 0x3fffffffffffff00000000000000000000000000000000000000000000000000179d79f12e1739000000000000000000000000000000000000000000000000003df7dffb3f773d0000000000000000000000000000000000000000000000000000000005e69bda000000000000000000000000000000000000000000000000003ffffff5eedffb000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000179d79f5ee86b1000000000000000000000000000000000000000000000000003fffb7ce7b797e
  | 2, 8 => 0x3ffffffb3f773d000000000000000000000000000000000000000000000000003fffffffccffeb000000000000000000000000000000000000000000000000003ffffffb0c7729000000000000000000000000000000000000000000000000003ffffe8fffffde000000000000000000000000000000000000000000000000003ffea74ffff3bc000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffe8fccffca000000000000000000000000000000000000000000000000003ffd7dffffa6b5
  | 2, 9 => 0x3ffffff5eec6b1000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffd7c8fffbfde00000000000000000000000000000000000000000000000000000159f0001d6b000000000000000000000000000000000000000000000000000003da80005d4a000000000000000000000000000000000000000000000000003ffc6d7fffb7bd000000000000000000000000000000000000000000000000003ffffff5eedffb000000000000000000000000000000000000000000000000000002cb70005529
  | 2, 10 => 0x3fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffff46a5d7b000000000000000000000000000000000000000000000000000000000fc4bbca000000000000000000000000000000000000000000000000003df6cf7f7f773d000000000000000000000000000000000000000000000000003ffd7dffffbfff000000000000000000000000000000000000000000000000003ffd35cfffbbfe000000000000000000000000000000000000000000000000002cf6cf7b0c7729
  | 2, 11 => 0x3ffffffe487d6b000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000000000e73395e000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffffff12e5739000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000000003dbf0004421000000000000000000000000000000000000000000000000003f9d79ffeebffb
  | 2, 12 => 0x3febffcfc4ffea000000000000000000000000000000000000000000000000003ffeee0ffff79c0000000000000000000000000000000000000000000000000039e397c462597a00000000000000000000000000000000000000000000000000179d31c5ee9bfa000000000000000000000000000000000000000000000000003ffffffffff7bd000000000000000000000000000000000000000000000000003febffce737d7e0000000000000000000000000000000000000000000000000039e115ce73397e000000000000000000000000000000000000000000000000003f8bfbcfe6fffa
  | 2, 13 => 0x3ffffe8fffe694000000000000000000000000000000000000000000000000000000000ff7a294000000000000000000000000000000000000000000000000003ffffffb3f773d000000000000000000000000000000000000000000000000003ffffffe7b7d7f0000000000000000000000000000000000000000000000000039e397ce40796a000000000000000000000000000000000000000000000000003ffd7df5ee9ffb000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003de3dfcf777f7e
  | 2, 14 => 0x3fffffcffffffe000000000000000000000000000000000000000000000000003fffffff7f7f7f000000000000000000000000000000000000000000000000003ffd7dffffbfff000000000000000000000000000000000000000000000000003fffffffeefffb000000000000000000000000000000000000000000000000001101108440194a000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000000393c000596a000000000000000000000000000000000000000000000000003f0aea0fc4f788
  | 2, 15 => 0x3f0bfa8b04770800000000000000000000000000000000000000000000000000179c6975ee97b9000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003ffeef7ffff7bd000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000398393ce62797a000000000000000000000000000000000000000000000000003fffffffffffff
  | 3, 0 => 0x800140221138000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003f9ffa8feeffda000000000000000000000000000000000000000000000000003ffeef7ffff7bd0000000000000000000000000000000000000000000000000039e2874e73713c000000000000000000000000000000000000000000000000003fffb7cfffe2b4000000000000000000000000000000000000000000000000003fffb7cffffbfe000000000000000000000000000000000000000000000000002802820a007108
  | 3, 1 => 0x3f09788fc4bfca00000000000000000000000000000000000000000000000000178979c5e69ffa000000000000000000000000000000000000000000000000002cf6cf712e5739000000000000000000000000000000000000000000000000003f0bfa8e407d4a00000000000000000000000000000000000000000000000000179d79f46a1d7b000000000000000000000000000000000000000000000000003df797cf7f7b7e0000000000000000000000000000000000000000000000000004004801041708000000000000000000000000000000000000000000000000003d03da8f447f4a
  | 3, 2 => 0x3ffeef7b3f773d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 401 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 401 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 401 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 401 then wireAt i else 0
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
  | 5 => 20
  | 6 => 145
  | 7 => 123
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3eea7927
  | 5, 0 => 0xf3a68e73efaf8d34e182586ad85c0c8ac7c876a6a017634698e1436679c477557645deb76e9c17f9661cc80647ce0de144a6cb4e346cd5892bed7e7a16834b7310d4fce30e82a3f80bbe9d6c0966de8b
  | 6, 0 => 0x732bf0c26ff442ca6fa4586169f194fb69904ec9684ea6b866c490a26624a0836602341964f83f64622d70af5ff2ebbb5d3edab75a2cc3f455e27372550617db5391b86c50eb0a34509b8e21506d52fe4fce462c4bd5d504481af57146f8474e43df8d0243b89a5d40fb2d0a3f313b653d7b1e3a3d4cb9023d3209773c394efb3a48ea8e371fff31344e166f32dfd22e316c6b9a30b17a1b2ecc80d72c81232c2bf0eb492ad82ba3223769d320e8f50a1fbbaa661ea65d111c0015e91a3d0b5f19b9c8681914119e178028051658ec5615459a9610b459a00ce919930c5be1980c39e7af0a403c9e088b9c3706a5dad8065b030405eb793801766d8100f8abef
  | 6, 1 => 0xe59a4bdce55ed9aae4db98e8e458c67ce1fdc4b7e0081713de3480bcdcf7b9f8dcc9e4eed7fb8f7bd78489b0d76d37a2d5fbd232cfd29977cf85ba7fcf57e870cf171212ce46ef54cb7a0fdfc8b74ff0c89d7b8fc6d23c35c463bb14c16c8c4cbde10f89bd15572dbc2067d6bbf07120bb3f33fab9720104b9695cedb9653685b95247afb574c2ceb2003480b187c3e5b03b1c5faf81c9c5ad975e97acd99b96ab94a992aa939139a99d6bb8a70aed3fa1745b989ed6293196221b219347c939902d5b0c8e6a85208a2f0bc1896611f288d6051288ad1ada85eb68b784689b4d8341e6cc8327622b807da9b379e2078078b944807603a2dd7451ba45736c3eab
  | 6, 2 => 0xffe602bdfeff5658fd76da79fb6d2ecff9a8b337f9963cc4f5629414f49b75c0f36d449cef8bcdfbee12c54decde4c59ec6f887bebb11d6be8197b1de6527f1ce64c55b1
  | 7, 0 => 0x8a713de385cf5b4385a3bc0f84613cd4831991367dc3c7c36f1f7e7a6bee9c076986998d6430b85d61b0ce8d603fd0126001d5a75eec2d245e4f53365e4e7aea5bcd8fcd5ab5abb15a24f22f59bf3e13595bb8d458871ddb563d6c9d55e7a0d652e2f8d7526f455b50d632f74e31041e4cfebf194b8b4c2a4b550f71479295b946d95771443331984125de8a40fd5c89400015073f1911403c05e1c63b9517d9375c328c36c151b13578c84e2cbbaac62563fe1925029ba323bebf212358f6eb21da3c201dbf2e791c91f0b519570811186b8f5c17a485a0167ebc1d161ad833147387c8131d3b54122bc8a90f52f7e70ae68dfb05a02dba0346c6ec0122554d
  | 7, 1 => 0xff33d146fe971ab2fe64aba8fba0a51cfb1c975df9554771f7e1aeb9f29bf981f071128bf05ab396eee8ad45edbd194feaac3b0be8f3ed30e7311744e3412cc1e1d16d94de7c5035dd21c15adb4ac3adda5e734ed916e5cfd7ca020fd71460e3d6a4388cd2b37aa2cdc8ba32cd7353edca94fea2c87c4895c708d5a6c43bc065c3827a75c3101f35c09467eac08ae272c088584abfb0bb14b8e919f6b7aa7e56b6e02c80b0316723afe37ca7ac584a90a6ea9da8a5937c4ea3dc3944a3bebdf8a0e18795a07a6a939f1f0e929dd97e9597941ecf96f519d994ffe11f91ffdd0791869cbe911bcb618ff96af6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4108c200
  | 5, 0 => 0xc810000000000c010100000000c01010000000104100000000008c10000000000c810000000000c810000000000c810000000000c0101000000000c10100000000c010100000000c810000000000c0101000000010410000000000c010100000000c010100000000c8100000000008c100000000008c10000000000c0101
  | 6, 0 => 0xc1010000000000001000000000000000000000000010000000000001000000000000000000001041000000000104100000000000000100000000000000000000000000000000010410000000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000100000000c8100000000000000000000000000010000000000000000000010410000000000000000000000000001000000008c100000000000000100000000000010000000000001
  | 6, 1 => 0x10410000000000000010000000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000c0101000000000000100000000000000000000000001000000000000100000001041000000000000001000000010410000000000000010000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001
  | 6, 2 => 0x10000000000000000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000001041000000000000001
  | 6, 3 => 0x10410000000000000010000000000000000000000000100000000c810000000000000010000000000000000000000000100000000000000000000000000000000000000100000000c01010000000000001000000000000100000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000001
  | 6, 4 => 0x10000000000001000000000000100000000000000000000000001000000000000100000001041000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001
  | 7, 0 => 0x10000000000001000000000000000000000000010000000000000000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001
  | 7, 1 => 0x10000000000000000000000000000000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000001
  | 7, 2 => 0x10000000000000000000000000100000000000010000000000000000000000000000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000100000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000
  | 7, 3 => 0x10000000000000000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000100000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000000000000000000000000000000010000000000000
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 83 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 597 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 597 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 628 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 628 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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

def target (x : Fin 6 → Bool) : Bool := (16918027674968956928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [13, 14]⟩], 15⟩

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

end PEqualNP.Outside.V_meta_75891__k10_aux

theorem PEqualNP.Outside.V_meta_75891__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674968956928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027674968956928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75891__k10_aux.upper, PEqualNP.Outside.V_meta_75891__k10_aux.lower⟩
