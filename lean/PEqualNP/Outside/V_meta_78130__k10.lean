import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78130__k10_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfeeeeee8faeaeae8
def roots_63 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def dom_d34_x0 : Nat := 0x5500005500000000
def goal_d34_x0 : Nat := 0x5400004000000000
def roots_d34_x0 : List Nat := [0x4400004400000000, 0x5000005000000000, 0x5500000000000000]
def dom_d34_x1 : Nat := 0x3300003300000000
def goal_d34_x1 : Nat := 0x3200002000000000
def roots_d34_x1 : List Nat := [0x2200002200000000, 0x3000003000000000, 0x3300000000000000]
def dom_d34_x2 : Nat := 0xf00000f00000000
def goal_d34_x2 : Nat := 0xe00000800000000
def roots_d34_x2 : List Nat := [0xa00000a00000000, 0xc00000c00000000, 0xf00000000000000]
def dom_d34_x3 : Nat := 0xff00000000
def goal_d34_x3 : Nat := 0xe800000000
def roots_d34_x3 : List Nat := [0xaa00000000, 0xcc00000000, 0xf000000000]
def dom_d34 : Nat := 0xff0000ff00000000
def goal_d34 : Nat := 0xfe0000e800000000
def roots_d34 : List Nat := [0xaa0000aa00000000, 0xcc0000cc00000000, 0xf00000f000000000, 0xff00000000000000]
def dom_x5_x0 : Nat := 0x5555555500000000
def goal_x5_x0 : Nat := 0x5444444000000000
def roots_x5_x0 : List Nat := [0x4444444400000000, 0x5050505000000000, 0x5500550000000000, 0x5555000000000000]
def dom_x5_x1 : Nat := 0x3333333300000000
def goal_x5_x1 : Nat := 0x3222222000000000
def roots_x5_x1 : List Nat := [0x2222222200000000, 0x3030303000000000, 0x3300330000000000, 0x3333000000000000]
def dom_x5_x2 : Nat := 0xf0f0f0f00000000
def goal_x5_x2 : Nat := 0xe0e0e0800000000
def roots_x5_x2 : List Nat := [0xa0a0a0a00000000, 0xc0c0c0c00000000, 0xf000f0000000000, 0xf0f000000000000]
def dom_x5_x3 : Nat := 0xff00ff00000000
def goal_x5_x3 : Nat := 0xee00e800000000
def roots_x5_x3 : List Nat := [0xaa00aa00000000, 0xcc00cc00000000, 0xf000f000000000, 0xff000000000000]
def dom_x5_x4 : Nat := 0xffff00000000
def goal_x5_x4 : Nat := 0xeee800000000
def roots_x5_x4 : List Nat := [0xaaaa00000000, 0xcccc00000000, 0xf0f000000000, 0xff0000000000]
def dom_x5 : Nat := 0xffffffff00000000
def goal_x5 : Nat := 0xfeeeeee800000000
def roots_x5 : List Nat := [0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000]

namespace S_d34_x0
def pairsG : List (Nat × Nat) := [(32, 38), (32, 58), (32, 60), (34, 38), (34, 58), (34, 60), (36, 38), (36, 58), (36, 60), (56, 38), (56, 58), (56, 60)]
def r1sG : List Nat := [32, 32, 32, 34, 34, 34, 36, 36, 36, 56, 56, 56]
def r2sG : List Nat := [38, 58, 60, 38, 58, 60, 38, 58, 60, 38, 58, 60]
def mpG : Nat := 0xfff
def xsM : List Nat := roots_d34_x0.map (· &&& dom_d34_x0)
def goalM : Nat := goal_d34_x0 &&& dom_d34_x0
def wireAt : Nat → Nat
  | 0 => 0x4400004400000000
  | 1 => 0x5000005000000000
  | 2 => 0x5500000000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x38
  | 1 => 0x1c0
  | 2 => 0xe00
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x6db
  | 1 => 0xb6d
  | 2 => 0xdb6
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x4f25b20b
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x4f25b20b
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d34_x0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d34_x0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d34_x0 == dom_d34_x0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_d34_x0 goalM u ys) : RunD dom_d34_x0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_d34_x0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d34_x0 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_d34_x0 roots_d34_x0 goal_d34_x0 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_d34_x0 goal_d34_x0 := by
    have h0 : isConstB dom_d34_x0 goal_d34_x0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_d34_x0
theorem low_d34_x0 : Lower dom_d34_x0 roots_d34_x0 goal_d34_x0 4 := S_d34_x0.noCircuit

namespace S_d34_x1
def pairsG : List (Nat × Nat) := [(32, 37), (32, 57), (32, 60), (33, 37), (33, 57), (33, 60), (36, 37), (36, 57), (36, 60), (56, 37), (56, 57), (56, 60)]
def r1sG : List Nat := [32, 32, 32, 33, 33, 33, 36, 36, 36, 56, 56, 56]
def r2sG : List Nat := [37, 57, 60, 37, 57, 60, 37, 57, 60, 37, 57, 60]
def mpG : Nat := 0xfff
def xsM : List Nat := roots_d34_x1.map (· &&& dom_d34_x1)
def goalM : Nat := goal_d34_x1 &&& dom_d34_x1
def wireAt : Nat → Nat
  | 0 => 0x2200002200000000
  | 1 => 0x3000003000000000
  | 2 => 0x3300000000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x38
  | 1 => 0x1c0
  | 2 => 0xe00
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x6db
  | 1 => 0xb6d
  | 2 => 0xdb6
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0xd6a49c66
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0xd6a49c66
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d34_x1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d34_x1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d34_x1 == dom_d34_x1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_d34_x1 goalM u ys) : RunD dom_d34_x1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_d34_x1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d34_x1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_d34_x1 roots_d34_x1 goal_d34_x1 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_d34_x1 goal_d34_x1 := by
    have h0 : isConstB dom_d34_x1 goal_d34_x1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_d34_x1
theorem low_d34_x1 : Lower dom_d34_x1 roots_d34_x1 goal_d34_x1 4 := S_d34_x1.noCircuit

namespace S_d34_x2
def pairsG : List (Nat × Nat) := [(32, 35), (32, 57), (32, 58), (33, 35), (33, 57), (33, 58), (34, 35), (34, 57), (34, 58), (56, 35), (56, 57), (56, 58)]
def r1sG : List Nat := [32, 32, 32, 33, 33, 33, 34, 34, 34, 56, 56, 56]
def r2sG : List Nat := [35, 57, 58, 35, 57, 58, 35, 57, 58, 35, 57, 58]
def mpG : Nat := 0xfff
def xsM : List Nat := roots_d34_x2.map (· &&& dom_d34_x2)
def goalM : Nat := goal_d34_x2 &&& dom_d34_x2
def wireAt : Nat → Nat
  | 0 => 0xa00000a00000000
  | 1 => 0xc00000c00000000
  | 2 => 0xf00000000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x38
  | 1 => 0x1c0
  | 2 => 0xe00
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x6db
  | 1 => 0xb6d
  | 2 => 0xdb6
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0xcc4d746d
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0xcc4d746d
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d34_x2 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d34_x2 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d34_x2 == dom_d34_x2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_d34_x2 goalM u ys) : RunD dom_d34_x2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_d34_x2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d34_x2 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_d34_x2 roots_d34_x2 goal_d34_x2 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_d34_x2 goal_d34_x2 := by
    have h0 : isConstB dom_d34_x2 goal_d34_x2 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_d34_x2
theorem low_d34_x2 : Lower dom_d34_x2 roots_d34_x2 goal_d34_x2 4 := S_d34_x2.noCircuit

namespace S_d34_x3
def pairsG : List (Nat × Nat) := [(32, 35), (32, 37), (32, 38), (33, 35), (33, 37), (33, 38), (34, 35), (34, 37), (34, 38), (36, 35), (36, 37), (36, 38)]
def r1sG : List Nat := [32, 32, 32, 33, 33, 33, 34, 34, 34, 36, 36, 36]
def r2sG : List Nat := [35, 37, 38, 35, 37, 38, 35, 37, 38, 35, 37, 38]
def mpG : Nat := 0xfff
def xsM : List Nat := roots_d34_x3.map (· &&& dom_d34_x3)
def goalM : Nat := goal_d34_x3 &&& dom_d34_x3
def wireAt : Nat → Nat
  | 0 => 0xaa00000000
  | 1 => 0xcc00000000
  | 2 => 0xf000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x38
  | 1 => 0x1c0
  | 2 => 0xe00
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x6db
  | 1 => 0xb6d
  | 2 => 0xdb6
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0xd942fcfb
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,2]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0xd942fcfb
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d34_x3 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d34_x3 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d34_x3 == dom_d34_x3) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_d34_x3 goalM u ys) : RunD dom_d34_x3 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_d34_x3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d34_x3 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_d34_x3 roots_d34_x3 goal_d34_x3 4 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_d34_x3 goal_d34_x3 := by
    have h0 : isConstB dom_d34_x3 goal_d34_x3 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_d34_x3
theorem low_d34_x3 : Lower dom_d34_x3 roots_d34_x3 goal_d34_x3 4 := S_d34_x3.noCircuit

namespace S_d34
def pairsG : List (Nat × Nat) := [(32, 35), (32, 37), (32, 38), (32, 57), (32, 58), (32, 60), (33, 35), (33, 37), (33, 38), (33, 57), (33, 58), (33, 60), (34, 35), (34, 37), (34, 38), (34, 57), (34, 58), (34, 60), (36, 35), (36, 37), (36, 38), (36, 57), (36, 58), (36, 60), (56, 35), (56, 37), (56, 38), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 56, 56, 56, 56, 56, 56]
def r2sG : List Nat := [35, 37, 38, 57, 58, 60, 35, 37, 38, 57, 58, 60, 35, 37, 38, 57, 58, 60, 35, 37, 38, 57, 58, 60, 35, 37, 38, 57, 58, 60]
def mpG : Nat := 0x3fffffff
def xsM : List Nat := roots_d34.map (· &&& dom_d34)
def goalM : Nat := goal_d34 &&& dom_d34
def wireAt_b0 : Nat → Nat
  | 0 => 0xf00000000
  | 1 => 0x5500000000
  | 2 => 0xff00000000
  | 3 => 0x300000300000000
  | 4 => 0xf00000f00000000
  | 5 => 0x1100001100000000
  | 6 => 0x3300003300000000
  | 7 => 0x5500005500000000
  | 8 => 0xaa0000aa00000000
  | 9 => 0xcc0000cc00000000
  | 10 => 0xee0000ee00000000
  | 11 => 0xf00000f000000000
  | 12 => 0xfa0000fa00000000
  | 13 => 0xfc0000fc00000000
  | 14 => 0xfe0000fe00000000
  | 15 => 0xff00000000000000
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0xff0000aa00000000
  | 1 => 0xff0000cc00000000
  | 2 => 0xff0000ee00000000
  | 3 => 0xff0000f000000000
  | 4 => 0xff0000fa00000000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => 0x3ffff
  | 1 => 0xfff03f
  | 2 => 0xffffff
  | 3 => 0x3f000fff
  | 4 => 0x3f03ffff
  | 5 => 0x3ffc003f
  | 6 => 0x3ffc0fff
  | 7 => 0x3ffff03f
  | 8 => 0xfc0
  | 9 => 0x3f000
  | 10 => 0x3ffc0
  | 11 => 0xfc0000
  | 12 => 0xfc0fc0
  | 13 => 0xfff000
  | 14 => 0xffffc0
  | 15 => 0x3f000000
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => 0x3f000fc0
  | 1 => 0x3f03f000
  | 2 => 0x3f03ffc0
  | 3 => 0x3ffc0000
  | 4 => 0x3ffc0fc0
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => 0x1041041
  | 1 => 0x4104104
  | 2 => 0x71c71c7
  | 3 => 0x8208208
  | 4 => 0x19659659
  | 5 => 0x20820820
  | 6 => 0x2aaaaaaa
  | 7 => 0x34d34d34
  | 8 => 0xb2cb2cb
  | 9 => 0x15555555
  | 10 => 0x1f7df7df
  | 11 => 0x269a69a6
  | 12 => 0x2fbefbef
  | 13 => 0x37df7df7
  | 14 => 0x3fffffff
  | 15 => 0x38e38e38
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => 0x3befbefb
  | 1 => 0x3df7df7d
  | 2 => 0x3fffffff
  | 3 => 0x3efbefbe
  | 4 => 0x3fffffff
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 3
  | 4 => 18
  | 5 => 8
  | 6 => 1
  | _ => 0
def st_3 : Nat → List Nat
  | 0 => [9,12,16,19]
  | 1 => [10,11,16,17]
  | 2 => [10,12,13,15]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x59c5b6
  | 1 => 0x70bdad1a
  | 2 => 0x7122e00b
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [9,10,11,12,15]
  | 1 => [8,9,11,16,17]
  | 2 => [8,9,12,13,15]
  | 3 => [8,9,11,15,20]
  | 4 => [0,8,9,11,15]
  | 5 => [4,7,9,15]
  | 6 => [5,8,9,11,15]
  | 7 => [2,6,8,11]
  | 8 => [1,8,9,11,15]
  | 9 => [8,9,11,17,19]
  | 10 => [8,10,11,15,17]
  | 11 => [6,7,11,15]
  | 12 => [8,11,13,15,17]
  | 13 => [8,9,11,15,18]
  | 14 => [3,8,9,11,15]
  | 15 => [8,9,11,14,15]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [8,9,13,15,19]
  | 1 => [2,4,8,9]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x55fe46a
  | 1 => 0x852a744
  | 2 => 0x8b7da35
  | 3 => 0xac0843a
  | 4 => 0x160ae0ca
  | 5 => 0x24a72858
  | 6 => 0x2b86a777
  | 7 => 0x2d008dc9
  | 8 => 0x3c49d8af
  | 9 => 0x4624bb77
  | 10 => 0x49a9a9f2
  | 11 => 0x51e23286
  | 12 => 0x6619e37b
  | 13 => 0x771d7967
  | 14 => 0xb1e07505
  | 15 => 0xb955964c
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0xd676c19d
  | 1 => 0xffc5839b
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [8,9,10,11,15]
  | 1 => [8,9,11,15,17]
  | 2 => [7,9,11,15]
  | 3 => [8,9,11,13,15]
  | 4 => [8,9,11,15]
  | 5 => [4,8,9,15]
  | 6 => [8,9,11,15,19]
  | 7 => [2,8,9,11]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0xd34049e
  | 1 => 0x1e066009
  | 2 => 0x2193d4a5
  | 3 => 0x29a43e27
  | 4 => 0x710f1b39
  | 5 => 0x74226eec
  | 6 => 0xfa322680
  | 7 => 0xfcb22fe8
  | _ => 0

def st_6 : Nat → List Nat
  | 0 => [8,9,11,15]
  | _ => []

def ht_6 : Nat → Nat
  | 0 => 0x710f1b39
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 7
  | 3 => 23
  | 4 => 33
  | 5 => 7
  | _ => 0
def ch_2 : Nat → Nat
  | 0 => 0xf2a889
  | 1 => 0x16d30f5e
  | 2 => 0x1ad7c761
  | 3 => 0x72e1fe87
  | 4 => 0x94a8258b
  | 5 => 0xf023fa3b
  | 6 => 0xfa340ef6
  | _ => 0

def cv_2 : Nat → Nat
  | 0 => 0x1
  | 1 => 0
  | 2 => 0x1
  | 3 => 0
  | 4 => 0x2
  | 5 => 0
  | 6 => 0
  | _ => 0

def ch_3_b0 : Nat → Nat
  | 0 => 0xae0b61
  | 1 => 0xa4b6e46
  | 2 => 0x1020d978
  | 3 => 0x16390e67
  | 4 => 0x17bd4882
  | 5 => 0x1eaeb558
  | 6 => 0x203e6261
  | 7 => 0x2581b30e
  | 8 => 0x3eba903a
  | 9 => 0x4071720e
  | 10 => 0x48da51ee
  | 11 => 0x4bcdfb5f
  | 12 => 0x4ed7e6c7
  | 13 => 0x50f3dd1e
  | 14 => 0x51effa5b
  | 15 => 0x5310b089
  | _ => 0
def ch_3_b1 : Nat → Nat
  | 0 => 0x55282969
  | 1 => 0x6a63189f
  | 2 => 0x6b5439db
  | 3 => 0x710f1b39
  | 4 => 0x87b8f465
  | 5 => 0x91c90920
  | 6 => 0xe0b8e35d
  | _ => 0
def ch_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_3_b0 (i % 16)
  | 1 => ch_3_b1 (i % 16)
  | _ => 0

def cv_3_b0 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x3
  | 2 => 0
  | 3 => 0x1
  | 4 => 0
  | 5 => 0x1
  | 6 => 0x2
  | 7 => 0x1
  | 8 => 0x3
  | 9 => 0
  | 10 => 0x2
  | 11 => 0
  | 12 => 0x3
  | 13 => 0x1
  | 14 => 0x1
  | 15 => 0x1
  | _ => 0
def cv_3_b1 : Nat → Nat
  | 0 => 0x3
  | 1 => 0
  | 2 => 0x2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x2
  | _ => 0
def cv_3 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_3_b0 (i % 16)
  | 1 => cv_3_b1 (i % 16)
  | _ => 0

def ch_4_b0 : Nat → Nat
  | 0 => 0x30a132a
  | 1 => 0x4630a66
  | 2 => 0xd34049e
  | 3 => 0x11df1896
  | 4 => 0x17b6c429
  | 5 => 0x195d6ee6
  | 6 => 0x1e066009
  | 7 => 0x1f927084
  | 8 => 0x2193d4a5
  | 9 => 0x29a43e27
  | 10 => 0x2a295991
  | 11 => 0x2eda78cb
  | 12 => 0x39a64934
  | 13 => 0x4e87c0a4
  | 14 => 0x5072f6bd
  | 15 => 0x582d892a
  | _ => 0
def ch_4_b1 : Nat → Nat
  | 0 => 0x5c5a2c71
  | 1 => 0x5db6dfc1
  | 2 => 0x5fca479b
  | 3 => 0x620d9d1e
  | 4 => 0x710f1b39
  | 5 => 0x74226eec
  | 6 => 0x8379bfca
  | 7 => 0x94eb0fc0
  | 8 => 0xab5b05b4
  | 9 => 0xaf5242ac
  | 10 => 0xb1535cd7
  | 11 => 0xc924a9b8
  | 12 => 0xd3796122
  | 13 => 0xf3ef269b
  | 14 => 0xf728d951
  | 15 => 0xfa322680
  | _ => 0
def ch_4_b2 : Nat → Nat
  | 0 => 0xfcb22fe8
  | _ => 0
def ch_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_4_b0 (i % 16)
  | 1 => ch_4_b1 (i % 16)
  | 2 => ch_4_b2 (i % 16)
  | _ => 0

def cv_4_b0 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x2
  | 2 => 0
  | 3 => 0x1
  | 4 => 0x1
  | 5 => 0
  | 6 => 0x1
  | 7 => 0
  | 8 => 0
  | 9 => 0x1
  | 10 => 0x1
  | 11 => 0x3
  | 12 => 0x1
  | 13 => 0
  | 14 => 0x2
  | 15 => 0x2
  | _ => 0
def cv_4_b1 : Nat → Nat
  | 0 => 0
  | 1 => 0x3
  | 2 => 0x1
  | 3 => 0
  | 4 => 0
  | 5 => 0x2
  | 6 => 0x1
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0
  | 10 => 0
  | 11 => 0x1
  | 12 => 0x2
  | 13 => 0
  | 14 => 0x2
  | 15 => 0x2
  | _ => 0
def cv_4_b2 : Nat → Nat
  | 0 => 0x3
  | _ => 0
def cv_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_4_b0 (i % 16)
  | 1 => cv_4_b1 (i % 16)
  | 2 => cv_4_b2 (i % 16)
  | _ => 0

def ch_5 : Nat → Nat
  | 0 => 0x11df1896
  | 1 => 0x17b6c429
  | 2 => 0x5072f6bd
  | 3 => 0x5db6dfc1
  | 4 => 0xab5b05b4
  | 5 => 0xb1535cd7
  | 6 => 0xf3ef269b
  | _ => 0

def cv_5 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x1
  | 2 => 0x2
  | 3 => 0x3
  | 4 => 0x2
  | 5 => 0
  | 6 => 0
  | _ => 0

def chAt : Nat → Nat → Nat
  | 2, i => ch_2 i
  | 3, i => ch_3 i
  | 4, i => ch_4 i
  | 5, i => ch_5 i
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | 2, i => cv_2 i
  | 3, i => cv_3 i
  | 4, i => cv_4 i
  | 5, i => cv_5 i
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d34_x0 roots_d34_x0 4 s ws hint
  | 1 => checkCutEntry dom_d34_x1 roots_d34_x1 4 s ws hint
  | 2 => checkCutEntry dom_d34_x2 roots_d34_x2 4 s ws hint
  | 3 => checkCutEntry dom_d34_x3 roots_d34_x3 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d34 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_x0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_x1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_x2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_x3 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d34 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d34 == dom_d34) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_d34 goalM u ys) : RunD dom_d34 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_d34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d34 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_d34 roots_d34 goal_d34 7 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_d34 goal_d34 := by
    have h0 : isConstB dom_d34 goal_d34 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_d34
theorem low_d34 : Lower dom_d34 roots_d34 goal_d34 7 := S_d34.noCircuit

namespace S_x5_x0
def pairsG : List (Nat × Nat) := [(32, 38), (32, 42), (32, 50), (32, 60), (34, 38), (34, 42), (34, 50), (34, 60), (36, 38), (36, 42), (36, 50), (36, 60), (40, 38), (40, 42), (40, 50), (40, 60), (44, 38), (44, 42), (44, 50), (44, 60), (48, 38), (48, 42), (48, 50), (48, 60), (52, 38), (52, 42), (52, 50), (52, 60), (56, 38), (56, 42), (56, 50), (56, 60), (44, 46), (52, 54), (56, 58)]
def r1sG : List Nat := [32, 32, 32, 32, 34, 34, 34, 34, 36, 36, 36, 36, 40, 40, 40, 40, 44, 44, 44, 44, 48, 48, 48, 48, 52, 52, 52, 52, 56, 56, 56, 56, 44, 52, 56]
def r2sG : List Nat := [38, 42, 50, 60, 38, 42, 50, 60, 38, 42, 50, 60, 38, 42, 50, 60, 38, 42, 50, 60, 38, 42, 50, 60, 38, 42, 50, 60, 38, 42, 50, 60, 46, 54, 58]
def mpG : Nat := 0x7ffffffff
def xsM : List Nat := roots_x5_x0.map (· &&& dom_x5_x0)
def goalM : Nat := goal_x5_x0 &&& dom_x5_x0
def wireAt_b0 : Nat → Nat
  | 0 => 0x555500000000
  | 1 => 0x505050500000000
  | 2 => 0x1111111100000000
  | 3 => 0x4040404000000000
  | 4 => 0x4444000000000000
  | 5 => 0x4444444400000000
  | 6 => 0x5000500000000000
  | 7 => 0x5050000000000000
  | 8 => 0x5050404000000000
  | 9 => 0x5050505000000000
  | 10 => 0x5400540000000000
  | 11 => 0x5454505000000000
  | 12 => 0x5454545400000000
  | 13 => 0x5500000000000000
  | 14 => 0x5500550000000000
  | 15 => 0x5544000000000000
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0x5550555000000000
  | 1 => 0x5555000000000000
  | 2 => 0x5555404000000000
  | 3 => 0x5555440000000000
  | 4 => 0x5555444400000000
  | 5 => 0x5555505000000000
  | 6 => 0x5555550000000000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => 0x1000fffff
  | 1 => 0x4f0f0f0ff
  | 2 => 0x7ffffff0f
  | 3 => 0
  | 4 => 0
  | 5 => 0xf0
  | 6 => 0x1000f0000
  | 7 => 0x20f000000
  | 8 => 0x20f000000
  | 9 => 0x30f0f0f00
  | 10 => 0x1000f0000
  | 11 => 0x30f0f0f00
  | 12 => 0x30f0f0ff0
  | 13 => 0x4f0000000
  | 14 => 0x5f00ff000
  | 15 => 0x4f0000000
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => 0x7ff0fff00
  | 1 => 0x6fff00000
  | 2 => 0x6fff00000
  | 3 => 0x6fff00000
  | 4 => 0x6fff000f0
  | 5 => 0x7ffff0f00
  | 6 => 0x7fffff000
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => 0x133333333
  | 1 => 0x466666666
  | 2 => 0x88888888
  | 3 => 0x311111111
  | 4 => 0x644444444
  | 5 => 0x777777777
  | 6 => 0x188888888
  | 7 => 0x288888888
  | 8 => 0x399999999
  | 9 => 0x399999999
  | 10 => 0x5aaaaaaaa
  | 11 => 0x7dddddddd
  | 12 => 0x7ffffffff
  | 13 => 0x488888888
  | 14 => 0x5aaaaaaaa
  | 15 => 0x6cccccccc
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => 0x7bbbbbbbb
  | 1 => 0x6cccccccc
  | 2 => 0x7dddddddd
  | 3 => 0x7eeeeeeee
  | 4 => 0x7ffffffff
  | 5 => 0x7dddddddd
  | 6 => 0x7eeeeeeee
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 9
  | 4 => 15
  | 5 => 1
  | _ => 0
def st_3 : Nat → List Nat
  | 0 => [5,9,10,17]
  | 1 => [5,11,14,17]
  | 2 => [5,9,14,17]
  | 3 => [5,8,14,17]
  | 4 => [5,9,14,18]
  | 5 => [5,9,14,19]
  | 6 => [5,9,14,15]
  | 7 => [5,7,14,21]
  | 8 => [5,9,13,22]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0xabb01d7
  | 1 => 0xeda0edc
  | 2 => 0x217f3ab8
  | 3 => 0x29f8cd13
  | 4 => 0x30664a72
  | 5 => 0x3d198b75
  | 6 => 0x4a5f17e0
  | 7 => 0x4fabacef
  | 8 => 0x57bd58c8
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [5,9,14,17]
  | 1 => [0,5,9,14]
  | 2 => [5,9,14,17,20]
  | 3 => [5,9,14,16,17]
  | 4 => [5,6,9,14,17]
  | 5 => [5,9,14,17,22]
  | 6 => [5,9,13,14,17]
  | 7 => [4,5,9,14,17]
  | 8 => [2,5,9,14,17]
  | 9 => [0,5,9,14,17]
  | 10 => [2,9,14,17]
  | 11 => [1,5,9,14,17]
  | 12 => [5,9,12,14,17]
  | 13 => [1,5,14,17]
  | 14 => [3,5,9,14,17]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0x217f3ab8
  | 1 => 0x3ef7d626
  | 2 => 0x487848c3
  | 3 => 0x496a452a
  | 4 => 0x5568db7e
  | 5 => 0x63c3d438
  | 6 => 0x677434f3
  | 7 => 0x72b478fb
  | 8 => 0x72f55c1f
  | 9 => 0x7cd45da0
  | 10 => 0x8ffa1bd5
  | 11 => 0xa5def83b
  | 12 => 0xae926736
  | 13 => 0xb9567378
  | 14 => 0xd1624774
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [5,9,14,17]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0x217f3ab8
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_x0 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_x0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_x0 == dom_x5_x0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_x0 goalM u ys) : RunD dom_x5_x0 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_x0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x5_x0 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_x0 roots_x5_x0 goal_x5_x0 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_x0 goal_x5_x0 := by
    have h0 : isConstB dom_x5_x0 goal_x5_x0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_x0
theorem low_x5_x0 : Lower dom_x5_x0 roots_x5_x0 goal_x5_x0 6 := S_x5_x0.noCircuit

namespace S_x5_x1
def pairsG : List (Nat × Nat) := [(32, 37), (32, 41), (32, 49), (32, 60), (33, 37), (33, 41), (33, 49), (33, 60), (36, 37), (36, 41), (36, 49), (36, 60), (40, 37), (40, 41), (40, 49), (40, 60), (44, 37), (44, 41), (44, 49), (44, 60), (48, 37), (48, 41), (48, 49), (48, 60), (52, 37), (52, 41), (52, 49), (52, 60), (56, 37), (56, 41), (56, 49), (56, 60), (44, 45), (52, 53), (56, 57)]
def r1sG : List Nat := [32, 32, 32, 32, 33, 33, 33, 33, 36, 36, 36, 36, 40, 40, 40, 40, 44, 44, 44, 44, 48, 48, 48, 48, 52, 52, 52, 52, 56, 56, 56, 56, 44, 52, 56]
def r2sG : List Nat := [37, 41, 49, 60, 37, 41, 49, 60, 37, 41, 49, 60, 37, 41, 49, 60, 37, 41, 49, 60, 37, 41, 49, 60, 37, 41, 49, 60, 37, 41, 49, 60, 45, 53, 57]
def mpG : Nat := 0x7ffffffff
def xsM : List Nat := roots_x5_x1.map (· &&& dom_x5_x1)
def goalM : Nat := goal_x5_x1 &&& dom_x5_x1
def wireAt_b0 : Nat → Nat
  | 0 => 0x333300000000
  | 1 => 0x33003300000000
  | 2 => 0x303030300000000
  | 3 => 0x1111111100000000
  | 4 => 0x2020202000000000
  | 5 => 0x2200220000000000
  | 6 => 0x2222222200000000
  | 7 => 0x3000300000000000
  | 8 => 0x3020302000000000
  | 9 => 0x3030303000000000
  | 10 => 0x3230323000000000
  | 11 => 0x3232000000000000
  | 12 => 0x3232323200000000
  | 13 => 0x3300000000000000
  | 14 => 0x3300220000000000
  | 15 => 0x3300330000000000
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0x3320332000000000
  | 1 => 0x3330333000000000
  | 2 => 0x3333000000000000
  | 3 => 0x3333220000000000
  | 4 => 0x3333222200000000
  | 5 => 0x3333303000000000
  | 6 => 0x3333330000000000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => 0x1000fffff
  | 1 => 0x20ff00fff
  | 2 => 0x4f0f0f0ff
  | 3 => 0x7ffffff0f
  | 4 => 0
  | 5 => 0
  | 6 => 0xf0
  | 7 => 0x1000f0000
  | 8 => 0x1000f0000
  | 9 => 0x30f0f0f00
  | 10 => 0x30f0f0f00
  | 11 => 0x20f000000
  | 12 => 0x30f0f0ff0
  | 13 => 0x4f0000000
  | 14 => 0x4f0000000
  | 15 => 0x5f00ff000
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => 0x5f00ff000
  | 1 => 0x7ff0fff00
  | 2 => 0x6fff00000
  | 3 => 0x6fff00000
  | 4 => 0x6fff000f0
  | 5 => 0x7ffff0f00
  | 6 => 0x7fffff000
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => 0x133333333
  | 1 => 0x255555555
  | 2 => 0x466666666
  | 3 => 0x88888888
  | 4 => 0x311111111
  | 5 => 0x522222222
  | 6 => 0x777777777
  | 7 => 0x188888888
  | 8 => 0x399999999
  | 9 => 0x399999999
  | 10 => 0x7bbbbbbbb
  | 11 => 0x6cccccccc
  | 12 => 0x7ffffffff
  | 13 => 0x488888888
  | 14 => 0x5aaaaaaaa
  | 15 => 0x5aaaaaaaa
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => 0x7bbbbbbbb
  | 1 => 0x7bbbbbbbb
  | 2 => 0x6cccccccc
  | 3 => 0x7eeeeeeee
  | 4 => 0x7ffffffff
  | 5 => 0x7dddddddd
  | 6 => 0x7eeeeeeee
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 3 => 9
  | 4 => 15
  | 5 => 1
  | _ => 0
def st_3 : Nat → List Nat
  | 0 => [6,9,14,18]
  | 1 => [6,7,17,18]
  | 2 => [6,8,15,18]
  | 3 => [6,9,15,18]
  | 4 => [6,9,16,18]
  | 5 => [6,9,11,15]
  | 6 => [6,10,15,18]
  | 7 => [6,9,13,22]
  | 8 => [6,9,15,19]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x1e86e5dd
  | 1 => 0x3626691a
  | 2 => 0x3d38d893
  | 3 => 0x404f3664
  | 4 => 0x4178424d
  | 5 => 0x437c5318
  | 6 => 0x4474444f
  | 7 => 0x617a90da
  | 8 => 0x9b3fcb72
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [6,9,15,18,20]
  | 1 => [1,6,9,15,18]
  | 2 => [3,9,15,18]
  | 3 => [6,9,15,18]
  | 4 => [4,6,9,15,18]
  | 5 => [0,6,9,15]
  | 6 => [6,9,13,15,18]
  | 7 => [6,9,15,18,21]
  | 8 => [6,9,12,15,18]
  | 9 => [6,9,15,18,22]
  | 10 => [6,7,9,15,18]
  | 11 => [2,6,9,15,18]
  | 12 => [3,6,9,15,18]
  | 13 => [5,6,9,15,18]
  | 14 => [2,6,15,18]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0x1698ed91
  | 1 => 0x29e61417
  | 2 => 0x34576818
  | 3 => 0x404f3664
  | 4 => 0x5134bcc2
  | 5 => 0x51b2e97e
  | 6 => 0x54665211
  | 7 => 0x5c8f147f
  | 8 => 0x6d0865b4
  | 9 => 0x7aaf45ef
  | 10 => 0x7c188d12
  | 11 => 0x8eb9e2cd
  | 12 => 0x91c557cb
  | 13 => 0xd5ef4d68
  | 14 => 0xd9246cde
  | _ => 0

def st_5 : Nat → List Nat
  | 0 => [6,9,15,18]
  | _ => []

def ht_5 : Nat → Nat
  | 0 => 0x404f3664
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_x1 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_x1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_x1 == dom_x5_x1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_x1 goalM u ys) : RunD dom_x5_x1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_x1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_x5_x1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_x1 roots_x5_x1 goal_x5_x1 6 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_x1 goal_x5_x1 := by
    have h0 : isConstB dom_x5_x1 goal_x5_x1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_x1
theorem low_x5_x1 : Lower dom_x5_x1 roots_x5_x1 goal_x5_x1 6 := S_x5_x1.noCircuit

namespace S_x5_x2
def pairsG : List (Nat × Nat) := [(32, 35), (32, 41), (32, 42), (32, 49), (32, 50), (33, 35), (33, 41), (33, 42), (33, 49), (33, 50), (34, 35), (34, 41), (34, 42), (34, 49), (34, 50), (40, 35), (40, 41), (40, 42), (40, 49), (40, 50), (48, 35), (48, 41), (48, 42), (48, 49), (48, 50), (56, 35), (56, 41), (56, 42), (56, 49), (56, 50), (56, 57), (56, 58)]
def r1sG : List Nat := [32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 40, 40, 40, 40, 40, 48, 48, 48, 48, 48, 56, 56, 56, 56, 56, 56, 56]
def r2sG : List Nat := [35, 41, 42, 49, 50, 35, 41, 42, 49, 50, 35, 41, 42, 49, 50, 35, 41, 42, 49, 50, 35, 41, 42, 49, 50, 35, 41, 42, 49, 50, 57, 58]
def mpG : Nat := 0xffffffff
def xsM : List Nat := roots_x5_x2.map (· &&& dom_x5_x2)
def goalM : Nat := goal_x5_x2 &&& dom_x5_x2
def wireAt : Nat → Nat
  | 0 => 0xa0a0a0a00000000
  | 1 => 0xc0c0c0c00000000
  | 2 => 0xf000f0000000000
  | 3 => 0xf0f000000000000
  | 4 => 0xf0f0f0000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x3e0
  | 1 => 0x7c00
  | 2 => 0xfe0f8000
  | 3 => 0xfff00000
  | 4 => 0xffff8000
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x56b5ad6b
  | 1 => 0xab5ad6b5
  | 2 => 0xcc6318c6
  | 3 => 0xf18c6318
  | 4 => 0xfdef7bde
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,4]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x845451f5
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,4]
  | 1 => [0,1,2,3]
  | 2 => [0,1,2,4]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x845451f5
  | 1 => 0x96cfe118
  | 2 => 0xe204cd83
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,1,2,3]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0x96cfe118
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_x2 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_x2 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xff000000ff00, 8)], [(0x2222222222222222, 1), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_x2 == dom_x5_x2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_x2 goalM u ys) : RunD dom_x5_x2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_x2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x5_x2 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_x2 roots_x5_x2 goal_x5_x2 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_x2 goal_x5_x2 := by
    have h0 : isConstB dom_x5_x2 goal_x5_x2 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_x2
theorem low_x5_x2 : Lower dom_x5_x2 roots_x5_x2 goal_x5_x2 5 := S_x5_x2.noCircuit

namespace S_x5_x3
def pairsG : List (Nat × Nat) := [(32, 35), (32, 37), (32, 38), (32, 49), (32, 50), (33, 35), (33, 37), (33, 38), (33, 49), (33, 50), (34, 35), (34, 37), (34, 38), (34, 49), (34, 50), (36, 35), (36, 37), (36, 38), (36, 49), (36, 50), (48, 35), (48, 37), (48, 38), (48, 49), (48, 50), (52, 35), (52, 37), (52, 38), (52, 49), (52, 50), (52, 53), (52, 54)]
def r1sG : List Nat := [32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 48, 48, 48, 48, 48, 52, 52, 52, 52, 52, 52, 52]
def r2sG : List Nat := [35, 37, 38, 49, 50, 35, 37, 38, 49, 50, 35, 37, 38, 49, 50, 35, 37, 38, 49, 50, 35, 37, 38, 49, 50, 35, 37, 38, 49, 50, 53, 54]
def mpG : Nat := 0xffffffff
def xsM : List Nat := roots_x5_x3.map (· &&& dom_x5_x3)
def goalM : Nat := goal_x5_x3 &&& dom_x5_x3
def wireAt : Nat → Nat
  | 0 => 0xaa00aa00000000
  | 1 => 0xcc00cc00000000
  | 2 => 0xf000f000000000
  | 3 => 0xff000000000000
  | 4 => 0xff00f000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x3e0
  | 1 => 0x7c00
  | 2 => 0xfe0f8000
  | 3 => 0xfff00000
  | 4 => 0xffff8000
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x56b5ad6b
  | 1 => 0xab5ad6b5
  | 2 => 0xcc6318c6
  | 3 => 0xf18c6318
  | 4 => 0xfdef7bde
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,4]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0xd0aaf606
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,2,3]
  | 1 => [0,1,2,4]
  | 2 => [0,1,4]
  | 3 => [0,1,3,4]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x27e14a88
  | 1 => 0xacd13989
  | 2 => 0xd0aaf606
  | 3 => 0xe4f6136f
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,1,2,3]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0x27e14a88
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_x3 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_x3 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_x3 == dom_x5_x3) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_x3 goalM u ys) : RunD dom_x5_x3 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_x3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x5_x3 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_x3 roots_x5_x3 goal_x5_x3 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_x3 goal_x5_x3 := by
    have h0 : isConstB dom_x5_x3 goal_x5_x3 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_x3
theorem low_x5_x3 : Lower dom_x5_x3 roots_x5_x3 goal_x5_x3 5 := S_x5_x3.noCircuit

namespace S_x5_x4
def pairsG : List (Nat × Nat) := [(32, 35), (32, 37), (32, 38), (32, 41), (32, 42), (33, 35), (33, 37), (33, 38), (33, 41), (33, 42), (34, 35), (34, 37), (34, 38), (34, 41), (34, 42), (36, 35), (36, 37), (36, 38), (36, 41), (36, 42), (40, 35), (40, 37), (40, 38), (40, 41), (40, 42), (44, 35), (44, 37), (44, 38), (44, 41), (44, 42), (44, 45), (44, 46)]
def r1sG : List Nat := [32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 44, 44, 44, 44, 44, 44, 44]
def r2sG : List Nat := [35, 37, 38, 41, 42, 35, 37, 38, 41, 42, 35, 37, 38, 41, 42, 35, 37, 38, 41, 42, 35, 37, 38, 41, 42, 35, 37, 38, 41, 42, 45, 46]
def mpG : Nat := 0xffffffff
def xsM : List Nat := roots_x5_x4.map (· &&& dom_x5_x4)
def goalM : Nat := goal_x5_x4 &&& dom_x5_x4
def wireAt : Nat → Nat
  | 0 => 0xaaaa00000000
  | 1 => 0xcccc00000000
  | 2 => 0xf0f000000000
  | 3 => 0xff0000000000
  | 4 => 0xfff000000000
  | _ => 0

def p1At : Nat → Nat
  | 0 => 0x3e0
  | 1 => 0x7c00
  | 2 => 0xfe0f8000
  | 3 => 0xfff00000
  | 4 => 0xffff8000
  | _ => 0

def p2At : Nat → Nat
  | 0 => 0x56b5ad6b
  | 1 => 0xab5ad6b5
  | 2 => 0xcc6318c6
  | 3 => 0xf18c6318
  | 4 => 0xfdef7bde
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [0,1,4]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0xe6848eec
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [0,1,3,4]
  | 1 => [0,1,2,3]
  | 2 => [0,1,2,4]
  | 3 => [0,1,4]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x4e085617
  | 1 => 0xca58d992
  | 2 => 0xd793feb4
  | 3 => 0xe6848eec
  | _ => 0

def st_4 : Nat → List Nat
  | 0 => [0,1,2,3]
  | _ => []

def ht_4 : Nat → Nat
  | 0 => 0xca58d992
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def chAt : Nat → Nat → Nat
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5_x4 goalM u ys := by
  simp [cutHitH, checkCutByIdx] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5_x4 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5_x4 == dom_x5_x4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5_x4 goalM u ys) : RunD dom_x5_x4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5_x4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_x5_x4 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5_x4 roots_x5_x4 goal_x5_x4 5 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5_x4 goal_x5_x4 := by
    have h0 : isConstB dom_x5_x4 goal_x5_x4 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5_x4
theorem low_x5_x4 : Lower dom_x5_x4 roots_x5_x4 goal_x5_x4 5 := S_x5_x4.noCircuit

namespace S_x5
def pairsG : List (Nat × Nat) := [(32, 35), (32, 37), (32, 38), (32, 41), (32, 42), (32, 49), (32, 50), (32, 60), (33, 35), (33, 37), (33, 38), (33, 41), (33, 42), (33, 49), (33, 50), (33, 60), (34, 35), (34, 37), (34, 38), (34, 41), (34, 42), (34, 49), (34, 50), (34, 60), (36, 35), (36, 37), (36, 38), (36, 41), (36, 42), (36, 49), (36, 50), (36, 60), (40, 35), (40, 37), (40, 38), (40, 41), (40, 42), (40, 49), (40, 50), (40, 60), (44, 35), (44, 37), (44, 38), (44, 41), (44, 42), (44, 49), (44, 50), (44, 60), (48, 35), (48, 37), (48, 38), (48, 41), (48, 42), (48, 49), (48, 50), (48, 60), (52, 35), (52, 37), (52, 38), (52, 41), (52, 42), (52, 49), (52, 50), (52, 60), (56, 35), (56, 37), (56, 38), (56, 41), (56, 42), (56, 49), (56, 50), (56, 60), (44, 45), (44, 46), (52, 53), (52, 54), (56, 57), (56, 58)]
def r1sG : List Nat := [32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 36, 36, 36, 36, 36, 36, 36, 36, 40, 40, 40, 40, 40, 40, 40, 40, 44, 44, 44, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 48, 48, 48, 52, 52, 52, 52, 52, 52, 52, 52, 56, 56, 56, 56, 56, 56, 56, 56, 44, 44, 52, 52, 56, 56]
def r2sG : List Nat := [35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 35, 37, 38, 41, 42, 49, 50, 60, 45, 46, 53, 54, 57, 58]
def mpG : Nat := ((0x3fff <<< 64) ||| 0xffffffffffffffff)
def xsM : List Nat := roots_x5.map (· &&& dom_x5)
def goalM : Nat := goal_x5 &&& dom_x5
def wireAt_b0 : Nat → Nat
  | 0 => 0xf00000000
  | 1 => 0x5500000000
  | 2 => 0xff00000000
  | 3 => 0xf0f00000000
  | 4 => 0x111100000000
  | 5 => 0x555500000000
  | 6 => 0xeeee00000000
  | 7 => 0xfafa00000000
  | 8 => 0xfff000000000
  | 9 => 0xffff00000000
  | 10 => 0x3000300000000
  | 11 => 0xf000f00000000
  | 12 => 0xf0f0f00000000
  | 13 => 0x33333300000000
  | 14 => 0x55005500000000
  | 15 => 0xf000f000000000
  | _ => 0
def wireAt_b1 : Nat → Nat
  | 0 => 0xff00cc00000000
  | 1 => 0xff00ff00000000
  | 2 => 0x101010100000000
  | 3 => 0x303030300000000
  | 4 => 0x505555500000000
  | 5 => 0xe0e0e0e00000000
  | 6 => 0xf000f0000000000
  | 7 => 0xf0f0a0a00000000
  | 8 => 0xf0f0f0000000000
  | 9 => 0xf0f0f0f00000000
  | 10 => 0x1111111100000000
  | 11 => 0x3333333300000000
  | 12 => 0x5555555500000000
  | 13 => 0xaaaaaaaa00000000
  | 14 => 0xaaafaaaf00000000
  | 15 => 0xaabbaabb00000000
  | _ => 0
def wireAt_b2 : Nat → Nat
  | 0 => 0xabababab00000000
  | 1 => 0xcccccccc00000000
  | 2 => 0xccccccff00000000
  | 3 => 0xe0e0e0e000000000
  | 4 => 0xee00ee0000000000
  | 5 => 0xeee0eee000000000
  | 6 => 0xeeee000000000000
  | 7 => 0xeeeee0e000000000
  | 8 => 0xeeeeee0000000000
  | 9 => 0xeeeeeeee00000000
  | 10 => 0xf000f00000000000
  | 11 => 0xf0a0f0a000000000
  | 12 => 0xf0c0f0c000000000
  | 13 => 0xf0e0f0e000000000
  | 14 => 0xf0f0000000000000
  | 15 => 0xf0f00f0f00000000
  | _ => 0
def wireAt_b3 : Nat → Nat
  | 0 => 0xf0f0c0c000000000
  | 1 => 0xf0f0e0e000000000
  | 2 => 0xf0f0f00000000000
  | 3 => 0xf0f0f0f000000000
  | 4 => 0xf0f0f0ff00000000
  | 5 => 0xf0f0f1f100000000
  | 6 => 0xf0f5f0f500000000
  | 7 => 0xf1f1f1f100000000
  | 8 => 0xfaaafaaa00000000
  | 9 => 0xfac8fac800000000
  | 10 => 0xfafa000000000000
  | 11 => 0xfafaaaaa00000000
  | 12 => 0xfafafafa00000000
  | 13 => 0xfc00fc0000000000
  | 14 => 0xfca8fca800000000
  | 15 => 0xfcccfccc00000000
  | _ => 0
def wireAt_b4 : Nat → Nat
  | 0 => 0xfcfc000000000000
  | 1 => 0xfcfca8a800000000
  | 2 => 0xfcfccccc00000000
  | 3 => 0xfcfcfc0000000000
  | 4 => 0xfcfcfcfc00000000
  | 5 => 0xfe00fe0000000000
  | 6 => 0xfeeefeee00000000
  | 7 => 0xfefe000000000000
  | 8 => 0xfefee0e000000000
  | 9 => 0xfefeeeee00000000
  | 10 => 0xfefef0f000000000
  | 11 => 0xfefefef000000000
  | 12 => 0xfefefefe00000000
  | 13 => 0xff00000000000000
  | 14 => 0xff00aa0000000000
  | 15 => 0xff00f00000000000
  | _ => 0
def wireAt_b5 : Nat → Nat
  | 0 => 0xff00ff0000000000
  | 1 => 0xff00ff0f00000000
  | 2 => 0xff00ff3300000000
  | 3 => 0xff00fff000000000
  | 4 => 0xffaaaaaa00000000
  | 5 => 0xffaaffaa00000000
  | 6 => 0xffccaa8800000000
  | 7 => 0xffcccccc00000000
  | 8 => 0xffccffcc00000000
  | 9 => 0xffe0ffe000000000
  | 10 => 0xffee000000000000
  | 11 => 0xffeeeeee00000000
  | 12 => 0xffeeffe000000000
  | 13 => 0xffeeffee00000000
  | 14 => 0xfff0000000000000
  | 15 => 0xfff0aaa000000000
  | _ => 0
def wireAt_b6 : Nat → Nat
  | 0 => 0xfff0f0f000000000
  | 1 => 0xfff0fff000000000
  | 2 => 0xfffafffa00000000
  | 3 => 0xfffcfcfc00000000
  | 4 => 0xfffcfffc00000000
  | 5 => 0xfffefffe00000000
  | 6 => 0xffff000000000000
  | 7 => 0xffff001100000000
  | 8 => 0xffff010100000000
  | 9 => 0xffff050500000000
  | 10 => 0xffff111100000000
  | 11 => 0xffffaaaa00000000
  | 12 => 0xffffcccc00000000
  | 13 => 0xffffe0e000000000
  | 14 => 0xffffeeee00000000
  | 15 => 0xfffff0f000000000
  | _ => 0
def wireAt_b7 : Nat → Nat
  | 0 => 0xfffffafa00000000
  | 1 => 0xfffffcfc00000000
  | 2 => 0xffffff0000000000
  | 3 => 0xffffffaa00000000
  | 4 => 0xffffffcc00000000
  | 5 => 0xffffffee00000000
  | 6 => 0xfffffff000000000
  | 7 => 0xfffffffc00000000
  | _ => 0
def wireAt (i : Nat) : Nat :=
  match i / 16 with
  | 0 => wireAt_b0 (i % 16)
  | 1 => wireAt_b1 (i % 16)
  | 2 => wireAt_b2 (i % 16)
  | 3 => wireAt_b3 (i % 16)
  | 4 => wireAt_b4 (i % 16)
  | 5 => wireAt_b5 (i % 16)
  | 6 => wireAt_b6 (i % 16)
  | 7 => wireAt_b7 (i % 16)
  | _ => 0

def p1At_b0 : Nat → Nat
  | 0 => 0xffffff
  | 1 => 0xffff00ff
  | 2 => 0xffffffff
  | 3 => 0xff00ffffff
  | 4 => ((0x300 <<< 64) ||| 0xffffff0000ff)
  | 5 => ((0x300 <<< 64) ||| 0xffffffff00ff)
  | 6 => 0xffff00
  | 7 => ((0x300 <<< 64) ||| 0xff00ff00ff00)
  | 8 => ((0x300 <<< 64) ||| 0xffffff000000)
  | 9 => ((0x300 <<< 64) ||| 0xffffffffffff)
  | 10 => 0xff00000000ffff
  | 11 => 0xff000000ffffff
  | 12 => 0xff00ff00ffffff
  | 13 => ((0xf00 <<< 64) ||| 0xffffffffff00ffff)
  | 14 => ((0xc00 <<< 64) ||| 0xffff0000ffff00ff)
  | 15 => ((0xc00 <<< 64) ||| 0xff000000ff000000)
  | _ => 0
def p1At_b1 : Nat → Nat
  | 0 => ((0xc00 <<< 64) ||| 0xffff000000ff0000)
  | 1 => ((0xc00 <<< 64) ||| 0xffff0000ffffffff)
  | 2 => ((0x30ff <<< 64) ||| 0xff00ff000000ff)
  | 3 => ((0x30ff <<< 64) ||| 0xff00ff0000ffff)
  | 4 => ((0x33ff <<< 64) ||| 0xffffffffff00ff)
  | 5 => 0xffff00
  | 6 => ((0x30ff <<< 64) ||| 0xff00000000)
  | 7 => ((0x30ff <<< 64) ||| 0xff00000000ff00)
  | 8 => ((0x30ff <<< 64) ||| 0xff00ff00000000)
  | 9 => ((0x30ff <<< 64) ||| 0xff00ff00ffffff)
  | 10 => ((0x3fff <<< 64) ||| 0xffffffffff0000ff)
  | 11 => ((0x3fff <<< 64) ||| 0xffffffffff00ffff)
  | 12 => ((0x3fff <<< 64) ||| 0xffffffffffff00ff)
  | 13 => 0xff00
  | 14 => 0xff000000ffffff
  | 15 => ((0xc00 <<< 64) ||| 0xffff0000ff00ffff)
  | _ => 0
def p1At_b2 : Nat → Nat
  | 0 => ((0x30ff <<< 64) ||| 0xff00ff0000ffff)
  | 1 => 0xff0000
  | 2 => 0xffffffff
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0xffff00
  | 10 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 11 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 12 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 13 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 14 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 15 => ((0xc00 <<< 64) ||| 0xff0000ff00ffffff)
  | _ => 0
def p1At_b3 : Nat → Nat
  | 0 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 1 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 2 => ((0xf00 <<< 64) ||| 0xff00ff0000000000)
  | 3 => ((0xf00 <<< 64) ||| 0xff00ff00ff000000)
  | 4 => ((0xf00 <<< 64) ||| 0xff00ff00ffffffff)
  | 5 => ((0xf00 <<< 64) ||| 0xff00ffffff0000ff)
  | 6 => ((0xf00 <<< 64) ||| 0xffffff00ffff00ff)
  | 7 => ((0x3fff <<< 64) ||| 0xffffffffff0000ff)
  | 8 => ((0x300 <<< 64) ||| 0xff000000ff00)
  | 9 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 10 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 11 => ((0xc00 <<< 64) ||| 0xff0000000000ff00)
  | 12 => ((0xf00 <<< 64) ||| 0xff00ff00ff00ff00)
  | 13 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 14 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 15 => ((0x300 <<< 64) ||| 0xff0000ff0000)
  | _ => 0
def p1At_b4 : Nat → Nat
  | 0 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 1 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 2 => ((0xc00 <<< 64) ||| 0xff00000000ff0000)
  | 3 => ((0xf00 <<< 64) ||| 0xff00ff0000000000)
  | 4 => ((0xf00 <<< 64) ||| 0xff00ff00ffff0000)
  | 5 => ((0x300 <<< 64) ||| 0xff0000000000)
  | 6 => ((0x300 <<< 64) ||| 0xff0000ffff00)
  | 7 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 8 => ((0xc00 <<< 64) ||| 0xff00000000000000)
  | 9 => ((0xc00 <<< 64) ||| 0xff00000000ffff00)
  | 10 => ((0xf00 <<< 64) ||| 0xff00ff00ff000000)
  | 11 => ((0xf00 <<< 64) ||| 0xff00ff00ff000000)
  | 12 => ((0xf00 <<< 64) ||| 0xff00ff00ffffff00)
  | 13 => ((0x30ff <<< 64) ||| 0)
  | 14 => ((0x30ff <<< 64) ||| 0)
  | 15 => ((0x33ff <<< 64) ||| 0xff0000000000)
  | _ => 0
def p1At_b5 : Nat → Nat
  | 0 => ((0x33ff <<< 64) ||| 0xffff00000000)
  | 1 => ((0x33ff <<< 64) ||| 0xffff00ffffff)
  | 2 => ((0x33ff <<< 64) ||| 0xffffff00ffff)
  | 3 => ((0x33ff <<< 64) ||| 0xffffff000000)
  | 4 => ((0x30ff <<< 64) ||| 0xff00)
  | 5 => ((0x33ff <<< 64) ||| 0xffff0000ff00)
  | 6 => ((0x30ff <<< 64) ||| 0)
  | 7 => ((0x30ff <<< 64) ||| 0xff0000)
  | 8 => ((0x33ff <<< 64) ||| 0xffff00ff0000)
  | 9 => ((0x33ff <<< 64) ||| 0xffff00000000)
  | 10 => ((0x30ff <<< 64) ||| 0)
  | 11 => ((0x30ff <<< 64) ||| 0xffff00)
  | 12 => ((0x33ff <<< 64) ||| 0xffff00000000)
  | 13 => ((0x33ff <<< 64) ||| 0xffff00ffff00)
  | 14 => ((0x3cff <<< 64) ||| 0xff00000000000000)
  | 15 => ((0x3cff <<< 64) ||| 0xff00000000000000)
  | _ => 0
def p1At_b6 : Nat → Nat
  | 0 => ((0x3fff <<< 64) ||| 0xff00ff00ff000000)
  | 1 => ((0x3fff <<< 64) ||| 0xff00ffffff000000)
  | 2 => ((0x3fff <<< 64) ||| 0xff00ffffff00ff00)
  | 3 => ((0x3fff <<< 64) ||| 0xff00ff00ffff0000)
  | 4 => ((0x3fff <<< 64) ||| 0xff00ffffffff0000)
  | 5 => ((0x3fff <<< 64) ||| 0xff00ffffffffff00)
  | 6 => ((0x3cff <<< 64) ||| 0xffff000000000000)
  | 7 => ((0x3cff <<< 64) ||| 0xffff0000ff0000ff)
  | 8 => ((0x3cff <<< 64) ||| 0xffff00ff000000ff)
  | 9 => ((0x3cff <<< 64) ||| 0xffff00ff00ff00ff)
  | 10 => ((0x3fff <<< 64) ||| 0xffffffffff0000ff)
  | 11 => ((0x3cff <<< 64) ||| 0xffff00000000ff00)
  | 12 => ((0x3cff <<< 64) ||| 0xffff000000ff0000)
  | 13 => ((0x3cff <<< 64) ||| 0xffff000000000000)
  | 14 => ((0x3cff <<< 64) ||| 0xffff000000ffff00)
  | 15 => ((0x3fff <<< 64) ||| 0xffffff00ff000000)
  | _ => 0
def p1At_b7 : Nat → Nat
  | 0 => ((0x3fff <<< 64) ||| 0xffffff00ff00ff00)
  | 1 => ((0x3fff <<< 64) ||| 0xffffff00ffff0000)
  | 2 => ((0x3fff <<< 64) ||| 0xffffffff00000000)
  | 3 => ((0x3fff <<< 64) ||| 0xffffffff0000ff00)
  | 4 => ((0x3fff <<< 64) ||| 0xffffffff00ff0000)
  | 5 => ((0x3fff <<< 64) ||| 0xffffffff00ffff00)
  | 6 => ((0x3fff <<< 64) ||| 0xffffffffff000000)
  | 7 => ((0x3fff <<< 64) ||| 0xffffffffffff0000)
  | _ => 0
def p1At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p1At_b0 (i % 16)
  | 1 => p1At_b1 (i % 16)
  | 2 => p1At_b2 (i % 16)
  | 3 => p1At_b3 (i % 16)
  | 4 => p1At_b4 (i % 16)
  | 5 => p1At_b5 (i % 16)
  | 6 => p1At_b6 (i % 16)
  | 7 => p1At_b7 (i % 16)
  | _ => 0

def p2At_b0 : Nat → Nat
  | 0 => ((0x1 <<< 64) ||| 0x101010101010101)
  | 1 => ((0x4 <<< 64) ||| 0x404040404040404)
  | 2 => ((0x7 <<< 64) ||| 0x707070707070707)
  | 3 => ((0x19 <<< 64) ||| 0x1919191919191919)
  | 4 => 0
  | 5 => ((0x214 <<< 64) ||| 0x1414141414141414)
  | 6 => ((0x31f <<< 64) ||| 0x1f1f1f1f1f1f1f1f)
  | 7 => ((0x30f <<< 64) ||| 0xf0f0f0f0f0f0f0f)
  | 8 => ((0x31e <<< 64) ||| 0x1e1e1e1e1e1e1e1e)
  | 9 => ((0x31f <<< 64) ||| 0x1f1f1f1f1f1f1f1f)
  | 10 => ((0x20 <<< 64) ||| 0x2020202020202020)
  | 11 => ((0x61 <<< 64) ||| 0x6161616161616161)
  | 12 => ((0x79 <<< 64) ||| 0x7979797979797979)
  | 13 => ((0x52a <<< 64) ||| 0x2a2a2a2a2a2a2a2a)
  | 14 => ((0x844 <<< 64) ||| 0x4444444444444444)
  | 15 => ((0xc06 <<< 64) ||| 0x606060606060606)
  | _ => 0
def p2At_b1 : Nat → Nat
  | 0 => ((0xc65 <<< 64) ||| 0x6565656565656565)
  | 1 => ((0xc67 <<< 64) ||| 0x6767676767676767)
  | 2 => 0
  | 3 => ((0x1028 <<< 64) ||| 0x2828282828282828)
  | 4 => ((0x2254 <<< 64) ||| 0x5454545454545454)
  | 5 => ((0x3079 <<< 64) ||| 0x7979797979797979)
  | 6 => ((0x3018 <<< 64) ||| 0x1818181818181818)
  | 7 => ((0x3069 <<< 64) ||| 0x6969696969696969)
  | 8 => ((0x3078 <<< 64) ||| 0x7878787878787878)
  | 9 => ((0x3079 <<< 64) ||| 0x7979797979797979)
  | 10 => ((0x80 <<< 64) ||| 0x8080808080808080)
  | 11 => ((0x15aa <<< 64) ||| 0xaaaaaaaaaaaaaaaa)
  | 12 => ((0x2ad4 <<< 64) ||| 0xd4d4d4d4d4d4d4d4)
  | 13 => ((0x152b <<< 64) ||| 0x2b2b2b2b2b2b2b2b)
  | 14 => ((0x156b <<< 64) ||| 0x6b6b6b6b6b6b6b6b)
  | 15 => ((0x152b <<< 64) ||| 0x2b2b2b2b2b2b2b2b)
  | _ => 0
def p2At_b2 : Nat → Nat
  | 0 => ((0x152b <<< 64) ||| 0x2b2b2b2b2b2b2b2b)
  | 1 => ((0x2a55 <<< 64) ||| 0x5555555555555555)
  | 2 => ((0x2a57 <<< 64) ||| 0x5757575757575757)
  | 3 => ((0xf06 <<< 64) ||| 0x606060606060606)
  | 4 => ((0x3318 <<< 64) ||| 0x1818181818181818)
  | 5 => ((0x3f1e <<< 64) ||| 0x1e1e1e1e1e1e1e1e)
  | 6 => ((0x3c60 <<< 64) ||| 0x6060606060606060)
  | 7 => ((0x3f66 <<< 64) ||| 0x6666666666666666)
  | 8 => ((0x3f78 <<< 64) ||| 0x7878787878787878)
  | 9 => ((0x3f7f <<< 64) ||| 0x7f7f7f7f7f7f7f7f)
  | 10 => ((0x380 <<< 64) ||| 0x8080808080808080)
  | 11 => ((0x782 <<< 64) ||| 0x8282828282828282)
  | 12 => ((0xb84 <<< 64) ||| 0x8484848484848484)
  | 13 => ((0xf86 <<< 64) ||| 0x8686868686868686)
  | 14 => ((0xc80 <<< 64) ||| 0x8080808080808080)
  | 15 => ((0xc99 <<< 64) ||| 0x9999999999999999)
  | _ => 0
def p2At_b3 : Nat → Nat
  | 0 => ((0xe84 <<< 64) ||| 0x8484848484848484)
  | 1 => ((0xf86 <<< 64) ||| 0x8686868686868686)
  | 2 => ((0xf80 <<< 64) ||| 0x8080808080808080)
  | 3 => ((0xf86 <<< 64) ||| 0x8686868686868686)
  | 4 => ((0xf87 <<< 64) ||| 0x8787878787878787)
  | 5 => ((0xf86 <<< 64) ||| 0x8686868686868686)
  | 6 => ((0xfc6 <<< 64) ||| 0xc6c6c6c6c6c6c6c6)
  | 7 => ((0xf86 <<< 64) ||| 0x8686868686868686)
  | 8 => ((0x17ab <<< 64) ||| 0xabababababababab)
  | 9 => ((0x1b8d <<< 64) ||| 0x8d8d8d8d8d8d8d8d)
  | 10 => ((0x1ca0 <<< 64) ||| 0xa0a0a0a0a0a0a0a0)
  | 11 => ((0x1dab <<< 64) ||| 0xabababababababab)
  | 12 => ((0x1faf <<< 64) ||| 0xafafafafafafafaf)
  | 13 => ((0x2390 <<< 64) ||| 0x9090909090909090)
  | 14 => ((0x2793 <<< 64) ||| 0x9393939393939393)
  | 15 => ((0x2bd5 <<< 64) ||| 0xd5d5d5d5d5d5d5d5)
  | _ => 0
def p2At_b4 : Nat → Nat
  | 0 => ((0x2cc0 <<< 64) ||| 0xc0c0c0c0c0c0c0c0)
  | 1 => ((0x2dc3 <<< 64) ||| 0xc3c3c3c3c3c3c3c3)
  | 2 => ((0x2ed5 <<< 64) ||| 0xd5d5d5d5d5d5d5d5)
  | 3 => ((0x2fd0 <<< 64) ||| 0xd0d0d0d0d0d0d0d0)
  | 4 => ((0x2fd7 <<< 64) ||| 0xd7d7d7d7d7d7d7d7)
  | 5 => ((0x3398 <<< 64) ||| 0x9898989898989898)
  | 6 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 7 => ((0x3ce0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 8 => ((0x3fe6 <<< 64) ||| 0xe6e6e6e6e6e6e6e6)
  | 9 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 10 => ((0x3fe6 <<< 64) ||| 0xe6e6e6e6e6e6e6e6)
  | 11 => ((0x3ffe <<< 64) ||| 0xfefefefefefefefe)
  | 12 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 13 => ((0x3080 <<< 64) ||| 0x8080808080808080)
  | 14 => ((0x3188 <<< 64) ||| 0x8888888888888888)
  | 15 => ((0x3380 <<< 64) ||| 0x8080808080808080)
  | _ => 0
def p2At_b5 : Nat → Nat
  | 0 => ((0x3398 <<< 64) ||| 0x9898989898989898)
  | 1 => ((0x3399 <<< 64) ||| 0x9999999999999999)
  | 2 => ((0x339a <<< 64) ||| 0x9a9a9a9a9a9a9a9a)
  | 3 => ((0x339e <<< 64) ||| 0x9e9e9e9e9e9e9e9e)
  | 4 => ((0x35ab <<< 64) ||| 0xabababababababab)
  | 5 => ((0x37bb <<< 64) ||| 0xbbbbbbbbbbbbbbbb)
  | 6 => ((0x39c9 <<< 64) ||| 0xc9c9c9c9c9c9c9c9)
  | 7 => ((0x3ad5 <<< 64) ||| 0xd5d5d5d5d5d5d5d5)
  | 8 => ((0x3bdd <<< 64) ||| 0xdddddddddddddddd)
  | 9 => ((0x3f9e <<< 64) ||| 0x9e9e9e9e9e9e9e9e)
  | 10 => ((0x3ce0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 11 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 12 => ((0x3ffe <<< 64) ||| 0xfefefefefefefefe)
  | 13 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 14 => ((0x3c80 <<< 64) ||| 0x8080808080808080)
  | 15 => ((0x3d8a <<< 64) ||| 0x8a8a8a8a8a8a8a8a)
  | _ => 0
def p2At_b6 : Nat → Nat
  | 0 => ((0x3f86 <<< 64) ||| 0x8686868686868686)
  | 1 => ((0x3f9e <<< 64) ||| 0x9e9e9e9e9e9e9e9e)
  | 2 => ((0x3fbf <<< 64) ||| 0xbfbfbfbfbfbfbfbf)
  | 3 => ((0x3fd7 <<< 64) ||| 0xd7d7d7d7d7d7d7d7)
  | 4 => ((0x3fdf <<< 64) ||| 0xdfdfdfdfdfdfdfdf)
  | 5 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 6 => ((0x3ce0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 7 => ((0x3ce0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 8 => ((0x3ce0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 9 => ((0x3cf0 <<< 64) ||| 0xf0f0f0f0f0f0f0f0)
  | 10 => ((0x3ce0 <<< 64) ||| 0xe0e0e0e0e0e0e0e0)
  | 11 => ((0x3deb <<< 64) ||| 0xebebebebebebebeb)
  | 12 => ((0x3ef5 <<< 64) ||| 0xf5f5f5f5f5f5f5f5)
  | 13 => ((0x3fe6 <<< 64) ||| 0xe6e6e6e6e6e6e6e6)
  | 14 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 15 => ((0x3fe6 <<< 64) ||| 0xe6e6e6e6e6e6e6e6)
  | _ => 0
def p2At_b7 : Nat → Nat
  | 0 => ((0x3fef <<< 64) ||| 0xefefefefefefefef)
  | 1 => ((0x3ff7 <<< 64) ||| 0xf7f7f7f7f7f7f7f7)
  | 2 => ((0x3ff8 <<< 64) ||| 0xf8f8f8f8f8f8f8f8)
  | 3 => ((0x3ffb <<< 64) ||| 0xfbfbfbfbfbfbfbfb)
  | 4 => ((0x3ffd <<< 64) ||| 0xfdfdfdfdfdfdfdfd)
  | 5 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | 6 => ((0x3ffe <<< 64) ||| 0xfefefefefefefefe)
  | 7 => ((0x3fff <<< 64) ||| 0xffffffffffffffff)
  | _ => 0
def p2At (i : Nat) : Nat :=
  match i / 16 with
  | 0 => p2At_b0 (i % 16)
  | 1 => p2At_b1 (i % 16)
  | 2 => p2At_b2 (i % 16)
  | 3 => p2At_b3 (i % 16)
  | 4 => p2At_b4 (i % 16)
  | 5 => p2At_b5 (i % 16)
  | 6 => p2At_b6 (i % 16)
  | 7 => p2At_b7 (i % 16)
  | _ => 0

def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 120 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireSAt (i : Nat) : Nat := if i < 120 then wireAt i else 0
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 120 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) : wireDAt i = (let w := if i < 120 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi => have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega); simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 32
  | 5 => 111
  | 6 => 110
  | 7 => 13
  | 8 => 1
  | _ => 0
def st_2 : Nat → List Nat
  | 0 => [33,59,92]
  | _ => []

def ht_2 : Nat → Nat
  | 0 => 0x4931bd3a
  | _ => 0

def st_3 : Nat → List Nat
  | 0 => [41,65,80,111]
  | 1 => [29,66,88,118]
  | 2 => [33,39,59,80]
  | 3 => [29,33,71,89]
  | 4 => [29,33,72,80]
  | 5 => [29,33,46,92]
  | _ => []

def ht_3 : Nat → Nat
  | 0 => 0x4825097
  | 1 => 0x926657d
  | 2 => 0x3c307149
  | 3 => 0x91b0e632
  | 4 => 0xd860fa26
  | 5 => 0xe6563c39
  | _ => 0

def st_4_b0 : Nat → List Nat
  | 0 => [29,33,35,71,80]
  | 1 => [29,66,88,97,102]
  | 2 => [29,33,46,85,118]
  | 3 => [29,68,80,87,111]
  | 4 => [29,33,51,69,71]
  | 5 => [29,33,76,89,102]
  | 6 => [33,41,74,80,107]
  | 7 => [29,33,65,80,111]
  | 8 => [41,68,80,102,112]
  | 9 => [29,33,38,49,80]
  | 10 => [41,51,85,102,116]
  | 11 => [29,33,70,97,102]
  | 12 => [33,41,56,97,102]
  | 13 => [8,29,33,42,102]
  | 14 => [29,33,63,102,118]
  | 15 => [29,41,68,89,102]
  | _ => []
def st_4_b1 : Nat → List Nat
  | 0 => [29,33,47,80,111]
  | 1 => [41,51,88,107,114]
  | 2 => [29,63,97,102,108]
  | 3 => [29,33,74,80,110]
  | 4 => [41,68,85,97,102]
  | 5 => [41,51,62,80,102]
  | 6 => [29,33,53,80,102]
  | 7 => [29,33,51,92,102]
  | 8 => [29,51,66,88,114]
  | 9 => [41,51,80,86,102]
  | 10 => [29,33,45,80,90]
  | 11 => [29,33,51,80,103]
  | 12 => [29,33,75,80,102]
  | 13 => [41,51,80,108,112]
  | 14 => [29,33,37,42,102]
  | 15 => [29,33,51,80,104]
  | _ => []
def st_4 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_4_b0 (i % 16)
  | 1 => st_4_b1 (i % 16)
  | _ => []

def ht_4_b0 : Nat → Nat
  | 0 => 0x41722aa
  | 1 => 0xb112215
  | 2 => 0xb7c0f40
  | 3 => 0xcccd47d
  | 4 => 0xe458c46
  | 5 => 0x1391820c
  | 6 => 0x1575c3e3
  | 7 => 0x1ae50f07
  | 8 => 0x1d001382
  | 9 => 0x1fd7bdf6
  | 10 => 0x23e85c50
  | 11 => 0x2a5979ce
  | 12 => 0x2b5f19dd
  | 13 => 0x35d37211
  | 14 => 0x4030da62
  | 15 => 0x413ee2fe
  | _ => 0
def ht_4_b1 : Nat → Nat
  | 0 => 0x47ec44fe
  | 1 => 0x494c165d
  | 2 => 0x4b329430
  | 3 => 0x4ee847d2
  | 4 => 0x506ed6ae
  | 5 => 0x5183cc3f
  | 6 => 0x58f2d568
  | 7 => 0x591ef85a
  | 8 => 0x5bc410ed
  | 9 => 0x83055c9b
  | 10 => 0x988fd4b8
  | 11 => 0x99e122c8
  | 12 => 0xa4d1101e
  | 13 => 0xc6ff8317
  | 14 => 0xd1d379ae
  | 15 => 0xdc1a75ed
  | _ => 0
def ht_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_4_b0 (i % 16)
  | 1 => ht_4_b1 (i % 16)
  | _ => 0

def st_5_b0 : Nat → List Nat
  | 0 => [29,33,41,49,80,102]
  | 1 => [29,33,51,88,98,102]
  | 2 => [29,33,51,80,95,102]
  | 3 => [29,31,33,51,80,102]
  | 4 => [29,33,51,67,80,102]
  | 5 => [29,33,46,80,97,118]
  | 6 => [3,29,33,46,80]
  | 7 => [29,33,56,97,102]
  | 8 => [29,33,51,80,90,93]
  | 9 => [29,33,51,56,102,114]
  | 10 => [33,51,56,80,102,107]
  | 11 => [29,33,51,88,102,115]
  | 12 => [29,33,41,46,80,111]
  | 13 => [9,25,27,29,80]
  | 14 => [29,33,46,85,97,102]
  | 15 => [29,33,51,61,100,102]
  | _ => []
def st_5_b1 : Nat → List Nat
  | 0 => [29,33,41,51,71,80]
  | 1 => [28,33,46,80,111]
  | 2 => [29,33,51,80,81,102]
  | 3 => [29,33,51,57,80,102]
  | 4 => [41,51,80,102,107,108]
  | 5 => [29,33,42,51,107,114]
  | 6 => [29,33,60,88,97,102]
  | 7 => [29,33,60,77,80,111]
  | 8 => [16,29,33,51,80,102]
  | 9 => [41,51,60,80,102,108]
  | 10 => [29,33,43,85,97,102]
  | 11 => [29,33,51,80,102,105]
  | 12 => [29,41,51,80,102,113]
  | 13 => [29,33,44,80,100,102]
  | 14 => [29,33,51,54,80,102]
  | 15 => [29,33,45,80,93,102]
  | _ => []
def st_5_b2 : Nat → List Nat
  | 0 => [29,33,45,80,85,102]
  | 1 => [29,33,36,51,93,102]
  | 2 => [25,27,28,80,102]
  | 3 => [29,33,63,80,102,111]
  | 4 => [29,33,51,55,80,102]
  | 5 => [29,33,51,80,102,106]
  | 6 => [29,33,50,80,102,118]
  | 7 => [29,33,41,74,80,102]
  | 8 => [29,33,51,73,80,102]
  | 9 => [8,29,33,51,80,102]
  | 10 => [29,33,51,80,82,102]
  | 11 => [29,33,51,80,108,118]
  | 12 => [29,33,68,80,102,112]
  | 13 => [6,29,33,51,80,102]
  | 14 => [29,33,51,68,71,80]
  | 15 => [17,29,33,46,80,111]
  | _ => []
def st_5_b3 : Nat → List Nat
  | 0 => [29,33,51,80,101,102]
  | 1 => [29,33,42,97,102,108]
  | 2 => [29,41,51,66,80,102]
  | 3 => [29,33,51,52,80,102]
  | 4 => [29,33,46,80,111,118]
  | 5 => [29,33,51,93,102,114]
  | 6 => [4,29,33,51,80,102]
  | 7 => [29,33,41,51,80,109]
  | 8 => [9,29,33,42,97]
  | 9 => [29,33,64,68,80,111]
  | 10 => [33,36,41,51,85,102]
  | 11 => [9,29,33,51,83]
  | 12 => [29,33,40,51,80,102]
  | 13 => [29,33,51,80,102,119]
  | 14 => [12,29,33,51,80,102]
  | 15 => [33,41,51,80,102,115]
  | _ => []
def st_5_b4 : Nat → List Nat
  | 0 => [33,51,60,80,84,102]
  | 1 => [29,33,42,94,97,102]
  | 2 => [29,33,39,51,80,102]
  | 3 => [33,41,60,80,97,102]
  | 4 => [41,51,60,68,80,102]
  | 5 => [29,33,68,80,96,102]
  | 6 => [33,35,41,60,80,102]
  | 7 => [29,30,33,51,80,102]
  | 8 => [33,41,51,85,102,114]
  | 9 => [29,33,51,88,107,114]
  | 10 => [41,51,80,107,108]
  | 11 => [0,29,33,51,80,102]
  | 12 => [41,51,80,88,102,107]
  | 13 => [33,41,51,80,107,111]
  | 14 => [23,29,33,51,80,102]
  | 15 => [13,29,33,51,80,102]
  | _ => []
def st_5_b5 : Nat → List Nat
  | 0 => [29,33,51,80,99,102]
  | 1 => [29,33,42,102,111,114]
  | 2 => [29,41,51,80,87,102]
  | 3 => [29,33,46,80,114,118]
  | 4 => [24,29,33,51,80,102]
  | 5 => [20,29,33,51,80,102]
  | 6 => [29,33,51,80,102,117]
  | 7 => [29,33,76,80,97,102]
  | 8 => [3,29,33,51,80,102]
  | 9 => [29,33,46,80,118]
  | 10 => [7,29,33,51,80,102]
  | 11 => [11,29,33,42,97,102]
  | 12 => [10,29,33,51,80,102]
  | 13 => [29,33,35,76,80,102]
  | 14 => [29,33,68,80,102,118]
  | 15 => [1,29,33,51,80,102]
  | _ => []
def st_5_b6 : Nat → List Nat
  | 0 => [9,17,28,33,51]
  | 1 => [29,33,51,69,76,102]
  | 2 => [29,33,46,80,111,113]
  | 3 => [29,33,51,80,86,102]
  | 4 => [29,33,34,51,80,102]
  | 5 => [29,33,51,80,110,111]
  | 6 => [17,27,28,51,102]
  | 7 => [29,33,51,80,87,111]
  | 8 => [41,60,68,80,102]
  | 9 => [9,17,25,29,33]
  | 10 => [17,25,29,33,102]
  | 11 => [21,29,33,51,80,102]
  | 12 => [29,32,33,51,80,102]
  | 13 => [18,29,33,51,80,102]
  | 14 => [29,33,51,80,91,102]
  | _ => []
def st_5 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_5_b0 (i % 16)
  | 1 => st_5_b1 (i % 16)
  | 2 => st_5_b2 (i % 16)
  | 3 => st_5_b3 (i % 16)
  | 4 => st_5_b4 (i % 16)
  | 5 => st_5_b5 (i % 16)
  | 6 => st_5_b6 (i % 16)
  | _ => []

def ht_5_b0 : Nat → Nat
  | 0 => 0x7d6fc6
  | 1 => 0x2b1f53e
  | 2 => 0x44292b2
  | 3 => 0x5ce58f7
  | 4 => 0x6ddb54b
  | 5 => 0x6e00458
  | 6 => 0xa64c992
  | 7 => 0xa709f81
  | 8 => 0xaa5c60e
  | 9 => 0xaea47a1
  | 10 => 0xb35b61d
  | 11 => 0xb76f6f4
  | 12 => 0xc70ba99
  | 13 => 0xc98d0c7
  | 14 => 0xd66cbd8
  | 15 => 0xdda7f9c
  | _ => 0
def ht_5_b1 : Nat → Nat
  | 0 => 0xde6b64f
  | 1 => 0xe9827a0
  | 2 => 0xea974d7
  | 3 => 0xf26f2fc
  | 4 => 0x11b50901
  | 5 => 0x1242b761
  | 6 => 0x12ebd078
  | 7 => 0x13823a2c
  | 8 => 0x148eaca3
  | 9 => 0x15a4f384
  | 10 => 0x198ba991
  | 11 => 0x1a7a122a
  | 12 => 0x1a825da0
  | 13 => 0x1b8802ad
  | 14 => 0x1d979b74
  | 15 => 0x1dbb0917
  | _ => 0
def ht_5_b2 : Nat → Nat
  | 0 => 0x1dcd7f8a
  | 1 => 0x1e3d79eb
  | 2 => 0x1e537da9
  | 3 => 0x24754c9c
  | 4 => 0x279aa705
  | 5 => 0x2a959d85
  | 6 => 0x2ddca13f
  | 7 => 0x302c5488
  | 8 => 0x305e13e3
  | 9 => 0x32f6e67c
  | 10 => 0x32fc5b7f
  | 11 => 0x334691ae
  | 12 => 0x3362d1f2
  | 13 => 0x3395236f
  | 14 => 0x33c718f4
  | 15 => 0x34e55aee
  | _ => 0
def ht_5_b3 : Nat → Nat
  | 0 => 0x3633f524
  | 1 => 0x380dd9db
  | 2 => 0x398d43f8
  | 3 => 0x3b67fc4a
  | 4 => 0x3b87ec65
  | 5 => 0x3bc93475
  | 6 => 0x3c133cce
  | 7 => 0x3d9fd061
  | 8 => 0x3ddada67
  | 9 => 0x3e48d7ed
  | 10 => 0x3f3e6aba
  | 11 => 0x4225381b
  | 12 => 0x428e67c1
  | 13 => 0x43d75df7
  | 14 => 0x43ef791b
  | 15 => 0x4715fc66
  | _ => 0
def ht_5_b4 : Nat → Nat
  | 0 => 0x499f0403
  | 1 => 0x49ebbd1f
  | 2 => 0x4c1dac69
  | 3 => 0x4e8ad5ea
  | 4 => 0x50e59690
  | 5 => 0x5152ea7b
  | 6 => 0x5886d912
  | 7 => 0x59c7f4aa
  | 8 => 0x5cca2544
  | 9 => 0x5faed4cd
  | 10 => 0x61ee4fb9
  | 11 => 0x6333bfc0
  | 12 => 0x644e157e
  | 13 => 0x6482e615
  | 14 => 0x67e1ae7b
  | 15 => 0x690bb0a4
  | _ => 0
def ht_5_b5 : Nat → Nat
  | 0 => 0x699d56bb
  | 1 => 0x6ec413a2
  | 2 => 0x7047aa2f
  | 3 => 0x7252e08f
  | 4 => 0x735baffa
  | 5 => 0x758b18bb
  | 6 => 0x782614c7
  | 7 => 0x7bfbbb5c
  | 8 => 0x7d2d85b3
  | 9 => 0x80159f8b
  | 10 => 0x8061aa12
  | 11 => 0x84e85987
  | 12 => 0x8508b708
  | 13 => 0x85f7be84
  | 14 => 0x89472219
  | 15 => 0x8972b7a5
  | _ => 0
def ht_5_b6 : Nat → Nat
  | 0 => 0x8c75cfe6
  | 1 => 0x90262820
  | 2 => 0x94edf774
  | 3 => 0x99681b0b
  | 4 => 0x9a313573
  | 5 => 0x9df56a04
  | 6 => 0xac7884fb
  | 7 => 0xadb546dc
  | 8 => 0xbbdecaa7
  | 9 => 0xc7257505
  | 10 => 0xd129852f
  | 11 => 0xd3f323ed
  | 12 => 0xddc8ba8d
  | 13 => 0xe736f196
  | 14 => 0xf2f5378d
  | _ => 0
def ht_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_5_b0 (i % 16)
  | 1 => ht_5_b1 (i % 16)
  | 2 => ht_5_b2 (i % 16)
  | 3 => ht_5_b3 (i % 16)
  | 4 => ht_5_b4 (i % 16)
  | 5 => ht_5_b5 (i % 16)
  | 6 => ht_5_b6 (i % 16)
  | _ => 0

def st_6_b0 : Nat → List Nat
  | 0 => [29,33,51,80,97,102,111]
  | 1 => [25,29,33,80,102]
  | 2 => [17,27,29,51,80,102]
  | 3 => [25,29,33,41,80,102]
  | 4 => [29,33,51,80,85,98,102]
  | 5 => [29,33,46,80,111]
  | 6 => [29,33,51,80,102,111,113]
  | 7 => [29,33,51,60,76,80,102]
  | 8 => [25,28,33,80,102]
  | 9 => [17,29,33,51,102,107]
  | 10 => [28,33,51,80,88,102]
  | 11 => [29,33,51,80,102,107,110]
  | 12 => [17,29,33,51,60,102]
  | 13 => [19,29,33,51,80,102]
  | 14 => [29,33,51,80,85,102,115]
  | 15 => [25,29,33,51,80,102,107]
  | _ => []
def st_6_b1 : Nat → List Nat
  | 0 => [26,29,33,51,80,102]
  | 1 => [29,33,68,80,102,111]
  | 2 => [26,29,33,41,51,80,102]
  | 3 => [17,29,33,51,97,102]
  | 4 => [29,33,48,51,80,102,108]
  | 5 => [17,29,33,51,68,80,102]
  | 6 => [29,33,51,80,102,114,115]
  | 7 => [5,29,33,51,80,102]
  | 8 => [29,33,51,60,80,102,112]
  | 9 => [29,33,51,80,98,102]
  | 10 => [29,33,41,51,77,80,102]
  | 11 => [29,33,51,80,102,115]
  | 12 => [28,33,51,77,80,102]
  | 13 => [29,33,51,80,102,107,108]
  | 14 => [29,33,51,80,102,107,114]
  | 15 => [29,33,51,88,97,102]
  | _ => []
def st_6_b2 : Nat → List Nat
  | 0 => [29,33,51,77,80,111]
  | 1 => [29,33,51,60,80,102,108]
  | 2 => [25,29,33,68,80,102]
  | 3 => [29,33,42,51,80,102,107]
  | 4 => [29,33,51,80,85,97,102]
  | 5 => [9,29,33,51,80,107]
  | 6 => [29,33,51,60,80,102,114]
  | 7 => [17,25,29,33,80,102]
  | 8 => [9,17,29,33,51,102]
  | 9 => [29,33,51,80,97,102,108]
  | 10 => [29,33,51,79,80,102,111]
  | 11 => [29,33,51,80,97,102,114]
  | 12 => [19,29,33,51,68,80,102]
  | 13 => [3,29,33,51,80,102,111]
  | 14 => [29,33,51,58,60,80,102]
  | 15 => [9,29,33,51,80,97]
  | _ => []
def st_6_b3 : Nat → List Nat
  | 0 => [9,25,29,33,51,80,102]
  | 1 => [29,33,51,85,102,114]
  | 2 => [25,29,33,80,88,102]
  | 3 => [29,33,51,80,97,102]
  | 4 => [29,33,51,78,80,102,107]
  | 5 => [29,33,42,51,102,114]
  | 6 => [29,33,41,51,80,97,102]
  | 7 => [29,33,51,68,77,80,102]
  | 8 => [28,33,51,80,97,102]
  | 9 => [9,29,33,51,80,85,102]
  | 10 => [27,29,51,60,80,102]
  | 11 => [29,33,35,41,51,80,102]
  | 12 => [33,41,51,80,102,107]
  | 13 => [9,29,33,42,51,80,102]
  | 14 => [33,41,51,60,80,102]
  | 15 => [22,25,29,33,80,102]
  | _ => []
def st_6_b4 : Nat → List Nat
  | 0 => [17,29,33,46,51,102]
  | 1 => [25,29,33,77,80,102]
  | 2 => [17,25,29,33,51,102]
  | 3 => [29,33,51,60,68,80,102]
  | 4 => [9,29,33,41,51,80,102]
  | 5 => [15,17,29,33,51,102]
  | 6 => [29,33,51,66,80,102]
  | 7 => [29,33,51,68,80,97,102]
  | 8 => [29,33,51,80,107,108]
  | 9 => [29,33,51,80,97,102,118]
  | 10 => [14,29,33,51,80,85,102]
  | 11 => [29,33,51,80,88,102,107]
  | 12 => [3,29,33,51,80,102]
  | 13 => [29,33,50,51,80,102,114]
  | 14 => [17,29,33,51,102,114]
  | 15 => [29,33,46,80,97,102]
  | _ => []
def st_6_b5 : Nat → List Nat
  | 0 => [9,17,29,33,51]
  | 1 => [25,29,33,80,97,102]
  | 2 => [25,29,33,51,80,102,114]
  | 3 => [29,33,51,76,80,102]
  | 4 => [17,29,33,51,102]
  | 5 => [29,33,41,51,76,80,102]
  | 6 => [9,17,29,33,51,80,102]
  | 7 => [29,33,51,80,102,110]
  | 8 => [17,29,33,41,51,102]
  | 9 => [29,33,41,46,51,80,102]
  | 10 => [17,28,33,51,102]
  | 11 => [29,33,41,51,80,102,110]
  | 12 => [28,33,46,51,80,102]
  | 13 => [29,33,38,41,51,80,102]
  | 14 => [25,29,33,41,51,80,102]
  | 15 => [2,29,33,51,80,102,114]
  | _ => []
def st_6_b6 : Nat → List Nat
  | 0 => [25,28,33,51,80,102]
  | 1 => [29,33,51,80,87,102]
  | 2 => [17,29,33,51,80,102,111]
  | 3 => [2,29,33,51,80,102]
  | 4 => [29,33,41,51,80,102,114]
  | 5 => [28,33,51,80,102,114]
  | 6 => [29,33,51,80,96,102]
  | 7 => [17,25,29,33,102]
  | 8 => [29,33,60,68,80,102]
  | 9 => [27,28,51,80,102]
  | 10 => [29,33,51,80,102,114,118]
  | 11 => [25,29,33,80,102,114]
  | 12 => [29,33,51,80,102,118]
  | 13 => [25,29,33,51,77,80,102]
  | _ => []
def st_6 (i : Nat) : List Nat :=
  match i / 16 with
  | 0 => st_6_b0 (i % 16)
  | 1 => st_6_b1 (i % 16)
  | 2 => st_6_b2 (i % 16)
  | 3 => st_6_b3 (i % 16)
  | 4 => st_6_b4 (i % 16)
  | 5 => st_6_b5 (i % 16)
  | 6 => st_6_b6 (i % 16)
  | _ => []

def ht_6_b0 : Nat → Nat
  | 0 => 0x74abd6
  | 1 => 0x9e3c06
  | 2 => 0x23a6f20
  | 3 => 0x62d6bb7
  | 4 => 0x64176e6
  | 5 => 0x6e18ae8
  | 6 => 0x7b6b395
  | 7 => 0x7d8eaf3
  | 8 => 0x854d8be
  | 9 => 0x8742150
  | 10 => 0x8b692ae
  | 11 => 0xbfab46a
  | 12 => 0xc640bd3
  | 13 => 0xca2a698
  | 14 => 0xf06789c
  | 15 => 0xf55e5e7
  | _ => 0
def ht_6_b1 : Nat → Nat
  | 0 => 0xfae1b96
  | 1 => 0x10130d76
  | 2 => 0x153d4b47
  | 3 => 0x158da825
  | 4 => 0x16f4128c
  | 5 => 0x17ab5c8b
  | 6 => 0x1864c30e
  | 7 => 0x198d1d17
  | 8 => 0x1a9ad400
  | 9 => 0x1d628054
  | 10 => 0x24cbd9b9
  | 11 => 0x2627820a
  | 12 => 0x26f346c0
  | 13 => 0x2817c771
  | 14 => 0x2a26192b
  | 15 => 0x2a51d3e6
  | _ => 0
def ht_6_b2 : Nat → Nat
  | 0 => 0x2ae83d9a
  | 1 => 0x2c07b1f4
  | 2 => 0x2c0dce5c
  | 3 => 0x2d44b682
  | 4 => 0x2de1558e
  | 5 => 0x2de4c7fd
  | 6 => 0x2e1603ae
  | 7 => 0x2ea20c0c
  | 8 => 0x3485ec76
  | 9 => 0x35314e46
  | 10 => 0x355d7c92
  | 11 => 0x373fa000
  | 12 => 0x381238ee
  | 13 => 0x389fd28d
  | 14 => 0x39b6c7fa
  | 15 => 0x3afe4ed2
  | _ => 0
def ht_6_b3 : Nat → Nat
  | 0 => 0x3b67b10d
  | 1 => 0x3bdbaae8
  | 2 => 0x436637cd
  | 3 => 0x45025efc
  | 4 => 0x4556976c
  | 5 => 0x485892b1
  | 6 => 0x4a918ead
  | 7 => 0x4aac3c5e
  | 8 => 0x4cb8fbb4
  | 9 => 0x4cd999df
  | 10 => 0x51d76795
  | 11 => 0x548d91d5
  | 12 => 0x58d75283
  | 13 => 0x595681a8
  | 14 => 0x5cc73d06
  | 15 => 0x5e4eb794
  | _ => 0
def ht_6_b4 : Nat → Nat
  | 0 => 0x60c80c68
  | 1 => 0x61a2ebdf
  | 2 => 0x66305118
  | 3 => 0x67485500
  | 4 => 0x6989d2fe
  | 5 => 0x6ae986db
  | 6 => 0x6b4f4d13
  | 7 => 0x7071f152
  | 8 => 0x78510e29
  | 9 => 0x79a8c079
  | 10 => 0x7a0552e1
  | 11 => 0x7ab0d3ee
  | 12 => 0x7d2d85b3
  | 13 => 0x807a4caf
  | 14 => 0x8100845c
  | 15 => 0x82005c23
  | _ => 0
def ht_6_b5 : Nat → Nat
  | 0 => 0x84bf332e
  | 1 => 0x8768a0d3
  | 2 => 0x87e248f3
  | 3 => 0x8a382278
  | 4 => 0x8ec34358
  | 5 => 0x8fc75229
  | 6 => 0x91fe7353
  | 7 => 0x9249d672
  | 8 => 0x94527309
  | 9 => 0x95cbf2f0
  | 10 => 0x9679e010
  | 11 => 0x97d90623
  | 12 => 0x97f35ff7
  | 13 => 0x98776109
  | 14 => 0x9b3437a0
  | 15 => 0x9d1cffbb
  | _ => 0
def ht_6_b6 : Nat → Nat
  | 0 => 0x9d5ba4a7
  | 1 => 0xa209b34a
  | 2 => 0xa7ae170f
  | 3 => 0xaadfbeb7
  | 4 => 0xb6046ae4
  | 5 => 0xb82bd7eb
  | 6 => 0xbaea240e
  | 7 => 0xd129852f
  | 8 => 0xd2418917
  | 9 => 0xdbed3bd2
  | 10 => 0xe51b9cb0
  | 11 => 0xf2db7d0a
  | 12 => 0xf2de5bac
  | 13 => 0xf6a9b7c8
  | _ => 0
def ht_6 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ht_6_b0 (i % 16)
  | 1 => ht_6_b1 (i % 16)
  | 2 => ht_6_b2 (i % 16)
  | 3 => ht_6_b3 (i % 16)
  | 4 => ht_6_b4 (i % 16)
  | 5 => ht_6_b5 (i % 16)
  | 6 => ht_6_b6 (i % 16)
  | _ => 0

def st_7 : Nat → List Nat
  | 0 => [25,29,33,80,102]
  | 1 => [29,33,51,80,88,102]
  | 2 => [29,33,51,77,80,102]
  | 3 => [29,33,51,60,80,102]
  | 4 => [29,33,51,80,97,102]
  | 5 => [9,29,33,51,80,102]
  | 6 => [17,29,33,51,102]
  | 7 => [29,33,46,51,80,102]
  | 8 => [25,29,33,51,80,102]
  | 9 => [29,33,51,80,102,114]
  | 10 => [29,33,51,80,102]
  | 11 => [29,33,41,51,80,102]
  | 12 => [28,33,51,80,102]
  | _ => []

def ht_7 : Nat → Nat
  | 0 => 0x9e3c06
  | 1 => 0xfff5f6
  | 2 => 0x1f3caa08
  | 3 => 0x3bd8c2aa
  | 4 => 0x45025efc
  | 5 => 0x63faa34d
  | 6 => 0x8ec34358
  | 7 => 0x903cc33f
  | 8 => 0x95a507ef
  | 9 => 0xb0753b33
  | 10 => 0xbe37fa2f
  | 11 => 0xc3c729e0
  | 12 => 0xc5ee96e7
  | _ => 0

def st_8 : Nat → List Nat
  | 0 => [29,33,51,80,102]
  | _ => []

def ht_8 : Nat → Nat
  | 0 => 0xbe37fa2f
  | _ => 0

def stIds : Nat → Nat → List Nat
  | 2, i => st_2 i
  | 3, i => st_3 i
  | 4, i => st_4 i
  | 5, i => st_5 i
  | 6, i => st_6 i
  | 7, i => st_7 i
  | 8, i => st_8 i
  | _, _ => []
def htAt : Nat → Nat → Nat
  | 2, i => ht_2 i
  | 3, i => ht_3 i
  | 4, i => ht_4 i
  | 5, i => ht_5 i
  | 6, i => ht_6 i
  | 7, i => ht_7 i
  | 8, i => ht_8 i
  | _, _ => 0
def SD (s j : Nat) : List (Nat × Nat × Nat) := (stIds s j).map wireDAt
def SS (s j : Nat) : List Nat := (stIds s j).map wireSAt
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  unfold SD SS; rw [List.map_map]; apply List.map_congr_left; intro i _; exact wireDAt_eq i
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 87
  | 5 => 240
  | 6 => 176
  | 7 => 4
  | _ => 0
def ch_2 : Nat → Nat
  | 0 => 0xb0f99728
  | _ => 0

def cv_2 : Nat → Nat
  | 0 => 0xc9102
  | _ => 0

def ch_3 : Nat → Nat
  | 0 => 0x3974298
  | 1 => 0x7600bfd
  | 2 => 0x1d21fa41
  | 3 => 0x28886243
  | 4 => 0x2920ca8c
  | 5 => 0x3001fa79
  | 6 => 0x3d7cd287
  | 7 => 0x50b0a1e2
  | 8 => 0x5355d8dc
  | 9 => 0x561571e1
  | 10 => 0x65dabc8b
  | 11 => 0x68035d7a
  | 12 => 0x811a2f92
  | 13 => 0x953e0962
  | 14 => 0xf8967fd2
  | _ => 0

def cv_3 : Nat → Nat
  | 0 => 0xc9102
  | 1 => 0xc9103
  | 2 => 0xc9102
  | 3 => 0xc931485305
  | 4 => 0
  | 5 => 0
  | 6 => 0xc9103
  | 7 => 0x14943041305
  | 8 => 0xc9103
  | 9 => 0x424c0200
  | 10 => 0x14843441305
  | 11 => 0x14d10041305
  | 12 => 0xc9103
  | 13 => 0x2
  | 14 => 0x14943041305
  | _ => 0

def ch_4_b0 : Nat → Nat
  | 0 => 0x2a206e
  | 1 => 0xe63a39
  | 2 => 0x1666c7b
  | 3 => 0x3ed667a
  | 4 => 0x4f18a26
  | 5 => 0x699d3a7
  | 6 => 0x6e18ae8
  | 7 => 0x857869e
  | 8 => 0x9576742
  | 9 => 0xa7567e9
  | 10 => 0xb4ae3d2
  | 11 => 0xdf8d484
  | 12 => 0xf4fa75e
  | 13 => 0xf88173e
  | 14 => 0x10044fe5
  | 15 => 0x11ae9ee6
  | _ => 0
def ch_4_b1 : Nat → Nat
  | 0 => 0x13b9a138
  | 1 => 0x13e16cef
  | 2 => 0x169dff8e
  | 3 => 0x19e3ce02
  | 4 => 0x1e9941b9
  | 5 => 0x1f0cb6d9
  | 6 => 0x21d945ef
  | 7 => 0x267cfc73
  | 8 => 0x2a9d24d7
  | 9 => 0x2d2bf419
  | 10 => 0x2ddb2c35
  | 11 => 0x2e9d04e2
  | 12 => 0x2ec3078f
  | 13 => 0x2f3dc7f2
  | 14 => 0x30b161b4
  | 15 => 0x319b0058
  | _ => 0
def ch_4_b2 : Nat → Nat
  | 0 => 0x34ee88f8
  | 1 => 0x36741246
  | 2 => 0x3810a0b0
  | 3 => 0x3aaaf361
  | 4 => 0x3d64c7d1
  | 5 => 0x3f2bb7e5
  | 6 => 0x3f8388fc
  | 7 => 0x42b86bad
  | 8 => 0x4664b8e9
  | 9 => 0x48010087
  | 10 => 0x4b2b23df
  | 11 => 0x4c294845
  | 12 => 0x4c2ab7bd
  | 13 => 0x51992911
  | 14 => 0x52264f30
  | 15 => 0x52a76b3b
  | _ => 0
def ch_4_b3 : Nat → Nat
  | 0 => 0x52d4dc23
  | 1 => 0x5545ab0e
  | 2 => 0x57e726a3
  | 3 => 0x5ce90329
  | 4 => 0x60c4e353
  | 5 => 0x60d31c87
  | 6 => 0x63f964ef
  | 7 => 0x679910fb
  | 8 => 0x6f28ac53
  | 9 => 0x75590b7c
  | 10 => 0x763b3e60
  | 11 => 0x79370928
  | 12 => 0x7d217b1d
  | 13 => 0x7d530636
  | 14 => 0x7e661bea
  | 15 => 0x80159f8b
  | _ => 0
def ch_4_b4 : Nat → Nat
  | 0 => 0x81a210f3
  | 1 => 0x8356b8f9
  | 2 => 0x8ae43a19
  | 3 => 0x8d6c2e7c
  | 4 => 0x92082590
  | 5 => 0x9653d775
  | 6 => 0x96e8f7d7
  | 7 => 0x978d2391
  | 8 => 0x9912458c
  | 9 => 0x9f952c56
  | 10 => 0xa083e5cb
  | 11 => 0xa3806e64
  | 12 => 0xb69e0016
  | 13 => 0xbd70c3b3
  | 14 => 0xbe37fa2f
  | 15 => 0xc7211fae
  | _ => 0
def ch_4_b5 : Nat → Nat
  | 0 => 0xc73c0853
  | 1 => 0xc970d4a2
  | 2 => 0xd7f3386c
  | 3 => 0xe1d22a54
  | 4 => 0xea9180c8
  | 5 => 0xecedf28c
  | 6 => 0xf0435b87
  | _ => 0
def ch_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_4_b0 (i % 16)
  | 1 => ch_4_b1 (i % 16)
  | 2 => ch_4_b2 (i % 16)
  | 3 => ch_4_b3 (i % 16)
  | 4 => ch_4_b4 (i % 16)
  | 5 => ch_4_b5 (i % 16)
  | _ => 0

def cv_4_b0 : Nat → Nat
  | 0 => 0x31441205
  | 1 => 0x3
  | 2 => 0x2
  | 3 => 0xc9102
  | 4 => 0xc9103
  | 5 => 0x2
  | 6 => 0x314c4200
  | 7 => 0x43041200
  | 8 => 0
  | 9 => 0x3
  | 10 => 0
  | 11 => 0x1
  | 12 => 0x1
  | 13 => 0x3
  | 14 => 0x1
  | 15 => 0xc9102
  | _ => 0
def cv_4_b1 : Nat → Nat
  | 0 => 0xc9102
  | 1 => 0x1
  | 2 => 0xc9102
  | 3 => 0x1
  | 4 => 0x2
  | 5 => 0x2
  | 6 => 0x43081200
  | 7 => 0
  | 8 => 0x414c0200
  | 9 => 0x1
  | 10 => 0x424c0200
  | 11 => 0x30481205
  | 12 => 0x4
  | 13 => 0x32481205
  | 14 => 0x4
  | 15 => 0xc9104
  | _ => 0
def cv_4_b2 : Nat → Nat
  | 0 => 0x41081200
  | 1 => 0
  | 2 => 0x43440200
  | 3 => 0xc9102
  | 4 => 0xc9102
  | 5 => 0x314c4200
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0x324c8205
  | 10 => 0xc9104
  | 11 => 0x2
  | 12 => 0x3
  | 13 => 0x3
  | 14 => 0x43441205
  | 15 => 0x21484200
  | _ => 0
def cv_4_b3 : Nat → Nat
  | 0 => 0x2
  | 1 => 0x31441205
  | 2 => 0
  | 3 => 0xc9102
  | 4 => 0x42041200
  | 5 => 0
  | 6 => 0x1
  | 7 => 0xc9102
  | 8 => 0x2
  | 9 => 0
  | 10 => 0
  | 11 => 0x42440200
  | 12 => 0xc9102
  | 13 => 0xc9104
  | 14 => 0x43440205
  | 15 => 0xc9102
  | _ => 0
def cv_4_b4 : Nat → Nat
  | 0 => 0x324c8205
  | 1 => 0x41100
  | 2 => 0xc9102
  | 3 => 0
  | 4 => 0x1
  | 5 => 0x43041205
  | 6 => 0
  | 7 => 0x410c1200
  | 8 => 0x43041205
  | 9 => 0
  | 10 => 0xc9103
  | 11 => 0x314c4200
  | 12 => 0x4
  | 13 => 0x2
  | 14 => 0
  | 15 => 0x4300a205
  | _ => 0
def cv_4_b5 : Nat → Nat
  | 0 => 0x414c0200
  | 1 => 0x324c5205
  | 2 => 0x43441205
  | 3 => 0
  | 4 => 0xc9103
  | 5 => 0
  | 6 => 0x2
  | _ => 0
def cv_4 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_4_b0 (i % 16)
  | 1 => cv_4_b1 (i % 16)
  | 2 => cv_4_b2 (i % 16)
  | 3 => cv_4_b3 (i % 16)
  | 4 => cv_4_b4 (i % 16)
  | 5 => cv_4_b5 (i % 16)
  | _ => 0

def ch_5_b0 : Nat → Nat
  | 0 => 0x808680
  | 1 => 0x9986c9
  | 2 => 0x9e3c06
  | 3 => 0xfff5f6
  | 4 => 0x11ec455
  | 5 => 0x137eaa7
  | 6 => 0x18eb515
  | 7 => 0x19ea58c
  | 8 => 0x216183a
  | 9 => 0x2ab5626
  | 10 => 0x2bb5479
  | 11 => 0x350b0fc
  | 12 => 0x351376b
  | 13 => 0x3fba221
  | 14 => 0x416d9c1
  | 15 => 0x42f783c
  | _ => 0
def ch_5_b1 : Nat → Nat
  | 0 => 0x4bad589
  | 1 => 0x4e1d74e
  | 2 => 0x503237b
  | 3 => 0x5c5cf98
  | 4 => 0x5dd958d
  | 5 => 0x6b5b167
  | 6 => 0x6e18ae8
  | 7 => 0x6e70f9d
  | 8 => 0x7ae1c58
  | 9 => 0x7d45973
  | 10 => 0x806438c
  | 11 => 0x854d8be
  | 12 => 0x857869e
  | 13 => 0x964e99b
  | 14 => 0x9857d45
  | 15 => 0x9c9da98
  | _ => 0
def ch_5_b2 : Nat → Nat
  | 0 => 0xa33df00
  | 1 => 0xab83c81
  | 2 => 0xb0b3644
  | 3 => 0xbf1479f
  | 4 => 0xc60b06d
  | 5 => 0xe1c4130
  | 6 => 0xf9c7c69
  | 7 => 0x10130d76
  | 8 => 0x123c44e8
  | 9 => 0x12d94597
  | 10 => 0x137071a3
  | 11 => 0x14ad1e61
  | 12 => 0x150e9f4f
  | 13 => 0x151c6b74
  | 14 => 0x152f7229
  | 15 => 0x15df7292
  | _ => 0
def ch_5_b3 : Nat → Nat
  | 0 => 0x16492a85
  | 1 => 0x1888bc26
  | 2 => 0x1b34d205
  | 3 => 0x1b37ef83
  | 4 => 0x1b3f3680
  | 5 => 0x1b79d5a2
  | 6 => 0x1be875bd
  | 7 => 0x1cbf8033
  | 8 => 0x1ced9141
  | 9 => 0x1d628054
  | 10 => 0x1ebb8f80
  | 11 => 0x1eef659b
  | 12 => 0x1f3caa08
  | 13 => 0x1f749eb9
  | 14 => 0x20628a4e
  | 15 => 0x21207d74
  | _ => 0
def ch_5_b4 : Nat → Nat
  | 0 => 0x2170c276
  | 1 => 0x219d5b2f
  | 2 => 0x219e86b4
  | 3 => 0x21d945ef
  | 4 => 0x225049f3
  | 5 => 0x22f8eb18
  | 6 => 0x23f11321
  | 7 => 0x24996810
  | 8 => 0x25160fdc
  | 9 => 0x25b265ce
  | 10 => 0x25d589eb
  | 11 => 0x2627820a
  | 12 => 0x26d705f4
  | 13 => 0x26e38315
  | 14 => 0x275ba99b
  | 15 => 0x276875a0
  | _ => 0
def ch_5_b5 : Nat → Nat
  | 0 => 0x2780ff57
  | 1 => 0x28628ff7
  | 2 => 0x29355b7b
  | 3 => 0x29df1e22
  | 4 => 0x2a442b5f
  | 5 => 0x2a51d3e6
  | 6 => 0x2a54984b
  | 7 => 0x2accd827
  | 8 => 0x2ae83d9a
  | 9 => 0x2b142927
  | 10 => 0x2b50abb5
  | 11 => 0x2b6226d4
  | 12 => 0x2c2e684b
  | 13 => 0x2c5e8c5d
  | 14 => 0x2cdba6bb
  | 15 => 0x2dfd6957
  | _ => 0
def ch_5_b6 : Nat → Nat
  | 0 => 0x2ebba059
  | 1 => 0x2ee8b9ee
  | 2 => 0x2f8714d4
  | 3 => 0x2faa3d3d
  | 4 => 0x2fdc58d3
  | 5 => 0x30acb2ff
  | 6 => 0x30bde123
  | 7 => 0x30c7041f
  | 8 => 0x30ca0064
  | 9 => 0x31265b1f
  | 10 => 0x31290862
  | 11 => 0x31355234
  | 12 => 0x3233068d
  | 13 => 0x3243eb6b
  | 14 => 0x32511d3e
  | 15 => 0x32ddd92b
  | _ => 0
def ch_5_b7 : Nat → Nat
  | 0 => 0x336a5be6
  | 1 => 0x3385bcf0
  | 2 => 0x34363c9e
  | 3 => 0x34ee88f8
  | 4 => 0x36a1d3d9
  | 5 => 0x36ce6d71
  | 6 => 0x37fc8f53
  | 7 => 0x38e10c64
  | 8 => 0x3a1c2b95
  | 9 => 0x3afa6c66
  | 10 => 0x3b7e7ba1
  | 11 => 0x3bd8c2aa
  | 12 => 0x3e791082
  | 13 => 0x412d7563
  | 14 => 0x442627e9
  | 15 => 0x45025efc
  | _ => 0
def ch_5_b8 : Nat → Nat
  | 0 => 0x452474f2
  | 1 => 0x45bf4e4f
  | 2 => 0x468f050e
  | 3 => 0x46a0ecbe
  | 4 => 0x46a3cb60
  | 5 => 0x46fba875
  | 6 => 0x4702a6ae
  | 7 => 0x485892b1
  | 8 => 0x48e6f970
  | 9 => 0x4aca675b
  | 10 => 0x4c068081
  | 11 => 0x4cc04869
  | 12 => 0x4d141eaf
  | 13 => 0x5032f220
  | 14 => 0x543a1b8a
  | 15 => 0x578f3596
  | _ => 0
def ch_5_b9 : Nat → Nat
  | 0 => 0x57a0d325
  | 1 => 0x589e4abe
  | 2 => 0x59cdef91
  | 3 => 0x5a873024
  | 4 => 0x5b059c21
  | 5 => 0x5da7d047
  | 6 => 0x5ed3bfc1
  | 7 => 0x5efdb3a8
  | 8 => 0x608724f5
  | 9 => 0x63faa34d
  | 10 => 0x64b89002
  | 11 => 0x64c6d1af
  | 12 => 0x67e9265e
  | 13 => 0x6a96a279
  | 14 => 0x6ab5fde8
  | 15 => 0x6c098266
  | _ => 0
def ch_5_b10 : Nat → Nat
  | 0 => 0x6c2a32c2
  | 1 => 0x6c9b2832
  | 2 => 0x6db7f94d
  | 3 => 0x6e49e513
  | 4 => 0x6e60441f
  | 5 => 0x6e60551b
  | 6 => 0x6f28ac53
  | 7 => 0x766821ee
  | 8 => 0x7675eaf3
  | 9 => 0x7735daf7
  | 10 => 0x79eb2fb8
  | 11 => 0x7c0357c1
  | 12 => 0x7c087df6
  | 13 => 0x7faf5378
  | 14 => 0x8000a48f
  | 15 => 0x8197ada7
  | _ => 0
def ch_5_b11 : Nat → Nat
  | 0 => 0x82005c23
  | 1 => 0x834b10e5
  | 2 => 0x83bbcd04
  | 3 => 0x84bf332e
  | 4 => 0x858c851f
  | 5 => 0x8707b429
  | 6 => 0x87b690f9
  | 7 => 0x8a382278
  | 8 => 0x8b050fb4
  | 9 => 0x8b629f54
  | 10 => 0x8bfc5f4b
  | 11 => 0x8db6bd5e
  | 12 => 0x8ec34358
  | 13 => 0x8f17f153
  | 14 => 0x8ff50bfe
  | 15 => 0x903cc33f
  | _ => 0
def ch_5_b12 : Nat → Nat
  | 0 => 0x90f1cf05
  | 1 => 0x9249d672
  | 2 => 0x92cc950e
  | 3 => 0x95a507ef
  | 4 => 0x9679e010
  | 5 => 0x97ac4a58
  | 6 => 0x99b97769
  | 7 => 0x9a5e3db2
  | 8 => 0x9be856d1
  | 9 => 0x9d3d1f82
  | 10 => 0x9d54586f
  | 11 => 0xa07f7ffc
  | 12 => 0xa33d0da8
  | 13 => 0xa41c523d
  | 14 => 0xa557716e
  | 15 => 0xa681ed13
  | _ => 0
def ch_5_b13 : Nat → Nat
  | 0 => 0xa6bdcf61
  | 1 => 0xa86ae400
  | 2 => 0xa9ff52d2
  | 3 => 0xaadfbeb7
  | 4 => 0xac4cff12
  | 5 => 0xaf86ae99
  | 6 => 0xb0753b33
  | 7 => 0xb5f7eac6
  | 8 => 0xb9810f83
  | 9 => 0xb9e32cd4
  | 10 => 0xbaea240e
  | 11 => 0xbbdb8d84
  | 12 => 0xbd9f18d8
  | 13 => 0xbe37fa2f
  | 14 => 0xc3c729e0
  | 15 => 0xc5ee96e7
  | _ => 0
def ch_5_b14 : Nat → Nat
  | 0 => 0xc6371228
  | 1 => 0xcc23840d
  | 2 => 0xd02d5c2c
  | 3 => 0xd19fff37
  | 4 => 0xd43fbc63
  | 5 => 0xd5af31ff
  | 6 => 0xdaeb0c1c
  | 7 => 0xdba7b8a7
  | 8 => 0xdd81e589
  | 9 => 0xeb9d45a0
  | 10 => 0xeec374b8
  | 11 => 0xf0e26f6f
  | 12 => 0xf1d1a099
  | 13 => 0xf2de5bac
  | 14 => 0xf7687644
  | 15 => 0xfea52e6b
  | _ => 0
def ch_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_5_b0 (i % 16)
  | 1 => ch_5_b1 (i % 16)
  | 2 => ch_5_b2 (i % 16)
  | 3 => ch_5_b3 (i % 16)
  | 4 => ch_5_b4 (i % 16)
  | 5 => ch_5_b5 (i % 16)
  | 6 => ch_5_b6 (i % 16)
  | 7 => ch_5_b7 (i % 16)
  | 8 => ch_5_b8 (i % 16)
  | 9 => ch_5_b9 (i % 16)
  | 10 => ch_5_b10 (i % 16)
  | 11 => ch_5_b11 (i % 16)
  | 12 => ch_5_b12 (i % 16)
  | 13 => ch_5_b13 (i % 16)
  | 14 => ch_5_b14 (i % 16)
  | _ => 0

def cv_5_b0 : Nat → Nat
  | 0 => 0x2
  | 1 => 0xe100
  | 2 => 0x6100
  | 3 => 0x81100
  | 4 => 0x1
  | 5 => 0x3
  | 6 => 0x1
  | 7 => 0xe100
  | 8 => 0xc9105
  | 9 => 0x2
  | 10 => 0x4
  | 11 => 0
  | 12 => 0x2
  | 13 => 0x2
  | 14 => 0x4
  | 15 => 0x2
  | _ => 0
def cv_5_b1 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x1
  | 2 => 0x3
  | 3 => 0xc9100
  | 4 => 0x2
  | 5 => 0xc1101
  | 6 => 0x2
  | 7 => 0x3
  | 8 => 0x2
  | 9 => 0xc5105
  | 10 => 0x84101
  | 11 => 0x6100
  | 12 => 0x4
  | 13 => 0x3
  | 14 => 0x1
  | 15 => 0x41105
  | _ => 0
def cv_5_b2 : Nat → Nat
  | 0 => 0xc8100
  | 1 => 0xc1105
  | 2 => 0x3
  | 3 => 0x2105
  | 4 => 0x4
  | 5 => 0x3
  | 6 => 0x2
  | 7 => 0xc5101
  | 8 => 0x1
  | 9 => 0x4
  | 10 => 0
  | 11 => 0x1
  | 12 => 0x2
  | 13 => 0xc9102
  | 14 => 0x2
  | 15 => 0x4
  | _ => 0
def cv_5_b3 : Nat → Nat
  | 0 => 0xc5100
  | 1 => 0x2
  | 2 => 0x21484200
  | 3 => 0x1
  | 4 => 0x3
  | 5 => 0xc5105
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x4
  | 9 => 0x85100
  | 10 => 0x2
  | 11 => 0x2
  | 12 => 0xc8100
  | 13 => 0x3
  | 14 => 0x2
  | 15 => 0x3
  | _ => 0
def cv_5_b4 : Nat → Nat
  | 0 => 0x41100
  | 1 => 0xc9104
  | 2 => 0x3
  | 3 => 0x4
  | 4 => 0x3
  | 5 => 0x3
  | 6 => 0x1
  | 7 => 0x1
  | 8 => 0x4
  | 9 => 0x1
  | 10 => 0x4
  | 11 => 0xc9100
  | 12 => 0x41100
  | 13 => 0xc5101
  | 14 => 0x2
  | 15 => 0x41105
  | _ => 0
def cv_5_b5 : Nat → Nat
  | 0 => 0xc5105
  | 1 => 0x2
  | 2 => 0x1
  | 3 => 0x3
  | 4 => 0x1
  | 5 => 0x85101
  | 6 => 0xc1105
  | 7 => 0x3
  | 8 => 0xc9103
  | 9 => 0x3
  | 10 => 0x1
  | 11 => 0xa100
  | 12 => 0xc5100
  | 13 => 0x2
  | 14 => 0xc4100
  | 15 => 0
  | _ => 0
def cv_5_b6 : Nat → Nat
  | 0 => 0x2
  | 1 => 0xc1100
  | 2 => 0xc0100
  | 3 => 0x85105
  | 4 => 0xc9104
  | 5 => 0x2
  | 6 => 0x3
  | 7 => 0x2
  | 8 => 0
  | 9 => 0xc9102
  | 10 => 0x2
  | 11 => 0x84100
  | 12 => 0x4
  | 13 => 0x6100
  | 14 => 0x2
  | 15 => 0x41101
  | _ => 0
def cv_5_b7 : Nat → Nat
  | 0 => 0x41105
  | 1 => 0xc9104
  | 2 => 0x21484200
  | 3 => 0x2
  | 4 => 0x314c4200
  | 5 => 0x4
  | 6 => 0xc9100
  | 7 => 0xc9105
  | 8 => 0x3
  | 9 => 0xc9102
  | 10 => 0x3
  | 11 => 0
  | 12 => 0xc9102
  | 13 => 0x2
  | 14 => 0x4
  | 15 => 0x85100
  | _ => 0
def cv_5_b8 : Nat → Nat
  | 0 => 0xc9105
  | 1 => 0
  | 2 => 0xc1100
  | 3 => 0xa105
  | 4 => 0xc9105
  | 5 => 0x1
  | 6 => 0x3
  | 7 => 0xc9102
  | 8 => 0x1
  | 9 => 0x1
  | 10 => 0x2
  | 11 => 0
  | 12 => 0xc9100
  | 13 => 0x3
  | 14 => 0xc9105
  | 15 => 0x3
  | _ => 0
def cv_5_b9 : Nat → Nat
  | 0 => 0xc9103
  | 1 => 0x1
  | 2 => 0
  | 3 => 0x3
  | 4 => 0x6101
  | 5 => 0xc1100
  | 6 => 0x2
  | 7 => 0
  | 8 => 0
  | 9 => 0xe100
  | 10 => 0x2
  | 11 => 0x3
  | 12 => 0x3
  | 13 => 0xc9102
  | 14 => 0x1
  | 15 => 0x85100
  | _ => 0
def cv_5_b10 : Nat → Nat
  | 0 => 0xc1105
  | 1 => 0x3
  | 2 => 0x1
  | 3 => 0
  | 4 => 0x2
  | 5 => 0x2
  | 6 => 0x2
  | 7 => 0x314c4200
  | 8 => 0
  | 9 => 0
  | 10 => 0x3
  | 11 => 0x3
  | 12 => 0
  | 13 => 0x1
  | 14 => 0x2
  | 15 => 0
  | _ => 0
def cv_5_b11 : Nat → Nat
  | 0 => 0x2
  | 1 => 0
  | 2 => 0x1
  | 3 => 0xe105
  | 4 => 0xc9104
  | 5 => 0xc5105
  | 6 => 0x1
  | 7 => 0x41100
  | 8 => 0x3
  | 9 => 0
  | 10 => 0x2
  | 11 => 0x2
  | 12 => 0xa100
  | 13 => 0xc9104
  | 14 => 0x2
  | 15 => 0xc4100
  | _ => 0
def cv_5_b12 : Nat → Nat
  | 0 => 0
  | 1 => 0xc1100
  | 2 => 0x1
  | 3 => 0x6100
  | 4 => 0xa100
  | 5 => 0
  | 6 => 0x41100
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x6100
  | 10 => 0x4
  | 11 => 0x41100
  | 12 => 0x3
  | 13 => 0xc9103
  | 14 => 0x2
  | 15 => 0x3
  | _ => 0
def cv_5_b13 : Nat → Nat
  | 0 => 0x2100
  | 1 => 0x1
  | 2 => 0xa105
  | 3 => 0xe105
  | 4 => 0x2100
  | 5 => 0xc9102
  | 6 => 0xc9100
  | 7 => 0
  | 8 => 0x2100
  | 9 => 0x314c4200
  | 10 => 0x3
  | 11 => 0xc8100
  | 12 => 0x3
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | _ => 0
def cv_5_b14 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x2
  | 2 => 0xc9103
  | 3 => 0x4
  | 4 => 0xc8105
  | 5 => 0x1
  | 6 => 0x1
  | 7 => 0xa105
  | 8 => 0xc9102
  | 9 => 0x40100
  | 10 => 0x2
  | 11 => 0xe105
  | 12 => 0x2
  | 13 => 0xc9105
  | 14 => 0x2
  | 15 => 0xe105
  | _ => 0
def cv_5 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_5_b0 (i % 16)
  | 1 => cv_5_b1 (i % 16)
  | 2 => cv_5_b2 (i % 16)
  | 3 => cv_5_b3 (i % 16)
  | 4 => cv_5_b4 (i % 16)
  | 5 => cv_5_b5 (i % 16)
  | 6 => cv_5_b6 (i % 16)
  | 7 => cv_5_b7 (i % 16)
  | 8 => cv_5_b8 (i % 16)
  | 9 => cv_5_b9 (i % 16)
  | 10 => cv_5_b10 (i % 16)
  | 11 => cv_5_b11 (i % 16)
  | 12 => cv_5_b12 (i % 16)
  | 13 => cv_5_b13 (i % 16)
  | 14 => cv_5_b14 (i % 16)
  | _ => 0

def ch_6_b0 : Nat → Nat
  | 0 => 0x86e79e
  | 1 => 0xe3b641
  | 2 => 0xfff5f6
  | 3 => 0x10ae7c4
  | 4 => 0x183c7bc
  | 5 => 0x19ea58c
  | 6 => 0x30e6323
  | 7 => 0x3cb1e61
  | 8 => 0x3cb9a1d
  | 9 => 0x43aaae7
  | 10 => 0x48b280d
  | 11 => 0x52b9ef5
  | 12 => 0x5617d22
  | 13 => 0x56b029a
  | 14 => 0x6732c74
  | 15 => 0x68f25a7
  | _ => 0
def ch_6_b1 : Nat → Nat
  | 0 => 0x76fcedc
  | 1 => 0x806438c
  | 2 => 0x81ba09a
  | 3 => 0x8ecd3b0
  | 4 => 0x9eda137
  | 5 => 0xa1a57be
  | 6 => 0xa33df00
  | 7 => 0xa623159
  | 8 => 0xa8e6c33
  | 9 => 0xb2e7dae
  | 10 => 0xb774224
  | 11 => 0xb87d7e6
  | 12 => 0xb93fc15
  | 13 => 0xc63ee90
  | 14 => 0xddd8bba
  | 15 => 0x104c82f5
  | _ => 0
def ch_6_b2 : Nat → Nat
  | 0 => 0x11170797
  | 1 => 0x1179eb0c
  | 2 => 0x12c11b53
  | 3 => 0x133e749e
  | 4 => 0x1345d06a
  | 5 => 0x1360bf2c
  | 6 => 0x14988863
  | 7 => 0x15328dd8
  | 8 => 0x153899de
  | 9 => 0x16fc4539
  | 10 => 0x16fe9ae1
  | 11 => 0x1707280c
  | 12 => 0x17e51546
  | 13 => 0x1a89ccf8
  | 14 => 0x1ac1bd89
  | 15 => 0x1bb7b130
  | _ => 0
def ch_6_b3 : Nat → Nat
  | 0 => 0x1be875bd
  | 1 => 0x1beed3e7
  | 2 => 0x1c6f6cbc
  | 3 => 0x1cf2b008
  | 4 => 0x1ded807f
  | 5 => 0x1e0b4991
  | 6 => 0x1f350dfe
  | 7 => 0x1f3caa08
  | 8 => 0x1f4b03c7
  | 9 => 0x1f6cf027
  | 10 => 0x1f842230
  | 11 => 0x20c7ceb9
  | 12 => 0x21207d74
  | 13 => 0x21435fb8
  | 14 => 0x225049f3
  | 15 => 0x231a6f90
  | _ => 0
def ch_6_b4 : Nat → Nat
  | 0 => 0x2324783e
  | 1 => 0x23ba810b
  | 2 => 0x24402a34
  | 3 => 0x24b7b93c
  | 4 => 0x25020e8a
  | 5 => 0x25bbc15a
  | 6 => 0x2747e294
  | 7 => 0x27b583fd
  | 8 => 0x283014b7
  | 9 => 0x2c5e8c5d
  | 10 => 0x2cabe8f5
  | 11 => 0x2f03c5fc
  | 12 => 0x2ffaba63
  | 13 => 0x31355234
  | 14 => 0x3159b109
  | 15 => 0x31a48ecd
  | _ => 0
def ch_6_b5 : Nat → Nat
  | 0 => 0x31fcd272
  | 1 => 0x3272a9e1
  | 2 => 0x328ef813
  | 3 => 0x35ff6c5d
  | 4 => 0x36e80aa0
  | 5 => 0x37d380e6
  | 6 => 0x398ba7ec
  | 7 => 0x3a5e3d57
  | 8 => 0x3adc9333
  | 9 => 0x3bd8c2aa
  | 10 => 0x3d3de73c
  | 11 => 0x3d541623
  | 12 => 0x3d9ccef0
  | 13 => 0x3e68ca9d
  | 14 => 0x3f779300
  | 15 => 0x40a2202e
  | _ => 0
def ch_6_b6 : Nat → Nat
  | 0 => 0x40aba5a6
  | 1 => 0x4167f25b
  | 2 => 0x41c4e544
  | 3 => 0x4317018d
  | 4 => 0x43365dde
  | 5 => 0x433e652b
  | 6 => 0x438f5f62
  | 7 => 0x46f169e4
  | 8 => 0x481d619c
  | 9 => 0x48a6a9db
  | 10 => 0x4c068081
  | 11 => 0x4d407a0e
  | 12 => 0x4dee19bd
  | 13 => 0x4e3ee1e8
  | 14 => 0x4efe6224
  | 15 => 0x505419f9
  | _ => 0
def ch_6_b7 : Nat → Nat
  | 0 => 0x550a1315
  | 1 => 0x55275d2a
  | 2 => 0x5637e451
  | 3 => 0x565b712b
  | 4 => 0x5798cfaf
  | 5 => 0x59889483
  | 6 => 0x5a1892ad
  | 7 => 0x5a75b10a
  | 8 => 0x5ad6ddab
  | 9 => 0x5b059c21
  | 10 => 0x5bc2613b
  | 11 => 0x5f80eba6
  | 12 => 0x61b331c4
  | 13 => 0x6376dd1f
  | 14 => 0x63bc227a
  | 15 => 0x63faa34d
  | _ => 0
def ch_6_b8 : Nat → Nat
  | 0 => 0x658fd7e6
  | 1 => 0x67a9d0ff
  | 2 => 0x6e60441f
  | 3 => 0x71399c1b
  | 4 => 0x740a8eb7
  | 5 => 0x76373db1
  | 6 => 0x76c8cbcc
  | 7 => 0x79eb2fb8
  | 8 => 0x7aa5c567
  | 9 => 0x81fc59fc
  | 10 => 0x82252d4d
  | 11 => 0x827a0443
  | 12 => 0x841f21b3
  | 13 => 0x8538b5de
  | 14 => 0x85499d58
  | 15 => 0x8598a19a
  | _ => 0
def ch_6_b9 : Nat → Nat
  | 0 => 0x8928a061
  | 1 => 0x89cc1509
  | 2 => 0x8b01ad9d
  | 3 => 0x8b558cda
  | 4 => 0x8e3d0bab
  | 5 => 0x903cc33f
  | 6 => 0x92cc950e
  | 7 => 0x92e83158
  | 8 => 0x95a507ef
  | 9 => 0x9a5e3db2
  | 10 => 0x9be856d1
  | 11 => 0x9ca92e71
  | 12 => 0x9ccc8d40
  | 13 => 0x9d54586f
  | 14 => 0x9d6bddf8
  | 15 => 0xa557716e
  | _ => 0
def ch_6_b10 : Nat → Nat
  | 0 => 0xa6070ed5
  | 1 => 0xb0753b33
  | 2 => 0xb39fddf2
  | 3 => 0xb488f602
  | 4 => 0xbe37fa2f
  | 5 => 0xc3c729e0
  | 6 => 0xc56ee521
  | 7 => 0xc5ee96e7
  | 8 => 0xca88adba
  | 9 => 0xcb7dc698
  | 10 => 0xcf7fb46e
  | 11 => 0xd23e4bf4
  | 12 => 0xd2a30516
  | 13 => 0xee476d15
  | 14 => 0xf355837d
  | 15 => 0xf883e4aa
  | _ => 0
def ch_6 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => ch_6_b0 (i % 16)
  | 1 => ch_6_b1 (i % 16)
  | 2 => ch_6_b2 (i % 16)
  | 3 => ch_6_b3 (i % 16)
  | 4 => ch_6_b4 (i % 16)
  | 5 => ch_6_b5 (i % 16)
  | 6 => ch_6_b6 (i % 16)
  | 7 => ch_6_b7 (i % 16)
  | 8 => ch_6_b8 (i % 16)
  | 9 => ch_6_b9 (i % 16)
  | 10 => ch_6_b10 (i % 16)
  | _ => 0

def cv_6_b0 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x84101
  | 2 => 0x1
  | 3 => 0xc4101
  | 4 => 0xe101
  | 5 => 0x4
  | 6 => 0x3
  | 7 => 0
  | 8 => 0x2
  | 9 => 0x5
  | 10 => 0
  | 11 => 0x6100
  | 12 => 0xc1100
  | 13 => 0x1
  | 14 => 0x6101
  | 15 => 0x1
  | _ => 0
def cv_6_b1 : Nat → Nat
  | 0 => 0xc9100
  | 1 => 0x2
  | 2 => 0x3
  | 3 => 0xc4100
  | 4 => 0x4
  | 5 => 0
  | 6 => 0x4
  | 7 => 0x1
  | 8 => 0x84100
  | 9 => 0xe100
  | 10 => 0
  | 11 => 0x1
  | 12 => 0xc8100
  | 13 => 0
  | 14 => 0x2
  | 15 => 0x6100
  | _ => 0
def cv_6_b2 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x3
  | 2 => 0x1
  | 3 => 0x2101
  | 4 => 0x2
  | 5 => 0xc5101
  | 6 => 0x3
  | 7 => 0
  | 8 => 0x4
  | 9 => 0xe100
  | 10 => 0x1
  | 11 => 0x2
  | 12 => 0x81101
  | 13 => 0x2100
  | 14 => 0
  | 15 => 0xe105
  | _ => 0
def cv_6_b3 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x3
  | 2 => 0x2
  | 3 => 0x2101
  | 4 => 0xc1100
  | 5 => 0x2
  | 6 => 0x1
  | 7 => 0x3
  | 8 => 0x4
  | 9 => 0x4
  | 10 => 0x1
  | 11 => 0
  | 12 => 0x3
  | 13 => 0xc9101
  | 14 => 0x3
  | 15 => 0x84100
  | _ => 0
def cv_6_b4 : Nat → Nat
  | 0 => 0x1
  | 1 => 0xe100
  | 2 => 0
  | 3 => 0
  | 4 => 0xe101
  | 5 => 0x3
  | 6 => 0x3
  | 7 => 0xa100
  | 8 => 0
  | 9 => 0x2
  | 10 => 0xc5100
  | 11 => 0x3
  | 12 => 0x41100
  | 13 => 0x3
  | 14 => 0x85100
  | 15 => 0x2100
  | _ => 0
def cv_6_b5 : Nat → Nat
  | 0 => 0
  | 1 => 0x2
  | 2 => 0xa100
  | 3 => 0x4
  | 4 => 0
  | 5 => 0x41100
  | 6 => 0xa101
  | 7 => 0x2
  | 8 => 0x1
  | 9 => 0
  | 10 => 0x1
  | 11 => 0x2
  | 12 => 0xe100
  | 13 => 0x2
  | 14 => 0
  | 15 => 0x41100
  | _ => 0
def cv_6_b6 : Nat → Nat
  | 0 => 0x1
  | 1 => 0
  | 2 => 0xa100
  | 3 => 0x4
  | 4 => 0xa100
  | 5 => 0xc4100
  | 6 => 0
  | 7 => 0x6100
  | 8 => 0x1
  | 9 => 0x6100
  | 10 => 0x5
  | 11 => 0x3
  | 12 => 0x6101
  | 13 => 0xc5101
  | 14 => 0x2
  | 15 => 0x3
  | _ => 0
def cv_6_b7 : Nat → Nat
  | 0 => 0x4
  | 1 => 0x6101
  | 2 => 0x4
  | 3 => 0x1
  | 4 => 0x6100
  | 5 => 0x3
  | 6 => 0
  | 7 => 0x1
  | 8 => 0
  | 9 => 0x2
  | 10 => 0xa100
  | 11 => 0xc8100
  | 12 => 0x3
  | 13 => 0xc9100
  | 14 => 0x2
  | 15 => 0x4
  | _ => 0
def cv_6_b8 : Nat → Nat
  | 0 => 0xc8100
  | 1 => 0x2
  | 2 => 0x2
  | 3 => 0
  | 4 => 0xc1100
  | 5 => 0xc8100
  | 6 => 0
  | 7 => 0x3
  | 8 => 0xc9101
  | 9 => 0x6100
  | 10 => 0x3
  | 11 => 0x4
  | 12 => 0x3
  | 13 => 0xc1101
  | 14 => 0x3
  | 15 => 0x2
  | _ => 0
def cv_6_b9 : Nat → Nat
  | 0 => 0x41101
  | 1 => 0x1
  | 2 => 0
  | 3 => 0x85100
  | 4 => 0x2
  | 5 => 0x2
  | 6 => 0x1
  | 7 => 0x4
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | 11 => 0x41100
  | 12 => 0xc9100
  | 13 => 0x4
  | 14 => 0x2
  | 15 => 0x3
  | _ => 0
def cv_6_b10 : Nat → Nat
  | 0 => 0x3
  | 1 => 0x5
  | 2 => 0x6100
  | 3 => 0x85100
  | 4 => 0
  | 5 => 0
  | 6 => 0x1
  | 7 => 0
  | 8 => 0x2
  | 9 => 0
  | 10 => 0x1
  | 11 => 0xc8100
  | 12 => 0x2
  | 13 => 0x4
  | 14 => 0x2
  | 15 => 0x2
  | _ => 0
def cv_6 (i : Nat) : Nat :=
  match i / 16 with
  | 0 => cv_6_b0 (i % 16)
  | 1 => cv_6_b1 (i % 16)
  | 2 => cv_6_b2 (i % 16)
  | 3 => cv_6_b3 (i % 16)
  | 4 => cv_6_b4 (i % 16)
  | 5 => cv_6_b5 (i % 16)
  | 6 => cv_6_b6 (i % 16)
  | 7 => cv_6_b7 (i % 16)
  | 8 => cv_6_b8 (i % 16)
  | 9 => cv_6_b9 (i % 16)
  | 10 => cv_6_b10 (i % 16)
  | _ => 0

def ch_7 : Nat → Nat
  | 0 => 0x48b280d
  | 1 => 0xb87d7e6
  | 2 => 0x15328dd8
  | 3 => 0x71399c1b
  | _ => 0

def cv_7 : Nat → Nat
  | 0 => 0
  | 1 => 0x1
  | 2 => 0
  | 3 => 0
  | _ => 0

def chAt : Nat → Nat → Nat
  | 2, i => ch_2 i
  | 3, i => ch_3 i
  | 4, i => ch_4 i
  | 5, i => ch_5 i
  | 6, i => ch_6 i
  | 7, i => ch_7 i
  | _, _ => 0
def cvAt : Nat → Nat → Nat
  | 2, i => cv_2 i
  | 3, i => cv_3 i
  | 4, i => cv_4 i
  | 5, i => cv_5 i
  | 6, i => cv_6 i
  | 7, i => cv_7 i
  | _, _ => 0
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_x5_x0 roots_x5_x0 6 s ws hint
  | 1 => checkCutEntry dom_x5_x1 roots_x5_x1 6 s ws hint
  | 2 => checkCutEntry dom_x5_x2 roots_x5_x2 5 s ws hint
  | 3 => checkCutEntry dom_x5_x3 roots_x5_x3 5 s ws hint
  | 4 => checkCutEntry dom_x5_x4 roots_x5_x4 5 s ws hint
  | 5 => checkCutEntry dom_d34 roots_d34 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cvAt s i)
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_x5 goalM u ys := by
  unfold cutHitH at h; simp only [Bool.and_eq_true] at h; have hc := h.2; unfold checkCutByIdx at hc; split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_x0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_x1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_x2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_x3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_x5_x4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_x5 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xff000000ff00, 8)], [(0x2222222222222222, 1), (0xff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_x5 == dom_x5) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_x5 goalM u ys) : RunD dom_x5 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s : Nat) := bar dom_x5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 [] cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 111 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 111 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 110 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 110 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool := cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_x5 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr; rw [Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_x5 roots_x5 goal_x5 9 := by
  intro p bank hr ha; by_contra! hsmall
  have hnc : ¬ IsConst dom_x5 goal_x5 := by
    have h0 : isConstB dom_x5 goal_x5 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
end S_x5
theorem low_x5 : Lower dom_x5 roots_x5 goal_x5 9 := S_x5.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 10 :=
  lower_slice (d := dom_63) (dSub := dom_x5) (T := goal_63) (TSub := goal_x5) (L := 9)
    (roots := roots_63) (rootsSub := roots_x5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 18, 50)]
    (by decide +kernel) (by decide +kernel) low_x5

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882614500354792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18369882614500354792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882614500354792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18369882614500354792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78130__k10_aux

theorem PEqualNP.Outside.V_meta_78130__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882614500354792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882614500354792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78130__k10_aux.upper, PEqualNP.Outside.V_meta_78130__k10_aux.lower⟩
