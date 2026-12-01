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

namespace PEqualNP.Outside.V_meta_109933__k12
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace Core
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
  let x := ((w ^^^ ((w >>> 64) * 0xD6E8FEB86659FD93) ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
  let x := ((x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9) &&& 0xffffffffffffffff
  ((x ^^^ (x >>> 32)) &&& 4294967295)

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
end Core
open Core

namespace H

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end H

namespace H

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end H

namespace H

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end H

namespace H

open PEqualNP.CircuitLowerBounds

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

end H

namespace H.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
end H.PermInputs

namespace Part0
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffeac0fac0c000ffffeac0fac0c000ffffeac0fac0c000ffffeac0fac0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (13, 15), (13, 29), (13, 45), (16, 48), (17, 25), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 48), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (37, 39), (37, 45), (37, 53), (40, 41), (40, 56), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [6, 6, 6, 7, 7, 7, 9, 9, 10, 11, 11, 11, 12, 12, 13, 13, 13, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 24, 26, 26, 26, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44]
def r2sG : List Nat := [14, 22, 38, 15, 23, 39, 25, 41, 14, 15, 27, 43, 14, 28, 15, 29, 45, 48, 25, 49, 22, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 25, 28, 56, 27, 30, 58, 48, 41, 49, 38, 50, 39, 43, 51, 38, 52, 39, 45, 53, 41, 56, 43, 46, 58, 45, 46, 60]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [38594763364656, 7885913725966, 7885778987302, 28617956798486, 40738085220393, 28776870588444, 21071330351408, 28635253451033, 7877157260838, 48568112589084, 48490620130864, 14453004310825, 28635287657497, 7847224946726, 46227171061801, 48409199849486, 20920971890198, 28643323090460, 7744146249998, 23137728866585, 28669346063894, 40793820174640, 7847225465126, 7885915428390, 28643726798876, 23270871931926]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 131
  | 6 => 1013
  | 7 => 863
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcca6d205909467ee80d9c8b55e467573
  | 5, 0 => 0x7fe9ae757bcffc4d79feac807659f05b7647eb0b700d18096d23894364e30fa164be07b66336bd7362531cc85fd9e9c25eb419c95e56b7345e21fbfb5d2c0b845c9f78b35ab9eb3b57bccbeb570a163c5664205d54ab3d1951570d19515079bc4f29cdb14e84953c4d182a3b4a6534724931713348ea7d8244f6aff544414260424ef1803f90ab1c3e400e99399626cc3836241436dbcc7e340b360333a672c13307fa4a329452472fb39c6f2f8f5a9f2e19847f2aca84a327d7402123f4817923ccf318210111c11ff1f3e01fcacef91f44884e1f139f521f114c7a12b6d5f20f76798d0f56ad410f25eb710524cb0404a8cf9703008659029fdba40208b0e3
  | 5, 1 => 0xfa2bf8acfa24fa5ef873226af7e6c21df7df3c04f7b76564f654ccaff6433f11f38473a0f2f2f485f2f2dc26f0054e83ef967dafebdd4e54ebb53f63e84cce08e727e803e2f4638be2dc53e9e1528627dd32b55cdbfaa02ad769ce4bd55a198cd0bd6664cb0e6427ca077ba4c99450a7c650ac5dc5d41ea1c59f7a53c50eb80fc3158424c1d4d811c0df054cbf546c68bdb150cebd37a408bb796d30bb1c0e12b9674ce8b7b5bebfb544887ab2bf59abb1b098e5b0b68054af500badadf6b195abc62976ab732be0aab4a7e2a979fd52a905a175a84ab352a6c77830a69f5c37970cd8f796886c7695ba3ecf951fbc148aa1bf518917e7a987271eb485f6b825
  | 5, 2 => 0xfcbe428afc3e5f6cfc37e347
  | 6, 0 => 0xfb6d44e0f812a900f4cb4460f3e842d0f3bf8150f1d4f220eefaf220ec97f570eb3078d0eabf9e60e6fec5d0e62efad0e38b01a0dff27980de031200dd920b80d8980780ce0e7820cb26ec30c9536490c944a4a0c4cfba40bed97cd0bdbd5160bbe21310b334bd70ad0faae0aaa7d3a0aa819660a3b9de909dde17509db0d92094735c20917890a0903f87a08d010fd087600ac0871fc6c084073f20808e29207a3b2a5076544d30705ff0506fc084b06b19df906a0f18c061accec053de0eb0538b0b7045a31c503c8b36d03542181032c26c102c6d1cf025e508401d1a7a201cfc98501c033ac01b0da2c0180b827015e878b00d2cec2009a58ef002290b3
  | 6, 1 => 0x1eac8e6b1defd7a31dd579531dccb8361dcb34721d6436e31d5b138f1d2ffa051c83fe771c4fd5821bdeb8e81b793bd51b34538a1b2e92191ab036231aaa911e1aa6ae2c1a7543dd1a577d0119c2bfe61995accb19801457193ed7f918f7901a18d2284318a8ff3f18a5700018587b7d180f632b17dddf4a17a4fc3a1744290416c82cb9169a44a516764e001631d04915c7d8c5156585c314b67c2e1492531c147ca2171440bb0014390a6913ef796e13661a2c13588620133c75d612d69634127fcc1a1252992811e396e4116d304411647fb0112cf0ca111fad8d10b445041094c6c3108d6dfb10583fa81031b8821030e22410306e6210130d2d0fe1a874
  | 6, 2 => 0x2e5ce8c32e30d4252df5eb342d85d3ab2d1d0b902d15b2c82c6fcbe02bc607db2ba593ef2b2d316e2ae931522a561c5629ff070329fbe72b29e98c4a29d6dfe129427218293ab390291d7b1628c57cdb287524372861fd91284665fe27f4bb4c2761067a274262f9270e321a26c3e2b626c2cbf52686b2d4264d853d262f3b9c262c23dc25bfb280257fed71254d6443248bcd4a239790b323844d182305ffcf22faf722227d76022251588f21c625b821b161de217183d2215bed4a214fd56620f75b5a20f4f61620ee334f20c051c8209e212c203a2c2b20232cb22012dee1200c28941ffca32d1fe93cb01fcdac661fc70c141f1d5d6b1f1467ed1f01a0ae
  | 6, 3 => 0x3f2cff073ee109f03e2197f13e1787fc3e13f52c3e121ee63d9db2e13d40ee4f3d26d8da3d0964093c9b23ae3c998df33c55f1333c4ba5913c144d0b3b97efe33ae911df3ae7d0a73ae3935539efcfc439d715a539c57f43395e6935395820513918baac38d81a4f3882791f381b167137e5c3ec37866f1137856c1e3758db66372947ae36fb740936a75b3735c9ccf035bd60913598a0613571c985355a6d10353ea5f8352dcca634477e94343d7f8c33d6d3073334e2be331d4d4f32631be5321213ce31edca90315a4b08315202b630fbee6230cf848730cbe07c308c36d7307af1013058c065303dcaf13020e8262fbb95322fae30f22e6976b92e672da4
  | 6, 4 => 0x4f921ee24f9097724f6cd6a04f5a5bb44ef52f784ea54b154ea3d3374e36b7ce4e2f67324d54c2514d5425494d4ed8184d4e38404d14fd424d0335ce4ce105324cc978274c0777b84b3556a24aef72714ae52d904a9b0fa04a0e187849aa6efd497a6ab64979c3194939fe0a493630344919086e490a157348e048ae48dc2ce348cbcb90481a67fe47a13865479e02204771761f476781d14700bd5b46fe25c946c276fb46c01068469a772545846c29455665ca43c6392d432ceb27424ef1804220525e41d0b38c4169d568415e26f6411f39114114ea4140fae40140e4399240950612401fd58040174a3b3f97e0593f8917d63f72ef1b3f6dc2573f4d2ac1
  | 6, 5 => 0x5ff46bb55fce5da45fc9a70c5fb4ab965f6bc7d15f4cbe1b5f23304a5dd6961b5dd646e05dc0b3195d9d2f0e5d794da95d06d9565ccf5c885c3c62325c2a66c35abdb0d15aae4c025a9fccc95a82c9205951222e5948ee2a592bda1e5915b51d58d764c95890fe3357dc1a7b57d2d9175799dad3577fa7ce577015745754e18156934c7f565d7727565d012155e6ae0255d024dc55b487765545d1d35514cbcb550abdec54daf3df54da633554d31b0054b5fefb549a0f15546fa0ed5448f617541c5f455415a57f53d9e84553639fec5346aa805307999252e5fe1d52d83cd95295d8ff51d9883e51c85018518c985251042cd050ef7089502fe9644fbb12c8
  | 6, 6 => 0x6fde726c6fc9baf06fbd6a8e6fbb97076f8047b06f6bc4636f0617e26e75901b6e67fb316e063fe56d0280486cfd091c6c6352d66bec80e66be2a0816afd88186adedc186a937e0a6a7784b66a5b304c6a5b179069cf5e96695fe4d268f336c768d60ea468c940dd689226fc68142456679aee0e678ebb6b673f85f8673af5f1671e27a766f4b716668018586632b3ca65a6801c65a14d3b6581a1616564cbee6518378f64cf1649648dba39645365ba6403955063a95cdc636486c06343286f62d7517862c92c5362ac4624624a6bf4621e531d62071146617bf9d66176eefd615ffae861313ef8612e8c4861104d2d60e511ce605f4d41603938156023d333
  | 6, 7 => 0x82e5648582435bd381ebdfc581e036f781831c858115ff068114caad81029ce3809fa5f5808bda1d8082700e802683fb7f8d50a47f8ce1837ee97d907e685c9b7e1400287dc9215c7dc90b447dc42c327d570e897d36d36a7d08a3037c696c817bd502e87b62fde27b0a09c87ae398847ae098ff7add20e77a9f17437a3223ef7a2ddffc79fd4a7279baccb2798902d4797f5f4f7950fec67926355a78eaae9c788e6d497854bdc0782529a177c33c617785fd287730f7cf75f19626752b526674b59e4e749da263746e26a7744063a5733b9f897301ed7f722597be7206a3bd71c04099717f6a3771716097715b5fcd714e82a670e8ab1970caec667094df4c
  | 6, 8 => 0x8fc3eaba8fc3e4568f867e048f7401858f4780bc8f2c0d788ebfe1518e74c8688e28d1bf8e03bf888de8cc398db529bc8d5331338cde14a48c6bdf208c66b7398c22ca0a8bcca44d8bb440378af03ffe8ad473e48a9e37bd8a90f35789e2b31789b7e9ab899ad29d899ab1318950959a8921a23c88c39c1988a54dd58847cad2882bd408878245b787613c02875c9fc4874118d187409c618719c60586ee53f2864adbad863c4b93861b183485eb5c1885d58be585c92b7c85bfb1f985a6dfa28587a68e84e89ce184bd147584a4c8ce84a4658f847c4d18846abfbb842b52f383d798bb83cd53da83cd507783661999833ea177833ccb0882f6ba2d82f63ec2
  | 6, 9 => 0x9f5d440c9f1ada149edc08d19eb7a3689eb5cfe19e8973859e7a808a9e687bc49e2917319dfae9869d6fc8f59d5202199d07c8ca9d0005a59cd3274e9c79a0d59c64f7779c3e1d799a11fa269955506a9941429c993d5a9198f828169838bfd697cf08c6974ad4a496ef79b7969b27b3969ade5896855558967d50c8964765fe95c53372957a51329569885d94c99ff994b6fe41949861fc94860d9f945f04c8945ed843944c28d993e3dbb1938889679387f31393733b599356fb89932c3d9a930afb639303805892e3794a92c0287b92bcdcb392b15966924602ac923b4d4391fca3f391d02bb991a67efe913376dd90910c169067e28e90583bbe8fcf141a
  | 6, 10 => 0xaf399e33ae761a3eae2ec3cbade3b66aadd15b64ad5e3b4dacf202e9acb904a5ac87f557ac6601b3ac0ec2d1abcfc589ab89a2ccab6263abab455871ab38dbe7ab23bad7ab0ef098aabbbd70aab09c49aa8b4e93a9f65c2ca9f38682a9ec1411a9b615bea9a56cb1a97647b2a9526ca4a93f0c6fa8c6bb9ea7dc88f5a791a954a7876473a7413c57a7402b2ea70a29ada6f23cd6a6d91a4fa6c77830a6b04f5ba64154b5a6402e78a59e82b9a5894032a5860be7a52d92a2a45248a8a413ad02a3a4d841a34e9104a343322fa28d7855a26fb27aa25d8f3aa252df2ba1550e8fa137312ea122c067a0c89a53a060c86ba05598a79f90bdbe9f900f289f7e838f
  | 6, 11 => 0xbddaf57fbdb150cebd50df20bd448d5abd336f56bd1e8435bd1b794ebca2df68bc3b625abbca9038bb1e73e5bb1d02e4bae1668cbae11e44baca3eaaba98ebccba3f65f1b9f80dc2b9ae9075b99766f6b9586fefb942d370b905ad60b8d98466b8c2e8eab80a1764b7ed4b8fb7db88b2b7d870d8b74203acb72f1013b677fa86b5dd9537b5dac2b0b5a724e5b587f407b559f5c8b5058be7b4cb32d2b4bd2932b4124c57b34b149cb310aa4eb2fb7f47b2e55436b2cad819b2b2d4fab298777bb26b278db22aedb1b20295ffb1dbbfe2b1acf4cfb1a676a3b18b9d34b184f7d2b1072594b0fe368bb0c28d96b0acfa08b04949e8b043c4f8b01037e0afb2ac05
  | 6, 12 => 0xd00f825acf6faa1dce1e4839cdfd96b0cdd912c5cdd641abcd9594b8cd237df9cce1b1b3cc5fb16fcbd0e412cb72cf32cb6d6a53ca9bbd7dca8ab1a8ca6bfb37ca4b97b1ca30b0e2c9dcccb0c937efe0c8f46d55c861adecc8404328c8019044c7af3e81c71c2625c709aed7c6afe9e5c69b0de9c6908a69c652b378c64279e3c63b577dc61e8356c606effbc5ebaa19c5938cacc56ca22bc54edd83c53a2607c4f8b4ddc4bce472c4573584c444b9b7c42541b4c38d3398c386462ec305b3d5c2d4eaadc2a39d95c26d7433c243841ec183ea12c16115dcc14a5b8ec094a830c07d2ccfc054e321c003e921bfbd9318be4b7f02be1ba272be1a6529bde87088
  | 6, 13 => 0xdf0b5072df0a453fdf009a85decbc8ebddb835e9dd9afd6fdd2e1100dca9a128dc8c2deedc523903dc331ca6dc078996db8b834bdb15c103db0a85eadae18d5dda80909dda7f6bd7da5e0d86da45ffc3d9fc28ebd986f86ed8f6c28dd8af0c8ed8934495d87739cbd866a9d9d801cf71d7ecf578d7a547b1d794942dd7884408d775e161d6f7dcf9d6e942bbd643a811d634f047d5c70b38d5620d4dd55a198cd4acad7cd47f9568d463fed3d4038888d3edf5f9d3ca4879d3621075d3011eefd2534c70d2443840d24421bfd1e0eaddd1d895e8d19883dbd15bca1bd159b388d1348cf6d123383dd0f25353d075c7d6d0747275d069b8bfd04f4769d046bf35
  | 6, 14 => 0xf0c0b67ef0411a71efeea7d8ef924ed6ef492c0beee96a41eed23d48ee692faaee086729edef1a14edd0674eed559ca8ed2fc7aeecf0a546ece3ed54ecd78c36ec89397cec696376ec661b39ebedbbdfeba47f2aeb955f74eb735b7feb6d7619ead0603cea9b73f1ea5e8678ea3a0b10ea18acbfe9f56816e9d7ef69e908ee1ce8f85e2ae7b66dc3e788c630e724024ae6a3e1f4e692b722e6921d42e689cb6ce5c296c6e598f35be572c578e546899ce51149b9e4f5b324e4b7ebd3e4953cd9e47faa4ae46f8a9ce46f7484e438bf1ee3120e08e2a6c823e21c3aa4e210d099e1dc4a37e1933521e11ef245e1091038e1077c27e00ea2d4e0015e6edf147c1e
  | 6, 15 => 0xfffbb9aaffbed04cffacf1c7ff6cf4caff63f199ff62afe9fee8feb7fe1b79eefe08e54afd6d7347fd3cfb7ffcf7cf8afc7258b5fc20ba72fc194883fc0381f8fbeef878fb872f22fb7326b3fb633f7efac1ce00fa80feb0fa407ab6f945d08bf8ce71c0f813c818f777e805f72fdda0f719df12f68b4d0af6846db8f66a53faf6561caff59390b9f58341b2f5013eedf50128d5f4ac2c9af48d1ed8f3b1c22ef3a89d57f37dea94f3521ca4f2ef1263f2ecd598f2e0340cf29c2aebf19d343af1569b54f118a607f0e5e0b0f0db1644f0d3738c
  | 7, 0 => 0x108d6dfb107e9cd91073d4a3106456271032ba230f1d4f220efed3900ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30c9536490c6db15d0c5108db0c1f0e000bbe21310bbdcae60b8506bb0ad3837a0ab417a50a4423ee0a3b9de90a3766280a2d9449092efea20916179c090f95ba089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc88306beed7b068b8800065beee505fd5b980580a2f7053de0eb05165154050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f5274027df79d024753ff0143c5010142391700fce9f100d2cec200bf5a2e00a9b6ee0028900600276699
  | 7, 1 => 0x2264100421fac65c21bd913e216e0155216351582151742e20e67c2620c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fcdac661face0891f656e7a1e50d50c1e268b4a1dc4750a1d96888e1d919b581ca116c71c4fd5821c4d369a1babc2941b75ba961abf489a1ab8ea191a9ea57e1a8c5d501a3cac251995accb18fbccf418d22843187237621824b7dc16be2ba416a993be1660a9ab14ba5037148099ea14791392145efc6a145da40e1426c87513bcccb013b45aae137a88fd1318f67212718a3412518a1a11f189ee11cf33d111bc967a1162bb26110e5d161109cf3b10ba07d310a735d6
  | 7, 2 => 0x32e91e73328c7aad3237c454320176c331fb38f831b123d5317830773155c7bc30da0ebd30cbe07c30ad9865307af1013058c065304e092f303dcaf1302f7f702ff722cb2f7ab1342e672da42e5ce8c32dd41b8d2da2f9af2d85d3ab2d15b2c82cec9af42c7a8afd2b60b1d12b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd72783a86726e9630d269d98d625f1c52f2597ea112527789824fc49b024de89592484a3232458c7552452cdc42427675d241d4e53241544ca233e2fb222847708
  | 7, 3 => 0x46aad186468a39f045dd3277455ae285453eb0fa45315ed045061d5f44f56578445a49b8443626984421c37643839dd5437ad2c44318d0d442d7453841f7bc0441d1bbf641b38e97416bc30e4114ea4140cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3d96b8da3d4cb3413c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b39a906a338ed936338d81a4f38a530ae3882791f3800e7bd37f376e33728610b3726a6e33686c9cc35ee7aef35a0434c35847f2a3542839334c92e343499b06f33cfe40333c0338b33ab47e93380075e337bd49d332af0ac
  | 7, 4 => 0x5a9fccc95a2630c359e8706d598009fc592c740558f343c758c48c98584e7c46584c064f5795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d51f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e507949fc5063bd81505828d05040efe9500fc61b5004196a4fed32064f161cee4e0075444dbd02604d94237d4cf333df4ce293504c7f67984c2c42b44c0b7e384c06b8254bb7b2f94a7891e54a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c4919086e490ff18948f3301948509f2348476cbe47cd49bb47b89e9c479702754769b00846e268c9
  | 7, 5 => 0x6f5bd5f76f2c12466f1dcb1d6e86f1a16e67fb316d2c97716bfca8066bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed5672bcafc66846b48668268046645b3a565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65a14d3b65440bea6513560f64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a624424396222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f4cbe1b5ee98ae25ea5d7675e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d
  | 7, 6 => 0x812502fb8115ff0680a0c4e6804e352d800c08e37ed86a567ec4ae837e584d187e26d7447df19bd27d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027acd31b57a6335f07a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778b717d978247a4177c869c377a4d5ec7733446677161f997634d98b75a50a60758f9198754f335c753e177d751d4ba073c9d6b4733b9f897333f1ae7306f3a572b011097220167d720dae277202970771c04099717442d67147ddb070caec66709395f4707140f87051442e704d82d86fde726c6fbc80dc
  | 7, 7 => 0x94c9b8e9945f04c893dd017f93d864889387f3139306df0192b15966922d4f2d9224dfdb91a67efe9167163a907c51c6904ea41b900c538b8f8d75078f8d1c798f4780bc8eb607618e2d73338dc45a808dad65468d69d10f8d5e72bd8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea418a9e37bd89b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd588a158da884a1a7e87a82f6b871e73af871cce6686e89b8e868fea9e8654e00086304c0485a4aeb3859ba7a1856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983673d7382f63ec28285997581e3a36a81e036f781c9af7b
  | 7, 8 => 0xa7e72ad3a77d2f0ea5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea05598a79fa82ea49f7e838f9f58456f9f47bbb29e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d2d330c9cd679fa9cc9eb919cb62c479c172ec79be0d8e19b4019af9afd85b69acb4d9c9ab8b7ce9a8478e99a26709e9a14481b99eeea2499a208f7997ef51b9955506a9949cbf999330d2b992c389698eb3ddb98c0fff498a7e0039847b04f983672d6978f8c239716e5d696dc2e2596d76d9f96a2744c95fd8101957a513295267c5e9507b50994f982ed94f7acee94f0857b
  | 7, 9 => 0xbdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b69ef75fb665dce9b5183c56b511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b20d9da0b1ce9eb1b17e4e9cb151fdb6b0d55eebb030705fb01eb719b01037e0afa94676af969bdaaec04cbbae9f33ceae7dab5fade3b66aadbee75dacfc9db3acfa5fb3ac4a050dabd1ce00abadfb45ab083cc7aaca9169aab824efaaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7
  | 7, 10 => 0xcf14380ccec24d60ce5e7691ce22c4f4ce1679b9cdffe65ccdf37e53cdd641abcd974070cd9594b8cd28d144cc576b08cc42b533cc35c40ccba5222acb9fab22cb54035dcb157577cafd6bbdcaf3b50fcaae8294ca9bbd7dca472c2aca3c7572ca33a57dc927175ac9202378c85a12cdc8261d77c82357bdc74e1866c74069bcc730abb0c71353fdc5dfd410c5c1d921c551dce4c54f379bc54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec3b2fe71c39557abc33703dec32c5e84c3210f03c26d7433c2605d6dc216fef1c200fca8c18aba8dc11f18b5c0913df2c0804dacc003e921bf8b44f0be855e35be713df6bdc03678
  | 7, 11 => 0xe1470e65e1077c27e0cf511de0655558e0301383e0015e6edeee27ecde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc2d1153dc07c560dbf59c9cdbacb6aadbab524fdb8b834bdb399693dab80af6da86b7b4da1fed82d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed866a9d9d801bec7d7e7565fd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d52d5ae1d5067746d4a036c4d3c8b82fd37a265ed3460116d29d4c98d1fce127d1f178f1d14559c6d04f4769d00f825acfcea77fcfab6502
  | 7, 12 => 0xf5013eedf50128d5f4b826c9f48b452bf33eb280f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efea776eefa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded9cf992ed80b709ed66da21ed559ca8ec8750edebfb57f7ebedbbdfeae4bbcbeaddbe6feadcbe92eabc4b18ea3a2400ea3a0b10ea18acbfea0da6b3e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4716d0fe3b8f07de334c597e27d7739e26bf825e194e30de1933521e16a1d4de15485db
  | 7, 13 => 0xfffbb9aafffb26d5ffd2a1d6ffbd0a64ff7b92f2ff63f199fea9ff6bfe6ceccffd53b015fcf7cf8afc3620f5fc20ba72fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf80d7f7af7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da82f63ec2804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff00
  | 0, 2 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000333333333333
  | 0, 3 => 0xf000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 4 => 0xcccccc00cccccc00cc00cc00cc00cc00aa00aa00aa00aa00555555005555550055005555555555005500550055005500333333003333330033003300330033
  | 0, 5 => 0xffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff0000000000ff000000ff000000fa00fa00fa00fa00f000f000f000f0
  | 0, 6 => 0xa0a0a0a0a0a0a0a05ff05ff05ff05ff0555055505550555050555550505555505050505555555550505050505050505030303030303030300ffffff00ffffff
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa
  | 0, 8 => 0xff00ff00ff00ff00f3f3f3f0f3f3f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 9 => 0x22222222222222221515151515151515131313131313131311551155115511551111555511115555111111115555555511111111111111110fff0fff0fff0fff
  | 0, 10 => 0x33333333000000003333303033333030333300003333000033303330333033303300330033003300323232323232323230303030303030302a2a2a2a2a2a2a2a
  | 0, 11 => 0x3333cccc3333cccc333377773333777733333f3f33333f3f33333333ffffffff33333333cccccccc333333333f3f3f3f33333333333333333333333330303030
  | 0, 12 => 0x44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c373737373737373733ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff
  | 0, 13 => 0x55555500555555005555505055555050555544445555444455550000555500005550555055505550554455445544554455005500550055005050505050505050
  | 0, 14 => 0x5555555555ff55ff555555555555ffff555555555555555555555555555500005555555555005500555555555050505055555555444444445555555500000000
  | 0, 15 => 0x5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555555ff555555ff55555555ffffffff55555555aaaaaaaa5555555577777777
  | 1, 0 => 0x8080808080808080777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa
  | 1, 1 => 0xa0a0a0a000000000a0a00000a0a00000a000a000a000a00099999999999999998888888888888888888888880000000088880000888800008800880088008800
  | 1, 2 => 0xaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0
  | 1, 3 => 0xaa88aa00aa88aa00aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00fa00fa00
  | 1, 4 => 0xaaaa0000aaaa0000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa88aa00aa00
  | 1, 5 => 0xaaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555
  | 1, 6 => 0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa00000000
  | 1, 7 => 0xaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0
  | 1, 8 => 0xaafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabbaaafaaafaaafaaafaaaaffffaaaaffffaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaafafafafa
  | 1, 9 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbafafafafafafafafaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaa
  | 1, 10 => 0xc8c0c8c0c8c0c8c0c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0c0c0c0c0
  | 1, 11 => 0xcc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0
  | 1, 12 => 0xcccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0ccc0c0c0ccc0c0c0
  | 1, 13 => 0xcccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0c0c0c0c0
  | 1, 14 => 0xcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0
  | 1, 15 => 0xcececececececececdcdcdcdcdcdcdcdccffccffccffccffcccfcccfcccfcccfccccffffccccffffcccccfcfcccccfcfccccccccffffffffcccccccccfcfcfcf
  | 2, 0 => 0xdddddddddddddddddd55dd55dd55dd55d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccfcccfcccfcccfcc
  | 2, 1 => 0xeaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaea00000000eaeaaaaaeaeaaaaaeac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0
  | 2, 2 => 0xeecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0
  | 2, 3 => 0xeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeaeaeaeaeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 4 => 0xf0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeecccccccc
  | 2, 5 => 0xf0f0c0c0f0c0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0
  | 2, 6 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0
  | 2, 7 => 0xf0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000
  | 2, 8 => 0xf5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f2f2f2f2f2f2f2f2f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0ffff
  | 2, 9 => 0xfaeaeaeafaeaeaeafaaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00fa00ea00fa00ea00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f5f5f5f5f5f5f5f5
  | 2, 10 => 0xfafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faf0aa00faf0aa00
  | 2, 11 => 0xfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 2, 12 => 0xfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfccc
  | 2, 13 => 0xff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfccccccccc
  | 2, 14 => 0xff00ff0000ff00ffff00ff0000000000ff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00ff00cc00ff00cc00ff00aa00ff00aa00ff00aa00aa00aa00
  | 2, 15 => 0xff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff000000ff00ff00fa00fa00ff00ff00f000f000ff00ff00cc00cc00ff00ff00aa00aa00
  | 3, 0 => 0xff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff333333ff333333ff0fff0fff0fff0fff05ff05ff05ff05ff00ffffff00ffffff00ff00ffffffff
  | 3, 1 => 0xffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff55ff55ff00ff00
  | 3, 2 => 0xffc0ffc0c0c0c0c0ffc0ff00ffc0ff00ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00
  | 3, 3 => 0xffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00
  | 3, 4 => 0xfff0f0f0fff0f0f0fff0f0f0ff000000fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffeeffccffccffccffccffccffccff00ff00ffccffcccccccccc
  | 3, 5 => 0xfffcfffcfffcfffcfffafffafffafffafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00
  | 3, 6 => 0xffff0000ffcc0000ffff0000ff000000ffff0000fafa0000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000
  | 3, 7 => 0xffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000
  | 3, 8 => 0xffffaa00ffffaa00ffffaa00ffff0000ffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5555ffff5555ffff555555555555ffff3333ffff3333
  | 3, 9 => 0xffffc0c0f0f0c0c0ffffc0c0c0c0c0c0ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaaaaaaaaaffffaaaa00000000
  | 3, 10 => 0xffffccccffff0000ffffccccffccccccffffccccf0f0c0c0ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 3, 11 => 0xfffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeee00000000ffffeaeaeaeaeaeaffffccccffffcccc
  | 3, 12 => 0xffffff00ffffff00ffffff00ffff0000ffffff00ff00ff00ffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafa00000000fffff0f0fffff0f0
  | 3, 13 => 0xffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000ffffffaaffffffaa
  | 3, 14 => 0xffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55555555ffffffff50505050ffffffff33333333ffffffff0f0f0f0f
  | 3, 15 => 0xffffffffccccc0c0ffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 0 => 0xfffffffff0f0f000fffffffff0f0c0c0fffffffff0f00000fffffffff0c0c0c0fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffcccccccc
  | 4, 1 => 0xfffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0
  | 4, 2 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7b5b952d2747b5b93409846e4d02600a47b5b952cd04
  | 5, 0, 0 => 0x1ed6e5272f42c5001ed5fd3d3dca85001ed5fd272f41c5001ed6e57f4f4855001ed6e5253dcbd5001ed6e57f4f48c5001ed6e57f340c0500210795c94f4f757f1ed6e57f4c0bd6001b95fcd03000a5001ed6e57f2f4465001ed6e57f3dc915001ed6e57f340345001ed6e57f3dc835001ed6e57f534d05001b95dd3d3dcbd5
  | 5, 0, 1 => 0x1ed6e57f558d05001ed6e57f4bcbd5001ed5fd3d3dc7c5001ed6e54e340965001ed6e55e340965001ed490d02581c5842036e57f340bd67b5cf6e57f340bd6001ed6e524340815001b95fd563400a5001ed6e57a340965001ed6e57f49c965811ed6e57f49cbd67b5b9530d02f4756001ed6e53d2f46257b5b96557f4f5116
  | 5, 0, 2 => 0x1ed6e54c2f46657b5b962524340bd6001ed4f4f72f42f5001ed6e57f528d05001ed729b95fcd057b5ce6e57f4f5116001ed6e57f49c755001ed5bd3d3dcbd5001ed5fd3d2f45f5001ed530d02f41c57b5d16e57f4f50b6001ed6e57b340bd5002037b5b9340965001ed6e4f72f4475001ed6e5242586657b5d9739b95fd3d6
  | 5, 0, 3 => 0x1ed6e54c340755001ed6e5243889657b5b95fd3d3dc9d6001b95fd3d3dc795002107157f4f4f7500210779d45fcbd5001ed735994f4bd5001fc7417f4f4bd5001ed6e524388a457b5b95fd3d440d06001ed5fd2c3dcbd5001b95fd3d2f45b5001ed6e528374a150017f4f4f72f41d5001ed6e54c340965001ed6e524424d05
  | 5, 0, 4 => 0x7b5de6e57f444d06001b15fd3d3dcbd5001ed6e5283749657b5b96d17f444d06001ed6e53d378bd5001ed6e57f354bd5001ed6e57f49cbd5001ed6e524340a45001b95fd272f40a5001ed6e52442cf75001ed6e526340965001ed79d6e49cbd5001ed7317f550d05001ed6e54c340905001ed6e57f53d275001ed6e52442cd05
  | 5, 0, 5 => 0x1b95fd3d3dcb25001ed6e52435c965001ed79d954f4bd5001ed6e5563402c5001ed6e524340965001ed6e4d02f4365001ed5fd563401c57b5b96557f49cbd6001ed6e54b4f4f75001ed6e54c340b05002107397f4f4bd5001ed6e4d0258485001ed6e54c444d05001b94f4f72f42d5001b95fd3d3b8bd5001b9490d02580a5
  | 5, 0, 6 => 0x1ed5fd3d398bd5001f77197f4f4f757b5de6e57f474e86001ed6e53d3dc9d5001f671d7f4f4f75001b94f4f72600a5001ed5fcf72f4435001ed6e54c340bd5001ed6e54c368905001ed6e57f540d05001ed6e54c420f75001ed6e57f558665001ed6e538340965001ed6d57f340bd5001b9530d02f40a5001ed6e57f2f4655
  | 5, 0, 7 => 0x7b5e56e53d444d06001ed6e57f55cd05001fb7457f4f4bd5001ed731b9530d057b5d16d17f340bd6002026e57f340bd57b5b95fd5d43cd06001ed745964f4bd5001ed6e56b340bd5001b95fcf72f4405001ed6e53d3dc805001ed6e5243409e57f1ed6e57f558d06001ed6e54c484d05001ed6e53d3dc985001ed6e54b4c0f75
  | 5, 0, 8 => 0x1b95fd353dcbd57b5b95fd6e53d2767b5b95fd272f4756
  | 6, 0, 0 => 0x1f07b5b95fcd02f58007b5b9689724f4bd6001ed5fd2b340bd0719ed6e57f4f4f7328757001ed751b95fcbd0fd9ed6e5975fd3d340bd700208775b95fcf72f58007e5b95fd3d2c0596001ed6893d374bd0718007b5b94f5243dca46001ed6e57f4f4f728d8007b5b95313d2f4596001ed7317f4f4a71658006e53d3dcbd0b00a6001ed6e5724f4f72598007b5b95fd3d430d06
  | 6, 0, 1 => 0x210795b04f4f72f58006e53d490f72580a6001ed6e57f4a0d02f58007b5b95fd3d3dcc86001ed6e59c5fcbd0fd8007b57f4f4e92f41c6001ed6e53d490d02598007b5b95fd043dcbd6001ed6e52b340bd0b18007b5b95fd3d3dcc66001ed6e57f49cf72f5800831b95d93d3dcbd6001ed6e57f4a4f72f58007b5b95fcf72e43f6001ed6e57f550d02f58007b5b95fd3d3dca46
  | 6, 0, 2 => 0x1ed5fd5d3dc900718007b5b95fd3d464f76001ed5fd3d3dcbd0718006e57f4f4f72580a67f1ed6e57f4f511341c007b5b94f4e92f42c6001ed725b95fd3d1658007b57f4f4bd1441c6001ed6e57f4f4d0259a107f1b95fd3d340bd7001ed5fd3d3dc810719ed6e57f4f4f72f4347001ed79d6e4f4f72598007b5b95fd3d2f4666001ed6e57f258590fd8006e57f4a0f72f40a6
  | 6, 0, 3 => 0x1ed6e53d2f4510b18007b5b96513d340966001ed6e57f4f4f73158007b5e76d93d3dcbd6001ed6e57f4f4d01a58007b5b95fd3d1d4596001ed5fd40340bd0718007b5b95cd3d3dcbd6001ed6e5a24a0dd2f58007b5b94f4f72042c6001ed7417f4f4d02f58007b5b96957f3dcbd6001ed79d3d3dcbd0c18007b5b95fd3d3dc4e6001ed6e53d3dc961218007b5b94f4f7328256
  | 6, 0, 4 => 0x1ed4f4f72582c0718007b5c25fd3d3dc6c6001ed6e57f4acbd1998007b5b96893d374966001ed6e55d3dc900b19ed6e57f4f4f72f4787821ed6e57f4f511341c007b5b95fd3d430f76001ed6e57f4f4ff2f58007b5b94f4f72f42c6001b96513d3dc960298007b5b9508d02f42c6001ed6e57f40c750fd8007b5b96b5243dca46001b95fd3d3dc690298007b5b95fd3d35c966
  | 6, 0, 5 => 0x1ed7197f4f4f72f58007b57f5593d3dc1c67b5b95fd3d3dcbd209ded6e57f4f4f72f433700210725b05fd3d3dd8007b5b95fd3d404bd6001ed6f97f3dcbd0f19ed6e57f5593d3dc347001ed6e57f4f4f70e19ed6e57f4f4f72f4747001ed6e5904f4f72599ed6e57f4f4f72f46d7001ed6e57f4acd02599ed6e5975fd3d3dcbd7001ed5fd3d34cbd0718007b5b95313d3dcb06
  | 6, 0, 6 => 0x7b5b96997f4f4f72f5c007b5b95593d3dc2c6001ed6e53d340ca0b18007b5b962d3d3dc966001ed6e57f4a0f72f58005fcf72f43f0700a6001ed6e5824f4f72f5800841b05fd3d3dc756001ed6e53d490f72598007b57f340bd0fc1c6001f36e57f4f4f71c18007b5b94f4f72f4366001ed6e57f4f4e92599ed6e57f4c0f72f4757001ed6b5243dcbd0719ed705b95fd3d3dcbd7
  | 6, 0, 7 => 0x1e56e53d3dcbd0298007b5b9490f7340966001ed795b94f4d02f58007b5b95fcd02f4326001b95fd3d340750298007edb95fd3d340bd6001b93dcbd0fc2c0298007b5b96653d334bd6001ed6e4d02f43f0b18007b5b95fd3d3dc966001ed6e57f5b9272f58007b5b95fd3d258516001ed6e5964f4d02f58006e53d3dcca0b00a6001ed6e57f4f4b61659ed6e5884f4f72f4757
  | 6, 0, 8 => 0x1ed72d7f4f4f729d8007b5b55fd3d3dcbd6001ed6e57f4f5152f58006e54c4f4f72f40a6001cc5fd3d3dca70298007e5b95fd3d340b06001ed6e57f4c4f72f58007b5b96513d3dc9667b5b95fd3d368bd1d5c007b5b95f93d3dcbd6001ed6e54c4f4d02f58007b5b95fd3d3dc696001ed7317f4f4d029d8007b5b95fd60340bd6001ed6e57f2f4661458007b5d05fd3d3dcbd6
  | 6, 0, 9 => 0x1ed6e57f4f4f72e19ed6e57f4f4f72847577b5b95fd5d340bd1d5c007b5b95fd3d3dcc967eded6e57f4f4d02f5c007b5b960d3d3dc9660020c6e5763dcbd0fd9ed6e57f490d02f47577b5b95fd6e4f4f7329c007b5b95fd523dcbd60020c7b5b94f4f72b58007b5b95fcf72903f6821ed6e57f4f5113ddc007b5b94f5383dc966001ed6e57f4ecf72f58007b5b95fd5c340bd6
  | 6, 0, 10 => 0x1ed6e57f3dcbd1158007b57f3dcbd0fc1c6001b95fcf72583f0299ed6e57f4f4f72f4247001ed6e57f4f4cc13d9ed6e57f5d93d444d07001ed6e57f340960fd8007b5b95fd3d3a0bd6001ed6e57f5c13d3dd8007b5b96b5243dc966001ed5fd3d3dcca0718007b5b95fcbd1983f6001ed6e57f54cd02598007b5b95fd3d3dc6b6001b95fd3d3dcc10158007b5b95fd504f4f76
  | 6, 0, 11 => 0x1b95fd3d3dc750298007b5b95d53d3dcbd6001fb6e57f4f4f72f58007b5b95fd3d340756001ed6e57f3fcbd0fd8007b5b93dcbd0fc2c6001ed79d6e4f4f71d58007b5b96593d3dcbd6001ed6e57f1d4590fd800725b95fd3d3dc0a6001ed6e53d3dcca0b18007b5c96e57f4f4d06819ed6e57f4c0f72f5c007b5b95fcd02f4446001b95fd3e3dcbd01d8007b5b95fd3d4448b6
  | 6, 0, 12 => 0x1ed6e5854f4bd14d8007b5b95fd012f43f6001b95fd3d388bd0298007b5b95754c3dc9067b5b95fd3d3c0bd1d5c007b5b95fd513dcbd6001f96e57f4f4f72c18007b5b95fd3d2f4526001ed6e54c4f4f72f58007b5cc5fd3d3dca767f1ed6e57f4f4d02f5c007b5b94f4f7204696001ed71d7f4f4f729d9ed779b95fcf7340bd7001ed6e57f4f4bd1598007b5e56e53d3dcbd6
  | 6, 0, 13 => 0x1ba5fd3d3dcbd0258007b5b95fd3d358756001ed6e57f4f51b2f58006e57f3dcd22f40a60020c6e53d3dcbd0b98007b5b9530f7340bd67b5de6e57f3dcbd1d5c007b5b9490f72583f6001ed6f5b95fcf72f58007b5b95fd2b340756001ed4f4f71d42c0718007b5b95d13d3dc966001ed6e553490f72598007b5b96893d374756001ed779d46e57f2f59ed6e57f4f4f72f4737
  | 6, 0, 14 => 0x1ed6e58d5fd3d3dd8007b5c96e57f4f4f76001ed6e5994f4dd2f58006e57f4f4f72d80a6001ed6e57f4f4e91d59ed6e57f4f4f7340b97001b95fd3d40cbd0298007b5c56e57f4f4f76001ed6e57f4f4d02d98007b5b95fcf72583f6002006e57f4f4ed2f58007b5b9508f72f42867f1ed6e57f4acd02f5c007b5e06d17f3dcbd60020d7b5b94f4f72598007b5e56e53d3dcab6
  | 6, 0, 15 => 0x7b5b95fd474f4f72f5ded6e57f4f511434d07001ed6e57f4f4bd0418007b5b95fd3d3dc756001ed6e57f4f4f727d8007b5b95fd3d3409e67b5b95fd3d414d02f5c007b5b95fd3d1d45167b5b95fcd02f4751a1c007b5d84f4e52f42c6001ed6e5943dc960fd8007b5b95fd3d484866001ed6e57f3dc690fda007b5d16e57f4f4bd77b5d46e57f4f4bd1d5c007b57f4c0f72f41c6
  | 6, 1, 0 => 0x7b5b96257f4f4f7259c007b5b95fd3d2b4596841ed6e57f4f511341ded6e59c5fd3d2f4757001b95fd3d3b4bd00d8007b5b95fd3d388bd6001ed6e57f4f4d01418007b5b95fd3d444596001ed6e53d3dc960058007b5b960cf72583f6001ed71d7f4f4f724d8007b5b95fd7a340bd67b5b95fd3d3dcb91d5c007b5b94c0f72f42c6002106c17f4f4bd1658006c17f4f4f72f4006
  | 6, 1, 1 => 0x1ed7617f4f4e52598007b5b95fd5e340bd6001ed6e53d368bd0b18007b5b96557f4f4bd6001ed6e4f73283f0b1800821b95fd343c0bd60020c7b53d3dc960718007b5b95313d484f76001ed6e17f4f4f72f58007b57f490d02f41c6001ed6e57f4f4bd1618007b5b95fcf7348bd6001ed6e57f4f5162f58007b57f4f4da2f41c60020c7b5b94f4f7205800001ed6e57f558d05
  | 6, 1, 2 => 0x1e96e57f4f4f72f58007b5b96b524388bd6001ed6e57f4c0f72598007b5e56e4f72f43f6001b95fcf71d43f0298007b5b9490d02f42c6001ed6e57f340750fd8007b5b95fd3d3dcb66001ed6e57f538d02f58007b57f4f4f72841c6001ed5fd5d340bd0718007b5b95fd3d3dc7e6001ed6e57f4f5032f58007b5b96b5243dc756001ed6e53d3dcca2598007b57f4f4fb2f4156
  | 6, 1, 3 => 0x1b95fd3d444d00298007b5b95fd3d2f45d6001ed6e57f4f4f72dd8007b5b95fd3d400bd6001ed6e5a25fd302f58007b5b95ad3d3dcbd6001ed6e57f4f4f72798007b5b95fd03340bd67b5b95fd3d414f72f5c007b5b94f4f72842c6001f96e57f3dcb00fd8007b5b95fd3d22c496001ed6e57f4f4f72b18007b5b9574d02f42c6001ed6e54c3dcbd0fd8007b5cc5fcf729c3f6
  | 6, 1, 4 => 0x7b5b95fd3d43cd02f5c00801b95fd3d2f45c6001ed5fd3d394bd03d8007b5b95fd3d368966001ed6e57f4ccf72f58007b5cc6e54c4f4f76001ed79d6e4f4bd165800809b95fd3d3dcbd6001ed6e57f4f4bd09d8007b57f5a8d02f41c6001ed7619a5fd3d2f58007b5b95fd3d3dc506001ed6dd7f4f4f72f59ed6e57f4f4f72f44b7001ed6e57f4f4f82f58007b5b95fd3d3dcc46
  | 6, 1, 5 => 0x1ed6e57f4f4bd1698007b5b95fd24340966001ed6e57f4a0f72858006e57f40cbd0fc0a6001ed6e57f4f4bd0858007b5b95a8d02f42c6001ed6e57f55d3d3dd8007e9b95fd3d340bd6002006e57f3b4bd0fd8007b5b95fd242f4666001ed6e57f4f5172218006e57f4f4bd1640a6001ed5fd3d3c0bd0718007b5b94f4d42f42c6001f86e57f4f4f72c18006e57f4f52122c0a6
  | 6, 1, 6 => 0x1ed4f4bd1642c0719ed6e57f4f4f7290757001ed6e57f3dc750fd8007b5b95fd3d3dcc76001ed6e57f4f4f71a98007d9b95fd3d3dcbd6001ed7797f3dcbd07180080ded6e57f340bd6001ed6e57f574d02598007b5b94f4f02f42c67b5c26e57f4f4f7259ded6e5894f4f72f46977b5b95fd3d3dcbd1bdded6e57f4f4f72f44c7001ed725b95fcf70fd8007b5b95fd5d2f4666
  | 6, 1, 7 => 0x1ed6e57f5a8bd1998007b5d45fd3d2f41c6001ed6e57f4f4f70d18007b5b96893d2f4636001ed6e59c5fd272f58007b5b95fd3d444d06001ed79d6e4f4f72b59ed79db95fd3d3dcca7002106c17f4f4d02f58007b5b95fd4d4f4f76001ed6e57f388bd0fd9ed6e57f410f72f4757001ed779b93dcbd0b18007b5b95fd22340bd67e9ed6e57f4f4d02f5c007b5b95fd59340bd6
  | 6, 1, 8 => 0x1ed6e57f40cbd0e58007b5b95fd3d380bd6001ed6e57f4f4811658007b5b95fd533dc906001ef7b5b94f4f72598007b5b95fcd02f40267f9ed6e57f4f4d02f5c007b5b95fd6a340966002086e57f3dcbd1058007b5cc5fd3d3dc7d67b5b95fd3d340961d5c006e57f4f4f72b40a67b5b96197f4f4f72f5c007b5b95fd64340bd6001ed6e57f4f4d02b58006e57f4f5113dc0a6
  | 6, 1, 9 => 0x1ed6e53d3dcb90b18007b5b95fd2b444d06001ed5fd3d258590718007b5b95fcf72d83f6001fa6e57f4f4f72f58007b5b95fd032f43f6001ed5fd2b3dcbd0358007b5b95fd5d240596001ed6717f4f4bd0718006e57f4f4f72c0046001ed6e57f4f4bd1658007b5b95fd3d3c0966001ed6e57f4f52122d8007b5d46e53d2f42c6002087b57f340bd0718007b57f4f4f72e41c6
  | 6, 1, 10 => 0x831ed6e5894f4f72f5c007b5d85fd3d394756001b95fd3d3dcc00298007b5b95fd393dcbd6001ed6e53d258590b19ed6e57f4f4f7258227001ed6e57f4f4f71d18007b5b96713d2f42c6001ed6e58f4f4f72f58007b5de6e57f3dc966001ed6e524340bd2598007b5b95fd3d3c4bd6001ed6e57f4f4f52f58007b5b95313d368bd6002087b5b9340bd0b18007b5d86e57f4a0bd6
  | 6, 1, 11 => 0x1ed6e57f4f5113dd8007b5b96213d3dc756001ed6e57f50cbd1658007b5b95fd3d270596001ed6e5ad490bd1658007b5d46e57f4f49667b5b95fd283dcbd1d5c007b5b95fd564f4596002106c17f4f4f72f58007b5b95fd4c340bd6001ed6e55d530d02f58007b5b95fd303dc756001ed705b95fd3d3dd9ed6e57f4f4f72f4237001ed6e57f400bd0fd8007b5b96b13d3dc966
  | 6, 1, 12 => 0x1ed6e59c5fd3d2598007b57f4f4f72681c6001ed779b95fce82f5a087b5b95fd303dcbd7001b95fd3d340bd029800821ed6e57f340966001e75b93d3dcbd0298007b5e04acf72f42c67b5b95fd3d3dc961d5c00821ed6e57f2f4666821ed6e57f444d02f5c006e57f2f4590fc0a6001ed79d6e4f4d02f58007b5b95fd3d3dca56001ed6e57f4f4f72b58007e5c86e57f4f4f76
  | 6, 1, 13 => 0x1ed5fd3d3dca70458004f4f72f42c0700a6001b95d93d3dcbd0058007b5b96793d3dc966002097b5b95fcd02f58007b5b96613d340bd6001ed4f4d02f42c0718006e5a24f4dd2f40a6002085fd343dcbd0718007b5ce6e57f4f4bd6001ed6e57f490d01d58007b5b95fd3d3dcb56001b94f4f72f4990298006e57f4d0f72f4026001ed6e57d4f4f72f58007b5b95fd3d368756
  | 6, 1, 14 => 0x7b5e56e53d3dcd02f5e0c7b5e76e53d3dc967001ed7817f4acf72598007b5b95fd3d3e8bd67f1ed6e57f574d02f5c007b5d85fd3d2f4606001ed6e57f3dcbd109800821b94d0f72f42c6001ed6e57f444d00fd9ed755b95fd3d3dcbd7001ed6e57f340bd0e98006e57f4acd02f40a6001ed795de6e4f72f59fc7b5b95fd24340bd7001ed6e57f574d01d58007b5b95fd3d3dcc06
  | 6, 1, 15 => 0x1f06e57f3dcbd0f98007b5b94f4f72902c6001b95fd3d3dc810298007b5e75b93d3dcbd6001ed795d46e53d2f58007b5b95fcbd1643f6001ed6e57f4f4d02058007b57f4f4f730c1367b5b961d7f4f4f72f5c007b5b95fd2122c3f6001ed6e5845fd3d2f5800831764f4f72f41c6001ed6e57f4f4f72558006e57f4f4e92f40a6001ed6e57f4f4ca1658007b57f4f4f72901c6
  | 6, 2, 0 => 0x1ed6e57f58d3d2f58007b57f4f4d02581c6002105fd3d3dcbd0799ed6e57f4f5113404e7001b95fd5d3dc900299ed6e57f4f5063dcbd7001ed6e53d3dcc60b18007b5b95fd574c0f767b5e56e53d3dcbd1d5c006e57f4f4f72f40a6001ed6e57f574d02418007b57f4f4bd1981c6001ed6e57f5a8d01d58007b5b95fd533dc8d6001b95fd3d2f4510298007b5b95fd3d340bd6
  | 6, 2, 1 => 0x2086e57f4d0f72598007b5b95fd3d3dc736001ed779c96e57f3dd8007b5b95fcd02f4316001ed6e53d2f4660b18007b5b94f4f72f4996001ed6e57f4f4d72f58007bdb94f4f72f42b6001ed6e57f4f51722d9f96e57f4f4f72c0757001ed6e57f4f4f01d59ed6e54c4f4f72f4757001ed6e53d3dcc80b19ed7317f4f4f729c7570017f4f4f72581c0298007b5b95fd554f4f76
  | 6, 2, 2 => 0x1ed6e53d1d4590b18007b5d86cd7f4f4bd6001ed6e57f490e22f5800841b05fcf72f43f6001ed6e57a4f4f72598007b5b95fd2b340bd6001ed779b95fcf71d58007b5b96613d3dcbd6001ed4f4f72f42c0718007b5b95fd32340bd6001b94f4f72582c0298007b5b95fd66340bd6001ed6e57f4f4f72fd8007b5b94f4d02582c6001ed6e5a24f4dd2f58007b57f4f4751641c6
  | 6, 2, 3 => 0x20c6e5764f4f72598006e57f340bd0fc0a6001ed6e57f4f5022f58007b5b96853d3dc966001ed6e57f4f4e92f5a1080db95fd3d3dcbd7001b96b5243dcbd0299fc7b5d86e57f4f4bd7001ed6e53d490f72058007b5d4725b95fd3d6001ed6e5ad490d02f58006e57f5593d3dc0a6001ed6e57f3dcad0fd8007b5b95fd564f4d06001ed6e57f4f4d62f58007b5b95fd113dc3f6
  | 6, 2, 4 => 0x1ed6e57f340cb2f58007b5b95fd3d258666001ed6e5833dcbd0e98007b57f4a0f72f41c6001ed6e57f4f5053418007b5b95fd3d2f4516001ed6e57f340751a18007b5b95fd5d3dc846001ed4f5243dc960718007b5b94f4f72f41a6001ed6e57f4f4f72058007b5d46e57f4f47567b5b95fd3d444d0165c007b5b95fd413dcbd67b5c96e57f4f4f71d5e107b5d15fd3d340bd7
  | 6, 2, 5 => 0x1ed6e57f500d02f58007b57f4f4f72581c6001ed6e5944f4f7205800821ed6e57f340756001ed6e54e4f4f72598007b5b966d7f4f4bd6001ed6e57f5592b3418007b5b95fd5d3dc906001ed7817f3dcbd1118007b5b95fd474f4f767b5b95fd3d3dcbd135c007b5b96b4f72f4486001ed6e57f4f4f72f58007b5b95fd302f4596001ed6e55e4f4f72598007b5b95fd42340bd6
  | 6, 2, 6 => 0x1ed6e57f4f4f72e98007b5c05fd3d2f4556001ed6e57f4f4d32f58007b5b94f4f72582c6001ed731b25fd3d3dd8007b5944f4f72581c6001ed5fd3d3dc690718007b5b95fcf72f40e6001ed6e57f340bd1459ed6e5955fd3d340bd7001ed6e57f4ace92f58007b5b94a0f72f42c60020074db95fd3d2f59ed6e57f4f4e22f4757001ed6e59c5fd3d1d58007b5b95fd3d438d06
  | 6, 2, 7 => 0x1ed6e59d4f4f72f59ed6e57f4f4f72d87570020c7b5b94f4961658007b5b95fd433dcbd6001ed6e57f4f4f72719ed6e57f4f5032f4757001ed6e5ad490f72f58007b5e75b8f72f43f6001b95fd3d3dcca0298007b5b95fd53340bd6001ed6e57f5593d3dd8007b5b95fd3d340ca6001ed6e57f4f4f72898007b5b95fd3d364bd6001ed6e53d3dc690b18007b5b95fd3d3dcab6
  | 6, 2, 8 => 0x80ded6e57f4f4d02f5c007b5b95fd3d414f76001ed6e57f3dcbd0f58007b5b95fd563dcd06002007b5b95fd302f58007b5b95fd283dc966001ed6e53d3dcc90b18007b5b95fd3d284596001ed6e57f4f4f71dd9ed6e57f4f5113dc597001ed6e57f4f4f72c5a107b5d15fd3d3dcbd7001b95fcf72f43f0298007b5e05fd2b3dc756001ed7197f4f4f72598007b5b95fcd02f43f6
  | 6, 2, 9 => 0x17f4f4f71d41c0299ed6e57f4f4f72f4357001ed6e57f594f72f58007b5b95fd3d360bd6001ed6e57f4f5113698007b5b95fd3d438f76000007b5b95fd272f54007b57f4f4d01d41c67c9ed6e57f4f4f72f5c007b4f72f43f0b01c6001ed6e57f498d02f58007f1b95fd3d3b4bd6001ed6e57b4f4f72f58007b5b9688dd2f43f6002037b5b94f4f72598007b53d3dcca0b01c6
  | 6, 2, 10 => 0x831ed79db94f4f72d9c007b5b954d243dcbd6001ed6e53d374bd0819ed6e57f4f4f72e4767001ed6e53d340750b18007e57f4f4f72c01c6002086e57f4d0f71d58007b5b95fd24444d06001ed6e57f4f5152598007b54c4f4f72f41c6001ed6e5ab5fcd02f59fc7b5d16e57f4f4bd7001ed6e57f4f4f71d99ed6e5895fd3d340bd77b5b96557f4f4f72f5c007b5e54f4f72f41c6
  | 6, 2, 11 => 0x1ed6e57f2f4510fd8007b5b95fd3d3a8bd6001ed6e57f3dc810fd8007b5b95fd3d3dcca6001f96e53d3dcb00b18007b5cc4f4f729c2c6001ed6e5894f4f71a58007b5b95fd3d3dc6f6001ed6e57f4f52e2f58007b5b95fd5d444d06001ed6e57f408bd0fd8007b5b95fce92f43f682ded6e57f4f4d02f5c006e53d3dc750b00a6001ed6e57f548f72598007b5b95fd3d424d06
  | 6, 2, 12 => 0x1ed6e57f574d02c18007b5b95fd4a4f4f76001ed5fcf72583f0718007b5b95fd30340bd6002005fd3d3b4bd0718006e53d3dc960280860020c6e5764f4f71d58007b5ca6e57f4f4f76001ed779b95fcbd1658007b5b95fcd02f43c6001b95fd3d3dc970298007b5b94f4f7258286001d85fd3d394bd0298007b5b95fd3d3ccbd6001ed6e57f3dcbd0fda107b5b95fd24340bd7
  | 6, 2, 13 => 0x1ed6e4f72583f0b19ed6e5894f5243dcbd7001eb6e57f4f4f72f5800801b94f4ed2f42c6001ed7457f4acd02f58007b5b95fd6a444d06001ed6e57f4f4751999ed6e57f4f511340757001ed7257f4f4f70718006e57f340bd028076001ed7457f4f4ce2f5a087b5d16e57f340bd7001ee5fd3d3dcbd06d8007b5b95fd3d388a46001b95fd303dcbd0298007b5b95fd043dc756
  | 6, 2, 14 => 0x1ed5fd3d388bd0718007b5b95fd563dc3f67b5b95fd3d3dcbd179c007b5b95fd513dc9667b5b96257f4f4f72f5c007b5b95313d3dc9667f1ed6e57f4f4d0259c007b5b95fd3d2f4166001ed6e57f4f4fe2f58007b5b95fd3d384bd6001ed725b94f4f70b1a077b5b95fd3d3dcbd7001ed6edb94f4f72f58007b57f4f4f71d41c6001ed795b94f4f72598007b5cd5fd3d340bd6
  | 6, 2, 15 => 0x1b95fd24340bd029800001ed6e524340965001ed6e57f3dcb10fd800831ed6e53d3409667b5c25fd3d3dcbd1b1c00831b95d93d3dcb667b5b9651894f4f72f5c007b5b95fd3d3dcaf67fded6e57f4f4e92f5c007b5b95fd3d424f76001ed6e57f4f4b91658007b5b94f4f71d42c600210779b05fcf72f58006e57f4f4da2f40a6001ed6e53d3dc961a58007b5b95fd28374bd6
  | 6, 3, 0 => 0x1ed5fd3d3dcb60718007b5b95fcd02f4486001ed6e57f4c0f72f58007b57f4f5032f41c600210751b05fd3d2f58007b5b94f4f7258086002006e57f4f4ed2598006e57f4f4f72840a6001ed6e57f4f4f725d8006e57f574d02f40a6001ed7617f4f4e52f58007b5b95fd3d340a16001b96013d3dcbd021800831b94f4f72580a6001ed6e53d388bd0b18007b5b95fd3d3dca06
  | 6, 3, 1 => 0x7b5b95fd3d3dcad1d5c007b5b94f5032f42c6001ed7817f4acbd1658007b5d15fd2b3dcbd6001ed6e57f4f4f70518007b5b96893d374a167b5b95fd3d444f71d5c007b5b96213d3dcbd6002106c17f4f4f72e58007b5b95fd5d420f76001ed6e57f4f4f72f18007b5b9490f72f41f6001ed6e57f4a0f71d5a087b5d16e57f3dcbd77cdb95fd3d3dcbd1c1c007b5b95fcd02f4076
  | 6, 3, 2 => 0x1ed6e57f510bd1658007b5b95fd3d2f4546001ed6e57f4f4e22598007b5b95fd3a340bd6001b95fd6a340bd0298007b5b94f4fd2f4266001ed6e57f4f4661419ed739b95fd3d340bd7001ed6e57f4f4f72ed8007b5b95fd5f4f4bd6001ed7357f4f4f72f58007b5b94f4f72d82c6001ed6e57f4f4bd191800821ed6e57f444d06001ed6e57f4f51121d800815ed6e57f340bd6
  | 6, 3, 3 => 0x1ed6e57f574d02f58007b5de6e57f340bd6001ed6e57f4f5162598005fd3d2f4590700a6001ed6e57f588d02f5800831ed6e53d3dc966001ed6e57f490d02f58007b5b96d17f340bd6001ed6e57f3dcbd0ed8007b5b95fcf732c376001b95fd3d3c0bd0298007b5b95fd5d368906001ed5fd403dcbd05d8007b5b95fd3d368bd67b5b95fd3d3dcbd1c5c007b5b95fcf73283f6
  | 6, 3, 4 => 0x20c791b94f4f72f5a0c7b5e76e53d3dcad7001ed6e57f4f4f71ed8007b5b95fd3d40c966001b94f4bd1642c0299ed6e57f4f4f72f4727001ed6e57f4f4f72b98007b5b95fd6c340bd6001ed759b95fd3d2f58007b5b94f4f7258226001ed6e53d3dcbd0a59ed6e57f4f4d02f42277b5b95fd3d3dcbd1b9c00821b95fd342f4596001ed6e57f4f4f7285800779b95fcf72f40a6
  | 6, 3, 5 => 0x1ed6e57f520f71a19ed6e57f4f4f72f44a7001d46e57f4f4bd0298007b5b95fd3d290596001ed6e57f4e0d02f58007b5e5725b94f4f76001ed6e57f560f72f5800001ed6e54c340bd57b5de6e57f3dce82f5ded745b95fd3d3409677b5b95fd6e4f511341c007b5b95fd3d42cd06001ed6e599490d02f58007b57f3dc750fc1c682ded79db94f4f72f5c007b5b95fd3c3dcbd6
  | 6, 3, 6 => 0x1ed6e57f4f4fc2f5800821b95fcd02f40a6001b95fd3d3dcb90298007b5e76716e4f4bd6001ed6e57f4f4f726d8007b5b95fd3d340b96001ed795b94f4f71d58007b5b95fd6a340bd67b5ce6e57f4f4f72f5c007b57f4f5113401c67b5b95fd3d340bd1d5c00831b95d93d2f4596001ed6053d3dcbd0658007b5b93dc750fc2c6001ed6e57f4f4d42f58007b5b94f4f731c2c6
  | 6, 3, 7 => 0x1ed6e57f4c0e52f58007b5b95fd452f4516001ed6e57f4f50a3418007b57f40cbd0fc1c6001ed5fd3d2f4590718006e57f4f4961640a6001ed5fd3d4848b0718007b5b95fd3d2f4616001ed7617f394bd0fd8007b5b94f5113402c6001b96717f4f4bd0298007b5b95fd69340bd6001ed6e57f4f4f02f58006e57f4f4d12f40a6001ed6e54c4f4f71d58007b5d15fd3d394bd6
  | 6, 3, 8 => 0x1ed6e599490f72f5a0c7b5e76e53d340bd7001ed7817f4acd02f58007b5b95313d3dc906002006e57f4f4ed1d58007b5b940cbd0fc2c6001ed6e57f3dc900c98007d9b95fd3d3dc9667b5b95fd3d358bd1d5c007b5b94f4bd1642c6001ed6e57f4f5213698007b5b94f52122c2c67b5b95fd3d3dcbd089ded6e57f4acd02f4757001ed779b95fcf72f58007f1b95fd3d33cbd6
  | 6, 3, 9 => 0x7b5b95fd3d3dcbd1d5c007b5b95fcd02f4686001ed6e58a4f4f72598007b5b95fcda2f43f6001ed751b95fd3d2f58007b5b95fd5d484d06001ed6e57f4f5111998007b5b95fd3d3dc126001ed7317f5513d3dd8006e57f4f4f92f4066001ed6e57f4f4f71fd8007817f4acf72f40a67b5d16e57f4f4f7259ded6e57f5b93d444f777b5b95fd3d3a4bd1d5c007b5b95fd3d42cf76
  | 6, 3, 10 => 0x7b5b95fd3d444d02c1c007ddb95fd3d3dc9460017f4f4d02f41c0298007b5b96717f4f4bd6001ed6e57f4f4e21d5800785b95fd3d3dcbd6001ed6e5934f4f7259800841b04f4f72f42c6001ed6e57f4f4d12f58007b5b95fd282f45960020c7b5b93dc960fd800821ed6e57f340bd6001ed6e57f4f4f72e58007b57f4f4f72b41c6001ed6e53d490961658007b57f4f5113dc1c6
  | 6, 3, 11 => 0x1ed7817f4ace92f58006e53d340bd0b00a6001ed6e57f4f50719d8007b5b95fd3d428f76001ed6e57f4fcf72f58007b5d85fd30394bd6002086e57f4d0d02f58007b5b95fd032583f6001f96e57f4f4f71e98007b5b95fd49340bd6001ed6e53d3dcad0b18007b5b95fd3d258596001ed6e57f558d02f58007ddb95fd3d3dcb06001ed6e53d444f70b18007b5b95fcf72843f6
  | 6, 3, 12 => 0x1ed6e57f4f4d02918007b5bc4f4f72f42a67b5b95fd303dcbd165c007b5b95fd3d40c7567cded6e57f4f4d02f5c007b5b95fd3d3b0bd6001ed6e5a84f4f72f58007b5b95fd5d4b4f767b5b95fd564f4f71d5c007b5cc6e57f574d06001ed6e57f4f4f73098007b5b95fd3d49cbd6001ed6e5944f496165800829ed6e57f340bd6001ed6e53d498f72598007b5b95fd3d1a4596
  | 6, 3, 13 => 0x1b95fd3d2f4660298007b57f2f4590fc1c6001ed6e57f510f72f58007c5b95fd3d2f4576001ed6e57f3c0bd0fd800769b95fd3d3dcbd6002106c17f4f4f72598007b5bf6e57f4f4bd6002087b5b95fce92f58007b5b95fcf726c3f60020c6e5764f4d02f58007b5b95fcf72f4186001ed6e57f4b4d02f58006e57f4f4f72900a6831ed79db94f4f72f5c007b5e05fd2b3dcbd6
  | 6, 3, 14 => 0x1b95fd3d1d4590298007b5e05fd564acf76001ed6e4bd1643f0b18007b5b95fd3d3d8bd6001ed6e57f4f4d01399ed6e5b05fd3d444d070017f4f4f72f41c0298007b5b95fd3d38cbd6001ed5fd3d340bd0718007b56e4f4f72f40b6001b95fd3d340960298007b5b94f4ca1642c67b5b95fd464f4f72f5c007b5b95fd3d3dc9a67b5b95fd3d3dcca089c007b5b95fd3d3dcbe6
  | 6, 3, 15 => 0x7b5b94f4d02f42c6001ed6e53d3dcbd0318007b5b95fd61340bd6001ed795b94f4bd165800821b95fd343dcbd6
  | 7, 0, 0 => 0x1ed6e57f4f4f71d4707001ed6e5ab5fd3d3dcbd7001ed7817f4f4f72f41c7001ed5fd3d3dcbd0700a7001f37b5b95fd3d3dcbd77b5b95fd3d3dcbd22c758001ed6e5b05fd3d2f4597001ed6e57f4acf72f43f7001ed6e57f4f4f72f44177b5b95fd3d3dcbd29c758001ed6e5945fd3d2f4597000006e53d3dcbd0b00a6001ed6e57f4f5263dcbd7001b95fd3d3dce52f40a77b5b95fd3d3dcbd1d41c8001f97b5b95fd3d3dc757
  | 7, 0, 1 => 0x1ed6e57f5b93d3dcbd7001ed781b94f4f72f42c7001ed6e53d3dcbd0b00a7001ed6e57f4f4f72f43e7001ed6e57f5d93d3dc75700000831b95d93d3dcbd6001ed6e57f4f5073dc757821ed6e57f4f5213dcbd8002087b5b95fd343dcbd7001ed6e5a25fd283dcbd7001ed6e57f4f4f72f44f7001ed6e57f3dcbd1d43f7000007b5b95fd3d3dca46001ed6e57f4f4f7258887801ed6e57f4f4f72f4598001ed6e57f5a93d2f4597
  | 7, 0, 2 => 0x6e57f4f4f72580a6002106e5b05fd3d3dcbd7001ed701b95fd3d2f4597001ed6e57f4f4f72f43c7000007b5b95fd3d340966001fd7b5b95fd3d3dcbd7001ed731b95fd3d3dc757841ed6e57f4f5243dcbd8001ed6e57f3dccb2f43f7001ed6e57f4f51f3dcbd7000007b5b95fd3d2f4666001ed6e57f4f4f73b4757001ed6e57f4f511340bd7001ed6e53d3dcbd0b0257001ed6e5a25fd3d3dc967001ed6e5ad5fcf72f43f7
  | 7, 0, 3 => 0x7b5b94f4f72f42c6001ed6e57f5c93d3dcbd7001ed6e57f4f5363dcbd7001ed6e57f4f4f7394bd7001ed6e57f4f4d02f4b07000007b5b95fd3d1d4596831ed6e57f4f4f72f4598001ed6e57f4f5212f48b77b5b96257f4f4f72f4758001ed6e57f3dcbd2403f7001b95fd3d3dcbd0280770020c7b5b95d93d3dcbd7001ed5fd3d3dcdd2f41c7001ed6e57f5753d3dcb07001ed6e57f4f5303dcbd7000007b57f4f4f72f41c6
  | 7, 0, 4 => 0x1ed6e57f3dcbd0fc397001ed781b95fd3d3dc967001ed6e57f4f4f72580a7001ed6e57f4f5143dcbd7001ed6e57f4f4f730cbd7001ed6e57f4f4f72f48d7001ed761b95fd3d2f4597001ed6e57f4f4f72f41f7001ed6e57f4f4f72f4927001ed6e53d3dcdd2f42c7001f77b5b95fd3d3dcbd7001ed70db95fd3d3dcbd7001ed6e58e5fd3d3dcbd7001b95fd3d3dcbd2c00a7001ed5fd3d3dcbd070157001b96017f4f4f72f40a7
  | 7, 0, 5 => 0x1ed6e57f5b53d3dcbd7001ed6e57f5753d340bd7001ed79d7f5b93d3dcbd77b5b95fd3d3dcbd1d4598000007b5b95fd283dcbd6001b95fd3d490f72f40a7000007b5b94f5243dc966001ed5fd3d4d0f72f41c7001ed6e57f4f524340bd7001ed6e57f4f51a3dcbd7001ed6e57f4f4f7390bd7002087b5b95fd3d2f4597001ed6e5b25fd3d3dcbd7001ed79db95fd3d2f45977b5b95fd3d3dcd02f45987b5b95fd6e4f5343dcbd8
  | 7, 0, 6 => 0x1ed79db95b93d3dcbd7002117b5b95fd3d3dcbd7000007b5b95fd3d3dc696001ed6e57f4f4f72f46c7001ed6e5945fd3d340bd77b5b95fd6e4f4f72f42c8001ed6e57f4f4f72f4077001ed6e57f4f4f72f4487001ed6e57f5213d3dcbd7001ed6e57f4f4f73749677b5b95fd3d3dcbd258758000007b5b95fd3d3dc966001ed6e53d4d0f72f42c7001ed6e57f4f4f72f4ad7001b95fd5d4f4f72f40a7001ed6e57f4f5113dcbd7
  | 7, 0, 7 => 0x1ed5fd3d3dcbd0b01c7001ed6e5995fd3d340bd7001b96c17f4f4f72f40a7002007b5d86e57f4f4bd7002057b5b95fd3d3dcbd7001ed6e5a25fd3d374bd7001ed6e5b05fd3d340bd7001ed6e57f4f4f72f4b07001ed79db95fd3d3dcad7001ed6e5805fd3d3dcbd7001ed7617f4f4f7394bd7001ed6e57f4f4f72f4947001b96517f4f4f72f40a7002107b5b95fd3d3dc7577b5b95fd3d3dcbd1d4698000007b5b96513d3dc966
  | 7, 0, 8 => 0x1ed7b1b95fd3d3dcbd7001ed5fd3d3dcbd22c1c7001f97b5b95fd3d2f4597001ed6e57f4f5212f4597841ed79db95fd3d3dcbd8001ed6e57f5b8f72f43f7001ed5fd3d3dcbd29c1c7001ed6e5815fd3d3dcbd77b5c26e57f4f4f72f4758001ed6e57f4f53a3dcbd7001ed6e57f3dcbd0fc3e7001ed6e5a75fd3d3dcbd7001ed6e5905fd3d3dcbd7001b95fd6a4f4f72f40a7001ed6e57f5a93d340bd7001ed6e57f4f5083dcbd7
  | 7, 0, 9 => 0x1ed6e53d3dcbd22c2c7001ed6e5855fd3d3dcbd7001ed779b95fd3d3dcbd7001ed6e57f5153d3dcbd7001ed6e58b5fd3d3dcbd7001ee7b5b95fd3d3dcbd7000007b57f3dcbd0fc1c6801ed6e57f4f4f72f4758001ed6e57f5893d3dcbd7001ed6e53d3dcbd29c2c7001ed6e57f4f5243dcbd7001ed6e57f3dcbd0fc3c7001ed6e5b45fd3d3dcbd7001ed6e57f4f5343dc967001ed791b95fd3d3dcbd7001ed6e53d3dcbd0b01c7
  | 7, 0, 10 => 0x1ed6e5945fd3d3dcbd7001ed6e57f5a13d3dcbd7000007b5e56e53d3dcbd6000006e57f4f4f71d40a6001ed6e57f490f7340bd7001ed6e57f5d93d2f4597000007b5b95fd3d340756000007b5b93dcbd0fc2c6001ed6e57f3dce52f43f7001ed6e57f5b13d3dcbd7001ed6e57f4f5123dcbd7001ed6e57f4f4f72f4897001ed6e57f5753d3dcbd7000007b5b94f4f73282c6001ed6e5a25fd3d3dc757001ed6e57f4f4f7368bd7
  | 7, 0, 11 => 0x1ed79db95fd3d340bd7001ed6e5995fd3d3dcbd7001ed6e57f4f4f72f4677001ed6e57f4f4f72582c7001ed731b95fd3d2f4597001d86e57f4f4f72f40a7001ed6e5b05fd3d3dcbd7001ed6e57f4f5383dcbd7001ed761b95fd3d340bd7000007e5b95fd3d3dcb06001ed6e57f4f4ed2f4597000007b5b95313d3dcbd6000007b5cc5fd3d3dca76001ed6e57f574f7340bd7001fc7b5b95fd3d340bd7001ed6e57f4f4f737cbd7
  | 7, 0, 12 => 0x1f97b5b95fd3d3dcb07001ed6e57f5a53d3dcbd7001ed6e5ad5fd243dcbd7001ed6e57f4f4f72588b7001ed781b95fd3d3dc757002086e57f4f4f72f40a7001ed6e57f4f4f71d40a7001ed6e57f4f5133dcbd7002087b5b95fd3d340bd7001ed6e57f4f4f729c967001ed6e57f5a93d3dcbd7001e76e57f4f4f72f40a7001ed6e57f4f4f739cbd7001ed6e57f4f4f72581c7001ed6e5835fd3d3dcbd7831ed6e57f4f4f72f4758
  | 7, 0, 13 => 0x1ed6e53d3dcbd0b0287001ed6e57f3dcbd2c03f7001ed6e57f4f4f72f4817001ed6e57f4f4f73c0bd7002137b5b95fd3d3dcbd7001ed701b95fd3d3dcbd77b5b95fd3d4acf72f4758001ed5fd3d3dcbd0701b7000007b5c96e57f4f4f76001ed6e57f4f4f7370bd7001ed6e57f4f4d02f4877001ed6e57f5a8f7340bd7000007b5b95fcf72583f67b5b95fd3d3dcd02f475800000801b95fd3d3b4bd6001ed6e59f5fd3d3dcbd7
  | 7, 0, 14 => 0x1ed6e53d3dcbd1642c7001ed6e57f5753d484f77001ed761b95fd3d3dcbd7000007b5b95fd3d388bd6001fc7b5b95fd3d3dcbd7001ed5fd3d3dcbd2581c7002007b5b95fd3d3b4bd7001ed7817f4f52b3dcbd7001ed6e57f4f4f7374757001ed6e57f574f72f4907001ed6e57f5c53d3dcbd7001ed6e57f4f4f72f4497001f17b5b95fd3d2f4597000007b5b95fd3d3dc756001f57b5b95fd3d3dcbd7001ed5fd3d3dcbd1641c7
  | 7, 0, 15 => 0x2107b5b95fd3d2f4597001ed6e57f4f4f72f4007001f96e57f4f4f72f40a7002087b5b95fd3d3dcbd7001ed6e57f490f72f43f7001b95fd3d484f72f40a7001f97b5b95fd3d340bd7001ed6e57f4f4f7258937001ed6e57f4f521340bd7001ed6e53d3dcbd2582c7001ed6e57f5d13d3dcbd7001ed6e57f4f4f73d0bd7001ed79db95fd3d3dcbd7001ed6e57f4f4fb3dcbd7001ed6e57f4f4f72f46877b5b96b57f4f4f72f4758
  | 7, 1, 0 => 0x1ed6e57f4f4f72f4137002086e57f4f5343dcbd7001ed6e57f4f5343dc757000007b5b95fd3d3dcb66001ed77db95fd3d3dcbd7001ed6e5915fd3d3dcbd7000007b5b95fd3d40cbd6001ed6e57f5253d3dcbd7001ed6e5a35fd3d3dcbd7001ed6e57f5593d3dcbd7001ed6e57f4f4f72f42b7001ed6e57f4f4f72f41e7001ed6e57f574f72f43f77b5b95fd3d3dcbd2407580020d7b5b95fd3d3dcbd7001ed751b95fd3d3dcbd7
  | 7, 1, 1 => 0x7b5b95fd3d3dcbd1d43f8001ed6e5835fcf72f43f7001b95fd3d3dced2f40a7001ed6e57f4f4ed340bd7001ed6e5b05fcf72f43f7001ed731b95fd5d4f4f77001ed6e57f4f4f7258597002007b57f4f4f72f41c7001b95fd764f4f72f40a7001ed6e5945fcf72f43f7001ed6e59c5fd3d3dcbd7001ed6e57f5d93d340bd70020a7b5b95fd3d3dcbd7001ed745b95fd3d340bd7002087b5b95fcf7340bd7001ed6e57f4f4f72f4877
  | 7, 1, 2 => 0x1ed6e57f4f4f71d41c7001ed6e57f4f5213dcbd7000006e57f4f4bd1640a6001ed6e57f4f4f72f48f7001ed6e57f4f4f71d42c7001b95fd3d3dcbd028067001ed72db95fd3d3dcbd7001ed6e5a25fd3d2f4597001cc6e57f4f4f72f40a7002007b5b94f4f72f42c7001ed6e5925fd3d3dcbd7001ed6e57f4f52d3dcbd7001ed6e57f4f4f72f4017001ed731b95fd3d340bd7001ed6e57f5a8f72f43f7001ed6e5a05fd3d3dcbd7
  | 7, 1, 3 => 0x7b5b95fcf71d43f6001ed6e57f4f4f72f4707001ed6e57f4f4d02f46677cded6e57f4f4f72f47587b5e76e57f4f4f72f42c8001ed799b95fd3d3dcbd7001ed6e57f4f4f7328bd7001ed6e57f4f4f722c7577b5b95fd6e4f4f7340bd8001ed6e57f4f4bd1645770020c7b57f4f4f72f41c7001ed6e57f4f4f73acbd7001ed6e57f4f4f72f4177001ed6e57f4f4f729c757001ed6e53d3dcbd0b02a7001f97b5b95fd3d3dcbd7
  | 7, 1, 4 => 0x1ed6e57f4f4f72f4267001ed6e5ad5fd3d3dca477b5b95fd6e4f4f72f4758001ed761b95fd3d394bd7001ed761b95fcf72f43f7001ed6e57f4f4f73c8bd7002147b5b95fd3d3dcbd7001ed6e57f5d93d3dcbd7002007b5b95fd3d3dc967001ed781b95fd3d2f4597001ed5fd3d3dcd02f41c7001ed6e57f4f5073dcbd7001ed745b95fd3d3dcbd7001ed6e57f4f4bd1640a7001ed6e57f5853d3dcbd70020c7b5b94f4f72f42c7
  | 7, 1, 5 => 0x1ed6e53d4acf72f42c7001ed6e57f5753d368bd7001ed5fd3d3dcbd1d41c7002087b5b95fcf72f43f7001ed6e57f4f4f72f4067001ed6e57f5513d3dcbd7001ed6e59c5fd6e4f4bd7001ed731b95fd3d3dcbd7001ed721b95fd3d3dcbd7001f07b5b95fd3d3dcbd7001ed71db95fd3d3dcbd7001ed6e53d3dcd02f42c7001ed79db95fcf72f43f7001ed6e57f4f4f73b4bd7000007b5b95fd3d444d06001ed5fd3d4acf72f41c7
  | 7, 1, 6 => 0x20c7b5b95fd3d3dc967001ed711b95fd3d3dcbd7001ed6e53d3dcbd1d42c7002106e57f4f4f72f40a77b5b95fd3d3dce52f4758001ed6e57f4f4dd2f4597001ed6b57f4f4f72f41c7000007b5b95fd032f43f6001ed7a1b95fd3d3dcbd7002107b5b95fd3d340bd7001ed6e57f4f4bd164537000007b5b95fd3d2f4596001ed6e57f4f5283dcbd7000007b5b95fd3d4848b6001ed6e5895fd3d3dc757001ed6f1b94f4f72f42c7
  | 7, 1, 7 => 0x1ed6e57f4f4f71d4597001ed6e53d3dcbd2402c7001b95fd3d3e4f72f40a7001ed6e57f4f52b3dc96700000841b05fd3d3dcbd6001f17b5b95fd3d3dcbd7001ed6e57f4f4f7340967001ed6e57f4f4f72f4637001ed6e5424f4f72f42c7001ed5fd3d3dcbd2401c7001ed6e57f4f4f72f4667001ed5fd404f4f72f41c7001ed6e5ad4f4f72f42c7001ed76db95fd3d3dcbd7001ed6e57f4f4f72f4377001ed6e57f4f4d0334bd7
  | 7, 1, 8 => 0x1ed6e53d3f4f72f42c77b5b95fd484f4f72f47587b5d86e57f4f4f72f4598001f97b5b95fcf72f43f7001fe7b5b95fd3d3dcbd7001ef7b5b95fd3d3dcbd7001ed6e57f4f4f7258757001ed6e57f484f72f43f7001ed6e57f4f4f72f48a7000007b5b95fd3d3dcad6001b96897f4f4f72f40a77b5b95fd3d3dcd02f4b08001ed761b95fd303dcbd7001ed6e57f4f5342f4597000007b5b95fd3d444f76001ed6e5a25fd3d340bd7
  | 7, 1, 9 => 0x1ed6e57f4f4f72f4327002017b5b95fd3d3dcbd70020c7b5b94f4f72f4967001f97b5cc6e57f4f4f77001ed6e57f4f4f736cbd7001ed6e53d3dcbd0fc2c7001ed6e57f4f5173dcbd7001ed6e57f4f4f7334bd77b5b95fd3d3dcbd2c0758002107b5b95fd3d3dcbd7002107b5b05fd3d3dcbd7001ed6e5ad5fd3d3dc967001ed6e57f4f4f71d46977b5b95fd3d3dcbd1d46c8001ed5fd3d3dcbd0fc1c7000006e57f4f4d02f40a6
  | 7, 1, 10 => 0x1ed6e57f4f4f72f4887001ed6e57f3dced2f43f7001ed6e57f4f4f72f4a67001ed6e57f4f4bd1641c7001e06e57f4f4f72f40a7001ed6e57f4f4f72f45c7001ed6e57f4f4f72f4a17001ed6e57f4f4f7258907001ed6e5ac5fd3d3dcbd7001ed781b95fd3d340bd7001ed6e57f4f4d02f40a7001ed6e57f4f4bd1642c7001ed6e57f5813d3dcbd7001ed709b95fd3d3dc757001f87b5b95fd3d3dcbd7001ed6e57f5d8f72f43f7
  | 7, 1, 11 => 0x7b5b96c17f4f4f7340bd8000007b5b95fcbd1643f67b5b95fd5d4f4f72f4758001ed6e5a25fd3d3dcbd7001ed6e57f4f4f72f48e7001ed6e57f4f4f93dcbd7001ed6e57f4f4bd22c597002007b5b95fd3d3dc7577b5b95fd3d490f72f4758001ed779b96c17f3dcbd7001ed731b95fcf72f43f77b5b96517f4f4f72f4228001ed6e57f4f4f72f4197001f07b5b95fcf72f43f7001ed6e57f4f4bd29c597001ed6e57f5713d3dcbd7
  | 7, 1, 12 => 0x7b5b96517f4f4f72f4758001ed78db95fd3d3dcbd7001ed6e57f4f4f72f4447001b95fd3d3dcdd2f40a7001ed6f9b95fd3d3dcbd7001ed6e5aa5fd3d3dcbd7001ed751b96c17f4f4bd7001ed6e57f4f4dd340bd7000006e57f4f4f72f40a6001ed6e57f3dcbd0fc377001ed6e57f4f4f72583f7000007b5b95fd3d340bd6001ed6e57f4f51c3dcbd7001ed6e57f54d3d3dc967000007b5e75b93d3dcbd6001ed5fd6e4f4f72f41c7
  | 7, 1, 13 => 0x1ed5fd3d3dce52f41c7001ed6e59e5fd3d3dcbd77b5b95fd6a4f4f72f4758000007b5b96893d374bd6001ed6e57f4f4d033cbd70020c7b5b95fd3d3dc7577b5b95fd3d3dcbd1d4678001ed781b95fd3d3a4bd7001b95fd3d3dcbd0280577b5b96c17f4f4f72f4758001ed6e57f4f4f72f4577001ed6e57f4f4f72f48677b5b95fd3d484f72f4598001ed6e56e4f4f72f42c7822007b5b95fd3d3dcbd8001ba6e57f4f4f72f40a7
  | 7, 1, 14 => 0x7b5b95fd3d3a4bd6001ed6e57f4f534340bd7001ed6e57f4f4f72c0a77001ed6e57f4f4f7340757831ed79db95fd3d3dcbd8001ed6e53d3dce52f42c7002087b5b95fd3d3c0bd7001ed5fd3d3dcc32f41c7001ed6e57f4f5233dcbd7001ed6e57f4f4f72f4257001ed781b95fd3d3dcbd7001ed6e57f4f4f72f42e7001ed6e57f4f4f72f40a7000007b5b95fd2b340bd6000007b53d3dcbd0b01c6001ed6e57f4f4f72f4047
  | 7, 1, 15 => 0x1ed6e57f4f4f7374bd7000007b5b95fd5d3dc9060020c7b5b95fd3d3dcb67001ed6e57f4f4f72f4537000007b5b95fd3d3dcbd6001ed781b95fd2b3dcbd7000007b5b95fd3d2f4516002107b5b95fcf72f43f7001ed6e57f4f4cc2f4597000007b5b95fd3d3dc816001ed6e57f5b93d3dc9677f1ed6e57f4f4f7340bd8001ed6e57f4f52b3dc757001ed6e57f4f52a3dcbd7832087b5b95fd3d3dcbd8001b95fd3d4d0f72f40a7
  | 7, 2, 0 => 0x2006e57f4f4f73b4bd7001ed6e57f4f4d02f42c77b5b95fd3d3dcbd1d4688001ed6e57f4f4bd258597001ed6e57f4f4f72f4157001ed6e5ad5fd3d3dc7577b5d86e57f4f4f72f4758001ed6e57f4f4f72f4057001ed6e5af5fd3d3dcbd7001ed6e5b65fd3d3dcbd7000007b57f4f4f72581c6001ed6e9b95fd3d3dcbd7821ed6e57f4f4f7340bd8001ed6e57f4f4f72f4b97001ed6e57f4f4f72f4307001ed749b95fd3d3dcbd7
  | 7, 2, 1 => 0x1ed6e57f4f4f72588d7001ed6e57f4f4d02f4a77001b95fd3d3dcbd0700a7821ed6e57f4f4f72f4758001ed6e57f5e93d3dcbd7001f77b5b95fd3d3dc967001ed6e57f4f4d02f41c7001ed6e5ad5fd3d388bd7001ed5fd3d3dcbd2c01c7001ed6e57f5e53d3dcbd7001b95fd3d3dcbd0b00a7000007b5b94f4f72582c6001ed6e5a95fd3d3dcbd7001ed6e57f4f4f733cbd7001ed6e57f4f4f73949677b5e76e57f4f4f72f4758
  | 7, 2, 2 => 0x6e57f3dcbd0fc0a60020c6e57f5d93d3dcbd7000007b5b95fcd02f43f6001ed6e5a15fd3d3dcbd7001ed6e57f4f5343dcbd7000007b5b96b5243dcbd6001ed6057f4f4f72f41c7001b95fd3d3dcbd22c0a7001ed7a9b95fd3d3dcbd7001ed6e53d3dcbd2c02c7000007b5b95fd564f4f76001ed6e57f4f4d02f48b7001ed6e5a25fcf72f43f7001ed789b95fd3d3dcbd7001ed6e57f4f4f7240757001b95fd3d3dcbd29c0a7
  | 7, 2, 3 => 0x1ed781b95fcf72f43f7001ed6e57f3dcbd0fc0a7001ed6e53d490f72f42c7001ed6e57f4f4f73bcbd7001ed6e57f4f4f71d43f7002007b5b95fd3d2f4597001ed6e57f5393d3dcbd7001ed5fd5d4f4f72f41c7001ed6e57f5793d3dcbd7001ee7b57f4f4f72f41c7001ed6e57f4f4f72f4207001ed775b95fd3d3dcbd7001ed6e59a5fd3d3dcbd7001ed5fd3d490f72f41c7001ed6e57f4f4f7388bd7001ed6f9b95fcf72f43f7
  | 7, 2, 4 => 0x1ed6e5944f4f72f42c7001ed5fd6a4f4f72f41c77b5b95fd764f4f7340bd8001ed6e57f4f4f72f4a77001ed6e5ae5fd3d3dcbd77e5ed6e57f4f4f72f4758001ed6e57f4f4f72f4117001ed6e57f4f4f72f41c7001ed6c17f4f4f72f41c77b5b95fd3d484f72f4758001ed6e57f4f4f72c0967001ed6e57f4f5033dcbd7001ed6e57f4f4f72f42c7001ed6517f4f4f72f41c7001ed6e57f4f4f7258947001ed6e55d4f4f72f42c7
  | 7, 2, 5 => 0x1ed6e57f5b93d3dc7577b5b95fd764f4f72f47587b5b95fd3d41cf72f4758001ed6e57f4f5243dc967001ed6e57f3dcdd2f43f7001ed6e56a4f4f72f42c7001ed6e57f4f5032f43f7001ed6e57f4f4f72f4a47000007b5b95fcf72f43f6001ed6e58c5fd3d3dcbd77b5b95fd3d3dcbd1d47080020c7b5b95fd3d2f4597001f37b5b95fd3d3dc757001ed6e5b04f4f72f42c7000007b5b95fd3d3dcca6001ed6e57f4f4f72f48b7
  | 7, 2, 6 => 0x1ed6e57f4f4bd1d4597001ed6e57f4f5203dcbd7001ed6e5895fd3d3dcbd7001ed6e5945fd3d3dc967001ed6e57f4f5223dcbd7001b95fd3d3dcbd2580a7001ed6e57f5653d3dcbd7000007b57f4f4f71d41c6001ed6e57f4f52b2f4597001ed6e57f4f4d02f49677b5cc6e57f4f4f72f47587b5b95fd3d3dced2f4758001b95fd3d3dcbd1640a7001ed6e57f4f4d02f4597002037b5b95fd3d3dcbd7001ed6e57f5753d3dc967
  | 7, 2, 7 => 0x1ed6e57f4f4f72f40b7001ed6e5ad5fd3d2f4597001ed6e57f4f4f72f4027001ed6e57f4f4f72f4a97001ed6e5a25fd3d3dca17001ed79d7f4f4f72f41c7001ed6e57f5a93d3dc967001ed5fd3d3ecf72f41c7001ed6e57f4f4f72f49370020b7b5b95fd3d3dcbd7001ed6e57f4d0f72f43f7001ed6e57f5913d3dcbd7000007b5b94f4f71d42c6001ed6e57f4f4f7394757001ed7617f4f4f72f41c7001ed6e5b05fd3d3dc967
  | 7, 2, 8 => 0x2007b5b95fd3d340bd7001ed6e57f4f4bd240597001ed5fd3d3dcbd070137000007b5b95fd303dcbd6002087b5b94f4f72f42c7001ed75db95fd3d3dcbd7001ed6e57f4f4f72f41b7001b95fd3d3dcbd028087001ed6e57f4f4f7330bd7001ed6e57f4f4f72f4287001ed79db94f4f72f42c7000007b5d85fd3d394bd6001ed6e57f4f5113dcd07002087b57f4f4f72f41c7001ed761b94f4f72f42c7001ed74db95fd3d3dcbd7
  | 7, 2, 9 => 0x1ed6e57f4f4f72f4967001ed795b95fd3d3dcbd7001ed6e57f40cf72f43f7001ed6e57f3dcbd0fc2c7841ed6e57f4f4f7340bd8001ed6e57f4f4f7258817001ed6e53d3dcbd0b02b7001b95fd3d3dcc12f40a70020e7b5b95fd3d3dcbd7001ed6e57f4f4f72f4597001ed6e57f4f5213dc8b7002006e57f4f4f72f40a7001ed6e57f4f4bd164517001ed6e57f4f4bd164557001ed6e53d490f72f4967001ed6e57f4f4f73282c7
  | 7, 2, 10 => 0x1ed6e57f4f4f72c0757841ed6e57f4f4f72f4758001b95fd3d3dcbd028097001ed6e5944f4f72f4967001ed6e57f4f4f72f4697000007b5b95fd3d368bd6001ed6e57f3dcbd22c3f7001ed6e57f4f4f71d46c7001ed761b95fd3d3dc967001ed6e57f5313d3dcbd7001ed6e57f5e13d3dcbd7001ed6e57f3dcbd29c3f7001ed6e57f5213d3dc757001ed6e55d5313d3dcbd7001f47b5b95fd3d3dcbd7001ed6e57f3dcbd0fc1c7
  | 7, 2, 11 => 0x1ed709b95fd3d3dcbd7001f97b57f4f4f72f41c7001ed731b95fd3d3dca77002087b5b95fd3d3dc967001ed5fd3d484f72f41c70020c6e57f4f4f72f40a7001ed761b96897f4f4bd700000831ed6e53d3dc966001ed6e57f4f4f72f4607000007b5b95fd24340bd60020c7b5b95fd3d340bd7001ed795b96c13d3dcbd7001ed79db95fd3d3dc967002107b5b95fd3d3dcb97001ed6e57f4f4bd1643f7801ed781b95fd3d3dcbd8
  | 7, 2, 12 => 0x7b5b96897f4f4f72f4758001ed6e57f4f4f72f40f7001ed6e57f4f52b340bd7001ed6e57f4f4f7304bd7002097b5b95fd3d3dcbd7002007b5b95fd3d3dcbd7001b95fd3d3dcd02f40a7001ed6e57f4f5243dc757001f97b5b94f4f72f42c7001ed6e57f56d3d3dcbd7001ed6e53d484f72f42c7001ed6e57f4f4f72f4087000007b5b95fd3d3dca16000007b5b95fd5d340bd6001ed5fd3d3dcbd070177001ed6e57f4f51e3dcbd7
  | 7, 2, 13 => 0x1ed6e5764f4f72f42c7001b95fd3d3dcbd1d40a7001ed6e57f4f4f72f42a7001ed725b96c17f4f4f77001ed5fd3d3dced2f41c7001ed6e57f4f4f72f4b37000007b5b95fd6a340bd6001ed6e57f4f4d02f4757001ed6e57f4f4d0338bd77b5e7791b95fd3d3dcbd8001ed6e57f4f4bd1644f7001ed6e57f4f4f72f43a7001b95fd3d4acf72f40a7001ed6e53d3dcca2f42c7001ed5fd764f4f72f41c7001ed6e57f5753d3dc757
  | 7, 2, 14 => 0x1b96b57f4f4f72f40a7001ed6e57f4f4f71d4677001ed6e53d3dced2f42c7001ed6e57f4f4f72f47d7001ed6e57f4f4f72f4037001ed6e5b35fd3d3dcbd7001ed6e5b05fd3d3dc757001ed6e5ad5fd3d340bd7001f96e57f4f4f72f4b07001ed6e53d3dcbd0b0267000007b5b95fd3d3c0bd6001ed7317f4f4f72f4a77001ed6e57f4f4f72f4097001ed6e5945fd3d3dc757001ed7317f4f4f72f41c7001ed6e57f5b93d2f4597
  | 7, 2, 15 => 0x1b95fd3e4f4f72f40a7001ed6e57f4f4f72f42277b5e06e57f4f4f72f47587b5b95fd3d3dcbd1d40a8831ed6e5b65fd3d3dcbd8000007b5de6e57f3dcbd6001ed6e57f5753d3dc907001f97b5b95fd3d3dc967001ed6e57f5a93d3dc757001ed6e57f4f4f72f47a7001ed731b94f4f72f42c7001ed6e57f4f5183dcbd70020c7b5b95fd3d3dcbd7000007b57f4f4bd1641c6001ed6e57f4f5213dc967001ed6e57f5f13d3dcbd7
  | 7, 3, 0 => 0x7b5d46e57f4f4bd6001ed6e57f59d3d3dcbd7001ed6f1b95fd3d3dcbd7001ed725b95fd3d3dcbd7001ed6e57f4f52b3dcbd7001ed6e57f5d93d3dc967001ed6e57f4f5323dcbd7001ed6e57f5993d3dcbd7001ed6e57f3dcbd2583f7001ed6e57f4f4f7340bd7001ed6e57f4f4f72f4317001b95fd3d3dcbd2400a7001ed6e57f4f4d02f4907000007b5b94f4bd1642c6001ed6e57f4f4e52f4597001ed6e57f3dcbd1643f7
  | 7, 3, 1 => 0x7b5b96717f4f4bd6001b95fd3d3dcbd0fc0a7001ed6e57f4f5373dcbd7001ed6e57f4acf7340bd7841ed6e57f5b93d3dcbd87b5b95fd3d3dcdd2f475800000821ed6e57f340bd6000007b5b95fd3d3dcb96001ed6e57f4f4d02f43f7001ed731b95fd3d3dc967001ed71db95fd3d3dc967001ed6e5ad4f5243dcbd7001ed6e57f4f4f72f4757001ed6e5a24f4f7374bd7001ed6e57f4f4f7338bd7001ed6e57f4f4f73b4967
  | 7, 3, 2 => 0x2007b5b95fcf72f43f7001ed6e57f4f4f72f4847002087b5b95fd3d3dc757001ed6e57f5593d4acf77001ed6e57f4f4f73a4bd7001ef7b5b94f4f72f42c7002107b57f4f4f72f41c7001ed6e57f5093d3dcbd7001ed6e57f4f4f732cbd7001ed79db95fd3d3dc757821ed6e57f4f4f73c0bd8001ed771b95fd3d3dcbd7001ed6e57f4f4f71d4687000007b5b95fd3d258596001ed6e5ad5fd3d3dcbd7001ed761b95fd3d3dc757
  | 7, 3, 3 => 0x20c7b5e76e53d3dcbd7000007b5e05fd2b3dcbd67b5b95fd3d4d0f72f4758001ed6e57f4f4f72f4b67821ed761b95fd3d3dcbd8001ed6e57f4f4f72f4517001ed6e57f4f4f72f4557001ed6e57f3dcbd0fc3a7002107b5b94f4f72f42c7002087b5e06e57f3dcbd7001ed6e57f4f4f72f49070020f7b5b95fd3d3dcbd7001ed6e57f4f4bd2c0597001ed6e57f4f93d3dcbd7001ed6e57f5013d3dcbd7001ed6e57f4f4f72f4aa7
  | 7, 3, 4 => 0x1ed6e5935fd3d3dcbd7001ed6e57f4f4f72f43f70020c7b5b95fcf72f43f7001ed6e5a45fd3d3dcbd7001ed6e57f4f5242f4597001ed6897f4f4f72f41c7001ed6e57f54d3d3dcbd7001b95fd6e4f4f72f40a7001ed6e57f4f4f72f4b47001ed6e57f5b93d340bd7001ed6e57f4f4f72f4397002127b5b95fd3d3dcbd7001ed6e58a5fd3d3dcbd7001ed6e57f5693d3dcbd7001ed5fd3d3dcbd070197001ed6e57f4f4fd3dcbd7
  | 7, 3, 5 => 0x7b5b94f4d02f42c6001ed6e57f4f5173dc967001ed6e57f4f4e5340bd7001ed6e57f3dcd02f43f7001ed6e57f4f5213dc75700000821b95fd343dcbd67b5b95fd3d3dcbd1d42c8002107b5b95fd3d3dc967001ed6e5a24f4f72f42c7000005fd3d3dcbd0700a6001ed6e57f5753d2f4597000007b57f4f4d02f41c6001ed6e57f4f4f72f40d7001ed6e5855fd3d2f4597001ed6e57f5153d2f4597
  | 8, 0, 0 => 0x7b5b95fd3d484f72f5e087b5b95fd3d3dcbd77b5e76e57f4f4f72f5ded761b95fd3d3dcbd7001ed6e57f4f4f71d59ed6e57f5a93d3dcbd77b5b96c17f4f4f72f5ded6e5945fd3d3dcbd77b5b95fd5d4f4f72f5ded6e57f4f5243dcbd77b5b95fd3d3dcbd2c1c007b5b95fd3d3dc966001ed6e53d3dcbd0b19ed6e57f4f4f7394bd7001ed5fd3d3dcbd0719ed6e57f5b93d3dcbd7
  | 8, 0, 1 => 0x7b5b95fd3d3dcbd071ded6e57f4f4f72f42c77b5b95fd3d4d0f72f5ded6e57f4f4f7374bd7001ed6e57f4f4f72f59ed781b95fd3d3dcbd77b5b95fd3d3dcbd029c006e57f4f4f72f40a6001ed6e57f4f4d02f59ed6e5a25fd3d3dcbd7841ed6e57f4f4f72f5c007b5b95fd3d2f45967b5cc6e57f4f4f72f5ded6e57f4f4f73b4bd77b5b95fd764f4f72f5df97b5b95fd3d3dcbd7
  | 8, 0, 2 => 0x1ed6e57f4f4f72f43f77b5b95fd3d3dcbd241ded6e5ad5fd3d3dcbd77b5b95fd3d3dcbd1d5ded6e57f4f52b3dcbd77b5b95fd3d3dcd02f5e0c7b5b95fd3d3dcbd7801ed6e57f4f4f72f5ded6e57f4f4f72f49677b5b95fd3d3dcbd165c007b5b95fcf72f43f67b5b95fd3d3dcbd22dded6e57f4f4f72f4a77
  | 9, 0, 0 => 0x7b5b95fd3d3dcbd6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f807c0fc00001c01f00f3f0000001c7373be000001f8e323107000000ff83fc30000001f81fe0fc00000001fff800fc0000000001ffff
  | 0, 1 => 0xe3f83800007c3007c1fff81fe0fc01f07f8000003f0003ffe07ffe003f00fff80000000fc00001fffffffff000007ffff8000000001f8001ffc0
  | 0, 2 => 0xe0f80000007c0fc701f1c01f00f3f1c07c0000003cfc039cc071cdcef800e730000073be3fc633f8e323107ff18c800000c41f8fe0e3fe0ff0c0
  | 0, 3 => 0x7f8007f80003ffffffffffffffffffffffff80003ffffe00001fffffffff8000000003fc001f8001ffc0ff000000007ff0383e0007e01f03f
  | 0, 4 => 0x1c07c0007c03cfc001f0001f0003f00e7301c73000e3fc63200e3231070018cfe38c8c41c0063200e320007e3f8381f83fc30003e0e07e0e0000
  | 0, 5 => 0xff00001ffffff0003ffffffffffff00ffffe0007ff0003ffe07ffe003f00fff80000000000000007ffe000000ff301ff3000fc03e0007e00003f
  | 0, 6 => 0x730007303b007ffffffffe013f1f18cfe38c8041ffc633f803231071f00cfe38c8c41c7c033f80320100030038e00380303ffffe07fffffff
  | 0, 7 => 0x1f07ffe07f83f007c1fe0000000001c07c7e07f83c0000001f81fe00001f07c7e07c03f007c001f80000fc01c07c7007c03c00039cc001cdcef8
  | 0, 8 => 0x1ff807ff8003fffffffffffffffc01fffffffff83f03ffffff81ffffffe0f807e07ffc0ffffffff81ffffc01f07ffffffffffc7c1fe07e01f03f
  | 0, 9 => 0xe0301c0370303fc633f8e323100e31838e3838c3038c63238e323007ff18c8e3808c41f8c603f8e323107e31808e3808c0007ffffffffe0fff
  | 0, 10 => 0xe3f83800000000383e003fe0ff000000000ff83800038fe003fe01f0c0e30000e0007c30383e0c07e0df0c0e0f8001f807c000039cc071cdcec0
  | 0, 11 => 0x1c07c0ff8383cffffe3e3fe0ff1c7fffff8ff83fff038fe0ffffffffffe3f83f007c03cff8fe0ffffffffc0e3f838ff83fc3038fe0e07e01f000
  | 0, 12 => 0x1c00c7000c0041fffffffffffffc0fcffc71ffc7fc03ffe3fffe3ff1c0e3fff8fffffc3ff8c1f0381f1f0ffe3fff8fffffc303ffffe3fe0fffff
  | 0, 13 => 0xff0007e38c8c40380601f8e3230071c00c7e38c8041c00001f8e320000ff1807e3800c41ffc031f80303107ff0007e0000c4038060000e003007
  | 0, 14 => 0xff18cfffff8c4fffc633f8e33ffffff18cfe38c8c41ffc633f8e320000ff18cfe0000c403fc63200e003007ff18cf000c0041ffc632000000000
  | 0, 15 => 0xfff8ffff8f8c41ffc7fff8ffe3107ffffffe38cffffc039cdf8e33cef8ffffffe38c8c4fffc633fffffffffff18c81c7373be3fc633ffe3ff1c7
  | 1, 0 => 0xe3ffe3fffe3ff1c71ce0f71c0f7071ffc7fff8ffe3fc7e01f3003f30fb1ffc63ff8e3e31c7ffffffffff8c4ffff9cdff1cc3138
  | 1, 1 => 0xe000000000000000000700000000000000000700038c7c238fc23e380007000070038e0001c000000000000000000700000000000000000e00
  | 1, 2 => 0x1c7373be00000000001cec000000000000000000000000000000000000000000000039c0071c1ce381fe0cffc0cf04e00380007001c038
  | 1, 3 => 0x7073b000000000001cef80018c8038cf3b1c0380c0700dcec0000730007373b00039cc00001cef8000007e0007ff000000000001fec0
  | 1, 4 => 0x1c73000000000000000000000e7001c7073be00380007001cef800e000000073b000000007001cec0000700007073be0001c000001cec0
  | 1, 5 => 0xe0001c7373be0001c0071cdcef80000001c7373b0000000071cc0000000000000073b0003800071cdc0380007001c73038e3fc632071cc3107
  | 1, 6 => 0xe730007073be0039cc00001cec000e730000000000039cc07001c03800e7300070038e0039cdf8e32310700e730007303b00039cc000000000
  | 1, 7 => 0xe7301ffff3bfc039cc071cdffff00e7301c7373be0039cc071cdcec000e7301c73700e0039cc071cc0e3800e7301c7300000039cc07001cef8
  | 1, 8 => 0xff301ff373bfc039fc071fdceff00ff381ff3f3be0039fe071ffcef8fffff81c737fffc03ffe071cdceff00e737ffffffffc039cc07fcdfeff
  | 1, 9 => 0x38ffce3ffcffef81fe7fffc7ff3fe003ffe07fffceff00fff81c7373be0039cc07fffcef8
  | 1, 10 => 0x38fc70031c0030013f030038e003803fc001f0001f0003f1c07c0000003cfc0000007e01f03f000007007c03cfc0000000000003f
  | 1, 11 => 0x1c0707007003ce073e0fc7e0e0f001c0007000003c0070000000000000000007000000000001c0001c00e3f0007000000000fc00000001c0003f
  | 1, 12 => 0x707007c038e38fe0fc01f1f0c0000007007c00000000000000000001c0707007003cfc70001c00000f3f1c00000000000fc00001c0000003f
  | 1, 13 => 0x1c07c00070038e0701f03fe0ff0c01c07c000000000070001c01f00f3f1c0007007c03c00001c1c01f00e3f000007007c000fc0000000000003f
  | 1, 14 => 0x1c07c7007c03cfc701f1c01f00f001c07c7007c000fc701f1c01f000001c07c7000003cfc701f1c00000f001c07c00070038fc701f000000003f
  | 1, 15 => 0x1c07f7007f03ffc7c1f3f81f20f3f1cffff1fff83cfc701ffc01fe0f3fffffff007c7fffc7c1ffc01f00fff1c07c7ffffffffc701f1f81fe0fff
  | 2, 0 => 0xff1fcfe3fc8fcfffc633f8e323f07ff18cfe38c8c4ff8060000e00303f1f07ffe07f83ffc7c1ffc01f00f3f1c07c7e07f83cfc7c1f1f81f00fff
  | 2, 1 => 0xe7300000000fc039cc071cdcef800e730000000000039cc071cdcef8000000000073bfc039cc071cdcef8000000000073b000380007001c03f
  | 2, 2 => 0x1c07c7007c73ffc701f1c01f00f3f1c07c7007c03cfc739cdc71cdcff81c0007000073f00739f1c71f1cf3f00e7301c7373bfc039cc071cc003f
  | 2, 3 => 0x1ce7f01c7373be0739fc00000000000e7301c7373bfc701f1c71fc0f3f1c07c7007c03cfc039cdc71fdcef800e7301c7373be000001c71fc0000
  | 2, 4 => 0xff8380007001f038e007f8007ffc0038000000001f000e00000000000000000000000000001ce7f71c7f73ffc739fdc01f00f3f
  | 2, 5 => 0xfc0000000000003f00e0001f80700e07c1fe07e000fc00000001f800000000000000000000e0e0001c007c0ff8000000001f03f
  | 2, 6 => 0xe0f8000000000ff83e0007001c038e0f807e07f83f0383e00000000000e000001f807c0ff8000007e01f00000e0001f80700fc0000007e00003f
  | 2, 7 => 0xe3f8381f807c3ff83e01fffffffffe0f8001f807c0ff83e0007e01f000e0f8001f80000ff83e0007e000000e0f80000007c0ff83e0000001f000
  | 2, 8 => 0xff18cfff8c8c41ffc633f8e33f107e3f838ff83fc3ff8fe0e07e01f03fe0f8301f837c3ff83ffe07ffff03fe0f8381f83fc0ffffffe07e01ffff
  | 2, 9 => 0xe7301c7373bff839cc071cdfef800e7301c7373be38000000001fec0000000000073b000000000001cec0e0ff001ff07f8ffffe33ffe33f13f
  | 2, 10 => 0xe7301ff373bfc039cc07fcdcef800e7301c7373be00000007fcc0000e0f8001f807fbff83e0007e01f03fe0f8001f807c0fc0000007e01cec0
  | 2, 11 => 0x1c07c7007c03cfff0001c0001ff00e0ff301ff37fbff83fcc07e01f03fe0ff301c7373be383fcc000000000e0f8001ff37c0ff83e0007e01f03f
  | 2, 12 => 0xfcffc000000000383e01c7ff1f03fe0f8001f807c0fc701f1c7ff00f3f1c07c7007c03cfc00001c7ff00000fcf8071f807fcfff01f1c01f1ff3f
  | 2, 13 => 0xffffe000000fc00001f80000000000000000000003f3ffdc7ffdfffffc000700007ff03f3ff1c7ff1ff3ffcffc01f807c0fff3ff1c01f00f3f
  | 2, 14 => 0xff00001fff800fffc000000000000e00007e0007fb0380001f8001f0001c0007e00073f0070001f80000f00000007e00073b000000000001cec0
  | 2, 15 => 0xff0007e0007ff03fc001f8001f000ff0007e00003c03fc001f80000000ff000000007fb03fc00000001f000ff0007000003c03fc00000001cec0
  | 3, 0 => 0xff18cfe38c8c41ffc633f8e323107fff83fff83fff038fe0fffe0ff0c0ff07ffe07ffff03fc033f8033ffc0ffffffe0007fffffc001fffffffff
  | 3, 1 => 0xff0007e0007ff00039cdff1cdcef800e7301c7373be000001ff1cc0000ffe007fc007ffe3fc1c1f81c1fff8ff18cfe38cfff1ffc633f8001ffc0
  | 3, 2 => 0xff00000000000fffc001f8001ffc0000007e000000ffff9cdff1cdfff8ffe737e0007ff03ff9cc071cdcef8ffe730000000003fc001ff1cdffc0
  | 3, 3 => 0xff07c0000000003fc001f81f1ffc0ff0007e0007ff00701f1f81f00f3f1c07c7007c03cfc00001f81f00000ff0007e0007fffffc001f8001ffc0
  | 3, 4 => 0xe0f807ff807c0ff83e01f80000000e0f8001f807c0fc00001ffe000000ffe7f7fc7f7fffffc1f1f81f1ffffff07c7e0007ff03fc1f1c01f00f3f
  | 3, 5 => 0xffffc7fffc7fffffffcdfffcdfffffff807ff807ffffffe01f8001ffc0fff8001f807c0ffffe00000000000ff0007ff807ff03fc001f8001ffc0
  | 3, 6 => 0x7e07c0000000001f800000000000001ff3000000000007e000000000007007c0000000000071cc000000000000007fffc00000000000000
  | 3, 7 => 0xe3f838ff83fc3007c1ffffffe0fc01f07ffe07f83f0003fffffffe003f00fff81fff800fc00001fffffffff000007ffff8000000001ffe000000
  | 3, 8 => 0x7fffff3b0000001ffffe0000000000000073b0003801fffffc038000707ffff838e3fc633ffffe3107ff18cfe38c8c41f8fe0fffffff0c0
  | 3, 9 => 0x1f80000fc0000000000003f000007ffff80000039cdfffffcef800e737ffff80000039cc07fcdcef800e7301c7373be0039cc000000000
  | 3, 10 => 0x1c07c7ffff80000701f1f81f00f3f1c07c01f80000fc701f1c01f00f3f1c07c000000000070001ffffe0f00000007ffff800fc00001ffffe0000
  | 3, 11 => 0xe0f807ffff8000383e0007e01f03fe0f80000000000380001ffffff0001ce7f7fffff3ffc739fc00000000000e7301c7373bfc701f1ffffe0f3f
  | 3, 12 => 0xff0007fffffff03fc001ffffe0000ff0007e0007ff03fc000000000000fcffc7ffffffcff83fcdffffffeffe0ff3000000000383e01ffffff03f
  | 3, 13 => 0xfffff81fff800ffffffe00001fffffffff8000000003ffe01ffffffffffff800000000003fc1f1fffffffffff07c0000000003ff9cdffffffff8
  | 3, 14 => 0xfffff8000073b03ffffe000000000fffff81c00700e3ffffe001c00e38ffffffe38c8c41fffffe00e003007fffff8ff83fc303ffffff81fe0fc0
  | 3, 15 => 0xffffff007c000fffffffc01f00000ffffff000003c03ffffe00000003ffffff8000000003ffffe000000000fffff81c7373be3ffffe071cc0000
  | 4, 0 => 0xfffff81f807c003ffffe07e00003ffffff81f8000003ffffe00000003ffffff800007c003ffffe000000000ffffff1c7f73ffffffffc01f00f3f
  | 4, 1 => 0xffffffff807ffffffffff81f1fffffffffffc737ffe3ffffff8001ffc0ffffffe00000003fffffc7ff1ff3ffffff81ff37fbffffffe07e01f03f
  | 4, 2 => 0x3ffffffffffffc0fffffffffffc0fffffffffffe0f3ffffffffffff3be3fffffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24d943cc6c00000c12d0571b0000012c3131960000009061031030000006901281000000048084044000000004940004800000000005309
  | 0, 1 => 0x21401000004020014084480840cc005021000000220000a5001250003600294000000009000000db6d4f75b0000036db52914800000da484f749
  | 0, 2 => 0x686940000054cb530ad0c12d05f3f4c2b40000016cb4958c44b0c5cef8256310000052aa120210906103107480840000004414850041a405a0c0
  | 0, 3 => 0x4a8004a80001b5ad4db6d5ffff6d6b536db56b3d9b5ad4000015bad6d6b50000042291b5084da485ffc96d4210000056e25a1a5093651f33f
  | 0, 4 => 0x4c2fc004dc16cfc00b7001370003600a5201452000c12063200a3211070018ca438c8c41c0063200a32000621d0381202c02000240a0480a0000
  | 0, 5 => 0x6dd6b816ded6e6c02f7adfffef77f00bdeb7b6bbddb402f7a05b7a003600bde8124a800900252a05b7a001200bd6016d6000d802e5005a500036
  | 0, 6 => 0x506312063033004af7b25b7a00361218cc828c800196823320022110512008ec18c8c40c48023200220000030038a00380301b7ffe05b7b5bbf
  | 0, 7 => 0x1706bda06b833005c1af2012a08801606ada06b831004812b681ae0440170695a069033005c085680840cc0140685006803000959cc4818d4ee8
  | 0, 8 => 0x17bb55b6b5033d8df5af6c9af0cc01796bdb26b83301fdbff681af5fed7a6deda06bd5db4dd1af681af0cc01706bfedffbff6c5c1afb377afb9b
  | 0, 9 => 0x21c0303803603024842330c222000831038e303883020863230e322006ca1848c3008c41608402b0e123103821008c300880005efff6dbfe0cf6
  | 0, 10 => 0xa3d0389202c02028b40a3ec0fa040829028fb03a81028f4043ec05a0c0a34010e901683028740c1ec0da0c0a0d0005b00680009718c4e18d8cc0
  | 0, 11 => 0xcebb68fb03bedb7af61e3ec0fb1c5a7d238fb03ea3028f40effedff7dba3d03b96b6d5e6e8f40e7ec8fa4c0a3d038fb03e83028f40e36c0ba080
  | 0, 12 => 0x5808c6008c0441edf5af7edafacc0b4d6855b686b002cf42f3ec2fa0c0a3fdf8ffdfe83da8db743b775a0f6a3d4b8fb4be8303bfede3ec0ffbed
  | 0, 13 => 0xda108ec38c8c40f68633b0e323107da18cec38c8c41e48423b0e322002da1846c3840c41f68231b06303107da0006c1000c4072061090e103107
  | 0, 14 => 0xda18cec79c8c45f68633b0e32730fda18cec38c8c41f68633b0e322006da18cec3088c41768633b0e323107da18ce828c8441f68633208220004
  | 0, 15 => 0xda98eed38e8c41f6873bb0f3a3107ff7bdec38cdeebeddce7b0e336aaada39cec38c8c49f68633fbef6f75fda18cdae39b197368633bae36b147
  | 1, 0 => 0x21000410108e3ef63fbee3fb1c779c8f6388f6471f7c7bff8fbe3dc7cd1e7363e70f71f6c63fb8e3e31c7dabdeed7de8c4df6a949b55483131
  | 1, 1 => 0x20e1001000400800200007040801020400008007082218dc271dc26e380427010470138e0109c000100082000040104700104010080400804e08
  | 1, 2 => 0x2542112c3173b60950844a085cec825421128216330095084000010880000001282121100939c0471c1ce3832e18c9c18f08e08384007041c238
  | 1, 3 => 0x2546112c7173b60958c44b0c5cef8255ad92aadf3b389708c4e08dcec8254631286373b20958c44a085cee825421369217ff2495084da485ffc9
  | 1, 4 => 0x84213c73211400210804108000025e7113c7173be0978c44f0c5cef825e311382173ba0970844f0c5ced82567112c7173be0959c44a185cee8
  | 1, 5 => 0x25e7313c7373be0979cc4f1cdcef825c6313c7373b609718c4f1cd8cd025c631386373b20839484f1cdc67804a7213c73339e1223184f1cc9555
  | 1, 6 => 0x25e7313c7373be0979cc4e18dcee825e731386363380979cc07149cab825e731147253ae0979cc9471939a325e731306343380979cc0410908a0
  | 1, 7 => 0x25e7313cf773be8979cc4f1cddff925e7313c7373be0979cc4f1cdcef825e7313c7373be0979cc4f1cdcef825e7313c73633c0979cc4f1cdcef8
  | 1, 8 => 0x25ff713ef773bf897bfc4f3fdcefe25f7393e73f3be0979ee4f1efcef86def713c7377ff497bdc4f1cdcefc25e7337df77ffec979ccdf7ddfffb
  | 1, 9 => 0x48294000000009000000812500012480002000014c269fdce7fdcfeef837e7bdbc7bf3be097ffe4fbffcefe25fff93e7bf3bf097dee4fbffcefa
  | 1, 10 => 0x4c2b4304b417cfd60a7181270533f4b297aa49794ffd20b7081370533f4c2b42049416cfd20a5093650f33f48294304b415cfd20a5081250533f
  | 1, 11 => 0x5c2707047017ce57248bc488a5f095c0207002017c257008100000080010000700200100130bd0c13d05f3f4c2f4204d416cfd20b50c13d0573f
  | 1, 12 => 0x14278704fc138e8c5125c13f1049210048704fc01048401210012000005c2f4704f417cfd70ad1c12d05f3f5c2b46049416cfd60a51c12d0573f
  | 1, 13 => 0x5c2fc50478138f170bf11a524a8645c2fc400480209170bf1c13f05f3f5c068704fc17c6d70bf1c13f05f3f582dc704fc15cfd60b7181370533f
  | 1, 14 => 0x5c2fc704fc17cfd70bf1c13f05f3f5c2fc704fc17cfd70bf1c13f00c365c2fc704fc17cfd70bf1c01a05f2d5c2fc704fc17cfd70bf1813705b3f
  | 1, 15 => 0x5d2ff724ff17ffd78bf3e13f25f3f5cbfef16fe97cfd70bfbc13fa5f3f7d6fd704fc57efd74bf5c13f05fbf5c2fc76dfd3fdfd70bf1c93f45f7f
  | 2, 0 => 0xde3fcfc7fc9fcff786b3f0eb27f0fda39cec79c9ccff20e5091e50733f5f2fffa4ff97ffd7cbffe13fa5fbf5e2fefa4ff97dfd7cbf5e93f45fff
  | 2, 1 => 0x6def7214d656efdb7bdc4f1cdcefc6def70104242290979cccf3ddcefa6d6b532cb577ffdb79cccf1cddff96d4213282177f25a3a5087251d33f
  | 2, 2 => 0x7d6fd72cfd77ffdf5bf5c13f15fbf5c2fc72cfd37dfdf79cdcf1cddff97d4217282177f25f3bf1c73f1df3f6def733cf777ffdb7bdccf3dddfff
  | 2, 3 => 0x7deff53c7b73bf1f7bfd0412908a47deff73cff77ffd72bf9cf3fcdf7f5cafe714fe17cfcd79edcf3fdcefa35e7b53c7b73be042129cf3fc8452
  | 2, 4 => 0xc829424d943ccffa384097441f339e844aa494afcc27a100092401f309e840000000400020000092400a0007deff73cff77ffdf7bfdc53f95fbf
  | 2, 5 => 0xc8b9425f943ccff22e5085a50533fa0f1025f94788ea1648497e50a8928090025f942804a02400048000000e8e9425d947ccffa1a5093651f33f
  | 2, 6 => 0xe8f942169454cffa3e5007841c23ce8f941322141193a3e50048010024e8f9425f947ccffa340097e51f31be8f9425f947ccff22e5097e50f33f
  | 2, 7 => 0xe9f9525f947ceffa3e50dfed5f77fe8f9425f947ccffa3e5097e51f33fe8f9425f947ccffa3e5097e51a036e8f9425f947ccffa3e5096c01f32d
  | 2, 8 => 0xda98cedf9cac45fe9633b2e33f30febf97aff97fcfffafe5eb7e5bf3bfe9f9727f977cfffa3f7a97f7bf33fe8f96a5f96fccffb7ed497e51fbbf
  | 2, 9 => 0xedef737df77ffffb79ccdf5cdfff9a5e7337d737bbe3b5084da485ffc9ed421369217ff2695084da485eec8ecff435ff47fcffebe73b7e73f33f
  | 2, 10 => 0xedff737ff77fffe97dccdffddeefaa5f7313e7373be202508dffdca452edfb537fb57ffffb7ed497e51fbbfe8f9437fb57ddfe97484dfed5eeda
  | 2, 11 => 0xdc2fc74dfc3fcfff1081d2481ff09edff737ff77ffffb7fdc97f59fbbfedff713e7373bf3b7fdc0490908a4e8fd637ff77ddffa3f5897f59f33f
  | 2, 12 => 0xfcffc4124842093e3f71d7ff1f73ff8fdc65fdc7ccff72ff1d7ff0ff3fdcbfc716fc17cfe42521d7ff0a412fcfb475fb47fcfff1bf1d37f1ff3f
  | 2, 13 => 0x922947e9212919248001fa484a440920004800000003f7ffddfffdfffffd421769217ff27f3ff1d7ff1ff3ffcffc65fdc7ecfff3ff1c5bf15f3f
  | 2, 14 => 0xff421484944224bfd085200010880ff4217e9217ff27e9001fa485f749ff4217e9217ff2778081fa484ff49b74217e9217bb22dd0856a085cec8
  | 2, 15 => 0xff4217e9217ff27fd085fa485ffc9ff4217e9217ff27fd085fa485acc0ff4217e9217ff27fd085b2401fb89ff4217802057e27fd0856a085cec8
  | 3, 0 => 0xff5adec38cce61f68633faeb6b547ffd23ffb23fff26cf40ffec8fa4c0ff46bfe96bfff27fd0a7fa4a7ffc9ff6b57e9217ffb7fd085fb6d5ffdb
  | 3, 1 => 0xffc637f9637ff26df9cdff5cdeef8b7e735bc7373be24a109ff5cca450ffe317fd317ffe7fd9c5fb5c5fff9ff5adfebadfff3ffd6b7faca7ffcd
  | 3, 2 => 0xff6b56849456efffd085fb6d5ffdbda2947edb53ddffff9cdff5cdfff9ffe737f9637ffa7ff9cd6f1cdcef8ffe734904242283ff18dff5cdffd9
  | 3, 3 => 0xff6fd4804842293fd1a5fb7f5ffdbff4697e9697ff2778bf1fb7f4ff7fde2fc784fc17cfe48121fb7f4a452ff6b57edb57fffffdad5fa485ffed
  | 3, 4 => 0xfaf947ffb57ddffebe51fec85a464faf946df947ccfe4a401ffed4a452ffeff7fdff7fffffdbf5fb7f5ffffff6fd7e9697ffb7fdbf5e13f15fbf
  | 3, 5 => 0xffffd7fffd7fffffffddfffddfffffffb57ffb57ffffffed5fec85ffedfffb56df947eeffffed52480108a4ffd217ffb57ff6fff485fec85ffc9
  | 3, 6 => 0x9294afffffa914a4a52bfedaea4409294afffffa914a4a52bb7f7aa0129294af96fe8104a4a52b6f9ee84509294ac924a94c264a52b2492a0000
  | 3, 7 => 0xb3d4bcfb4be83025e5afffffeacd29796bdb26b833024af7bffffea47692bdec96de800da4a52bffffef75b9294afffffa914a4a52bffffea452
  | 3, 8 => 0xb7d6bffffffbb6adf5affffffacd2b7d6bdba6bf3b22cbd6bfffffe67a96b7afffffbb9eb6a73bffffeb557da9ceed3ce8c41ecf52ffffffa4d2
  | 3, 9 => 0xdabdeedfdebccff6af7ba5b7a533fda94afffffbdd6edfdeffffffeefab7f7bfffffeb3cadfdeffffffeefab7f7bdbe7bf3be2dfdef2492b08a0
  | 3, 10 => 0xdebfefffffab1db7affbffffeff7fdebfeedfdebecff7affbe5bfa5f3fdebfec924a820937a5abffffeff5bdabdefffffbddff6af7bffffea476
  | 3, 11 => 0xfafdefffffe91dbebf7bb7f7bf33ffafdec924ac0093eb52bffffff75bffffffffffffffffffff2492b08a4ffffffbefff7fff7affbffffeff7f
  | 3, 12 => 0xffd6bffffffff6fff5affffffacd2ffd6bffb6bfff27ff5af2492b0880feffefffffffdfffffffffffffffffffffc924ac2293ebf7bffffff77f
  | 3, 13 => 0xfffffc96dec22dbfffff2492b5badfffffc924ac2293fffffffffffffffffffc924ac2293fffffffffffffffffffc924ac2293ffdefffffffffb
  | 3, 14 => 0xfffffdba6bf3bb3fffff6e9af8ce4fffffc9e5af2af3fffff659eb4ebcfffffed3cece69ffffffb4f3b39a7fffffcfb4bea393fffff6c9af0ce4
  | 3, 15 => 0xffffff96fed7efffffffe5bfb0cb6ffffff926ad7eb7fffffa5b7b5bbffffffe96dec22dbfffffa492b5badfffffdbe7bf3bf3fffff6f9ef8cf4
  | 4, 0 => 0xfffffedfdefeefffffffb7f7bfbbffffffedfdeea2dbfffffb7f7bfbbffffffedb4afeeb7fffffb6d2ba8a4ffffffbefff7ffffffffe5bfb5fbf
  | 4, 1 => 0xfffffffffffffffffffffffffffffffffffff7bffff7ffffffedafffedfffffffb6beb393ffffff7ffbffbfffffffffffffffffffffb7f7bfbbf
  | 4, 2 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffbbfbffffffffffacf6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 533 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 533 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 5 528 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_533 : ∀ i, 480 ≤ i → i < 533 → wireDOK i = true := range_split wjoin_480_528 wcheck_528
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_533 : ∀ i, 384 ≤ i → i < 533 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_533
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_0_533 : ∀ i, 0 ≤ i → i < 533 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_533
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 533 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_533 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 533 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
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
private theorem z4_c0 : span (Z 4) 4 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := z4_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 32 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok z5_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c2 : span (Z 5) 32 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok z5_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c3 : span (Z 5) 32 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok z5_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c4 : span (Z 5) 3 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 131 → Z 5 i = true := span_ok z5_c4
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 131 → Z 5 i = true := range_split z5_m1_0 z5_b4
private theorem z5 : ∀ i, 0 ≤ i → i < 131 → Z 5 i = true := z5_m2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 32 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok z6_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c7 : span (Z 6) 32 224 = true := by decide +kernel
private theorem z6_b7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok z6_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c8 : span (Z 6) 32 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok z6_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c9 : span (Z 6) 32 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok z6_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c10 : span (Z 6) 32 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok z6_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c11 : span (Z 6) 32 352 = true := by decide +kernel
private theorem z6_b11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok z6_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c12 : span (Z 6) 32 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok z6_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c13 : span (Z 6) 32 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok z6_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c14 : span (Z 6) 32 448 = true := by decide +kernel
private theorem z6_b14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok z6_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c15 : span (Z 6) 32 480 = true := by decide +kernel
private theorem z6_b15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok z6_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c16 : span (Z 6) 32 512 = true := by decide +kernel
private theorem z6_b16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok z6_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c17 : span (Z 6) 32 544 = true := by decide +kernel
private theorem z6_b17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok z6_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c18 : span (Z 6) 32 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 608 → Z 6 i = true := span_ok z6_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c19 : span (Z 6) 32 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 640 → Z 6 i = true := span_ok z6_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c20 : span (Z 6) 32 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 672 → Z 6 i = true := span_ok z6_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c21 : span (Z 6) 32 672 = true := by decide +kernel
private theorem z6_b21 : ∀ i, 672 ≤ i → i < 704 → Z 6 i = true := span_ok z6_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c22 : span (Z 6) 32 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 736 → Z 6 i = true := span_ok z6_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c23 : span (Z 6) 32 736 = true := by decide +kernel
private theorem z6_b23 : ∀ i, 736 ≤ i → i < 768 → Z 6 i = true := span_ok z6_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c24 : span (Z 6) 32 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 800 → Z 6 i = true := span_ok z6_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c25 : span (Z 6) 32 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 832 → Z 6 i = true := span_ok z6_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c26 : span (Z 6) 32 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 864 → Z 6 i = true := span_ok z6_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c27 : span (Z 6) 32 864 = true := by decide +kernel
private theorem z6_b27 : ∀ i, 864 ≤ i → i < 896 → Z 6 i = true := span_ok z6_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c28 : span (Z 6) 32 896 = true := by decide +kernel
private theorem z6_b28 : ∀ i, 896 ≤ i → i < 928 → Z 6 i = true := span_ok z6_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c29 : span (Z 6) 32 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 960 → Z 6 i = true := span_ok z6_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c30 : span (Z 6) 32 960 = true := by decide +kernel
private theorem z6_b30 : ∀ i, 960 ≤ i → i < 992 → Z 6 i = true := span_ok z6_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c31 : span (Z 6) 21 992 = true := by decide +kernel
private theorem z6_b31 : ∀ i, 992 ≤ i → i < 1013 → Z 6 i = true := span_ok z6_c31
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := range_split z6_b20 z6_b21
private theorem z6_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := range_split z6_b22 z6_b23
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := range_split z6_b26 z6_b27
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m0_15 : ∀ i, 960 ≤ i → i < 1013 → Z 6 i = true := range_split z6_b30 z6_b31
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1013 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1013 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1013 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1013 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1013 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 31 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 863 → Z 7 i = true := span_ok z7_c26
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 863 → Z 7 i = true := range_split z7_m0_12 z7_b26
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 863 → Z 7 i = true := range_split z7_m2_2 z7_m1_6
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 863 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 863 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 13 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := z8_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 1 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok z9_c0
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_b0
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
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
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

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 10 := S_full.noCircuit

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
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446720713294397440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720713294397440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446720713294397440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Part0

namespace Part1
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffffc0fac0c000ffffffc0fac0c000ffffffc0fac0c000ffffffc0fac0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 14), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 48), (17, 25), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 40), (32, 48), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53)]
def r1sG : List Nat := [6, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 24, 26, 26, 26, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37]
def r2sG : List Nat := [14, 22, 38, 15, 23, 39, 40, 25, 41, 14, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 48, 25, 49, 22, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 25, 28, 56, 27, 30, 58, 40, 48, 41, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [7786995650070, 7847092424230, 23248877725744, 14324339189774, 12253862113320, 14405506502172, 28669345542192, 7855817102886, 23146202671129, 38513409796134, 7808436735510, 7855848957990, 21002828126489, 21049754652200, 28699410830870, 28737812572208, 7855848435750, 28737744547880, 28746335004720, 7778776124950, 28737980147240, 28699410832398, 38539095519272, 28617687309326, 7855714215974, 28699409321512, 28737846126640, 38513291958542, 40763755206960, 7808840902158, 7808436738329, 38513409596454, 38538861483560, 14444094105136, 23202036721180, 12185412052508, 28643760156700]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 9
  | 4 => 66
  | 5 => 426
  | 6 => 1871
  | 7 => 1046
  | 8 => 48
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe080c10fd9959f9fa91a464d6fb457963ca40bba3ae8a0451c9a40c613dc1ac503998aba
  | 4, 0 => 0xf4f4c95be00cd8ead49836e6d16bb3cccad52f0bc55581d4c363088ec1a79d19bff1c4fdb688d8a5b61cd6e7b58bbfb3b369242eb292bf90b0016ef7adf8c7f2ac2b4920a390f655a238a79a9ffb35729f845e449dcd35249aab8fd498b4789a987bac7b97f8c35b97c4e32f8fc9bf0b8e42b458800ee3f475e6257a74f4d8ab74a93255737f818471fc8f747063b38a6efcf23a673fbde3631772b660549c735a9d03e759884e1758137b2357957a51577cf5e4536967bf51dedde63ba19884378a4d1a3436a506326a32c52cf1614726c9bd6b1f89fcea1ead8c6c1e8384301e61cb891d00b05a1af3487318aed9f40f5bf6ad0b38a93a071b7d0b043b1dc2
  | 4, 1 => 0xffb14277f673546a
  | 5, 0 => 0x25def3af259e8703259d2395252eac2c248c31f8240ef43823ccf31821cded7121253ea9210111c1207659491ff1f3e01fcacef91f5e19111f44884e1f139f521f114c7a1e83e0031cefebae1b9f0f701b896c301b5ea2c41af348731a8d2b2a1938ecfe1895d4ce17c41038172d7a8615740cf3151482c814506b3b14307cef1386f0101354ee9512b6d5f211a56b3310ac972810630eb00f6d317e0f56ad410f25eb710e89fba30e45ba490ce5ed8c0bc05a8809ded51e09bf86c8094d75fe088182ed074c209506cde0c806b9fbac0524cb04050199bd04a8cf9703d883130300865902f42941029fdba40208b0e301fec77f013227b70044dd2d000eb44a
  | 5, 1 => 0x4aff29084aa0512b4a86b6df4a6ac8de4a65347248ea7d82488a7e6f4840716547c904d14719e70e45d4897f4563cc5145425c9542a8c5f1429f4b90424ef180424050e741e8b4dc4175a165402ae49f3f90ab1c3f68fd5f3e400e993d47d5793d0835343c714a823c4fe5673c25c8fc3bce58383b2db05f3983420e388eefbc3830849d37bad15e372cc50036ea5a2d355b78be34af716d340b3603337211aa32945247327257683262c604323a85ff3207818431b90023319e4233301c2bbd2fb39c6f2f8f5a9f2ebafbcc2ea44c8a2e4f0b7d2c8c8b412b6d92e42a91d0212a740c452a5b3d752979863b2920e1c928ac716627d74021279293ac26d3d78f
  | 5, 2 => 0x7230660b706cf5e6701f8e40700d18096fafde676f683c146d2720436d2389436c448f086a8942ec6a39fdae6681343f665980af65b69a8465826b9764e30fa164ce836263e8fd6a63b9fccb633142cf62531cc86212601d61943ce160baf125608dd4985fd9e9c25e56b7345e34ba6b5d78d50d5c0b8c245b39f6be5b247df65a4284ce58b067f0582ab0a057bccbeb570a163c56f4757f5664205d55e3e84855526cb5554917b8546875ab53d78dd2539e6a9e5328487a528151c7521c6cee51942bdf51574db651570d19515079bc5109f97e5015a0d04f29cdb14ec062c14d69316f4d182a3b4c9446b44bafa9704baf57e14ba404094b8ada0e4b7f5785
  | 5, 3 => 0x9cb96c1a9c86cc8c9c81411d98a2c16497bf5c97970cd8f79605ec37956b3459951fbc1493c120c79395d482938f08be929c64b5927987db91ed236b9161be368fff8d0a8ffd86c38f577c7b8ee331b88edef54f8e9e88a38c4a3cfd8be6ddee8bcc6c4d8aa1bf5188ac4fa088572d47881238bc878a3c5487271eb48719c46d86a7f8068664186185f5b4c985eeae598420a6e98414b7a18378a138828600cd814ce9887f6ddf227c7b6bcc7c6182667c558ad37b31cf487aaad45f7a9f17437a5f727f79ce63e179a45ba5782187cf77abfcaf770d8fb57677ac667659f05b7647eb0b76340f2076141fe8755cfa087446f23d73cfb16972ebe20872ae3540
  | 5, 4 => 0xbc42737dbb796d30bb69e3dabb1c0e12bac1f846b9b8f2fbb9717ba7b8f8fe9fb891f115b82f3a47b7d063b9b590f38ab544887ab50b3385b36aca7eb368584fb3345298b29baf2fb252ddccb207e867b203d245b1499095b0b68054b0aa61d5b0a859c7af500badaf286d44af26caa8ae8a563aae8a3f34ae6817fcad6bb941ad27ea52acffb55bacd2cd89ac740b53ac1a23c3ab732be0ab3af01bab02f433aa388a59a905a175a8d6cc96a84ab352a6c77830a6514ce3a6339d61a6001d98a56c8940a5428104a4ff3f39a27ed7bca2342714a18ef15ca13f8eb4a04ee86ca01c7dcd9fe39cdc9f845e449ecaf2959e9994889e5927dc9dd663ab9cc05be0
  | 5, 5 => 0xe2f4638be2f378d3e27f55e5e1fef3fbe1f01e6ee1528627e09ca1f5dfd6204bdf816befde547725ddc068bbdd32b55cdd032710db79ed1edb5f1970da9194e6da6c230fd83f71a6d769ce4bd5636357d464726ed4047e96d24454c2d106fcefd03bd5b7cfddf9eacfc4220acf65c926cf3166fcce9e8921ccc637e5cbaafcdfcb848affcb0e6427caf05cc9ca475fb6ca2d28b6c99450a7c97dcaf8c6e87316c6763910c5d41ea1c50eb80fc32569b7c3158424c2ea0887c28d8b43c2609558c0e147c6c0df054cc00de6bdbfb79ac4bfa0c896bf9ca44dbf68676fbf546c68bf06c7edbee3e9e8be44f573be17b020bdf6809fbd6cc0f4bcc0aa54bcb9b672
  | 5, 6 => 0xffdd49e8ffc2e519ff6b5552ff192a09feb1cdcafd403d13fcbe428afc6a01c3fc37e347fb272dcdfb1c0ce7faa535b9fa44bcaffa3e7e58fa31412ffa24fa5ef873226af7b76564f770956af74d3935f725e048f6433f11f63127f8f5270d4ff409ff9ff3d5500ff38e82d4f31a1358f3199ad0f2f2f485f2f2dc26f267adf9f067d49ceff15cf0ec165db8eaea9680ea138168e9d66f8ae9ad6ac6e9638bcde727e803e35f741f
  | 6, 0 => 0x8aec0ce088fc13e087edc3e087600ac0871fc6c0861316d084de90c0808e29207a3b2a5076544d3074bc3790731e848073171830705ff0506fc084b06b19df906aa428206a0f18c065d3d590623cba8061accec05a0c981053de0eb0538b0b7052083e704acf974045dd3cc045a31c50431f85c03f7a40b03c8b36d0379049703542181033d4fa7032c26c1032bb4cc03210a5e031cc44e02e9f79402cf3d8b02c6d1cf0282d72b0272ade902620266025e5084023a834601d1a7a201cfc98501b0da2c01abc21301920da20169137f015e878b015474d60120f50d00f0f7d200d2cec200baf88a008d60b500635879005c649700276699002290b3001a5e25
  | 6, 1 => 0xf78671a0f4cb4460f3e842d0f3bf8150f3882430f1d4f220eefaf220eb3078d0eabf9e60e9b810f0e8ba1f30e892fc40e84ae110e6fec5d0e62efad0e38b01a0e35ce700e189a420dff27980dd920b80dbe9d660dbc86a40db48cdb0dad98f90d8c2bd40d8980780d73b5410d28bfdc0d24a9ba0ce7884e0ce0e7820cd3b9220cb292280cb26ec30c9536490c8aade10c6a680a0c4e1af20c4cfba40c3031440bed97cd0be385490bdbd5160bcb394a0bbe21310bb5193e0b334bd70ad0faae0aaa7d3a0aa819660a9a601f0a9448c40a3b9de909dde17509db0d9209b87a7709ab2daf09643866094735c20935e1c20903f87a08e4bec508d010fd08bcd8b2
  | 6, 2 => 0x169a44a51692fa08168abb4f168a56a81682720416764e001642b0ca1602441e15c7d8c515740cf3156585c3153f610f1501900414d9ca7014b67c2e1492531c147ca21714732e6c146edd9c1440bb0014390a691426d7f91419d614141710ed1412610513ef796e13661a2c13588620135011bc134fc2e1133c75d612f4feb7127fcc1a125b452f12529928123d766411f4ee4611e396e411e323be11bb5fe51188176a116d30441165b80e11647fb0114cacdb112cf0ca10db8f9d10c3755110b445041094c6c3108d6dfb107ccc2b105df8b210583fa8103aa9c11031b8821030e22410306e62102c0afa10130d2d0fe1a8740fdb22650fb6d44e0f812a90
  | 6, 3 => 0x1f40b1f31f1d5d6b1f1467ed1f1208151f01a0ae1eac8e6b1e46412c1e3f4d4a1e2b10ba1e0adffc1e078e771dd579531dccb8361dcb34721d9b67cf1d793c9f1d6436e31d5b138f1d53c7651d2ffa051d059f1f1c9ba35a1c83fe771c6863f71c57ee821c4fd5821bdeb8e81bc500281b793bd51b34538a1b2ebe321b2e92191adaa2c01ad872391ac1a00b1ab036231a7543dd1a577d011a04c15d19dd435619c2bfe61995accb198014571965cce8195d11de195ba19d192dac4518f7901a18c5e19418a8ff3f18a5700018339628180f632b1801d73117dddf4a17a4fc3a1768039c17634af217616bc017442904172ac21916f2b71316db433b16c82cb9
  | 6, 4 => 0x2856925a284665fe27f4bb4c27e70f5a27bc766a277100c22761067a274262f9271c0af9270e321a26c3e2b626c2cbf526c174ae2686b2d426707202264d853d262f3b9c262c23dc260614fc25bfb28025a9f5f825939c47257fed71254d6443254a09ad252eac2c2468e73023e1773223cb270a23c3623923844d18237f58b42363f08c2305ffcf22ed074d227d76022251ff68220ed72c22094a8b220256a921c625b821971085216aa658215bed4a215529a2214fd5662137c2142135e31820f75b5a20f4f61620ee334f209e212c2079e931203a2c2b20232cb22012dee1200c28941ffca32d1fec9ea41fe8adaf1fcdac661fc70c141f5043851f4400ec
  | 6, 5 => 0x31c976653198182a315a4b08313e190830fbee6230ee74cb30cf848730cbe07c30c4b53a309c702a308dc9bb308c36d730843acc306914e63058c0653020e8262fd678f22fbb95322f8549e32f3723002f25560b2edd0ff62ec5bb312e70a4aa2e6976b92e672da42e61a2d32e5ce8c32df5eb342ddc7acf2dd4f1a82da58c802d85d3ab2d7c113b2d6cede02d652c372d1d0b902d15b2c82cd8b91f2c6fcbe02c25fa9f2c1706cb2bc607db2ba593ef2b361fbb2b2d316e2afed15f2ae931522add4adb2ad9c6442a561c562a348fdd29fbe72b29e98c4a29d6dfe129bf609629b13d0629427218293ab390291d7b1628f2acd728c9695b28c57cdb28752437
  | 6, 6 => 0x3c55f1333c144d0b3bbd796a3b97efe33afe99773ae911df3ae7d0a73ae393553ae04d6d3adf412f3ace85f93ac792173aa2436439efcfc439d715a5399f79f53974e3e6395e6935395820513957c87e39506fb639417fb43918baac38d81a4f38ca7f2e3882791f3823fe85381b16713804c23c37f3088337e1877237866f113758db66372947ae370d76eb36fb740936a75b37363250b435e098fc35c9ccf035bd609135a90238358cfa843575707e3571c985355c5a49355b3b9c353ea5f8352dcca6349c22aa349643173468c8f334477e9433c80da233bb875633a457e1339273d83360491b3334e2be333277b3331d4d4f32631be5321213ce31edca90
  | 6, 7 => 0x4647a5634618114d45ecefed45d1d18145cfae9845bad4554596361345846c294572d42b455665ca452dd6fb44809a334444bb3743c6392d43bb798643b5700a43a44fc642cfde7242cb120c424ef18041f6af7241d1413241d0b38c41ccbdbf41ac7d96419aab8e41670288415e26f64122f784411f39114114ea4140fae40140e439924069bbff40174a3b3faf3b983faa76273fa6ae2d3f97e0593f8917d63f72ef1b3f6dc2573f65a0763f4d2ac13f2cff073eb96c723ead01383e804b943e2197f13e1787fc3e13f52c3e121ee63da9367c3d9db2e13d7887193d54b45e3d40ee4f3d26d8da3d1fcb703d0964093c9b23ae3c998df33c7d3ccb3c5ede08
  | 6, 8 => 0x4efc39e04ef52f784ed1996f4eaf5a494ea3d3374e8272774e7080e64e51bb324e3aeacd4e36b7ce4e2f67324d9404604d6a632d4d54c2514d5425494d4ed8184d4e38404d14fd424ce105324cc978274c18075c4c0777b84bfee64d4bd252364bcc7f494b6036db4b3556a24b213aa84b1234654aef72714ae52d904adee1604a9b0fa04a0e187849aa6efd497a6ab64979c3194974297e4939fe0a493630344919086e490a157348f4880a48e048ae48dc2ce348cbcb90489d146648618f76481a67fe481a46ba48055a2147abf32c47a13865479e0220478537a34771761f476781d14737352d46d93eaa46c276fb46c01068469a77254684d0d546687ce3
  | 6, 9 => 0x57d2d91757a30fcf577fa7ce577015745754e181572121135694a49256934c7f5672fa27566162e9565d7727565d0121564a0bfb55e6ae0255e00d4b55d8b48355d024dc55b48776556673e8555ecc75555a0b965545d1d35514cbcb550abdec54dbb4e454daf3df54da633554d45cb054d31b0054b5fefb549a0f15546fa0ed5448f6175415a57f540ce6b353d9e84553b3773353639fec535b9afd5358e49b53589a2d5346aa8052e5fe1d52d83cd95295d8ff52916cdf5268ddc951fdb54b51d9883e51c85018518c985251554ac751042cd050ef708950a658f4502fe9644fbb12c84fb1818e4fa8ae874f921ee24f9097724f6cd6a04f5a5bb44f2ad714
  | 6, 10 => 0x60e511ce60d32b0060cf8415605f4d41604810dd603938156023d333600330175ff46bb55fce5da45fc9a70c5fb4ab965f6bc7d15f634dc05f4cbe1b5f23304a5f1a21be5ee1a3815ec9a9675dd646e05dc0b3195da4dc7e5d9d2f0e5d794da95d6be4985d6b6dd35d69a1635d06d9565ccf5c885c8091a95c52ff2c5c2a66c35c1c1f025bbfac375b8cab0a5b39f6be5b2f8bbf5acdd0735abdb0d15aae4c025a9fccc95a82c9205a1edad059d783b55992ad1d5956c09e5951222e5948ee2a5947c5b859417320592ec8b7592e0344592bda1e5915b51d58df139658d764c95890fe335843f2b0581f4b2f581edb6c580ead735807fe7e57e4acff57dc1a7b
  | 6, 11 => 0x68fc125968f336c768d60ea468c940dd6899b2cf6846f5ca681424566806c50167ade17b679aee0e67921ba3678a4a4e673f85f8673af5f1671e27a766f9818866f4b71666dbc04c66bd17f2668018586646efdd6632b3ca65ccf43a65a6801c65a14d3b6581a161657d2284656f71486564cbee652362f0652113216518378f65116b2264e4416864cf1649649790ec648dba39646e4d736453d40e645365ba644cb143643a560a6403955063a95cdc63767e4c636486c06361f6766343286f62fb132762d7517862c92c5362ac4624627534ba626a43ac626a2d94624a6bf46223fe0f6207114661dad3216176eefd615ffae861313ef8612e8c4861104d2d
  | 6, 12 => 0x7206a3bd71f8f1c771dc0a2971c2f0ce71c04099717f6a377178a3a4715b5fcd714e82a670e8ab1970caec667094e4687094df4c70224c366fde726c6fbdcf506fbd6a8e6fbb97076f8047b06f7dafcd6f6cfdc96f6bc4636f613eae6f0617e26ea7c7856e9c42ba6e75901b6e67fb316e3bd3816e3690cf6e0726606e063fe56de9794b6ddd8f946db1567c6d64be696d07e3fc6cfd091c6ce63a986cccf6586c73f9c46c6352d66c02236f6bec80e66be2a0816b999e6d6b52dd196b50fa1b6ad2cf996ac32f9a6ab5ad066a937e0a6a7784b66a60d4496a5b304c6a5b179069d97a0969b275a76989bf3169877c04696691be695fe4d2692ce4c4690ea340
  | 6, 13 => 0x7ae398847ae098ff7a9f17437a7ef0867a3a2c317a3223ef7a2ddffc7a1b738279fd4a7279baccb2798902d4797f5f4f7950fec67926cfa57926355a78eaae9c78cac24878ca4b83788e6d497854bdc0782529a17810c3237801950377c33c6177a4a2a87765c84b7730f7cf771adf5077007f9476ed538b76bfe6e5767f7a39761af1ea76141fe875f1962675db4fb375d10a4a75b70d8475b293c8758349f8756cde63752b526674fb71a574cc0a5b74b59e4e74b3d2c8749da263746e26a774650d0a7459c4737422864073b6ac4373afb86173ae3458737be103733b9f897301ed7f72ebe20872e4e7ad72b5b2607280a18a727e8ec5723bf944722597be
  | 6, 14 => 0x84a4c8ce84a4658f847c4d18846abfbb8441b93e842b52f383d798bb83cd53da83cd507783827b888366199983640519833ea177833ccb0882f6ba2d82f63ec282e5648582435bd381ebdfc581e036f781831c858115ff068114caad81029ce380fb55b9809fa5f5808bda1d8082700e80717893804f83a1803eebfd802683fb7fdc51257f9580077f8d50a47f8ce1837f8677f87f78e9f47f734cb77f700da97f432cc57f2fcbad7ee97d907e685c9b7e4d9ba47e4c1a387e2e0a067e2239197e1400287df672ba7dc90b447dc42c327d36d36a7d08a3037cd055aa7c8c76107c696c817c3e8bee7c21a4f87c0f114a7beb928d7bd502e87bbcc2a87b0a09c8
  | 6, 15 => 0x8cd781548c6bdf208c66b7398c46141d8c22ca0a8c1f30358bf354c18bcca44d8bb440378b67f2148b4211188b0dc3298b0d9f6e8af03ffe8ad473e48a9e37bd8a90f3578a77288b8a6aa7f889e2b31789dbd34189b7e9ab899ad29d899ab131896fe2f2896e7f658950959a8921a23c891054a688c39c1988a54dd5884989938847cad2882bd408878245b787613c0287609559875c9fc4874118d18735f0b68719c60586feb18a86ee53f28661bed6864adbad863c4b93861b183485eeae5985d58be585c92b7c85bfb1f985b2a79685a6dfa285972e5d859703a08594e3ba8587a68e857c14ea856d33018566ac558521f79c84e89ce184d4a58184bd1475
  | 6, 16 => 0x9555d814952d84f894c99ff9949861fc94860d9f945f04c8945ed843944c28d993e3dbb193a3241d938889679387f31393733b5993515c12932c3d9a930afb639303805892f8097f92e3794a92c49f5a92c0287b92bcdcb392b15966924d9c75924602ac923b4d43920b31a291d02bb991a67efe919d30bc9183b672916aa19a91544f28913376dd90ae67be907c50339067e28e90583bbe8fd048e28fcf141a8fc3eaba8fc3e4568f867e048f4780bc8f42f14c8f3df72d8f2c0d788ee7445a8ebfe1518e92e91f8e74c8688e644ef68e57380e8e5227c38e03bf888de8cc398db529bc8d839d798d7d9de38d5331338d50bbf48d1d29358d162bd98cde14a4
  | 6, 17 => 0x9dc023059dae36a09da6cfb09d6fc8f59d5202199d0aa4e89d098c519d07c8ca9d0005a59cd7c86e9cd3274e9cc730ca9c79d4429c79a0d59c64f7779c4fe18a9c3e1d799bd032639bc06acb9b8b010e9b5d5b049b4bbc149b44c8329b3daacc9b0f680f9afc5c499ae784289acf7e069a91fdfd9a7eb7879a6f9d909a45ece49a38dd189a2547319a11fa269a0dccab9970388c9955506a9941429c993d5a91990f3f6698f8281698da40c398c5daf298547015984507759838bfd697cf08c6979221f79770bcdc9769c8fa974ad4a496ef79b796a3b84f969b27b3969ade5896855558967d50c8964765fe962ced2c95c53372959b5f1c957a51329569885d
  | 6, 18 => 0xa6b04f5ba6a02efaa6927e36a688a08aa676892ba6402e78a620007da5eb7ddea5e78c65a5c919e2a59e82b9a58a7978a5894032a5860be7a52d92a2a48a8b80a42185e1a41f11b2a413ad02a4105ff6a3be3583a3ab55e4a34e9104a343322fa2f7c798a2e9dc46a28d7855a2845312a26fb27aa25d8f3aa252df2ba2342714a20b0f40a1cd402ca1550e8fa1520cffa137312ea0e6f21aa0cb0629a0c89a53a063340aa060c86ba05598a7a04686a99fd456449f9736709f90bdbe9f900f289f7e838f9f6083199f5d440c9f1ada149f1280a39eb7a3689eb5cfe19eb2ed179e9994889e8973859e7a808a9e687bc49e5927dc9e3889469e2917319dfae986
  | 6, 19 => 0xadf0db2aade3b66aadd15b64ada1eb12ad5e3b4dad41bf5ead3d4463acf202e9accb79afacb904a5ac905595ac87f557ac78252bac740b53ac6601b3ac2ad0f3ac24cd1dac0ec2d1abcfc589abb9407daba04590ab6263abab455871ab38dbe7ab32ee62aaf3f215aaca9169aac1c22eaabbbd70aab6fb82aab09c49aa8b4e93aa5bd94aaa4d5ccaa9f65c2ca9f38682a9ec1411a9e061d5a9d900c1a9b615bea97647b2a9526ca4a93f0c6fa8c6bb9ea88a08e4a858b68fa84e4975a849960da80b6768a7dc88f5a7b51e29a7a8aed2a791a954a7876473a76625afa7402b2ea70a29ada6f23cd6a6f02346a6dedfa7a6d91a4fa6cf8c91a6c77830a6c4db7e
  | 6, 20 => 0xb6820d2db677fa86b65ace33b645556bb5fee40cb5dd9537b5a988f9b5a724e5b58fae63b587f407b57eb71bb559f5c8b51e363cb5058be7b4ff49ecb4d3b8d7b4cb32d2b4bd834ab4bd2932b4124c57b3ff2ee4b3629e77b34b8815b34b149cb319ff4bb310aa4eb2e55436b2cad819b2c9f5a5b2b2d4fab2ac420db298777bb26b278db22aedb1b20295ffb1dbbfe2b1acf4cfb18b9d34b184f7d2b1499095b1072594b0fe368bb0c28d96b0611f9cb04949e8b043c4f8b01037e0afbff875afbdf924afb2ac05af51d5a9af399e33af3504c1aef86547aeed0c4faecef14daebf4213ae943e4fae7def00ae761a3eae6817fcae5f5ab6ae388401ae2ec3cb
  | 6, 21 => 0xbf176b9dbea01cbabe8283bbbe521a44be4b7f02be214416be1a6529be0a1de6bde87088bddaf57fbdc907a2bd7b052cbd586255bd50df20bd336f56bd1e8435bcfc5e97bcb6816ebcb51456bca2df68bc82cd3abc80fd6bbc4c2b63bc4af4cebbdbc89abbdb6806bbca9038bbaeac0dbb787d93bb20fe0dbb1e73e5bb1d02e4baed8d9bbae1668cbae11e44baca3eaaba98ebccba5d2546ba3f65f1ba1cce43ba07fc03b9f80dc2b9be2bf9b9a1f12cb99766f6b905ad60b8d98466b8c2e8eab8b723fbb8ad7f39b8139d58b81345dbb80a1764b7ed4b8fb7d870d8b784a116b7761322b7634e0bb755253db74203acb72f1013b72c6399b6ad8bfeb68892d0
  | 6, 22 => 0xca1b31f4c9dcccb0c99761b1c9936b82c937efe0c9189a62c8f46d55c861adecc85313d9c847f7b8c841854ac8404328c8019044c7af3e81c765667dc73f404fc71c2625c709aed7c6b1f2e9c6afe9e5c69b0de9c6908a69c65fd4c7c652b378c64279e3c63b577dc61e8356c606effbc5ebaa19c5938cacc5769d1cc56ca22bc54edd83c52e3a67c4f8b4ddc4bce472c4573584c444b9b7c43333c6c42541b4c386462ec32569b7c31ee990c305b3d5c2f26ad5c2d4eaadc2a39d95c26fd132c26d7433c243841ec23c1fbfc1f999d8c19ddbe4c183ea12c14a5b8ec10baab8c0d771f9c094a830c07d2ccfc054e321c003e921bfcef5f8bfbd9318bf49e520
  | 6, 23 => 0xd2534c70d24421bfd21f8061d21c960ad2098f46d1f6bef8d1e0eaddd1d895e8d19883dbd189894dd1678902d15bca1bd159b388d1370472d1348cf6d1327a2ed123383dd07dd17dd075c7d6d0747275d069b8bfd04f4769d046bf35d00f825acfdf0eeacfc5b973cf9c81c9cf6faa1dcf14380cceff9216ce9e8921ce5ac5afce5abbf3ce287cfece1e4839ce0cb97dcdfd96b0cdd912c5cdcf0cb5cd9594b8cd573a87cd4d26edcd237df9cd1aeffccce1b1b3ccc8eefcccc1ed15cca86f7acc679555cc5fb16fcc22c925cbd0e412cbaa43e7cb72cf32cb6d6a53cb4065b5cb3e5585cac03323ca9bbd7dca8ab1a8ca7fc677ca6bfb37ca4b97b1ca30b0e2
  | 6, 24 => 0xda7f6bd7da5e0d86da45ffc3d9fc28ebd9d9202ad9d5f427d99c7ca2d986f86ed9633a82d907e69cd8f6c28dd8d3399bd8b54c6dd8af0c8ed8934495d88dc970d87739cbd866a9d9d859518dd833f3e3d801cf71d7ecf578d7a547b1d794942dd7884408d7766248d775e161d775d268d750a20ed732f190d70da7f2d7019b9ed6e942bbd6ae20bad68801e5d643a811d63f1363d634f047d634439fd62dfe99d5c70b38d5bfeeb8d5becfc7d5620d4dd5218bddd5218509d4fd6b31d4d0ca3fd47f9568d4038888d3edf5f9d3eb92d8d3dd6a0ad3ca4879d3b30d2cd3988779d36b7282d32a68ddd3127c27d30a51fad3011eefd2e31300d276385bd2594467
  | 6, 25 => 0xe3e13b34e3cd2715e37804bce3433d8ae3120e08e303f5b9e2ddd790e2c18abde2a6c823e2732dc8e2527401e21c3aa4e210d099e1dd8b03e1dc4a37e1cac5ece1c8cf7be1c8b963e1c42e7fe1933521e16d968be11ef245e1091038e0c609b9e0a4a448e047c9dbe025fc97e00ea2d4e0063bfce0015e6edfb2d70adf712b88df147c1edf0b5072df0a453fdf009a85decbc8ebdeba314fde9978adde8a2054de22ed91de074347ddb835e9dd9afd6fdd702f30dd2e1100dcca7067dcc9f9a2dcbf18d6dca9a128dc8c2deedc68c8a8dc523903dc3bf838dc331ca6dc078996dbe1740ddbd0fff0db8b834bdb64e320db15c103dae18d5ddadd9e18da80909d
  | 6, 26 => 0xed6e989ded559ca8ed2fc7aeecf0a546ece3ed54ecd78c36ecc34a38ec73285eec696376ec661b39ec2b8227ebf69771ebedbbdfebe02e10eba47f2aeb735b7feb6d7619eae300c0ead0603cea9b73f1ea94fe4aea3a0b10ea18acbfea04092de9ffccc4e9f56816e9f4eed3e9cf6fdfe9bf6018e939e943e928b7ace908ee1ce8f85e2ae8e84b00e8d1228fe819b1b5e7b66dc3e788c630e76b1472e75b022ce73e8ac9e731a210e724024ae6def4f1e6a3e1f4e692b722e6921d42e689cb6ce643407be5c296c6e59f2db7e598f35be572c578e55a66f4e546899ce51149b9e4c5bc9de4c49d27e4b7ebd3e4aa6efee4953cd9e47faa4ae46f8a9ce46f7484
  | 6, 27 => 0xf503743ff50128d5f4fb38a4f4e73e58f4ac2c9af48d1ed8f486daccf482a9d5f4170662f40755ddf3c398d9f3bde4bff3a89d57f3521ca4f347af54f3336a6ff31a1358f2ef1263f2ecd598f2e25d7af2e0340cf2d68532f2ba8bbaf29c2aebf1d18543f1ba14d8f19d343af16f0b5cf1569b54f14e8a58f1365899f126c3acf118a607f0e5e0b0f0d3738cf0c0b67ef05f4381f0411a71f002dfd9f0026914efeea7d8efde14fdefbb2d48ef95b248ef924ed6ef4c0852ef493bb6ef492c0bef451470ef102f1cef102adceee96a41eed23d48ee7f03c5ee692faaee679ff3ee43eba2ee1892baee086729edf6860bedf02063edef1a14edd0674eed9a5f50
  | 6, 28 => 0xfe1b79eefe08e54afdff2131fdd331f3fdd2ea63fd6d7347fd54fe89fcf7cf8afcb17198fcb0857bfcafc8d1fc9d3e49fc7258b5fc606629fc20ddd7fc20ba72fc194883fc0381f8fbeef878fbd8b3b9fbb2c418fb872f22fb82ba9cfb7326b3fb57f77cfb42761cfb3d5542fb05ef11fac527bcfac1ce00fab7042cfaa535b9fa80feb0fa407ab6f9ebca0af9ba6bfdf997eb12f979ff51f945d08bf8f42195f8e35ce1f8ce71c0f8c43d05f8c23d90f8aaeed9f821d21ff813c818f8073c7cf7ecb67df7a7a401f73066ddf72fdda0f720ee6af719df12f7032e77f69be126f68b4d0af6846db8f66a53faf6561caff60e5294f59390b9f58341b2f55a79e4
  | 6, 29 => 0xfffbb9aaffece888ffe65423ffbed04cffacf1c7ffa4f0bfff6cf4caff63f199ff62afe9fee8feb7fed81b5dfe97aeb1fe7c009ffe4c734cfe4b91d9
  | 7, 0 => 0x106456271032ba230f1d4f220ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990d8bff020cfc97570cb26ec30cb0c0710c9536490c6db15d0c6a680a0c5108db0c1f0e000bbe21310bbdcae60b8506bb0ad3837a0ab417a50a4423ee0a3b9de90a3766280a2d944909559fcd092efea20916179c090f95ba089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb0516515404d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b6595c032f5274027df79d024753ff0232bda80143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00a9b6ee0028900600276699
  | 7, 1 => 0x201eedab2012dee11fe5ed231fd30aa21fce3c3a1fcdac661face0891f656e7a1e46412c1e3fc1051e3f4d4a1e268b4a1dc4750a1d96888e1d919b581d793c9f1cbeb3591ca116c71c4fd5821c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a9ea57e1a8c5d501a3cac251995accb19421b8b18fbccf4187237621824b7dc182129ae17a1d4e016be2ba416a993be16a299131660a9ab157dfcbb14ba5037148099ea145da40e1426c87513bcccb013b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26114cacdb110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3
  | 7, 2 => 0x2b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029bf609629a703d029999734299687c8293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727bc766a27a2dd1227935e962783a867271c0af926e9630d269d98d625f1c52f25a0b5222597ea11252eac2c2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53241544ca23e177322388da5b23625cbf233e2fb222847708226410042208833d21fac65c21bd913e216e0155216351582151742e20e67c2620c46e7420bdcc17209774912061d50f20426ff6203d2ca4203c839220349f49
  | 7, 3 => 0x3b4b41b53b2f7a493b2b78583ae7d0a73aca590b39a906a338ed936338d81a4f38a530ae3882791f3800e7bd37f376e33728610b3726a6e3370213113686c9cc35ee7aef35a0434c35847f2a3542839334c92e343499b06f33cfe40333c0338b33ab47e93380075e337bd49d332af0ac32e91e7332dbd398328c7aad3237c454323545cd32227313320176c331fb38f831c9766531b123d5317830773155c7bc30da0ebd30cbe07c30ad98653058c065304e092f30426352303dcaf1302f7f702ff722cb2ff1a1b42f7ab1342e672da42e5ce8c32e33539c2dd41b8d2da2f9af2d85d3ab2d15b2c82cec9af42c7a8afd2be958a62b832bec2b60b1d12b5a38e4
  | 7, 4 => 0x49f6935349f314bd49d7509b49aa6efd49a63be64964c3174926913c4919086e490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c479702754769b00847262b3a46e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed045061d5f44f56578445a49b8443626984421c37643839dd5437ad2c44318d0d442d74538425f623e41f7bc0441d1bbf641c4e88c41b38e97416bc30e4131bcee4114ea4140cf7f42405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f1629953f08f0b43eba49d63e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413c87552c3bca0a203bb48dc8
  | 7, 5 => 0x5aa9db335a9fccc95a2630c359f055ac59e8706d598009fc592ec8b758f343c758c48c98589acb7d584e7c46584c064f5795b1c456e5014556b6aa0b56a42bcf566162e955e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753cb1d3b53c9293d532813f152d1c64d51f3fa1b51940cc751554ac75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc5063bd81505828d05040efe9500fc61b5004196a4fed32064f161cee4ea184244e3aeacd4e0334ef4e0075444dbd02604d94237d4cf333df4ce293504c7f67984c6f61cd4c2c42b44c0b7e384c06b8254bb7b2f94b238a544afeec724a7891e54a4c2d884a3abaf44a135152
  | 7, 6 => 0x69d97a09698ccbd569312ed56899b2cf68085fc3672bcafc66dbc04c66846b48668268046645b3a565fdd91265ea6b2765d4c13e65cf800f65b5203965b1cc9d65a14d3b65440bea6513560f64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a626c9aee626b4c7a624424396222d9da61e3275261ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f60507374603a407f600317915fa7d13f5f8f9c1d5f634dc05f4cbe1b5ee98ae25ea5d7675e98b8775e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d
  | 7, 7 => 0x7acd31b57a6335f07a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf7783810287826769478247a4177c869c377bc7acf77a4d5ec7733446677161f9976e6d03676d6d9ae7634d98b7608388a75a50a60758f9198754f335c753e177d751d4ba074cc0a5b73cc3af873c9d6b4733b9f897333f1ae7306f3a572b5b26072b011097220167d720dae277202970771c04099717442d67147ddb070caec667094e468709395f47051442e704d82d86fde726c6fbdcf506fbc80dc6f5bd5f76f2c12466f1dcb1d6efccbdb6e86f1a16e67fb316d2c97716d15c5bb6c1b06786bfca8066bd916aa6b528ff76b51130e6a7a24be6a108697
  | 7, 8 => 0x896d46be89404f1a88a54dd588a158da884a1a7e87a82f6b879233e5871e73af871cce6686e89b8e868fea9e8663ed938654e00085a4aeb3856d3301856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f58843804988402cd1183cd53da83b40fc983673d73831d3b7982f63ec28285997581e3a36a81e036f781c9af7b81914977812502fb8115ff0680a0c4e6804f83a1804e352d800c08e37fc9e4ab7ed86a567ec4ae837e584d187e26d7447df672ba7df19bd27dcd5ae67d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157bbcc2a87ba446cd7b3afd9f7b301d977aee79cd7ae1cc02
  | 7, 9 => 0x9955506a9949cbf999330d2b992c389698eb3ddb98c33da398c0fff498a7e00398995e8e98758bd39847b04f983672d6978f8c23977fb57d977d3d9c9716e5d696dc2e2596d76d9f96a2744c961f70ec960124e295fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139327a5489306df0192b15966922d4f2d9224dfdb91a67efe918653129167163a904ea41b9014d366900c538b8f8d1c798f4780bc8ee8e5178eb607618e2d73338dc45a808d69d10f8d5e72bd8cd412cf8ca504ad8c2ce74c8c2983ba8c0f4c408b5ee6068b5e8acf8af4ea418a9e37bd89b7e9ab899b077d89917c1f898ed1d7
  | 7, 10 => 0xaab824efaab6fb82aaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba45ad57fa33b3f73a2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea138e8c2a0ca0feca05598a79fa82ea49f7e838f9f58456f9f47bbb29ee135369e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d2d330c9cd7c86e9cd679fa9cc9eb919cb62c479c172ec79be0d8e19b4019af9afd85b69afc5c499acb4d9c9ab8b7ce9a8677eb9a8478e99a26709e9a2547319a14481b99eeea2499a208f7997ef51b
  | 7, 11 => 0xbc770586bc4af4cebc434c84bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10baed8d9bba963ebeba4012e6ba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab7f033fdb7760c77b7634e0bb74b3e38b74203acb6c4d658b69ef75fb676c421b665dce9b65ace33b5eea7e8b5e5cf7cb5183c56b511a1d5b43a8cbdb4368c92b3f83c3eb32ec8b4b2c3e744b20d9da0b1ce9eb1b193d19cb17e4e9cb151fdb6b0e3d783b0d55eebb030705fb01eb719b01037e0afa94676af969bdaaed4c7cdaed44ea8aec04cbbae9f33ceae7dab5fade3b66aadbee75dacfc9db3acfa5fb3ac4a050dabf8c158abd1ce00abadfb45ab083cc7aaca9169
  | 7, 12 => 0xcafd6bbdcaf3b50fcaae8294ca9bbd7dca821623ca472c2aca3c7572ca33a57dca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc5dfd410c5c1d921c551dce4c54f379bc54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc33703dec32c5e84c3210f03c300d66fc26d7433c2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc167c752c11f18b5c0913df2c09048bdc0804dacc0689cc3c021465fc003e921bfd79ce2bf8b44f0bf70b8b3be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672
  | 7, 13 => 0xdb8b834bdb399693dab80af6da86b7b4da1fed82d9a901d0d9a4faf1d9a2ad71d94ee17bd93dbef1d8e0665fd8d80e0bd8d3399bd8d24cefd8b486f5d8af0c8ed866a9d9d801bec7d70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d52d5ae1d5067746d4bf11f7d4a036c4d3c8b82fd37a265ed3460116d29d4c98d2869fc0d1fce127d1f6bef8d1f178f1d1b47341d14559c6d04f4769d00f825acffc5625cfcea77fcfab6502cf14380ccec24d60ce5e7691ce5abbf3ce22c4f4ce1679b9ce0cb97dcdffe65ccdf37e53cd974070cd9594b8cd28d144cd10d5fecc576b08cc42b533cc35c40ccba5222acb54035dcb157577
  | 7, 14 => 0xea18acbfea0da6b3e9bd5441e97bcb6ae920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee766eb92e6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4716d0fe3b8f07de36a6108e3638e9fe334c597e30e0f1fe27d7739e26bf825e1c42e7fe194e30de1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de0655558e04f2be7e0301383e0015e6edeee27ecdeba314fde5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcbc7251dcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbf59c9cdbacb6aadbab524fdb925008
  | 7, 15 => 0xfa0265aef9bc3353f9ba6bfdf979ff51f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f80d7f7af7d55f41f78bea83f76d0a1af6a2d07af672b767f62e76c6f566c459f5013eedf50128d5f4e98e04f4b826c9f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf05f4381f050fcfcf002dfd9f0026914efee9e34efea776eefa6e514ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed750da2ed66da21ed559ca8ec8750edebfb57f7ebf69771ebedbbdfebcf3f33eaf7c09eeae4bbcbeaddbe6feadcbe92ea3a2400ea3a0b10
  | 7, 16 => 0xfffbb9aafffb26d5ffd2a1d6ffbd0a64ff7b92f2ff63f199fea9ff6bfe6ceccffd54fe89fd53b015fd2be6b5fcf7cf8afcee17a1fc3620f5fc20ba72fbdf5e92fbb216adfb75c936fb579f69fa9f5b04fa63ce06fa42ca62
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da82f63ec2804f83a1804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000550055000000000033333333000000000f0f0f0f000000000a0a0a0a00000000050505050000000000ff00ff000000000000ffff
  | 0, 1 => 0xcccccccc00000000aaaaaaaa00000000aaaa000000000000aa00aa000000000055ffffff0000000055ff55ff000000005555ffff0000000055555555
  | 0, 2 => 0xff00ff00ff000000ff0000ffff000000ff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000fafafafa00000000f0f0f0f0
  | 0, 3 => 0x55ff000055ff0000555555555555000055550000555500005500000055000000333333333333000033330000333300000f0f0f0f0f0f00000f0f00000f0f
  | 0, 4 => 0xff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa
  | 0, 5 => 0xf000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff5555ffff0000ffff0505ffff0000ffff0000ffff0000ffff00000000
  | 0, 6 => 0xaa00aaaaaaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500550055003333330033333300330033333333330033003300330033
  | 0, 7 => 0xff00ff0000000000ff0000ffff000000ff000000ff000000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc
  | 0, 8 => 0x30303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff55ff55ff00ff00ff05ff05ff00ff00ff00ff00ff
  | 0, 9 => 0x50f050f050f050f0505ffff0505ffff050555550505555505050f0f05050f0f0505050555555555050505050505050505050000050500000500050005000500
  | 0, 10 => 0xa0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a00000a0a00000a000a000a000a0005ff05ff05ff05ff0555055505550555050f0f0f050f0f0f
  | 0, 11 => 0xf0f0f0f0a0a0a0a0f0f0f0f000000000f0f0c0c0f0f0c0c0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa
  | 0, 12 => 0xf3f3f3f0f3f3f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f
  | 0, 13 => 0x1515151515151515131313131313131311551155115511551111555511115555111111115555555511111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 14 => 0x333300003333000033303330333033303300330033003300323232323232323230303030303030302a2a2a2a2a2a2a2a22222222aaaaaaaa2222222222222222
  | 0, 15 => 0x33333f3f33333f3f33333333ffffffff33333333cccccccc333333333f3f3f3f3333333333333333333333333030303033333333000000003333303033333030
  | 1, 0 => 0x3c3c3c3c3c3c3c3c3a3a3a3a3a3a3a3a373737373737373733ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc
  | 1, 1 => 0x555055505550555055445544554455445500ff005500ff0055005500550055005500000055000000505050505050505044444444444444443f3f3f3f3f3f3f3f
  | 1, 2 => 0x55555555550055005555555550505050555555554444444455555555000000005555550055555500555550505555505055554444555544445555000055550000
  | 1, 3 => 0x55555555ffffffff55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000
  | 1, 4 => 0x55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff
  | 1, 5 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a575757575757575755ffffff55ffffff55ff55ff55ff55ff55ff000055ff0000
  | 1, 6 => 0x99999999999999998a8a8a8a8a8a8a8a88888888aaaaaaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 7 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 8 => 0xaa00ff00aa00ff00aa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa00a000aa00a000aa008800aa008800
  | 1, 9 => 0xaa88aa00aa88aa00aa888888aa888888aa880000aa880000aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00ffffaa00ffff
  | 1, 10 => 0xaaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa00000aaa00000aa88aa88aa88aa88aa88aa88aa00aa00
  | 1, 11 => 0xaaaa5555aaaa5555aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa000000000000
  | 1, 12 => 0xaaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080
  | 1, 13 => 0xaaaaaaaa55555555aaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00
  | 1, 14 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888
  | 1, 15 => 0xaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaafafafafaaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 2, 0 => 0xaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafaf
  | 2, 1 => 0xaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaff00ffaaff00ffaaff0000aaff0000aafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabb
  | 2, 2 => 0xc0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaababababababababaafafafafafafafafafafafafaaaaaaaaaaffffffaaffffff
  | 2, 3 => 0xc4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c0ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000
  | 2, 4 => 0xcc000000cc000000cacacacacacacacac8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c8c0c0c0c8c0c0c0c5c5c5c5c5c5c5c5
  | 2, 5 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0ccc0c0c0ccc0c0c0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0000000000
  | 2, 6 => 0xcccccc00cccccc00ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0c0c0c0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 2, 7 => 0xccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0
  | 2, 8 => 0xccccffffccccffffcccccfcfcccccfcfccccccccffffffffcccccccccfcfcfcfcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc0000
  | 2, 9 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcccccfcfcccccfcccfcccfcccfcccececececececececdcdcdcdcdcdcdcdccffccffccffccffcccfcccfcccfcccf
  | 2, 10 => 0xea00ea00ea00ea00e0e0e0e0e0e0e0e0dddddddddddddddddddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0
  | 2, 11 => 0xeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eac0eac0eac0eac0eac0c0c0eac0c0c0eaaaeaaaeaaaeaaa
  | 2, 12 => 0xeecceecccccccccceecceeccaa00aa00eecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00aa00aa00ecececececececec
  | 2, 13 => 0xeeeecccceeeecccceeeecccccccccccceeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eecceecceecceecc
  | 2, 14 => 0xf000f000f000f000f000f00000000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000
  | 2, 15 => 0xf0f0000000000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0f0c0f0c0c0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00f
  | 3, 0 => 0xf0f0f000f0f00000f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0c0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000
  | 3, 1 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000
  | 3, 2 => 0xf0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fafafafaf0f0f0f0f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f00000
  | 3, 3 => 0xf555f555f555f555f500f500f500f500f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f2f2f2f2f2f2f2f2f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0ffff
  | 3, 4 => 0xf5fff5fff5fff5fff5f5fffff5f5fffff5f5f5f5f5f5f5f5f5f5f5f555555555f5f5f0f0f5f5f0f0f5f55555f5f55555f5f50000f5f50000f5f0f5f0f5f0f5f0
  | 3, 5 => 0xfaaa0000faaa0000fa00ff00fa00ff00fa00fa00fa00fa00fa00fa00aa00aa00fa00f000fa00f000fa00aa00fa00aa00fa000000fa000000f8f8f8f8f8f8f8f8
  | 3, 6 => 0xfac8fac8fac8fac8fac8c8c8fac8c8c8fac0fac0fac0fac0fac0c0c0fac0c0c0faaafaaafaaafaaafaaafaaaaaaaaaaafaaaf000faaaf000faaaaaaafaaaaaaa
  | 3, 7 => 0xfaf0faf0faf0f0f0faf0faf0f0f0f0f0faf0faf0aa00aa00faf0f0f0faf0f0f0faf0aa00faf0aa00faf00000faf00000faeafaeafaeafaeafaeaeaeafaeaeaea
  | 3, 8 => 0xfafac8c8fafac8c8fafac0c0fafac0c0fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf8faf8faf8faf8faf0faf0faf0faf0
  | 3, 9 => 0xfafafa00fafafa00fafafa00fafa0000fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0faf0f0f0fafaf0f0f0f0f0f0fafaf0f0aaaa0000fafaeaeafafaeaea
  | 3, 10 => 0xfafafafafaaafaaafafafafafa00fa00fafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafafaf0fafafaf0fafafaaafafafaaa
  | 3, 11 => 0xfafffafffafffafffaff0000faff0000fafafffffafafffffafafafafafafafafafafafafafaf0f0fafafafafafaaaaafafafafafafa0000fafafafafaf0faf0
  | 3, 12 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccccccccccfcccccccfcccccccfc00fc00fc00fc00
  | 3, 13 => 0xfefefefeaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfccccc
  | 3, 14 => 0xff00aa00ff00aa00ff00aa00aa00aa00ff0000ffff0000ffff000000ff000000ff000000aa000000ff00000000000000fefefefefefefefefefefefefafafafa
  | 3, 15 => 0xff00ff00aa00aa00ff00ff00aa000000ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00c000ff00c000
  | 4, 0 => 0xff00ff00ff00c000ff00ff00ff000000ff00ff00fa00fa00ff00ff00fa00f000ff00ff00fa000000ff00ff00f000f000ff00ff00cc00cc00ff00ff00c000c000
  | 4, 1 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ffff0000ffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00
  | 4, 2 => 0xffa0ffa0ffa0ffa0ff88ff88ff88ff88ff55ff55ff55ff55ff55ff5555555555ff555555ff555555ff33ff33ff33ff33ff33ff3333333333ff333333ff333333
  | 4, 3 => 0xffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000
  | 4, 4 => 0xffc0ffc0ff00ff00ffc0ffc0c0c0c0c0ffc0ff00ffc0ff00ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaafaaafaaaffaaffaaaaaaaaaa
  | 4, 5 => 0xffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccff000000ffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0
  | 4, 6 => 0xffeeffeeaaaaaaaaffccffccffccffccffccffccffccccccffccffccffcc0000ffccffccff00ff00ffccffccccccccccffccffccaa88aa88ffccffcc00000000
  | 4, 7 => 0xfff0ff00fff0ff00fff0ff00ff00ff00fff0ff00f0f00000fff0f0f0fff0f0f0fff0f0f0faf0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffee
  | 4, 8 => 0xfffaff00fafa0000fff0fff0fff0fff0fff0fff0ff00ff00fff0fff0faf0faf0fff0fff0faf0f0f0fff0fff0f0f0f0f0fff0fff0aaa0aaa0fff0fff000000000
  | 4, 9 => 0xffff0000aa000000ffff000055550000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffafffafffafffafffafffafafafafafffafffaaaaaaaaa
  | 4, 10 => 0xffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000fafa0000ffff0000faf00000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000
  | 4, 11 => 0xffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff0505ffff0505ffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000
  | 4, 12 => 0xffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff5f5fffff5f5fffff5555ffff5555ffff5555ffff0000ffff555555555555ffff3333ffff3333
  | 4, 13 => 0xffffc000ffffc000ffffaaaaffffaaaaffffaaaaffff0000ffffaaaafafaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000
  | 4, 14 => 0xffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000ffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0c0c0c0c0
  | 4, 15 => 0xfffff0f000000000fffff000fffff000fffff000ffff0000ffffeeeeffffeeeeffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccffcccccc
  | 5, 0 => 0xfffffafafafafafafffffafaaaaaaaaafffff0f0fffff0f0fffff0f0ffff0000fffff0f0fafaf0f0fffff0f0faf0f0f0fffff0f0f0f0f0f0fffff0f0aaaaa0a0
  | 5, 1 => 0xffffff00ffffff00ffffff00ffffc000ffffff00ffff0000ffffff00ff00ff00ffffff00aaaaaa00ffffff0000000000fffffcfcfffffcfcfffffafafffffafa
  | 5, 2 => 0xfffffff0f0f0f0f0fffffff000000000ffffffccffffffccffffffccffff0000ffffffccccccccccffffffcc00000000ffffffaaffffffaaffffffaaaaaaaaaa
  | 5, 3 => 0xffffffff33333333ffffffff0f0f0f0fffffffff0a0a0a0affffffff05050505ffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0
  | 5, 4 => 0xffffffffaa000000ffffffffa0a0a0a0ffffffff88888888ffffffff55ff55ffffffffff5555ffffffffffff55555555ffffffff55550000ffffffff55005500
  | 5, 5 => 0xffffffffaaaaaaaaffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00
  | 5, 6 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaffaaffffffffffaaaaffff
  | 5, 7 => 0xfffffffff0f0f0f0fffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffeeeeccccffffffffeaeaeaeaffffffffeaeac0c0
  | 5, 8 => 0xfffffffffafaf0f0fffffffffafaaaaafffffffffafa0000fffffffffaf0faf0fffffffffaaafaaafffffffffa00fa00fffffffffa000000fffffffff5f5f5f5
  | 5, 9 => 0xffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffafafafa
  | 5, 10 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffc0c0ffffffffffffaaaaffffffffffff5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb3ec2a3d19400299a3db43002c5a31193b2ec5a3d194002c1a3d193002a7a3d7a3002c2962263002c2a35193002c59c20a3
  | 4, 0, 0 => 0xa668f829c6465699a3e58759195b0ab49620a465400a66548151940029996205221000a66586b9194b2e99a3dc34656cfa668f6b5195a6658829b45e9400a65de464404002999520a465000a6605464294002999be297710009520a464144002b49c60a771000b168c64d434
  | 4, 0, 1 => 0xa66588920a6d1699a3e2970d195002b4962277712999520a464995002c2a359350d2cfb0a5882919500299a3e24771000a6658829b4400299962266b52c5ad25882919500299a31c3465000a668f8b5bc4002cf9c20a771000a660a4642a400299a35ad4652cfb0a8f64d435
  | 4, 0, 2 => 0x2c59320a4652c2a668f961195002999520a221000a660a7791940029996205465000a668f5e8bf4002b39ca0a771000a65ae464294002999ca25771000a6654464404002c1a3d9350d00096205464144a668f829d9465400a9e8f8b59340029994e0a46529996229829c65
  | 4, 0, 3 => 0xa665881519265400a665881119400299962054b5000a668f6a5194b2ec5a3d9350d6c5a668f829195002c19620a465000a9e588297a4002999520a4d1299a3e728a5dc5a66729620a6d5400b0a587ed1940029996119105000a6670829c34a6658829b4465400aca588a5dc4
  | 4, 0, 4 => 0x2cb962267712cbb1658829195
  | 5, 0, 0 => 0xad2999620a70d196002c59320a64d435002a79622d829935a6658829cc464996002999620a50cbd5002999620a7712c5002999620a4644d5a9e588299350c996002999620a50cac500299961bc50c405002999620a6c1195002587f19350cfa5a668d829ce64d436002999620a71d195002999620a464865002cf9320a771195
  | 5, 0, 1 => 0x299a3df4771195002999620a6f1655002cfa326b64d435002999620a7717b5002c2961fb64d43500299a160a6e9435002999620a6fd43500258829193f4145002999620a3e8675002999619350c415002999620a735195002999620a741195002b29622964cfa5002999620a7313c5ad2999620a64d5d6b2ebe9620a464fa6
  | 5, 0, 2 => 0x2999620a464fd5002c19620a64d435002999620a75919500299961b34644050029996227771195002997711910029500000a6654829194002999c258829dc5b3e99a3e0a771196a6658829ad46499600299829b3464295002999620550c60500258829dc464145002cb961fe64d435a668f9ca2964cfa6002999620a5e8da5
  | 5, 0, 3 => 0x2999620a6cc88500299829dc220295002999620a719195002999620a771195002999620a5e8bf5b22999620a464996002999617a3e8405ad29996229829dc60029996242815435002998299350cdf5b1699a3e0a64d436002998297a3e8295002999620a64cae500299829dd464295002999617850cfa5002999620a64cb75
  | 5, 0, 4 => 0x29996202464c45002999620a5e8c45002999620a73d195002999620a7711f500299961cc46440500299a3da964d435002a79619350c405002c89620a74919500299829cc464295002999620a46449500299961dc2204050029996249829195b2eaba3e5864d43600299961933e8835002a78299350c295002999620a50c505
  | 5, 0, 5 => 0x2999620a815195aaea29620a64d4360029996205771195002999620a464485002c7a6658829195002999620a761195b3ebd9620a464fa6002999620a4644c500258829c5464145002999624382943500299a0e58829195a667a9620a64d5a6b3e999ca0a771196002999620564d255ad2999620a64d5a6002999620a44c885
  | 5, 0, 6 => 0x2999620a771205002999620a6bd195a665881d93464fa600299961ad464405002999620a610fa5ad6ab9620a64d436002998299350ca35a667296229829dc6002999620a6d5195a6658829dc4641d600299829ad464295002588299350c0b5002a79620a64d655002999620464d435a66588920a771196002999620a730885
  | 5, 0, 7 => 0xa66588560a771196002999520a64d3d5a6658829dc4646f6002999620a6b48850029996205464fa500299961433e8685a6658829c0464996002999620a770865002c8a660a464295002999520a64c7b5002cf93e0a64d435002caabe8f64d435002999620a464025002999620564d3c5002999624a6b5195002999620a715195
  | 5, 0, 8 => 0xb2ec59620a64d436002bfa6658815195002999620a5e8995002997d59350cfa500299961df464405a66588159350c99600299829933e8805002999620a77183500299a1e58829195a66729620a64d5a600299a360a771195002a79620a6f1435002999620a7013c5002c8a6658464405ad2999ca58829dc600258829c3464145
  | 5, 0, 9 => 0x2999620a7712d5002999be0a771195002999620a6a51950029964d433e8455002999620a6a9195002999620a6f07b5002999b258829195002c8a66588288850029996226829dc5002999ca0a771175aae999620a5f5436a668d82987464fa6002999620a769195ae2999620a64d196002999620a6d9935002c3a6658829195
  | 5, 0, 10 => 0x299a060a70d435ad2ab9620a64d196ae2999620a64d4360025882919128145002998298150cfa5002aba325864d435002afa6658815195a66639620a771196002999620a70519500258829933e87d50020a64d433e82c500299962498292d5002cb9622664cfa5002c8a6654829195002999620a70d195002999320a70d195
  | 5, 0, 11 => 0x29996202701435ad2999620a6b519600299961c0464405002cfa0677828fa500299962466ad435002999620a7312e500299a3e0a70d195002999be2964cfa500299829c046429500299a0a58829435a66709620a771196002bf96205629435002548299350c145002c4a6658829195002999520a64d195002b49c60a64cfa5
  | 5, 0, 12 => 0x2999620a700885b2e99a3dc364d436b3e99a3dad64d436002997799350c405002cba362064d435002999620a64d265a6658829193e8966002588299350c9e5002cf99e0a64d43500258829bc50c145002999520a64d435002999620a6f119500299a3df46f1435002998159350c295002999620a4644a5a6658829dc464336
  | 5, 0, 13 => 0xb2e99a3e58771196a668e82993464fa6002999ca0a70d195002999620a6f1435a66588199250cfa6a6658829dc47c99600299962466b5195002cfabe8c64d435002b49620a771185002a79620a64c7b5002cbabe8d64d435002999620a47c4a5002999620a765195002999520a50d19500299961ae64d435a6658829dc464996
  | 5, 0, 14 => 0x2999620a72d435002999620a4804a5a668f961d664d436002999622182919500258829b34641450020a771190a4145002c2a6658829195a66729620a6b5196002cba364250cfa5002999ba0a70d195002999620a6c51950029996244829195002999520564d435002999620a220865002999620a6e17a5002a8a360a64d435
  | 5, 0, 15 => 0x258829dc2201450029994a0a464da5002ab9621d64d435002cb961fb771195a6658829c5464996002588297a3e8145002c6a665882919500299962445dd43500299a3df45e8fa5a66588a20a64cfa6002999620a498605002999620a7717a5002999520a50c6050025877119100145a6658829dc481196002999620a5e8ce5
  | 5, 1, 0 => 0xb2e999620a70d196b3e999620a6b5196a665889a0a771196a6658829dc50d20600299961dc46440500258829cc464145002999620a464515a665891e0a64d436002999620a4644e5002999620a5f0fa500000a6658815194002999620a6ad195002999620a6cd19500299829dc464295002a79620a64d195002a7a3df464d435
  | 5, 1, 1 => 0x2999520a64d25500299a35ad64d435a668d829dc50d196002999620a77088500299962426b54350024d8299350cfa5a665882a0364d436002999620a464525a665864d193108c600299961934a8fa5002999620a465135002999620a478fa5002999620a5e8fa5002a79621e64d435002999620a775195002999620a6e9195
  | 5, 1, 2 => 0x299a31c364d435002999520a771195a6658829b3464516002999620a745195a668d82980464fa6002999620a7311950025864d433e8435a6658829c3464996002999c60a77119500258829934e8fa5a665881993508fa6002999623b8294350025882919050115002998299350c2a5002a79620a64d435b3eb49620a771196
  | 5, 1, 3 => 0x2999620a4644f500299829c5464295002999620a7c1195a66588920a5e8fa6a665889a0a600fa6002999620a6e5195a6658829c54644d600299962548291950029994a0a731435a66588f60a464fa6002cfa328150cfa5a665889a0a771436002cf9c20a64cfa500299a160a70d19500258829ad464145002c5a6658829195
  | 5, 1, 4 => 0x2cb962428c8fa500299a3e2464cfa500299a32587711950029ca665882919500299961ff5dd195002b39620a771195002999622977116500299961c5464405a66588299350cdf6002c89620a464145002999620a464115002999520a64d3c5002afa66588297a50029996225771195a66586b59350c8c6a66587fd9350c8c6
  | 5, 1, 5 => 0xa66548299350c996002999620a6ed195002a79620a50c605a66588299357d516002999620a771345002999620a71488500299962296b519500299962236b519500299a220a70d195002999520a464fa5002999620a3e8875002999620a6b5195002588299350cef5002999420a60119500299a0654829435b3ec29620a64d436
  | 5, 1, 6 => 0x299a3e586b519500299961c346440500299829433e8645002999620a75d19500299829c3464295002999620a77d19500258829954641450029994e0a64d435aa2a29620a64d436a6658829dc4646a6002b49622764cfa5a6658819ad64d436002999620564d3d5002c8a6658829195002bfa6654829195002999620564c7b5
  | 5, 1, 7 => 0x2a89a20a64d43500299a3e2d64cbf5002999620a70c885002999620a655195002bf9520a629435002999619350ccb5002c8a6658815195a6658829dc545196002999620a76d195002999622d829bc5a668d829c364d436002a79a60a64d435002afa6654829195a668f96229771196a6658829bc50c996002999620a64d595
  | 5, 1, 8 => 0x299961fb6b5195002999620a701195002999519350c40500258829433e8615002999619350ca7500299a1e58829345a6658829dc54543600299961191284050029982919128295002588159350c145002999620564d1950029996224829dc5002999620a6f1215a668f829d964d43600299829934c8fa500258829c0464145
  | 5, 1, 9 => 0x299829de64d435002999620564d435002999620a481195a66588a60a70d196002999620a2204a5002999620a721195002b39ca0a64cfa5002bc9620a464fa5002999620a6dd195002b29620a77119500299a0e0a601435002999ca2564cfa5002cb9621c64d435002999620a64d205a6658829b3464996002996b99350c295
  | 5, 1, 10 => 0xa668f9ca0a771196002999620550d195002999620a70135500299829bc50c295b0a99a3e5864d436aae999620a615436002588298b50cfa5ad2a89620a64d196a66588297a3e8996002999620a64c865
  | 6, 0, 0 => 0x2999620a64d43355800a665882993464e36002588299350cbf051800afeafa6658829196002999ba0a64cda1ed800a6658829dd64d436002999620a6e99350d800a66588299350cda60025864d433e840051800a665882993464bf6b2e999620a70d9350decfa6658829ad64d437b3e999620a7fd9350deafa66588299350c997002999620a64d5c465800a665882993368736
  | 6, 0, 1 => 0xa66588299350d0f265c00a66588d60a64cfa6002999de58828fa181800a66769620a64d436002999620a64d131cd800abe999622d829936b3e8a9620a64d433e9c00a6658829932907b6a665889a0a64d193e9c009620a64d4338c14600299961dc50d19101800a66588ca20829936002bf9fe58829433e9a999620a64d433cc9b7002af9620a64ced1ed800a663664d293e8296
  | 6, 0, 2 => 0x2af9620a7499350d800a6658829433d8606002999620a7717d50d800a66588299350c526002999620a70d193e9800a66588299350ca26002999620a64d43359800a7a999620a464fa6002999620a64d25129800a6658919b35dd436002b79620a64d714e5800a66588d9f964cfa6a66588299350cfa239c00a66588299350d1360029982980464fa0a5acfa66588299150cfa7
  | 6, 0, 3 => 0x2999620a64d43035800a6658829e264cfa6002999620a50c60039800a66588b60a3e860600299829934d4fa0a5800a66588299350d0b600299a4e58829933e9800a66588295050cfa60029996180464fa101800a66588299350d096002cfa6658829dc465aafa66588299350cad7002afa66588ca0a64d800a66588297a50cfa6002cb961fb64d433e9800a66588297e50cfa6
  | 6, 0, 4 => 0xa66588299350cfa135c00a668f7d19350cc46a668d8299350d193e9c00a6658829dc4644a6002999620a64cfa221800a6658828c41ec606002588297d50cfa051800a6658829935a5436002588299350c14045800a6658829dc50c556002cfa324c64d433e9800a66588799350cbf6002999620a5f5193e9800a665893e0a64d436002999620a64d43435800a6658829dc465166
  | 6, 0, 5 => 0x2999620a77143221800a660a64d433e8296002588299350cc4051800a66588ca0a3e8606002999620a7319350d800ab6999620a64d43600299961934d4fa101800abe99a160a601436002999ae58829931ed800a66589197750cda600299829933e8730a5a999620a70d9350c997002999620a64d19311800aba999620a64d436b3eb49620a64d193e9c00a660a64d432a4296
  | 6, 0, 6 => 0xa66588299354d433e9ed5a66588199350cfa7002999620a64d431bd800a665864d4343c366002588294336860051800a6654829dc64d436002999620a6b593465800a6658829ff64d196002999620a69543129800a660a771432ec296a6658829b364d43145c00a6658829d164d436a668d82993601433e9c00a665882919368606002999620a64d6b50da999620a77193494997
  | 6, 0, 7 => 0xa665890a0a50cfa265c00a66588299350d08600299a3e5564d433e9800a6658829934648c6002999620a64d6f2c9800a6658829932647b60029982998464fa0a5800a66588d97d4a4fa6002999619350ca9101ab7aae999620a64d43700258829ad64d43051800b16999620a64d43600258829ff64d43051800a667182993464fa6002999623a829433e9800a668f64d433e8466
  | 6, 0, 8 => 0x2999620a64d5c50d800a66588299352cfa6002999619350cfa101800a665891a0250cfa6a668d8299350cfa265c009622364d43310146a665864d4331099231c00a6658669193e8406002999620a53c99181800a66589197750cd6600299a160a70d9350d8009620a64d43230146002999620a64d22311aa8a66588299350ca9700299961933e873101800a665888d93464c46
  | 6, 0, 9 => 0x29964d43310400a5800a66588299350d0160029998e0a64d43241800a66588299350ce360029996236829dc465800a6658829803e8886002999620a64d43411a999620a64d43264557002999620a73143465800a66588d9934a4c46002cbaae588299350d800a6658771432ec406002999620a64d432fda999620a64d433e89d7002b796230829933e9800ae6999620a64d196
  | 6, 0, 10 => 0x2999620a64d4315d800a66588299348cda6002999620a64d43109a999620a64d433e8987002999621e64d43311800abe0a64d430a414600299962548299350d800abea29620a64d436002999620a7318050da999620a64d433e8917002999620a60119311a99962268299350cfa7a66588f60a64d433e9c00abe99829934642960029982993470fa0a5800a8e999620a64d436
  | 6, 0, 11 => 0x299829c564d430a5800afeaf9620a629436002999620a7c19350d800a6658829d364d19600299962428ca0a3e9a999620a64d433e8ab7002999620a6cd43181800a660a77143180296002cf9ae4c8299350d80000258829dc464145002999620a64d4d3e9a999620a771a550c9970029996211829933e9800a6658829b964d4360029997a0a50cfa171a999620a7159350c4d7
  | 6, 0, 12 => 0xa66588299350cad155c00a660a464fa180296002a29620a64d43251a999620a64d433681d7002999620a64d35311800abe5864d43100146a66588298550cfa265c00a66465dd433e829600299a3632829933e9800a66588299350c4f600258829d364d43051a99986588299350cfa7002afa665864d19101800a6658829933987b6a66649620a64d433e9c00a66688299350cfa6
  | 6, 0, 13 => 0x29996246829cc50d800a72999620a64d43600299961ff64d7750d800a6658829933cc7b600299961c564d43101800a665864d1943c406002c89620a64d43051800a665877143180406002999621764d43311800a66588297d50cfa60020a50cfa18029051800a66588299350c116002999620a64d4339d800b2e58881fb64d436002c8a665882993465800b3e4c8299350c996
  | 6, 0, 14 => 0x2b39620a64d193e9800961433e860100146002999620a771931d1800a66588a593458fa600299a1658829dc465800a6658829dc46414600299961193e860101800a6658829a164d436002999620a64d43349800a66588299350cc46002999620a7d17a3e9acfad2588299350cfa7002999620a64cc41cd800a665889593464fa600299a32587719350d8009619350d0f100146
  | 6, 0, 15 => 0x2999620a701931ed800a6658829e3464fa6002999620a3e8881cd800a66208299350c296002999c60a64d433e9800a325864d433e8146002999620a6b59350d800a6658829ff64d436002cbabe587ed9350d800a665082993601436aae999620a64d43465c00a668c96193464fa6002999620a464fa1298009620a64d19264146002999620a64d43401800a665882943368606
  | 6, 1, 0 => 0x2999b60a64d43369800a66548299350cfa6002999620a64d653e98009ba0a64d43368146002999620a731432ed800abe5882993464ed6002999620a619433e9800a665888d9350cc46a665882993494fa265c00a66588259350cfa6002999620a7319348d800a660a64d43290906002999620a64d43231800a666e82993464da6002998320a64d433e9800a66588299350cc16
  | 6, 1, 1 => 0x2999620a6b543465a999620a5dd193e8997002999622064d43101800a6658829be50cfa6002999620a50cfa0f18009620a64d4329014600299962236b59350d800a665888dff64d436002999620a50cd6181800a6688829c364d436002afa665882993221800a66588299150cfa6002b9a66588299350d800a6658829d5464fa6002999620a64d19291800a660a64d43320296
  | 6, 1, 2 => 0x2999620a6ed9350d800a66588299350cf56002999620a69d9350da999620a64d43344997002999620a7259350d800a66588299350c926a6658829dc464fa265c00a66588299350d0e6002b79620a771934e5800002999620a771195002999620a6b19350d800abe998299350c296aae999620a64d43265c00a6658829933e8316002cb961fb50cfa181800a9e58829f464d436
  | 6, 1, 3 => 0x299a360a64d43369800a665882919310606002999620a64d343e9800afe999520a64d436002afa665864d43101800a665890a0a50cda6002999620a7d99350d800a66589197750cc46002999620a74d9350d800a660a64d4343c296002999620a3e888181800a6658829c0464c46a66588560a64d43369c00a66588299350c8f6002999620a771294658009620a64d433f80e6
  | 6, 1, 4 => 0x2999620a64d141ed800a6658829dc465186002999ae5882993465800a8a999620a64c7b6002999620a464fa1958009620a659433e8106002999620a64d5f2d1800b22999620a64d436002999620a64d43379800a6658829433e866600299829433e8600a58009620a50cc4180146002999620a73143181800aa258829fb64d436a66588299350cfa0d5c00a665882993454706
  | 6, 1, 5 => 0x2999620a64d19265800b2e58909fb50cfa6002999ea0a64d313698009620a6559350c146002999620a52cfa181800a665850cfa180406a66588299350cfa271c00a668f7d19350c996a66588ca0a64d7b3e9c00a66588299350c6b6002999622564d433e9800a6658828991ec606b3e999620a64d4f3e9c009ae588299350c146a6658829dc64d431a9c00a665864d4343c406
  | 6, 1, 6 => 0x2999620a61543369800a66698299350cda600299829c364d430a5a999620a64d4338ca27002999620a77d9350d800b22999620a50d196002999620a50ce3181800a66889620a771196002999620a64cfa1e1800a668c9619350cfa6002cba35fb64d433e98009620a64d43264146002b39620a64d433e9800a6658829dc64d2e6002999620a50cbf181a999620a64d193e86a7
  | 6, 1, 7 => 0x2999620a64d43291acfa667e8299350cfa700258829934b8fa051800ac2998299350c296a6658829934f0fa265c00a6658829dc629196002999620a6f1433e9800abe588299350ced6002afa66588297d50d800a66588299350cdc600299829dc64d250a5800a6658829933e8746002999620a75d9350d800a6658829935c47b6002999ba0a64d43369800a665864d432a48c6
  | 6, 1, 8 => 0x2999620a60119265800a665882993464e06002999620a64d4322d800a6658771934944060029964d43264400a5800a6658829b35dd19600299962488299350d800a92999620a64d436a66588299350cc4075c00a665870d9350c406002999623664d29265800a6642829433e829600299a06779620a3e9a999620a64d433e8977002999621264cfa1d5800a66588294d3e8606
  | 6, 1, 9 => 0x299a325864d433a18009660a64d433e8136002999624250cfa101800a66588299347c996002999620a64d6e3e98009620a64d43398146002999620a7719353d8009620a50d1b3e8146002cb9619350cfa111800a66668299350cda600299a3e586b59350d800a660a64d43154296a66819620a50cfa265c00b2a99a3d9350cfa6002999620a64d19399800a665d9620a50cfa6
  | 6, 1, 10 => 0x2cca66587fd9350d8009620a64d4f3e81460029999e588299350d800a66588299352c556002999619350c55101a99a3e588a593464fa7002999620a64d193cd800a665882943310606a666b9620a64d43079c00ade58829934e4fa6002afa66548299350d800a6658669433e83b6002999620a64d25369800a668d64d433e8406002a8a6658829931ed800a668594a0a50cfa6
  | 6, 1, 11 => 0x2999620a50c8c181a999de58829933e8997002c8a66588159350d800a660a615433e8296002999620a5dd19369800a665886a0a64d436002999ae588299350d800a66588a5934a4fa6002999620a77119101800a66589420a64c7b6002999620a6b543181800a6658829ff50c606002999620a76d9350d8009620a64d433cc146002999620a64d35265800a6658829934187b6
  | 6, 1, 12 => 0x2999620a64cfa06d800a66588299350c996002999620a64d4333d800a665882993464cc6002999620a70193465a999620a64d51464fa7002999620a77119369800a665892a0a771196002999620a64c991cda999620a464fa2648a7002999620a6559350d800a667a64d313e8406002999622350cc4181800a6658829935d0af6a66639620a64d43369c00a6658829dc464296
  | 6, 1, 13 => 0x2999620a64d5f1ed800abe9982943180296002999a60a64d432fda999623282993464fa7afe999620a464fa265c00a6658829a464d436002999620a809193e9a999620a64d433d8997002999618550cfa101800b3e4c829933e87b6002999620a771192d18009320a64d433e8006a6658829a264d433e9c00a667a829934c4e36002c0a66588299350d8009620a7019350c146
  | 6, 1, 14 => 0x2999620a74d43181800a665890a0a50cc46002999620a72943369800002999620a715195002998299350cfa059800b3ea89620a64d436002999620a64cea1ed800a6658829c064d226002999620a64d353998009620a771931ec146a66588299350c99039e999622d829933e8997002999620a6154338d8009620a64d393e8056002999620a64d2e3e9800a665882993464726
  | 6, 1, 15 => 0x2c8a665882943181800a6658829ee464da6002999620a64d43399800a6658829932407b6a665882993464da265e99a3658829dc64d437002afa668c9619350d800a66588294346cfa6a66588ca0a64cfa265c00a66588299359cfa6002999620a64d43381a998299350cda264907002afa665850c60101800a660a64d253e8296002999620a695931ed800a668d8299350cc46
  | 6, 2, 0 => 0x2999620a781193e9800a8a588299350c086002a9a66588299350d800a66588de0a64d4360029996193494fa101800a66588920a64cfa6002aba660a64d430a5800a665850d0f180406002bf9620a6293c3e9800a660a64d43128296002999620a64d43285800a66578299350cfa60029982977464fa0a5800a6658829933e87a6002999620a64d43365800a6658829a364d436
  | 6, 2, 1 => 0x29996177464fa101800a665882919264606002999620a64d433cd800a6658829b3464fa6002998299350cd10a5800a8a588299350c14600299829dc464fa0a5800a66588299350ca56002999620a64d4f3e9800a66589197750c996002999620a64d3c369800a665864d4343cc46002998299351cfa089800a667a829934c4c46002a2a665882993465a99a365882993464fa7
  | 6, 2, 2 => 0x2999620a64d433a5800a6658771193e8406002999ba0a50cda181800a4a588299350cfa6a66588299350cfa26dc00a6658919774b8fa6ade999620a64d19311c00a66588720a64d436a665882993555193e9c00aae999619350c406002999620a61543311800a660a64cda1ec296002999619350c4a101800a668c961433e8606002588294326460051a999e6588299350cc47
  | 6, 2, 3 => 0x299961933687b101800a66588da0a614fa6002999620a64d71465800a66587edad64d436002999620a64d43331a999620a7eddc50d197a66588299350cda0cdc00a665882943290606002999620a7019350d800a66588294f464fa6a665882993545433e9c00a66588299350c58600299a065882943369800a665864d43344406002af9620a50ced181800a6658829932d06a6
  | 6, 2, 4 => 0x299829ee464fa0a5800a667a8aa0a64cfa6002999620a64d431c9800a6658829dc64c7b60029995a0a64d433e9a999620a64d433e86c7002999620a67d9350d800a665882993510fa6002999620a64d4341d800adeaf9620a64d39600258829935c5430518009620a64d5f464146002999620a64cfa1fd800a66588299350cf46002999620a64d4c3e9a999620a6cd9350c997
  | 6, 2, 5 => 0x258829935d0b4051800ade58829933e87e6002999de5882993369800a660a64d313e81a6a6658829fb601193e9c00a665882993494c46002999620a6f59350d800a66588299350c096002999620a70143465800a66588298950cfa600299a3df464cfa1ed800af2588299350cfa6002999620a64cfa0e9800a6658829b764d436002999620a7714f181800a660a50c60154296
  | 6, 2, 6 => 0x2999620a64cfa0c9800a66587b9193e84060020a64d430a414039800a665864d43430406002999620a6b593495800a6658829c864d436002b29620a64d193e9800ade58829393e8606002999620a771934f5800a6658829773e8886002999620a64d682c5abf9620a629433e899700258829933e87b051800a660a64d3c3e82960029996193474fa101800aae588299350ced6
  | 6, 2, 7 => 0xa66588559350cfa231c00afe999620a464da6a66588299350cfa1b5c00a666b9620a50c606002999620a770fa221800aa2588299350c14600299a3e0664d433e9800a6658829933e87c6002999620a771191eda999620a64d43368997002999620a5dd19311800a66588297d50cd16002a8a6658829934658009620a53cfa180146002999620a52c60155800a665850c60154406
  | 6, 2, 8 => 0x29996250829934658009619350c400500e6002a2a66588299350d800abe5887e0a64d43600299a060a50cfa0a5800af6999620a464fa6002588299350d06051800a6658829dc464c4600299961934f0fa101800abe999620a64d2e6002999620a64d4300d800b46999420a64d436b3e999620864d433e9c00a665882993465066002998299350c29021a9998e588299350cc47
  | 6, 2, 9 => 0x2c8a66588298c50d800a665864d43100086002999620a64d744ed800002999620a70d195002cf9320a7719350d800a6658829dc6b51960029964cfa1ec400a5a999620a64d43358997002999620a50c99181800a66588299350d0a6002589420a64d43051800a66588299350d146002999620a64d4317d800a66588b60a64cda6002999620a64d43239800a9e588299350cfa6
  | 6, 2, 10 => 0x2999620a64d430198009620a64d432f01460029964d43418400a5800b3e4c82993464fa6002999620a6c19350da99a3e7282993464fa7002999620a4b8fa181a999620a541433e8997a66588299350cda2b5c00a66588ca0a64cda6002999620a64d6d50d800a6681961433e8406002999620a5d5193e9800a66588299350ce46002999620a71d9350d800a6658829cc464fa6
  | 6, 2, 11 => 0xa665884e0a64d433e9c00b22999620a64d256002999620a64d432a1800a6658829e8464fa6002afa66588299353d800a665882993464ea6002588299357d430518009620a77193464146002999620a7b8fa221800a6677829933e8296002999620a64d43135800a66588d9933e8846002999622d8297a3e9800a6658829935c5436002999620a64d5f465800a668f7d19350cea6
  | 6, 2, 12 => 0x258829a564d43051800a66588294f3e8596002999620a64d2c3e9800a6658829932a47b6002999620a50ce6181acba668f9619350cda700299a160a60143369800a6658829c050cbb6002999620a69593465800a6658829193e8046a6658829cc64d43265c00a6658829ee464c46002bf9620a50cfa189800a666e8299350ca46a665882993464c4265c009620a64d433a8146
  | 6, 2, 13 => 0x2588299350c90051800b3e8a8299350cfa6002588299350ced021800a665890a0a50c996002999620a64cfa1edacbafa588299350cfa7002999d20a64d43369800a6658829934f0c46002999620a64d43395800a665882993464906002999620a64d742d1800a6677961933e8406002cb962327ed933e9800afe99829193e829600299a42588299350d800a660a64d433d8296
  | 6, 2, 14 => 0x2999620a6015f465800aa2999620a64d436a66588299350cbf265c00a660a64cc41ec296002c8a6658829dc465800a6658829433cc606a66588299350cd6295c00aca588299350cfa6002999620a53cfa181800a660a601433e818600299a360a64d43265800ade999620a771196002999620a770bb1ed800aae589320a64d436002998299350c29039800a662d829933e8296
  | 6, 2, 15 => 0x2999619350c40039800a66588b5933e8406002999621d64d433e9800a66819620a50cc46002999620a64d434198009620a64d4336c146002999620a64d3d3e9800a6658829d064d436a66588299350ce3265c00a665882993504fa6002998299350cc70a5acfa6658829dc50d197002bfa6658464fa101800a667a9620a5f4fa6002999619350cf6101800a6658829a064d436
  | 6, 3, 0 => 0xa6658829dc50d19129c00a6658829c050c606002999620a7f99350d800a667a829934c4996002588299350cfd0518008299350cda0a4146002999620a63d433e9800a665864cc41ec40600299962508299350d800a66588b60a64cbf60029982993464da0a5aafa8a588299350c997002999620a7359350d800a66588299350c986002998ca0a64cfa0a5800a66588299350c916
  | 6, 3, 1 => 0x2999620a6999350d800a6658829dc1ec606002998299350d030a5800a665864d19368406002999623264cfa101800a66588298550c996002999620a64d4f2d9800afe588298a50cda6002cba668d64d433e9800a66619620a64d436002af9620a64c7b051a999620a64d433e8347002999620a530fa181800a6658829a564d1f6a668d962208299350dc00a66588299350c4b6
  | 6, 3, 2 => 0x2999620a66cfa1ed800a6658829933287b600299962465dcfa1ed800a66589060a64d436002999620a64d7b3e9800a66779620a64cc46002cba6658829dc465a999620a5f5433e899700299a3df47719350d800a66588299350cbc6002999620a715931ed800b3e4c8299350cfa60025864d4336840051a99a3e728299350cfa7002999620a64d43415800a6658829ad464fa6
  | 6, 3, 3 => 0x299a158050cfa101800aaa999620a64d436002999620a64d4f155800b22999620a64d3c6a66588299350cc4265c00afe999620a3e8886a8a999620a64d43369c009620a3e87b18014600299a3df464d193e9800a66588299350cd76002999620a64d433a98009620a7719350c146002af9aa588299350daafa668d9620a64d437002999620a64d5f50d800a6658829dc64d196
  | 6, 3, 4 => 0x2cb961fb64d43369acfa668f829dc64d437a665e9620a64d193e9e999620a6b59350c997a6658829ff64d43265c00afe999620a731436002999ee588299350d8009620a64d193e8146002bfa665882919311800002999620a4644a500299829b364d430a5800a6658829a564d436002999620a64d432a9800b3e99a319350cfa6aa2999620a64d43029c00a3df464d433e8146
  | 6, 3, 5 => 0x2999620a50c6017d800002999520a64d435002999620864d433e9800a66588299350ce16002b1a66588299350d800a8a999620a50c60600258829dc50d19051a999622364d433109970029996236771934a5800a665882993494996002999620a64d43445800a66588299350c906002999622d82993311800a668d8299350ce96002998299350cc60a5800a66819620a4d0fa6
  | 6, 3, 6 => 0xa66588299350cc42b5c00a66588ca0a64cc46002bf8298a50cfa0a5800a66709620a64cfa6002999620a5dd19265800a6658829d664d436002999620a64d4336d800a66588299350cf26002999620a64cda221800a6658829dc601196002588298a50cfa011800a66588299350cdd6b3e99a3e0a64d193e9c00a66588820a64c7b600299961b364d43101800a65dc64d43100296
  | 6, 3, 7 => 0x25882980464fa051800a668ca065850cfa6002999620a77119265800a660a7759350c296002999620a7711945d800a66588299350cfd6002998299350cda075800a660a64d433682960019350cfa10029051800961fb64d433e8016002999622f64d43311800b22999620a464fa6002999622764d193e9ab5a66588299350cda70029964d193e8400a58009623664d293e8146
  | 6, 3, 8 => 0xa668c9619350d193e9c00a665864d4336840600299a160a60143311800a665882993518fa6002999ea0a64cfa205800a6658829433e8636002afa66588294f181a999620a74d9350c997002bf9618a50cfa101aaba667a9620a64d437002999620a64d43441800a6658829dc64d356002999620a5c543181800a66588295f464606002afa6658829931ed800a6658829193e85a6
  | 6, 3, 9 => 0xa66588299350d06075eb4a66588a60a64cfa7002999620a64d4330d8009620a64d353e8146002bba6658829934ed800a6658829dc64c736a668d96242829433e9e999620a7edc364d437002afa6658829934f5ac8a66588299350c997002999620a64d0f1ed800a660a64d43358296aae99a3e588299350de99962208299350c3470029996246829dc465800a66588299350cce6
  | 6, 3, 10 => 0x29e9620a50cfa179800a665864d43358406002588299350ca9051800a668f7d19350cfa600299a3277961933e9800a6658828fa1ec606002999620a64d192a5800a660a64d4341820600299a2e588299350da99962148299350cfa7002999620a5d0b4181800a66588420a64cfa6002c8afe999620a465800a6658829dc64d436002999620a64d4314d800b2dfb64d433e8296
  | 6, 3, 11 => 0xa66588299357d191bdc009620a771432ec146a665882993549433e9c00a665864d4342440600299962498299350d800a6658829c8615436a668c9619350cfa265c009620a64d433e8146002999620a771192ed800a66588299350c8d600299829933e8880a5800aa2999620a50c606002999620a7b919265800a6658829c050cb8600258829933e873051800a665882993464fa6
  | 6, 3, 12 => 0x2999619350d0d101a999ba0a64d433689970020a64d4331029051800b2258829d264d436002999620a7119350d800a66588299358d436002cfabe4c8299350d800a660a7319350c296002999620a79d933e9800a66588299350c496002999620a77143465800a665864d4342c406002999620a50d06181800a660a64d19310296002999620a64d43409800b3e0a64d433e82d6
  | 6, 3, 13 => 0x299829932647b0a5800afe588298a50cc46002999620a64d4325d800a66819ae58829436002999620a70d931ed800a6658829193e847600299961933e888101800a76999620a64d436002999620a64d223e9800a66588297d50cda60029b9619350cfa0fd800a66589420a50c606002999620a64d682d1aaf9620a64d433b4997002999620a64d3c265800002999620a6f1435
  | 6, 3, 14 => 0x299a065882943265800a660a64d432fc296002af9620a64d19051800a665889d9350cfa6002999620a73d9350d800a659350cfa100296002999620a621193e98009619350cc410014600299961cc64d43101800a66588294f2d8606002999620a7a9193e9800a66588299350cfc6a665882a0164d193e9c00a665864d19310406002999623664d293e9800a6658829dc749196
  | 6, 3, 15 => 0xa8a999620a64d43311c00a66588299347cfa6002999620a57d43181800a6658829dc46460600299961932647b101800a665893a0a64d43600299a360a64cfa1ed800a667a9460a64cfa6002999620a5dd2e3e9800a660a64d4338c29600299962467717750d800a665890a0a3e87b6002998299350d040a5800b3e4c829433e8606002999620264d43311800a665882980464fa6
  | 6, 4, 0 => 0x2589197750cfa051800a66588299350c4c6ad2999ea58829933e9c00a66588294f180556002999620a64d65369800a665864d432fc406002999de6b9620a64d800a665891977464fa600258829c564d43051800a66839620a64d4360029996236805933e9800a6658829433a8606002999620a64c7b1558009620a77143180146002999620a7718d50d800a6658829c564d196
  | 6, 4, 1 => 0x2999620a50c90181800a66779620a64c996002c8abe999620a465800b1e999620a64d436002999620a665433e9a999ae588299350c997002999620a7619350dacfa667282993464fa7002cb961fb64d433118009620a464fa180146002999620a64d4e3e9800a6658829934d4fa6002999619350ce3101800a6658829a550c606b3ebd9620a64d433e9c00a667d8299350cfa6
  | 6, 4, 2 => 0x2999620a64cc4221800afe58829d3629436002999620f50cfa169800a665882993599436002998297d50cfa0a5800a665882993545196002999620a64cfa1cd800a6658815dc64d436002999620a46499229800a6658829dc50cad6002999620a64d43121800a665864d433e8276002999620a64d432a5800a6658829935bcb46002999620a50d11181a999620a64d433e81e7
  | 6, 4, 3 => 0x2999622082993465800a6658829b264d436002bfa665882919265800a66588ae0a64cfa6002999620a71580465800a6658829dc50cbb600299a160a50cfa195800a6658829a264d436a66588299350cfa1b9c00a665882943374606002999624650cfa1a5800a66588299350cfa6002999620a614fa1ed800a665882a0564d436002999620a669193e9800a665882919448fa6
  | 6, 4, 4 => 0xa6658829dc64d43075c00a660a6b59350c29600299829ff64d430a5a999622482993464fa7002999620a601353e9800a660a50cda180296002999617d50cfa101800ade759620a64cfa6a6658829934b8fa265c00a66588b60a64c996002999620a64d5e465800962208299350c146002999620a661193e9800b22bf9620a629436002998299350cc40a5800a665888d9350ca96
  | 6, 4, 5 => 0xa665882993464fa075c00abe999620a64d196002999620a64d1c3e9800a6658829dc50c596002999620a64d430dd800a665864d43310406002999ba508299350d800a662364d43310296002afa668f7d19350d800a660a64d43230296002999620a7017750da999620a64d4f464fa7a66629620a64d433e9c00abe999620a1ec606002999620a50cfa065800a6658829193e8736
  | 6, 4, 6 => 0x2999820a64cfa1dd800a668c9619350cda6a6658829c364d43129c00a66588299350c546a66588299350ce6265c00a66586b59350c40600299961ff64d43101800a6658829dc64d366a667296229829933e9c00abe588299350c146002999620a6e57d50da999620a64d553e8897002999623282993265800a665850cda180406002999620a64d7350d800a6658829f4771196
  | 6, 4, 7 => 0x2999624a6b59350d800a6658829dc6747b6ad2999620a64d19369c00a6658829c564d436002999620a64d1943dacfa668d8299350cfa7002999620a6bd9350d800a66588299350cd46002999620a64d243e9800a6658829dc50c606002999619350c8c101800a66588294318053600299962318299350d800a66588299350ce86002999620a64d433dda999620a64d5450cfa7
  | 6, 4, 8 => 0x2999620a464fa181800aae999620a64c7b6002999622e64d433e9a999620a64d433cc997002999620a64c7b129800a66588299b50cfa6002999620a64d43329800a665882993594bf600000a6658829b34656999620a64d4f3e899700299962465dd433e9800a668f7d1433e860600000a660a771190a5400a6658829bc50cda6002588299350d0f051800a6658829c0464fa6
  | 6, 4, 9 => 0x2999620a77131465800abe999620a601196002999620a64cd11ed800a66588299350c2b6002999620a64d4326d800abe9964d43100296a665c9620a7719350dc00a66588299350cee6002999620a64d43009acfa66728299350cfa700258829433e860051800a660a74d9350c296002afa66588d9934a58009620a64d430500c600299a160a60143265800a66688299350cc46
  | 6, 4, 10 => 0x299961d364d43101a999620a64d43398a170029964d4343c400a5800a6658829935b8da60029da665882943181a999620a7019350c997002999620a64d5150d800a6658829433e85d6002999620a7717950d800b22998299350c296002999620a71543465800a6658829933e8396002b7a6658829853e9800a66588297d50cc46002999619350d0e10180000299961dc464405
  | 6, 4, 11 => 0x29982993464990a58009620a70d9350c146002999620a64d43335800a6658829d464d436002afa6658829934d5800a65433e860100296a66588560a7719350dc00ade58829934e4da600299962208299350d800a6658829c364d196002999620a5e5193e9800a6658829dc64d4a6002b49620a64d393e9800a66588159350cfa600299962364a4fa181acfa66588298550cfa7
  | 6, 4, 12 => 0x2999620a64d43321a99962248299350cfa700299a360a7719350d8009620a7719349414600299a319350cfa0a58008299350c990a414600299a160a60143399800a6658829e950cfa6002999620a64d233e9800a66588299357d256002999620e829433e9800abe588299350c0e6002999620a64d5e50d800a665890a0a77143600000a66588297a3e9400b22999619350c406
  | 6, 4, 13 => 0x299a360a64d193e980096242829433e8146002af8299350ced0a5800afe588298a50c996002999620a5dd5f465800abe999620a64c736002999620a1ec60155800a665882993594c460029996242829193e9ab4a66729620a64cfa7002999620a64d43269a999621582993464fa700299a1e588299350d800afe999620a4b8fa6a665882993464fa1bde999620a7e193464fa7
  | 6, 4, 14 => 0x2999620a64d5d465800a66588294e3e8606002999620a4d4fa181800a665882993464556a66588299350cda1a9c009619350c99100146002999620a6f943311800a66588299355d1960028d8299350cfa051800a660a64d43290296a66588299350cfa075c00a66589264282943600299961934a4fa0c1800abe999620a64d436a66588299350cf6269c00a665864d19264406
  | 6, 4, 15 => 0x2cfa66508299350d800a66588299350d0f6002af9619350ced101800a665864d43370406002999b99350cda1018009620a64c7b0500e6002c3a66588299350d800a66588559350c8c6002999ea0a771934c5800a66588299350c936002588299350c55051800a66588299360cfa6002bfa66588159350d800002999620a770885002999620a7715f465800a665877d9350c406
  | 6, 5, 0 => 0x2ab9620a64d43361acfa665882977464fa7002999620a64d43031800a6658828fa1cc606002999620a7718550da99a360a64d8750cfa7002999620a7cd9350d800a665864d43290406002999620a7699350d800a6658829bc50cbf6002999620a64d2e369800a6658829934d8fa600000a9e588299350d400a6658829cc50cb96ad2999620a64d43369c00a6658829432a4606
  | 6, 5, 1 => 0x2999620a771193b5800a6658829aa64d4360029982943310600a5800a665882985464fa6002b7829934e4fa0a5800b2e587ed9350c996002999b2588299350d800002999620a73119500299a0658828fa1ed800a6658829193e85c6002588299350cc5051ad2a665882993464fa70027a829934c4fa051800a6658829934fcfa6002999620a50cfa181800a6658829931ec086
  | 6, 5, 2 => 0x2999620a64c99221a999620a64d19310a97a66588299357d19265c00a666b8299350c296a66949620a64d433e9c00a6658829dc64c856002999620a6a59350d8009620a464fa0501060029996226829933e9800a66728299345cfa60029a8299350cfa0a1800a6658829934b8d6600299829934187b0a58009620a615433e8146002999620a7718c50d800a66588295050c996
  | 6, 5, 3 => 0x2999620a64d4f369800a666f82993464fa6002999620a70d9350d800a664c829c364d436002a0a66588299350d800a665850cc4180406002afa66589197750d800a5a588299350cfa6002a7a66588299350d800ade5864d393e8406002bfa6658829c050d800a667282980464fa6b3e999620a649433e9c00a6658829ee57d19600299a02588299350da999620a64d7150c997
  | 6, 5, 4 => 0x2998299350cfa0f9800a6658829f164d256002b0a66588299350d800a665882943180546002999620a64d2d3e9800a666b9619350c4060029996a5864d433e9800abe5882943180146a6658829dc64d43231c00a6658829dc64d256002999620a64d432d9800a660a64d4326429600299a325864d43311800b22999520a64d436002afa665882919181aa8a66588299350d197
  | 6, 5, 5 => 0x299a360a64d433e9800b3e819320a50cfa60025882993494fa051800a665864d433108c6002999620a5f5293e9800a6658829dc5dd19600299829934b8fa0a5a999620a64d193e88c70029996242829433e9800a6658829c550c606002999620a6799350da999ea5882993464c47002999620a6f143311ab4a665882993464c47002999620a64cfa08d800a665882993528fa6
  | 6, 5, 6 => 0x2999620a64c7b039800a665882993575436002afa66588159350d800a66588299350cec6002999620a64d4334d800a6658829dc495196aa2999620a64d43265c00a66588299350c556a66639620a7719350dc00ab2999620a64d436002999620a64d5750d800a6658829c164d436002999620a70d43465aaba66588da0a64d437002999620a64cf61ed800a665864d43264406
  | 6, 5, 7 => 0x2998299350ce60a5800aae588299350c146a66639620a64d193e9c009620a64d431281460025882d9350cfa049800a6658829f177119600299961934b8fa101a999620a64d43418997002999620a64d433418009620a5dd193e8146002aba665882993465800a6658829934644a6aae999620a64d6f50dc00a6658829433b8606a66638299350cfa241c00b2e587ed9350cf36
  | 6, 5, 8 => 0x2999620a615433e9800a660a64d4f3e829600258829933687b051aafa66588299350c1d70029996223829dc465800b3e779320a64cfa6002b79620a64d39311800a66588299350c346002c4a66588299350d8009620a64d43344146002999620a64d433158009620a771193e8146002999ea0a64d313e9800a6658829dc695436002999620a64d19345a99962508299350c997
  | 6, 5, 9 => 0xa66588299357d43265e999620a77193464997002cf9320a64d433d9800a6658829dc559436002999620a64d433e5800a66585dd433e82e60029996229829dc465800a66588297d50c996a8a588299350cfa251c00002999620a6b5195002999624c829dc465800a6658829193e8106002999619350ce6101800a660a64d433cc296002999620a464fa1a5800a66588820a50c606
  | 6, 5, 10 => 0x2999620a785933e9800a666f8299350cfa6002a79620a64d43369800a665864d433cc406002999620a64cfa215800afe999620a57d196002999623c829dc50d800a66588299357cb06002bea6658829193e9a999620a64d433a8997002999619353cfa101800a6685829803e87b6002999ca0a601433e9800a66588299350c216002999620a7b9dc465800a66588d9934a4d16
  | 6, 5, 11 => 0xa665882a067719350dc00a6658829934b8c46ad2999620a64d43311c00a6658829cc464da6002999620a641193e98009620a50c6015414600258829ee464fa051800a665864d493e8386002999620a771934f1800a668f829c364d436002999620a46460155800a665882993220726a66709620a64d193e9c00a66588299350cf8600299829c064d430a5800abe999620a50c606
  | 6, 5, 12 => 0x299962428820a50d800a665882943448556002caabe588299350d8009620a64d3c3e8146002588299346414039800a6658829dc494bb6002998299850cfa091800a66587019350c406aeaaba66588299350dc00a6658829b364c7b6002999620a64d253e9a999620a64d433e895700299829dc64c7b0a5800a66588294343c606002999620a670fa1ed800a6658829933e8766
  | 6, 5, 13 => 0x2aba66588299350d800a665882993464086002999620a64d67311800a66588299350c4a60020a64cfa1ec29051800a6658829e6464fa6a6658829dc64d430cdc00a665882977464fa6ad29996236829933e9c00a668d8820a64d4360029996252829193e9a999620a64d43344a67002999620a50cfa16d800a66819620a771436a665882a0664d193e9c00a6658829dc675436
  | 6, 5, 14 => 0x2999619350cc40cd800a6658829bc64d436a665882993464fa0cde999620a64d433e8927002bf9620a628fa1ed800a66588299350cd16002819620a50cfa051800a6658829dc464fa6b3ecbabe588299350dc00b2e99961ff64d436aae999620a64d434a5c00a66819620a464fa6a66639620a64d433e9c009620a64d4305008600000b22999620a465400a6658771931ec406
  | 6, 5, 15 => 0x2cba2a5864d433e9800a66588299350ca06b3e9996232829933e9c00abe99a360a64d4360020a64d4341829051800a6658829933687b6002999620a64d4f311800961933e87b100146a66588299350cfa259c00a86999620a64d436a66588299350cfa23dc00a66588299350ceb6002999620a7c5193e9800abe9996242829436002999e258829933e9800a660a64d19418296
  | 6, 6, 0 => 0xa66729620a64d19311c00a66588299356919600299962295dd193e9800a6658829dc494606002999620a50cb6181800a660a50c9918029600299a1a588299350d800a6658829e450cfa6002999de58829dc64d800a6658829434644a6002999ea58829dc465800a66588294f368606002999620a649433e9800a6658829c350c606002b4a6658829dc465800a8a998299350c296
  | 6, 6, 1 => 0x2779620a64cfa051800a6658829c264d436002999622d82993339800a6658829933587b6002999621d64d43369800a66588298e464fa6002a2a665864d43101800a66588299350c71600299a326b9619350da999620a7719350c99700299962148299350d800a6658829ca50cfa600299a3e58829dc465800a66588299350c566002999620a64d131edacba665882980464fa7
  | 6, 6, 2 => 0x2998299357d190a5a999620a64d193e8997002999620a64d43431800a66979620a50cfa6002cb961fb64cfa1ed800a660d64d433e8266002999614326460101800a665882993474fa6002999619350d0a101800a6658829d964d436002999620a69543229800a668d829433e8606a668f7d19350cfa265c00abe999ea0a64d316002a79620a64d432fd800afe999620a771196
  | 6, 6, 3 => 0x2bf9620a464fa0518009620a64d433d814600299a3e2d7d1933e9800a66588299350cc96a66588d20a64d433e9e999620664d7750cfa7002afa66588298550d800a665882993464f66002999620a64d5b465acfa66748299350cfa700299a325864d43265800a665882943180556002999622d829dc64d800a6658829ee464fa6a66709620a64d433e9c00a660a64d7150c296
  | 6, 6, 4 => 0xa66588b20a64d433e9c00a6658829933e8826002999ea0a4c4fa181800a665864d7150c406002999619357d191018009620a64d430500e6002588b60a64cfa051800a6658829ed464fa6002999620a771192c1800b3e4c8299350cda6002999620a64d3c3e9800a6658829934640e60025882993468fa051800a6672829934c4fa6a6658829dc50d19265c00a665882993520fa6
  | 6, 6, 5 => 0x2b49620a64d183e9800a6658829854c4fa6002999620a674fa1cd800a665882993561196002998294f3e8600a5800a66588299350c08600299962466b59350d800a665890a0a4b4fa6b3e99a3e0a64d433d9e999620a64d433e81c700299829933e87b0a58009620a64cc41ec146002999620a731931ed800a660a64d742d0296a6658829dc64d432b5c00a66588ca0a771936
  | 6, 6, 6 => 0xb2e99a3e587719350dc00a6685829dc601436002998299350d060a5800a665864cfa1ec40600299a3642829433e9800a6658829935d125600299961935d0b4101800a66658299350cda60025882993464da05180096232829933e8146b3e999620a64d423e9e999620a601193e8997002a8a660a64d430a5800a66819620a50cfa6002af9620a64d7050da999620a64d193e8ad7
  | 6, 6, 7 => 0x2a8a665864d43101800a6658829b164d43600299962448299350d800a66588299338c7b6002b79620a64d39265800a66508299350c296002998299350d06369a999620a64d433101f7002999614f3e860101800a6658829935cd3c6002999620a64cbf1ed800a6658829432ec4a6002a79620a64d43311aafa66588299350c8c7a66588299347cfa265c00abe999620a64d256
  | 6, 6, 8 => 0xabe9998e588299350dc00a666e829c364d436002999619350d061018009620a64d453e80f6002999620a64d43299acfa66588d60a64cfa7002858298050cfa051a999ca588299350cc47002bf96240829433e9800abe999620a5dd196a6658829934d4fa265ed0a66588299350cfa7002999620a64d5a50d800a66588a57750cfa6b2e99a3e5864d193e9c00a668582980464fa6
  | 6, 6, 9 => 0xa66588299350cfa265c00a660a77193464296a667296236829933e9c00a66588299464d436002999620a464fa229800a66588599350cc46002c2a66588299350da999620a80193464fa7002afa6658829dc465800a660a64d43414296002999620a494fa181800a66589419350c406002999de58829933e9800a6658829dc5d1196002999620a64d5f221800a66588299350c1e6
  | 6, 6, 10 => 0x2cf9319350cfa101800aae999620a50c606002999620a64d1a3e9800a66588297d3e87b6002999620a50c60129800afe999620a464fa6002999620a64d433d9800a66588860a64d43600258829b364d43051800a660a64d433a8296002999620a64d5b50da999620a771432ec9970020a7719350c29051800a6658829dc64d2f6002999620a6cd93465800a660a64d5f50c296
  | 6, 6, 11 => 0x2999620a70d93495800a6658829933107b6002999620a715193e9800aa2588299350ced6002999619357d43101800a66588294334460600299961dc64d19101800a6658829dc50cb06002a89620a64d4330980082993464fa0a4146002bf9620a7718a50d800a66588299350c0e6002999622d829933e9800a660a6959350c296002999620a64d2e265800a66588899350cc46
  | 6, 6, 12 => 0x2999620a7fd931ed800a660a64d43368906002999620a64d43389800a667a829854c4fa6002bf9620a629193e9800a6658828da1ec606002999620a53cc4181800a66588299350cc76002999620a7eddc4658009620a64d432d4146002af9620a64d4327d800a660a64d43240296002999ca58829dc465800a6658829a8464fa6002999619350cea101800961dc64d43100146
  | 6, 6, 13 => 0x2999622364cc41ed800b26999620a464fa6002999620a64c8c1ed800a6685829804d4fa6002999620a64d1936980096193464fa100146a66588299350cfa2b5c00a66588ca0a64cfa6002999620a64d55225800abe999620a7b919600299961a564d43101aafa665882993464997002999620a64d5850d800a6658829ad64c7b600299a3df464d43369800a66588299750cfa6
  | 6, 6, 14 => 0xa6658829c0465400a66588f99350cfa6002999620a7718250d800a6658829dc70d196a6658829c564d43265c00ac6999619350c406002afa6658829934f1800a666e9620a771196002999619350c90101a999620a64d433e8a17002999620a64d433fd800a665882993551436002999620a64d7a3e9800a6658829dc4e5196002588299350cda051800b1a999620a64d436
  | 6, 6, 15 => 0x299a1e819620a50d800a66858298050cfa6b3e99a3e0a64d43369c00abe99829931ec296002999620a64d19359800a665b64d433e83d6002999620a64d4340daafa665882a0664d437a66588299350cfa295c00a66588299350c0a6002cb961fb7719350da999620a64d43368af7002999620a64d4f265800a6658829934e0fa6002999620a64d4a129800a6658829fd64d436
  | 6, 7, 0 => 0xa665882a0064d433e9c00a66528299350cda6002afa66819620a50d800b3e4c8299350cc460029964d43368400a5800a665f9620a64cfa6002999620a77193221800a66588620a64d436002bfa6658829353e9800a665882943324606002cb961fb64d193e9800a6658829433e8256002999623664d29369800a665882982464fa6002588299350cd6051800a66738299350cfa6
  | 6, 7, 1 => 0x258829933e888051800a660a3e87b180296002999620a6ad9350d800a6658829b364d436002b7a66588297d3e9800a660a7719350c296002999620a671433e98009620a64d430500d6002999620a50cfa0bd800a7e58829933e8796002588294318014039800abe99961931ec406002999620a64d4301d800a6658829d364c7b6002999620a4f0fa181800a665882980464da6
  | 6, 7, 2 => 0x2997d19350cfa0558009620a64d19310146002999619343c7b101800a6658829cc64d196b3e999620a5f5433e9e999620a67d9350cfa700299a1658829c050d800a66588299350cc66a66588820a64d43265c00a665882943180086002999620a64d43139800a6658829f46f1436002c8a6658829931ed800a66588299350cfb6002999620a64cde1ed800002999620564d435
  | 6, 7, 3 => 0x299960fa1ec60101800a665882993508fa6002998299350d020a5800a66588299350cb56002afa66779620a64d800a6658829934646f600299961dc64d431018008299350cfa0a4146002999620a64d43301800a6658829934d4da600258829cc64d43051800a6658829ef64d436002999620a64d2f3e9800a66588299350c516002999620a77119221800a660a64d193e8296
  | 6, 7, 4 => 0xa665864d193e8406a6658829f964d193e9c00a665882993585436002999619350cfa05d800a6658829e5464fa600299a3df464d432fd800a668c961933e87b6002bf9620a629433e98009620a64c991ec14600299a160a7158050d800a6658829b350d19600299829dc50d190a5a999ba638299350cfa70029982943418600a5800b22999620a64d3d6
  | 7, 0, 0 => 0x2998299350cfa0a4147002a2a66588299350cfa7002afa665891a0a64d437a66588299350cfa2d0998002999624c829933e87b7002999620a601433e8607002999620a64d434a4da7002999620a64d433e8627a66588299350cfa3689980029996223829933e87b700000a66588299350cda6000009619350cfa100146002999620a64d7950cfa7002588299350d313e8147a66588299350cfa264298002afa66588299350c997
  | 7, 0, 1 => 0x299a165864d433e8407002999619350cfa100147002999620a64d433e85e7002999620a7ed9350c99700000b2e587ed9350cfa6002999620a64d5550c997002bfa66588298a50cfa700299962368297d50cfa7002999620a64d433e8707002999620a50cfa26460700000a66588299350cd66002999620a64d43310b17002999620a7b9933e87b7002999620a64d4326494700299962428299350cfa700299a160a64d433e8297
  | 7, 0, 2 => 0x29998258829933e87b7002999620a64d433e85c700000a665882993464c46002b5a66588299350cfa7002999ba588299350c997b3e999620a64d7750cfa8002999620a50d123e8607002999620a64d7150cfa700000a6658829933e8886002999620a64d434e4997002999620a64d5f464fa7002afa66588299350cbb7002999619350cfa10036700299962368299350cc470029996246829433e8607002999620a7d19350cfa7
  | 7, 0, 3 => 0x2999620a64d434c4fa7002999620a64d193e8ed700000a6658829932647b6002999620a64d743e8b47a66588560a64d433e8998002999620a50cfa2ec607002588299350cfa050107002cba66587ed9350cfa7002998299350d293e8297002999620a7719350ced7002999620a64d8550cfa700000a660a64d433e8296002999620a64d8a50cda7000009620a64d43310146002cf9624c8299350cfa700000a6658829cc64d436
  | 7, 0, 4 => 0x2999ea58829933e87b7002999620a64d433e82e700000a66588299350ce36002999620a64d433e8be7002999619350d293e8407002afa66588299350c607002a8a66588299350cfa700299996588299350cfa700000a66588299350cbf6002999621b8299350cfa7002588299350cfa3b4147002998299350cfa0a42270025882e0a64d433e814700000a665864d433e8406002999620a7e59350cfa7002999620a64d8c50cfa7
  | 7, 0, 5 => 0x2999620a64d77464fa7002999620a64d43368297002999620a7719350d257002999620a64d6c50cfa7002999620a64d434c0fa7002999620a64d43368407002bfa6658829933e87b7002999620a771935dd43700299962508299350cfa700299a3e58829933e87b7002999620a50cfa18059700299a16588299350cc47002999620a64d43310147002999620a64d6450cfa7002999620a64d43418fa7002999620a64d433e8b87
  | 7, 0, 6 => 0x29996223829dc64d437a66588299350cfa31099800000a66588299350cc460029996193629433e8407002999620a64d433e8ea700258829dc64d433e8147002999620a64d43368b47002999620a64d5f50cfa7002999620a7c99350cfa7002999620a77193464fa700299a3e0a7d19350cfa7a66588299350cfa2647b800000a66588297d50cfa6002999620a7c5dc64d43700258829935dd433e81470029982993629433e8297
  | 7, 0, 7 => 0xa66588299350cfa2648c800000a665888d9350cc4600299a3e587d19350cfa7002d1a66588299350cfa7002afa6658829f464d43700000a66588299350c8c6002999620a64d433e8907002999622382993464fa700000a6658829ad64d436002999624c829dc64d43700000a6658829ff64d436002999620a64d433e8107002999620a64d433e8697002999620a6959350cfa7002999620a64d434a4c4700000a665882943368606
  | 7, 0, 8 => 0x2998299350cfa100297a668d9620a7ed9350cfa8002999622982993464fa7002589320a64d433e8147002b7a667a9620a64cfa7002bea66588299350cfa70029996236829934a4fa7002999624c82993464fa7002999620a64d433e8ed700299a3e588299350cea7002999620a7b9dc64d437002999620b8299350cfa7002999ea0a64d434c4fa7002999620a64d433e8c270025888e0a64d433e8147002cfa66588299350c997
  | 7, 0, 9 => 0x2999620a771195002999620a7d1433e8607002998299350cfa368297002999620d8299350cfa7002999620a7319350cda7a66639620a64d433e8998002999620a64d9050cfa7002999620a50cfa1805e7002999623c8299350cfa7002999621e8299350cfa700258829ee64d433e814700000abe998299350c296b3e999ea588299350cfa8002999620a64d43180557002999620a7b993464fa7002999620a64d5650cfa7
  | 7, 0, 10 => 0x2999620a64d7750cfa7002999620a50cfa1805c700299962528299350cfa7002999620a64d8a50cc4700299a2a588299350cfa7002999619350cfa10029700000abe999619350c406002afa665882993631437002afa66588299350d31700299a62588299350cfa700000a6658829d364d436002998299350cfa2d0297002afa6658829933e87b7002999620a64d743e87b7b3e999620a64d43500fa8b3e99a3e588299350cfa8
  | 7, 0, 11 => 0x2999620a7719350cfa700000a665864d4343c40600299962368299350c997002999620a64d43494fa7002999619350cfa2d040700299962128299350cfa700299a06588299350cfa7002999620a6759350cfa700000b22999620a64d43600299962178299350cfa70029aa66588299350cfa7002999620a64d43368bf700000a660a50cfa180296ade999620a64d433e8998002999620a7999350cfa7002999619350cfa368407
  | 7, 0, 12 => 0x299962238299350cfa7b2e999620a64d8050cfa8002999620a7b19350cfa700000a668c9619350cfa6000009620a64d43264146002999ea58829dc64d437002999620a5dd43464fa7002999620a7ed933e87b700000a66588299346499600000a665850cfa180406002999620a50d313e8607002999620a7c59350cfa7002afa66589420a64d437002999620a64d7150d397002999620a64d6050cfa7002999620a64d433e8b27
  | 7, 0, 13 => 0x2999620a64d433687b7002bfa6658829dc64d437002999620a64d43310407002999ba58829933e87b700000a66588299350ca460027a9620a64d433e8147002999624c8299350cfa7002999620a64d8e50cfa7002999ea5882993464fa700000abe588299350ced6002999620a64d393e87b700000a666e8299350cda6002999620a77143464fa700299a3e58829dc64d437002b4a665882993464fa7002999620a64d434acfa7
  | 7, 0, 14 => 0x299a16588299350c997002bf9620a64d433e8147002999620a64d43264147002999620a64d6250cfa7002bfa665882993464fa7002999620a64d43368c47002999620a7b99350cfa70028f9620a64d433e8147002999620a64d434ccfa7002999620a64d43310297002999620f8299350cfa7b2e999620a64d433e899800299a3e5882993464fa7002999620a74d9362943700299962298299350cfa7002999620a64d433e8897
  | 7, 0, 15 => 0x299982588299350cfa7a665882993601433e8998002998299350cfa0a428700000a666b9620a64d436002999620a64d434a0fa7002999620a64d193e8b07002999620a7b943464fa700000a665882943310606a66588299350d193e899800000ade58829934e4fa600299962308299350cfa7002afa66588299350ced7002999620a7b59350cfa700299962468297750cfa7002d1abe999620a64d437002999620a64d43310b47
  | 7, 1, 0 => 0x2999620a64d434a4997002999620a771433e8bb7b56cfa66588299350cfa8002999620a7dd9350cfa7b3e999620a7ed9350cfa8002999620a64d433e86a70029fa6658829933e87b700000a66588299350c996002a6a66588299350cfa7002998299350cfa1ec29700299a16588299350ce67002999619350cfa1003b7002999620a50cfa3b4607002999620a64d433e8a97002999620a64d434f0fa7002d4a66588299350cfa7
  | 7, 1, 1 => 0x299a3e588299350cfa7002999620a64d4750cfa7002999620a64d433e88a7002afa6658829dc64d437a665891a0a64d433e8998002999619350cfa1ec407b3e999620a64d434e4fa8002999620a771935d1437002999ea588299350cfa7002b7a66588299350cda700000a6658829934b8fa6002b4a66588299350cfa7002998299350cfa310297002afa6658829935dd437002b7a6658829934e4fa700299a160a64d8050cfa7
  | 7, 1, 2 => 0x2cca66588299350cfa7002afa665888e0a64d437002999de588299350cfa7002cfa6658829933e87b7002999620a64d433e800700000a66588299350ce66002af9620a64d433e8147002bfa66588299350cfa7002999620a5dd433e860700258829935d1433e8147002afa665882993464fa7002999620a64d43310bf7002999620a64d74464fa7002999619350cfa310407002999620a7e99350cfa7002999620a64d43500fa7
  | 7, 1, 3 => 0x2999620a64d433e8207002bf9620a64d8a50cfa7002999620a64d8a50c99700000a66588299350cf3600299a12588299350cfa7002999620a7eddc64d437002999621f8299350cfa700000a66588299353cfa6002999620a6a19350cfa700299962388299350cfa7002afa66589320a64d437002999620a7159350cfa7002999620a64d433e83f7002999620a64d433e82d7002999620a771433e8607a66588299350cfa2ec998
  | 7, 1, 4 => 0x2999ba58829dc64d437002999620a64d433107b7002b7a660a64d433e829700258829fb64d433e81470029996223829433e8607002999620a7719350d397002999622d8299350cfa7002999620a7ed93464fa7002c9a66588299350cfa7002999ca5882993464fa7002cba66588299350cda7002afa6658829ee64d437002bfa665882943464fa7a66588299350d193e8608002999620a64d433e8b07002999620a64d43368a47
  | 7, 1, 5 => 0x2b7a665864d433e840700299962208299350cfa7002999620a64d8250cfa7002999620a64d43464da7002999620a64d433e8017002999ba5882993464fa7002999620a7b9433e860700299962328299350cfa7a66588299350cfa264608002999620f829433e8607002588299350d393e8147002999620a64d39464fa7a66588299350cfa2ecad800000a6658829c064d436002999620a771c364d437002999624c829433e8607
  | 7, 1, 6 => 0x2999620a64d43368997002999619350cfa1003d7002afa66588299350cfa7002999620a64d43264297002999620a64d7450cfa7000009620a64cfa1ec146002999620a64d433e8ba7002bfa665891a0a50cfa7002999620a64d43264407002999620a64d8050cda7b2e999620a7d19350cfa8002588299350cfa0500f7002999b6588299350cfa700000a6658829dc64c7b60029996236829933e87b70026e9620a64d433e8147
  | 7, 1, 7 => 0x2afa668f9620a64d43700000a665882943264606002999620a64d433e894700299962468299350cda7002999620a64d193e8887a8a999620a64d433e899800000a8a999620a64d43600299a36588299350cfa7002999620a64d4343cfa7002afa667a9620a64d437002999620a64d432d0997a6658829f464d43464fa8002999620a64cfa1ec797002cba660a64d433e8297002999620a64d434dcfa7002999620a64d433e8247
  | 7, 1, 8 => 0x299962468299350cd67a6658829f464d433e8998002999ea58829934c4fa7002999ea58829433e8607002999620a64d434f8fa7002d5a66588299350cfa7002999620a7ed9350cfa7002b7a66588299350cc47002bfabe999620a64d43700299a1658829933e87b7002998299350d193e8297002999620a64d5550cfa7002999ca588299350cfa7002999620a64cfa1ec147002999620a7959350cfa7002cba665864d433e8407
  | 7, 1, 9 => 0x2999620a70d9350cfa7002999622d829f464cfa7002999ba588299350cfa7002999aa588299350cfa70029ea66588299350cfa7002999a6588299350cfa7002b7a66588da0a64cfa7002999619350d193e840700299a3e58829433e8607002999620a64d434e4fa7002999620a64d43368bb700000a6658829935c543600000a66588299357d1960029982993601433e8297002999620a64d433e8387002ccabe999620a64d437
  | 7, 1, 10 => 0xa66588294f3e860600299a46588299350cfa7002cfa665882993464fa7002999620a64cfa1ec75700000a6658829933e87b6002999620a64d7d50cfa700000a6658829935d0b4600299962158299350c9970029996e5864d433e84070029996193601433e8407002cfa6658829dc64d437b3e99962368299350cfa8002999620a77193494fa7002998299350cfa264297002bfa6658829433e8607002999620a64d433e80f7
  | 7, 1, 11 => 0xa66589420a64d436002999624664d433e8407002999f2588299350cfa700000a66588299350d066002999620a64d43368607002999620a64d433e855700000aa2999620a64d436002999620a64d19458fa7002cba66588299350cc470029999a588299350cfa7002999619350cfa264407002cf9620a64d433e8147a66588299350d313e8998002999620a64d293e87b7002999620a7719350c4a70029991a0a64d433e8297
  | 7, 1, 12 => 0x2999623682993464fa7002999620a64d432647b7002999619350cfa2ec4070025882993515433e81470029996220829fb64d437002999620a64d8050cc4700000b3e4c8299350cfa60029fa66588299350cfa70029996236829dc64d437002afa6658829935d1437002999620a64d43464c47002999620a64d433e8847002999619a64d433e8407002998299350cfa2ec297002999620a64d433e8887002998299864d433e8297
  | 7, 1, 13 => 0xa6658829a564d433e899800000a6658829a564d436a667a9620a64d433e87b8002afa6658829433e8607002b6a66588299350cfa70029ba66588299350cfa7002999620a64d43310997002999620a5d1433e8607002999620a64d433e8b3700000a66588299350cea6000009620a7719350c146002588da0a64d433e8147002999ea588298550cfa7002999620a64d8a3e87b700000a66588299357d43600000a6658829dc64d196
  | 7, 1, 14 => 0x2999620a64d6850cfa7002999620a64d43458fa7b3e999620a64d434a4fa8002afa66588299350d397a66588299350cfa3b4998002999620a7d19350cda7002cfa66588299350cfa7002cfa664c8299350cfa700299962468299350cc47002999620a64d432648c7a66588299350cfa26490800000a66588299350c906002afa6658829fb64d437002998299350cfa180297000009620a64d193e81460029996193525433e8407
  | 7, 1, 15 => 0x299a165882993464fa7002999620a64d193e8147002999620a64cfa1ec407002999620a78d9350cfa700000a660a64d433682960029998e588299350c997002aba66588299350cfa7002999620a7ed433e8607002999620a64d433e84a7002bba66588299350cfa7a666e9620a64d433e81d800299a1658829dc64d437002afa666e9620a64d437002999620a64d4349cfa7002999620a7719350c147002999619350cfa180407
  | 7, 2, 0 => 0x2999620a64d434c4da7002999ba58829433e8607002999620a64d433e82670029ea6658829433e8607002999620a64cfa3687b7002999620a7559350cfa7002999620a64d433e8b17002999620a50d393e8607002999620a64d433e8d87002999620a64cfa1ec29700000abe999620a64c7b6002859620a64d433e8147002999620a64d433e87e7002999620a64d433e8d17002999620a64d43310bb700299962458299350cfa7
  | 7, 2, 1 => 0xa668f7d19350cfa600299829f464d433e8297002999620a7719350d297a66589320a64d43464fa800000a6658828fa1ec606a6658829dc64d433e899800000a6658829dc64d43600299962368299350cfa7002999620a64d433e8b97002999620a64d43418297002999620a64d4550cfa7002999620a64cfa2d07b7002b7a66588299350c997a6658829935dd433e899800000a665864d4336840600299a06589320a50cfa7
  | 7, 2, 2 => 0xa665888e0a64d433e899800299a26588299350cfa7002999620a64d433e8657002588299350d293e81470029997a588299350cfa700299962408299350cfa7002999de589320a64cfa7002999620a64d29464fa700299a360a7ed9350cfa7000009620a64d433e8146002999620a50cfa180557002999620a64d433106070029996242829fb50cfa700000a665882993464fa6002999620a64d6f50cfa7002999620a7019350cc47
  | 7, 2, 3 => 0x2999622f8299350cfa7a6658829ee64d433e899800000a66588d9934a4fa6002999620a64d19460fa7002cba66588299350c997a66588299350cfa264898002cfa668f8299350cfa700299a1658829934d4fa7002588299350cfa0500e7a66589320a64d433e8998002999620a64d433e8797002999620a7d19350cbf7002999620a64d433e8af700299961f464d433e840700000a6658829dc50d196002599620a64d433e8147
  | 7, 2, 4 => 0x2999620a64d43464997002999619350d313e8407002bfa6658829934f0fa7002cfabe999620a64d437002998299350d063e8297002999620a64d7650cfa7002999620a64d433e8367002999620a7719362943700299a16588299350cfa7002999620a64d433e8447002999620a64d433e814700000a665882980464fa600000a659350cfa100296002999620a64d433e808700299a2258829dc64d437002998299350d313e8297
  | 7, 2, 5 => 0xa668f9620a64d43464fa800299a16588298050cfa700000a6658829933e8736002cfa6658829433e8607002999620a64d153e87b700000a66588299350ca96002999621e8299350cda7002999620a7d19350cc47002999620a64d8050c997002bbabe999620a64d437002999620a64d7f50cfa70025882993629433e814700000a6658829934d4fa6002999620a6cd935dd437002999620a64d8a464fa7002999620a64d433b4da7
  | 7, 2, 6 => 0xa667a9620a64d433e8998002999620a64d433e80e7002999624b8299350cfa7002999620a64d7750cda7002999620a7719350c40700299962558299350cfa700000a660a64d4331029600299966588299350cfa7002999620a64d433e8f67002999620a64d433e8467002999d2588299350cfa7002999620a64d434a4fa700000a6658829dc50cbb6002cba66588299350cf37002999620a64d433e875700000a66588299350cfa6
  | 7, 2, 7 => 0xa665864d43310406002999623f8299350cfa7002999620a64d43460fa7002999620a64d434c4c47a668f9620a64d433e8998002999620a64d43368b27002b79620a64d434e4fa7002999620a64d193e8407002999620a7719350cda7002999624a829dc64d437a66588299350cfa2648a8002999620a64cfa3107b7002999620a64d433e8227002999620a7719350c297002afa66588da0a64d43700299962468299350c997
  | 7, 2, 8 => 0x2999620a64d432ec997002588299350cfa368147002999620a64d43310b87002999620a64d193e8da7002588299350cfa0a414700000abe588299350c146afe999620a64d433e8998002999620a8099350cfa7002999620a7719350cb47002a8a66588299350cc47002999620a64d193e829700000abe999620a64d1960029996246829934b8fa7002998299350cfa3b4297002999620a8059350cfa7002588299350cfa100147
  | 7, 2, 9 => 0x2cb9620a7ed9350cfa700000a6658829193e860600299962338299350cfa7002999620a64d8a50cfa7002999624c8299350cda700000a66589197750cfa6002998360a64d433e8297002588299350cfa2d014700299a56588299350cfa7002999619350cfa3b440700000a6658829c564d43600299962238299350cda7002999620a64d193e8b4700000a6658829dc50c6060029996236829433e860700299a22588299350cfa7
  | 7, 2, 10 => 0x2b7a6658829933e87b7002999620a6cd9350cfa700299829dc64d433e8297002999620a7819350cfa70029aa660a64d433e8297002afa66859620a64d437002999620a64d433e8307002999fe588299350cfa7002999622a8299350cfa7002afa66588299350c14700299829935dd433e8297002999620a64d434b8fa70029997a58829433e8607002999620a7b99350cda7002afa66588299350c087000009620a50cfa180146
  | 7, 2, 11 => 0x2999620a64d433e829700000abe999620a64d436002999320a64d433e8297a6658829935d1433e8998002999620a64d433b4c47002999620a64d4f50cfa7002999620a64d433e84070029988e0a64d433e8297002999620a64d43310c2700299961dc64d433e840700299a1658829433e8607002999620a50cfa18014700000a66588820a64d43600299961935dd433e8407002999620a64d434ecfa7002999620a64d43264607
  | 7, 2, 12 => 0xa66588299350cfa264948002999ea588299350cda7a6658829fb64d8050cfa8002cba6658829933e87b7002a2a66588299350c997002999624c64d433e840700000a66588299350d0f6002999620a64d433e8b47002999622364d433e840700299829ee64d433e8297a6658829fb64d43464fa8002afa66588299350d297002999620a64d433e8da7002999624a8299350cfa7abe999620a64d433e8998002999620a64d433e81d7
  | 7, 2, 13 => 0x2999620a64d193e87b7002bda66588299350cfa7002999620a7719350cc47002999620a7d19350c997002bfa66588299350cda7a6658829fb64d433e8998a665882993555433e8998002999620a7719350c7b7002999620a64d7750cc47002999620a50d293e860700299a3e588299350cda700299961ee64d433e8407002999620a64d4f3e8607002999620a64d433e8d6700000a6658829433e860600299962198299350cfa7
  | 7, 2, 14 => 0x29996232829fb64cfa700299962238299350cc47002999620a64d7550cfa7002588299350cfa31014700000a6658829dc64d256002999620a7319350cfa700000a660a64d43264296002999620a64d803e87b7002999620a64d193e8c47002afa665882993629437a666e9620a64d433e899800000a6658829c364d436002999620a771ad64d437b3eb7a66588299350cfa8a66588299350d393e8998002588299350cfa1ec147
  | 7, 2, 15 => 0x2afa66588299350d3b700000a66588299350c556002998299351d433e8297002999620a64d433e8bf7002caa66588299350cfa7002999620a629433e8607002999620a7a19350cfa700000a665864d43264406002999620a64d434c499700000a668d8299350cfa6002999ea0a64d433e8297002999624c8299350cc4700000a665890a0a50cfa6002999620a64cfa2647b7002999620a64d7250cfa700299962158299350cfa7
  | 7, 3, 0 => 0x2afa66588299350c407002999ea588299350ce3700000a667a829934c4fa6b3ecba66588299350cfa8002999620a64d5f50d197b3e999620a8199350cfa8002bfa660a64d433e8297002999ea5864d433e8407002999d6588299350cfa7002999620a64d433e81570029996246829933e87b7002999620a64d433e8047002999620a64d433e8e3700299962368299350cd1700299a3e0a64d433e8297002999620a7b99350cc47
  | 7, 3, 1 => 0x2b7a665882993464fa7002999620a64cfa2ec7b7002998299350cfa0a4207002afa66588299350cda700000a66588298550cfa6002bfa665864d433e8407002999620a64d7450cda7002999e6588299350cfa7002999620a64d433e8287002afa66588299350c297002588299350cfa050127002c8a6658829dc64d437002999620a64d43454fa7002999620a64d433e83b7002b7a6658829dc64d43700299a3e5864d433e8407
  | 7, 3, 2 => 0x2999620a64d433e8c4700299a32588299350cfa7002999620a53d433e8607002999620a50cfa180407b3e999620a64d43464fa8002999620a64d43310a97002999619350cfa1003f7002588299350cfe3e8147002cda66588299350cfa7002afa66588299350cb47002999620a64d433e87b7002999620a64d7450cb47002b79620a64d433e8147002999620a64cfa1ec737002999620a64cfa1ec777002999620a64d4343c407
  | 7, 3, 3 => 0x2588299350cfa050137002999622364d433e8c47002999620a64d433e88c700000a665882993494fa6002cba6658829dc64d437002999620a50cfa2d0607002999620a64d43264907002999ea588299350cc47002999620a7ed9350cda7002999620a6b59350cfa7002999620a7fd9350cfa7002999620a50cfa368607002999620a6959350c997002a5a66588299350cfa7002999620a50cfa18029700000abe999620a50c606
  | 7, 3, 4 => 0xaae999620a64d436002bfa66588299350cc4700299829935d1433e829700000a66588299350c4a6002cb9620a64d433e8147002999ea588da0a64cfa7002999620a64d433e881700000a665882977464fa6002cba665882993464fa7002999620a64d434e4da700299a32589319350cfa700299a3e588299350cc47002cfa66588299350cf67002999620a64cfa1ec607002999620a64d433b4997b3e999620a64d433e8998
  | 7, 3, 5 => 0x2999620a64d7750c997002afa665864d433e8407002999620a77193601437002999620a74d9350cfa700000a6658829933687b600299961935d1433e8407a6658829fb7d19350cfa8002999620a64d433e812700000a66588299350cd1600000a6658829dc464fa6002999620a7719350d197002998299350cfa0a4247002999620a64d7050cfa70029998e588299350cfa7002afa660a64d433e8297002999ba588299350cda7
  | 7, 3, 6 => 0x2999620a64d193e8997002999620a64d1945cfa7002999620a64cfa1ec707002999620a64d433e85a70025882993601433e8147002999619350d0f3e840700299829fb64d433e8297002999620a7719350c997a66588da0a64d433e8998002999620a64d433e81a7002999620a64d80464fa7002999620a64d433f8fa7a6658829f464d434e4fa8002c8a66588299350cfa7002b7a66588299350cfa7002588299350d193e8147
  | 7, 3, 7 => 0xa6658829934f0fa6002999ba0a64d433e8da7002999620a64d433e813700299962238299350c997002999ba0a64d433e8297b4ecfa66588299350cfa8002999620a7d1933e87b700299961fb64d433e84070029996246829dc64d437002588299350cfa264147002999620a64d433e83d7002999ae589320a64d43700000a665882943180556002998299350d393e8297002999620a64d433e8f0700000a6658829ee464fa6
  | 7, 3, 8 => 0x2999620a64d7450cc47002999620a8199350cfa70025891a0a64d433e8147002999620a64d43264897b3e999620a64d433e8608002999619350d393e8407002999620a64d433e8a47002999620a64d433e8057000009620a64d430500e600299962518299350cfa7002999624c8299350c997002afa66588299350c7b7002999624682993464fa7002af9620a64d433e8ed7002999619350cfa100387002c8afe999620a64d437
  | 7, 3, 9 => 0x2588299664d433e8147002999620a64d433e8337a66859620a64d433e8998a66588299350cfa264148002afa6658829ff64d437b2e99962558299350cfa800000a66819620a50cfa6002999620a7719350cbb700000a66588299350c086002afa66588299350cc47002999620a7b99350c997002999620a64d433e89f7002999ba5864d433e8407002999620a64d6a50cfa7002cba66588299350cfa700000a660a64cfa1ec296
  | 7, 3, 10 => 0x2999620a64d8050cfa7002999620a7ed9350cc47002999620a64d8850cfa7002999620a7a99350cfa7002999620a50cfa310607002999620a771d264d437002999620a64d430500e7002999620a64d43464fa7002cfa66588299350cda7002999620a64d433e8477002588299350cfa2ec14700000a660a64d43418296002999620a64d193e8bb700000a665864cfa1ec406002999620a64d313e87b7002999620a50cfa1ec607
  | 7, 3, 11 => 0xa66588299350cf66002999620a64d193e8607002999ba588299350cc47002999620a64d43368d87002999a6588299350cc47002999624664d7750cfa7002999620a64d433e8997002999623664d434a4fa7002999620a64d4345cfa7002999620a64d434e4c47002999620a7719350c607002aba66588299350cda700000a66779620a64cfa6002999620a7ad9350cfa70029996e588299350cfa7002999ae588299350cfa7
  | 7, 3, 12 => 0x299962368299350cda7002999fa588299350cfa7002999620a64d43368b97002999620a64d432648a700000a6658829933107b600299962468299350cfa7002999ea588299350c99700000a66588299350c0e600000a66588b60a64cfa6002c8abe999620a64d437002b7abe999620a64d437002588299350cfa180147002999620a64d8d50cfa7002999620a60143464fa7a66588299350d293e899800000afe999620a464fa6
  | 7, 3, 13 => 0x2999620a6599350cfa7002999620a6619350cfa7002999620a64d433e8e6700000a665882993464da6002b7a6658829433e8607002999620a64d433e8ad700000a66588ca0a64cfa6002999620a64d6f50cda7002bfa66588299350c997002999620a71593601437002999620a64d434d4fa70029ba665864d433e8407002cfa660a64d433e8297002999620a6699350cfa7002999620a64d43448fa700299a3e588299350c997
  | 7, 3, 14 => 0x2999620a64d4950cfa7002999620a7d1dc64d437002cba668f9619350cfa700000a66858298050cfa6002cbabe999620a64d437a665882993629433e8998002999620a64d433e8f37002999620a64d433e8737002999620a64d433e8777002999620a50cfa1805a7002cfa665864d433e8407002bfa66859620a50cfa7002999620a64d433e8bb7002cea66588299350cfa7002999620a64cfa3b47b7000009620a64d43368146
  | 7, 3, 15 => 0x299962398299350cfa7002999620a64d773e87b700000a6658829b364d43600000a660a7719350c296002998da0a64d433e8297002999620a7019350cfa700258829f464d433e8147002999620a64d433e8f1700299a16588299350cda7002999620a64d43368147002999620a7d193464fa7002999620a64d433e8597002d3a66588299350cfa700299962168299350cfa7002999620a7499350cfa7002998299350cfa0a4267
  | 7, 4, 0 => 0xa66588299350cfa264408002cfa66588299350cc4700000a66587719350c406002999623664d433e8407002999620a7719350d317000008299350cfa0a4146002afa665882993601437002999620a771933e87b700000a660a64d193e8296002999620a64d433e81870029996212829933e87b7002999620a675933e87b700299962228299350cfa7002999620a64d433e8607002afa66588299350d197002cba6658829433e8607
  | 7, 4, 1 => 0xa665864d193e8406002999620a64d6850cc47002999620a64d31464fa7002999620a50d193e8607002999620a64d7450c99700000afe588298a50cfa6
  | 8, 0, 0 => 0xafe999620a64d433e9e99a3e588299350cfa7a667a9620a64d433e9c00a66588299350c996a6658829ee64d433e9e999624c8299350cfa7a665888e0a64d433e9e999620a7719350cfa7a6658829935dd433e9e999620a64d433e8ed7002999620a64d43311800a665864d433e8406a66588299350d313e9c00a660a64d433e8296a6658829f464d433e9c00a66588299350cda6
  | 8, 0, 1 => 0xa665882993629433e9e999620a64d434a4fa7002999620a64d433e9a99a16588299350cfa7a66588299350cfa051c009620a64d433e8146002999620a64d193e9800a6658829dc64d436a66588da0a64d433e9ecfa66588299350cfa7002999620a64cfa1eda999ba588299350cfa7a66588299350d393e9e999620a7ed9350cfa7abe999620a64d433e9e999620a64d7450cfa7
  | 8, 0, 2 => 0xa66588299350cfa181e999620a64d433e8bb7a665891a0a64d433e9e999620a64d433e8997a665882993601433e9e999620a64d43464fa7b2e999620a64d433e9eb7a66588299350cfa7a66588299350cfa311e999620a64d433e87b7002999620a50cfa181a999620a64d433e8b47a66588299350cfa369e999620a64d433e8297002afa66588299350da999620a64d433e8407
  | 9, 0, 0 => 0xa66588299350cfa6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc719000000000fc0001c64000001ff07fc1c00000fc0ff03fc00000000e6039800000fc01900640000003fff0003f000000000fffff
  | 0, 1 => 0xe00f803e3f0000038e6e39b80000038e600000000000000e39800000ffffffffff0000fffff1c67f0000fc719fffff0000fc7191c647
  | 0, 2 => 0xffff03fff0003fffff00000fffffffff000000003f0000ffffffffff0000fffff000000000fc000fffc0000003fe6ff9bf000003f00fc03f
  | 0, 3 => 0xffff000001c67f1c73fc7191c6471c73000001c6470000000001c640fc0f1ff07fc1c0fc0f00000fc1c003fffc0ff03fc003ff0000003fc0
  | 0, 4 => 0xfc000fffc0000000000fffc0fc0003f00fc03ffc0000000fc03f03f0e00f803e3f03f00000003e3fe38c038e6e39b8e38c00000e39b8
  | 0, 5 => 0x3fffc0ff03fc003ff000ff00000fffffffffffffffffffffff00000fffffc719ffffffffffc019fffffffff00000fffffffff0000000000
  | 0, 6 => 0xe38c038e6e39b8e38c038e6000381c73007191c6471c73fc7191c6471c730071900007fc0f03f07fc1c0fc0f1ff07fc1c0fc0f03f0700000
  | 0, 7 => 0xffff00000000000000fffff00000000003fff00000fc0003f00fc03ffc0003f000003f03f0000f803e3f03f0e00f803e3f03f0000f80003f
  | 0, 8 => 0xf1c007001c0ffff03ffffffff000003ffffffc0fffffffffffffffffffc000fffc0fffffffff1c67ffffffffff0067fffff03fff0003f
  | 0, 9 => 0x3fffc0ff00640fffffc019fffff1c73fc0191c64703fffc01903fc00073fc7191c6470073fc019006400000fc019000000000fc00000640
  | 0, 10 => 0xe38c000e6e39b8038c038e6e39b8038c000e6039800000000e60000000000000003980fffffffff0067f1c73fc7190064703fffc0ff03fc0
  | 0, 11 => 0x3ff000e60398003ff000000000003f0fc0ff03e000000fc0ff0000003f0fc0f803fc00000fc00003fc003f0e00f803e00e38c038e6039b8
  | 0, 12 => 0xffffffffffffc0fffffffff03fc0fffffc0ffffffffc00fc0fffc03ffffffc0fffffc003ffffffffffff03ff03f00fc03f03fffc0ff03fc0
  | 0, 13 => 0x1c73fc7191c6401c0f1c7071c1c01c731c7191c0471c731c7011c6471c03fc7191c6471c031c7011c040fffffffff03ffffc00fff0003fff
  | 0, 14 => 0x1ff0700000fc001ff00fc1c000001c000fc1c0fc0c03f06fc180fc0003f00fc000e38c038e6e3980e00c038e6e39b8e00c03806e0180
  | 0, 15 => 0xffff1ff07fffc0fc0ffffffffffffc0fe00f803e3ffc0fffffffffc0fc0f1ff07fc1c0fc0f03f00fc000fc0f0000000000fc001ff07fc000
  | 1, 0 => 0xfff0e3ff8ffe00ff8c03fe6ff980fc7ffff1ffc7c0ffff1fffffc1ff03f01c0f8fc1ffffff1fffffc1c0ffff1ff07fffff03f01ff0703e3f
  | 1, 1 => 0x1c00fc7001c6470070fc0181c6470000fc000fffc00000fc0001c6400000fc000000001c00007001c0070070e001800607ffffffffffffc0
  | 1, 2 => 0x1c73fc0001c6401c73007001c0071c73e0018006071c7300000000000000fc7191c6401c00fc7191c0070070fc719006070000fc71900000
  | 1, 3 => 0x1c73ffffffffff1c73038e6e39b81c73fff1ffc7c71c73fc7ff1ffc71c73fffff1c67f1c73fc719fffff1c73fc7191c6471c73fc71900000
  | 1, 4 => 0xe38cff8e61c678fc7ffff1f1c6471ffffc7ff1c647fffffc719fffffe38cfc719e39b8fc7ffc719fc7c71ffffc7191ffc7fffffc7191c67f
  | 1, 5 => 0xfc7ffff1ffc7c7e07ce381ee07871ffffc7ff1ffc71f8c007e61f9871c7ffc71f1c7c7fffffffffffffffffffffff1c67f0000fffff00000
  | 1, 6 => 0x1f831c7e11f878038c000e6039b80380038e6e39b80380000e003838038000000000000000000e0000000000000000380000000000000038
  | 1, 7 => 0xe380038e0e3838e073ff819e0678e000038e6e39b8e00003800e0038e000000000000000000380000000000000000e0000
  | 1, 8 => 0xfffc0e38c00000e39b80000038e6e39b8000000000e39800000000000000000000000000000000000000e000000000000003800
  | 1, 9 => 0xe0e39800380000e0038380000000e000000000000000e39b81c7300719e3987e00c03806e3980038c000e6e3980ffff00000fffff
  | 1, 10 => 0xe380038e0e39b8e00003800e39b8e00000000e3980000003800e3980e00003800e0038000003800000000380000e0e39b8038000000e3980
  | 1, 11 => 0x1c73038e61c647e00c038e6e0180038c038e603980e38c038e6000380000038e6e39b80000038e6000000000000000000000000000000000
  | 1, 12 => 0xe380038e6e3838e000038e6e0038e000038e6000000000038e6e00000380038e6038380380038e6000000000038e6038000000038e600038
  | 1, 13 => 0xe38cfc7191c647e38c000e603980e38c0000000000e000038e6e39b80380038e6e39b80000038e6e39800000038e600000000000000e3980
  | 1, 14 => 0xe38c038e603838e38c038e600000e38c03800e39b8e38c000e0e39b8e38c00000e3980e38c0000000000e38c03800e0038e38c000e003838
  | 1, 15 => 0xffff038e6e39bfe38cffffffffffe38c03fe6ff9bfe38c03fffe39bfe38c038e6fffffe38c038e6e39b8e38c038e6e3980e38c038e6e0038
  | 2, 0 => 0xe3ff038ffe39b8ffff038e6fffffffff038e6e39b8e38c038e6ffff8ff8c038e6ff9bfe3fc038e6e3fbfff8f038e6ff9f8e3ff038e6e3ff8
  | 2, 1 => 0xffff03fffe39bfffff038e6e39b8e38c03fffe39b8ffff03fff0003f000003fff00000ff8c03fe6e39bfe3fc038fee39bfff8f03fe7e39b8
  | 2, 2 => 0xff8f1ffe7ff9f8ff8f038e6e39b8ff8c03fe6ff9b8e3ffff8ffe3ff8e3ff038e6e39b8ffff03ffffffff
  | 2, 3 => 0x70e00180063f000f1c007001ff03f0000f80003f03f00000003e3f000003f00fc03f0000e00f803e3f0000000000003f00000000000000
  | 2, 4 => 0xe000000000038c000e6039bf0380000e00383f0380000000003f0000000e00003f0000000000383f0000000000003f0073fc0190067f
  | 2, 5 => 0x380e00e003e3f0000e000003e3f0000000000003f0000e00000003f0380e00e003e38fc0fe3f0703e000000e000003e0000000000000000
  | 2, 6 => 0xe00f803e000380e00f80383f0000e00f80003f0000000000003f0380e00f803838fc0fe00f8fc1c00000e00f80000000000000000000
  | 2, 7 => 0x3f0e000003e3f03f0e000003e0003f0000e00383f03f0000000003f03f0000e00383803f01ff07fc1c003f000000000000000e00f803e3f
  | 2, 8 => 0xffffe00f8fffff03ffe00f803fff03f0ffffffffff03f0fc0ff03fff03f0e00f803e3f03f0e00f803e0003f0e00f80003f03f0e00f800000
  | 2, 9 => 0x3fffc0ff03fff03ffe00f803e3f03f0fc0ff03e3f03f0fc0f803fff03fce00fe03fbf03f3fc0f903e7fffffe3fff03e3f03ffe00ff03e3f
  | 2, 10 => 0xe3980e00003800e003f1ff3fc7f91fe7f1ff3fc7191c6471c73fc7f91c6471c73fc7191fe471c73fc7191c67f1c00007001c03f
  | 2, 11 => 0xe38c038e6e39bfe38c038e6e39b80000038e60003fe38c038e6e39b80000038e600000000000000e39bf0000000000003fe38c038e6e39b8
  | 2, 12 => 0x3f0e00f803e3f03f000000e398003f0e00f803e3fe38ce38e6e3fb8e38c038e6e39b80000e0000e3f80000000000e3980e3f0e38f8e3e3f
  | 2, 13 => 0x3f0e38fe03e3f03f0e00f803e3f03f0038e600000e38ce38fee39b8e38c038e6e39b80000e38fe000000000038e60000003f0e00f8e3fbf
  | 2, 14 => 0xfc0000000000000000000000000000000e3fce38fee3fbfe3fc038e6e39bfe3fce00f803e3fe3fc038e6e39b8e3fc0000000000
  | 2, 15 => 0xe00003800fc03f000000000fc03f0000000000003f0000000000003f0000000000003fe00003800fc03803ff000fffc000
  | 3, 0 => 0x3f0000000e00003f00e003f000003f000003f0000000000003f0000000000003fe00003f00e003803ff03f0003fc0000003f0000000
  | 3, 1 => 0xfc0000000fc03ffc0000000fc000fc00000000003ffc0003800e0038fc00fc0ff03fc0fc000000000000000003f00fc03f000003f00fc000
  | 3, 2 => 0xfc0f03f00fc1fffc00fffffffffffc0003fe6ff9bffc00fff19fc67ffc0003f00fc03ffc0003f00fc000fc0003f000003ffc0003f0000000
  | 3, 3 => 0x1c73fc719fc6470000fc000fc640fc0f1ff07fc1fffc0f03f00fc03ffc0c03f06fc1bfffff03ffffc03ffc0f03f07fc03fffff03f00fffff
  | 3, 4 => 0xffffffffffc67ffffffff19ffffffc73fff19fc67ffc73fc7191c647fc00fff19fc03f1c73fff191c6470000fff1900000fc00fff00fc67f
  | 3, 5 => 0x38e600000000000000fffc0000000000ff980000000000e3980000000000fc000000000000e398000000000000000ff8003fe0ff83f
  | 3, 6 => 0x380000e0ff9bf0380000e00383f000000000ff9bf0000000000003fe38c038e6ff9b8e38c038e6e39b80000038e6fc000e38c038e6e39b8
  | 3, 7 => 0xfc0003f00fc03ffc0003f00fc03ffc0000000e3980fc0003f00fc03f000003f00e3980000003f0000000e38c038e6ff9bfe38c038e6e39bf
  | 3, 8 => 0x38003fe60383f000003fe60003fe38c03fe6e39b8e38c038e6e39b8000003fe6000000000038e600000ff8003fe0ff9bffc0003f00ff9bf
  | 3, 9 => 0x3fe6ff980000003fe600000ff8003fe6ff83ffc0003fe6fc03ffc0003f00fc03ffc0003f00fc03ffc00038e600000e38c03fe6e39bf
  | 3, 10 => 0xff8c038e6ff9b8ff8c00000ff980ff8c03f00fc03fff8c038e6e39bfff8c038e6e39b8ff8c0000000000fc0003fe6ff9bfe38c03fe6ff9b8
  | 3, 11 => 0xffff03fffff9bf000003fff00000ffff03fe6fffffff8c03fe6ff9bfff8c03fe6fc03fff8c03fe6e39b8ff8c03fe600000ff8c03f00ff9bf
  | 3, 12 => 0x3f0e00f803e3f0000e3ff800000fc00e3f00ffe3ffc0003f00fc03f03f0e00f8ffe3f03f0e00f803e3f03f0e00f803e3f0000e0000ffe00
  | 3, 13 => 0xfffc038e6e39b8fff0e3ff8ffe3ffff003f00fc03ffff0e00f803e3ffff00000000000fc00e3ff8fc03ffc0003f00fc03f03f0e3ff803e3f
  | 3, 14 => 0xfc000e3980000000000e3980fffffc0000003f0000fc000000000000000000000000000000000000fffce3ffefffbffffc03fe6ff9bf
  | 3, 15 => 0xe3980000000000000000000fc0001c640000003fff0003f000000000000000000fc000fc0000000fc00003e000000fc00000000
  | 4, 0 => 0xfc000000000000fc00000000000000000ff980000000000fc00000000000000000000000000fc0000000e000003e0000000000000000
  | 4, 1 => 0x3fffc0fffffc003fffc0ff03fc0fffffc000fffffffff00000fffff0000ffffffffff0000fc000fffc00000fc000fc0000000fc00003e00
  | 4, 2 => 0xe000ff800ffff80380fc0e0ffff81c73fc719fffc71c73fc7191c6471c73fc7191c647fc0ffff07fffc0fc0f1ff07fc1c0fc0ffff07fc1c0
  | 4, 3 => 0xe38c00000000000000ff8e6fffc00000fc000fffc00000038e600000e38cff8e6e39b8e38c038e6e39b80000ff8e6000000000038e600000
  | 4, 4 => 0xfc000fffc00000000000003f0000fc000fffc00000fc0000003fe38cff8e6ffff8e38cfc000fffc0e38c038e6ff9b8e38c038e6e39b8
  | 4, 5 => 0xfc0f8fffc00000fc000fffc003f0fc0f803e3f03f0fc0000000003f0e00f803e3f0000fc0f8000000000fc000fffff0000fc0000003f
  | 4, 6 => 0xe3fc038e6e39b803f0fc0f8fffff03f0fc0f803e3f03f0fc0f80000003f0fc000fffc003f0e00f803e3f03f0000e0e39b803f00000000000
  | 4, 7 => 0xfff00fffc00000fc000fffc0000003f0000000fc00fff00fc03ffc0003f00fc03ffc0003f00fc03f0000fff0000000e3fcff8fefffff
  | 4, 8 => 0x3fe600000fc00fff00ffffffc00fc000fffc0fc0003f00ff9bffc0003f00fc03ffc0003f00fc03ffc0003800e39b8fc000000000000
  | 4, 9 => 0xfc71900000000000000fffff00000000000000fff0ffff8fffffff8cfffe6fffffff8c03fe6ff9bfff8c038e6e39b8
  | 4, 10 => 0xfff00000000000fc0f8000000000fc00000000000003fe600000000003f0000000000003f00000000000e00f8000000000038e600000
  | 4, 11 => 0xfc0f1ff07fc1c003fffffff03fc003fffc0ff03fc00073fffff00640fffffffff0003fffff03fff0003f0000ffffffffff0000fffff00000
  | 4, 12 => 0xe3980e000fffffe00380380fffff038381ffffffff1ffc71c73fffff1c6471c73fffff000001c73fc7191c647fc0fffffffc1c0
  | 4, 13 => 0xfffff00000e38cfffffe39b8e38cfffff00000e38c03fe6e39b8e38c038e6e39b8e38c00000000000000fffffe39800000fffff00000
  | 4, 14 => 0x3f0e00f803e3f03f0038e60383803f000000000000000fffff03e000000fffff000000000fffff0003f0000fffff000000000000000003f
  | 4, 15 => 0xfc0000000000000000ffffffc0000000fffff00000e3fcfffffe3fbfe3fc038e6e39b803f0fffff03e3f03f0fffff0000003f0fc0f803e3f
  | 5, 0 => 0xff8c03fe6ff9bfff8c038e6e39b8fc00ffffffc03ffc00fffff00000fc0003fe6fc03ffc0003f00fc03ffc0003f00fc03ffc00038e6e0038
  | 5, 1 => 0xffffffffc00000fffff000000000fffff000000000fc000fffc00000038e6e398000000000000000fff0fffffffe3fff8cfffffff9bf
  | 5, 2 => 0xfc0003f00fc03ffc00000000000003f0ffffffffff03f0fffff0000003f0e00f803e3f03f00000000000e38cfffffffff8e38c038e6e39b8
  | 5, 3 => 0xffff1ff07fc1c0fffffc0ff03fc0ffff000e603980fffffc01900640ffff03fff0003fffff00000fffffffff0000000000fc00ffffffffff
  | 5, 4 => 0xffff0000000000ffff03800e0038ffff000e003838fffffffff1c67ffffffc719ffffffffffc7191c647fffffc71900000fffffc0001c640
  | 5, 5 => 0xffff038e6e39b8ffff038e6e3980ffff038e6e0038ffff038e603838ffff038e600000ffff03800e39b8ffff000e0e39b8ffff00000e3980
  | 5, 6 => 0xffffe00f803e3fffffe00f800000ffffe000003e00ffff000000003fffff0000000000ffff0000000000ffff03fffe39bfffff038e6fffff
  | 5, 7 => 0xffff03f00fc03fffff03f0000000ffff00000fc000ffff0000000000ffffe38fee3fbfffffe38fe03e3fffff038e6e39bfffff038e60003f
  | 5, 8 => 0xffff03fe6fc03fffff03fe6e39b8ffff03fe600000ffff03f00ff9bfffff038e6ff9b8ffff00000ff980ffff0000000000fffffff19fc67f
  | 5, 9 => 0xfffffffff00000fffffff00ffffffffffc0f8fffffffffff8e6ffff8fffffc000fffc0fffffc00000000ffffe3ff8ffe3fffff03fe6ff9bf
  | 5, 10 => 0xffffffffffffc0ffffffffffc03ffffffffff03e3ffffffffff0003ffffffffffe39b8fffffffff1c647
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48308080020000482000c20100000d202480800000240420108000002404201080000000000000000000009280001200000000024a09
  | 0, 1 => 0x6096825a1b000025862618980000258624109000002504261888000048b282ca1b000048b280c2130000483082ca0b0000483080c203
  | 0, 2 => 0x2490009280003624900000024a2d2490000000002400006db6a6da9b00006db6a4909200006d2426da8900006db6a6da9b000049b286ca1b
  | 0, 3 => 0x2cb100000146650c31483081c6470c3100000146450821000001464148050d202d81c048050000090140012524042035c001250000002540
  | 0, 4 => 0x49256d242fffc9492500000b6f496c9049b28fca3f6c9000000b4a2d25b06096827e3f25b00000026e2d618425862e39b8618400000a2928
  | 0, 5 => 0x24a240d701080024a00095000006db56db6afffff6db56db6adb5f66db548308bef6f6db500000b6f6d6db500000b6f6d6db50000092564
  | 0, 6 => 0xa288278e6618b8a288028a4000301c7300519146471452487190c20714520051900006d80f0240590140900a0f60748080900a0240500000
  | 0, 7 => 0xb6da0249500024924a6ffff49092924a02dbd00012b4904bf286ca3fb49002d280003627f0009b826e3f26d0609f825a3f26d0009b800036
  | 0, 8 => 0xf14007001c0ffff02dbdb6f7fdb6f02dbdb6f5bb6da6ffff6dabfb6da6f6d76daadb6da4afbd0c237b6da02dbd00036b6da02dbd00036
  | 0, 9 => 0x26b90095004406df790011b6f6d0c739001114645016790011025400063d83190c643006390011004400042900110000000219000000440
  | 0, 10 => 0x638c240c6a39a8030c258e663998030c240c6031800208240c60108001042404203180b6fb92dbd0047614739051900446036f9009502540
  | 0, 11 => 0x36fb40d7035c0036f9009502540036ab40d703480024ab40d7010800365b40d2035c00125b4042035c00360a00d003400a38c268e6031b0
  | 0, 12 => 0xdb6fb64d7935c0936fb64d7035c06fffb40d7b7fed6edab40d7b5aad4b6fb40d7935c0036ffdbff6ffdb036fd9bbd6ef5b036fb40d7035c0
  | 0, 13 => 0x18639861118440180f1c607181c01c5318719180461c33186011c6451803587091c24318031860118040b7ffb6dff035f6b5b5b6d6a035f6
  | 0, 14 => 0x900a1f60748080d8051f602d81c048051d202d81c0d80c0f606d8180d8000b600d8000c30c270c6c3180c00c27866e1998c00c07006c0180
  | 0, 15 => 0xd92f1f607da5c0d80f7ff6ffdbdbd80f72d6db5b5bd80f3f647d91c0d80f1f607d81c0d80f1b605d8140d80f1240590140d80a1f607d8080
  | 1, 0 => 0xdb60ab6d0db400db0c2f6c6db180d86f9f617d85c0fedf1ffbfd81f66ed51dbbad81f6da4f1f697d81c0fdbf1f607fefedb5ba1f6076eead
  | 1, 1 => 0x1c31d87081c6470c71d83181c6474925d8200bef490821d82001c6410000d8200080001c10487081c2070470c011804607db6fbf6d7db5c0
  | 1, 2 => 0x1c73d86111c6451c73d87191c6471c73d0519146471c7390411104441863d87191c6431c52d87191c2071472d87190c6071042d871908002
  | 1, 3 => 0x1c73fdf7b7dedf1c73b5c7371cdc1c73dd71b5c6c71c73fc75b1d6c71c73d8f391c6571c73d87193ce4f1c73d87191c6471c73d871918446
  | 1, 4 => 0xaaa9daaa41c6719c7bda71d1c6471e7bd879d1c6477df7d8719bef6f71c6d8719aa92a5c77d87199c7471d77d87191e7473cf3d87191c667
  | 1, 5 => 0xdc7fdf71fdc7c7c47cc711ec47871f7ffc7df1f7c71f1c6c7ce1f3871c7fdc71f1c7c7ffffdafbdbef7fbefbdafbd1c677924adafbd08012
  | 1, 6 => 0x3b8338ee13b878238c248e6239b82380258e2638b82380208e023838238000080020200200208e0010100100200402380820800082020838
  | 1, 7 => 0x2504241080e380238e0e3838e0e393831e0c78e08027862e18b8e08003820e0838e080020008002080000382040010400001000e0808
  | 1, 8 => 0x492525042f7fc9618425042e39a8410425862e3998410425042e3988410425042c318041040000082100400025042e188801002504263888
  | 1, 9 => 0x4304258e2e39982380258e2638b80200258e241090618425862e39b855562555be398ec10c27046e3988430c250c6e39886db525042f7fed
  | 1, 10 => 0xe384278e2e39b8e18427862e39b8e18427042e39a8c10427862e3998e08027862e18b8800027862410906384258e2e39b86384250c2e39a8
  | 1, 11 => 0x8e39278e6556d5c20c278e6c1190830c278e643190a288278e6410b08208278e6618988208278e6410908208270c64108082080208400000
  | 1, 12 => 0xe388278e6e38b8e288278e6e18b8e288278e6c10b0c208278e6e1898a388278e6638b8a388278e6430b08308278e663898a288278e6618b8
  | 1, 13 => 0xe38c4a38c8e323e38c260c6831a0e38c0208482120e38c278e6e39b8e38c278e6e39b8c30c278e6e3998c30c278e6c3190c30c270c6e3988
  | 1, 14 => 0xe38c278e6e39b8e38c278e6c31b0e38c278e6e39b8e38c278e6e39b8e38c270c6e39a8e38c270c6c31a0e38c038a4e2938e38c228e4a3938
  | 1, 15 => 0xe79c278e6e39bce38c6fbeeefbbbe38c6fbeeefbbbe38c279eee39bae38c278e6e7bb9e38c278e6e39b8e38c278e6e39b8e38c278e6e39b8
  | 2, 0 => 0xe3ce278f7e39b8efbd278e6f7ffdefbd278e6f3dfcebad278e6f7ff9ef9c278e6f7bbde7bc278e6e7fbdeb8d278e6f39f8e3ad278e6e3df8
  | 2, 1 => 0xf7de27dffe39bef7de27cf7e39bcf3ce27dffe39bab6da27dff410b6924a27dff41092f79c27deee39bee7dc279fee39bef38e27ce7e39b8
  | 2, 2 => 0x409280001200004000024a09fb8f3fee7fb9f8fb8f37ce7f39f8fb8c2fee6fb9b8e3efb78f7e3df8e3efb78f7e3df8ffff27dfff7fff
  | 2, 3 => 0x24f0c093824e3f249f5492f24bff26d0409b824a3f25b04092826e3f249049b286ca3f24906096825a3f24904092824a3f24900000000024
  | 2, 4 => 0xe004001000279c649ee27bbf2790609e827a3f2790409a826a3f2690609e825a3f25906096827a3f24906096825a3f24f3d093924e7f
  | 2, 5 => 0x27b0e09e827e3f25b0e096827e3f25b0c092826e3f2490e096825a3f23a0e08e027e39912ae244527e090120e004027e0901208000002400
  | 2, 6 => 0x360e09f827e1b27d0e09f827a3f26d0e09f825a3f26d0c09b824a3f23c0e09f82383a4a45e09f8911520240e09f80101202408009000000
  | 2, 7 => 0x27f0e09f827e3f27f0e00d027e2d27f0e09f827e3f27f0c09b826e3f27f0a08f023c3c27f08d2924a4a427f0800900242427f0e09f827e3f
  | 2, 8 => 0x6ff5e09f8b7f7f27f5e09f827f7f27f0edbfa6febf27f0e49fa27ebf27f0e09f827e3f27f0e09f827e3f27f0e09f827e3f27f0e09f803436
  | 2, 9 => 0x27fff49ff27fff27fff09fd27f7f27faf49ff27ebf27f5f49fa27fff27fce49fe27fbf27f3f09f927e7fb7fae2dfd27e3f27fae09fd27e3f
  | 2, 10 => 0x410465042e7b89e49043928e4a3f3ff3f8ff93fe7f3ff3d87991e6671e73f8ff91d6571d73f87593fe4f3cf3d8f393ce7f3c9048f283ca3f
  | 2, 11 => 0xe79c679eee7bbfe79c278e6e39bca698679ee65abfe38c679eee39ba8208679ee4109265946596ae7bbf24906596a65abfe38c678e6e7bb9
  | 2, 12 => 0x67f4e09f8a7f3f67f4a50d2e3dac27f0e59fa67ebfe3ace78e6e7fb9e3aca78e6e3db84124e5042e7f894124a5042e3d88e7f0e39f8e7e3f
  | 2, 13 => 0xa7f8e79fe67ebfa7f8e29fc27e3fa7f8a78f6434b4e3cce79fee39bae3cca78f6e39b88248e79fe410928248a78f64109067f4e59fae7fbf
  | 2, 14 => 0x480049200fca094800000009000000004920048000e7fce79fee7fbfe7fce79fee7fbfe7fce29fca7f3fe7fca78f6e3dbce7fc8209482524
  | 2, 15 => 0x90000240000000ec904bb28fca3f6c9049b28fca3f6c9049b28fca3f6c9040928b4a3f249049b286ca3fe8804ba20fca394a4a49295fca09
  | 3, 0 => 0xd8004bf28d8012f4904bf28eca3fb4904bf286ca3fb4904bf286ca3fb49042d2824a3ff0804bf28e883a91254bf284a55290004bf2848012
  | 3, 1 => 0xfc904bf28fca3ffc904b600fca2dfc9042d28b4a3ffc9003c20f083cfc9026442910a4fc900240090024fc904bf28fca3fd8004bf28fca1b
  | 3, 2 => 0xfc954bf28fcb7ffc906ff6afdabffc906ff6afdabffc904bf28fca3ffc904bf28fca3ffc904bf28fca3ffc904bf28fca3ffc904bf28d8036
  | 3, 3 => 0x5c73d9719fce4f4821d9200fce49fc9f5ff2ffcbfffc9f5bf2dfcb7ffc9c4ff2efcbbffeda4bfbdfca3ffc9a4bf2dfca3ffdb54bf28fef7f
  | 3, 4 => 0xfefbdbfbdfce7ffdf7dbf39fef7ffcf3dbf39fce7ffcf3da7199c667fcd2dbf39fca3f9c73dbf395c6579042dbf3948012fcb1dbf28fce7f
  | 3, 5 => 0x82086fae64909049256d242fffc949046d242ffb89490425042f398848006d242fda8941046d242eb98800006d24249080ff906bfe8ffa3f
  | 3, 6 => 0x6f946dbeaffbbf27906dbea6fabf6d946db6affbbf24906db6a6dabfeb8c6fae6ffbb9eb8c278e6f39b8ca086fae6fda99e38c6fae6eb9b8
  | 3, 7 => 0xfd946ff6affbbffd944bf28feb3ffd9427442f39acfc906ff6afdabfd1046ff6aeb99a90006ff6a49092ef9c6fbeeffbbfe79c6fbeeefbbf
  | 3, 8 => 0xb7986ffee6fabfb6986ffee6dabff38c6ffeeeb9baf38c27ce6e39b892086ffee49092920827ce641090ff946ffeaffbbffd946ff6affbbf
  | 3, 9 => 0xdb0c6ffeeffb9bdb0c6ffeedb192ff986ffeeffabffe986ffeefdabffe986ffeefdabffe984bfacfca3ffe9827ce6d10b4f79c6ffeeefbbf
  | 3, 10 => 0xff9c6fee6ffbbdff9c6f6c6ffbadff9c4bfacfeb3fff9c67deef7bbfff9c27ce6f39bcff9c0248492124ff9c6ffeeffbbffb8c6ffeeffbbb
  | 3, 11 => 0xffde6ffffffbbf924a6ffff49092ffbd6ffeefffffff9c6ffeeffbbfff9c6ffeeffbbfff9c6ffeefb9beff9c6ffeedb1b6ff9c6ffeeffbbf
  | 3, 12 => 0xb7f0e2df827e3f9240ebff849012fdb0ebf68ffe3ffdb0cbf28fee3f6ff0e9bf8ffe3f6ff0e09f8b7e3f27f0e9bf86fe3f4920e9240ffe09
  | 3, 13 => 0xfffca7cf6f3dbcfff0ebff8ffe3ffff0cbfb8fee3ffff0e2df8b7e3ffff08249092424fed0ebff8fda3ffed0cbfb8fca3fb7f0ebff86fe3f
  | 3, 14 => 0x4104fd242eb9884104b5042e39882490fd242490a40000fd242490800000b50424108000009000000000fffcefffefffbffffcefffefffbf
  | 3, 15 => 0x4925b5042f3dc84925b5042d35c04925d82009e74149259092892552492590000925404800fd242fda890120fd2426fe890000fd2426da89
  | 4, 0 => 0x4925fd242fffc94925fd242db5c04925fd242fffc94925fd242fffc94925fd242db5c04925d9200fef494925f0040b7f494925d0000b6f49
  | 4, 1 => 0x4b6ffd2d7fffc94b6fb40d7935c06db5fd242fffed6db590000b6f6d4925fdb6afffdb4925fd242fffc94925fd242fffc94925fd242fffc9
  | 4, 2 => 0xe9a5ffa62ffff96ba5fdae2ffff95d77fd75bfffcf5d77d87199e7471c73fd75b5d6c7d92fff647fffc9d92f9f607da5c0d80fff647d91c0
  | 4, 3 => 0xebad9208492560cb2dffae6fffd9cb2dff2c6fffc9cb2db78e6d35d0e38cffae6eb9b8e38cb78e6e39b88208ffae6490908208b78e641090
  | 4, 4 => 0x6db5fd242fffed6db5d0928b6f7f4925fdb6afffdb2490fdb6a6dabfebadffae6ffff9ebadff2c6fffe9ebadffae6ffff9ebadb78e6f3df8
  | 4, 5 => 0x4b65fdbfafffdb4b65fd2d2fffc927f0fdbfa6febf27f0fd2d24b4a427f0f09f827e3f0240fdbfa490926db5fdb6afffff6db5fdb6afffff
  | 4, 6 => 0xeffdb78f6f3dfc6ff5fdbfafffff6ff5fdbfafffff6ff5fdbfadb5f66ff5fd2d2fffed6ff5f09f8b7f7f6ff5b58f2f3dfc6ff59009092564
  | 4, 7 => 0xd925fff6afffdbd925ff642fffc9d925dbf28da552fc90fff6afdabffc90fff6afdabffc90dbf28fca3f9000fff6a49092effdffbfefffff
  | 4, 8 => 0xdb2dfffeedb5d2fdb5fff6affffffdb5ff642fffedfdb5fff6affffffdb5fff6affffffdb5dbf28fef7ffdb5b7c62f3dfcfdb59240092564
  | 4, 9 => 0x924ab74d741080924ada79d08002924a9249524a09924a9249500000fff5ffffafffffffbdfffeefffffffbdfffeefffffffbdb7ce6f3dfc
  | 4, 10 => 0x924afffff49092924afffff49092924aff6d749080924afffff49092924afffff49092924adbfbd48012924af2dfd01012924ab7cf741090
  | 4, 11 => 0xda4f9f697d81c0936ffffff4b5d2936fb64d7035c0926bfffff494d2b6dafffff490b6b6da92dbd00036924afffff6da9b924afffff49092
  | 4, 12 => 0xd34eb74d7e3988f2cafffffe98bab3cafffff6b8ba9f7ffffff5f7d79e7bfffff5d6d79e7bfffff594d69e7bda79d1c647da4ffffffd91d2
  | 4, 13 => 0x924afffff6da9bf3cefffffeb9baf3cefffffcb1b2f3cefffffeb9baf3ceb7cf7e39b8f3ce9249582120d34efffffeb99ad34efffffcb192
  | 4, 14 => 0xb7faf2dfd27e3fb7fab7cf763cbcb7fa9249502424936afffff6fe9b936afffff4b492b6dafffff6dabfb6dafffff490b6b6dad2dbd24a3f
  | 4, 15 => 0xfeda9249590024da4affffffda9bda4afffffd9092f7fefffffeffbff7feb7cf7e3dbcb7fafffff6febfb7fafffff4b4b6b7fafffff6febf
  | 5, 0 => 0xffdefffffffbbfffdeb7cf7f39bcfedaffffffdabffedafffffd90b6fedaffffffdabffedaffffffdabffedadbfbdfca3ffedab7cf7f18bc
  | 5, 1 => 0xdb6fffffffffdbdb6fffffffffdbdb6ffffffdb5d2db6fff6d7fffc9db6fb7cf7f3dd8db6f9249592540fffafffffffebfffdefffffffbbf
  | 5, 2 => 0xffffdbfbdfef7fffff9249592564fffffffffffffffffffffffdb5f6fffff2dfdb7f7fffff9249592564fbeffffffffffbfbefb7cf7f3df8
  | 5, 3 => 0xffff9f697da5e4ffffb64d7935e4ffffb64d7935e4ffff9249592564ffff92dbd92576ffff92495b6f6dffff9249592564ffffffffffffff
  | 5, 4 => 0xffffb74d7d35e4ffff93cb5f2d7cffffb2cf5b3d7cffffdafbd9e777ffffda79dbef6fffffda79d9e767ffffda79d9a566ffffda6959e765
  | 5, 5 => 0xffffb7cf7f3dfcffffb7cf7f3dfcffffb7cf7f3dfcffffb7cf7f3dfcffffb7cf7d35f4ffffb7cf7f3dfcffffb7cf7f3dfcffffb74d7f3dec
  | 5, 6 => 0xfffff2dfdb7f7ffffff2dfd93576fffff24d5b7f6dffffd2dbdb6f7fffffd2dbd92576ffffd2495b6f6dffffb7dfff3dfeffffb7cf7f7ffd
  | 5, 7 => 0xffffdbfbdfef7fffffdbfbdda576ffffdb695fef6dffffdb695da564fffff7dfff7ffffffff7dfff7ffffffff7dfff7ffffffff7dfff7fff
  | 5, 8 => 0xffffffffffffffffffffffffbdfefffffffffdb5f6ffffffffffffffffffffef7ffffdffffff6d7fffedffffff6d7db5e4ffffdbfbdfef7f
  | 5, 9 => 0xfffffffffdb5f6ffffffffffffffffffffffffffffffffffef7ffffdffffff6d7fffedffffff6d7db5e4fffffbffdfff7fffffffffffffff
  | 5, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdfefffffffffdf7f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 726 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 552 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 600 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 672 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 696 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 720 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 726 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 6 720 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_528_576 : ∀ i, 528 ≤ i → i < 576 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_624_672 : ∀ i, 624 ≤ i → i < 672 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_672_720 : ∀ i, 672 ≤ i → i < 720 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_726 : ∀ i, 672 ≤ i → i < 726 → wireDOK i = true := range_split wjoin_672_720 wcheck_720
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_726 : ∀ i, 576 ≤ i → i < 726 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_726
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_726 : ∀ i, 384 ≤ i → i < 726 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_726
private theorem wjoin_0_726 : ∀ i, 0 ≤ i → i < 726 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_726
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 726 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_726 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 726 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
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
private theorem z3_c0 : span (Z 3) 9 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 2 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 66 → Z 4 i = true := span_ok z4_c2
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 66 → Z 4 i = true := range_split z4_m0_0 z4_b2
private theorem z4 : ∀ i, 0 ≤ i → i < 66 → Z 4 i = true := z4_m1_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 32 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok z5_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c2 : span (Z 5) 32 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok z5_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c3 : span (Z 5) 32 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok z5_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c4 : span (Z 5) 32 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok z5_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c5 : span (Z 5) 32 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok z5_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c6 : span (Z 5) 32 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok z5_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c7 : span (Z 5) 32 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok z5_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c8 : span (Z 5) 32 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok z5_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c9 : span (Z 5) 32 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok z5_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c10 : span (Z 5) 32 320 = true := by decide +kernel
private theorem z5_b10 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok z5_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c11 : span (Z 5) 32 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok z5_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c12 : span (Z 5) 32 384 = true := by decide +kernel
private theorem z5_b12 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok z5_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c13 : span (Z 5) 10 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 426 → Z 5 i = true := span_ok z5_c13
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 426 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 426 → Z 5 i = true := range_split z5_m1_2 z5_m0_6
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 426 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 426 → Z 5 i = true := z5_m3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 32 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok z6_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c7 : span (Z 6) 32 224 = true := by decide +kernel
private theorem z6_b7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok z6_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c8 : span (Z 6) 32 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok z6_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c9 : span (Z 6) 32 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok z6_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c10 : span (Z 6) 32 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok z6_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c11 : span (Z 6) 32 352 = true := by decide +kernel
private theorem z6_b11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok z6_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c12 : span (Z 6) 32 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok z6_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c13 : span (Z 6) 32 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok z6_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c14 : span (Z 6) 32 448 = true := by decide +kernel
private theorem z6_b14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok z6_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c15 : span (Z 6) 32 480 = true := by decide +kernel
private theorem z6_b15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok z6_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c16 : span (Z 6) 32 512 = true := by decide +kernel
private theorem z6_b16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok z6_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c17 : span (Z 6) 32 544 = true := by decide +kernel
private theorem z6_b17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok z6_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c18 : span (Z 6) 32 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 608 → Z 6 i = true := span_ok z6_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c19 : span (Z 6) 32 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 640 → Z 6 i = true := span_ok z6_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c20 : span (Z 6) 32 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 672 → Z 6 i = true := span_ok z6_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c21 : span (Z 6) 32 672 = true := by decide +kernel
private theorem z6_b21 : ∀ i, 672 ≤ i → i < 704 → Z 6 i = true := span_ok z6_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c22 : span (Z 6) 32 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 736 → Z 6 i = true := span_ok z6_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c23 : span (Z 6) 32 736 = true := by decide +kernel
private theorem z6_b23 : ∀ i, 736 ≤ i → i < 768 → Z 6 i = true := span_ok z6_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c24 : span (Z 6) 32 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 800 → Z 6 i = true := span_ok z6_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c25 : span (Z 6) 32 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 832 → Z 6 i = true := span_ok z6_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c26 : span (Z 6) 32 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 864 → Z 6 i = true := span_ok z6_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c27 : span (Z 6) 32 864 = true := by decide +kernel
private theorem z6_b27 : ∀ i, 864 ≤ i → i < 896 → Z 6 i = true := span_ok z6_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c28 : span (Z 6) 32 896 = true := by decide +kernel
private theorem z6_b28 : ∀ i, 896 ≤ i → i < 928 → Z 6 i = true := span_ok z6_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c29 : span (Z 6) 32 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 960 → Z 6 i = true := span_ok z6_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c30 : span (Z 6) 32 960 = true := by decide +kernel
private theorem z6_b30 : ∀ i, 960 ≤ i → i < 992 → Z 6 i = true := span_ok z6_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c31 : span (Z 6) 32 992 = true := by decide +kernel
private theorem z6_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 6 i = true := span_ok z6_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c32 : span (Z 6) 32 1024 = true := by decide +kernel
private theorem z6_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 6 i = true := span_ok z6_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c33 : span (Z 6) 32 1056 = true := by decide +kernel
private theorem z6_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 6 i = true := span_ok z6_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c34 : span (Z 6) 32 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 6 i = true := span_ok z6_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c35 : span (Z 6) 32 1120 = true := by decide +kernel
private theorem z6_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 6 i = true := span_ok z6_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c36 : span (Z 6) 32 1152 = true := by decide +kernel
private theorem z6_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 6 i = true := span_ok z6_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c37 : span (Z 6) 32 1184 = true := by decide +kernel
private theorem z6_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 6 i = true := span_ok z6_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c38 : span (Z 6) 32 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 6 i = true := span_ok z6_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c39 : span (Z 6) 32 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 6 i = true := span_ok z6_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c40 : span (Z 6) 32 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 6 i = true := span_ok z6_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c41 : span (Z 6) 32 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 6 i = true := span_ok z6_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c42 : span (Z 6) 32 1344 = true := by decide +kernel
private theorem z6_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 6 i = true := span_ok z6_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c43 : span (Z 6) 32 1376 = true := by decide +kernel
private theorem z6_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 6 i = true := span_ok z6_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c44 : span (Z 6) 32 1408 = true := by decide +kernel
private theorem z6_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 6 i = true := span_ok z6_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c45 : span (Z 6) 32 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 6 i = true := span_ok z6_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c46 : span (Z 6) 32 1472 = true := by decide +kernel
private theorem z6_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 6 i = true := span_ok z6_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c47 : span (Z 6) 32 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 6 i = true := span_ok z6_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c48 : span (Z 6) 32 1536 = true := by decide +kernel
private theorem z6_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 6 i = true := span_ok z6_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c49 : span (Z 6) 32 1568 = true := by decide +kernel
private theorem z6_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 6 i = true := span_ok z6_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c50 : span (Z 6) 32 1600 = true := by decide +kernel
private theorem z6_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 6 i = true := span_ok z6_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c51 : span (Z 6) 32 1632 = true := by decide +kernel
private theorem z6_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 6 i = true := span_ok z6_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c52 : span (Z 6) 32 1664 = true := by decide +kernel
private theorem z6_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 6 i = true := span_ok z6_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c53 : span (Z 6) 32 1696 = true := by decide +kernel
private theorem z6_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 6 i = true := span_ok z6_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c54 : span (Z 6) 32 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 6 i = true := span_ok z6_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c55 : span (Z 6) 32 1760 = true := by decide +kernel
private theorem z6_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 6 i = true := span_ok z6_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c56 : span (Z 6) 32 1792 = true := by decide +kernel
private theorem z6_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 6 i = true := span_ok z6_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c57 : span (Z 6) 32 1824 = true := by decide +kernel
private theorem z6_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 6 i = true := span_ok z6_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c58 : span (Z 6) 15 1856 = true := by decide +kernel
private theorem z6_b58 : ∀ i, 1856 ≤ i → i < 1871 → Z 6 i = true := span_ok z6_c58
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := range_split z6_b20 z6_b21
private theorem z6_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := range_split z6_b22 z6_b23
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := range_split z6_b26 z6_b27
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 6 i = true := range_split z6_b30 z6_b31
private theorem z6_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 6 i = true := range_split z6_b32 z6_b33
private theorem z6_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 6 i = true := range_split z6_b34 z6_b35
private theorem z6_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 6 i = true := range_split z6_b36 z6_b37
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 6 i = true := range_split z6_b40 z6_b41
private theorem z6_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 6 i = true := range_split z6_b42 z6_b43
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 6 i = true := range_split z6_b44 z6_b45
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 6 i = true := range_split z6_b46 z6_b47
private theorem z6_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 6 i = true := range_split z6_b48 z6_b49
private theorem z6_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 6 i = true := range_split z6_b50 z6_b51
private theorem z6_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 6 i = true := range_split z6_b52 z6_b53
private theorem z6_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 6 i = true := range_split z6_b54 z6_b55
private theorem z6_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 6 i = true := range_split z6_b56 z6_b57
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 6 i = true := range_split z6_m0_20 z6_m0_21
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 6 i = true := range_split z6_m0_24 z6_m0_25
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m0_26 z6_m0_27
private theorem z6_m1_14 : ∀ i, 1792 ≤ i → i < 1871 → Z 6 i = true := range_split z6_m0_28 z6_b58
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 1871 → Z 6 i = true := range_split z6_m2_6 z6_m1_14
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1871 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1871 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1871 → Z 6 i = true := z6_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 32 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok z7_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c27 : span (Z 7) 32 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok z7_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 32 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok z7_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c31 : span (Z 7) 32 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok z7_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c32 : span (Z 7) 22 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1046 → Z 7 i = true := span_ok z7_c32
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1046 → Z 7 i = true := range_split z7_m4_0 z7_b32
private theorem z7 : ∀ i, 0 ≤ i → i < 1046 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 16 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := z8_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 1 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok z9_c0
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_b0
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
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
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

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 10 := S_full.noCircuit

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
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446743803038580736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743803038580736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446743803038580736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Part1

namespace Part2
def σ : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def rf (x : Fin 7 → Bool) : Bool := (fun x : Fin 7 → Bool => (340282366920608351175188459014487801856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351175188459014487801856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 12 ≤ t := by
  have dep : ∃ x : Fin 7 → Bool, rf (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ rf x :=
    ⟨(fun i => (40 : ℕ).testBit i.val), by decide +kernel⟩
  have nc0 : ∃ y z : Fin 6 → Bool, rf (Fin.snoc y false) ≠ rf (Fin.snoc z false) :=
    ⟨(fun i => (14 : ℕ).testBit i.val), (fun i => (0 : ℕ).testBit i.val), by decide +kernel⟩
  have eq0 : (fun y : Fin 6 → Bool => rf (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446720713294397440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ x : Fin 6 → Bool, rf (Fin.snoc x false) = (fun x : Fin 6 → Bool => (18446720713294397440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) y
  have nc1 : ∃ y z : Fin 6 → Bool, rf (Fin.snoc y true) ≠ rf (Fin.snoc z true) :=
    ⟨(fun i => (14 : ℕ).testBit i.val), (fun i => (0 : ℕ).testBit i.val), by decide +kernel⟩
  have eq1 : (fun y : Fin 6 → Bool => rf (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446743803038580736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ x : Fin 6 → Bool, rf (Fin.snoc x true) = (fun x : Fin 6 → Bool => (18446743803038580736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) y
  have hp := H.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920608351175188459014487801856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t h
  obtain ⟨b,u,hu,hr⟩ := H.gate_elim_two 6 rf t dep (by intro c; cases c <;> assumption) hp
  cases b
  · rw [eq0] at hr
    have hh := Part0.lower u hr
    omega
  · rw [eq1] at hr
    have hh := Part1.lower u hr
    omega
end Part2

def witness : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351175188459014487801856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_109933__k12
theorem PEqualNP.Outside.V_meta_109933__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351175188459014487801856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351175188459014487801856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109933__k12.upper, PEqualNP.Outside.V_meta_109933__k12.Part2.lower⟩
