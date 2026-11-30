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

namespace PEqualNP.Outside.V_meta_78325__k11_aux

def fromLimbs (words : List Nat) : Nat :=
  words.foldr (fun low high => low + (high <<< 64)) 0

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

def xs256 : List Nat :=
  [(fromLimbs [12297829382473034410, 12297829382473034410, 12297829382473034410, 12297829382473034410]),
   (fromLimbs [14757395258967641292, 14757395258967641292, 14757395258967641292, 14757395258967641292]),
   (fromLimbs [17361641481138401520, 17361641481138401520, 17361641481138401520, 17361641481138401520]),
   (fromLimbs [18374966859414961920, 18374966859414961920, 18374966859414961920, 18374966859414961920]),
   (fromLimbs [18446462603027742720, 18446462603027742720, 18446462603027742720, 18446462603027742720]),
   (fromLimbs [18446744069414584320, 18446744069414584320, 18446744069414584320, 18446744069414584320]),
   (fromLimbs [0, 18446744073709551615, 0, 18446744073709551615]),
   (fromLimbs [0, 0, 18446744073709551615, 18446744073709551615])]

theorem closeLower {dm T L : Nat} {roots : List Nat} (pairs : List (Nat × Nat))
    (hNo : ∀ s < L, ¬ RunD dm (T &&& dm) s (roots.map (· &&& dm)))
    (hd : dm &&& mask256 = dm) (hncB : isConstB dm T = false)
    (hndRoots : (roots.map (· &&& dm)).Nodup)
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& dm)).sublists,
      zs ≠ roots.map (· &&& dm) → unorientedCov pairs zs = false) :
    Lower dm roots T L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dm T := by
    intro hc
    have ht := (isConstB_iff dm T).2 hc
    rw [hncB] at ht
    contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  let xs := roots.map (· &&& dm)
  have hperm_sub : ∃ zs, zs.Sublist xs ∧ ws.Perm zs := by
    refine ⟨xs.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hndRoots)).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xs
  · subst zs
    exact hNo s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := hproper zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad
    contradiction

theorem closeRootSimple {dm T L : Nat} {ws : List Nat}
    {S : Nat → Nat → List Nat} {N : Nat → Nat} {idx : Nat → List Nat → Nat}
    {cutHit : Nat → List Nat → Bool}
    (hbar : ∀ s < L, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i))
    (hroot : ∀ s < L, ws.length ≤ s + 1 →
      (cutHit s ws || found S N idx s ws) = true)
    (hcutsound : ∀ {s ys}, cutHit s ys = true → ¬ RunD dm (T &&& dm) s ys) :
    ∀ s < L, ¬ RunD dm (T &&& dm) s ws := by
  intro s hs hrun
  have hr := hroot s hs (run_len hrun)
  rw [Bool.or_eq_true] at hr
  rcases hr with hc | hf
  · exact hcutsound hc hrun
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact hbar s hs _ hf.1 (Run.perm hf.2 hrun)

theorem closeRoot {dm T L : Nat} {ws : List Nat}
    {S : Nat → Nat → List Nat} {N : Nat → Nat} {idx : Nat → List Nat → Nat}
    {cutHit : Nat → List Nat → Bool} (pairs : List (Nat × Nat))
    (hd : dm &&& mask256 = dm)
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 &&
      !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hbar : ∀ s < L, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i))
    (hroot : ∀ s < L, ws.length ≤ s + 1 →
      (!coversP pairs s ws || cutHit s ws || found S N idx s ws) = true)
    (hcutsound : ∀ {s ys}, cutHit s ys = true → ¬ RunD dm (T &&& dm) s ys) :
    ∀ s < L, ¬ RunD dm (T &&& dm) s ws := by
  intro s hs hrun
  have hc := coversP_ok hd pairs hpairs hrun
  have hr := hroot s hs (run_len hrun)
  simp only [hc, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact hcutsound hcut hrun
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact hbar s hs _ hf.1 (Run.perm hf.2 hrun)

def directStep (d T : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, ws => ws == [T &&& d]
  | s + 1, ws =>
    decide (ws.length ≤ s + 2) && coversP pairs (s + 1) ws &&
      nextD d (s + 2 - ws.length) ws (directStep d T pairs s)

theorem directStep_complete {d T : Nat} (hd : d &&& mask256 = d) (pairs : List (Nat × Nat))
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true) :
    ∀ s ws, RunD d (T &&& d) s ws → directStep d T pairs s ws = true := by
  intro s
  induction s with
  | zero =>
    intro ws h
    have hw := zero_done h rfl
    simp [directStep, hw]
  | succ s ih =>
    intro ws h
    simp only [directStep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨run_len h, coversP_ok hd pairs hp h⟩,
      nextD_complete h s rfl ws (List.Perm.refl _) _ ih⟩

theorem directLower {d T L : Nat} {roots : List Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (hnc : isConstB d T = false)
    (hn : (roots.map (· &&& d)).Nodup)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& d)).sublists,
      zs ≠ roots.map (· &&& d) → unorientedCov pairs zs = false)
    (ht : ∀ s : Fin L, directStep d T pairs s.val (roots.map (· &&& d)) = false) :
    Lower d roots T L := by
  apply closeLower pairs _ hd hnc hn hp hproper
  intro s hs h
  have yes := directStep_complete hd pairs hp s _ h
  have no := ht ⟨s, hs⟩
  change directStep d T pairs s (roots.map (· &&& d)) = false at no
  rw [yes] at no
  contradiction

theorem projZero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
    rw [ih]
    rfl

def wireEntry (tab : Nat → Nat × Nat × Nat) (limit i : Nat) : Nat × Nat × Nat :=
  if i < limit then tab i else (0, 0, 0)

def wireAudit (tab : Nat → Nat × Nat × Nat) (as₁ as₂ : List Nat) (i : Nat) : Bool :=
  let e := tab i
  e.2.1 == projBit as₁ e.1 && e.2.2 == projBit as₂ e.1

theorem wireEntryOk {tab : Nat → Nat × Nat × Nat} {as₁ as₂ : List Nat} {n : Nat}
    (h : span (wireAudit tab as₁ as₂) n 0 = true) (i : Nat) :
    wireEntry tab n i = ((wireEntry tab n i).1, projBit as₁ (wireEntry tab n i).1, projBit as₂ (wireEntry tab n i).1) := by
  by_cases hi : i < n
  · have hw := span_ok h i (Nat.zero_le i) (by omega)
    simp only [wireAudit, Bool.and_eq_true, beq_iff_eq] at hw
    simp [wireEntry, hi, hw.1.symm, hw.2.symm]
  · simp [wireEntry, hi, projZero]

theorem mapEntryOk {tab : Nat → Nat × Nat × Nat} {as₁ as₂ : List Nat} {n : Nat}
    (h : span (wireAudit tab as₁ as₂) n 0 = true) (ids : List Nat) :
    ids.map (wireEntry tab n) = (ids.map (fun i => (wireEntry tab n i).1)).map
        (fun w => (w, projBit as₁ w, projBit as₂ w)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact wireEntryOk h i

namespace Dom0
def dm : Nat := 0xf0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 7), (6, 14), (12, 13), (5, 13), (6, 7), (12, 14)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom0

namespace Dom1
def dm : Nat := 0xff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(9, 11), (10, 14), (12, 13), (9, 13), (10, 11), (12, 14)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom1

namespace Dom2
def dm : Nat := 0xff000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(25, 27), (26, 30), (28, 29), (25, 29), (26, 27), (28, 30)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom2

namespace Dom3
def dm : Nat := 0xff0000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(41, 43), (42, 46), (44, 45), (41, 45), (42, 43), (44, 46)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom3

namespace Dom4
def dm : Nat := 0xff000000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(49, 51), (50, 54), (52, 53), (49, 53), (50, 51), (52, 54)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom4

namespace Dom5
def dm : Nat := 0xf0000000f000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(25, 27), (26, 58), (56, 57), (25, 57), (26, 27), (56, 58)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom5

namespace Dom6
def dm : Nat := 0xf000f0000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(41, 43), (42, 58), (56, 57), (41, 57), (42, 43), (56, 58)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom6

namespace Dom7
def dm : Nat := 0xf0f000000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(49, 51), (50, 58), (56, 57), (49, 57), (50, 51), (56, 58)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom7

namespace Dom8
def dm : Nat := 0x2222000022220000
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(21, 29), (25, 57), (49, 53), (21, 53), (25, 29), (49, 57)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom8

namespace Dom9
def dm : Nat := 0x4444444400000000
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(38, 46), (42, 58), (50, 54), (38, 54), (42, 46), (50, 58)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom9

namespace Dom10
def dm : Nat := 0xffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(1, 3), (2, 3), (5, 13), (9, 13)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom10

namespace Dom11
def dm : Nat := 0xf0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 7), (5, 13), (6, 7), (6, 22)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom11

namespace Dom12
def dm : Nat := 0xffff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(17, 19), (18, 19), (18, 22), (21, 29)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom12

namespace Dom13
def dm : Nat := 0xf0f00000f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 7), (5, 13), (5, 37), (6, 7)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom13

namespace Dom14
def dm : Nat := 0xffff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (38, 46)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom14

namespace Dom15
def dm : Nat := 0xf000f000f000f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 7), (6, 22), (52, 53), (21, 53), (6, 7), (52, 54)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 4 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom15

namespace Dom16
def dm : Nat := 0xff000000ff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(17, 19), (18, 19), (18, 22), (21, 53)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom16

namespace Dom17
def dm : Nat := 0xff00ff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(33, 35), (33, 37), (34, 35), (38, 54)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom17

namespace Dom18
def dm : Nat := 0xf000f000f000f00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(9, 11), (10, 11), (25, 57), (41, 57)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom18

namespace Dom19
def dm : Nat := 0xf0f00000f0f0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(17, 19), (18, 19), (25, 57), (49, 57)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom19

namespace Dom20
def dm : Nat := 0xf0f0f0f00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(33, 35), (34, 35), (41, 57), (49, 57)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom20

namespace Dom21
def dm : Nat := 0x2222222222222222
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 13), (5, 37), (9, 13), (41, 57)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom21

namespace Dom22
def dm : Nat := 0x3333000033330000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(21, 29), (21, 53), (25, 29), (28, 29)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom22

namespace Dom23
def dm : Nat := 0x4444444444444444
def roots : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (26, 58)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom23

namespace Dom24
def dm : Nat := 0x5555555500000000
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(38, 46), (38, 54), (42, 46), (44, 46)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom24

namespace Dom25
def dm : Nat := 0xaaaa0000aaaa0000
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(17, 19), (21, 29), (21, 53), (25, 29)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom25

namespace Dom26
def dm : Nat := 0xcccccccc00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(34, 35), (38, 46), (38, 54), (42, 46)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom26

namespace Dom27
def dm : Nat := 0xff000000ff000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(25, 27), (25, 29), (25, 57), (26, 27)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom27

namespace Dom28
def dm : Nat := 0xff00ff0000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(41, 43), (41, 45), (41, 57), (42, 43)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom28

namespace Dom29
def dm : Nat := 0xffff000000000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(49, 51), (49, 53), (49, 57), (50, 51)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 5 := directLower pairs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom29

namespace Dom30
def dm : Nat := 0xffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(20, 22), (6, 7), (5, 13), (9, 11), (18, 22), (28, 29), (9, 13), (6, 22), (6, 14), (18, 19), (21, 29), (12, 14), (21, 22)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 6
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x1f16380d
  | 5, 0 => (fromLimbs [1504623848280685578, 9177772786224971606, 13214388893529675851])
  | 4, 0 => 0xe0c3f1ac466d415d
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x33333333, 0x1c6d, 0x464)
  | 1 => (0x55555555, 0xbb3, 0x1991)
  | 2 => (0x88888888, 0x0, 0x20a)
  | 3 => (0xaaaaaaaa, 0x144c, 0x66e)
  | 4 => (0xcccccccc, 0x392, 0x1b9b)
  | 5 => (0xe0e0e0e0, 0x1586, 0x1df7)
  | 6 => (0xee00ee00, 0x48, 0xd6c)
  | 7 => (0xeeeeeeee, 0x17de, 0x1fff)
  | 8 => (0xf0f0f0f0, 0x1da7, 0x1df7)
  | 9 => (0xff00ff00, 0x868, 0xd6c)
  | 10 => (0xffff0000, 0x1631, 0x16b1)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,8,9,10]
  | 5, 0 => [3,4,7,8,9,10]
  | 5, 1 => [1,4,8,9,10]
  | 5, 2 => [2,3,4,8,9,10]
  | 5, 3 => [0,3,4,8,9,10]
  | 5, 4 => [0,3,8,9,10]
  | 5, 5 => [1,3,4,8,9,10]
  | 4, 0 => [3,4,5,9,10]
  | 4, 1 => [3,4,6,8,10]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 11 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 11)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 11 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [2240039493432154016, 4559817812446127856, 16253069631100826788, 4281165964])
  | 5, 0 => (fromLimbs [712338111653047988, 2173521041302962163, 2425296199244724237, 3185559587462596622, 3796758301779018679, 6241016635668075350, 7131203952768182706, 8231901086371194188, 10901378228095896199, 12073878010643454150, 12978212645236346864, 14114644924532949126, 15408963659190182678, 16402004456774370378, 18154097362716339698])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3764
  | 5, 0 => 0xc54954996a18972
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | 1 => checkCutEntry Dom10.dm Dom10.roots 5 s ws hint
  | 2 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 3 => checkCutEntry Dom12.dm Dom12.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 2 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6x0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 7) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 7, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 7, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 7 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom30

namespace Dom31
def dm : Nat := 0xffff0000ffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(36, 37), (5, 7), (6, 14), (10, 11), (33, 37), (44, 46), (10, 14), (5, 37), (5, 13), (33, 35), (38, 46), (12, 13), (38, 37)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 1
  | 5 => 6
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x3b576e79
  | 5, 0 => (fromLimbs [1503759189628937317, 8925744900385975436, 15046904271386834110])
  | 4, 0 => 0xc4efad0f506e7f2e
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0x333300003333, 0xbb3, 0x1991)
  | 1 => (0x555500005555, 0x1c6d, 0x464)
  | 2 => (0x888800008888, 0x0, 0x20a)
  | 3 => (0xaaaa0000aaaa, 0x392, 0x1b9b)
  | 4 => (0xcccc0000cccc, 0x144c, 0x66e)
  | 5 => (0xe0e00000e0e0, 0x1586, 0x1df7)
  | 6 => (0xee000000ee00, 0x48, 0xd6c)
  | 7 => (0xeeee0000eeee, 0x17de, 0x1fff)
  | 8 => (0xf0f00000f0f0, 0x1da7, 0x1df7)
  | 9 => (0xff000000ff00, 0x868, 0xd6c)
  | 10 => (0xffff00000000, 0x1631, 0x16b1)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,4,8,9,10]
  | 5, 0 => [1,4,8,9,10]
  | 5, 1 => [2,3,4,8,9,10]
  | 5, 2 => [0,3,4,8,9,10]
  | 5, 3 => [0,3,8,9,10]
  | 5, 4 => [3,4,7,8,9,10]
  | 5, 5 => [1,3,4,8,9,10]
  | 4, 0 => [3,4,5,9,10]
  | 4, 1 => [3,4,6,8,10]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 11 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 11)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 11 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => (fromLimbs [788673759310238525, 1285515116756397922, 9583892202561957497, 3434189620])
  | 5, 0 => (fromLimbs [398647508611460381, 1511408595209566574, 4276007837926612545, 4325936291834715189, 4865212711948886179, 7431392866457020965, 8013857562473148144, 9701937923837417122, 10968079568533649285, 12087184721354372516, 14652167846980389460, 15238744583304241621, 15794190550434164100, 16300016966448276191, 17012818857297403469])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2537
  | 5, 0 => 0x9096a1b550d2569
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | 1 => checkCutEntry Dom10.dm Dom10.roots 5 s ws hint
  | 2 => checkCutEntry Dom13.dm Dom13.roots 5 s ws hint
  | 3 => checkCutEntry Dom14.dm Dom14.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 2 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom13.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4x0 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := z4x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := z5x0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := z6x0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 7) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 7, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 7, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 7 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom31

namespace Dom32
def dm : Nat := 0xff00ff00ff00ff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(1, 3), (2, 3), (5, 37), (6, 22), (18, 22)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa5e2e6eb
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom16.dm Dom16.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom16.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom32

namespace Dom33
def dm : Nat := 0xf0f0f0f0f0f0f0f
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(1, 3), (2, 3), (25, 57), (41, 57), (49, 57)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf0260ba
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom18.dm Dom18.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom18.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom33

namespace Dom34
def dm : Nat := 0x3333333333333333
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 13), (5, 37), (9, 13), (12, 13), (41, 57)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x653667d8
  | 5, 0 => 0x653667d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom21.dm Dom21.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom21.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom34

namespace Dom35
def dm : Nat := 0x5555555555555555
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (12, 14), (26, 58)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc99170a
  | 5, 0 => 0xc99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom23.dm Dom23.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom23.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom35

namespace Dom36
def dm : Nat := 0xaaaaaaaaaaaaaaaa
def roots : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(1, 3), (5, 13), (5, 37), (9, 13), (41, 57)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5e605c4a
  | 5, 0 => 0x5e605c4a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom21.dm Dom21.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom21.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom36

namespace Dom37
def dm : Nat := 0xcccccccccccccccc
def roots : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(2, 3), (6, 14), (6, 22), (10, 14), (26, 58)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd4898dc3
  | 5, 0 => 0xd4898dc3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom23.dm Dom23.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom23.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom37

namespace Dom38
def dm : Nat := 0xf0f0f0f0f0f0f0f0
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(5, 7), (5, 13), (5, 37), (6, 7), (6, 22)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1e70901d
  | 5, 0 => 0x1e70901d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom38

namespace Dom39
def dm : Nat := 0xff00ff00ff00ff00
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(9, 11), (9, 13), (10, 11), (25, 57), (41, 57)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 0 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 0)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 0 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9129671
  | 5, 0 => 0xd9129671
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom18.dm Dom18.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 1 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom18.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 6) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 6, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 6, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 6 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom39

namespace Dom40
def dm : Nat := 0xffff0000ffff0000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(20, 22), (18, 19), (18, 22), (60, 61), (56, 58), (21, 29), (21, 53), (26, 58), (50, 58), (60, 58), (21, 23), (25, 29), (50, 54), (56, 57), (25, 57), (26, 30), (49, 57)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => (fromLimbs [4223514524361691502, 7910851863638688759, 12652597945019168400, 3481542990])
  | 7, 0 => 0x6eb47690
  | 5, 0 => (fromLimbs [1181835950368448213, 8154516619416869049, 14886833946103606965, 4224578332])
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffff0000, 0xcce7, 0x8c27)
  | 1 => (0xff000000ff0000, 0x11567, 0x1447)
  | 2 => (0x303000003030000, 0x16810, 0x16000)
  | 3 => (0xf0f00000f0f0000, 0x1f996, 0x16392)
  | 4 => (0x3333000033330000, 0x16e79, 0x16868)
  | 5 => (0x5555000055550000, 0xb39f, 0x9395)
  | 6 => (0xaaaa0000aaaa0000, 0x14c60, 0x16c6a)
  | 7 => (0xcccc0000cccc0000, 0x9186, 0x9797)
  | 8 => (0xf0f00000f0f00000, 0x669, 0x9c6d)
  | 9 => (0xfcfc0000fcfc0000, 0x97ef, 0x9fff)
  | 10 => (0xff000000ff000000, 0xea98, 0x1ebb8)
  | 11 => (0xffff000000000000, 0x13318, 0x173d8)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [5,7,8,10,11]
  | 6, 1 => [6,7,8,9,10,11]
  | 6, 2 => [3,6,7,10,11]
  | 6, 3 => [0,6,7,8,10]
  | 6, 4 => [6,7,8,10,11]
  | 6, 5 => [1,6,7,8,11]
  | 6, 6 => [4,6,8,10,11]
  | 7, 0 => [6,7,8,10,11]
  | 5, 0 => [3,5,7,10,11]
  | 5, 1 => [1,4,6,8,11]
  | 5, 2 => [0,5,7,8,10]
  | 5, 3 => [1,5,7,8,11]
  | 5, 4 => [3,4,6,10,11]
  | 5, 5 => [0,4,6,8,10]
  | 5, 6 => [2,6,7,8,10,11]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 12 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 12 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 43
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6eb47690
  | 5, 0 => (fromLimbs [312992533368327395, 1963287936993874860, 2367919593672914723, 3704981804160651630, 4359583752806789141, 4755883954429050784, 5526191961115706359, 6809408119503537570, 6906784017497528822, 7409818129237451441, 7910851864283111460, 8669676777740990096, 9497630036035762081, 10012490477876011990, 10826639384780454956, 12177840095071840827, 12652597946092328470, 14247295414875130425, 14953113285034418748, 15504712980040853097, 17280420428122191868, 4156563784])
  | 6, 0 => (fromLimbs [312992533368327395, 2130122510178385914, 4663828846561221203, 6809408119503537570, 6906784017497528822, 7409818129237451441, 10000212007629152292, 10826639384677417738, 14244615389160956171, 14458422035618500529, 16402241770583828073, 17852305520041419474])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => (fromLimbs [1152978962679398405, 360309960959082496, 22518547896860928, 9225342370282209288, 576548715918016514, 108088590382138368, 4504011961008192, 262164])
  | 5, 1 => (fromLimbs [8070485717693825024, 144128382282512384, 29360384])
  | 6, 0 => (fromLimbs [9223407230890606597, 504425148632270848, 22519097690423936, 9223935064119705664, 1152939101087875072, 234890240])
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom2.dm Dom2.roots 4 s ws hint
  | 1 => checkCutEntry Dom12.dm Dom12.roots 5 s ws hint
  | 2 => checkCutEntry Dom16.dm Dom16.roots 5 s ws hint
  | 3 => checkCutEntry Dom5.dm Dom5.roots 4 s ws hint
  | 4 => checkCutEntry Dom7.dm Dom7.roots 4 s ws hint
  | 5 => checkCutEntry Dom19.dm Dom19.roots 5 s ws hint
  | 6 => checkCutEntry Dom8.dm Dom8.roots 4 s ws hint
  | 7 => checkCutEntry Dom22.dm Dom22.roots 5 s ws hint
  | 8 => checkCutEntry Dom25.dm Dom25.roots 5 s ws hint
  | 9 => checkCutEntry Dom27.dm Dom27.roots 5 s ws hint
  | 10 => checkCutEntry Dom29.dm Dom29.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 15 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom2.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom16.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom19.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom22.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom25.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom27.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom29.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 6 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := (range_split z5x0 z5x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x6 : ∀ i, 6 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 6 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := (range_split z6x0 z6x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7x0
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
theorem hbar (s : Nat) (hs : s < 8) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 8, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 8, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 8 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom40

namespace Dom41
def dm : Nat := 0xffffffff00000000
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(36, 37), (33, 35), (33, 37), (60, 62), (56, 57), (38, 46), (38, 54), (41, 57), (49, 57), (60, 57), (38, 39), (41, 45), (49, 53), (56, 58), (42, 46), (42, 58), (50, 58)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => (fromLimbs [4312410678617848838, 12984979460230169432, 14262502992001890863, 3560349466])
  | 7, 0 => 0xbe37fa2f
  | 5, 0 => (fromLimbs [1629424491032795326, 10842943938312517554, 13540783378713929795, 3392311024])
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffff00000000, 0xcce7, 0x4c27)
  | 1 => (0xff00ff00000000, 0x11567, 0x1447)
  | 2 => (0x505050500000000, 0x1e010, 0x1a000)
  | 3 => (0xf0f0f0f00000000, 0x1f996, 0x1a392)
  | 4 => (0x3333333300000000, 0x3b9f, 0x1b95)
  | 5 => (0x5555555500000000, 0x1e679, 0x1e068)
  | 6 => (0xaaaaaaaa00000000, 0x1986, 0x1f97)
  | 7 => (0xcccccccc00000000, 0x1c460, 0x1e46a)
  | 8 => (0xf0f0f0f000000000, 0x669, 0x5c6d)
  | 9 => (0xfafafafa00000000, 0x1fef, 0x5fff)
  | 10 => (0xff00ff0000000000, 0xea98, 0x1ebb8)
  | 11 => (0xffff000000000000, 0x13318, 0x1b3d8)
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 6, 0 => [3,6,7,10,11]
  | 6, 1 => [6,7,8,9,10,11]
  | 6, 2 => [1,6,7,8,11]
  | 6, 3 => [0,6,7,8,10]
  | 6, 4 => [6,7,8,10,11]
  | 6, 5 => [5,7,8,10,11]
  | 6, 6 => [4,6,8,10,11]
  | 7, 0 => [6,7,8,10,11]
  | 5, 0 => [3,5,7,10,11]
  | 5, 1 => [3,4,6,10,11]
  | 5, 2 => [2,6,7,8,10,11]
  | 5, 3 => [1,5,7,8,11]
  | 5, 4 => [1,4,6,8,11]
  | 5, 5 => [0,5,7,8,10]
  | 5, 6 => [0,4,6,8,10]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 12 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 12 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 4 => 1
  | 5 => 43
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbe37fa2f
  | 5, 0 => (fromLimbs [72046555982347270, 830870039191824397, 1530119208073072088, 2250860865607860308, 3388429528853287221, 4028707529523810868, 4972641375999279786, 7204250106515583570, 8766897730509970459, 9959748476948394798, 10393396717809779544, 11311366082463598575, 12290125731502420161, 12715134216105814393, 12984979460847818890, 13706699073851359103, 14262502992095160800, 15150541356837471535, 15847388440476163866, 17022421549479070853, 17387776442970219679, 4137298908])
  | 6, 0 => (fromLimbs [327399434230953462, 1527439182677923814, 2250860865471124304, 3388429528853287221, 4972641375933224999, 7204250106515583570, 8766897730509970459, 10783033608307000127, 12290125731502420161, 12715134216105814393, 14107290402823592074, 17022421549479070853])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => (fromLimbs [1153202984952332293, 144117387703093248, 22518135584195200, 9225342370282209296, 576495940970479616, 252203778491552768, 2251937254735936, 131076])
  | 5, 1 => (fromLimbs [9953236654686961671, 360292368571707392, 16777984])
  | 6, 0 => (fromLimbs [1152956697569034248, 720586935629776896, 31525334838936704, 9225905354595106896, 4611721207631446019, 67117056])
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom3.dm Dom3.roots 4 s ws hint
  | 1 => checkCutEntry Dom14.dm Dom14.roots 5 s ws hint
  | 2 => checkCutEntry Dom17.dm Dom17.roots 5 s ws hint
  | 3 => checkCutEntry Dom6.dm Dom6.roots 4 s ws hint
  | 4 => checkCutEntry Dom7.dm Dom7.roots 4 s ws hint
  | 5 => checkCutEntry Dom20.dm Dom20.roots 5 s ws hint
  | 6 => checkCutEntry Dom9.dm Dom9.roots 4 s ws hint
  | 7 => checkCutEntry Dom24.dm Dom24.roots 5 s ws hint
  | 8 => checkCutEntry Dom26.dm Dom26.roots 5 s ws hint
  | 9 => checkCutEntry Dom28.dm Dom28.roots 5 s ws hint
  | 10 => checkCutEntry Dom29.dm Dom29.roots 5 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | _, _ => []
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (fld (CV s (i / 32)) 15 (i % 32))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom17.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom20.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom24.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom26.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom28.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom29.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH id 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 6 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := (range_split z5x0 z5x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x6 : ∀ i, 6 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 6 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := (range_split z6x0 z6x6)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x0 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := z7x0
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
theorem hbar (s : Nat) (hs : s < 8) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := id) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 8, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 8, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 8 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom41

namespace Dom42
def dm : Nat := 0xffffffffffffffff
def roots : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def tar : Nat := 17215265387781351560
def pairs : List (Nat × Nat) := [(6, 7), (1, 3), (18, 22), (6, 14), (56, 57), (60, 62), (21, 53), (41, 45), (6, 22), (49, 57), (41, 57), (26, 58), (36, 37), (21, 23), (26, 27), (41, 43), (42, 35), (33, 37), (28, 22), (26, 30), (12, 13), (12, 14), (50, 51), (56, 58), (38, 3), (50, 58), (41, 35), (60, 57), (21, 3), (25, 29), (42, 46), (5, 13), (49, 51), (52, 53), (5, 37), (42, 43), (42, 58), (21, 22), (60, 53), (49, 53), (18, 3), (25, 11), (50, 19), (25, 57), (52, 54), (5, 3), (25, 13), (38, 22), (50, 22), (2, 3), (21, 29), (25, 27), (28, 29), (38, 46), (1, 7), (2, 11), (6, 3), (8, 13), (26, 22), (33, 3), (60, 58), (5, 7), (9, 13), (20, 22), (38, 39), (38, 54), (44, 45), (50, 54), (0, 3), (1, 11), (1, 13), (1, 19), (1, 35), (1, 37), (2, 19), (2, 22), (2, 35), (4, 13), (5, 29), (5, 45), (10, 3), (21, 13), (21, 37), (38, 14), (38, 37), (41, 13), (41, 37), (49, 37), (60, 61), (25, 19), (44, 37), (26, 19), (60, 54), (42, 11), (49, 35), (42, 14), (44, 46), (2, 7), (8, 14), (10, 14), (28, 30), (2, 14), (4, 14), (6, 46), (6, 30), (9, 3), (26, 14)]
def as₁ : List Nat := pairs.map Prod.fst
def as₂ : List Nat := pairs.map Prod.snd
def xsM : List Nat := roots.map (· &&& dm)
def moves : List (List (Nat × Nat)) := [[(2459565876494606882, 1), (4294901760, 16)]]
def orientSeed : Nat := 0
def orient (ws : List Nat) := pickMin orientSeed ws moves ws (hk orientSeed ws)
theorem orient_sound {s ws} (h : RunD dm (tar &&& dm) s ws) : RunD dm (tar &&& dm) s (orient ws) := pickMin_runD orientSeed ws h moves ws _ (by decide +kernel) h
def NN : Nat → Nat
  | 9 => 21
  | 8 => 247
  | 7 => 544
  | 6 => 216
  | 10 => 1
  | 5 => 19
  | _ => 0
def HT : Nat → Nat → Nat
  | 9, 0 => (fromLimbs [1825937043426149792, 4297651616626583231, 4490649833845574887, 4967381286748117058, 7606666397135995934, 9440305502636200322, 10374440823827424686, 12698774771347851157, 13422874479266671887, 15292683505478848464, 4128655841])
  | 8, 0 => (fromLimbs [109741830382448334, 214974224279797630, 331492589659344026, 399849188919397878, 528063583457161089, 576785628057190807, 818930730267424384, 874747798867394411, 951839957888456279, 988168908709274428, 1119336844868372403, 1192537604615439058, 1206074980759983897, 1294018147015851097, 1353239870523267391, 1450035784723586098, 1476021217336251921, 1556933367499480039, 1628848256980675670, 1675939665698169933, 1712010373021837333, 1732055990419019360, 1782326688550063136, 1831037325707904948, 1838576247445291811, 1865814569263390312, 1938047801701730719, 2018427255676921953, 2053472165890711750, 2322166183263552337, 2390238438524522676, 2446594654338433388])
  | 8, 1 => (fromLimbs [2518272573287800415, 2601420215291743812, 2698219767318305038, 2967422287342774648, 3087265524357877832, 3185086673005541704, 3236742459447250944, 3271727334603727185, 3500036753749522921, 3557577392706095014, 3800355165059616124, 3880734619075173124, 3918623317331844629, 4112822595809333097, 4308902017744786272, 4377806113666801033, 4490649833845574887, 4680981498593166060, 4803099990220944093, 4938460832390434850, 4967381286748117058, 5101905821452449782, 5148341040790853594, 5241687391867331095, 5419735394299688878, 5516206905339453683, 5700560581160066665, 5714624967008782352, 5784526560485019770, 5859919531654220963, 5964695529435981369, 6020979267696904936])
  | 8, 2 => (fromLimbs [6151486126801228130, 6208302934916074843, 6231488697398708344, 6563820673981961905, 6801020391936182066, 6914783488586350514, 6971714847760446549, 7066810732292179205, 7205617873410591087, 7426504803064089569, 7485948786851745362, 7564012239846437759, 7584433993299987769, 7642145125272536453, 7780122568877700207, 8013793490203138931, 8190030051525349446, 8530846589982864091, 8575560403603148718, 8632223469061946188, 8790903230576653624, 9067925236807125021, 9164079762051148738, 9489957966170993622, 9517054433821802471, 9570924868592507725, 9663137661843096201, 9876882322862297007, 10031246831962151329, 10111626285958268028, 10343472769563336534, 10615852109406287503])
  | 8, 3 => (fromLimbs [10808278584346210532, 11024090434606391240, 11255028614295095903, 11379361797198233020, 11674419986021341513, 11921700915664877143, 11956812745776366377, 12121413081045514439, 12353699923373529539, 12612933626710430815, 12653398394861359128, 13105752502359862543, 13375647014668935734, 13416835175575945773, 13501623456407986488, 13724331843080294028, 14038974305331652308, 14306475661857694380, 14515705758248805361, 14839221184835241983, 15229144399428539226, 15563826960063432351, 15890126796872245509, 16043174954305247977, 17000326747234109784, 17272892123692703963, 17672907639560999306, 4128655841])
  | 7, 0 => (fromLimbs [33107871366719674, 101390764695164830, 117647048412737263, 148618229385586576, 161664802440688159, 230188007764133806, 263363464756101815, 322070930350841600, 350122418330570005, 376286203762485804, 429732128265286940, 465204392017050940, 510641486704198197, 527191163938659360, 544020976110021522, 564257320119394701, 642626961320301849, 684338601377241695, 721048709070597799, 726194341886261316, 764718055345767221, 788321443267837499, 820992619548253992, 878185903010567445, 926254210627937625, 1026388632972647886, 1079905364311604496, 1103854892235377068, 1160973945780345948, 1192885454018919167, 1220077909878331821, 1281833028439688937])
  | 7, 1 => (fromLimbs [1308278774177280655, 1335511104520333549, 1351336895071404169, 1406194528076634180, 1445294656222431685, 1484585480908723729, 1550352193405532559, 1592972953495262393, 1628712201008929000, 1668192296312827067, 1675939665702267835, 1686325025474858560, 1710278174050990448, 1730321652555540563, 1772671632130801556, 1852206656857859324, 1878802524602079162, 1985889257749200859, 2032324477069648070, 2059401170677860140, 2210320587684254089, 2218147401111445802, 2247067855458326939, 2292039491661707542, 2300960039954354263, 2322166183284694151, 2383055548102822654, 2445714065783440490, 2523382347411492064, 2589707023429327199, 2623922420835818634, 2662147509523429891])
  | 7, 2 => (fromLimbs [2688539250338613969, 2717738108765563631, 2743902967937212117, 2790829187914345700, 2856594397179848952, 2904962703968860762, 2926048326227887479, 2934059956362880151, 2968942177510275284, 2983779288063797062, 3001501598737023188, 3035469563078976449, 3058393139279468642, 3121972317556072746, 3197086102972652939, 3224337945354045939, 3239040799527438910, 3278247335481336976, 3297086427846028632, 3347723254752470033, 3454752637194405411, 3480427797094043545, 3603031611419750767, 3645691043391471498, 3726735959585627956, 3748037086129587008, 3775269416474229058, 3821972968166043428, 3900291091232076073, 3928916421208045438, 4032731265443364132, 4078494215016459053])
  | 7, 3 => (fromLimbs [4137498879468519243, 4188272144601764187, 4204894557106134844, 4217687997668927550, 4236325415548701911, 4267481748269356780, 4304186908157628325, 4360521498806599108, 4453141575219983087, 4521874280463663610, 4664106005134451611, 4765635355565370693, 4819165298221840270, 4826818788218617188, 4886352966304136440, 4929557459683152048, 5000720944627529484, 5016028860909304086, 5052345034196261451, 5054895699312104239, 5084935482268877922, 5093990390024051204, 5143736913157266512, 5281999637096258568, 5334459089214671543, 5395347822677917294, 5466006786400354391, 5519957060332912884, 5650012698740946891, 5684279262120319511, 5731704694738939863, 5757350184985301216])
  | 7, 4 => (fromLimbs [5784819335533100116, 5822287693926855731, 5896705398281205667, 5911910037780453625, 5951908673077734896, 6002236704722180859, 6106471592472477361, 6126933911897814463, 6266544207587943238, 6284645978625567976, 6402990899097431897, 6482097062762803431, 6518252526970592180, 6553646575076204834, 6588824135356197245, 6689835246412124399, 6729421195487459820, 6762538940993764298, 6882488255078901036, 6908175741526352979, 7003525153682391479, 7229098794591798445, 7234348692073110301, 7414274557273165470, 7436194326620680227, 7577088950653515164, 7594629678729555618, 7610380947304504160, 7634830465253010214, 7654784329263275494, 7723699072412600758, 7804239871112685220])
  | 7, 5 => (fromLimbs [7922821409906479332, 7959715372286886921, 8144897590258035351, 8190030051527331673, 8214080691576741928, 8250374019936896614, 8262802736170784685, 8310105985556063666, 8369096214623359379, 8441995016676932258, 8504947838403985790, 8655765056675620806, 8679358089454616360, 8722627544214155306, 8831932280075380420, 8860188938642305691, 8878554712728681128, 8980035255114104338, 9014228078188588055, 9052936307743410175, 9158232619335445781, 9242950475608543999, 9296313829384039009, 9381738933621169740, 9481389845705150401, 9517054433821147018, 9542278579184515833, 9663137661836387666, 9708521219763984670, 9788197888235287663, 9908899014865387154, 10008183291381481675])
  | 7, 6 => (fromLimbs [10048700166040538806, 10111626285958268028, 10135266159623006743, 10194014195483661877, 10201257271288996329, 10214057673991449446, 10288823146133738219, 10457268009724310176, 10584934907610408246, 10694989939880980105, 10927941784886342365, 10948140990336297025, 11003957071058156163, 11008711282038637952, 11116862131979361936, 11162385856169814877, 11307410473512392888, 11381996656562190778, 11450390342868382599, 11486372273220587749, 11513360249984147921, 11575811204791392074, 11673251016182454601, 11682708787580667711, 11715826533079531142, 11736072141335680980, 11869908076823617445, 11915471379142254546, 11959447605134434775, 12053117255571374948, 12073784444942241613, 12305708989586235248])
  | 7, 7 => (fromLimbs [12387861809786806520, 12421908084283316641, 12558578169897291054, 12598992631065024649, 12613157093914106368, 12635589995868295192, 12787922929559580328, 12806232890573688752, 12890138933598329325, 12975334768177109921, 13185089219929389952, 13222598857274037823, 13282138425538503778, 13304306323720843571, 13310862093087669701, 13386577689310370921, 13416162064005990759, 13443887310561005094, 13625812173787147377, 13801607272627250773, 14051645476781133307, 14090593786444514677, 14314449105419520641, 14448431550881815248, 14495566171267159670, 14667313568343749078, 14787310509348218557, 14838183529397898012, 14988104491065828009, 15064913878036894037, 15250029347959821042, 15274116460865381058])
  | 7, 8 => (fromLimbs [15559599612791406520, 15676910773279824907, 15826336001268877340, 15876047159640484858, 16016838833340047697, 16101383808580112030, 16318039735923003283, 16523046998962126841, 16791114324767495365, 16805604771369276612, 17199971593408563994, 17486168401386018573, 17617792385825242101, 17777322168625000922, 18238116166098868509, 18387886181172669176])
  | 6, 0 => (fromLimbs [51083327415735932, 321580449336757556, 612081609119083772, 636176173846812226, 732368022346786984, 975345171438204508, 1012727986978011971, 1053698423048177857, 1080041733816360178, 1313057475005951025, 1393038283040466331, 1441071286023685132, 1461216611091794136, 1498284334940771391, 1558976431914123805, 1616820046449278253, 1770336402557484635, 2042881734266015839, 2109826384547104098, 2310867786451094994, 2425231542830698538, 2627172332361485438, 2682988413124482881, 2835309402549246603, 2873277085246567758, 2907103929850495300, 3006264013096484560, 3025605771252569658, 3123947856475230983, 3168411294985209297, 3286974335345081533, 3334778081594189878])
  | 6, 1 => (fromLimbs [3451078885373227787, 3618973391849133274, 3663955220022726777, 3686602213217304188, 3735462959481640094, 3838016303108596153, 3887396194955178281, 4006932874367228944, 4045292807838815034, 4143712820968856191, 4202749074904034981, 4365773711237666588, 4422686464625304937, 4872658742189783336, 4956823415307097548, 5245644564248578297, 5450990485508447782, 5541797329796989729, 5563341525724458860, 5594214588172427606, 5762320029060026496, 5906568739109346255, 6266226813786240558, 6324950132122503318, 6391492133468234898, 6552840542845198112, 6815762128439195158, 6892166727664946474, 7103361595465105558, 7220641471442033328, 7325148617166759842, 7523485710097973338])
  | 6, 2 => (fromLimbs [7685516125916206497, 7760695452548909494, 7832124426600441541, 7951832037104706440, 8370355709456655051, 8509589306494351430, 8856246141424954872, 8937100691845145946, 9039230190928720123, 9165199743484848253, 9378135318607506184, 9456353510689261563, 9729399777347062521, 9826872239090174003, 10008183291378104438, 10157228663858585638, 10665034480022938683, 11221683544678200479, 11357456188383609343, 11531504644244226441, 11619987808172284290, 11711661793490294735, 11756356975522096918, 11885413402695660039, 12219198980876233568, 12387861809798142974, 12645535576744704270, 12814314670392507617, 12832012143285793102, 13080262562975620730, 13281056544718885916, 13404022755531281233])
  | 6, 3 => (fromLimbs [13728807031428960995, 14242803879722200423, 14423394670376442062, 14926440949791131638, 15492392316666655888, 15536338220227881976, 16497021945203961714, 16886712617405293803, 17006850072545024110, 17652095679651643883, 17793871742770723922, 18415635797374268670])
  | 10, 0 => 0x69904ec9
  | 5, 0 => (fromLimbs [721003006202345278, 1166881724800412081, 1495519904941094973, 3912850743691597660, 4750273335512821437, 7196425659650790053, 7721165088862781774, 11920137461559599359, 14017565220349066174, 3627747490])
  | _, _ => 0
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (ws : List Nat) := idxH s (hk 0 ws)
def wtab : Nat → Nat × Nat × Nat
  | 0 => (0xffffffff, (fromLimbs [16707909472910862671, 8787671384048]), (fromLimbs [17284788022469746959, 8240602246384]))
  | 1 => (0xffff0000ffff, (fromLimbs [7773951952222918027, 4327791525879]), (fromLimbs [7773884813562581131, 7627408913269]))
  | 2 => (0xf000f000f000f, (fromLimbs [631354424408801798, 147111026680]), (fromLimbs [649121982876549122, 2200264840592]))
  | 3 => (0x55005500550055, (fromLimbs [9341473887973544205, 2070175824923]), (fromLimbs [9512042355096813828, 268437514]))
  | 4 => (0x77007700770077, (fromLimbs [12242953843364737871, 2071258398715]), (fromLimbs [9512043205500473668, 349440522]))
  | 5 => (0xaa00aa00aa00aa, (fromLimbs [2901479955391193666, 1082573792]), (fromLimbs [2972980241003393091, 2208935778193]))
  | 6 => (0xcc00cc00cc00cc, (fromLimbs [118084250342785293, 1795297909771]), (fromLimbs [12485021745696547079, 2209123212699]))
  | 7 => (0xee00ee00ee00ee, (fromLimbs [3019564205733978959, 1796380483563]), (fromLimbs [12485022596100206919, 2209204215707]))
  | 8 => (0xf000f000f000f0, (fromLimbs [11611599418955936073, 1924147372035]), (fromLimbs [11835900613223657797, 8939375115]))
  | 9 => (0xff000000ff0000, (fromLimbs [9224803201868374596, 1082523656]), (fromLimbs [9512047590666150212, 436210826]))
  | 10 => (0xff00ff00000000, (fromLimbs [585912716951163392, 1083703307]), (fromLimbs [18446956040256, 1423184651]))
  | 11 => (0xff00ff00ff00ff, (fromLimbs [12242953843364737871, 2071258398715]), (fromLimbs [12485022596100206919, 2209204215707]))
  | 12 => (0x303030303030303, (fromLimbs [5352610075653605010, 2217325102064]), 0x80008000610)
  | 13 => (0x30f030f33ff33ff, (fromLimbs [16996426276249446367, 4356219273208]), (fromLimbs [17246514027204781847, 2208857030096]))
  | 14 => (0x333033303330333, (fromLimbs [16883003963811739346, 2492203459568]), (fromLimbs [9646630901328, 81003008]))
  | 15 => (0x3330fff03330fff, (fromLimbs [17000801345734948827, 4324545527795]), (fromLimbs [3009015665286944339, 2209304875825]))
  | 16 => (0x357035703570357, (fromLimbs [14694083963627149215, 4287500926971]), (fromLimbs [9512051151324055316, 268437514]))
  | 17 => (0x505050505050505, (fromLimbs [469224387934504980, 4598433651736]), 0x1000001002800800)
  | 18 => (0x50f050f55ff55ff, (fromLimbs [12670637573849181023, 6592381059064]), (fromLimbs [13637925726881392911, 8241136868752]))
  | 19 => (0x555055505550555, (fromLimbs [9773819556363065629, 6522580581403]), (fromLimbs [10664963928465082628, 268437514]))
  | 20 => (0x707070707070707, (fromLimbs [5677719275503865494, 6798578884600]), 0x100008100a800e10)
  | 21 => (0x707070777777777, (fromLimbs [17284656756554723295, 8791444160504]), (fromLimbs [15426456209975938844, 6032284346432]))
  | 22 => (0x777077707770777, (fromLimbs [17289318694459801567, 8722726256635]), (fromLimbs [10664973575095983956, 349440522]))
  | 23 => (0xa0a0a0a0a0a0a0a, (fromLimbs [5208494887569360514, 2200145232864]), (fromLimbs [687413609319482898, 2200801711536]))
  | 24 => (0xc0c0c0c0c0c0c0c, (fromLimbs [325109199850260484, 4581253782536]), (fromLimbs [1840326386460510210, 2200801711536]))
  | 25 => (0xe0e0e0e0e0e0e0e, (fromLimbs [5533604087419620998, 6781399015400]), (fromLimbs [1840335182687751698, 2200801711536]))
  | 26 => (0xeee0eee0eee0eee, (fromLimbs [7921813868744798159, 8430668472299]), (fromLimbs [13676235795911409495, 2209741086651]))
  | 27 => (0xf000f000f000f00, (fromLimbs [5046364851095063696, 6651467857920]), (fromLimbs [1191213199811202576, 536870944]))
  | 28 => (0xf0f00000f0f0000, (fromLimbs [290851066995034644, 4399296413704]), (fromLimbs [1155186571754884624, 167773312]))
  | 29 => (0xf0f0f0f00000000, (fromLimbs [576747283643860624, 3772776456]), (fromLimbs [1152930408321617424, 1073746176]))
  | 30 => (0xf0f0f0f0f0f0f0f, (fromLimbs [5677719275503865494, 6798578884600]), (fromLimbs [1840335182687751698, 2200801711536]))
  | 31 => (0xfff0fff0fff0fff, (fromLimbs [17289318694459801567, 8722726256635]), (fromLimbs [13676235795911409495, 2209741086651]))
  | 32 => (0x1111111111111111, (fromLimbs [10524930204964753456, 365424549908]), 0x0)
  | 33 => (0x111f111f111f111f, (fromLimbs [11156284629373555254, 512535576572]), (fromLimbs [649121982876549122, 2200264840592]))
  | 34 => (0x113355ff113355ff, (fromLimbs [13544207542279156603, 2198849191927]), (fromLimbs [2981983038988292171, 7626869773073]))
  | 35 => (0x11ff11ff11ff11ff, (fromLimbs [13544494410698732415, 2161805033471]), (fromLimbs [12485022596100206919, 2209204215707]))
  | 36 => (0x135f135f135f135f, (fromLimbs [15851509342876899263, 4360867692543]), (fromLimbs [10161173134200604438, 2200533278106]))
  | 37 => (0x151515153f3f3f3f, (fromLimbs [17789077236490270838, 7145735585788]), (fromLimbs [6601827425201440770, 2199730218224]))
  | 38 => (0x1f1f1f1f1f1f1f1f, (fromLimbs [16058534292384374454, 7146823565308]), (fromLimbs [1840335182687751698, 2200801711536]))
  | 39 => (0x2222222222222222, (fromLimbs [7515499138096735938, 2200145675232]), (fromLimbs [4761510724097939152, 100065860]))
  | 40 => (0x3030303030303030, (fromLimbs [12687819267407884384, 348245123076]), (fromLimbs [4761501927870697664, 100065860]))
  | 41 => (0x3300330033003300, (fromLimbs [5915559750039536816, 2289609736196]), (fromLimbs [4761509873694279312, 19062852]))
  | 42 => (0x3330333033303330, (fromLimbs [17445953638197671152, 2564488093700]), (fromLimbs [4761510724097939152, 100065860]))
  | 43 => (0x3333000033330000, (fromLimbs [10384274772761780848, 70120767488]), (fromLimbs [5639129521981008, 16793600]))
  | 44 => (0x3333333300000000, (fromLimbs [1729400686824822448, 5735710724]), (fromLimbs [9646630901456, 97812996]))
  | 45 => (0x3333333333333333, (fromLimbs [18040429343061489394, 2565570225140]), (fromLimbs [4761510724097939152, 100065860]))
  | 46 => (0x333f333f333f333f, (fromLimbs [18077308062606472950, 2711599120380]), (fromLimbs [5410632706974488274, 2200364906452]))
  | 47 => (0x33ff33ff33ff33ff, (fromLimbs [18158513593404274687, 4360868134911]), (fromLimbs [17246532469794486231, 2209223278559]))
  | 48 => (0x3f3f3f3f00000000, (fromLimbs [1729686664038815408, 8420065292]), (fromLimbs [1152931258725277392, 1171559172]))
  | 49 => (0x3f3f3f3f3f3f3f3f, (fromLimbs [18365538542911749878, 7146824007676]), (fromLimbs [6601837110558449362, 2200901777396]))
  | 50 => (0x4444444444444444, (fromLimbs [406314730648062221, 6230522797067]), (fromLimbs [10673971128796186924, 6586601310218]))
  | 51 => (0x5050505050505050, (fromLimbs [10462020547678310697, 1997513695239]), (fromLimbs [9521049555427918124, 6586601310218]))
  | 52 => (0x5500550055005500, (fromLimbs [1589771047639271472, 4525771522052]), (fromLimbs [1161928773699373096, 6586332872704]))
  | 53 => (0x5550555055505550, (fromLimbs [10894366216067832121, 6449918451719]), (fromLimbs [10673971128796186924, 6586601310218]))
  | 54 => (0x5555555500000000, (fromLimbs [1162373294377209904, 7333216271]), (fromLimbs [1161946365882796064, 554319216650]))
  | 55 => (0x5555555555555555, (fromLimbs [10931244935612815677, 6595947346975]), (fromLimbs [10673971128796186924, 6586601310218]))
  | 56 => (0x555f555f555f555f, (fromLimbs [11525720640476633919, 6597029478399]), (fromLimbs [11323093111672736046, 8786866150810]))
  | 57 => (0x55ff55ff55ff55ff, (fromLimbs [13832724891004009343, 6597029920767]), (fromLimbs [13646951369799580015, 8795537088411]))
  | 58 => (0x5f5f5f5f5f5f5f5f, (fromLimbs [16139739823182176191, 8796092579839]), (fromLimbs [11361384738115669822, 8787403021754]))
  | 59 => (0x7070707070707070, (fromLimbs [12769024798205686121, 1997514137607]), (fromLimbs [14282551483298615788, 6586701376078]))
  | 60 => (0x7700770077007700, (fromLimbs [6203790230344813744, 6724834623492]), (fromLimbs [5923438647393652408, 6586351935556]))
  | 61 => (0x7770777077707770, (fromLimbs [17815389649300749817, 8648981995527]), (fromLimbs [15435481852894126076, 6586701376078]))
  | 62 => (0x7777777777777777, (fromLimbs [18446744073709551615, 8796093022207]), (fromLimbs [15435481852894126076, 6586701376078]))
  | 63 => (0x8080808080808080, 0x0, (fromLimbs [2323857407723184129, 8589934593]))
  | 64 => (0x8800880088008800, 0x0, (fromLimbs [38282830215692288, 536870944]))
  | 65 => (0x8880888088808880, 0x0, (fromLimbs [2362140237938876417, 9126805537]))
  | 66 => (0x8888888888888888, 0x0, (fromLimbs [3011262220815425539, 2209391646129]))
  | 67 => (0x888f888f888f888f, (fromLimbs [631354424408801798, 147111026680]), (fromLimbs [3011262220815425539, 2209391646129]))
  | 68 => (0x88cc88cc88cc88cc, (fromLimbs [118084250342785293, 1795297909771]), (fromLimbs [12523304575912239367, 2209660083643]))
  | 69 => (0x88ff88ff88ff88ff, (fromLimbs [12242953843364737871, 2071258398715]), (fromLimbs [12523305426315899207, 2209741086651]))
  | 70 => (0x8a8a8a8a8a8a8a8a, (fromLimbs [5208494887569360514, 2200145232864]), (fromLimbs [3011271017042667027, 2209391646129]))
  | 71 => (0x8f8f8f8f8f8f8f8f, (fromLimbs [5677719275503865494, 6798578884600]), (fromLimbs [4164192590410935827, 2209391646129]))
  | 72 => (0xa000a000a000a000, 0x0, (fromLimbs [4761501077467037824, 19062852]))
  | 73 => (0xa0a0a0a0a0a0a0a0, (fromLimbs [2307004250527375424, 442368]), (fromLimbs [7085359335593881793, 8690000453]))
  | 74 => (0xa888a888a888a888, 0x0, (fromLimbs [7772763298282463363, 2209410708981]))
  | 75 => (0xa8a8a8a8a8a8a8a8, (fromLimbs [2307004250527375424, 442368]), (fromLimbs [7772764148686123203, 2209491711989]))
  | 76 => (0xaa00aa00aa00aa00, (fromLimbs [4614019182705542272, 2199063101440]), (fromLimbs [4799792703909971600, 555933796]))
  | 77 => (0xaa0aaa0aaa0aaa0a, (fromLimbs [5208494887569360514, 2200145232864]), (fromLimbs [5448914686786520722, 2200820774388]))
  | 78 => (0xaaa0aaa0aaa0aaa0, (fromLimbs [6921023433232917696, 2199063543808]), (fromLimbs [7123650962036815569, 9226871397]))
  | 79 => (0xaaa8aaa8aaa8aaa8, (fromLimbs [6921023433232917696, 2199063543808]), (fromLimbs [7772772944913364691, 2209491711989]))
  | 80 => (0xaaaa0000aaaa0000, (fromLimbs [3459755876033088, 1116078080]), (fromLimbs [7895331681363536, 184566912]))
  | 81 => (0xaaaaaaaa00000000, (fromLimbs [576461306421479040, 1088421888]), (fromLimbs [9685357008592, 1171559173]))
  | 82 => (0xaaaaaaaaaaaaaaaa, (fromLimbs [7515499138096735938, 2200145675232]), (fromLimbs [7772772944913364691, 2209491711989]))
  | 83 => (0xaaeeaaeeaaeeaaee, (fromLimbs [7633583388439521231, 3995443585003]), (fromLimbs [17284815300010178519, 2209760149503]))
  | 84 => (0xaaffaaffaaffaaff, (fromLimbs [16856973026070280143, 4270321500155]), (fromLimbs [17284815300010178519, 2209760149503]))
  | 85 => (0xaeaeaeaeaeaeaeae, (fromLimbs [7840608337946996422, 6781399457768]), (fromLimbs [8925694518281633491, 2209491711989]))
  | 86 => (0xafafafaf00000000, (fromLimbs [576747283643860624, 3772776456]), (fromLimbs [1152931258725277392, 1171559173]))
  | 87 => (0xafafafafafafafaf, (fromLimbs [7984723526031240918, 6798579326968]), (fromLimbs [8925694518281633491, 2209491711989]))
  | 88 => (0xbbbbbbbbbbbbbbbb, (fromLimbs [18040429343061489394, 2565570225140]), (fromLimbs [7772772944913364691, 2209491711989]))
  | 89 => (0xc0c0c0c0c0c0c0c0, (fromLimbs [81205530797801737, 1649269014531]), (fromLimbs [11844906963151102253, 6595191244811]))
  | 90 => (0xc8c8c8c8c8c8c8c8, (fromLimbs [81205530797801737, 1649269014531]), (fromLimbs [12532311776243343663, 8795992956347]))
  | 91 => (0xcc00cc00cc00cc00, (fromLimbs [288230480305276928, 4435224887296]), (fromLimbs [1200211603915065384, 6586869743648]))
  | 92 => (0xcc88cc88cc88cc88, (fromLimbs [288230480305276928, 4435224887296]), (fromLimbs [4173190994514798635, 8795724518833]))
  | 93 => (0xccc0ccc0ccc0ccc0, (fromLimbs [369436011103078665, 6084493901827]), (fromLimbs [13036111366735063341, 6595728115755]))
  | 94 => (0xcccc0000cccc0000, (fromLimbs [288517348724852740, 4398180728840]), (fromLimbs [10667220130624989476, 1168667315338]))
  | 95 => (0xcccccccc00000000, (fromLimbs [9433913973866496, 2685927435]), (fromLimbs [1161946404608903200, 555392962827]))
  | 96 => (0xcccccccccccccccc, (fromLimbs [406314730648062221, 6230522797067]), (fromLimbs [13685233349611612463, 8795992956347]))
  | 97 => (0xccfcccfcccfcccfc, (fromLimbs [11936708618806196557, 6505401154571]), (fromLimbs [13685234200015272303, 8796073959355]))
  | 98 => (0xccffccffccffccff, (fromLimbs [12531184323670014799, 6506483286011]), (fromLimbs [13685234200015272303, 8796073959355]))
  | 99 => (0xcfcf0000cfcf0000, (fromLimbs [290851066995034644, 4399296413704]), (fromLimbs [10667228926852230964, 1168667315338]))
  | 100 => (0xcfcfcfcfcfcfcfcf, (fromLimbs [5758924806301667231, 8447847899131]), (fromLimbs [13685242145838853951, 8795992956347]))
  | 101 => (0xdddddddddddddddd, (fromLimbs [10931244935612815677, 6595947346975]), (fromLimbs [13685233349611612463, 8795992956347]))
  | 102 => (0xe000e000e000e000, 0x0, (fromLimbs [4770508277798142120, 6586351935556]))
  | 103 => (0xe0e0e0e0e0e0e0e0, (fromLimbs [2388209781325177161, 1649269456899]), (fromLimbs [16606408891021799917, 6595291310671]))
  | 104 => (0xeac0eac0eac0eac0, (fromLimbs [4695224713503344009, 3848332115971]), (fromLimbs [16644699667061073853, 6595747178607]))
  | 105 => (0xeaeaeaeaeaeaeaea, (fromLimbs [7596704668894537675, 3849414689763]), (fromLimbs [17293822500341282815, 8796093022207]))
  | 106 => (0xeccceccceccceccc, (fromLimbs [406314730648062221, 6230522797067]), (fromLimbs [18446734427078650287, 8796012019199]))
  | 107 => (0xececa0a0ececa0a0, (fromLimbs [2595521599252228164, 4398181171208]), (fromLimbs [17752579466218863077, 1177357315791]))
  | 108 => (0xecececececececec, (fromLimbs [2713318981175437645, 6230523239435]), (fromLimbs [18446735277482310127, 8796093022207]))
  | 109 => (0xee00ee00ee00ee00, (fromLimbs [4902249663010819200, 6634287988736]), (fromLimbs [5961721477609344696, 6586888806500]))
  | 110 => (0xeeaaeeaaeeaaeeaa, (fromLimbs [7803729618402012866, 6635370562528]), (fromLimbs [8934701718612737787, 8795824584693]))
  | 111 => (0xeeccaa00eeccaa00, (fromLimbs [4902536531430395012, 6597243830280]), (fromLimbs [15464761034721259444, 1169223249134]))
  | 112 => (0xeecceecceecceecc, (fromLimbs [5020333913353604493, 8429585898507]), (fromLimbs [18446743223305891775, 8796012019199]))
  | 113 => (0xeee00000eee00000, (fromLimbs [291689577977505856, 4398214676480]), (fromLimbs [10672854857801297780, 1168516335626]))
  | 114 => (0xeee0eee0e0e0e0e0, (fromLimbs [2388209885545342409, 1651960102915]), (fromLimbs [17759339294977081341, 6595291310671]))
  | 115 => (0xeee0eee0ee00ee00, (fromLimbs [4911397599770692736, 6634289561603]), (fromLimbs [5961739920199048952, 6587238244975]))
  | 116 => (0xeee0eee0eee0eee0, (fromLimbs [7290459444335996361, 8283557445635]), (fromLimbs [17797622090833002493, 6595828181615]))
  | 117 => (0xeeeaeeeaeeeaeeea, (fromLimbs [7884935149199814603, 8284639577059]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 118 => (0xeeeceeeceeeceeec, (fromLimbs [7327338163880979917, 8429586340875]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 119 => (0xeeee0000eeee0000, (fromLimbs [291977104600885828, 4399296806920]), (fromLimbs [10672859260146970484, 1168684108938]))
  | 120 => (0xeeeeaaaaeeeeaaaa, (fromLimbs [7804016486821588678, 6598326404072]), (fromLimbs [18437736873378971639, 3377991254015]))
  | 121 => (0xeeeecccceeeecccc, (fromLimbs [409774486524095309, 6231638875147]), (fromLimbs [13690872479133593471, 8796009749947]))
  | 122 => (0xeeeee000eeeee000, (fromLimbs [291977104600885828, 4399296806920]), (fromLimbs [15437738037873504252, 6586788146382]))
  | 123 => (0xeeeee0e0e0e0e0e0, (fromLimbs [2388496208436929353, 1650351587339]), (fromLimbs [17759339264916471805, 6595291310671]))
  | 124 => (0xeeeeee00ee00ee00, (fromLimbs [4902536090122571392, 6635370119176]), (fromLimbs [5961739907318206200, 6587157241966]))
  | 125 => (0xeeeeeeee00000000, (fromLimbs [585895220395345536, 3774349323]), (fromLimbs [1161956051239804656, 555490775823]))
  | 126 => (0xeeeeeeeeaaaaaaaa, (fromLimbs [7524933052070602434, 2202831602667]), (fromLimbs [8934719310796160755, 2763810928639]))
  | 127 => (0xeeeeeeeecccccccc, (fromLimbs [982776037069541261, 6231611218955]), (fromLimbs [13685242996242513919, 8796090769343]))
  | 128 => (0xeeeeeeeee000e000, (fromLimbs [585895220395345536, 3774349323]), (fromLimbs [5923457128709463800, 6587775120207]))
  | 129 => (0xeeeeeeeeeeeeeeee, (fromLimbs [7921813868744798159, 8430668472299]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 130 => (0xf000f000f000f000, (fromLimbs [1157425379249750048, 73366765572]), (fromLimbs [4770508277798142120, 6586351935556]))
  | 131 => (0xf030f030f030f030, (fromLimbs [12687819267407884384, 348245123076]), (fromLimbs [4770509128201801960, 6586432938564]))
  | 132 => (0xf080f080f080f080, (fromLimbs [1157425379249750048, 73366765572]), (fromLimbs [7094365685521326249, 6594941870149]))
  | 133 => (0xf0a0f0a0f0a0f0a0, (fromLimbs [3464429629777125472, 73367207940]), (fromLimbs [7094366535924986089, 6595022873157]))
  | 134 => (0xf0c0f0c0f0c0f0c0, (fromLimbs [1238630910047551785, 1722635780103]), (fromLimbs [16606408040618140077, 6595210307663]))
  | 135 => (0xf0e0f0e0f0e0f0e0, (fromLimbs [3545635160574927209, 1722636222471]), (fromLimbs [16606408891021799917, 6595291310671]))
  | 136 => (0xf0f00000f0f00000, (fromLimbs [10381941054491598944, 69005082624]), (fromLimbs [9517672688392085860, 1168516335626]))
  | 137 => (0xf0f0f0f000000000, (fromLimbs [1162087317154828320, 4648861703]), (fromLimbs [9025642918187232, 554417029647]))
  | 138 => (0xf0f0f0f0f0f0f0f0, (fromLimbs [12769024798205686121, 1997514137607]), (fromLimbs [16606408891021799917, 6595291310671]))
  | 139 => (0xf0fff0fff0fff0ff, (fromLimbs [13400379222614487919, 2144625164287]), (fromLimbs [17255530873898349039, 8795556151263]))
  | 140 => (0xf111f111f111f111, (fromLimbs [10524930204964753456, 365424549908]), (fromLimbs [4770508277798142120, 6586351935556]))
  | 141 => (0xf1f1f1f1f1f1f1f1, (fromLimbs [12913139986289930617, 2014694006807]), (fromLimbs [16606408891021799917, 6595291310671]))
  | 142 => (0xf300f300f300f300, (fromLimbs [5915559750039536816, 2289609736196]), (fromLimbs [4770517074025383608, 6586351935556]))
  | 143 => (0xf333f333f333f333, (fromLimbs [18040429343061489394, 2565570225140]), (fromLimbs [4770517924429043448, 6586432938564]))
  | 144 => (0xf3f0f3f0f3f0f3f0, (fromLimbs [17527159168995472889, 4213757108231]), (fromLimbs [16606417687249041405, 6595291310671]))
  | 145 => (0xf3f3f3f3f0f0f0f0, (fromLimbs [13345486104635553785, 1998602559495]), (fromLimbs [16606417687249041405, 6595291310671]))
  | 146 => (0xf3f3f3f3f3f3f3f3, (fromLimbs [18121634873859291131, 4214839239671]), (fromLimbs [16606417687249041405, 6595291310671]))
  | 147 => (0xf555f555f555f555, (fromLimbs [10931244935612815677, 6595947346975]), (fromLimbs [15435472206263224748, 6586620373070]))
  | 148 => (0xf5f5f5f5f5f5f5f5, (fromLimbs [13238249186140191101, 6595947789343]), (fromLimbs [17759330464390068717, 6595291310671]))
  | 149 => (0xf800f800f800f800, (fromLimbs [1157425379249750048, 73366765572]), (fromLimbs [4808791108013834408, 6586888806500]))
  | 150 => (0xf888f888f888f888, (fromLimbs [1157425379249750048, 73366765572]), (fromLimbs [7781770498613567659, 8795743581685]))
  | 151 => (0xf8f0f8f0f8f0f8f0, (fromLimbs [12769024798205686121, 1997514137607]), (fromLimbs [16644691721237492205, 6595828181615]))
  | 152 => (0xf8f8f8f888888888, (fromLimbs [1162087317154828320, 4648861703]), (fromLimbs [3020287863733612771, 2763808675775]))
  | 153 => (0xf8f8f8f8f8f8f8f8, (fromLimbs [12769024798205686121, 1997514137607]), (fromLimbs [17293813704114041327, 8796093022207]))
  | 154 => (0xfa00fa00fa00fa00, (fromLimbs [5771444561955292320, 2272429867012]), (fromLimbs [4808799904241075896, 6586888806500]))
  | 155 => (0xfaaafaaaf000f000, (fromLimbs [1733886685671229088, 74455187460]), (fromLimbs [4770517963155150584, 6587506684741]))
  | 156 => (0xfaaafaaafaaafaaa, (fromLimbs [8672924517346485986, 2273512440804]), (fromLimbs [7781780145244468987, 8795824584693]))
  | 157 => (0xfaf0aa00faf0aa00, (fromLimbs [14995960237197141216, 2268068184064]), (fromLimbs [14311835892230973428, 1169055475822]))
  | 158 => (0xfaf0faf0aa00aa00, (fromLimbs [5776106499860370592, 2203711963143]), (fromLimbs [4808818346828158704, 554956153455]))
  | 159 => (0xfaf0faf0faf0faf0, (fromLimbs [17383043980911228393, 4196577239047]), (fromLimbs [16644700517464733693, 6595828181615]))
  | 160 => (0xfafaf0f0fafaf0f0, (fromLimbs [12771358516467479401, 1998629822471]), (fromLimbs [16608673889408415741, 6595459083983]))
  | 161 => (0xfafafafaaaaaaaaa, (fromLimbs [8677586455251564258, 2204794536935]), (fromLimbs [7781797737427891955, 2763810928639]))
  | 162 => (0xfafafafaf0f0f0f0, (fromLimbs [13345486104627165161, 1998602559495]), (fromLimbs [16606417725975148541, 6596365056847]))
  | 163 => (0xfafafafafafafafa, (fromLimbs [17977519685775046635, 4197659370471]), (fromLimbs [17293822500341282815, 8796093022207]))
  | 164 => (0xfc00fc00fc00fc00, (fromLimbs [1445655859555026976, 4508591652868]), (fromLimbs [5961712681382103208, 6586888806500]))
  | 165 => (0xfca8fca8fca8fca8, (fromLimbs [3752660110082402400, 4508592095236]), (fromLimbs [8934692922385496299, 8795824584693]))
  | 166 => (0xfcccfcccfcccfccc, (fromLimbs [1563740109897812269, 6303889562639]), (fromLimbs [18446734427078650287, 8796012019199]))
  | 167 => (0xfcf0fcf0fcf0fcf0, (fromLimbs [13057255278510963049, 6432739024903]), (fromLimbs [17797613294605761005, 6595828181615]))
  | 168 => (0xfcfcf0f0fcfcf0f0, (fromLimbs [13057542146930538861, 6395694866447]), (fromLimbs [17761586666549443053, 6595459083983]))
  | 169 => (0xfcfcfcfccccccccc, (fromLimbs [1559254111043017005, 6235170085903]), (fromLimbs [13685234200015272431, 8796090769343]))
  | 170 => (0xfcfcfcfcf0f0f0f0, (fromLimbs [12769310775419679081, 2000198492175]), (fromLimbs [17759330503116175853, 6596365056847]))
  | 171 => (0xfcfcfcfcfcfcfcfc, (fromLimbs [13094133998055946605, 6578767920143]), (fromLimbs [18446735277482310127, 8796093022207]))
  | 172 => (0xfe00fe00fe00fe00, (fromLimbs [6059675042260569248, 6707654754308]), (fromLimbs [5961721477609344696, 6586888806500]))
  | 173 => (0xfeeefeeef000f000, (fromLimbs [1743320599645095584, 77141114895]), (fromLimbs [5923457128709463800, 6587775120207]))
  | 174 => (0xfeeefeeefeeefeee, (fromLimbs [9079239247994548207, 8504035237871]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 175 => (0xfef00000fef00000, (fromLimbs [10672504594854864992, 4467219365888]), (fromLimbs [10672854857801297780, 1168516335626]))
  | 176 => (0xfef0fef000000000, (fromLimbs [1162087421374993568, 7339507719]), (fromLimbs [1161956046873468656, 554417029647]))
  | 177 => (0xfef0fef0fef0fef0, (fromLimbs [17671274461216505321, 8631802126343]), (fromLimbs [17797622090833002493, 6595828181615]))
  | 178 => (0xfefefefefefefefe, (fromLimbs [18302628885625307119, 8778913153007]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 179 => (0xff000000ff000000, (fromLimbs [1447988919618258992, 4467218972672]), (fromLimbs [1160811669480820272, 1168247898112]))
  | 180 => (0xff00f000f000f000, (fromLimbs [1157425379258138672, 73366765572]), (fromLimbs [5923438647393652408, 6586351935556]))
  | 181 => (0xff00ff0000000000, (fromLimbs [1152921883847525552, 7337934852]), (fromLimbs [1161937604283764400, 554067591172]))
  | 182 => (0xff00ff00ff00ff00, (fromLimbs [6203790230344813744, 6724834623492]), (fromLimbs [5961721477609344696, 6586888806500]))
  | 183 => (0xff0fff0fff0fff0f, (fromLimbs [6835144654753615542, 6871945650172]), (fromLimbs [6610843460485893818, 8787153647092]))
  | 184 => (0xff11ff11ff11ff11, (fromLimbs [15427179867975572656, 6999712538644]), (fromLimbs [5961721477609344696, 6586888806500]))
  | 185 => (0xff30ff30ff30ff30, (fromLimbs [17734184118502948080, 6999712980996]), (fromLimbs [5961722328013004536, 6586969809508]))
  | 186 => (0xff33ff3300000000, (fromLimbs [1729400790977844912, 8420065284]), (fromLimbs [1161938454687424240, 554148594180]))
  | 187 => (0xff33ff33ff33ff33, (fromLimbs [18328659823366766322, 7000795112436]), (fromLimbs [5961722328013004536, 6586969809508]))
  | 188 => (0xff550000ff550000, (fromLimbs [10671665529821612084, 4467218972680]), (fromLimbs [10672854024577634100, 1168516335626]))
  | 189 => (0xff55ff00ff55ff00, (fromLimbs [15427466840548166836, 6724834623500]), (fromLimbs [15473763832706158524, 6587157244014]))
  | 190 => (0xff55ff55ff55ff55, (fromLimbs [15545264118318357949, 8795010448415]), (fromLimbs [15473763832706158524, 6587157244014]))
  | 191 => (0xff80ff80ff80ff80, (fromLimbs [6203790230344813744, 6724834623492]), (fromLimbs [8285578885332528825, 6595478741093]))
  | 192 => (0xff88f888f888f888, (fromLimbs [1157425379258138672, 73366765572]), (fromLimbs [8934700868209077947, 8795743581685]))
  | 193 => (0xff88ff88ff88ff88, (fromLimbs [6203790230344813744, 6724834623492]), (fromLimbs [8934700868209077947, 8795743581685]))
  | 194 => (0xffa0ffa0ffa0ffa0, (fromLimbs [8510794480872189168, 6724835065860]), (fromLimbs [8285579735736188665, 6595559744101]))
  | 195 => (0xffaaffaa00000000, (fromLimbs [1729383190201861808, 8420065284]), (fromLimbs [1161938459053760240, 555222340357]))
  | 196 => (0xffaaffaaaaaaaaaa, (fromLimbs [8668421021877118706, 2207477318628]), (fromLimbs [8934701718610116339, 2763542493173]))
  | 197 => (0xffaaffaaff00ff00, (fromLimbs [6780251536699150000, 6725916753924]), (fromLimbs [5961722332379340536, 6588043555685]))
  | 198 => (0xffaaffaaffaaffaa, (fromLimbs [9105270185736007410, 6725917197284]), (fromLimbs [8934701718612737787, 8795824584693]))
  | 199 => (0xffc0ffc0ffc0ffc0, (fromLimbs [6284995761142615481, 8374103638023]), (fromLimbs [17797621240429342653, 6595747178607]))
  | 200 => (0xffcc0000ffcc0000, (fromLimbs [1448275892190857268, 4467218972680]), (fromLimbs [10672858426923314996, 1168684108938]))
  | 201 => (0xffccff00ffccff00, (fromLimbs [6204077202917412020, 6724834623500]), (fromLimbs [15473768235051839420, 6587325017326]))
  | 202 => (0xffccffcccccccccc, (fromLimbs [1559236510342565309, 6235176377359]), (fromLimbs [13685242145838854079, 8796009766335]))
  | 203 => (0xffccffccff00ff00, (fromLimbs [6213224040165657776, 6724836196367]), (fromLimbs [5961739074161725112, 6588230988143]))
  | 204 => (0xffccffccffccffcc, (fromLimbs [6321874480687599037, 8520132533263]), (fromLimbs [18446743223305891775, 8796012019199]))
  | 205 => (0xffe00000ffe00000, (fromLimbs [1449114957232498800, 4467219365888]), (fromLimbs [10672854857801297780, 1168516335626]))
  | 206 => (0xffe0ffe000000000, (fromLimbs [1162069820607399088, 7339507719]), (fromLimbs [1161956046873468656, 554417029647]))
  | 207 => (0xffe0ffe0ffe0ffe0, (fromLimbs [8592000011669990905, 8374104080391]), (fromLimbs [17797622090833002493, 6595828181615]))
  | 208 => (0xffeeffeeffeeffee, (fromLimbs [9223354436078792703, 8521215107055]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 209 => (0xfff00000fff00000, (fromLimbs [10672504594863253616, 4467219365888]), (fromLimbs [10672854857801297780, 1168516335626]))
  | 210 => (0xfff08880fff08880, (fromLimbs [10672504594863253616, 4467219365888]), (fromLimbs [13032743295926464373, 1177643141163]))
  | 211 => (0xfff0f0f0fff0f0f0, (fromLimbs [13059588338577340793, 6395728420871]), (fromLimbs [17761591060431011837, 6595291310671]))
  | 212 => (0xfff0ff00fff0ff00, (fromLimbs [15428305905589808368, 6724835016708]), (fromLimbs [15473764665929822204, 6587157244014]))
  | 213 => (0xfff0fff000000000, (fromLimbs [1162087421383382192, 7339507719]), (fromLimbs [1161956046873468656, 554417029647]))
  | 214 => (0xfff0fff088808880, (fromLimbs [1162087421383382192, 7339507719]), (fromLimbs [3524096250452573937, 563543835183]))
  | 215 => (0xfff0fff0f0f0f0f0, (fromLimbs [12769024902434239993, 2000204783623]), (fromLimbs [17759339294977081341, 6595291310671]))
  | 216 => (0xfff0fff0ff00ff00, (fromLimbs [6212955767880670384, 6724836196359]), (fromLimbs [5961739920199048952, 6587238244975]))
  | 217 => (0xfff0fff0fff0fff0, (fromLimbs [17815389649300749817, 8648981995527]), (fromLimbs [17797622090833002493, 6595828181615]))
  | 218 => (0xfff80000fff80000, (fromLimbs [10672504594863253616, 4467219365888]), (fromLimbs [10672859260146970484, 1168684108938]))
  | 219 => (0xfff88888fff88888, (fromLimbs [10672504594863253616, 4467219365888]), (fromLimbs [13681865278803013495, 3377907981755]))
  | 220 => (0xfff8fff800000000, (fromLimbs [1162087421383382192, 7339507719]), (fromLimbs [1161956051239804656, 555490775823]))
  | 221 => (0xfff8fff888888888, (fromLimbs [1162087421383382192, 7339507719]), (fromLimbs [4173218233329123059, 2763808675775]))
  | 222 => (0xfff8fff8fff8fff8, (fromLimbs [17815389649300749817, 8648981995527]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 223 => (0xfffafffafffafffa, (fromLimbs [18409865354164568059, 8650064126951]), (fromLimbs [18446744073709551615, 8796093022207]))
  | 224 => (0xffff000000000000, (fromLimbs [1153225807515091504, 1367343112]), (fromLimbs [1152948799304371824, 285212682]))
  | 225 => (0xffff0000ffff0000, (fromLimbs [10672792121486633588, 4468301496328]), (fromLimbs [10672859260146970484, 1168684108938]))
  | 226 => (0xffff8888ffff8888, (fromLimbs [10672792121486633588, 4468301496328]), (fromLimbs [13681865278803013495, 3377907981755]))
  | 227 => (0xffffa0a0ffffa0a0, (fromLimbs [12978670334399769204, 4468301545480]), (fromLimbs [17752588262446104565, 1177357315791]))
  | 228 => (0xffffaaaaaaaaaaaa, (fromLimbs [8668724391561045746, 2200430887912]), (fromLimbs [8925712110467677939, 2209760147455]))
  | 229 => (0xfffff000fffff000, (fromLimbs [10672792121489779316, 4472663572492]), (fromLimbs [15437738037873504252, 6586788146382]))
  | 230 => (0xfffff0f0f0f0f0f0, (fromLimbs [12769311225325826937, 1998596268047]), (fromLimbs [17759339264916471805, 6595291310671]))
  | 231 => (0xffffff00ff00ff00, (fromLimbs [6204094258232544944, 6725916753932]), (fromLimbs [5961739907318206200, 6587157241966]))
  | 232 => (0xffffffff00000000, (fromLimbs [1738834600798688944, 8421638159]), (fromLimbs [1161956051239804656, 555490775823]))
  | 233 => (0xffffffff88888888, (fromLimbs [1738834600798688944, 8421638159]), (fromLimbs [4173218233329123059, 2763808675775]))
  | 234 => (0xfffffffff000f000, (fromLimbs [1743338200429467312, 77141114895]), (fromLimbs [5923457128709463800, 6587775120207]))
  | 235 => (0xfffffffff888f888, (fromLimbs [1743338200429467312, 77141114895]), (fromLimbs [8934719310798782203, 8796093020159]))
  | _ => (0,0,0)
def ids : Nat → Nat → List Nat
  | 9, 0 => [82,96,138,179,182,225,232]
  | 9, 1 => [82,96,138,182,224,225,232]
  | 9, 2 => [55,82,96,138,182,225,232]
  | 9, 3 => [82,96,138,182,198,225,232]
  | 9, 4 => [30,82,96,138,182,225,232]
  | 9, 5 => [55,96,138,182,225,232]
  | 9, 6 => [66,82,96,138,182,225,232]
  | 9, 7 => [82,89,96,138,182,225,232]
  | 9, 8 => [81,82,96,138,182,225,232]
  | 9, 9 => [82,96,138,182,225,232]
  | 9, 10 => [82,96,138,182,217,225,232]
  | 9, 11 => [76,82,96,138,182,225,232]
  | 9, 12 => [82,96,138,163,182,225,232]
  | 9, 13 => [82,96,136,138,182,225,232]
  | 9, 14 => [82,95,96,138,182,225,232]
  | 9, 15 => [1,82,96,138,182,232]
  | 9, 16 => [11,82,96,138,182,225,232]
  | 9, 17 => [82,96,129,138,182,225,232]
  | 9, 18 => [82,96,130,138,182,225,232]
  | 9, 19 => [30,82,96,182,225,232]
  | 9, 20 => [11,82,96,138,225,232]
  | 8, 0 => [1,82,96,129,138,182,232]
  | 8, 1 => [82,96,138,198,204,225,232]
  | 8, 2 => [11,82,96,129,138,182,225,232]
  | 8, 3 => [82,96,138,156,182,225,232]
  | 8, 4 => [11,82,96,138,217,225,232]
  | 8, 5 => [44,45,82,138,182,225,232]
  | 8, 6 => [82,96,138,182,190,225,232]
  | 8, 7 => [82,96,138,182,200,204,232]
  | 8, 8 => [73,82,89,96,182,225,232]
  | 8, 9 => [1,82,91,96,138,182,232]
  | 8, 10 => [66,82,96,138,182,193,225,232]
  | 8, 11 => [45,82,129,138,182,225,232]
  | 8, 12 => [82,96,138,182,225,230,232]
  | 8, 13 => [82,96,138,161,182,225,232]
  | 8, 14 => [30,82,95,96,182,225,232]
  | 8, 15 => [73,82,96,138,182,227,232]
  | 8, 16 => [78,82,96,138,182,217,225,232]
  | 8, 17 => [1,82,96,130,138,182,232]
  | 8, 18 => [1,82,96,138,181,182,232]
  | 8, 19 => [6,11,82,96,138,225,232]
  | 8, 20 => [45,82,91,138,182,225,232]
  | 8, 21 => [11,76,82,96,138,225,232]
  | 8, 22 => [55,96,138,182,198,225,232]
  | 8, 23 => [82,96,138,169,182,225,232]
  | 8, 24 => [82,96,138,163,182,204,225,232]
  | 8, 25 => [45,82,96,138,179,182,225,232]
  | 8, 26 => [30,55,96,138,182,225,232]
  | 8, 27 => [45,80,82,138,182,225,232]
  | 8, 28 => [45,82,96,138,182,224,225,232]
  | 8, 29 => [76,82,94,96,138,182,225,232]
  | 8, 30 => [0,82,96,138,163,182,225]
  | 8, 31 => [82,96,138,178,182,225,232]
  | 8, 32 => [45,82,130,138,182,225,232]
  | 8, 33 => [0,82,96,136,138,182,225]
  | 8, 34 => [45,82,138,181,182,225,232]
  | 8, 35 => [50,82,96,138,182,225,232]
  | 8, 36 => [82,96,125,138,182,225]
  | 8, 37 => [82,96,138,159,182,225,232]
  | 8, 38 => [17,82,96,138,182,225,232]
  | 8, 39 => [82,96,129,130,138,182,225,232]
  | 8, 40 => [82,96,129,138,181,182,225,232]
  | 8, 41 => [82,96,134,138,182,225,232]
  | 8, 42 => [30,66,82,96,138,182,225,232]
  | 8, 43 => [76,82,96,137,138,182,225,232]
  | 8, 44 => [0,73,82,96,138,182,225]
  | 8, 45 => [82,90,96,138,182,225,232]
  | 8, 46 => [55,66,96,138,182,225,232]
  | 8, 47 => [55,82,96,138,182,225,232]
  | 8, 48 => [82,92,96,138,182,225,232]
  | 8, 49 => [82,96,130,138,217,225,232]
  | 8, 50 => [55,89,96,138,182,225,232]
  | 8, 51 => [40,82,96,138,182,225,232]
  | 8, 52 => [82,87,96,138,182,225,232]
  | 8, 53 => [1,30,82,96,182,232]
  | 8, 54 => [82,96,138,182,225,231,232]
  | 8, 55 => [11,30,82,96,182,225,232]
  | 8, 56 => [11,82,96,138,163,225,232]
  | 8, 57 => [11,82,96,136,138,225,232]
  | 8, 58 => [76,82,91,96,138,225,232]
  | 8, 59 => [82,96,109,138,225,232]
  | 8, 60 => [11,73,82,96,138,225,232]
  | 8, 61 => [41,82,96,138,182,225,232]
  | 8, 62 => [80,82,96,130,138,182,225,232]
  | 8, 63 => [30,45,82,182,225,232]
  | 8, 64 => [66,82,96,138,153,182,225,232]
  | 8, 65 => [55,81,96,138,182,225,232]
  | 8, 66 => [73,82,94,96,138,182,225,232]
  | 8, 67 => [10,11,82,96,138,225,232]
  | 8, 68 => [30,82,96,129,182,225,232]
  | 8, 69 => [82,96,138,182,201,225,232]
  | 8, 70 => [55,82,96,138,182,217,225,232]
  | 8, 71 => [82,89,138,171,182,225,232]
  | 8, 72 => [54,55,96,138,182,225,232]
  | 8, 73 => [82,96,138,182,209,232]
  | 8, 74 => [30,82,91,96,182,225,232]
  | 8, 75 => [82,96,109,129,138,182,225,232]
  | 8, 76 => [82,96,138,182,202,225,232]
  | 8, 77 => [82,96,138,182,193,225,232]
  | 8, 78 => [82,96,110,138,182,225,232]
  | 8, 79 => [11,82,95,96,138,225,232]
  | 8, 80 => [76,82,96,138,159,182,225,232]
  | 8, 81 => [62,82,96,138,182,225,232]
  | 8, 82 => [30,82,96,130,182,225,232]
  | 8, 83 => [1,82,96,138,182,204,232]
  | 8, 84 => [30,82,96,181,182,225,232]
  | 8, 85 => [0,1,82,96,138,182]
  | 8, 86 => [82,96,138,182,196,225,232]
  | 8, 87 => [0,11,82,96,138,182,225]
  | 8, 88 => [30,45,82,96,138,182,225,232]
  | 8, 89 => [82,93,96,138,182,225,232]
  | 8, 90 => [45,55,96,138,182,225,232]
  | 8, 91 => [82,96,138,182,209,217,232]
  | 8, 92 => [82,96,138,182,198,225,232]
  | 8, 93 => [0,45,82,138,182,225]
  | 8, 94 => [82,96,103,129,182,225,232]
  | 8, 95 => [1,11,82,96,138,232]
  | 8, 96 => [30,82,96,138,182,225,232]
  | 8, 97 => [55,96,138,182,225,232]
  | 8, 98 => [55,82,96,136,138,182,225,232]
  | 8, 99 => [11,82,96,138,171,182,225,232]
  | 8, 100 => [82,91,96,138,182,204,225,232]
  | 8, 101 => [27,30,82,96,182,225,232]
  | 8, 102 => [11,45,82,138,225,232]
  | 8, 103 => [82,96,138,146,182,225,232]
  | 8, 104 => [66,82,96,138,182,225,232]
  | 8, 105 => [82,89,96,138,182,225,232]
  | 8, 106 => [0,82,91,96,138,182,225]
  | 8, 107 => [11,82,96,129,138,225,232]
  | 8, 108 => [45,82,138,171,182,225,232]
  | 8, 109 => [82,96,138,153,182,225,232]
  | 8, 110 => [11,82,96,98,138,225,232]
  | 8, 111 => [0,80,82,96,138,182,225]
  | 8, 112 => [82,96,138,182,203,225,232]
  | 8, 113 => [24,82,96,138,182,225,232]
  | 8, 114 => [45,82,137,138,182,225,232]
  | 8, 115 => [55,96,138,182,217,225,232]
  | 8, 116 => [66,82,96,138,193,225,232]
  | 8, 117 => [51,55,96,138,182,225,232]
  | 8, 118 => [82,96,126,138,182,225,232]
  | 8, 119 => [82,96,129,137,138,182,225,232]
  | 8, 120 => [55,96,138,148,182,225,232]
  | 8, 121 => [82,91,96,138,171,182,225,232]
  | 8, 122 => [82,96,138,182,208,225,232]
  | 8, 123 => [11,82,96,138,139,225,232]
  | 8, 124 => [73,82,96,163,182,225,232]
  | 8, 125 => [66,82,96,138,182,217,225,232]
  | 8, 126 => [11,82,96,130,138,225,232]
  | 8, 127 => [11,82,96,138,181,225,232]
  | 8, 128 => [82,96,103,138,182,225,232]
  | 8, 129 => [30,82,96,182,204,225,232]
  | 8, 130 => [82,91,96,137,138,182,225,232]
  | 8, 131 => [82,96,130,138,171,182,225,232]
  | 8, 132 => [82,94,96,130,138,182,225,232]
  | 8, 133 => [30,76,82,96,138,182,225,232]
  | 8, 134 => [2,82,96,138,182,225,232]
  | 8, 135 => [82,96,138,182,223,225,232]
  | 8, 136 => [82,96,138,182,212,225,232]
  | 8, 137 => [76,82,89,96,138,182,225,232]
  | 8, 138 => [30,82,96,182,183,225,232]
  | 8, 139 => [82,96,130,138,156,182,225,232]
  | 8, 140 => [1,55,82,96,138,182,232]
  | 8, 141 => [11,30,82,96,225,232]
  | 8, 142 => [11,55,82,96,138,182,225,232]
  | 8, 143 => [57,82,96,138,182,225,232]
  | 8, 144 => [30,82,96,171,182,225,232]
  | 8, 145 => [30,82,94,96,182,225,232]
  | 8, 146 => [45,82,138,179,182,225,232]
  | 8, 147 => [82,96,125,129,138,182,225]
  | 8, 148 => [45,82,138,182,224,225,232]
  | 8, 149 => [5,82,96,138,182,225,232]
  | 8, 150 => [82,96,130,138,181,225,232]
  | 8, 151 => [55,73,96,138,182,225,232]
  | 8, 152 => [8,11,82,96,138,225,232]
  | 8, 153 => [30,82,96,137,182,225,232]
  | 8, 154 => [82,96,138,170,182,225,232]
  | 8, 155 => [82,96,129,138,182,224,225,232]
  | 8, 156 => [66,82,96,136,138,182,225,232]
  | 8, 157 => [82,96,130,182,217,225,232]
  | 8, 158 => [41,45,82,138,182,225,232]
  | 8, 159 => [0,82,96,138,182,204,225]
  | 8, 160 => [82,96,109,129,138,225,232]
  | 8, 161 => [82,96,138,193,225,232]
  | 8, 162 => [82,96,130,138,182,225,234]
  | 8, 163 => [55,82,96,130,138,182,225,232]
  | 8, 164 => [39,45,82,138,182,225,232]
  | 8, 165 => [82,96,138,182,194,225,232]
  | 8, 166 => [11,82,96,138,204,225,232]
  | 8, 167 => [82,96,138,182,217,225,232]
  | 8, 168 => [82,96,138,182,215,225,232]
  | 8, 169 => [76,96,138,182,198,225,232]
  | 8, 170 => [0,82,96,138,171,182,225]
  | 8, 171 => [0,82,94,96,138,182,225]
  | 8, 172 => [82,96,138,164,171,182,225,232]
  | 8, 173 => [55,96,101,138,182,225,232]
  | 8, 174 => [76,82,96,138,182,225,232]
  | 8, 175 => [1,30,82,96,138,182,232]
  | 8, 176 => [30,82,96,182,224,225,232]
  | 8, 177 => [30,55,82,96,182,225,232]
  | 8, 178 => [82,96,138,182,200,232]
  | 8, 179 => [30,82,87,96,182,225,232]
  | 8, 180 => [11,82,94,96,138,225,232]
  | 8, 181 => [11,55,96,138,182,225,232]
  | 8, 182 => [82,91,96,138,204,225,232]
  | 8, 183 => [45,82,96,136,138,182,225,232]
  | 8, 184 => [45,82,138,182,198,225,232]
  | 8, 185 => [1,66,82,96,138,182,232]
  | 8, 186 => [45,55,138,182,225,232]
  | 8, 187 => [11,66,82,96,138,182,225,232]
  | 8, 188 => [30,82,96,129,138,182,225,232]
  | 8, 189 => [82,96,138,163,182,225,232]
  | 8, 190 => [76,82,96,138,182,217,225,232]
  | 8, 191 => [82,96,108,138,182,225,232]
  | 8, 192 => [55,91,96,138,182,225,232]
  | 8, 193 => [82,96,138,182,225,228,232]
  | 8, 194 => [82,88,96,138,182,225,232]
  | 8, 195 => [55,80,96,138,182,225,232]
  | 8, 196 => [45,81,82,138,182,225,232]
  | 8, 197 => [82,96,138,162,182,225,232]
  | 8, 198 => [82,96,127,138,182,225,232]
  | 8, 199 => [0,55,82,96,138,182,225]
  | 8, 200 => [66,82,96,130,138,182,225,232]
  | 8, 201 => [66,82,96,138,181,182,225,232]
  | 8, 202 => [66,82,96,138,182,226,232]
  | 8, 203 => [82,96,103,129,138,182,225,232]
  | 8, 204 => [11,82,96,138,224,225,232]
  | 8, 205 => [11,55,82,96,138,225,232]
  | 8, 206 => [32,82,96,138,182,225,232]
  | 8, 207 => [49,82,96,138,182,225,232]
  | 8, 208 => [72,82,96,138,182,225,232]
  | 8, 209 => [45,82,138,182,187,225,232]
  | 8, 210 => [29,30,82,96,182,225,232]
  | 8, 211 => [82,96,138,154,182,225,232]
  | 8, 212 => [30,66,82,96,182,225,232]
  | 8, 213 => [30,82,89,96,182,225,232]
  | 8, 214 => [11,82,96,138,182,225,232]
  | 8, 215 => [24,30,82,96,182,225,232]
  | 8, 216 => [82,96,163,171,182,225,232]
  | 8, 217 => [66,82,96,153,182,225,232]
  | 8, 218 => [66,96,129,138,182,225,232]
  | 8, 219 => [73,82,96,138,163,182,225,232]
  | 8, 220 => [82,96,129,138,182,225,232]
  | 8, 221 => [82,96,98,138,182,225,232]
  | 8, 222 => [3,82,96,138,182,225,232]
  | 8, 223 => [1,82,96,138,182,217,232]
  | 8, 224 => [45,82,96,138,181,182,225,232]
  | 8, 225 => [0,55,96,138,182,225]
  | 8, 226 => [82,96,138,139,182,225,232]
  | 8, 227 => [82,96,130,138,182,225,232]
  | 8, 228 => [82,96,129,138,182,217,225,232]
  | 8, 229 => [0,82,89,96,138,182,225]
  | 8, 230 => [11,30,82,96,138,225,232]
  | 8, 231 => [55,96,138,171,182,225,232]
  | 8, 232 => [11,66,82,96,138,225,232]
  | 8, 233 => [55,96,137,138,182,225,232]
  | 8, 234 => [30,82,96,182,225,232]
  | 8, 235 => [27,82,96,138,182,225,232]
  | 8, 236 => [82,96,109,138,182,225,232]
  | 8, 237 => [8,82,96,138,182,225,232]
  | 8, 238 => [31,82,96,138,182,225,232]
  | 8, 239 => [82,96,153,182,225,232]
  | 8, 240 => [30,82,96,182,217,225,232]
  | 8, 241 => [82,96,103,182,225,232]
  | 8, 242 => [63,82,96,138,182,225,232]
  | 8, 243 => [64,82,96,138,182,225,232]
  | 8, 244 => [66,82,96,138,182,224,225,232]
  | 8, 245 => [82,96,138,182,183,225,232]
  | 8, 246 => [11,82,96,138,225,232]
  | 7, 0 => [30,55,91,96,182,225,232]
  | 7, 1 => [30,82,96,110,138,182,225,232]
  | 7, 2 => [30,82,88,96,182,225,232]
  | 7, 3 => [11,66,82,96,153,182,225,232]
  | 7, 4 => [82,96,103,125,138,182,225]
  | 7, 5 => [66,82,96,130,138,182,226,232]
  | 7, 6 => [55,96,138,182,193,225,232]
  | 7, 7 => [11,82,96,129,138,182,225,232]
  | 7, 8 => [11,55,95,96,138,225,232]
  | 7, 9 => [30,82,96,182,213,225]
  | 7, 10 => [45,82,96,138,182,225,230,232]
  | 7, 11 => [11,39,45,82,138,225,232]
  | 7, 12 => [24,30,45,82,182,225,232]
  | 7, 13 => [30,55,80,96,182,225,232]
  | 7, 14 => [30,62,82,96,138,182,225,232]
  | 7, 15 => [32,82,96,130,138,182,225,232]
  | 7, 16 => [30,76,82,96,198,225,232]
  | 7, 17 => [30,82,96,105,182,225,232]
  | 7, 18 => [79,96,138,182,225,232]
  | 7, 19 => [82,96,111,138,182,225,232]
  | 7, 20 => [66,82,96,138,182,209,232]
  | 7, 21 => [30,55,96,130,182,225,232]
  | 7, 22 => [1,55,96,138,182,204,232]
  | 7, 23 => [30,55,96,181,182,225,232]
  | 7, 24 => [30,45,81,82,182,225,232]
  | 7, 25 => [45,82,130,138,179,225,232]
  | 7, 26 => [11,82,96,138,148,225,232]
  | 7, 27 => [30,82,96,127,182,225,232]
  | 7, 28 => [82,96,101,130,138,182,225,232]
  | 7, 29 => [30,82,96,166,182,225,232]
  | 7, 30 => [30,55,58,96,182,225,232]
  | 7, 31 => [66,82,96,153,182,222,225,232]
  | 7, 32 => [0,30,55,82,96,182,225]
  | 7, 33 => [0,82,96,138,182,200]
  | 7, 34 => [11,68,82,96,138,225,232]
  | 7, 35 => [0,1,55,96,138,182]
  | 7, 36 => [2,55,82,96,138,182,225,232]
  | 7, 37 => [0,52,55,96,138,182,225]
  | 7, 38 => [82,96,119,125,138,182]
  | 7, 39 => [82,96,129,130,138,179,225,232]
  | 7, 40 => [0,11,82,96,138,171,225]
  | 7, 41 => [0,11,55,96,138,182,225]
  | 7, 42 => [82,96,138,153,182,193,225,232]
  | 7, 43 => [82,96,119,129,130,138,182,232]
  | 7, 44 => [55,82,96,138,182,212,225,232]
  | 7, 45 => [82,96,103,109,138,225,232]
  | 7, 46 => [11,55,96,101,138,225,232]
  | 7, 47 => [45,82,131,138,182,225,232]
  | 7, 48 => [1,45,82,138,182,217,232]
  | 7, 49 => [66,78,96,138,182,217,225,232]
  | 7, 50 => [55,96,138,182,209,217,232]
  | 7, 51 => [82,96,149,153,182,225,232]
  | 7, 52 => [23,30,45,82,182,225,232]
  | 7, 53 => [82,96,138,193,225,233]
  | 7, 54 => [0,30,45,82,138,182,225]
  | 7, 55 => [30,66,82,96,182,226,232]
  | 7, 56 => [0,1,66,82,96,138,182]
  | 7, 57 => [30,82,96,103,129,182,225,232]
  | 7, 58 => [11,30,82,96,224,225,232]
  | 7, 59 => [0,45,55,138,182,225]
  | 7, 60 => [11,30,55,82,96,225,232]
  | 7, 61 => [11,82,96,138,200,232]
  | 7, 62 => [1,11,55,96,138,232]
  | 7, 63 => [30,55,96,138,182,225,232]
  | 7, 64 => [11,52,55,96,138,225,232]
  | 7, 65 => [30,32,82,96,182,225,232]
  | 7, 66 => [45,82,138,139,182,225,232]
  | 7, 67 => [30,43,45,82,182,225,232]
  | 7, 68 => [45,82,96,130,138,217,225,232]
  | 7, 69 => [82,96,120,130,138,182,225,232]
  | 7, 70 => [76,82,96,138,182,195,225]
  | 7, 71 => [45,82,133,138,182,225,232]
  | 7, 72 => [82,96,109,119,138,232]
  | 7, 73 => [66,82,96,138,182,209,217,232]
  | 7, 74 => [45,82,130,138,182,225,232]
  | 7, 75 => [1,55,96,138,171,182,232]
  | 7, 76 => [45,82,96,138,182,225,231,232]
  | 7, 77 => [82,96,129,138,139,182,225,232]
  | 7, 78 => [11,45,82,138,198,225,232]
  | 7, 79 => [30,45,82,182,187,225,232]
  | 7, 80 => [38,82,96,182,225,232]
  | 7, 81 => [66,82,96,130,153,182,225,232]
  | 7, 82 => [0,45,82,138,146,182,225]
  | 7, 83 => [82,96,129,138,177,182,225,232]
  | 7, 84 => [0,45,82,89,138,182,225]
  | 7, 85 => [82,96,129,130,138,182,225,232]
  | 7, 86 => [11,30,45,82,138,225,232]
  | 7, 87 => [1,45,76,82,138,182,232]
  | 7, 88 => [27,30,55,96,182,225,232]
  | 7, 89 => [1,11,66,82,96,138,232]
  | 7, 90 => [6,82,96,98,138,225,232]
  | 7, 91 => [30,66,82,96,138,182,225,232]
  | 7, 92 => [11,45,55,138,225,232]
  | 7, 93 => [55,82,96,130,138,181,225,232]
  | 7, 94 => [30,82,96,119,129,182,232]
  | 7, 95 => [30,82,96,154,182,225,232]
  | 7, 96 => [1,55,96,137,138,182,232]
  | 7, 97 => [14,82,96,130,138,182,225,232]
  | 7, 98 => [30,52,82,96,182,225,232]
  | 7, 99 => [11,55,96,129,138,225,232]
  | 7, 100 => [11,82,96,138,163,225,232]
  | 7, 101 => [55,96,138,153,182,225,232]
  | 7, 102 => [65,82,96,138,182,217,225,232]
  | 7, 103 => [28,30,45,82,182,225,232]
  | 7, 104 => [11,55,96,98,138,225,232]
  | 7, 105 => [82,96,138,152,182,225,232]
  | 7, 106 => [0,82,96,105,138,182,225]
  | 7, 107 => [11,45,82,138,146,225,232]
  | 7, 108 => [11,45,66,82,138,225,232]
  | 7, 109 => [11,45,82,89,138,225,232]
  | 7, 110 => [3,11,55,96,138,225,232]
  | 7, 111 => [0,55,96,130,138,182,225]
  | 7, 112 => [11,82,96,108,138,225,232]
  | 7, 113 => [82,96,107,138,182,225,232]
  | 7, 114 => [30,66,82,96,138,193,225,232]
  | 7, 115 => [82,96,109,138,225,232]
  | 7, 116 => [1,55,96,138,182,190,232]
  | 7, 117 => [45,55,137,138,182,225,232]
  | 7, 118 => [11,82,96,138,167,225,232]
  | 7, 119 => [11,55,91,96,138,225,232]
  | 7, 120 => [30,45,82,182,225,232]
  | 7, 121 => [11,82,88,96,138,225,232]
  | 7, 122 => [50,82,96,138,182,217,225,232]
  | 7, 123 => [45,82,96,138,182,209,232]
  | 7, 124 => [11,82,96,138,213,225]
  | 7, 125 => [11,12,82,96,138,225,232]
  | 7, 126 => [30,66,96,129,182,225,232]
  | 7, 127 => [30,82,96,129,182,225,232]
  | 7, 128 => [55,82,96,130,138,182,225,234]
  | 7, 129 => [1,82,96,153,182,232]
  | 7, 130 => [11,55,80,96,138,225,232]
  | 7, 131 => [27,45,82,138,182,225,232]
  | 7, 132 => [30,82,96,98,182,225,232]
  | 7, 133 => [11,55,96,138,139,225,232]
  | 7, 134 => [11,82,96,153,182,225,232]
  | 7, 135 => [82,91,96,138,216,225,232]
  | 7, 136 => [82,96,130,138,147,182,225,232]
  | 7, 137 => [55,82,96,138,182,217,225,232]
  | 7, 138 => [11,55,96,130,138,225,232]
  | 7, 139 => [11,55,96,138,181,225,232]
  | 7, 140 => [11,45,81,82,138,225,232]
  | 7, 141 => [1,45,73,82,138,182,232]
  | 7, 142 => [27,82,96,129,138,182,225,232]
  | 7, 143 => [11,82,96,138,162,225,232]
  | 7, 144 => [11,82,96,127,138,225,232]
  | 7, 145 => [55,82,96,138,182,215,225,232]
  | 7, 146 => [45,82,109,138,182,225,232]
  | 7, 147 => [11,82,96,138,166,225,232]
  | 7, 148 => [55,96,103,138,182,225,232]
  | 7, 149 => [11,66,82,96,138,182,225,233]
  | 7, 150 => [11,82,96,97,138,225,232]
  | 7, 151 => [30,55,96,182,204,225,232]
  | 7, 152 => [8,45,82,138,182,225,232]
  | 7, 153 => [0,11,55,82,96,138,225]
  | 7, 154 => [31,45,82,138,182,225,232]
  | 7, 155 => [30,82,91,96,182,225,232]
  | 7, 156 => [82,96,138,172,225,232]
  | 7, 157 => [45,82,153,182,225,232]
  | 7, 158 => [1,75,82,96,138,182,232]
  | 7, 159 => [78,82,96,138,182,213,225]
  | 7, 160 => [45,73,138,163,182,225,232]
  | 7, 161 => [66,82,96,138,150,182,225,232]
  | 7, 162 => [8,82,96,129,138,182,225,232]
  | 7, 163 => [0,30,55,96,182,225]
  | 7, 164 => [31,82,96,129,138,182,225,232]
  | 7, 165 => [11,75,82,96,138,182,225,232]
  | 7, 166 => [0,1,45,82,96,138,182]
  | 7, 167 => [82,96,109,138,217,225,232]
  | 7, 168 => [2,55,96,138,182,225,232]
  | 7, 169 => [66,71,82,96,182,225,232]
  | 7, 170 => [30,45,82,182,217,225,232]
  | 7, 171 => [55,96,138,182,212,225,232]
  | 7, 172 => [11,66,82,96,138,226,232]
  | 7, 173 => [55,96,119,138,182,232]
  | 7, 174 => [45,82,96,138,182,209,217,232]
  | 7, 175 => [1,82,96,103,182,232]
  | 7, 176 => [9,11,45,82,138,225,232]
  | 7, 177 => [0,30,66,82,96,182,225]
  | 7, 178 => [45,82,138,182,199,225,232]
  | 7, 179 => [11,32,82,96,138,225,232]
  | 7, 180 => [1,30,76,82,96,182,232]
  | 7, 181 => [11,43,45,82,138,225,232]
  | 7, 182 => [30,55,96,182,183,225,232]
  | 7, 183 => [2,66,82,96,138,182,225,232]
  | 7, 184 => [11,30,55,96,225,232]
  | 7, 185 => [30,45,82,96,138,182,225,232]
  | 7, 186 => [82,96,138,156,166,182,225,232]
  | 7, 187 => [66,82,96,138,182,212,225,232]
  | 7, 188 => [45,82,138,182,211,225,232]
  | 7, 189 => [11,45,82,138,187,225,232]
  | 7, 190 => [66,69,82,96,138,182,225,232]
  | 7, 191 => [30,55,96,171,182,225,232]
  | 7, 192 => [82,96,130,138,213,225]
  | 7, 193 => [30,82,86,96,182,225]
  | 7, 194 => [45,82,103,182,225,232]
  | 7, 195 => [45,55,138,179,182,225,232]
  | 7, 196 => [0,82,96,120,138,182,225]
  | 7, 197 => [82,96,129,138,182,211,225,232]
  | 7, 198 => [11,82,96,119,129,138,232]
  | 7, 199 => [30,82,96,125,129,138,182,225]
  | 7, 200 => [55,82,96,138,182,216,225,232]
  | 7, 201 => [11,55,84,96,138,225,232]
  | 7, 202 => [30,70,82,96,182,225,232]
  | 7, 203 => [82,96,110,138,182,217,225,232]
  | 7, 204 => [82,96,130,153,182,225,232]
  | 7, 205 => [11,30,66,82,96,225,232]
  | 7, 206 => [45,55,138,182,224,225,232]
  | 7, 207 => [45,82,138,164,182,225,232]
  | 7, 208 => [4,66,82,96,138,182,225,232]
  | 7, 209 => [8,11,55,96,138,225,232]
  | 7, 210 => [30,55,96,137,182,225,232]
  | 7, 211 => [82,96,153,182,226,232]
  | 7, 212 => [62,82,96,138,182,217,225,232]
  | 7, 213 => [55,96,130,182,217,225,232]
  | 7, 214 => [45,82,138,168,182,225,232]
  | 7, 215 => [5,11,45,82,138,225,232]
  | 7, 216 => [11,24,30,82,96,225,232]
  | 7, 217 => [11,82,96,163,171,225,232]
  | 7, 218 => [75,82,96,130,138,182,225,232]
  | 7, 219 => [45,82,138,182,183,225,232]
  | 7, 220 => [66,82,96,130,138,181,225,232]
  | 7, 221 => [11,45,82,138,225,232]
  | 7, 222 => [76,82,96,138,182,209,232]
  | 7, 223 => [30,82,96,109,129,138,225,232]
  | 7, 224 => [11,30,81,82,96,225,232]
  | 7, 225 => [1,78,82,96,138,182,232]
  | 7, 226 => [4,66,82,96,138,193,225,232]
  | 7, 227 => [82,96,121,130,138,182,225,232]
  | 7, 228 => [82,96,129,138,182,183,225,232]
  | 7, 229 => [46,82,96,138,182,217,225,232]
  | 7, 230 => [11,66,82,96,153,225,232]
  | 7, 231 => [30,82,96,109,182,225,232]
  | 7, 232 => [55,96,138,193,225,232]
  | 7, 233 => [55,96,138,182,197,225,232]
  | 7, 234 => [82,96,109,136,138,225,232]
  | 7, 235 => [11,66,96,129,138,225,232]
  | 7, 236 => [11,82,96,129,138,225,232]
  | 7, 237 => [45,82,138,182,195,225]
  | 7, 238 => [45,82,130,138,182,229,232]
  | 7, 239 => [82,106,138,182,225,232]
  | 7, 240 => [40,82,138,146,182,225,232]
  | 7, 241 => [0,45,82,138,182,217,225]
  | 7, 242 => [82,96,104,138,182,225,232]
  | 7, 243 => [82,96,103,129,182,217,225,232]
  | 7, 244 => [1,44,45,82,138,182,232]
  | 7, 245 => [82,96,129,130,138,182,229,232]
  | 7, 246 => [55,96,138,182,217,225,232]
  | 7, 247 => [30,45,73,82,182,225,232]
  | 7, 248 => [82,96,138,182,229,234]
  | 7, 249 => [45,82,138,144,182,225,232]
  | 7, 250 => [82,96,135,182,225,232]
  | 7, 251 => [30,45,82,88,182,225,232]
  | 7, 252 => [0,11,55,96,138,225]
  | 7, 253 => [82,96,138,153,193,225,232]
  | 7, 254 => [82,96,103,129,182,207,225,232]
  | 7, 255 => [25,82,96,129,182,225,232]
  | 7, 256 => [66,82,96,130,138,182,225,234]
  | 7, 257 => [12,30,45,82,182,225,232]
  | 7, 258 => [30,75,82,96,182,225,232]
  | 7, 259 => [20,66,82,96,153,182,225,232]
  | 7, 260 => [82,96,138,155,182,225,232]
  | 7, 261 => [0,30,45,82,96,182,225]
  | 7, 262 => [82,96,138,150,182,225,232]
  | 7, 263 => [11,45,82,138,217,225,232]
  | 7, 264 => [38,82,96,103,129,182,225,232]
  | 7, 265 => [0,55,94,96,138,182,225]
  | 7, 266 => [66,82,96,138,182,217,225,232]
  | 7, 267 => [30,82,96,121,182,225,232]
  | 7, 268 => [66,82,96,138,182,215,225,232]
  | 7, 269 => [66,82,96,132,138,182,225,232]
  | 7, 270 => [71,82,96,182,225,232]
  | 7, 271 => [30,50,55,96,182,225,232]
  | 7, 272 => [74,82,96,130,138,182,225,232]
  | 7, 273 => [45,82,138,182,225,230,232]
  | 7, 274 => [30,55,96,179,182,225,232]
  | 7, 275 => [1,82,96,138,169,182,232]
  | 7, 276 => [30,55,96,182,224,225,232]
  | 7, 277 => [82,96,138,182,209,213]
  | 7, 278 => [30,55,87,96,182,225,232]
  | 7, 279 => [82,96,129,138,182,225,230,232]
  | 7, 280 => [30,64,82,96,182,225,232]
  | 7, 281 => [11,55,96,138,171,225,232]
  | 7, 282 => [66,82,96,138,193,217,225,232]
  | 7, 283 => [45,82,138,145,182,225,232]
  | 7, 284 => [1,45,82,138,181,182,232]
  | 7, 285 => [6,11,45,82,138,225,232]
  | 7, 286 => [82,96,138,165,182,225,232]
  | 7, 287 => [66,82,96,132,138,193,225,232]
  | 7, 288 => [1,82,96,125,138,182]
  | 7, 289 => [11,50,82,96,138,182,225,232]
  | 7, 290 => [30,47,82,96,182,225,232]
  | 7, 291 => [82,96,103,109,182,225,232]
  | 7, 292 => [82,96,138,180,225,232]
  | 7, 293 => [30,45,55,138,182,225,232]
  | 7, 294 => [55,96,138,182,216,225,232]
  | 7, 295 => [11,55,96,137,138,225,232]
  | 7, 296 => [11,30,82,96,225,232]
  | 7, 297 => [11,55,82,96,138,182,225,232]
  | 7, 298 => [45,82,96,130,138,181,225,232]
  | 7, 299 => [30,82,96,182,195,225]
  | 7, 300 => [45,82,138,159,182,225,232]
  | 7, 301 => [82,93,96,138,182,213,225]
  | 7, 302 => [45,82,134,138,182,225,232]
  | 7, 303 => [1,82,96,109,138,232]
  | 7, 304 => [82,96,138,182,226,233]
  | 7, 305 => [38,82,96,129,182,225,232]
  | 7, 306 => [45,82,130,138,217,225,232]
  | 7, 307 => [45,82,138,182,185,225,232]
  | 7, 308 => [45,82,138,182,225,231,232]
  | 7, 309 => [30,78,82,96,182,225,232]
  | 7, 310 => [11,82,96,138,160,225,232]
  | 7, 311 => [1,55,81,96,138,182,232]
  | 7, 312 => [11,30,45,82,182,225,232]
  | 7, 313 => [41,82,138,182,187,225,232]
  | 7, 314 => [30,82,88,96,138,182,225,232]
  | 7, 315 => [82,96,129,130,138,217,225,232]
  | 7, 316 => [11,82,96,153,225,232]
  | 7, 317 => [55,91,138,182,204,225,232]
  | 7, 318 => [1,30,82,96,129,182,232]
  | 7, 319 => [82,96,129,138,182,225,231,232]
  | 7, 320 => [55,96,138,182,213,225]
  | 7, 321 => [45,82,109,138,225,232]
  | 7, 322 => [45,82,96,130,138,182,225,234]
  | 7, 323 => [11,45,73,82,138,225,232]
  | 7, 324 => [30,44,45,82,182,225,232]
  | 7, 325 => [35,82,96,109,129,138,225,232]
  | 7, 326 => [82,96,102,103,129,182,225,232]
  | 7, 327 => [82,96,138,193,225,232]
  | 7, 328 => [10,11,45,82,138,225,232]
  | 7, 329 => [1,30,82,91,96,182,232]
  | 7, 330 => [45,82,96,138,182,215,225,232]
  | 7, 331 => [11,75,82,96,138,225,232]
  | 7, 332 => [50,82,96,130,138,182,225,232]
  | 7, 333 => [30,45,82,129,182,225,232]
  | 7, 334 => [20,66,82,96,182,225,232]
  | 7, 335 => [82,96,125,130,138,182,225]
  | 7, 336 => [0,11,45,82,96,138,225]
  | 7, 337 => [66,82,96,138,149,182,225,232]
  | 7, 338 => [55,82,96,138,139,182,225,232]
  | 7, 339 => [11,82,96,121,138,225,232]
  | 7, 340 => [82,96,125,129,138,182,217,225]
  | 7, 341 => [30,82,96,161,182,225,232]
  | 7, 342 => [55,82,96,130,138,182,225,232]
  | 7, 343 => [30,66,82,96,138,182,226,232]
  | 7, 344 => [11,62,82,96,138,182,225,232]
  | 7, 345 => [11,82,96,103,225,232]
  | 7, 346 => [11,55,96,138,179,225,232]
  | 7, 347 => [30,45,82,91,182,225,232]
  | 7, 348 => [11,30,76,82,96,225,232]
  | 7, 349 => [55,96,138,182,213,217,225]
  | 7, 350 => [11,55,96,138,224,225,232]
  | 7, 351 => [30,32,82,96,138,182,225,232]
  | 7, 352 => [30,55,96,182,198,225,232]
  | 7, 353 => [30,82,96,169,182,225,232]
  | 7, 354 => [82,96,129,138,182,209,232]
  | 7, 355 => [30,45,80,82,182,225,232]
  | 7, 356 => [82,96,138,184,225,232]
  | 7, 357 => [82,96,109,138,177,225,232]
  | 7, 358 => [66,69,82,96,138,225,232]
  | 7, 359 => [59,82,96,182,225,232]
  | 7, 360 => [60,82,96,138,225,232]
  | 7, 361 => [1,45,82,138,182,204,232]
  | 7, 362 => [82,96,109,129,138,217,225,232]
  | 7, 363 => [30,50,82,96,182,225,232]
  | 7, 364 => [11,82,83,96,138,225,232]
  | 7, 365 => [30,82,96,125,182,225]
  | 7, 366 => [82,91,96,138,182,209,232]
  | 7, 367 => [55,96,138,182,188,232]
  | 7, 368 => [4,66,82,96,138,225,232]
  | 7, 369 => [0,11,45,82,138,182,225]
  | 7, 370 => [30,55,66,96,182,225,232]
  | 7, 371 => [30,55,82,96,182,225,232]
  | 7, 372 => [30,82,92,96,182,225,232]
  | 7, 373 => [11,82,96,103,129,182,225,232]
  | 7, 374 => [0,1,82,96,129,138,182]
  | 7, 375 => [11,55,96,138,182,225,232]
  | 7, 376 => [30,55,96,100,182,225,232]
  | 7, 377 => [11,30,82,96,163,225,232]
  | 7, 378 => [0,82,96,138,156,182,225]
  | 7, 379 => [27,55,82,96,138,182,225,232]
  | 7, 380 => [82,96,109,125,138,182,225]
  | 7, 381 => [30,76,82,91,96,225,232]
  | 7, 382 => [82,96,129,138,182,209,217,232]
  | 7, 383 => [30,82,96,109,225,232]
  | 7, 384 => [11,78,82,96,138,225,232]
  | 7, 385 => [82,96,130,138,174,182,225,232]
  | 7, 386 => [45,55,138,182,225,232]
  | 7, 387 => [11,66,82,96,138,182,225,232]
  | 7, 388 => [8,55,82,96,138,182,225,232]
  | 7, 389 => [31,55,82,96,138,182,225,232]
  | 7, 390 => [30,66,82,96,153,182,225,232]
  | 7, 391 => [1,11,82,96,129,138,232]
  | 7, 392 => [62,82,96,130,138,182,225,232]
  | 7, 393 => [1,45,82,138,171,182,232]
  | 7, 394 => [30,55,81,96,182,225,232]
  | 7, 395 => [30,82,96,129,138,182,225,232]
  | 7, 396 => [55,96,130,138,179,225,232]
  | 7, 397 => [82,96,112,136,138,182,225,232]
  | 7, 398 => [45,82,96,138,182,213,225]
  | 7, 399 => [11,44,45,82,138,225,232]
  | 7, 400 => [66,82,96,138,182,222,225,232]
  | 7, 401 => [0,45,82,91,138,182,225]
  | 7, 402 => [1,45,82,137,138,182,232]
  | 7, 403 => [11,66,82,96,138,193,225,232]
  | 7, 404 => [0,30,55,96,138,182,225]
  | 7, 405 => [30,82,96,110,182,225,232]
  | 7, 406 => [11,82,96,138,161,225,232]
  | 7, 407 => [20,82,96,182,225,232]
  | 7, 408 => [11,30,82,95,96,225,232]
  | 7, 409 => [82,96,103,125,182,225]
  | 7, 410 => [66,71,82,96,138,182,225,232]
  | 7, 411 => [0,45,82,130,138,182,225]
  | 7, 412 => [82,96,103,129,130,182,225,232]
  | 7, 413 => [45,55,138,182,217,225,232]
  | 7, 414 => [66,82,96,138,193,222,225,232]
  | 7, 415 => [11,45,82,91,138,225,232]
  | 7, 416 => [30,62,82,96,182,225,232]
  | 7, 417 => [11,55,96,138,198,225,232]
  | 7, 418 => [11,82,96,138,169,225,232]
  | 7, 419 => [0,82,92,96,138,182,225]
  | 7, 420 => [23,82,87,96,182,225,232]
  | 7, 421 => [45,82,96,138,182,213,217,225]
  | 7, 422 => [82,129,130,138,166,182,225,232]
  | 7, 423 => [0,1,30,82,96,182]
  | 7, 424 => [82,96,138,191,225,232]
  | 7, 425 => [66,82,96,138,139,182,225,232]
  | 7, 426 => [0,11,82,96,138,163,225]
  | 7, 427 => [11,82,96,138,178,225,232]
  | 7, 428 => [66,82,96,130,138,182,225,232]
  | 7, 429 => [82,96,153,182,193,225,232]
  | 7, 430 => [30,45,55,96,182,225,232]
  | 7, 431 => [11,50,82,96,138,225,232]
  | 7, 432 => [69,82,96,138,225,232]
  | 7, 433 => [82,96,103,109,225,232]
  | 7, 434 => [30,82,85,96,182,225,232]
  | 7, 435 => [11,82,96,125,138,225]
  | 7, 436 => [28,30,55,96,182,225,232]
  | 7, 437 => [82,88,96,138,182,217,225,232]
  | 7, 438 => [55,82,96,138,182,183,225,232]
  | 7, 439 => [82,96,102,109,129,138,225,232]
  | 7, 440 => [11,55,82,96,138,225,232]
  | 7, 441 => [11,82,92,96,138,225,232]
  | 7, 442 => [0,30,45,82,182,225]
  | 7, 443 => [4,82,96,138,225,232]
  | 7, 444 => [1,11,30,82,96,232]
  | 7, 445 => [82,96,138,153,182,226,232]
  | 7, 446 => [66,82,96,130,138,193,225,232]
  | 7, 447 => [2,82,96,129,138,182,225,232]
  | 7, 448 => [45,82,119,138,182,232]
  | 7, 449 => [82,96,116,138,182,225,232]
  | 7, 450 => [82,96,129,138,182,212,225,232]
  | 7, 451 => [7,82,96,138,225,232]
  | 7, 452 => [82,96,138,157,182,225,232]
  | 7, 453 => [1,40,45,82,138,182,232]
  | 7, 454 => [35,82,96,138,225,232]
  | 7, 455 => [11,82,96,125,129,138,182,225]
  | 7, 456 => [82,96,130,138,150,182,225,232]
  | 7, 457 => [1,82,96,112,138,182,232]
  | 7, 458 => [30,66,82,96,182,225,232]
  | 7, 459 => [0,82,96,138,182,209]
  | 7, 460 => [11,55,81,96,138,225,232]
  | 7, 461 => [11,30,82,96,129,225,232]
  | 7, 462 => [30,45,82,171,182,225,232]
  | 7, 463 => [82,96,138,156,182,225,234]
  | 7, 464 => [11,30,82,96,98,225,232]
  | 7, 465 => [66,82,96,138,182,217,226,232]
  | 7, 466 => [27,66,82,96,138,182,225,232]
  | 7, 467 => [82,96,117,138,182,217,225,232]
  | 7, 468 => [32,82,96,138,182,217,225,232]
  | 7, 469 => [30,45,82,137,182,225,232]
  | 7, 470 => [30,66,82,96,193,225,232]
  | 7, 471 => [8,66,82,96,138,182,225,232]
  | 7, 472 => [31,66,82,96,138,182,225,232]
  | 7, 473 => [1,82,96,138,193,232]
  | 7, 474 => [7,82,96,129,138,182,225,232]
  | 7, 475 => [45,82,138,142,182,225,232]
  | 7, 476 => [25,82,96,129,138,182,225,232]
  | 7, 477 => [11,82,96,109,129,138,225,232]
  | 7, 478 => [11,82,96,110,138,225,232]
  | 7, 479 => [30,51,55,96,182,225,232]
  | 7, 480 => [82,96,116,138,182,217,225,232]
  | 7, 481 => [30,55,96,148,182,225,232]
  | 7, 482 => [35,82,96,129,138,182,225,232]
  | 7, 483 => [82,96,138,158,182,225,232]
  | 7, 484 => [55,96,138,182,199,225,232]
  | 7, 485 => [11,62,82,96,138,225,232]
  | 7, 486 => [55,96,138,182,211,225,232]
  | 7, 487 => [45,82,138,182,197,225,232]
  | 7, 488 => [0,1,11,82,96,138]
  | 7, 489 => [45,82,130,138,182,225,234]
  | 7, 490 => [11,55,57,96,138,225,232]
  | 7, 491 => [55,96,138,164,182,225,232]
  | 7, 492 => [11,45,55,96,138,225,232]
  | 7, 493 => [82,96,103,109,138,182,225,232]
  | 7, 494 => [66,82,96,153,182,217,225,232]
  | 7, 495 => [82,96,129,138,182,217,225,232]
  | 7, 496 => [55,96,138,168,182,225,232]
  | 7, 497 => [11,82,96,103,129,225,232]
  | 7, 498 => [53,82,96,138,182,217,225,232]
  | 7, 499 => [78,82,93,96,138,182,225,232]
  | 7, 500 => [30,77,82,96,182,225,232]
  | 7, 501 => [82,96,129,138,182,207,225,232]
  | 7, 502 => [82,96,109,129,138,177,225,232]
  | 7, 503 => [82,96,109,129,130,138,225,232]
  | 7, 504 => [55,96,138,182,195,225]
  | 7, 505 => [38,82,96,129,138,182,225,232]
  | 7, 506 => [66,82,96,138,182,183,225,232]
  | 7, 507 => [11,66,82,96,138,225,232]
  | 7, 508 => [11,45,82,138,171,225,232]
  | 7, 509 => [30,55,73,96,182,225,232]
  | 7, 510 => [11,45,55,138,182,225,232]
  | 7, 511 => [11,82,96,138,153,225,232]
  | 7, 512 => [11,24,82,96,138,225,232]
  | 7, 513 => [82,96,151,182,225,232]
  | 7, 514 => [11,45,82,137,138,225,232]
  | 7, 515 => [30,41,45,82,182,225,232]
  | 7, 516 => [30,82,96,109,129,225,232]
  | 7, 517 => [11,51,55,96,138,225,232]
  | 7, 518 => [20,66,82,96,138,182,225,232]
  | 7, 519 => [30,82,96,193,225,232]
  | 7, 520 => [11,73,82,96,163,225,232]
  | 7, 521 => [11,82,88,96,138,182,225,232]
  | 7, 522 => [82,96,153,182,225,232]
  | 7, 523 => [55,96,138,182,189,225,232]
  | 7, 524 => [45,82,138,167,182,225,232]
  | 7, 525 => [1,55,96,138,181,182,232]
  | 7, 526 => [66,82,96,138,182,225,230,232]
  | 7, 527 => [45,82,138,182,213,225]
  | 7, 528 => [82,96,153,193,225,232]
  | 7, 529 => [45,55,130,138,182,225,232]
  | 7, 530 => [30,50,82,96,138,182,225,232]
  | 7, 531 => [66,82,96,149,153,182,225,232]
  | 7, 532 => [82,96,103,182,225,232]
  | 7, 533 => [82,96,102,129,138,182,225,232]
  | 7, 534 => [11,32,82,96,138,182,225,232]
  | 7, 535 => [82,96,141,182,225,232]
  | 7, 536 => [30,82,96,109,138,225,232]
  | 7, 537 => [66,82,96,130,138,217,225,232]
  | 7, 538 => [66,82,96,138,182,225,231,232]
  | 7, 539 => [30,45,55,182,225,232]
  | 7, 540 => [82,96,116,129,138,182,225,232]
  | 7, 541 => [7,82,96,129,138,225,232]
  | 7, 542 => [35,82,96,129,138,225,232]
  | 7, 543 => [25,82,96,182,225,232]
  | 6, 0 => [129,138,156,166,182,225,232]
  | 6, 1 => [82,96,138,150,182,225,234]
  | 6, 2 => [82,96,102,109,125,138,225]
  | 6, 3 => [82,96,128,130,138,182,225]
  | 6, 4 => [11,45,82,138,209,232]
  | 6, 5 => [11,82,96,153,225,233]
  | 6, 6 => [55,82,96,138,182,209,213]
  | 6, 7 => [82,96,123,138,182,225,232]
  | 6, 8 => [20,82,96,138,193,225,232]
  | 6, 9 => [38,82,96,119,182,232]
  | 6, 10 => [30,69,82,96,225,232]
  | 6, 11 => [11,30,82,96,125,225]
  | 6, 12 => [66,82,96,138,193,209,232]
  | 6, 13 => [55,96,130,138,213,225]
  | 6, 14 => [30,55,86,96,182,225]
  | 6, 15 => [55,82,96,138,180,225,232]
  | 6, 16 => [11,55,96,138,188,232]
  | 6, 17 => [0,1,11,45,82,138]
  | 6, 18 => [0,30,82,96,109,225]
  | 6, 19 => [30,82,96,153,182,226,232]
  | 6, 20 => [20,82,96,153,182,225,233]
  | 6, 21 => [82,96,113,116,138,182,232]
  | 6, 22 => [82,96,138,150,182,225,235]
  | 6, 23 => [35,82,96,109,119,138,232]
  | 6, 24 => [82,96,102,103,119,182,232]
  | 6, 25 => [66,82,96,130,138,213,225]
  | 6, 26 => [82,96,130,138,173,182,225]
  | 6, 27 => [11,82,96,109,125,138,225]
  | 6, 28 => [34,82,96,138,182,225,232]
  | 6, 29 => [30,45,82,119,182,232]
  | 6, 30 => [82,96,149,153,193,225,232]
  | 6, 31 => [35,82,96,125,138,182,225]
  | 6, 32 => [69,82,96,153,225,232]
  | 6, 33 => [11,45,55,138,225,232]
  | 6, 34 => [30,35,82,96,225,232]
  | 6, 35 => [4,82,96,153,225,232]
  | 6, 36 => [66,82,96,138,182,219,232]
  | 6, 37 => [82,96,129,130,138,209,232]
  | 6, 38 => [7,82,96,109,138,225,232]
  | 6, 39 => [66,78,93,138,182,225,232]
  | 6, 40 => [37,82,96,138,182,225,232]
  | 6, 41 => [55,96,138,182,229,234]
  | 6, 42 => [82,96,109,119,138,217,232]
  | 6, 43 => [11,20,82,96,225,232]
  | 6, 44 => [21,82,96,138,182,225,232]
  | 6, 45 => [11,82,96,103,125,225]
  | 6, 46 => [66,82,93,138,182,209,232]
  | 6, 47 => [96,129,138,156,182,225,234]
  | 6, 48 => [11,82,96,103,119,182,232]
  | 6, 49 => [66,82,96,153,182,220,225]
  | 6, 50 => [66,82,96,138,182,229,234]
  | 6, 51 => [82,96,125,129,138,182,209]
  | 6, 52 => [82,96,112,138,182,209,232]
  | 6, 53 => [55,71,96,182,225,232]
  | 6, 54 => [82,96,109,125,138,177,225]
  | 6, 55 => [82,96,109,125,130,138,225]
  | 6, 56 => [30,45,82,193,225,232]
  | 6, 57 => [67,82,96,138,182,225,232]
  | 6, 58 => [0,1,11,30,82,96]
  | 6, 59 => [1,45,82,138,182,213]
  | 6, 60 => [38,82,96,125,138,182,225]
  | 6, 61 => [55,96,138,182,209,213]
  | 6, 62 => [74,82,96,138,182,229,232]
  | 6, 63 => [82,96,103,116,182,225,232]
  | 6, 64 => [11,82,96,153,193,225,232]
  | 6, 65 => [82,96,124,138,182,225,232]
  | 6, 66 => [35,82,96,103,225,232]
  | 6, 67 => [82,96,109,129,138,209,232]
  | 6, 68 => [45,82,96,130,138,213,225]
  | 6, 69 => [71,82,96,153,182,225,232]
  | 6, 70 => [0,11,30,45,82,225]
  | 6, 71 => [82,96,109,138,207,225,232]
  | 6, 72 => [55,96,138,180,225,232]
  | 6, 73 => [66,82,96,138,182,209,213]
  | 6, 74 => [82,96,153,193,222,225,232]
  | 6, 75 => [20,82,96,182,225,233]
  | 6, 76 => [11,30,55,96,225,232]
  | 6, 77 => [38,82,96,109,138,225,232]
  | 6, 78 => [11,45,82,119,138,232]
  | 6, 79 => [56,82,96,138,182,209,232]
  | 6, 80 => [30,82,96,109,125,225]
  | 6, 81 => [82,96,103,129,182,205,232]
  | 6, 82 => [30,55,96,182,195,225]
  | 6, 83 => [82,96,109,129,138,176,225]
  | 6, 84 => [66,82,96,138,180,225,232]
  | 6, 85 => [30,45,82,182,186,225]
  | 6, 86 => [65,82,96,138,182,213,225]
  | 6, 87 => [82,96,103,119,130,182,232]
  | 6, 88 => [36,82,96,138,182,225,232]
  | 6, 89 => [1,30,45,55,182,232]
  | 6, 90 => [11,55,96,153,225,232]
  | 6, 91 => [50,82,96,138,182,213,225]
  | 6, 92 => [82,96,130,153,193,225,232]
  | 6, 93 => [82,96,138,150,179,225,232]
  | 6, 94 => [45,82,96,138,182,229,234]
  | 6, 95 => [82,96,103,177,182,225,232]
  | 6, 96 => [82,96,102,125,138,182,225]
  | 6, 97 => [30,55,96,99,182,232]
  | 6, 98 => [61,82,96,138,182,225,232]
  | 6, 99 => [25,45,82,182,225,232]
  | 6, 100 => [82,96,153,182,217,226,232]
  | 6, 101 => [11,55,96,103,225,232]
  | 6, 102 => [45,55,138,182,209,232]
  | 6, 103 => [82,96,116,130,138,225,232]
  | 6, 104 => [82,96,109,138,213,225]
  | 6, 105 => [30,45,82,182,213,225]
  | 6, 106 => [18,82,96,138,182,225,232]
  | 6, 107 => [82,96,138,150,182,225,232]
  | 6, 108 => [66,82,96,138,182,210,232]
  | 6, 109 => [39,82,96,138,182,213,225]
  | 6, 110 => [0,1,45,55,138,182]
  | 6, 111 => [82,88,96,138,182,209,232]
  | 6, 112 => [26,82,96,138,182,225,232]
  | 6, 113 => [82,96,116,125,138,182,225]
  | 6, 114 => [82,96,138,150,193,225,232]
  | 6, 115 => [11,55,96,138,195,225]
  | 6, 116 => [35,82,96,125,138,225]
  | 6, 117 => [62,82,96,138,182,213,225]
  | 6, 118 => [1,11,45,55,138,232]
  | 6, 119 => [30,55,96,109,225,232]
  | 6, 120 => [20,82,96,138,182,226,232]
  | 6, 121 => [82,96,109,116,138,225,232]
  | 6, 122 => [82,96,109,138,175,232]
  | 6, 123 => [38,45,82,182,225,232]
  | 6, 124 => [16,82,96,138,182,225,232]
  | 6, 125 => [69,82,96,138,193,225,232]
  | 6, 126 => [82,96,117,138,182,209,232]
  | 6, 127 => [15,82,96,138,182,225,232]
  | 6, 128 => [32,82,96,138,182,209,232]
  | 6, 129 => [82,96,103,129,182,213,225]
  | 6, 130 => [11,82,96,153,225,232]
  | 6, 131 => [82,96,101,138,182,209,232]
  | 6, 132 => [30,82,96,103,125,182,225]
  | 6, 133 => [20,55,96,182,225,232]
  | 6, 134 => [82,96,116,138,182,209,232]
  | 6, 135 => [82,96,149,153,182,226,232]
  | 6, 136 => [11,45,82,138,213,225]
  | 6, 137 => [0,1,30,55,96,182]
  | 6, 138 => [30,82,96,103,109,225,232]
  | 6, 139 => [66,82,96,138,193,218,232]
  | 6, 140 => [55,69,96,138,225,232]
  | 6, 141 => [66,82,96,153,182,209,232]
  | 6, 142 => [82,96,115,138,182,225,232]
  | 6, 143 => [4,55,96,138,225,232]
  | 6, 144 => [19,82,96,138,182,225,234]
  | 6, 145 => [53,82,96,138,182,209,232]
  | 6, 146 => [20,82,96,153,193,225,232]
  | 6, 147 => [11,82,96,141,225,232]
  | 6, 148 => [7,55,96,138,225,232]
  | 6, 149 => [82,96,118,138,182,209,232]
  | 6, 150 => [35,55,96,138,225,232]
  | 6, 151 => [11,30,45,55,225,232]
  | 6, 152 => [11,82,96,153,182,226,232]
  | 6, 153 => [45,82,130,138,213,225]
  | 6, 154 => [30,45,48,82,182,225]
  | 6, 155 => [42,82,96,138,182,209,232]
  | 6, 156 => [31,82,96,125,138,182,225]
  | 6, 157 => [30,82,96,109,225,232]
  | 6, 158 => [11,25,82,96,225,232]
  | 6, 159 => [82,96,153,182,222,226,232]
  | 6, 160 => [82,96,110,138,216,225,232]
  | 6, 161 => [66,82,93,138,182,213,225]
  | 6, 162 => [82,96,112,138,182,213,225]
  | 6, 163 => [82,96,130,153,182,226,232]
  | 6, 164 => [30,55,96,119,182,232]
  | 6, 165 => [82,96,129,138,182,229,234]
  | 6, 166 => [82,96,138,140,182,225,232]
  | 6, 167 => [20,82,96,193,225,232]
  | 6, 168 => [30,82,96,109,125,138,225]
  | 6, 169 => [82,96,138,149,193,225,232]
  | 6, 170 => [13,82,96,138,182,225,232]
  | 6, 171 => [82,96,138,143,182,225,234]
  | 6, 172 => [35,82,96,103,109,225,232]
  | 6, 173 => [66,82,96,138,182,209,233]
  | 6, 174 => [56,82,96,138,182,213,225]
  | 6, 175 => [82,96,138,150,217,225,232]
  | 6, 176 => [82,96,103,125,182,217,225]
  | 6, 177 => [82,96,129,138,182,209,213]
  | 6, 178 => [82,96,103,125,182,207,225]
  | 6, 179 => [82,96,116,138,182,225,232]
  | 6, 180 => [38,82,96,103,125,182,225]
  | 6, 181 => [82,96,129,138,180,225,232]
  | 6, 182 => [82,96,103,109,217,225,232]
  | 6, 183 => [1,11,82,96,153,232]
  | 6, 184 => [30,45,82,182,195,225]
  | 6, 185 => [82,96,138,150,182,226,232]
  | 6, 186 => [1,55,96,138,182,213]
  | 6, 187 => [82,96,103,109,207,225,232]
  | 6, 188 => [25,82,96,109,225,232]
  | 6, 189 => [38,82,96,103,109,225,232]
  | 6, 190 => [33,82,96,138,182,225,232]
  | 6, 191 => [0,11,30,55,96,225]
  | 6, 192 => [30,82,96,153,193,225,232]
  | 6, 193 => [11,55,96,119,138,232]
  | 6, 194 => [22,82,96,138,182,225,232]
  | 6, 195 => [45,82,96,130,138,209,232]
  | 6, 196 => [82,96,150,153,182,225,232]
  | 6, 197 => [82,96,114,138,182,225,232]
  | 6, 198 => [38,82,96,109,225,232]
  | 6, 199 => [82,96,150,153,193,225,232]
  | 6, 200 => [11,45,82,138,195,225]
  | 6, 201 => [30,55,96,182,213,225]
  | 6, 202 => [82,96,102,103,109,225,232]
  | 6, 203 => [4,82,96,153,182,225,232]
  | 6, 204 => [4,82,96,153,193,225,232]
  | 6, 205 => [82,96,103,109,116,225,232]
  | 6, 206 => [30,60,82,96,225,232]
  | 6, 207 => [25,82,96,103,182,225,232]
  | 6, 208 => [11,82,96,103,109,225,232]
  | 6, 209 => [35,82,96,103,182,225,232]
  | 6, 210 => [82,96,132,153,182,225,232]
  | 6, 211 => [82,96,153,193,217,225,232]
  | 6, 212 => [30,45,55,182,225,232]
  | 6, 213 => [82,96,132,153,193,225,232]
  | 6, 214 => [82,96,103,109,177,225,232]
  | 6, 215 => [82,96,103,109,130,225,232]
  | 10, 0 => [82,96,138,182,225,232]
  | 5, 0 => [82,96,103,119,182,206]
  | 5, 1 => [82,96,103,109,113,232]
  | 5, 2 => [82,96,103,119,182,213]
  | 5, 3 => [82,96,153,193,218,232]
  | 5, 4 => [82,96,109,125,138,175]
  | 5, 5 => [82,96,153,193,213,225]
  | 5, 6 => [82,96,153,182,214,225]
  | 5, 7 => [82,96,138,192,225,232]
  | 5, 8 => [82,96,153,182,209,233]
  | 5, 9 => [82,96,109,119,138,213]
  | 5, 10 => [82,96,138,150,209,232]
  | 5, 11 => [82,96,103,109,209,232]
  | 5, 12 => [96,128,138,156,182,225]
  | 5, 13 => [82,96,103,109,176,225]
  | 5, 14 => [82,96,103,109,205,232]
  | 5, 15 => [82,96,153,182,218,233]
  | 5, 16 => [82,96,153,182,219,232]
  | 5, 17 => [82,96,138,182,221,226]
  | 5, 18 => [82,96,122,138,182,234]
  | _, _ => []
def SS (s i : Nat) := (ids s i).map (fun j => (wireEntry wtab 236 j).1)
def SD (s i : Nat) := (ids s i).map (wireEntry wtab 236)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireOK : span (wireAudit wtab as₁ as₂) 236 0 = true := by decide +kernel
theorem SD_eq (s i : Nat) : SD s i = (SS s i).map (fun w => (w, projBit as₁ w, projBit as₂ w)) := mapEntryOk wireOK _
def CN : Nat → Nat
  | 5 => 145
  | 6 => 1814
  | 7 => 5887
  | 8 => 510
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => (fromLimbs [115863627645020762, 291297317868283609, 359782280809702672, 428580909520177445, 591700357263915572, 832957818596663761, 1118490684781533237, 1206032400452114272, 1386497997010160160, 1476302881285507525, 1522125170121249256, 1654732238148287613, 1721489533344476486, 1931868297241894339, 1997668239917079228, 2233994632098947920, 2322166183277914489, 2353508269045446651, 2416375328859434028, 2606008064992879633, 2617807615770717890, 2989798164988459588, 3015431534888526142, 3102128967353264334, 3241126328264195516, 3419613048716342476, 3686333550130724867, 3988177417900900775, 4066992558877371261, 4145676956761603915, 4320338798367985545, 4472154630926367389])
  | 5, 1 => (fromLimbs [4533535434512329907, 4730126859435133423, 4790605170145901545, 5317275685271396228, 5637891558002292683, 5687278652524512958, 5860341121323635384, 6017084836170683740, 6124611760512188254, 6309680303611457349, 6784015048703213132, 6967137529292563756, 7606666397450798195, 7952374280965328065, 8264939727198147824, 8846948413407549440, 9052936307735030807, 9390480386001366293, 9430312067397851662, 9774086734527349899, 10040460919784553169, 10700372994113993235, 10960129897595566433, 11003957071064490922, 11343220914410520468, 11518942766869041417, 11543493551566453169, 11913595010967599656, 12122001178001503461, 12565845452074059921, 12991642956528195546, 13754770898965156664])
  | 5, 2 => (fromLimbs [13977756663274862318, 14839499455644064358, 15007248569067598876, 15796651248773178625, 16142963266713603742, 16222987844728424509, 16626538608212348265, 17486168401329867546, 4076268778])
  | 6, 0 => (fromLimbs [7048243197214981, 28385778164808146, 31131267293190830, 43198665108544998, 53307076800109148, 64981394912677117, 76112623002805268, 81069539249375919, 93135897683711936, 102964419241727986, 118812681060744655, 125797955746552003, 154516701250089902, 172512932053933721, 175016674652150939, 204291326366222358, 223808250468613611, 227101820372109682, 233732648583584750, 240715097177178358, 251539909413313181, 275339916635810137, 276900978338697666, 281357079923491400, 311826101908745790, 318898495712810068, 333237248328184734, 346597465659670657, 354669818040464172, 374594252935469305, 383947364563247189, 402770818949427239])
  | 6, 1 => (fromLimbs [419737584748514512, 434601027747693120, 438176016793151687, 440701470448894941, 466913883491634128, 479029556742993842, 483319327130362073, 492496327917681338, 496541710371255358, 504657162747786531, 529659271187183736, 531816581724489762, 533384309212790200, 540291320999687706, 546504330497783248, 574241560014877410, 575801543676749533, 585806923397654883, 599815822523473469, 606338499164234943, 646471309239939520, 655366268120345553, 665888980945434789, 670726501398491649, 677580835412417918, 721646602871124910, 731967649811175847, 739326852937244045, 747296070267326568, 770656294314831970, 800310548121002585, 818930730301047839])
  | 6, 2 => (fromLimbs [843600846361334963, 845984634817116089, 873063428665376194, 880989941136266094, 882970389213216505, 893382777215058460, 909790643210773695, 912153351966267799, 914688696931361095, 919927745284697002, 936989459920733341, 947568956512121517, 950958025012102821, 954763580785931413, 965870675451539762, 970330754178552950, 973842083217403877, 979219816064728923, 993295252823958973, 1003849245899100280, 1012048170966135729, 1021577668309273369, 1026509398869964550, 1039204368716955853, 1057093388543549044, 1064296104535701938, 1098885129741800852, 1111050014723241039, 1115564270167134098, 1145102714478577051, 1171826842814722789, 1192885454019280546])
  | 6, 3 => (fromLimbs [1199807841789552509, 1212859500079941055, 1224510457865633398, 1235592972435852302, 1249842913720286375, 1251818998108777357, 1253622484941675416, 1257853551714949971, 1262085443122546409, 1279320459689154820, 1290115804155557888, 1294512424739634718, 1311944146513903957, 1327466609296259399, 1348930283159798991, 1386497997032470782, 1396165246866874185, 1417277493622250533, 1430343394024843514, 1450035784723255208, 1465491585316906778, 1480490714926054481, 1489459439867293026, 1497092795050313955, 1504586628219857748, 1522098781847629887, 1534607010810085251, 1551931027688825941, 1562768381233026726, 1586091960621729642, 1595411824907921772, 1608928735531877222])
  | 6, 4 => (fromLimbs [1614322166484495446, 1619986244802453886, 1626945075371073076, 1630653813991593180, 1640047959736236157, 1646356042630515439, 1651994041906624691, 1653378361406071885, 1663874844867801964, 1670692182033950765, 1712010373012620481, 1724215785315973586, 1749272053296593661, 1753490707614364116, 1782326688550209571, 1824607682354988549, 1831037325709200195, 1834550046317773603, 1838610753213689691, 1854346340860776779, 1862759692171037275, 1868906378783502018, 1870559275474034115, 1874863025978978879, 1882589169634254282, 1907796388534317956, 1918945045601469012, 1931006013851050405, 1937713322545276779, 1956583016547832885, 1976433724037886790, 1991134684131027041])
  | 6, 5 => (fromLimbs [2020415679509485072, 2027720349437294520, 2045123990715215084, 2057417359646397117, 2073182831677309057, 2105462435785956334, 2112786729419868316, 2126082277428832998, 2136592380233155984, 2142004588783957639, 2152890067432399098, 2165983073375522193, 2170474917677501682, 2204247280618405199, 2204963908800168516, 2208552053328786794, 2228192865762755409, 2232233326183804519, 2236548505596297017, 2239514768925425923, 2255536139403250562, 2269384604323876371, 2282888853381945752, 2304083761076579246, 2328689508464852439, 2332431301154979050, 2350822011817448252, 2369208612197539541, 2374101842669394674, 2380036529696453620, 2390238438531419131, 2391726013339677916])
  | 6, 6 => (fromLimbs [2400502353807658049, 2402735723918727525, 2413333551428636216, 2416375328873229542, 2421342557335914826, 2428515096888224634, 2437077440610883525, 2452313974536146144, 2461744051979301494, 2470795330483642507, 2514932377222661492, 2521411455655476432, 2548641110230467558, 2556317604065259241, 2562206828864064840, 2569651192600379001, 2574629154187079304, 2580940720298624363, 2589707023430637653, 2601829396827356918, 2635853792744021397, 2659527008238316642, 2674626601427714241, 2688539250341075111, 2694425137949364892, 2713510761433530517, 2744590398926541340, 2761917465232642757, 2774290492923129060, 2785174988025919319, 2790939654477973801, 2796652948824905107])
  | 6, 7 => (fromLimbs [2817406926587783801, 2878640296813268224, 2898128096746840188, 2908172182712866808, 2916891438772130117, 2928496612208787485, 2933913137199849431, 2974150641395629561, 2989352884304895917, 3005828855597776515, 3012731791464735632, 3025453918389582253, 3031715491082979514, 3042092802087090756, 3061201790193395378, 3071440305037306607, 3082110116199551262, 3086962991159106153, 3093976118703172515, 3098558019881146216, 3108710558066342364, 3149903391842223705, 3157421195226758348, 3158724911075291383, 3176764791627817449, 3189387494355701269, 3197086102977772650, 3215108984051541343, 3227473172695696397, 3233053048181463954, 3236742459448830195, 3249068001978065233])
  | 6, 8 => (fromLimbs [3258253103075559222, 3266619673600217322, 3272206953608651355, 3278247335485461905, 3290203184408159204, 3298560791337977099, 3310838492227838980, 3319171012250719920, 3347723254762644302, 3348890901752015405, 3368538641967619494, 3378125301031663591, 3388888424655479969, 3399472770261578474, 3403311517544090788, 3406294599965103124, 3415505483750711565, 3419499369545232733, 3424805591187117948, 3441932400349654868, 3454274779149455715, 3460071035087523625, 3474701158284038337, 3482172528775998154, 3487856853568242645, 3500036753756251860, 3523488477787642069, 3536704457235520317, 3543134534379696916, 3551601589958579205, 3580561064083495317, 3598482966185962067])
  | 6, 9 => (fromLimbs [3616985590811148455, 3620510689517665528, 3645691043394613968, 3668057708364658262, 3674767735775080906, 3688399197471659710, 3705846132020961821, 3727272796153555296, 3763705788252374546, 3771382831847142211, 3778288890153097868, 3780449756920386512, 3800355165109632791, 3822201722423979802, 3848137062836712546, 3872463766194799030, 3908574584212156431, 3913401466031389758, 3926499467018223397, 3941042578474267403, 3960807412381043121, 3979635410845923792, 3990912946996672713, 3998462133706991412, 4007577020677484052, 4025334154943861358, 4028738784112805457, 4042526286265032702, 4059389959960568754, 4070289981369353422, 4094935384186567396, 4112970334122258012])
  | 6, 10 => (fromLimbs [4128140785678332522, 4132671357703300889, 4152530878462193920, 4154237896035098376, 4157262076998083300, 4164320735490862806, 4171354332851151489, 4175830814055428218, 4196996855275849049, 4210820486693079204, 4213168309093513161, 4218604225863082847, 4235819648788640229, 4296240140618633689, 4298257993568527117, 4305968550788046794, 4308902017747035350, 4320583963721637183, 4326760646386213681, 4343555759517029755, 4356637770344508123, 4368826123029094819, 4377806113666801033, 4385338013133445386, 4393322451827357950, 4397849592171854565, 4403930235072175589, 4405831853318069119, 4419570388546960454, 4442812672791993582, 4501928924792618555, 4523699787602546840])
  | 6, 11 => (fromLimbs [4582368920620176859, 4597847136652468627, 4619482433112905299, 4625588553762976514, 4632415674864688438, 4670689485651238852, 4687222077504741277, 4708708093786862723, 4723807261773861245, 4733912031333231760, 4754321153287781965, 4765761159460239772, 4776213606624333790, 4786444673992331344, 4811144249233191818, 4832591434718580530, 4856950234370190322, 4876978843694712913, 4886352966304192903, 4902980988027851189, 4920904629588712354, 4938460832401967948, 4944573631721855042, 4957346091370094302, 4981213246114105011, 4987202908722393360, 4988865593642327786, 5005824207588119357, 5018230422490491716, 5020516457489438018, 5023851387926071351, 5049208028735845028])
  | 6, 12 => (fromLimbs [5058972555282831986, 5066542254755692664, 5089940609522369634, 5127804461392742451, 5140653616271842856, 5148341040798906744, 5158327827607324331, 5170294448310277013, 5175388627416742511, 5180664891661741525, 5184631753522841454, 5222620365599071752, 5244338125434437789, 5253391933680005528, 5256472327175151829, 5261212545141368936, 5275175483822499258, 5278245393303773234, 5288864197433607830, 5305718929007886987, 5323715159807174121, 5339860010597663821, 5353891252145511581, 5367685656310376055, 5392669824676119295, 5395528589268940469, 5419735394318237810, 5446956342996885703, 5463759754009475010, 5475843738986473935, 5481596379530672083, 5502077493728169765])
  | 6, 13 => (fromLimbs [5522502111921408273, 5538607281508737956, 5543096003372638380, 5550889998922298653, 5553591438862282088, 5616445807048072869, 5631097679968507514, 5631583402116680911, 5637654772182642486, 5653917992268020257, 5702410419314136260, 5705963813269871385, 5712395685710608839, 5730099884503756759, 5733164120334123274, 5739233587729507409, 5743921527354463739, 5759469102810640421, 5761917758156949074, 5782738698754056288, 5809516677390580761, 5817033703384051756, 5829045696119785042, 5841888533101000236, 5844119502325989376, 5862115733127356237, 5875538940448237113, 5888341022485352950, 5895166326816834672, 5908991474357459646, 5936919744020853616, 5940197461198830008])
  | 6, 14 => (fromLimbs [5951084284172544546, 5954915974822672658, 5971263402039316115, 6000131895871464560, 6021541444560359102, 6055226194463779916, 6069562511839162616, 6091840893752039344, 6099263297323874712, 6106554562657325410, 6135415136572585407, 6149601112907592570, 6160627930341762545, 6172013738322215686, 6213520332346779638, 6221489674230070886, 6236661775054400604, 6246605650845237283, 6285819260612588983, 6293765156271076484, 6308195778238673256, 6318954430799522994, 6324027564566314629, 6338928824752839019, 6355513385704475716, 6385521355841701652, 6403404598938322310, 6418402233897253890, 6425538407961251222, 6431647427710487314, 6485895845370476950, 6491193734784308913])
  | 6, 15 => (fromLimbs [6510743231918930667, 6528963359365821641, 6547967640466279091, 6552467834187337946, 6561107156609151580, 6565177441283170336, 6572278826110417540, 6610384033665468210, 6633430497470860103, 6642189653776797563, 6655615120251658998, 6661477969655988077, 6679770845255652153, 6681146596298989174, 6702405095277433868, 6708230625713667046, 6715183975903929982, 6722254741910964830, 6741784963232517988, 6782784549251265382, 6788608005214779635, 6825195032026122980, 6837043068682239100, 6875990562272171834, 6896518976945253057, 6906583129000558601, 6971511146051799228, 6975301441816658359, 7031849105794720944, 7036860061328740358, 7042659422525563893, 7070417439683664619])
  | 6, 16 => (fromLimbs [7075023568771734744, 7093080246941146708, 7105889703438035318, 7138229256697402300, 7141472390803008639, 7150801669656560217, 7179808014761137751, 7200751357633951950, 7214288918461744670, 7242786297062148224, 7262656602484936678, 7287355327318566828, 7291388237189981913, 7314416275578725411, 7346067388538741836, 7349309105300551838, 7351836212518472880, 7370803088747380826, 7374887211806566673, 7414274557291080629, 7426504803091609931, 7461426885824053509, 7472533980498484932, 7485341229379146534, 7493052267637412256, 7506300566709099549, 7520161602998337316, 7540895750899388678, 7548300704016145923, 7563372027729619889, 7583420213513995331, 7598065708401546389])
  | 6, 17 => (fromLimbs [7606666397594355540, 7617760122028653495, 7660167744349422981, 7683193317434542001, 7689374015897780517, 7710580850716892635, 7713574966910038064, 7727423354518940478, 7753312704418781047, 7782346825077656642, 7806375208604562372, 7851010488734812218, 7859129368495882534, 7883023177807133543, 7887263818063142655, 7918525287289763701, 7922821409932657986, 7926225652552654274, 7936891516639273742, 7946403988732617352, 7956109322039340388, 8014535797985652686, 8028161577450524592, 8056625283504208697, 8086063302885856068, 8098104338195961244, 8127553168011991264, 8138374265107202544, 8159857871915365109, 8165046664856524895, 8175286317863735458, 8184518513277452619])
  | 6, 18 => (fromLimbs [8206051104185177328, 8236630004323037297, 8264293476370254313, 8277721597134422846, 8302358616172760752, 8314553772090289501, 8330936873305590183, 8336429131455676782, 8337205695903543810, 8344971022545297088, 8355362043084338949, 8370521838830668048, 8408695606949880561, 8421461873254301315, 8447542185990087441, 8457445289656578779, 8507646486623937110, 8518007884776351103, 8547785966788693357, 8563555467502166252, 8578821765550211776, 8619823911365290394, 8641802315588424066, 8676420087007676762, 8707770092688197170, 8729205578687903895, 8754474091066094904, 8764019651589010515, 8786813936386408982, 8802543901924804576, 8825279667794832202, 8850855347645563390])
  | 6, 19 => (fromLimbs [8896387975284128786, 8906095017996549650, 8911613041656043091, 8913475193447531458, 8941019054944099729, 8943331254885384147, 8982323111193985568, 8988393184181859087, 8993119653958544407, 9014228078189931964, 9023432236060671710, 9043488066890682904, 9047131595022226159, 9052936307748242337, 9070932538549306261, 9089757676563749461, 9120531357763778133, 9169314751666656561, 9171896409270852217, 9215587123012858169, 9233730787157092069, 9244993007454116499, 9295002176427562288, 9312569232627803180, 9357363186026904415, 9363298414226271213, 9381738933622988900, 9399681193868284459, 9428213035280760992, 9440305502823584199, 9457324766003201096, 9492477540023521973])
  | 6, 20 => (fromLimbs [9500804661277592576, 9541046567811704342, 9563987714729766061, 9567457283802250257, 9580321024388184764, 9617416493720387929, 9664252987535950626, 9686351470458870679, 9725305866060222383, 9733473416396484866, 9764799872774008626, 9777618928519401965, 9783970540908021424, 9801938231651312010, 9809263006320070968, 9864246997258075670, 9878975775862972050, 9885296971292588213, 9893757120564160216, 9910598602162442622, 9951739312212734692, 10017112575642118241, 10034773549898230191, 10057448305758136129, 10059549330745031610, 10075965520386684168, 10089886918144557140, 10096489610026386556, 10173834609469114120, 10235845287166451156, 10262445600189632452, 10270180741807449748])
  | 6, 21 => (fromLimbs [10275857176746028848, 10283902565320458550, 10303837823531257340, 10309262388704936352, 10338082362297200382, 10343472769593000694, 10379420043845886828, 10385452063421509012, 10416453609815618036, 10424540346042094666, 10454487465076748960, 10494947521596702802, 10507290291246638404, 10541153381075585128, 10558957055613852178, 10576866918915924775, 10604804976808705441, 10615852109438828847, 10626395017203736329, 10640811959698846532, 10674668714449987796, 10715198212008760849, 10740094659960072719, 10747521345611981504, 10767863672235292400, 10770331766602403049, 10787165676171949010, 10815357089888464251, 10825194609406622930, 10845113061413412808, 10848453918904815117, 10850909536392673373])
  | 6, 22 => (fromLimbs [10858202210473314591, 10899175017368838824, 10904584116365474385, 10916019831865340994, 10948140990335765464, 10986418095361456898, 11014600098811480753, 11036624154242999309, 11052319300479022261, 11082356944541724697, 11148006236929442078, 11177240683464035126, 11201893104260377757, 11214388950834867111, 11224697675506254946, 11232236597243687958, 11255028614295648216, 11287918133827992342, 11323292996315156613, 11335323496066741000, 11358913900298814796, 11375011746965366955, 11381692139099516737, 11426066719001231513, 11429611338341161733, 11494431474401251549, 11520092770137654999, 11558723716050978314, 11572436180833430922, 11580036653747821714, 11615030608466242698, 11626569647999384284])
  | 6, 23 => (fromLimbs [11669856639106863757, 11689409043936011625, 11700824693350940294, 11705439047301535179, 11710539329556896541, 11741149265129301870, 11781023964845921280, 11794226406559714453, 11811827603448998209, 11815440237883949838, 11834721205071621195, 11855684618326548896, 11864581862127507246, 11884074944866690777, 11891285778346835970, 11921435868947869987, 11924898836658256287, 11994919125850137472, 12012007623911502129, 12044716041849498152, 12053117255583994616, 12069005744069627725, 12121413081053897949, 12129061709144016202, 12173042526443182300, 12236863721837301180, 12241057370869420580, 12295957575592253891, 12303390656452968493, 12351059059662349434, 12388407425265802014, 12413504920634229403])
  | 6, 24 => (fromLimbs [12443944586523671446, 12470106443510447230, 12485525844262186445, 12512095474034699377, 12553855118932494467, 12574602881885608073, 12594472942494614934, 12612933626764362707, 12635585026588539821, 12676193083388040478, 12745410574487560921, 12767985120169403888, 12779154225574931091, 12834358148912931107, 12892071673179441771, 12972113280714484613, 12996691961226831075, 13038965902700929908, 13056962133501334484, 13069103353214993305, 13098376536047026860, 13102800163390042285, 13140133956161000461, 13168960432335551188, 13194015514903412952, 13236874495346651041, 13242020780997837458, 13273644131280519360, 13282138425545791354, 13330824662992904500, 13375647014720713526, 13414944311922247523])
  | 6, 25 => (fromLimbs [13438538525792772408, 13484728304912774965, 13501623456425557610, 13549465638308750899, 13625737338300264221, 13674190741292433353, 13738951022697647756, 13753655229790122027, 13771466463463240422, 13791509941967201084, 13825384434934688740, 13830712092764104078, 13890568118507502084, 13959010668651519948, 14025158641118619487, 14028884344863704971, 14044978038296573119, 14089008007205931299, 14109324877563519419, 14121794378807652968, 14138376306943603777, 14164043332158661574, 14180888189599222831, 14210584766014987045, 14243420366527192033, 14257554395233247982, 14298728292497446817, 14328663879549898704, 14423884915121083539, 14434642859032377349, 14477315901744366625, 14528488616024399106])
  | 6, 26 => (fromLimbs [14553286288320600212, 14609376619887601649, 14640344674129755883, 14725012244921478801, 14767351813500119251, 14807763585994353451, 14818640461830309421, 14867239116299298099, 14873809200795471882, 14884882116111984029, 14889839315828457348, 14939901759582361222, 14988180907142324926, 15019278793953985282, 15037853320630748935, 15108002222615705773, 15150275652992019161, 15178293519971804781, 15189000108939652717, 15231331362448115956, 15292683505705942699, 15343206735023869994, 15383762328804268428, 15454972358301042390, 15526191974166665885, 15558103684274479063, 15563826960125755034, 15613268098207754314, 15667023526645563931, 15701856128034073886, 15722803194643143356, 15747578357015323795])
  | 6, 27 => (fromLimbs [15770741802838851234, 15815622669200725295, 15876047159641806547, 15890126796887970562, 15910895231510467896, 15936534356617064087, 15995352941607220834, 16048488683579690654, 16085789482409876142, 16152983494158866511, 16215176536170286248, 16248129470898942167, 16440056449675101385, 16473490450824711784, 16501894637228089616, 16523046998977500566, 16557837320705931620, 16677572612270477345, 16721842519544992153, 16887364331472345877, 16962599028799869686, 17000326747392236289, 17030538857322984317, 17133152906004943191, 17166727597383267992, 17242006928007123406, 17279989960932697054, 17362608175183803456, 17434884657951258128, 17461639091589138151, 17486168401440994093, 17537007422530276503])
  | 6, 28 => (fromLimbs [17560093455865490235, 17664172788479502082, 17672907639576453553, 17754908697099127265, 17926683019324185432, 17942498931466886637, 18046542207836016083, 18101382321668365349, 18266236304840412675, 18364762777321722719, 18410112374937675022])
  | 7, 0 => (fromLimbs [5708595652423951, 7957857141395780, 10456703474869256, 11015302626499077, 14485795116107815, 14953096148135550, 16489779612327350, 17748445548602077, 21578143333262765, 27925654026403743, 30691827713983979, 33887605505254458, 40201538143720903, 43198665108500510, 44827643125354262, 47551614464261201, 49270133959055129, 49969264440859228, 53307076800563438, 57156514255091559, 59140922290561218, 60323343967301479, 60653708556810827, 68238775420517536, 75220717209374112, 80439407418056646, 84824075107245953, 89868226434776623, 98868154310481856, 102964419242042687, 105684963196983924, 109385137652587064])
  | 7, 1 => (fromLimbs [110497250714968477, 111477748799160178, 112142536722487277, 113886413704113597, 116901927422716341, 119248117733661569, 124729844623310518, 125908113067551926, 126328590366114957, 135073573278445043, 137288840101854514, 140323887331673821, 145849929695445977, 147698483620099221, 152431851113572274, 153119312169532104, 153413865321840072, 155702266846978913, 156408041643280999, 161214157292331681, 163462435234010789, 163937441437597255, 167940187749200517, 170903921342427661, 171405938595470264, 178113109850287010, 180189090883162788, 182604361447411566, 186444616261584968, 191021973363792123, 192428725477280502, 196761166363848628])
  | 7, 2 => (fromLimbs [199345121768755405, 200957525506945452, 202459917952099634, 208109603833505051, 210899447086650767, 212081692669521486, 214974224294870491, 223808250470325232, 227367206401093589, 230813634189636435, 235673475584882454, 236094747453042734, 237087056697240328, 243049746910432988, 244133276965383245, 245457973728842993, 248046769561899491, 251720633048234150, 254591745671556857, 260532802134994415, 265455251269441743, 266249120139694209, 271936507243789885, 275540964058562582, 282973499455533686, 287648914956081069, 288811249070641333, 294653980847679607, 297168581120801841, 299008214398222963, 299404807383721281, 303625123853340622])
  | 7, 3 => (fromLimbs [311216328226905955, 313191519262723226, 320421624260916350, 321839259821915735, 325583586541554346, 325796084343694313, 331492589663676760, 338258215422649731, 340295430081574573, 346888020198071133, 351413352361800492, 357543194111866283, 363924617868139554, 364545068843789003, 366792848568411138, 374478267343604575, 375232983293153847, 379654725139434411, 385018516523470932, 388440514537435175, 391841531636150458, 397391063175861042, 405965407037197496, 408302264384997219, 409363701127932535, 410648647969042390, 414463983382374863, 417433884549148976, 419092837142661767, 420630422550079299, 423602591459156159, 424779515578068772])
  | 7, 4 => (fromLimbs [428312014510286456, 430124752702872393, 432654561455315060, 435712951832890122, 442240997181822711, 444287162551556241, 447854961820172829, 448099646107519952, 449368181878510101, 450951753500629763, 453199928362577947, 455615413675339573, 458787423117943116, 463796742259863681, 466044710963823592, 468940669973281575, 472116081029647105, 479029556743767440, 485962346925105369, 488833528269077352, 491340384716272634, 494301644408122968, 496541710371832139, 502332580418477346, 503774259206451024, 509597959982277115, 516745124866617124, 517771415893536085, 521859554744673760, 524362730404995895, 528063583465585585, 529558163365931802])
  | 7, 5 => (fromLimbs [534050742107943855, 537513559491189450, 538191764892652977, 545147095062727909, 547255206745786922, 548637726654131981, 550434238459895707, 551931287966235633, 559037311358636869, 560210404366789435, 564773691155422155, 568633775833625196, 568870196604057072, 570726386980241815, 574396737183076388, 577176293989230457, 580392331141041524, 582219126761688610, 585806923398056691, 587280140130815368, 590189001221840445, 592549931860201729, 597457348608931764, 602639565954690591, 603993369711998417, 608443037435951291, 610717712245965756, 613534545072702820, 617301562104768503, 621952779759034616, 623602493877900079, 630588734927058675])
  | 7, 6 => (fromLimbs [636006548410369606, 638629630967351473, 646398522432153501, 648897824032585221, 650632213431591640, 652044677851851824, 657505617100467520, 665378953579989227, 669793282314036550, 672505262104094586, 674627066143632453, 676777534794193024, 680201968054974243, 690056774810716699, 693411444919369165, 694979103687780991, 699630149543261907, 704656515411029543, 708771553643141283, 709806511913081457, 718404417964656551, 723959567322642243, 727318519511706455, 735283858485788379, 737033155717171482, 740466075832868845, 741431515762246363, 742118053399693942, 743606066294633441, 746853164650015366, 747127862168762637, 747992580819608536])
  | 7, 7 => (fromLimbs [753695803467794952, 759095887325524762, 766782324008190887, 769151943366283187, 776747356807490286, 783091319857391515, 786957215627679253, 788191602113705215, 790703247449057964, 796369894156992690, 802606753607859095, 803807815442670185, 807616540902127845, 810571104740029114, 815715006682945723, 817049830979473806, 823308624828365217, 826252485607732227, 832508814145863531, 845879687288861163, 847865903507920006, 850011780838715684, 859582716027955424, 861404971867963663, 864282453927971663, 865850748351782417, 866380266279839061, 867310891203847756, 871087460242579086, 872454561218368459, 873427517340246526, 874747798877250864])
  | 7, 8 => (fromLimbs [875639666016317714, 877437998888426878, 880989941137246101, 891303489056978561, 897647675445500042, 901471076808534273, 904005790414004826, 908030561318404338, 909562558973680439, 915041163422999748, 917595346114676820, 921535656487251553, 924338968757181803, 926148636047599263, 927176022290185320, 928048914263661409, 930302917395854251, 934169642093846499, 939851381316359167, 943419103275631915, 949184375316684839, 950725882030290407, 952477283794656614, 958305777754115089, 960925879604644203, 965266296245096534, 969422768027161599, 971623599464750819, 977415624856591271, 978124178497644158, 982353415614976245, 986198987598917387])
  | 7, 9 => (fromLimbs [988168908709247187, 988550065582204621, 995949422355340041, 998578152795285861, 1000353404513440676, 1004154472046013542, 1013715296882230387, 1023562248143609085, 1024022329337085227, 1028061733194948235, 1032219411862122027, 1036321736990557373, 1036610436103005260, 1038349979462712330, 1043528288388310783, 1049970515995160858, 1053025968615273121, 1059298076862093058, 1059417339515348948, 1060775970815159529, 1064182352328225023, 1066647251239372058, 1068681931867108332, 1071801418154056718, 1075667498606544859, 1081084083728441409, 1083994022856890601, 1088007416392603437, 1088992591696646526, 1096689353480154593, 1099895155726360972, 1103112477073534947])
  | 7, 10 => (fromLimbs [1108327632523835257, 1112462693893598053, 1114888263789796730, 1119336844886871263, 1121074378202198920, 1125772698762808651, 1129320298800677288, 1130287040104846523, 1131289756054952872, 1131962055875918580, 1133784311715632228, 1137691958861222822, 1139135587564563697, 1142615885464520091, 1145445620373217598, 1147934957648696021, 1149762118341282423, 1152434258015279243, 1161070054268564859, 1163777816402138236, 1168989308245769004, 1171290345564634629, 1174829733624671233, 1177347477814188403, 1183713504111493842, 1186771228769245780, 1189052981685378049, 1191243453661734013, 1193113911919545832, 1197961005852363227, 1201076944496972272, 1202275390696702930])
  | 7, 11 => (fromLimbs [1205567178187262656, 1209679901431224014, 1212596154161575451, 1214451872091875451, 1218429518614611021, 1220163908014101491, 1222012822715900191, 1224131796371090419, 1226830478942700752, 1228186443068132807, 1229420584741322129, 1238144603918261345, 1241868379220295844, 1249365321945593057, 1251095377723571341, 1253622484941444065, 1254187990400781563, 1257853551714492640, 1264365198878329253, 1266872132634954752, 1269874190221989542, 1279338206494382510, 1283114436231776138, 1286081378166008284, 1290389041386581920, 1291181660421362096, 1294655236697573030, 1306563119427410387, 1316734740151360399, 1320601151318160345, 1321357095627740763, 1324388530790286074])
  | 7, 12 => (fromLimbs [1326175280135666567, 1330912268286646591, 1333478824779756022, 1337790705657631825, 1345578387604780710, 1351569205559173409, 1353239870528800343, 1356256028492929489, 1360686111165996454, 1368256068336166780, 1375884746298727484, 1379614998411176102, 1383390141521353830, 1385028001530775257, 1387349259556155285, 1389582002600396741, 1389967033533817582, 1391607401803415313, 1401123662057546557, 1405956604074938543, 1408438309193324052, 1415872468087639958, 1417164716373489301, 1419892420038569567, 1424167196693926438, 1425406260400180126, 1429412313837054227, 1434908278543527303, 1437769371008895539, 1440778154514139544, 1442777088129340316, 1443426860846685725])
  | 7, 13 => (fromLimbs [1443843842041808087, 1448551259342494770, 1450180748460920797, 1453980935524820262, 1457727534282689764, 1461304915623576753, 1462343537500241334, 1466118891063251355, 1473537484995323172, 1474184126682877181, 1483437809815979690, 1487434044959163834, 1492878117871123656, 1495859074284242041, 1500184260970364887, 1503484303388040214, 1509571002192296442, 1511575192847301378, 1522098781848162713, 1525906553824820337, 1527659493187601695, 1535432220057973595, 1538831424681131217, 1543230579294944616, 1554587615288999369, 1557271222526105254, 1561331753327411685, 1562768381234340051, 1563178116819499715, 1567828956516649979, 1571062482775475180, 1573007265442609853])
  | 7, 14 => (fromLimbs [1578386308254362964, 1580861493613625478, 1582915870961043306, 1589298437177283394, 1590025295968032876, 1593922471983765555, 1595801803643954839, 1598547159624995455, 1600888054241216894, 1607411860457147311, 1610296721270622295, 1615999703401150212, 1617888986501565825, 1621747383257028813, 1623130800813921163, 1625836101930135614, 1626959334662738413, 1629446052008088796, 1630653813991890137, 1634615092394303917, 1641374078133970339, 1645775448951010009, 1652016551830296251, 1653378361406132879, 1658030987809875886, 1664184464765880712, 1667081205459258511, 1671978099537047892, 1675731067731311174, 1683026241484580883, 1684867871922049616, 1687284126033769247])
  | 7, 15 => (fromLimbs [1691446052423727381, 1695338714428741258, 1697474545831204783, 1700689870018639440, 1703153626469345026, 1703633481690764571, 1709288265697863690, 1710919245169968824, 1711411929458598794, 1717432502945204317, 1720796875384032257, 1724452442309649992, 1728673312830231679, 1730505640368991764, 1738521002826629055, 1742251675846368062, 1746857783459379692, 1748619278396834097, 1751483415993872852, 1753885556843071606, 1758564481330964486, 1766143642615727320, 1771138560733719751, 1775284733184224206, 1778315824749491795, 1781194393436450338, 1781913181983706144, 1787144507984976046, 1790160906468142287, 1796035425297707293, 1798309584711801864, 1801117526956282519])
  | 7, 16 => (fromLimbs [1803681124216804782, 1805065611219829213, 1806223452798812200, 1809470714363221303, 1812622752208018304, 1814739363631329270, 1815595552477415055, 1820857892437739013, 1823121894254747496, 1824607682356418192, 1827977904539502609, 1831217937674479295, 1832085581198038996, 1833228678154118966, 1833689734303613731, 1838576247445536271, 1843641804889954685, 1844487801779290500, 1848751652037787341, 1851856286328643176, 1854346340863613113, 1860740220023324137, 1864178895395463765, 1866358844702372983, 1867703418574322616, 1868906378784777777, 1876039902852367524, 1878884257830150175, 1885337368884971935, 1888067284458741360, 1890679921655266120, 1893658374101542496])
  | 7, 17 => (fromLimbs [1896623872926635407, 1899510451727013290, 1900892129821932854, 1905118343282290676, 1908600775781037326, 1910080057007746719, 1915046971938026621, 1921187151674898184, 1926919348173516620, 1930762867162890156, 1933582143826566759, 1935315257620047660, 1938649251754366005, 1940210463776871172, 1943380935620746868, 1946246056765380172, 1951109205286130449, 1955625582442200502, 1966751403166523073, 1967469276886225169, 1969652009331372814, 1971072290591814539, 1973919969873530771, 1978865929658676224, 1981743652236922973, 1988413401441868696, 1989627683186345699, 1993937987811477324, 1996679340882929744, 2004239428217234060, 2005196875213539820, 2007232367589758313])
  | 7, 18 => (fromLimbs [2012049401046209877, 2014433163730670622, 2018427255683311106, 2023927536832182033, 2028288676691240963, 2041938490783188267, 2044419800764919329, 2045326356692233037, 2046471472282827253, 2048613329524251338, 2049721594295545922, 2052250002888329789, 2053645411993740814, 2056550360369218266, 2058691165343788335, 2062299298650001515, 2066168175126510684, 2071898975761036408, 2077043487588597542, 2081572191301210191, 2083572469241322383, 2093154738848521566, 2098670537715608219, 2104224810897961701, 2110628194821521492, 2112247376017803575, 2113936221583824463, 2118027431337237471, 2127215770839541339, 2128877686960318048, 2135205921840334224, 2135888022777086585])
  | 7, 19 => (fromLimbs [2137671147169846910, 2139086643836652231, 2140717752157234097, 2146720754932772307, 2149982653746735732, 2152647616530010762, 2158848166326640903, 2163550567106894047, 2170903005657602006, 2182376834696595535, 2189920017042557891, 2191800675848442262, 2193655264201859261, 2199401621208000866, 2200661266396688881, 2204303402959359389, 2209191256131233568, 2210918588899647051, 2213487331530715907, 2218094676093719665, 2221843697212693850, 2226528372662027089, 2230681807901686720, 2235341349203145157, 2242454407751520516, 2245300042630284472, 2250306767612548626, 2250825350554322825, 2256407137298050286, 2267584712377647530, 2270932892789846586, 2276268096871222119])
  | 7, 20 => (fromLimbs [2286608591415565378, 2288307332586474439, 2294742473496735854, 2297919130094944098, 2299525967555088419, 2300003271565817967, 2303718830594276209, 2318674933219803314, 2324217850509333646, 2326294248154269877, 2327511755419022663, 2330679783426435781, 2337035987132901542, 2341022416864917972, 2345306423405136836, 2347575467513378705, 2348977980494574694, 2351023325525692273, 2352646260523237367, 2356609007804744247, 2357644910967314472, 2359060145641244424, 2362745193222367269, 2372512919516729508, 2378661414311341999, 2380505226592887946, 2384894365341969046, 2389498527335428455, 2390238438531714411, 2393395638926983532, 2399110908959085278, 2399642917968602974])
  | 7, 21 => (fromLimbs [2406485548197019360, 2408534574014888529, 2409457034206350904, 2414400979651650068, 2415578904497752086, 2416246445494954898, 2417035839009350742, 2420222691858818715, 2425862245912740412, 2433953375889419915, 2437002231439817320, 2438940318252687594, 2443823567219615464, 2446193525879929679, 2450127415275786563, 2452065218621438208, 2456460370324920987, 2459954734243275397, 2463666784283602587, 2465282709895143471, 2466245950800705438, 2470795330485299593, 2473410793770723277, 2473842764401653292, 2476907932237370006, 2485306229684805215, 2489082717120279347, 2493593613897898317, 2498313911806434394, 2500501896996854669, 2509055929958582591, 2513267944257601412])
  | 7, 22 => (fromLimbs [2517679382478152663, 2521028619450626960, 2523578777758472048, 2526165228539209918, 2533450184564149735, 2535938409444138935, 2539612264339929612, 2541366419178835733, 2541420892249178356, 2547957334258948502, 2550902075506783613, 2556259527518874320, 2567383694680499392, 2569824374272281103, 2575070620990823267, 2576256951088153963, 2582253696097491052, 2586393855593032966, 2589833755030960517, 2592963171282699040, 2595148064096474797, 2598646211880082255, 2601420215293545153, 2606023840415054190, 2611237303648415306, 2615075209116011554, 2616444092502863975, 2620460346486585574, 2626093337830356194, 2630458983109127068, 2631429735913310706, 2631757493457748599])
  | 7, 23 => (fromLimbs [2635853792746717275, 2638374835471202607, 2642054819285662576, 2645418942615839756, 2646882439837400790, 2649384713554149006, 2651366003443120555, 2652569835532052260, 2654405328461054247, 2656108205684787816, 2660227057847153859, 2665441577643335959, 2667341709830167459, 2672923346250152343, 2676772452992053195, 2684446988319631110, 2686714481945819035, 2693500113663208016, 2694891403894657665, 2699703236146177005, 2701638763158258677, 2707643578410305616, 2708882642116681610, 2710105857392711888, 2710897192232349043, 2721212952059183394, 2721642199682145947, 2721811979739430792, 2723161110571724168, 2723914340461406146, 2729905725351397465, 2736883041459273587])
  | 7, 24 => (fromLimbs [2739183958519302934, 2746178278402198615, 2748908447379296928, 2751529829129394907, 2757285373069610521, 2758291971671248950, 2763399916147008140, 2774290492922800490, 2783588895258191053, 2789427091549384165, 2794167597279176916, 2794831049468103686, 2796478053462449866, 2797321739658357776, 2799931331722972674, 2804502602855794445, 2811658937495427943, 2816603295257648298, 2819605580478328387, 2821185514263344059, 2824216146267403469, 2825457640924095554, 2830850496350932796, 2841538333491681901, 2841710243852812639, 2846718351814752386, 2849226982083244957, 2856593095809731274, 2859229256543176986, 2868512184109892521, 2868824737470979853, 2869178067250585992])
  | 7, 25 => (fromLimbs [2873141896863628800, 2877516256631115900, 2879683887971367961, 2883217001084246718, 2889052079228666943, 2891511673856735024, 2894463450260672157, 2896755012882599808, 2900641795076887772, 2907602597034669180, 2910464831962132424, 2913463771402772777, 2913692972332547338, 2916236993131590396, 2918706934334938176, 2920555020107989904, 2925417378353899805, 2927808365173767835, 2930989295263600905, 2934545270487595221, 2937411813266139075, 2942586007612821152, 2945701654199539679, 2946172288126546253, 2951780596293259714, 2955568542700440460, 2957816442684979529, 2963841895255561966, 2967422287368424855, 2971779291172650667, 2978111730824908893, 2980215702161039535])
  | 7, 26 => (fromLimbs [2981276249845735513, 2982748650534582186, 2986405587554679329, 2995657106024300792, 3000830711962357223, 3002478252827957666, 3003869173692269462, 3005827318002455867, 3012676661264922686, 3013734627674319642, 3015890134321754829, 3017614250158503192, 3021043510962600365, 3025431558790488910, 3026176709846972104, 3034581522760114537, 3035847790788743561, 3046855869279229679, 3049071973621582799, 3051366203417492672, 3053292857027378502, 3058381529985822803, 3062285663848213358, 3062418859374899365, 3064176755129635279, 3065432165480830863, 3070532447735824307, 3071440305038190350, 3074076491540589886, 3075930547318378456, 3081972041591518447, 3085249118819109740])
  | 7, 27 => (fromLimbs [3087265524360587700, 3091421467860697854, 3098225920124846345, 3104604934403696325, 3112708760303034320, 3112812436520085945, 3116461097137543752, 3136101492959516813, 3137731707928028061, 3140318644040342518, 3141988737778912046, 3147429151378731074, 3155317292610872969, 3161254509373635696, 3168199557393079692, 3170586137576008912, 3176127860864928315, 3178386485381740703, 3181634636004678472, 3185086673019775088, 3189387494356801142, 3190609824870318220, 3197818467916935090, 3200951818358863460, 3208762985187434212, 3214142259927974056, 3214605562345631641, 3218645232491397380, 3222768718923680405, 3224497469030946625, 3227274152503395942, 3234009245340507026])
  | 7, 28 => (fromLimbs [3235655815543455281, 3236641566372846343, 3237742761627826206, 3239837030631377598, 3242703517575389521, 3245697504918364418, 3248438978249125271, 3250077826100354035, 3259467505078369348, 3263083661385296155, 3271727334608940603, 3280895350327956687, 3285018978494313706, 3291483402492085438, 3298560791338445908, 3299561806481654342, 3304486377328827205, 3309457153435669835, 3317224846603996520, 3323410918067507345, 3327230260686059402, 3333324548698231711, 3336903566421435621, 3341000681754757310, 3343293343888261493, 3348686920869291626, 3355003868575016584, 3356858740397585021, 3360641343866121266, 3376328802109478301, 3378011213817370387, 3379916950936658337])
  | 7, 29 => (fromLimbs [3384865831298933007, 3389817920002671952, 3391728974291647411, 3392884900315366376, 3394058878086202577, 3401240969644684095, 3402599875822909931, 3404723526697536869, 3406205694142376482, 3410033394766893115, 3412638958152818768, 3415795510007728424, 3421064816405961346, 3423621576078012844, 3428715720825154264, 3433663407186289096, 3441677957896477403, 3443935826500123252, 3446871385107572470, 3447804110271117813, 3453017131122301170, 3454274779151718461, 3455807588555366698, 3464902061547403753, 3466342417485689231, 3471736247869901388, 3473211594906945535, 3478237887760480528, 3482172528775808121, 3486406632091388250, 3488853023989063915, 3491556409549534850])
  | 7, 30 => (fromLimbs [3493063260171238767, 3494523265584199460, 3498924563386562039, 3500036753758243663, 3501763669913859881, 3506405563193605028, 3508539985846949503, 3509734012525552581, 3515114661655009493, 3520250772527284110, 3521501535724710590, 3533025177794101657, 3534033700541532993, 3540500284907607739, 3544743862921568381, 3545748691995431941, 3550124851354141102, 3557577392708420622, 3561850906644043049, 3564429742448094334, 3570853377141886680, 3579178943613020375, 3580561064089979301, 3581818278327291260, 3583136910596843098, 3586705156542246595, 3589063596099320441, 3594287500397420326, 3598114281900147245, 3608654449472514366, 3614381655220736354, 3615965793779122029])
  | 7, 31 => (fromLimbs [3626980185872098291, 3630946205918967651, 3632183835105818521, 3636351568291630739, 3637028133015167914, 3638013651916201594, 3645221852581024686, 3656658371238073569, 3658066158441072263, 3658260836423870051, 3662527358151781662, 3664676430938408526, 3672215352674412592, 3679725291972030065, 3681970640745783954, 3683158577160789190, 3691304674128611180, 3692593903052703991, 3703927011783678340, 3707603585395103936, 3711572285501029635, 3714147079741445207, 3715051178947287762, 3719415608750304940, 3720309657732820715, 3723776838802884937, 3726070497368261278, 3727370399285642444, 3730033158750521600, 3738731408124771195, 3740184043374017875, 3744944271593380687])
  | 7, 32 => (fromLimbs [3745845561890750360, 3751308210536078921, 3754978788373065992, 3757795951912222497, 3760007159990493373, 3760666995816620648, 3765417495934773918, 3773632544308110516, 3785968467772724132, 3791756584746412451, 3796056727480002823, 3798613392662715815, 3800133476078625934, 3801083325276087313, 3803061999529854233, 3814793921743111074, 3816892146413308898, 3821670894532114743, 3830974888912260419, 3836206734606285401, 3837065272800261752, 3842688746495427064, 3845518962441487839, 3849776116846603690, 3850215796943785137, 3852364410168572992, 3853049719445437473, 3859308448869669129, 3861065777688839279, 3866396600902751371, 3868114574937694936, 3870506528124482858])
  | 7, 33 => (fromLimbs [3872463766196907703, 3873095117799626680, 3880267979472113783, 3881073672388813715, 3892547750535266547, 3894642165569602987, 3896292734386923222, 3908574584212856880, 3913255308293649588, 3914144366524991735, 3918623317336027508, 3920084014238771109, 3924081666719645183, 3927558296717148237, 3932354100150654343, 3940806681690831714, 3946446051061026670, 3956768485267475037, 3957159249983461923, 3960312030857019237, 3961848087256306907, 3964626995521498954, 3966109863045926084, 3974974722790865815, 3981940111775432874, 3987727352573856400, 3989118947748803669, 3993091332936782089, 3998635873724061010, 3999679774115959713, 4008715921451697122, 4013042259190080771])
  | 7, 34 => (fromLimbs [4017363975543114458, 4023240354094572085, 4031057727150229073, 4034347448762403018, 4035682655310542491, 4037638433093670959, 4038350482837262149, 4041889256717061209, 4045944384449948731, 4051520235548544887, 4057051479117481140, 4060940486105903393, 4061739869714244125, 4062492597092903112, 4068687855490295117, 4072944855276123442, 4079763064320279142, 4085516757130487561, 4097789299764173417, 4104160119245400015, 4105219868066319920, 4112822595835523536, 4118473488604647491, 4119029055509541482, 4126632036683293463, 4129320394153540776, 4132427678438598417, 4138750415759722167, 4143191983175990803, 4155220932444136437, 4156087476457071332, 4161937844684624266])
  | 7, 35 => (fromLimbs [4164607991494564848, 4166852223576518417, 4175084584962569885, 4176064614895853315, 4178664246931512598, 4181923598828858017, 4186842156722431772, 4195123304642683699, 4199432681555422682, 4207584465059116727, 4212033939510207070, 4217589574198259472, 4219364207441259530, 4223839017903967490, 4225051491467018637, 4234449635825318217, 4234653359011026651, 4236798982938367018, 4241714349671346196, 4250962865960337444, 4252122322447674119, 4256451739677089215, 4257088502938935101, 4261243321157976298, 4262608261765053143, 4277131981439813644, 4281677100519253499, 4284842152115349876, 4292591406990499686, 4293333830742508874, 4297651617199975819, 4299997236280254938])
  | 7, 36 => (fromLimbs [4305570909831179594, 4308343113652669658, 4308902017747310946, 4309892127968325041, 4316875714727112247, 4318470577819850098, 4322418769456575017, 4325321243931996883, 4332429736931054971, 4336109759400506570, 4338029386443799626, 4347103093267689885, 4350453232185430161, 4353142178066213417, 4357746121015212332, 4360426077529299720, 4361875319754622128, 4362454371540715924, 4365684320091856754, 4369111240138366996, 4369790751209618538, 4372570290834972212, 4375073569574692383, 4378071147510568823, 4385809742275837511, 4388254523561611517, 4392413537963640300, 4393905321839986942, 4397849592171858241, 4398809233895400994, 4400002861141681252, 4403939516496998983])
  | 7, 37 => (fromLimbs [4405032156177263467, 4405821867519390865, 4413163568651365910, 4414516221358179739, 4416175491778996521, 4418668552791082310, 4422214799914283640, 4426642915492270436, 4427598468406520351, 4435682047829917209, 4437083530019692052, 4440439853688871405, 4442812672796502384, 4448190624687244140, 4448816745020186837, 4453734667258076253, 4458310731574767637, 4473263926507208740, 4474863123221019822, 4477543290188199963, 4479560782357024767, 4479831850628113546, 4486043902347871730, 4486852786423715139, 4490649833866881715, 4493943893394724602, 4500924177324715973, 4508671559593496705, 4517123647212997699, 4523398190706667411, 4527217859743390966, 4532141034727302562])
  | 7, 38 => (fromLimbs [4538428849669668384, 4544949877042357033, 4550101114789595763, 4554840967683106876, 4556727944386061754, 4564295298806062838, 4567843697707410323, 4570516808044222984, 4575382619443852916, 4577346033679432545, 4587045203705845046, 4592252486482027628, 4598811751948299564, 4600362548675934142, 4601446611306622396, 4606350673685813277, 4607649295702511579, 4615137403679988884, 4624162551605993604, 4628462333561840364, 4630125460863224974, 4635751863726450609, 4637578762426976981, 4642356127565401342, 4648025909599544575, 4650782539869823373, 4651918575899857890, 4654951441286407628, 4660842504330194425, 4661501249234955931, 4664765699258608012, 4674854173710007147])
  | 7, 39 => (fromLimbs [4680545507891101258, 4683000932105334751, 4687901184848237903, 4688816781682240499, 4693504124306433463, 4695530889309124038, 4703226710496222127, 4705822227953378121, 4708665436174482036, 4712819193536030440, 4716319505984328061, 4721058353856632868, 4724945299260440390, 4727432321548151584, 4739244435096309370, 4741501908563822583, 4746670914590163857, 4755806215542094236, 4764950733492275262, 4769178471667383415, 4772425677397019962, 4776995887673141573, 4783131549104625588, 4785372779004604026, 4788515960626585330, 4793358527664053791, 4794617975284548385, 4797521729659612753, 4799630421163211928, 4804077254208915966, 4810126054220801525, 4822079287511119931])
  | 7, 40 => (fromLimbs [4822551935778042893, 4823570637596428508, 4826465591583380892, 4827006744577916897, 4828343024868097542, 4829961110847575261, 4835122755300205468, 4840223037555482908, 4846663676024543670, 4849660197398309483, 4855961258020757377, 4859284866923842844, 4867514307731112762, 4869296049145901209, 4874202087209971035, 4874877101450513342, 4880519236779280911, 4881763609064823175, 4883236233091816869, 4885006090330496445, 4891937265603882471, 4897776926479776835, 4898594774152984938, 4899713046198210276, 4909015593175412466, 4911938653429087318, 4913560707958282315, 4920527836403733219, 4921898454957808996, 4924168572807080063, 4928637520639729572, 4932429615985122180])
  | 7, 41 => (fromLimbs [4937299902742002035, 4939138457982791670, 4942681367915494218, 4946306663912229868, 4959164430199867846, 4959957418601896502, 4967381286753976110, 4974413960694777530, 4981213246113556657, 4984714881412085750, 4987202908722369475, 4992135240576294782, 4997353870654442594, 5000098981823361488, 5003580211731031185, 5007610226791018565, 5011206076491082879, 5015549748716800347, 5017809056134196563, 5019590118942988361, 5022927128144052152, 5024943610994790988, 5027549230215222254, 5032125427675688353, 5034873502370861073, 5036197267126819739, 5037255439694589332, 5039638553838766167, 5040930424167109655, 5043408298174859081, 5051501124663245863, 5058972555283536606])
  | 7, 42 => (fromLimbs [5060204356200513438, 5061394195285904302, 5063621651225171538, 5066353460879673075, 5068721933480586347, 5070381564678503385, 5075563782023903480, 5088495739575972324, 5090662503334300623, 5096465253260267584, 5098851665939501444, 5105417030259165807, 5109148897278614354, 5111769669143771555, 5119288614987135270, 5125122739649266056, 5129399826997530157, 5132535200369220822, 5136730636093660579, 5146759801343833970, 5148472569878451430, 5150168261621687871, 5151147995202081977, 5154301622183899551, 5158327827607304285, 5161292428784216450, 5164356067612346810, 5166517144832098619, 5168432056001494018, 5174509816978117480, 5180654798489122670, 5185837917777988630])
  | 7, 43 => (fromLimbs [5187867611949274444, 5194850339714822393, 5200750546745093851, 5204851918390734643, 5207816472322893671, 5213456842420947071, 5215408797683454811, 5220354276431994053, 5224248042243492679, 5234043995063482904, 5235869459245733859, 5242173444740081681, 5253391933678099254, 5257121764885012693, 5258771049507071561, 5262583872364606167, 5269301965721339735, 5270743824898038817, 5274363614745495563, 5279016030696200935, 5283604043611452752, 5285584792335248304, 5286590364438589629, 5288864197434986687, 5292600801803328329, 5296244312755247758, 5298581165807298045, 5304087013234125584, 5311584101989166389, 5319021297425267667, 5323208688676186040, 5328845781713888264])
  | 7, 44 => (fromLimbs [5330047779852369370, 5332259593520788886, 5335220316342126063, 5335808847121126469, 5342654814538741405, 5344348444698184645, 5353863772945914811, 5357257836492281786, 5361180760837457318, 5367690900467777758, 5383941574955265346, 5386191085552474000, 5390022196381097009, 5395510030714821821, 5396325748084622506, 5398377389537888676, 5399417282724893197, 5403363185144545075, 5406326613794941391, 5408270292655760250, 5413245428153221616, 5414558567160373159, 5421311716039771296, 5423406663648270348, 5435556469000947124, 5443232919884712105, 5455304750106376687, 5462430590479013632, 5463600844514650379, 5467311163683039985, 5468265277783366901, 5470846325495363689])
  | 7, 45 => (fromLimbs [5474299260158581644, 5475875577581488645, 5480614051791420634, 5487402501007071667, 5495147800217276851, 5499089154267455731, 5507188779689245991, 5509238183464717002, 5512289061944812620, 5515659481695978227, 5521089720518952980, 5524018591862873705, 5525473597934322940, 5528151814986278117, 5535754443971846226, 5537146739226978542, 5542072662989252921, 5543182954985721714, 5550744940696360779, 5552467072259009596, 5556277966676221322, 5558683672348927318, 5561666935158876859, 5576027965768729801, 5579252627216367018, 5580941902279260176, 5591651686701522852, 5597751755739374882, 5607760339506558185, 5615209552261418408, 5615886172819494957, 5628643368150081460])
  | 7, 46 => (fromLimbs [5631477780280474783, 5634289137024497648, 5637400007607438416, 5638531121604877593, 5653733458999209826, 5658931984336616154, 5667397502317432263, 5669912102591871296, 5673813835567499076, 5684107489199250318, 5690540654425104466, 5692439661331310964, 5693088124083643894, 5700560581201275671, 5712797763368871902, 5718275865306885409, 5730144955892147725, 5734905901371461671, 5737210580823512112, 5745405769268285641, 5747611552802750618, 5747951095737740686, 5751591449888874662, 5755928503569884210, 5764120419248931862, 5766988572641200816, 5768766195181124145, 5770213405886635337, 5777641191047987294, 5791665212755461186, 5793829189079937768, 5795633655165176034])
  | 7, 47 => (fromLimbs [5807636027174577628, 5811843441564290211, 5814159485499815125, 5817066920661566508, 5819701780019258848, 5824605842397538315, 5831004544807163725, 5836328702232028575, 5837392634351471917, 5843708448185128134, 5848156007081078664, 5850150134627552323, 5851844164218766803, 5854758668897061279, 5856958826024332148, 5859919531665437678, 5864925011107448614, 5870937355437818189, 5889507050269973428, 5892076188041214172, 5895919664081316046, 5898395111432580409, 5908032463995066458, 5911695255056956095, 5918199463336514392, 5924077396665237288, 5925831594454221150, 5925972825863959564, 5931314721503362010, 5940507858485331291, 5946289953913104475, 5947572121911038825])
  | 7, 48 => (fromLimbs [5956030866727328826, 5960962455553324308, 5963371622969331385, 5965038164770058927, 5973548831447434275, 5976868231282434349, 5984675416675760182, 5985507003950134946, 5992938358230600559, 5998056082347404333, 6000131895877482466, 6004516885688095481, 6007070415545545723, 6020979267702537598, 6031182306114867264, 6038760711485985082, 6041934271412593917, 6047562980674231042, 6051745149245325372, 6054380008602736987, 6060568300563375876, 6066262173068992492, 6068962436188793881, 6072636067746790751, 6074101802646094482, 6076522287300718265, 6081782200605441017, 6083279095492912508, 6083935757338029983, 6088952790241487838, 6089488754916067947, 6097196937018186580])
  | 7, 49 => (fromLimbs [6100158570373115815, 6105615584022172002, 6126579830496153789, 6128718810112818406, 6135106577533738431, 6142541122974930509, 6149049205317138099, 6151486126811411169, 6160627930342729415, 6161922042645075971, 6165217747145360210, 6173898112275311466, 6175764730833014107, 6184681774431291235, 6188894716442752924, 6190940293402435798, 6194677688044774077, 6195862806961070226, 6199482364880751026, 6203941086396088982, 6206876408780279935, 6208739612838875808, 6209358225568594973, 6211445218897717238, 6219410029591446511, 6221618845373115365, 6222049205391235914, 6223591957644066167, 6230491152591640516, 6232031787426165236, 6238611535590963143, 6241084195508865194])
  | 7, 50 => (fromLimbs [6243112648433677374, 6254386057119444094, 6254720901360445724, 6256557979132228493, 6267811179995657841, 6271166679032715441, 6275522600505495656, 6276603609414695159, 6281552893503859926, 6287275576649813899, 6293376672184168975, 6296462288360183775, 6305041610090262131, 6308821795492017827, 6316606629876059867, 6322429115176380230, 6328000980545969789, 6332229762396912917, 6339505789186211933, 6341224544904061505, 6342333067373551178, 6344702918658800162, 6346621252917051631, 6354781939888424114, 6359842326193063926, 6365025432597731216, 6370149418777521725, 6377063409887615115, 6379707718173138395, 6380561252729148994, 6388307252018680892, 6395382308696528097])
  | 7, 51 => (fromLimbs [6404413594129613690, 6417408460067735022, 6422629581229388090, 6428586589200657868, 6437179783675074913, 6442053171397842055, 6453496407385065305, 6465865960444749154, 6472638677196422675, 6477241344541409470, 6485972695227344944, 6489500907783613222, 6491531740120920212, 6504467253905969931, 6506559865052872979, 6512038001349932362, 6512770297569982869, 6514098786789536977, 6527917049496191382, 6530112477866771351, 6533250810470906470, 6536319212417095937, 6537608823593019848, 6542144158734142131, 6551905644441302334, 6558288648746010589, 6561107156610116460, 6563820673998839544, 6568129591349299809, 6570446550112840729, 6578772936923609030, 6589587376813117965])
  | 7, 52 => (fromLimbs [6591469766491840459, 6594521001453793398, 6598226149481552724, 6600546307995690568, 6608421834908186645, 6614235236353887385, 6616329037206868606, 6622523612704076043, 6624641478258674198, 6626841755645015857, 6627307154006643106, 6630716877003691918, 6632223341078424271, 6637200701369139096, 6643894098664236039, 6648783309046423488, 6650345538976097340, 6655429689333703386, 6664206837255880863, 6668873413714969671, 6674425290305835896, 6678406664861089633, 6683323569192579950, 6686397743575021921, 6696298880144049119, 6708230625712175480, 6717057238775317309, 6721113745193190958, 6721914412997216864, 6727967490796385805, 6739203133836037267, 6743081446355739060])
  | 7, 53 => (fromLimbs [6748414825075465458, 6749758230717072268, 6755358812237582824, 6767276985708119324, 6769697852616424381, 6772193988825535747, 6775579063005068623, 6779081260943467887, 6784505529761876636, 6792674317042052659, 6795504034771311203, 6799898980317091296, 6801336084964971523, 6808035241810061283, 6811962632921602431, 6824504379810411157, 6832171849917383948, 6832451963390582166, 6835073748867390000, 6839891568302947396, 6846785669419465608, 6850997237041351269, 6852339096494815081, 6863939304947283386, 6867356780360719753, 6873196149177731813, 6873784259050710214, 6874665199793006148, 6885980471523306748, 6892185449433917682, 6898481764117515851, 6903237787563638793])
  | 7, 54 => (fromLimbs [6912180669683980693, 6914783488586563474, 6918927590862619618, 6922684411641515706, 6923907059982529621, 6930684621455446201, 6936531034019209687, 6943473097035725950, 6954755525152495331, 6956478313846667453, 6965336993132675597, 6977016134493798136, 6979895167039226261, 6983503343295724019, 6990017163712879234, 6994599301112956408, 7006160013045491287, 7017767595957031185, 7020303336060974469, 7023599792181244708, 7027261561039108526, 7034355515573440954, 7036860061328566853, 7039353324204528317, 7043574860444967925, 7046972450160287842, 7055504389810230814, 7058370795150567397, 7061061205614759998, 7066810732306591629, 7073295119311953630, 7079463989430521353])
  | 7, 55 => (fromLimbs [7080140163313071651, 7087452624307737721, 7090966448723947838, 7094963620168052455, 7099829663496541550, 7110535629693236334, 7113392895342990860, 7120770523877739112, 7127440955981810707, 7129926857283968731, 7131049905333079639, 7134560469867480761, 7135130716970640332, 7140883860024048054, 7143583792431340365, 7150780688742367791, 7154407307587927627, 7160519617282366695, 7165624018411280906, 7178028077238713458, 7186185001819961274, 7194510778745447291, 7195238792882191979, 7197673700036976868, 7205295750864534856, 7212594845922066247, 7222772054400115599, 7224115056315506661, 7227865971514754492, 7228274272581376541, 7231823238418640540, 7247231051343580480])
  | 7, 56 => (fromLimbs [7251106061034161092, 7252671778477143576, 7262656602483272109, 7266243866545930091, 7266949551147699043, 7274548525116809237, 7279073621056175972, 7281546379758260386, 7296063356335161722, 7303798845842253315, 7314556351644830689, 7317651708807745767, 7321974378643705940, 7324399897000493230, 7336760306075307421, 7340757447455041475, 7349309105299870582, 7351540499725057944, 7352371331083991061, 7359404602025198454, 7364504884280877132, 7368440444419061639, 7368967673130154152, 7370224560949845046, 7371093359819692595, 7373789585669794069, 7374699431542128767, 7382981915196220415, 7384991465970656329, 7389920366145355909, 7398382040130973911, 7404144189731388765])
  | 7, 57 => (fromLimbs [7413864323493860189, 7418589371636674150, 7423777120901670313, 7426592270101528261, 7428323043137807798, 7430145298977489157, 7432313462893476325, 7437147830837662213, 7445056338804996194, 7452019949672466279, 7457450282984745991, 7461591322949015116, 7465597226061961400, 7467030864671233272, 7468620492197623484, 7470821847620814009, 7476761327830071638, 7480688736121876995, 7485948786864438394, 7486737493184993710, 7492086604369715624, 7494654011266345814, 7499263803960483756, 7501244926346446001, 7505279622920324976, 7509623960866200202, 7515057979259769870, 7518739994594104403, 7536624272778859933, 7546586625516893026, 7552835455041991551, 7555877404285465606])
  | 7, 58 => (fromLimbs [7562726266510622210, 7564434044293268750, 7567389067692704706, 7569158138952765602, 7572868458121180946, 7577194512391359435, 7584433993302669133, 7587199978012393891, 7589926573576479449, 7599461778932011359, 7600362807237324813, 7601634465449480009, 7606666397595176823, 7612291069586981210, 7613376991938968503, 7620592244940181649, 7623212046142065131, 7635876298380832517, 7642145125274744350, 7643155782620365753, 7647245407531033802, 7649880266887987824, 7654535096609559846, 7662277960573613814, 7670671713945629474, 7675944829979976137, 7676231098141470485, 7683193317439047398, 7691400871094498034, 7698564116335945574, 7699385258249650173, 7703393545068993550])
  | 7, 59 => (fromLimbs [7706912884221599195, 7710808307890871701, 7713574966910475577, 7720894102285686857, 7725978205399024809, 7728334441637494517, 7732816763997477293, 7737521170527555216, 7749790225646737703, 7755479025796604981, 7757952218290114391, 7773593591535290699, 7777169448165273910, 7778511668395340174, 7780122568894573606, 7782018440473648632, 7786384760062002963, 7788646640164844738, 7791249141238910507, 7796709225789397363, 7803917748576848585, 7805810970161126523, 7812345698478050881, 7818713185064679902, 7823829599217961362, 7824681999902434072, 7833254015893001529, 7839682559734395862, 7842014168630782027, 7850072579547007163, 7851634358505036787, 7859129368495562257])
  | 7, 60 => (fromLimbs [7863177615691699466, 7864544068127360658, 7872982222871617243, 7874133664949508014, 7881535465560280579, 7885147412798160682, 7886329611136456139, 7890068839730025030, 7892470349219446697, 7897639780447279339, 7900396131544959933, 7907100820308739973, 7909870344070825433, 7916115467038357179, 7922302169862021670, 7927523007554318018, 7928049441695942015, 7936378044709196549, 7937814058435472743, 7939131939085893964, 7941272829959615437, 7943859998000080514, 7946323299184011643, 7950275704183987896, 7956109322040271335, 7965061124807991353, 7968561750789326828, 7979666371555521900, 7982035385322832754, 7988043262886710843, 7990893665178320028, 7995325435773934104])
  | 7, 61 => (fromLimbs [7997271919247658227, 8007257726802930772, 8013793490207945103, 8029090613236742195, 8039089988593592886, 8040743692737430113, 8045631030513440515, 8048771708169609986, 8053247656798862660, 8057989897695481491, 8062468105476311895, 8065412971278957242, 8070813183984469452, 8074811210128336440, 8078352105722270702, 8083146882657729498, 8088838607679400807, 8092816013685056912, 8095931140580363270, 8097629151606817100, 8101201537900198504, 8105590427542246349, 8107182653524023656, 8117364483385161164, 8124683618760468315, 8130458833652636388, 8132316402713990473, 8138374265107415517, 8140750644743325773, 8143737322051839776, 8149845049016146628, 8156541766320041456])
  | 7, 62 => (fromLimbs [8161063838603116395, 8165790136580589176, 8171228162179589905, 8176823065752691957, 8178570202615422551, 8184924314673635147, 8185457152611587770, 8187509820561733801, 8191965612908745775, 8201592721974693888, 8206795757028524021, 8213769886270607866, 8226594993625184291, 8232456782173113206, 8245450973800366787, 8250604578077018013, 8259308483923095047, 8259905763550464489, 8266556730862084642, 8270512438692690705, 8272846495720908274, 8280517985917934059, 8284953231142478704, 8292214895559899798, 8296646502946538586, 8303814549961488721, 8308190743680762051, 8318397565958300617, 8319018643999546774, 8321788365330005284, 8327614557187062718, 8328850833459729891])
  | 7, 63 => (fromLimbs [8330936873305655945, 8338153423386472167, 8348747454146687542, 8350966242841886479, 8351825816122139896, 8355820346160967254, 8359967600942727930, 8364477926490656835, 8371095509021881535, 8375004457543868063, 8379782209229347825, 8383879187123924528, 8394426587423314320, 8394940909757683132, 8397459779228370230, 8399255170047766086, 8409230287427558388, 8414412504775904539, 8419989515515722555, 8422231922236656372, 8430083466052987831, 8440844772903362293, 8445293203676797210, 8450990250163417983, 8453410605969122760, 8459621150154687111, 8462657765048594934, 8470184845559684871, 8471347695071315909, 8471554025300477393, 8476477977672092371, 8486622600233891077])
  | 7, 64 => (fromLimbs [8489815633541268927, 8491154297538640627, 8500499819959172571, 8500980899246520643, 8511505858340928359, 8516242988226663172, 8520164645555969931, 8525746307745594132, 8531710260679754485, 8534971558197527594, 8538965594315416670, 8551156665714123656, 8554185979164178629, 8559219105309856748, 8565623833557606636, 8575560403606955888, 8578298797447751888, 8584097123557393653, 8587500674686847654, 8590498574745351715, 8591351297552825164, 8592316295100067448, 8597869636274973193, 8604793024772585314, 8609402529705663350, 8612652729028196984, 8618557415708087302, 8620390194218078332, 8626762607131592418, 8633202536931381634, 8636157878158382659, 8637857066005664213])
  | 7, 65 => (fromLimbs [8640084792528054466, 8646566022732730079, 8650273309654916585, 8653042429690008123, 8668617329728604123, 8677064430890178185, 8678734851046505561, 8687841053592783698, 8695084335551642380, 8704271820355432238, 8708636391893355249, 8711083543999978483, 8723313317348390051, 8731548891371298361, 8740342793962060211, 8744862186184998567, 8751380447598362491, 8753570013337259467, 8755595708892657646, 8761551424078564458, 8770179738501425209, 8775772825303876118, 8786909417806795539, 8790903230586608308, 8793972693390717118, 8801440941440023355, 8809907730730684676, 8824012953090905752, 8835102331018282887, 8842299205853605232, 8856720679540049959, 8865215115535833074])
  | 7, 66 => (fromLimbs [8866401192231131636, 8872096842852976605, 8873267260096197530, 8874594061393538223, 8878664011058603108, 8905181912241244644, 8905688559471997149, 8912596275634654490, 8913261115097559039, 8924490427354531534, 8937995625599635726, 8943473225029282482, 8948236524150687132, 8952989180342542070, 8957867481507096514, 8970547659486811614, 8970892102980214611, 8972513818206781984, 8974252657191809321, 8981654754154407558, 8984134569488260935, 8988267500553876239, 9005723076576041766, 9015027461801151675, 9028100547683843806, 9031936846834451342, 9037473867133288755, 9041198707586800342, 9043488066890523247, 9050655667228492696, 9053112019156372109, 9056818142141955322])
  | 7, 67 => (fromLimbs [9058132758617031860, 9073372131513401655, 9090914538891844863, 9105909528150687123, 9114062853549566914, 9119544717879400408, 9130296601572164300, 9131951839019275272, 9136052892837596594, 9140136144016982717, 9155311178304781976, 9159846281518770013, 9162038325452862617, 9165098983573248509, 9171896409269584735, 9176467212252468583, 9180245632422392362, 9185826491453668741, 9190086575025989213, 9190277297344243384, 9211431523107359819, 9212802837448857325, 9215587123013025856, 9223255396279412126, 9226307279782556093, 9233254037197779505, 9240058639785423037, 9248074427446815475, 9254564831701171160, 9263357274002846430, 9282651353725938224, 9302741393969253538])
  | 7, 68 => (fromLimbs [9305833104707058385, 9314865365096395763, 9319587892093907793, 9332370685432919425, 9341193935535223474, 9351938981637866037, 9357227108584294147, 9360470874045286461, 9363123261164973037, 9369048864335649863, 9382954671361064521, 9392916577424021338, 9399681193868034460, 9404116821343781440, 9406256505332170092, 9412882505998715363, 9416005896412188127, 9419239693254796138, 9424356257730596893, 9426470098900590684, 9436795535288506612, 9438400272510947783, 9440305502823945782, 9448383009164185135, 9453885141445398159, 9456572493893071260, 9461899125219057989, 9467626305196339989, 9473834968186104276, 9478573639965301555, 9482127970217084006, 9489851068740794084])
  | 7, 69 => (fromLimbs [9498360837768944253, 9504832000572656976, 9508895795549902645, 9519278543981330407, 9524593355558796940, 9526921872079685155, 9542176212938955597, 9556580025718729805, 9570337420149976237, 9578100311547101557, 9582222350576981653, 9593232494946664580, 9601117475084292235, 9611467629010907780, 9628429635979977532, 9632788813040634833, 9640443217858256598, 9642025672789134008, 9653110274711569033, 9656523171691429345, 9659143569894253081, 9664727465466249311, 9674048897415049761, 9675657100675858105, 9682596191574351333, 9687583988636110922, 9694789500651682390, 9738527742496709729, 9739812612034108900, 9743380943878936016, 9754406077683208604, 9760005851752089663])
  | 7, 70 => (fromLimbs [9769370040100161983, 9771249569329739761, 9775109306115611141, 9775365277576873508, 9781784754742108779, 9787074788651731824, 9789440516768866606, 9793750529336517002, 9795546272343302380, 9808270280463388637, 9814457743496579998, 9829500153489156402, 9838598753943735897, 9850954606058911452, 9856400877995382247, 9867222967221580525, 9876882322902465989, 9882589947894704453, 9890772650869905211, 9891653037561527176, 9895971146142242708, 9898306843847663857, 9904400148311566499, 9911666923740215318, 9918068838783582611, 9926374515262965821, 9927979196649446122, 9934482077785081858, 9940497810843875621, 9945405687154090584, 9952987541384091346, 9971326033832713359])
  | 7, 71 => (fromLimbs [9972013370336978923, 9978457925815090939, 9988682623746578474, 10006582896388823191, 10018986482770939329, 10023669156766301747, 10030569206412641290, 10032572130051630552, 10033500916729741457, 10039993597316766285, 10041732590921400570, 10046978214870003478, 10057448305758136129, 10067956939681291250, 10085632834641902104, 10091522428808427527, 10104625046886806302, 10109397442748564786, 10110774941840075336, 10111475025804611132, 10125110099566517915, 10130165877372046259, 10133747519321027445, 10139084076317100666, 10140173138289757500, 10142046633089242102, 10147339493087279995, 10155391629056970147, 10162185863593484195, 10176291554103740288, 10182470302647692264, 10197316170641383361])
  | 7, 72 => (fromLimbs [10204804278620458654, 10212364365955716216, 10215600469196306373, 10234026278332346049, 10237338797629712319, 10242142752911221372, 10245270060334171358, 10257855091901242754, 10261723294069676631, 10264990793520089062, 10272763172498548372, 10285771181035523773, 10292040948528534550, 10297117389419406621, 10301940586154331163, 10304355392863332891, 10310720083424954072, 10317618019947309597, 10320828868779401968, 10327168751611283657, 10328273159502235435, 10333132330882663079, 10346195847578609070, 10347149184290154906, 10351382664835175788, 10363505137015329484, 10371975396640940973, 10374440823834237036, 10379689175086136090, 10388293270187554923, 10390847933916160261, 10402644499683850468])
  | 7, 73 => (fromLimbs [10428890915986652919, 10431838178380996966, 10436634114958022738, 10444673915781444896, 10448435392305455520, 10456174579775977056, 10458986597946002813, 10465862574300494373, 10469889419674049093, 10472606016553906348, 10475530502736462079, 10487492184224498313, 10500128776878599928, 10500848845325865962, 10505430145207729630, 10509726607153267149, 10510610953804624751, 10531149663508206134, 10534459885002196907, 10537712068599355840, 10552181937974751539, 10559258283144966805, 10563184402946777723, 10563681742979940539, 10567832180332267471, 10575932982575165128, 10584666098494111742, 10591702281422875057, 10600040780040970982, 10614608948335788190, 10614870576269798399, 10621663109998384447])
  | 7, 74 => (fromLimbs [10632254658266973375, 10637625450447221610, 10643210024625212591, 10653839003532691699, 10667469846752151042, 10671617788730859004, 10679800624848891666, 10681022293938206355, 10700847764192716883, 10704850609292879658, 10710208731319295410, 10717091966168692759, 10735964649469399656, 10748420539962832964, 10755346539804115557, 10757366523053179208, 10759527634632848914, 10763107618723752912, 10766682723732466292, 10783695424203456869, 10790356944249575303, 10791664401015371173, 10793891350148760379, 10798754013337941858, 10814069759343778186, 10816910583859152668, 10828668593703370393, 10834095516813457049, 10843696134522125610, 10847761784924725192, 10852699979408844841, 10857190591056543873])
  | 7, 75 => (fromLimbs [10862480066621094268, 10875466647567481790, 10886807087807283519, 10887917126402186665, 10896497277059151928, 10900901826152998382, 10904545457364163129, 10905257034661551482, 10911246714449494272, 10912582359084561387, 10914732681706337346, 10921719408086512733, 10922759567562755573, 10932397637386081303, 10943268599045470548, 10946681955585798404, 10953468789894507354, 10959693172465152975, 10968216891548100437, 10971940666849410716, 10974589313052090570, 10982004505370161121, 10996222925885455341, 11014600098813867787, 11024090434647842381, 11027560596425060136, 11036624154241530731, 11042532397155140735, 11044812208746939990, 11051015472963486288, 11064718033546545609, 11077931195495585918])
  | 7, 76 => (fromLimbs [11087873387657081877, 11096687296204814148, 11102267154509254126, 11105072279255878555, 11108766732815609272, 11133131120218667388, 11138343754523311466, 11142776671874729074, 11151418180435985754, 11177172728490888037, 11178914316258710283, 11181820325491688095, 11197601207865800990, 11201893104262027985, 11219597393249299435, 11224697675507121485, 11230676055235540287, 11234865473712075557, 11235036275971623519, 11243414176618387215, 11254909785438378531, 11276780927145830041, 11282201429277896616, 11287743766747943218, 11293578488410873527, 11308749635752595025, 11310554857753315954, 11323292996316433551, 11337808078814783657, 11362580883243217112, 11371446365763897863, 11379361797218263968])
  | 7, 77 => (fromLimbs [11384013500205187225, 11388116899075021006, 11405784354423594897, 11410409527398793503, 11424754563549702907, 11430981278289518594, 11432983836857323369, 11443481703298851027, 11450880948402471072, 11470083068581832596, 11471901433183380432, 11471994178707433358, 11481731651252069009, 11492162769606956856, 11497263051863246060, 11524352656140869778, 11538899598709699772, 11541603078761925532, 11551588053092514885, 11559538845013105944, 11580131456559569670, 11582967891619357767, 11584755439828722272, 11601796637405579157, 11608975207092976331, 11613238331501916725, 11613935945860679270, 11625724759211936807, 11627305165443871349, 11638270096691818306, 11641409180917400934, 11647212626627188649])
  | 7, 78 => (fromLimbs [11649729172521699731, 11659511252596962976, 11661988735764165844, 11665800094038285787, 11674419986027917309, 11681133092928589167, 11687180990997917017, 11706656610400252617, 11715857250688652502, 11746715169082818150, 11750072068279845808, 11757862932796625120, 11762277970200660296, 11768125830168693034, 11785901024769975672, 11796931742035925618, 11808470566817343430, 11813271266513946757, 11817933655378823118, 11827374221129640354, 11841891889197267085, 11847977432657086872, 11852922975830218221, 11880068874246780503, 11885068173234084803, 11889107632926861507, 11890783335892487430, 11893550029271040292, 11910637281781236182, 11921700915676446714, 11924944165743214671, 11930044327739152965])
  | 7, 79 => (fromLimbs [11936545310497831641, 11938562910041475567, 11951712463521981312, 11969138511644344663, 11977419608026172109, 11981641565173927855, 11999684190209929672, 12004289043694790429, 12010885769866413239, 12029896300141461831, 12045943938642901701, 12049292535667059171, 12052204832731865058, 12060296624132839113, 12061090312615873325, 12068405290462768344, 12071688818730580167, 12076911992885262751, 12086792848620020760, 12097288232568479922, 12104700869382698148, 12114966652972229497, 12121413081057281447, 12124403860060059045, 12124772587297510886, 12132206604456726774, 12139035366236566002, 12142909418148794710, 12158984823611132537, 12176059646486646927, 12184772099318730197, 12195308306933843007])
  | 7, 80 => (fromLimbs [12198254693155050535, 12205353423693944208, 12216728850737474771, 12234295924110915764, 12237926378364438452, 12246544238835202258, 12256048138174508739, 12269258465441768774, 12272180894337105414, 12278789156788750837, 12282188936937882701, 12295957575595265025, 12302432934580278728, 12313475205304341065, 12333312130239947446, 12350532634115519607, 12353699923389676728, 12359082088643022918, 12367676923795579077, 12373845484675503199, 12380419980096615055, 12397116828671012918, 12434126231152872535, 12440546794949843992, 12444450353287541887, 12449491214669970558, 12468604858519852102, 12498216828375684180, 12512166929405447594, 12523800926366477642, 12540332865376281019, 12542891501951068553])
  | 7, 81 => (fromLimbs [12544798205438069913, 12556308417145294957, 12566393520050333504, 12570759259818762549, 12574627294481195514, 12582973700133924805, 12585596778397071530, 12587266498473194225, 12598858327443145172, 12606805863779187268, 12613004618281657422, 12614408973803366716, 12622400963049491022, 12638085054039533516, 12641108320177426771, 12651681906891316269, 12658436614844442316, 12659225604632918377, 12661266512962882096, 12672265082395943212, 12674110836002714115, 12681309991465293451, 12702078426089725023, 12729276766058603153, 12736970864964169720, 12745059155967563778, 12751933143752932873, 12758685386393779651, 12775756554252896922, 12779154225574547726, 12782901197994375571, 12795849158592828919])
  | 7, 82 => (fromLimbs [12805302098147315824, 12812352102281514938, 12824125299133774765, 12831359389860377728, 12836662686630333628, 12851699830991377097, 12856150847337187561, 12856311556424255097, 12867630878310984286, 12875999218361391575, 12883661263926004616, 12891025333249253853, 12902968185602046721, 12915202511616468833, 12920061103178097573, 12935847586188297421, 12949850957694635955, 12957680472623737479, 12971409876753958358, 12984283469995700040, 13014874112575452031, 13034025526370219823, 13067357247146535572, 13075289811225765038, 13081584081504182939, 13090356277330725530, 13097261274779062739, 13106959414015884406, 13114279013247279830, 13117341543973593037, 13126906410373922628, 13129501927831413019])
  | 7, 83 => (fromLimbs [13129884961604994048, 13140133956166057506, 13148094729590893490, 13154848252132291449, 13159948534388148985, 13178326205529691008, 13189310172074048086, 13224170016441148620, 13230482639118065759, 13242020780998032213, 13265635924238958784, 13295167161595582081, 13302156868685514809, 13309651152828013692, 13310808573500408341, 13318204932386468628, 13330291399857935739, 13340660138105925576, 13352340671038191808, 13362517879515400111, 13368244707305536123, 13375647014723554962, 13400462944919515153, 13416835175575945773, 13434295042269749560, 13447803229814763123, 13453948894227846677, 13458680694057689492, 13478122718224205832, 13491203135617902193, 13499275170170913913, 13501623456426079940])
  | 7, 84 => (fromLimbs [13510916313956436078, 13525674745006268729, 13527863834004913018, 13529323753519023255, 13539763985793853712, 13545936639779181171, 13558631064164894644, 13603198316303484852, 13625737338314367286, 13636472737921968911, 13659195245223847687, 13665891799323256032, 13671524112063110306, 13679684300818381831, 13690166198570584187, 13711536564271133038, 13718543412575397227, 13724331843080911418, 13734650944392237527, 13748093994463350676, 13754724878509771321, 13786521376103803043, 13801994116053420344, 13818946120045572040, 13825384434940026617, 13844389424707539753, 13858552328479076830, 13876110163379992912, 13881640990338625906, 13902644849299645493, 13903814738262046766, 13911053214151381970])
  | 7, 85 => (fromLimbs [13925690260833814294, 13930235311193362448, 13935120441357292952, 13938269893631557252, 13959010668663739805, 13963391058566688865, 13986526518387769223, 14003818331602421844, 14018253484757886815, 14026252595061563103, 14037669825023521667, 14059399705252885695, 14069884076910551548, 14077334655465663103, 14081741304797126319, 14099183527765349805, 14111009642909971754, 14113017321078906007, 14116050508588126104, 14138376306942924217, 14167616440001196054, 14172831715716697011, 14178660759432171143, 14185758051156140716, 14195727713928530674, 14203336214137260171, 14209633069985881556, 14218970874349794452, 14240873996380934126, 14254458982239040905, 14261505073658505427, 14273023909661023862])
  | 7, 86 => (fromLimbs [14279163170276161485, 14282461468937073014, 14298728292499825568, 14306475661885332655, 14312012884048876367, 14328391020279208129, 14330991425411982305, 14337690298789418131, 14353138127923225867, 14357698090410814492, 14378110351983225428, 14401245940650963803, 14410754495740439374, 14418242603719085172, 14429435275608003313, 14449049218725246981, 14453814965981999268, 14456951949966015375, 14464090834153320748, 14499324001368757750, 14506388084411246755, 14523625012238361978, 14527180527902464153, 14550922484349724818, 14567325239332105850, 14577070013324912376, 14596209195051685609, 14605364184136044043, 14612279648420065293, 14655582006924911017, 14662961744287714312, 14683899336199379374])
  | 7, 87 => (fromLimbs [14715723270048056589, 14725370432315984255, 14744100484048333792, 14787528002198072107, 14800435057529108474, 14808776352172977659, 14814312775471667011, 14814566766953871753, 14835912689991801250, 14839221184908102822, 14845962853339883668, 14865386830053471593, 14871999327346306549, 14874679481429878173, 14888896630635079952, 14903148307082860023, 14928875410299137624, 14936233574045109701, 14946374571652673160, 14988180907146823501, 15015657079960328926, 15038025896709472158, 15063319684973709780, 15066997061743400751, 15090376604551319051, 15100361157980119922, 15142551570920460483, 15156838955731515705, 15171965894976757139, 15188360227530924844, 15188727838078994896, 15203177027185814303])
  | 7, 88 => (fromLimbs [15228428209369916773, 15253239174587271716, 15268301590540666127, 15275943681688945675, 15284781929816655614, 15292683505707563083, 15302545601024396928, 15306690351840840019, 15320499719670965733, 15325439357266126929, 15331988151602553357, 15342485279307354761, 15354220951029800891, 15365415680211159427, 15411518868491831585, 15464886242341363359, 15472374350319254631, 15510120210844616009, 15517384022748701214, 15526674698437659695, 15543858518995269961, 15548913424921357661, 15560357391054519153, 15566822261728858664, 15569303739214739706, 15630976686449518565, 15638836923290572562, 15643135756058682831, 15662483995320648397, 15679350701262969452, 15699810598320149917, 15716338392687919601])
  | 7, 89 => (fromLimbs [15760355863249231929, 15791790505556931461, 15815622669201854168, 15822145994382622686, 15852386678727159477, 15854159800146615366, 15858544626748514650, 15877028490958114451, 15890126796889320214, 15897047801680949201, 15902757183312816214, 15905055175500739742, 15910895231512532715, 15927424696621825484, 15932422415059596678, 15950674625909065659, 15964431827070031633, 16007324407033636210, 16024594874267951887, 16041725798009817571, 16093536710066971391, 16112145145507794820, 16124504764307930369, 16149562483987697040, 16166051477620827125, 16210102049494002917, 16231268253920911653, 16248129470896376957, 16260210526709779532, 16266125920744133587, 16289713567601768698, 16310731449635420132])
  | 7, 90 => (fromLimbs [16318240577184177134, 16342042985296337698, 16394598764932627555, 16432060191258480994, 16460405961809471447, 16499205656983666313, 16545546305422959873, 16564198364846084036, 16589533449220084961, 16604846472214255387, 16615276327852011410, 16642445466339235016, 16659904216342312929, 16665641588276736567, 16678250757562965944, 16687558488565684906, 16753942344907591163, 16764216207343951735, 16791264309355389555, 16820806739393488175, 16841179740676297569, 16867560383297454923, 16891305633984541767, 16922408606035383514, 16936452302988759309, 16999862049110678273, 17021692882546374926, 17035805475072418011, 17063864316030286538, 17068732025811581714, 17078726620870339961, 17137823081647546756])
  | 7, 91 => (fromLimbs [17148916806093638732, 17159321488923770682, 17225959061870702370, 17258577925454338390, 17315661373722960862, 17364384616612433675, 17373006471410476348, 17415310331616873405, 17432594499795110987, 17460809179348562458, 17506498745098672287, 17537007422530276503, 17561510893859562720, 17576856893616447274, 17605153181844363740, 17634006772143433474, 17672907639576676122, 17730433095815759012, 17780310516667140577, 17856209950380477998, 17884801539089771013, 17905897988957735734, 17942498931466886637, 18017351999474126026, 18056095928794271187, 18083572775924172019, 18109396953991546704, 18188516835778327690, 18312621784143308439, 18364762777319640291, 18395606298985515625, 4286540927])
  | 8, 0 => (fromLimbs [44169851697055783, 81721532465661751, 113625442894915082, 126328590363774221, 236094747451049285, 280756402967351147, 318898495709160769, 352807314060647261, 414463983381130682, 534050742099776014, 545157836773890762, 572186005841611014, 633646579838984120, 659787150971601549, 708923801637762851, 743432455126128649, 786746839539289595, 798744792028114962, 832508814138817431, 865850748350355949, 906631939574456117, 923973956665882777, 926148636047599263, 1000353404501634601, 1059113964494073366, 1067691675617164806, 1123381248079450494, 1196138750011936232, 1220163908013114445, 1233243444936625607, 1260954891763880929, 1309360745153014810])
  | 8, 1 => (fromLimbs [1342132775859353581, 1384301464859248037, 1457421234386270370, 1474184126682859464, 1526785729331663572, 1620939748998317831, 1641709175775911129, 1667300893034244014, 1689968154173858951, 1751180985860654496, 1770555385777204500, 1808077839286492168, 1843550103040100369, 1892679937600534980, 1896623872926635407, 1933138778640871412, 1969395810235208718, 2057350285128042211, 2093154738841448629, 2134979705905017573, 2143483045374837369, 2210918588890597455, 2256407137295591550, 2287375191536758214, 2300003271565817967, 2425472331578411189, 2437679857018357570, 2451498613648014368, 2452942938138329417, 2465922685791829197, 2500501896990697421, 2563531723192727275])
  | 8, 2 => (fromLimbs [2581856076613730081, 2606023840412948141, 2631027911654469735, 2646496820491805679, 2649868837973164380, 2686176842230019807, 2754485608438040665, 2794285683109660969, 2846718351813607775, 2871394407810239178, 2928954614626485631, 2971779291172048279, 3070532447720211350, 3132830536051108276, 3223357726442492062, 3392762927531939229, 3454578854246485148, 3492960902507212526, 3505630360249502309, 3513407626902323528, 3631580911881105091, 3659576148678712954, 3707603585385335756, 3729201494166882633, 3800093116257025752, 3853049719440489049, 3866396600902321263, 3931480486612325246, 4008715921447989900, 4038350482836326602, 4062492597089080571, 4163960417790071321])
  | 8, 3 => (fromLimbs [4222124342397019842, 4281677100511915062, 4293364041540620604, 4357746121013776529, 4398809233893087306, 4439662945638614427, 4441579957052742789, 4471407907929849892, 4562743415442714515, 4583208208770022820, 4607649295699551294, 4656216944800699655, 4692088593277869193, 4705244876972088970, 4776995887662642342, 4829961110844629243, 4858057872074699841, 4885006090328394686, 4894986473340420502, 4914326148436840164, 5011206076488462800, 5031063535665639779, 5136730636079298808, 5165278282988557753, 5200750546738254696, 5264167929311858504, 5324701752453223961, 5340344044823026144, 5373798266647710661, 5443528319142449056, 5467947020704192256, 5568537237851630838])
  | 8, 4 => (fromLimbs [5634289137018205417, 5759376623560419708, 5795633655164002450, 5817066920660713693, 5846763140592055031, 5904342374120405877, 5958883618363229531, 6041934271401898415, 6051745149244538744, 6167470603495323917, 6196325804434497750, 6214242483851350143, 6228574785426473967, 6255486195813174862, 6369548088975769036, 6431857485959077339, 6512127637316731521, 6592053435354688433, 6598226149481552724, 6772777563178180764, 6839891568292731491, 6938846901857015207, 6998424871424909355, 7034457989195462021, 7040098230447689357, 7065426043439297542, 7165624018404598732, 7266243866529898724, 7303683409999421461, 7428323043124648499, 7465597226056027788, 7526678374057171306])
  | 8, 5 => (fromLimbs [7606666397591200473, 7675944829974509870, 7778511668394577272, 7824681999892081702, 7842014168628876601, 7872982222865743163, 7903129508858746315, 7979666371544102956, 8026891418177863290, 8065712901724730825, 8093421230406846932, 8154380349787478376, 8200182155926576708, 8303814549947021116, 8327614557186506020, 8356221277058313017, 8371095509021268059, 8402063563259741619, 8438915009733576527, 8471564277387380184, 8521938578710182832, 8535416813160335640, 8618557415695027950, 8789909327891122929, 8856720679531952106, 8898144951917448945, 8951557392858648846, 9031936846816405442, 9159846281514182268, 9250107591936353885, 9305833104701823545, 9354687825123537907])
  | 8, 6 => (fromLimbs [9446741356698179126, 9482127970214255486, 9609681618391313197, 9675657100668132163, 9775140113913973183, 9856400877993309916, 10128744049904295364, 10182470302638279996, 10246988236220278023, 10302206174045711542, 10342485575653042459, 10374440823828058702, 10520370279129795425, 10594730546893030774, 10705863023263772668, 10760343953296501425, 10783589368575253970, 10820216098059426558, 10915727542154960297, 10943268599044222394, 11097658856443508491, 11133131120218667388, 11243414176605109079, 11412390125765349389, 11500821887531306522, 11551588053092514885, 11592695992540621459, 11648922809586343698, 11746715169066725373, 11793886081941761673, 11827374221124615672, 11981846929002847822])
  | 8, 7 => (fromLimbs [12063311927397451888, 12302432934553190585, 12442128047270121542, 12582973700124980812, 12658436614836259406, 12698774771599637671, 12799006702572695544, 13239029662603987177, 13331903704806800807, 13447803229815047726, 13555012652990154862, 13804711297004618955, 13874150584546259422, 13985224438909641525, 14363010917695059301, 14464090834141530332, 14597572267347580649, 14654046513155583319, 14806056546918288392, 14871999327333974778, 15464886242311033481, 15642943036546090313, 15791790505540167295, 15993967582729086322, 16248129470842892476, 16525463742692757858, 16916486610582642616, 16959378765406306746, 17063864316021417078, 17468786342362061945, 18126136593272343350])
  | 9, 0 => (fromLimbs [2606023840186154013, 11827374219276026991, 13846442255803290672])
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => (fromLimbs [9223372102441124391, 5089386733653458947, 8935141661374152706, 1801459651217195008, 9925933578984620032, 2485988197447585808, 43910096372323332, 13990150844794535936, 1477834475434132808, 10092725094611889472, 92345782593712128, 31885837208340, 4617457629839492480, 1649267442665, 694308474952, 60])
  | 5, 1 => (fromLimbs [1909571405733691423, 2305843027153784970, 10376293542132711426, 2921148014020001792, 4863887597878902784, 22518041705185840, 37154696942583808, 1407374888796160, 3783657024487751680, 297946348261552450, 153931627959124, 27487790706688, 15145757279451615744, 2236068020520, 849321192849608, 74])
  | 5, 2 => (fromLimbs [9224604085355823655, 10376293559715377219, 8646911288712102928, 2810246168653594624, 9951407240257030338, 139612791621370420, 5198279869909172224, 15133502122850292737, 2181431070082312, 10169215919533080576, 2614511107502572624, 40682223971028, 157698554725405568, 6054001663524471808, 154623412299, 1155662])
  | 5, 3 => (fromLimbs [9223372081951932447, 1152921520176103427, 11529215050766090242, 173952240297705800, 576460752563470336, 2348804339870466048, 316705537167478925, 5920063076791091203, 492581210080512, 297948547284770816, 136339441902164, 31379327029760, 8521215118848, 1649267442656, 9856108130730096, 1779573838])
  | 5, 4 => (fromLimbs [13835058076757000225, 5764607541511196809, 9799832793990037505, 2810246168049614848, 9925933578936729666, 2328362210519241264, 5232056867111063693, 7036874421867521])
  | 6, 0 => (fromLimbs [4611686089294348320, 9558899301002772487, 6172748512247450658, 1008806317571178496, 558446354079154176, 112589990755565568, 6755412480622592, 7036874420781056, 2322168558911488, 605453088514048, 61572651198464, 36337759786376192, 3848290699776, 824633721248, 1441513197734596928, 29])
  | 6, 1 => (fromLimbs [4611686037843395111, 1152921520712974344, 7205766036430258177, 1224979933177053184, 576460752563470336, 112589990753468416, 290482206169104384, 13909648924114288675, 3767853175995006976, 439804651429890, 92358976792576, 23124928555400192, 9070970932405, 6092282260357121056, 286371239428348, 62])
  | 6, 2 => (fromLimbs [13835093808737419298, 9223380991861587976, 8070527537790320641, 648518347482202112, 4701758011092239489, 2485986994318999576, 32651097313334276, 844424930525184, 3783695076833853440, 87960930480450, 131941395400704, 36283883734528, 2748818949248, 962091163808, 618475290864, 4])
  | 6, 3 => (fromLimbs [4611721814832324869, 6386414630243139590, 576460756598390785, 2449958198363291648, 450360171084906496, 1193471580494102528, 41658608092971084, 9288674231844864, 4630685579356372992, 369435907186690, 105553116301312, 31885837221376, 85642610030446336, 2021453481184, 9856692246349896, 177341518])
  | 6, 4 => (fromLimbs [6522488877184188441, 9223372050276548615, 2594073389598508322, 2089670227401900676, 457819225755484225, 148618787772432384, 5232056867110780928, 9652065039733761, 2040693581971456, 598139159617536, 37194279344474112, 22843453578686464, 5771514655079924480, 1443109012137, 9856262749552840, 62])
  | 6, 5 => (fromLimbs [11134174897759059993, 10376460807352352771, 4035225268003012609, 2882303762523755268, 612489549532104897, 153122387395608576, 25896000791511040, 1308015323874590720, 3477060388120605961, 554875553357826, 39582418651136, 23089773694464, 5850327453676934144, 2167348543785, 6135038061345771832, 16827472])
  | 6, 6 => (fromLimbs [9223372104584417832, 5764607538603491330, 9799832791037247489, 72057595279441920, 9953694190363738112, 132469204957876240, 37154709965897728, 16295993784218288128, 1459538601947955328, 299067163009024, 74766790764544, 27312968356217344, 10170482558464, 999269352672, 223338299656, 1249936462])
  | 6, 7 => (fromLimbs [4611686091441831941, 16618293916466151431, 10664523920968777729, 2831216758927392768, 18014675612811330, 2485987046403866624, 3378009103552517, 5910978843246592, 2111081258582016, 580546873065472, 127543348879360, 9613030455380480, 5769262855266241173, 2748797428393, 584115552456, 16976])
  | 6, 8 => (fromLimbs [50549772839, 5764607534308524038, 11240984672735331600, 2894126966021358344, 234187180900092113, 94575592235597824, 5232056867114975232, 4785074607363586, 985162419142656, 449292674310144, 155203585259520, 293734912, 5922384967718930176, 39426837704606769, 10736872455554765112, 66098])
  | 6, 9 => (fromLimbs [13835076281865671207, 8070461681534252169, 10099962154270886946, 648518347180212224, 720575940659576914, 76561193684172800, 9521735525207638016, 2533274790789121, 4631178160565420032, 5269904948413661186, 145135534936144, 23090843694939648, 11340088050979125, 962072674464, 14712135594541224, 64])
  | 6, 10 => (fromLimbs [13835058115411705877, 10376293553809653765, 864691132956673312, 2666131539091259392, 5314247560473346048, 1328561890149793812, 34902897128374277, 5910975623331840, 4630685579355652096, 211106232786946, 109951162816512, 40681930242560, 3996507505280, 6054001663524471712, 9927078170329139, 20])
  | 6, 11 => (fromLimbs [1232022425092647, 5764607530550427656, 7205759405671841794, 2615043839408209920, 594477798987399168, 130604389246173184, 15762598712573952, 5919700235206393856, 1477743628203264, 439804651282432, 112323168585728, 9269013864035401216, 4621970998443971584, 1443127894477, 505329946936, 1778426890])
  | 6, 12 => (fromLimbs [4611686069967569157, 8070450549964668935, 8370579897379456034, 1801439851115970560, 4783561818142408704, 9007320132485140, 9844350119028195328, 8725724280260098, 1191765052610347008, 442695604832592, 109951162820608, 23124928555392512, 4694028169355756197, 1717986919405, 515396075768, 1147420])
  | 6, 13 => (fromLimbs [70866960421, 4611686034689757322, 6052841233288527873, 360287971296935936, 594479997725442145, 2483921116196765696, 620370848687739918, 4022565509993729, 3767753669505679360, 1301698621984677889, 23811341699072, 11315100012544, 3652872377216, 6074267861865997536, 426772244238660, 26])
  | 6, 14 => (fromLimbs [13835058124001640476, 1488607098966114311, 6052915454484152321, 1729382258051121152, 36028797295788032, 115026543966683136, 5233182784333807616, 281474978485283, 2131403978473472, 545357767622656, 2595327009648361472, 26388279083520, 5772436049920, 1924155318432, 326417514520, 28])
  | 6, 15 => (fromLimbs [1910802860904325381, 8070450549964668931, 11240984674882850066, 2882303762624545672, 612489549532102656, 162129586620989440, 34902897127325696, 3940649677619200, 2251799814340608, 605453088514048, 131941395384320, 34084860468224, 9345848841216, 2553615755510848, 1518566972609139000, 66])
  | 6, 16 => (fromLimbs [11710600399118409993, 9223372054571515905, 8358680910949777409, 1009089184419282944, 522417556875640832, 130605016877629440, 9521735512187469824, 1840658236047363, 985162418946048, 10092654725867757568, 74766790760448, 23089765288448, 11331841713768192, 343597384480, 10736872452735893744, 62])
  | 6, 17 => (fromLimbs [4612926903198679065, 13421772807, 8935141664058507266, 360307357839785984, 558446354121097409, 1328561890103656448, 15762899480346628, 10977524095778816, 1461526399918702592, 725238625734025216, 2523163681466949632, 635580713001046016, 5769262694207652549, 343597384137, 429496729832, 2315297802])
  | 6, 18 => (fromLimbs [4611686072114479118, 1152921522860457992, 11612534461907861506, 2666130979839672968, 532163769913049088, 144115188140867584, 19140298432577536, 4757209690634452992, 595108469511628096, 369436244893696, 2524443513001650176, 34084860474133, 7971468776320, 1649267442848, 1451083339795529840, 51])
  | 6, 19 => (fromLimbs [4611686048492232965, 8070450544595959814, 1441151882525445410, 2377901300363043656, 529876820078624768, 40533599818088448, 28147497687318528, 8314582695804928, 351843721936896, 439804651372544, 109951162834944, 32341124992512, 8246337212288, 20284408984503200, 9927060990460088, 58])
  | 6, 20 => (fromLimbs [9223372089283613223, 11000350248924086273, 8358680910278724880, 1008806317638287360, 4701760624579837952, 153122387374637064, 28147497687318528, 9570154615537664, 1477834475434147840, 175921860700480, 92499714221576192, 27347053239737620, 157697731168637952, 39425532034548800, 9856383008637168, 58])
  | 6, 21 => (fromLimbs [54202708466376969, 5764607538066620425, 11529215050631872514, 1080863911618871560, 4773815605289549824, 140913531630387208, 1125930126278656, 13990150767450390528, 1759218605196680, 562950291382272, 171523814000640, 40681942944256, 3848290700288, 583250787976448, 537542168888, 54])
  | 6, 22 => (fromLimbs [4611686048492732686, 308008210923529, 4035225270553149442, 2810246167948951552, 594475359164252226, 180144037255184384, 41658326754787328, 16214517768774090752, 1477570465002422272, 437535259110960448, 109951280760832, 36283883734016, 6951943607296, 1580547965600, 532643516728, 1147402])
  | 6, 23 => (fromLimbs [15745860916186447903, 14987992894151852039, 7497375250200395777, 2017612634202832896, 4647715229986193408, 1329872560629744176, 45035996291530756, 13908523024206921728, 1829587349176328, 53500533080064, 110131602866176, 630790920366726144, 2748779073280, 39708312681316896, 103079807296, 80])
  | 6, 24 => (fromLimbs [9223372103510954535, 14992505446101680131, 9054489873561419777, 1008806317101416448, 4701762823661813760, 1334376143077244952, 9555840172717768717, 5911255985905598465, 2325475888840488192, 228698418847745, 11168098830336, 34084873195520, 20339040968511360, 2267742732960, 240522758312, 1249936462])
  | 6, 25 => (fromLimbs [15177167111874724101, 9223380975218589703, 11324304085890369042, 2377900604224700416, 594475151056175104, 2481483394741960704, 621496748590321666, 11603805990093491475, 2603653206802432, 369453499389550592, 91374535954217552, 6597069779456, 5922384967718932608, 990527505669, 326417514696, 1242145870])
  | 6, 26 => (fromLimbs [9223372090541867008, 14988296364192956419, 7205759408758849537, 648518347582865408, 9925933579009786049, 131344473344262180, 37480163393929216, 10414574141964288, 3497537691862499328, 369435907106130, 83743944554496, 31886139333632, 2321757340589656704, 2130303779776, 635659880616, 68])
  | 6, 27 => (fromLimbs [62277025820, 2305843028004182090, 864691130334183426, 1945555039594479616, 601969598488641536, 1175439502804516864, 9521735512179081230, 844424933670915, 3767824038249529344, 586154046813978626, 43980465174564, 4630306247856508416, 2748779069605, 2061584303072, 584115552488, 62])
  | 6, 28 => (fromLimbs [4611686040795628072, 16140901080354526337, 7205759408221978624, 2233785415880409088, 383544981949775872, 139611588496719872, 16372029074178048, 16296275251641712640, 1479925058800910464, 369438459210048, 128823283759104, 4657327845608014848, 10720242599093, 3960921919587072, 9856108869095744, 49682])
  | 6, 29 => (fromLimbs [4665818358150119685, 16609583585350909957, 2594082219710480384, 1008806317379551560, 9320903292714221568, 148618787710648884, 9521735512184324096, 9288677491343362, 1759218605391872, 436937193844703232, 109951162828800, 4621300148100668416, 2321757065636216981, 2336462209824, 1595198527871385832, 82442])
  | 6, 30 => (fromLimbs [4611686063524544533, 17293822578229510149, 1441151886127267841, 2810246168738800456, 9925933578967842897, 63050394861654052, 4943826503967703040, 9007199259197475, 1759218605522944, 299071862644736, 2523150487327393792, 10995116292608, 6871947677696, 2287607629056, 301318967608, 58])
  | 6, 31 => (fromLimbs [4611686084999381011, 8070758535627016258, 9511602414890780194, 360289903092695040, 604186213645025361, 45035996345008128, 23643898054705152, 10531397839375826944, 1759237940872452, 869287808752476160, 254624902760433664, 36283883732490, 9071044362880, 5786319057981031648, 1586120959872467116, 68])
  | 6, 32 => (fromLimbs [13835093875309412389, 5764607534598983817, 4035225271090020354, 2161727822178025472, 522417556850475008, 151047721715761152, 43910096386260992, 77968573951770624, 985162419535881, 369999581129539584, 109951162829904, 9241992266279686656, 7971468771973, 2680059593152, 9856383013226664, 50])
  | 6, 33 => (fromLimbs [4611739430640680991, 8548151247474143297, 1441151882709994786, 29837053228482888, 612489723604107264, 166633186265137152, 298363475326402560, 6992119896472682497, 985162419601408, 545426961137664, 2541332011604303872, 23089744200704, 15844074298872704, 1427715848667360, 10208535967303752, 66066])
  | 6, 34 => (fromLimbs [9223372120606638094, 8070472681394274307, 9799909790578921506, 1008806317772505088, 252201579443126272, 94575592243986432, 293859897297600512, 8162774329458723, 985162418946048, 545357767516160, 127543366133760, 2199023257088, 8521215119488, 21410053878333600, 635655358504, 10])
  | 6, 35 => (fromLimbs [4611686089294938389, 1152930442970660870, 7205759408356196354, 648518346374905856, 563688967299727442, 2346375405929234432, 5233510430349086725, 11258999072920579, 703687441973248, 369435907194880, 171523831244800, 18691697688064, 5769262580388335360, 2199024574641, 507510919480, 6])
  | 6, 36 => (fromLimbs [4611686049385562663, 10376293561325846533, 11240984670722067984, 1513209475515023688, 4701758010999963648, 29360688, 34902897123131392, 3940649678012416, 3785838436759273472, 686095256006978, 140737488398336, 35184372103680, 5769262580388331520, 1717986919081, 9856709426151512, 2315297810])
  | 6, 37 => (fromLimbs [4611686072114479138, 10376298081778925574, 11241061671298400257, 2810246167962845512, 558446354007146626, 1328561890118336512, 5194244671097798797, 4788380727448611, 2404083400146944, 14997672854536118272, 74480917665600084, 23392833261205, 5769262580388335360, 1717986919345, 360844824896, 46])
  | 6, 38 => (fromLimbs [4611686048492159013, 17293822578229515330, 11241061671298400257, 360316704839172424, 720576011573395681, 96449195503779840, 5233182767011856384, 8725724282131457, 3497608060606775296, 246290604740946, 92359614820352, 34084873179648, 8521215118464, 5766050700765168288, 566935683186, 1147472])
  | 6, 39 => (fromLimbs [9223372043297226786, 10853686376788918280, 4035225269014924576, 1369094287962144768, 594475151098118144, 130604441354108928, 9517231912545419264, 4785074607226882, 351843722100736, 228700970885120, 145135552186368, 37838672645632, 3848293352064, 1717988500704, 360777451592, 176817230])
  | 6, 40 => (fromLimbs [9223372096984317992, 8070620015415525379, 9799832793374786594, 432345564328230912, 9925933578842013696, 130604389230264900, 37154696943108096, 13990150767452880896, 2624149874021188, 10097756459820621824, 92499714221620308, 3298534896340, 9080041900084864, 583222217417984, 9856176850206992, 28])
  | 6, 41 => (fromLimbs [4611686089294348302, 13835080185638043718, 10664523917747552257, 2882303762758631424, 252201579216980162, 148618787780820992, 5232056867098722304, 16224299573438239745, 2603643535196160, 369436244901888, 110509714684561408, 31885837212674, 2473901166848, 2680059593408, 503215952184, 50])
  | 6, 42 => (fromLimbs [9223372103426768930, 17293822573934542851, 11240984673943289857, 2263763068478882312, 576460752513138688, 1175439580671770624, 304461375679758338, 75998243715153956, 2322168558977033, 436937124785184768, 2523163681466904576, 40681930232832, 6985766998912, 1992865490176, 34359738600, 68])
  | 6, 43 => (fromLimbs [9223495742650318881, 8261871404413091843, 2594073387300291618, 1008806317336297472, 252201579325685760, 2481483394752446464, 293859875703443461, 8162776510758931, 2533293589561344, 297923670662340608, 39582435912276, 23545315086336, 5771514380202020736, 1649277019393, 635655159816, 58])
  | 6, 44 => (fromLimbs [4611686091441831961, 8070463884764381191, 4035225269501430050, 2810246168318050304, 612489549608992898, 2485986994335776768, 35228363580527620, 4766778730596794368, 422212466189632, 519656855117824, 109951162836992, 635333003194796544, 2324642459029120, 5766052762349470304, 206158563562, 42])
  | 6, 45 => (fromLimbs [1342214609708253213, 8261888996601247882, 8646916821742783522, 1945555039728697344, 522422369403273216, 1175439502796128256, 15762598704709642, 7189232008429568, 1759218604900352, 105553116520448, 2524439114955139072, 5497558158101, 10170482561152, 2835090732220576, 498216206608, 38])
  | 6, 46 => (fromLimbs [13835058118448402949, 16140923194851721216, 9511602416227713024, 2377900603352285184, 4701758011234844672, 76561211465924664, 37764127304187904, 8842275263217664, 2040693581971456, 545357767614464, 101155069784064, 3755957571584, 8796095157120, 39424707400827328, 257698038056, 1779573838])
  | 6, 47 => (fromLimbs [6521257426308562965, 8083983617715339270, 7205759404234245410, 2840223820743180288, 9925933579034951745, 139805146600218680, 31573730810920960, 77968568549507072, 1191765051393966089, 10092601949309373776, 146538511703502848, 24509239546068, 15834341836887040, 1443109281952, 51539607632, 74])
  | 6, 48 => (fromLimbs [4665888729041207333, 16140901069327695878, 11529215050229219329, 2882303762231525640, 252206529199997153, 2485988240469786624, 15762598701716484, 7997852484501504, 1477743628746752, 550479923044352, 8796093075456, 653627777169359872, 5769262855273616309, 1992864826445, 15286422870054404296, 46])
  | 6, 49 => (fromLimbs [13835058121854156833, 3458764527242313728, 4035225269479407617, 2119526521767985152, 450360136758722689, 22517998208155648, 35063445426012160, 11376099272032256, 1477743628320768, 439804651372544, 92499714221608960, 9305043760565985940, 4698531883336668034, 2579817317601, 154618822856, 185705550])
  | 6, 50 => (fromLimbs [4611686029164826919, 9223372051887161352, 1489010397334732802, 2233785416215962372, 216172782390607872, 2481483394725183488, 32651097314711565, 10977524094992384, 633318698090496, 87960930394112, 43980465186816, 3298828636160, 11545129102490996992, 1717986919200, 601295421632, 68])
  | 6, 51 => (fromLimbs [9223372081960395303, 17293822587356315650, 4155135879179927553, 1801439851317297152, 9320938442718183424, 148618787781952052, 621824433395859456, 4785074607363363, 1477743628189696, 598134325649408, 2523313215048282112, 18323361276902912, 5769262728638698496, 618475291629, 584120273064, 20])
  | 6, 52 => (fromLimbs [5953795003167326759, 17293822580376993799, 9511602415825059841, 2666130980510629888, 9925933578842013696, 1333065489767546900, 14636698805207050, 7036949613903872, 2040693858140160, 439804651388928, 149533581453312, 9332654696578048, 5336499557248, 412316860800, 532777603392, 36])
  | 6, 53 => (fromLimbs [4611686044197191701, 5764607528402944006, 8935141664058544145, 1513209475366912000, 216173128185809089, 139611640608849920, 35512035432726528, 7036874418552832, 1748029974118531072, 369438459207680, 151354732525568, 34542576750592, 10170482558720, 4040329748855915552, 567642820928, 50])
  | 6, 54 => (fromLimbs [4611686048492158997, 3936157365253963785, 4899916396860801024, 381119061100068864, 523196427946426368, 62914560, 620370865999577088, 76149979068667137, 1196268651839497, 607656675180544, 74766790717440, 2199023275520, 5772436049792, 1168231105696, 532575944952, 49674])
  | 6, 55 => (fromLimbs [9223372103426768933, 5764607532161040387, 4899916397397671938, 2810246168318050304, 5314247560392952066, 2487288860181004312, 38606061153505285, 7189232012361728, 1477744308518912, 297923670662455296, 109951162846032, 37383395351552, 4617457629839493504, 1733360839735378381, 532575944952, 28])
  | 6, 56 => (fromLimbs [4611686039902224395, 8070450548354056198, 11360898581580219426, 2305843010455208836, 252206391685545984, 94575592239792128, 38280596839989248, 10414578470092800, 1337006140489728, 598134325682176, 69632])
  | 7, 0 => (fromLimbs [13835058126149697831, 1152952449309343753, 11529222782244093954, 2882303762355987268, 4773815605130166369, 1333065489772970032, 621496748589711569, 6755399441454356, 3785768068014309376, 527765581474112, 235484604344092672, 6597069782528, 8521215119488, 1425310666982368, 848908875989288, 36])
  | 7, 1 => (fromLimbs [9223390189534052383, 1153082192218292232, 6052837903749349378, 1840293999055732736, 524986329805619200, 1193453901303513088, 333266675359547532, 2460935724104286228, 1225406800958784, 52781258170368, 127543450091520, 29686813957120, 825716970496, 2130303779616, 145221434212600, 66])
  | 7, 2 => (fromLimbs [13835173040146612261, 8070450539764121606, 11240984675307751970, 2810246167546299204, 378302714774618258, 2481483394733572096, 9556638718672654341, 9306688629965193217, 985163233492996, 211106436276224, 22711804966912, 37383395347456, 3298534887680, 2012863808736, 687194767624, 56])
  | 7, 3 => (fromLimbs [13835058141181509655, 8070450548890927104, 4035302266991071266, 360287970357411840, 5314247560439791777, 2481483394750349384, 23643898057020420, 13990150767451570176, 3477142319865791812, 299071862792194, 21990232598528, 37383414352384, 5772436047616, 962072675232, 498216206376, 1787429968])
  | 7, 4 => (fromLimbs [13835058100379328773, 2305843020511060105, 8358680910681341954, 2882303762154651648, 381014181324079266, 175640463395520512, 15762598712049664, 13918093173412986880, 351843721347072, 369435906981888, 235484604344111104, 635294520153624576, 8635032867712, 5767460137234212064, 145221434212616, 82510])
  | 7, 5 => (fromLimbs [4612355081990881576, 8070450543522226247, 8358680913365696513, 2911596419037003776, 504403158424879104, 121597190016598016, 37154696943632384, 16223936182629302272, 4630052260658577408, 686097707630595, 101155069835264, 45360352203913216, 7421706671104, 962073339136, 535432794424, 66])
  | 7, 6 => (fromLimbs [4611686072420700712, 8070490273043447817, 6749251045987188738, 1369095532563136512, 5332262373346508800, 139611588461068580, 38280609872740352, 7036875530174464, 1461981029715935232, 474989629595648, 92436354381824, 32985348849664, 1649267443200, 206158431264, 498216206568, 42])
  | 7, 7 => (fromLimbs [13835058066019606824, 14987979575458267142, 7829512973939900417, 2810247001004834816, 612489620231323874, 148618805503852544, 9555978721919762432, 2460935721385328642, 1196268929155713, 633318901342208, 162727738294272, 14293651175936, 9116073399168, 2554030998784, 566935683360, 68])
  | 7, 8 => (fromLimbs [13835076207961440296, 8070450549450870921, 10664523922579392018, 1008807563380129792, 702561542096289792, 63050394860781568, 19608707839033344, 7072903214785757184, 594826994535105792, 158329674678272, 162727720970240, 630790920366737920, 6322191860352, 1709190825378592, 356911782297672, 115278])
  | 7, 9 => (fromLimbs [4611739355478753294, 1152921507291201540, 10088063170678620161, 704643072, 5332261958815055872, 76561193736601652, 332140472539545600, 13908523027459080196, 1480786227462148, 292892305623605248, 61572651198464, 81390248759792128, 6871947677312, 2130322269440, 15276360139639490872, 50])
  | 7, 10 => (fromLimbs [9223372109869219871, 16140901075770146819, 2594078372761960448, 2831216758960948036, 702561887950211281, 1333065489762484224, 37154724998283277, 9288674235908096, 2614832164898897920, 545357767426049, 127543348850688, 40681930242048, 6871947676800, 3960921919586752, 566935683272, 115278])
  | 7, 11 => (fromLimbs [9223372048485618215, 5764647264366624770, 10819975694415579152, 1513209475903782912, 4812846399488, 108086443215159296, 4943826490959069184, 2380433878045294593, 1768225804376113152, 650910883758112, 235489003573950464, 630829403294814208, 1374389538432, 2130304442656, 356911784823096, 117589072])
  | 7, 12 => (fromLimbs [88594437898273, 8070620015438607498, 11529215050651011362, 2449958197390222148, 5314247906377596928, 149357677854588968, 15762598696845312, 13990150767451963392, 1747748499141595972, 246290604785664, 61573826166784, 58871151086023168, 6871950332928, 2279170131200, 395141613880, 66])
  | 7, 13 => (fromLimbs [13835058068167082249, 5814307943470940297, 11240984670319414288, 2377900604392472964, 612489549498548224, 149929509800378368, 21392098249408512, 155209812375764992, 2744381300061513, 1013996735523258368, 136339441926144, 9332654696578560, 6871957144704, 68721190112, 584854049088, 115210])
  | 7, 14 => (fromLimbs [70866960407, 10376293544705011850, 11240984671795806736, 1804536781389234568, 594475150930345984, 1328561890080587776, 332187098972422148, 13990150767453798435, 2392537302992260, 5481584433951932416, 181309467420309504, 347384101726079488, 5770388480295177893, 3958860335285101, 154623445304, 80])
  | 7, 15 => (fromLimbs [1830220856295453, 9223372040076001288, 11529215049423915538, 2810246727167124228, 5317207896897880225, 1328561890151890976, 28147517153607820, 1407374887354368, 986400460865536, 246291076800512, 162727872509952, 54334566109817344, 6871947677824, 581160614757088, 292057776328, 66126])
  | 7, 16 => (fromLimbs [79456894990, 15177150831800614918, 11529215047276429313, 432346261320892416, 252201579292131328, 130604389223104512, 15762598713622528, 11612531639179280384, 985181352886272, 580542139703296, 61572752424960, 635333002901074432, 5710588524139392, 21693845452629248, 429501319208, 24])
  | 7, 17 => (fromLimbs [19679728168, 10376293559863226506, 6629299790595227648, 2810246168519376896, 486389071476686848, 1328561890158182400, 11258999085727884, 5910974512627712, 2623985323081728, 10164782688649723904, 1316352912959518720, 26388279069184, 10170482559872, 962072675232, 721570568905687352, 26])
  | 7, 18 => (fromLimbs [9223372116311670798, 9223372044370968584, 11324866485953810450, 363384763211330628, 9925933787357642752, 112589990690902072, 4943826490959069184, 16223936182629695491, 1750211405187317760, 436937124988624896, 326686894844833792, 23090040033290, 235394169512660096, 1717988238560, 708240107110440, 623184])
  | 7, 19 => (fromLimbs [12884901925, 10376293548978028618, 10664525056853409793, 648518347381538816, 4701758011251623105, 1333065576219672584, 39406496747356174, 5348024559337472, 351843721347072, 15065245197317496832, 1370391710483953664, 18691697688064, 6836763301512960, 412316861376, 434496803136, 6])
  | 7, 20 => (fromLimbs [45717934631, 9223680059024487498, 4035225266392399874, 2882303761986879488, 5314247560473346209, 22518119016693784, 15762626767749120, 2389159611485519872, 3479593662098014208, 365480585923461122, 2523163681466935296, 37703383272960, 2477129798656, 1427715849986208, 240518168688, 80])
  | 7, 21 => (fromLimbs [4612918104958173218, 8070450539764121604, 4035225268539883521, 1729382257380032512, 666532744976662528, 95877526768844800, 45036000723861504, 8725725385981952, 1461910660291985408, 598134325534720, 138169703020544, 18340173939232768, 9088638820356992, 2551485451731872, 360777253032, 34])
  | 7, 22 => (fromLimbs [13835058115411705881, 10376306894514952265, 2594073387110236161, 2810246168586490372, 9925933578917511249, 63051013879324724, 28147497686269952, 11094665101967360, 3767753669504860160, 5486088721113866240, 1388406109085712980, 18704620604928, 5701242671105152, 1168249594144, 429496729800, 49744])
  | 7, 23 => (fromLimbs [9224049971672645663, 5764638467736731651, 11529215049960819984, 2233786799463858308, 5332261959066714112, 180143985147249204, 28147497678405632, 2461217196359548928, 2322168558884096, 437535259110907904, 22720495564800, 9895604662784, 13848720586773664640, 3958860335284900, 240518168744, 139856])
  | 7, 24 => (fromLimbs [13835058119706673183, 14987979567405209673, 7205759406879801345, 1975392779433410560, 252975914827120640, 112589990728302592, 14636724713422848, 4785081622200320, 2921147308303876096, 439804651316560, 92358976776192, 15393171328512, 85649481902592256, 140133418208, 9927078170329272, 58])
  | 7, 25 => (fromLimbs [85899345937, 2305843014267840650, 10748405733784551426, 2666131539091259392, 522417556993081344, 1328561890126725120, 5233367788042584136, 2533275902858241, 4055984045657063424, 52776558436352, 2523163681466916864, 43980465125888, 5772436050944, 39708312681317312, 566936111424, 1147470])
  | 7, 26 => (fromLimbs [18161269268775, 17293822576618906698, 11240984671661588481, 2810246167781179780, 9943947977410216017, 153122387334881572, 332140472533778432, 9851627444895746, 3479593662098243584, 580542477434882, 110514112731049984, 9858985733059268820, 2332888799412869, 2336463004928, 1442146509284966664, 50])
  | 7, 27 => (fromLimbs [44613972824360, 5814176002053578826, 9799910344456404993, 462182480036757504, 90071992790679552, 85586106522796032, 9844868785440817152, 11612250164201653762, 1759220895809536, 1301698621984546816, 2524439114955147264, 31885837222608, 2323657305691008, 21693845452357920, 292060399688, 1155662])
  | 7, 28 => (fromLimbs [13835076216551690536, 10376293558104621062, 2594073387244453889, 2810246167646962820, 5314247560535539794, 180143985119986500, 28147800620924928, 13990514164704870400, 351843721446208, 439804651380736, 13194139543552, 18691697684992, 3848290701568, 5086821826429920, 670014898424, 33290])
  | 7, 29 => (fromLimbs [9413157725312909333, 14987979572237041672, 1441151884114001921, 2666130979805986816, 9925933578942676992, 139611631946125632, 620370848686538752, 5910974514254866, 4073998445516587008, 5265394059652073792, 91369416268232704, 45643381969539072, 5780521579496641429, 6380512636508832201, 427280526475584, 74])
  | 7, 30 => (fromLimbs [73014452520, 8070450541374877770, 8935141662582114578, 2233785698945597440, 4701758011184513024, 126100789648163120, 32651125352562688, 10977531646574592, 1477744308518912, 510173395550208, 171523814014976, 36337759786370048, 9345922274176, 3398040685642784, 549755814008, 58])
  | 7, 31 => (fromLimbs [4611739355478753309, 9223372048129064967, 11240988003482468354, 1029637270016426376, 378302368875282432, 1333066143157452800, 9555512528855892108, 13909648924114288642, 2903142952519041024, 581668039372873728, 109951162820608, 5260811295481006592, 5854831248186279685, 3679515662353325, 5423461430792504, 46])
  | 7, 32 => (fromLimbs [4611686054934626599, 17293822582524477448, 11241024841685401601, 1945557522857337604, 561441977854328832, 180143985101111296, 620384073163472896, 6520728942843137, 1459799597966589952, 686095256002560, 37326220891340800, 9305042661054365184, 549755815424, 1717986918944, 395137583424, 42])
  | 7, 33 => (fromLimbs [13835058100379320343, 9223372038465388553, 6629298654844832018, 360287970961391616, 612489549532102656, 27021675694391296, 23643898058899456, 6990993996564398080, 2272279041114112, 510173395361792, 326686894844833792, 23089744190478, 4770589637903684608, 206168007921, 429496729672, 50])
  | 7, 34 => (fromLimbs [4612319970632704296, 5764607538603496514, 6052914900567588865, 2810246168452268032, 5332261958982828065, 1175439502749990980, 38285016642879498, 3940649674211328, 2344616187256143872, 246290604900704, 2595241238555867136, 45360352225021440, 9345849922560, 893353198752, 446676599080, 6])
  | 7, 35 => (fromLimbs [66571993122, 5764612063351542858, 1441155219021889537, 2810247276889375044, 612489549464995009, 166721268557545472, 41985981371908096, 2388878127346089984, 1196268652036097, 149322475145191424, 118747255834624, 40681930238464, 2473901165952, 2130303779552, 635655227704, 42])
  | 7, 36 => (fromLimbs [13835058134739058702, 5787156603849416777, 11240984672198460432, 648518347314431108, 5332262030009172033, 167380941174472712, 5232056867115499520, 7072903214788678659, 2181431069607168, 703687441891328, 136339441893376, 63374750713400832, 2332888798892928, 583222217942240, 532576078144, 1786815568])
  | 7, 37 => (fromLimbs [4809951138411446311, 9387773510278983745, 1441151881988853794, 2882303762087543172, 90071992857788416, 148618787785015296, 332140494148599808, 9297963017386459171, 1196268651118592, 474989023223808, 146542909750036480, 30790650187273, 2332888869667456, 1454385153280, 240518629448, 34])
  | 7, 38 => (fromLimbs [13835058085346934798, 3458777866336993285, 8935141664595378176, 648518347448647680, 5332261959133823041, 130604389256658968, 9555512509394321408, 16223936182629826562, 3479593663180570624, 502069232730113, 235489003565563904, 347102626749362176, 1374389539072, 2680061437152, 687194767560, 1786807374])
  | 7, 39 => (fromLimbs [12884901914, 14987979571163310154, 11529215049960783873, 2810246167579852800, 252201579393155202, 139611632018915328, 41658296572575744, 9288674235383808, 351843722002432, 580542139744256, 2541329443886020608, 18691697680896, 6871952429952, 2130303779008, 670014898376, 598606])
  | 7, 40 => (fromLimbs [13835058066019581977, 16140940787037765640, 8935141666071773184, 1801439852189712384, 450359962913210368, 148619999504760832, 9556638409292251136, 4691906386791497729, 3767824038249299968, 369435907104768, 61572668538880, 4630307347355412992, 5233994437685, 1709190843736352, 533249429816, 4])
  | 7, 41 => (fromLimbs [14591751937767801383, 10376293552735911936, 4035225270687367168, 2882305008399810560, 9943947977485714641, 130604389230002196, 9556638409296445440, 562951065960448, 3497608060607070208, 492581815363794, 110002820956160, 43980475748352, 157707075940517632, 2130303779808, 85899774264, 16906])
  | 7, 42 => (fromLimbs [62277025824, 1152921524471089226, 1442285551200763904, 1441151881731637248, 90072475773173760, 1175439502802419712, 34902897125228554, 11612531646192943104, 597289900581027840, 158329674514432, 73360695756931072, 63375850225011200, 9070970932608, 5084485364220992, 5423478542958888, 28])
  | 7, 43 => (fromLimbs [9224604058961051673, 13835080204428509187, 3458764516639113216, 2882305008366256128, 252201579250189441, 175640385519878144, 9555512509384359936, 9570149210390530, 1759218605129728, 194201715531776, 123145915283456, 45360352203900416, 2748788544384, 1443109012448, 532575944904, 58])
  | 7, 44 => (fromLimbs [70867534085, 1344329182632478794, 3578675127010721794, 2377900604493135872, 342273572007313408, 1328561976592302080, 19140298428383237, 8725724279865344, 3497537692945842176, 725783227448544514, 127544523831296, 23089744189440, 9345853592448, 2130303779616, 51540003136, 58])
  | 7, 45 => (fromLimbs [114982716964885, 6917529044307154058, 11649127858147688449, 2882304870928679816, 108860589312313537, 76561193709338624, 15762628915757056, 15071014678023766016, 2404220973350920, 246290604883968, 127543348856832, 5497570872832, 5854830973308374144, 3679525469701353, 1518848440438620408, 58])
  | 7, 46 => (fromLimbs [9223372043297226773, 14988140247500455939, 8646911287906795521, 2810246168452268032, 23257012020185297, 1328561890158182400, 9555512509385408525, 7036874421829633, 3767753669505777664, 545357767548929, 325426485765685248, 42880953500160, 10170483643392, 412316860960, 584115552528, 42])
  | 7, 47 => (fromLimbs [85899661607, 17293822585747810442, 9511604651758190593, 1801439851652841472, 4773815605130166272, 130604501481553944, 45036000705511424, 13918093173412200448, 1196269330792452, 299067735597056, 145135534934016, 35184372091904, 6871947676288, 39708255371674880, 990230479896872, 80])
  | 7, 48 => (fromLimbs [53687091221, 8070450545692914826, 2594073389257740562, 1801439851787059460, 108086391266607104, 2481483463956365312, 35063580717634768, 5992341127954432, 3479523303697383424, 246290604949506, 181441486193244160, 4621300148100679168, 6827142574772117, 5766897284462691584, 584115552491, 1241547854])
  | 7, 49 => (fromLimbs [4611686029164806178, 8550103980124930054, 11241027040898712098, 360570838077944836, 612492059772715041, 103582843524874240, 621822208602800128, 9306688629963003140, 2614269214945214468, 87960930492416, 2541329444422893568, 36283888044544, 7421703492224, 6057379363244999648, 360777253115, 62])
  | 7, 50 => (fromLimbs [9223372109869277479, 5764607532161040392, 9799832793318948864, 2233785416014626816, 378302577046978560, 148618787768238080, 23644200977825792, 7000845620750188544, 5208905550264238080, 1301698621984645120, 13194139576320, 18691697682944, 6836763304690304, 343597383872, 498216372296, 42])
  | 7, 51 => (fromLimbs [4611730634547658776, 17293822586819444742, 10664523919358164993, 381259523710517248, 4701758011150958753, 27021597816651832, 4943826503985528832, 10459610175945703427, 3767824038249857024, 527765784797184, 26388279101440, 18339854247153664, 14708441922669184, 5766052831070004480, 687194767516, 50])
  | 7, 52 => (fromLimbs [9223460559167722023, 2305843020487983107, 11529215049155477506, 1657324664013194116, 666532745094103040, 148618787755655168, 38280906207133696, 5838189593237651456, 2603643535327232, 437555742250434560, 136339509495808, 34085019996160, 6871947677184, 2553615755510432, 429496729816, 177341520])
  | 7, 53 => (fromLimbs [4611686059229577241, 16618291716906030146, 7205759405537624064, 1945555040097796096, 5332262442326032384, 1333814395716763688, 5233182767022342158, 1407374887621667, 2921076939559829504, 598134325538112, 37326220739799040, 36283883723776, 15843687679431680, 583222199059136, 429499090984, 32])
  | 7, 54 => (fromLimbs [4611686037754781991, 5764638467736733761, 10664525056853409793, 1801440546900672512, 378302714779533312, 1175439502804516864, 5233182767019720714, 4785074607543298, 2322168558878720, 246290604646400, 92358976796672, 63374750713389568, 4575342761084672, 137439618272, 566940272680, 64])
  | 7, 55 => (fromLimbs [13835146651867545629, 5764607528088377481, 4899916396458147842, 648518347381538816, 601969564128903265, 130604389223104512, 37154696942583808, 844427653283840, 211106233352192, 246290604662784, 145135534909440, 38482906973696, 15843687683101696, 1444453041408, 584115552576, 50])
  | 7, 56 => (fromLimbs [9223372107721736201, 5764607541287845891, 11240984671795806210, 2233796007873749764, 594475634072223744, 112589990690553856, 10133099168923648, 2461217272095571968, 2603643535701248, 10381500828600049664, 149533699424256, 34084864788992, 5784287122304, 2267742733152, 532578339128, 49742])
  | 7, 57 => (fromLimbs [158890167631909, 8070468264780633226, 11648563258926825474, 2822070059136320264, 720576286199808290, 1328562509096943616, 34902897123131532, 3940688904192000, 2322170983481344, 545360353492992, 253367061458259968, 25744055225856, 6836763301511808, 1580547965472, 145290153689160, 1778975822])
  | 7, 58 => (fromLimbs [4611809724222930972, 14987990713382207493, 11612539409710186497, 1008806317839614788, 5332261959083491328, 1328561933579714584, 38280596843659270, 3940649677225984, 1461910660291428352, 10097756459820638208, 181309467420309592, 37383395351552, 5772436049024, 2596363049611961568, 429497190472, 1188430])
  | 7, 59 => (fromLimbs [4611686048492158999, 5764607537529749509, 984605040045981698, 864691129495322624, 5314247560540454912, 1328561890156085300, 15762624620789772, 5910974515249152, 2043581696278528, 1306747579379335168, 253499002853558328, 635331903408459776, 8521215119232, 68721320224, 1446298282371318024, 42])
  | 7, 60 => (fromLimbs [1918613789360562472, 5764768210869100682, 1441151884785090561, 648518347180212484, 252201579392795841, 1333065610579410944, 25895697878351889, 1688849865375744, 4650529565894213632, 598134663479635, 2541327613557811200, 25288767454208, 11340088050979456, 1168232947872, 10736872459883286848, 42])
  | 7, 61 => (fromLimbs [63150015016, 16141070547663463498, 8935151596036161536, 2810256621597360128, 9925933579053124866, 1333065489746579488, 9556638409297494021, 16214366033421402114, 597289911327129600, 35184372260864, 92358976784384, 45322968808561664, 5772436046976, 1471563842784, 356929669435712, 46])
  | 7, 62 => (fromLimbs [4611686097968484904, 8070617798138658822, 3746994894401473810, 2305845493013413888, 252201579325685760, 63050394802061312, 19140298429431808, 2533274791575552, 985162419601408, 869880823877525504, 74767965636608, 25288767453696, 5222680233728, 1443109283040, 15348699211504292160, 1241629774])
  | 7, 63 => (fromLimbs [30421860904, 1153229510222559370, 11253446608659939329, 2810246167948952452, 630504087495066818, 58546795216633856, 34902916594139136, 8725724279865344, 1750211406807138304, 474989023502336, 290658097825875968, 329087171699167445, 9345851495424, 2339148416256, 10751227676548137072, 78])
  | 7, 64 => (fromLimbs [73014444041, 9223372042223495242, 4899916397302566946, 2882303761986879488, 594475151072953489, 2481483394710503424, 9555512509387788301, 2389159602324111362, 597289901125566464, 436937124785274880, 325556596891518976, 25333877460480, 4672924422272, 583222217417984, 670015359296, 66128])
  | 7, 65 => (fromLimbs [30065348904, 5764607542898533450, 11529219483709210626, 381258424198894404, 558446353902993569, 1328755473997889536, 332468131567501314, 8444249305776147, 1750211405187973120, 10453558422568812544, 43981078083584, 76885549595499520, 2332888836113536, 20567945545786592, 286027642044528, 1147470])
  | 7, 66 => (fromLimbs [53687091233, 10376293561007222922, 11529255217971350800, 1513209475836674948, 522417557018247168, 1175439502749990912, 22517998153105548, 11258999070261248, 1688868659298304, 211106232803328, 101155069806592, 9298569836110336, 9345849922560, 206158701824, 395136991344, 58])
  | 7, 67 => (fromLimbs [4611686104326733847, 8070450552112152583, 11529215048887042049, 1008806317235635076, 720575940496719872, 54043891933904896, 37154696942059520, 16296275251644989440, 1759218605523328, 10092655484369960960, 109383814887323648, 9278021063290138112, 5708939249321733, 2061585621152, 566935980344, 74])
  | 7, 68 => (fromLimbs [13835058074609516558, 10376293552959406217, 11529215049960783873, 1657324663711203588, 9925933578984620032, 168506789542055992, 25895710896947200, 8737821125771264, 1125899907923968, 10092654725867692032, 92495316175095808, 23089744190676, 5774892354800455296, 20286539297727757, 427297706344560, 168371278])
  | 7, 69 => (fromLimbs [4611686068713194023, 8070450545669701638, 2594081116977627137, 1801439851417960580, 9925933579034951680, 63050394854498328, 15762899498172416, 10531667728611147776, 3477130756052202756, 370127837388802, 87960972769280, 31886130942464, 4770589637896832768, 962074518789, 206158629176, 34])
  | 7, 70 => (fromLimbs [30064771086, 5764607530571543690, 11529215050631873552, 1945557522857328640, 5314247560414625792, 112589990753468440, 37154696942059520, 1235956622738063360, 1618481116545029, 730286827547729920, 253499002853570900, 37976111599616, 9070978307072, 2835022013015296, 635655159976, 50])
  | 7, 71 => (fromLimbs [4809959936651952133, 5764607530550427653, 9799832789560888592, 2882303762657968128, 522417556803633250, 1333065489762484224, 4910049493759033354, 10414577398186019, 1461910660292247552, 437535259110809600, 149533581445120, 15393456541184, 274951341184, 2130303779904, 849510171838776, 168404046])
  | 7, 72 => (fromLimbs [13835102596240834855, 8070450548890939465, 4035228604409318946, 2233787211780718592, 342273571755655168, 1193453901301415936, 27021754685718534, 844424931966976, 1759218604998656, 10165310454837092352, 2595291644249024512, 9332654696578560, 6871947677056, 2267744575648, 1271705456904504, 28])
  | 7, 73 => (fromLimbs [4611686089294348320, 8070450547817187394, 11240984673009027362, 1729383091490066952, 522417557035024384, 2485987029289009152, 9555512539593003081, 13990150767449997315, 2603643535528704, 545357767417856, 91369416268216320, 324584628612513280, 10170487837568, 1992874796288, 708772683055304, 50])
  | 7, 74 => (fromLimbs [13835058113264222245, 2305873954742482057, 11240984672735330306, 2810246167948956484, 252204227315957986, 1333065489772969984, 38280596849950730, 7036881968693248, 3497608061958488064, 598860582150497, 217470205834627072, 27487809719808, 4617467090043999232, 2336462872877, 6125749384261927080, 107088])
  | 7, 75 => (fromLimbs [4611686046344675345, 5764620857297076230, 10664526154351771649, 389580627709526016, 378302577340580001, 22519209936289792, 5957326087389184, 8162774327361536, 1759218882543616, 703687611965440, 92495316175054848, 45641827180626580, 8521215115653, 412316861408, 635657652544, 1241547854])
  | 7, 76 => (fromLimbs [4611809799384858645, 17293851315318829121, 4035225266929270785, 2810246168183832576, 5319492785139613777, 2485987029289009188, 34902897127348236, 7881299349078016, 2322168558551040, 439804651413504, 175922532067328, 27487790711296, 7971460387712, 3679475531531488, 635655159944, 42])
  | 7, 77 => (fromLimbs [13835111468388860455, 5764607540750974983, 11240990207069126657, 1801459239739195392, 9946938928361635840, 103582843524960832, 37154696945205248, 10457639809734279168, 4056054414401306624, 369435907137536, 92360193687552, 32068675588096, 9620764529664, 962073469088, 145805549764880, 12])
  | 7, 78 => (fromLimbs [4611704179696599069, 9223394186001121284, 9799833928398276114, 2810246863431663616, 9931141042214535393, 130604458534293808, 4943826490961166336, 3940655081324563, 2344616464030597120, 650910883767424, 253367061458233344, 3298534896128, 8521215120384, 1188239525088, 154621315144, 28])
  | 7, 79 => (fromLimbs [4611686022722355209, 17294282323340034054, 11529215051034525697, 2233785416024326984, 9925933579001397248, 103582860768526352, 32651118910111744, 9288674234204160, 2111063676190720, 374521320497152, 91369416268236800, 45322968819191808, 9345848838784, 2553615755510560, 498216206448, 62])
  | 7, 80 => (fromLimbs [4611836185516441614, 333275464334311430, 11241063869784784896, 1513209475870237700, 565940904557281280, 112590068612333568, 37154696942583808, 2533274794196992, 2603643535130624, 404620449210368, 110509715322648576, 3298534900245, 157707076013954048, 2545315104000, 5142003566248200, 54])
  | 7, 81 => (fromLimbs [4611686072437752360, 5764607540750974985, 876554932872808976, 2810265556303740928, 5314248009456814353, 148618787757752372, 332140472529584128, 1235956630291480578, 2900951498060627969, 10092654725867675648, 162727838894080, 40681930244608, 158832975847362432, 2267742733088, 6053762158968176888, 6])
  | 7, 82 => (fromLimbs [4611686089294348311, 5764616477504176134, 8947531031813029889, 2233785416014626816, 415107734787063808, 112589990736691200, 23644052817182720, 11684589238615670784, 3479593662097687808, 437535259180204033, 52776558143488, 5242796896677791232, 86775381883393059, 2835090732220608, 85899346088, 1787954254])
  | 7, 83 => (fromLimbs [13835102669254950947, 3458764521359880329, 576460756598390784, 2245749769475457024, 90071992874565632, 58546795208245248, 9555512546035236864, 8725725390569474, 985162419470336, 545357767696384, 101155069825024, 15438562217472, 1649272717952, 39426848041092352, 103079215120, 62])
  | 7, 84 => (fromLimbs [4611686048492159013, 1152921513733652489, 11240984673137983490, 2810246168264835336, 9943947977494103185, 1333065489763090440, 41658296560517134, 13918093173413642240, 2040969282420744, 650910953177088, 61684422096896, 31898760138752, 10170482561152, 1427718694520064, 429496729832, 176751694])
  | 7, 85 => (fromLimbs [13835058100379619624, 9227906719383830665, 4035228604387348498, 2449958480925163520, 4701758011218067456, 4503599671410992, 37154696946778112, 7599824375644160, 372322679914496, 52776558411776, 61572651198464, 63375850241936896, 10720238371456, 20568042854696160, 240518168688, 42])
  | 7, 86 => (fromLimbs [4612926901051195425, 13835058071925180482, 10088105536236027904, 1513209475635347456, 594475151064563712, 175640385551335424, 9844868789881536512, 9288674235909636, 1759218605522944, 293420071506993152, 74766790748160, 23123829043767808, 9070970931877, 412316860864, 708755503186032, 612959312])
  | 7, 87 => (fromLimbs [15177272664990416933, 10376293557031022665, 7217095992519166480, 2810246168620040192, 306244774837354496, 40532448741687296, 28147497686269952, 1407374885650432, 422212465885184, 545358038147072, 290653699796641792, 31933241511509, 5772436049792, 1179657979104, 566935683368, 147978])
  | 7, 88 => (fromLimbs [9223372090541867022, 14987979575458267139, 2594073389526155265, 1008807013624316292, 5314247560506900480, 9007895660199972, 28147497681551360, 8725724282880000, 1477743628845056, 211106232860672, 181441409990543360, 15393181814784, 4584963487826176, 1855425872320, 635655160008, 58])
  | 7, 89 => (fromLimbs [9223531000036872453, 1152921523397328899, 11529215048752824322, 1513210170748965380, 597470774864904192, 112590042844626944, 28147497678405632, 6473924467097600, 2322168558419968, 439804651315200, 1316349786266353664, 27487790700544, 5776017979829390720, 2267761222893, 427297710934056, 62])
  | 7, 90 => (fromLimbs [4611765818919747619, 14987979567405209665, 2594075624117108737, 2882305145805209924, 5332261958927581330, 2481483394750349336, 34902908004946952, 9570149211439104, 2324490726421725184, 404620279062528, 109951162845184, 39582418616320, 3848298075008, 1855425872512, 360777253136, 58])
  | 7, 91 => (fromLimbs [4611686089294348325, 14987992896299335686, 10664523920968777729, 360289904267100160, 5332261958982828257, 63227528979939904, 333266372434329600, 3940649674604579, 3497608060607692800, 1302243979752005970, 21990232619008, 360612326119839744, 824633723520, 1591957538016, 429497190720, 42])
  | 7, 92 => (fromLimbs [13835058104674287647, 8070485874996936706, 864691133421191698, 1513210309328764928, 5332264469542209729, 78434839946068260, 621496748591808512, 5919700238457263412, 1747769005480060224, 510173732970496, 218600503805233152, 630795318421769877, 14718062655738880, 1580547965920, 356928962365760, 44])
  | 7, 93 => (fromLimbs [13835058117559189533, 5764915528560803846, 4899916399947811856, 2840223545898827776, 9943947977353920546, 112590034255560740, 25895697870487552, 1235956622739243008, 3765642607179792393, 246291076554754, 145136718202880, 937040093074443776, 6917045949312, 893353197664, 576199233856, 623182])
  | 7, 94 => (fromLimbs [13835208222371217431, 1152921513733652487, 6784675661500907521, 1657324947682361344, 612489549532102656, 2485986994314805248, 9557245350725111821, 6990993996565577732, 70369558036480, 440526411456512, 218597935448932352, 15393162796181, 4672924421248, 21412439195124160, 636330873144, 28])
  | 7, 95 => (fromLimbs [4611686080704991528, 8070450533858541573, 11240991306586523938, 1008806317839622916, 527662644186841088, 2481483481127845888, 33776997220635652, 9288674232107008, 2817783776935936, 545357767376896, 163391825934053376, 365115925747214848, 14718062649411712, 1443109281952, 635655227704, 646546512])
  | 7, 96 => (fromLimbs [15744655851442405397, 5764774791072448521, 9799832789560852482, 2810246167948951552, 5332261958949273633, 139611709326230340, 38280596844707840, 4785074605916160, 140737489043456, 650910883897344, 145135534909440, 27345953694425600, 8246337208704, 1992866669824, 145290153689336, 49682])
  | 7, 97 => (fromLimbs [4612328766726258983, 9223372045981581321, 1441153019864417810, 2822069921695924548, 702561542063997138, 2485986994356748288, 37154997728464901, 5910974514987008, 2421812890959872, 615726511570944, 149533632315392, 18338801695084032, 4618592882580853632, 2336462209961, 103079215288, 49744])
  | 7, 98 => (fromLimbs [5945429990555254798, 8117760614383747077, 1441151885327484962, 2810246168284496644, 9925933752997904417, 2481483394735759648, 9521735512183296141, 11612531639177052162, 1750141036443238400, 10097757216141803520, 136339441883220, 342599027121996800, 157707075940520960, 2680060781824, 145822729633904, 16860238])
  | 7, 99 => (fromLimbs [83751862295, 8070450547817185284, 8935141664595378178, 2882303761684889600, 378302368984334433, 1265513291206098944, 9555512509393797128, 13918093173413380099, 2322187358011396, 869282689317068800, 181445806862186496, 58872250597655552, 4672924422272, 1992864826528, 1451083356975399080, 75])
  | 7, 100 => (fromLimbs [4612926903198679057, 1488475157033918530, 7205759408087760898, 1945555040164904960, 378302368900448256, 135107988865155072, 43910117996888064, 5847642648714280960, 351843721576448, 530686700478464, 38452120646645760, 5242796252449754709, 6322191862677, 5765208406139348192, 584115552458, 713163856])
  | 7, 101 => (fromLimbs [6530238235136753693, 1152921507828072453, 5476377149432659970, 2882303762557304832, 9943948185581912161, 104893427627335704, 5232056867117072384, 13908523024208907523, 2903062541050740740, 869880823338377216, 162727805339648, 63374750713392128, 6322267391104, 1709122105901728, 356928962166856, 49744])
  | 7, 102 => (fromLimbs [9223372066919604489, 5764607530550427651, 4035225268003012609, 648528801633927168, 9946481531524481185, 153122387392024640, 34902897116839936, 10988560619405312, 1899956093911040, 10093270452379361280, 127543348856832, 15393162806272, 3298534887296, 2199023256480, 990230479896808, 664142])
  | 7, 103 => (fromLimbs [4612355081990619432, 5764607530550427650, 2594073388183981072, 1008825567916589828, 5332261959117045760, 69338136628, 34902897127325696, 5919700235202592768, 2903062541050230016, 725167503388770304, 136339441903616, 45361451715542528, 7421712962432, 1146172152480288, 498216206520, 1180238])
  | 7, 104 => (fromLimbs [13835058085346934818, 9223372053497774085, 9511679418548881682, 2089671060491337728, 9925933578867179520, 2485988240468557848, 9843742885536158732, 13990150767451100416, 140737489179460, 658211640851865600, 163427010306165584, 42880970411520, 8521217770624, 39426837704606688, 360777252888, 16974])
  | 7, 105 => (fromLimbs [4611792140626821144, 5764607541287845893, 11240992406092382210, 1801439852055888520, 594475150930345984, 94575592197849088, 28147497690464256, 13918093173412593664, 2632927847645192, 686095255969792, 92358976761856, 40681951334912, 82272057063146624, 962072674400, 240518168688, 1188430])
  | 7, 106 => (fromLimbs [4611686084999381026, 17771208823466360841, 8935141665669120001, 435320861180821504, 414331165835526144, 130605600995278848, 32651108172693504, 281474978545664, 1618481117102080, 1013996011718500352, 109951842859008, 18691697679360, 6871947675392, 2130303779104, 670014898400, 20])
  | 7, 107 => (fromLimbs [13835058130444091421, 14987979567405203456, 8935141665669120001, 2089689478485508096, 4773815605088223232, 139611588484137016, 9556638409300639744, 3940651860099075, 2344686557888512000, 474989023470928, 105553116325888, 5497558157824, 9345848839808, 962072675072, 463856535592, 16976])
  | 7, 108 => (fromLimbs [4611686063525138727, 17293822576618897415, 4035267636915863553, 2822068409900990464, 432345564269510689, 139611588461068288, 333266372438523904, 4785074606964739, 4632515166704369664, 334251535171587, 1371522008394835968, 27345953694426773, 7971459303040, 2680060257248, 292800598328, 1250002000])
  | 7, 109 => (fromLimbs [4611686097884340519, 8120010215711047688, 9511602416361966610, 1801439851048861696, 378302368908836864, 139611588526080000, 19140298434674688, 15143353751903797248, 633318698927364, 580542139736064, 74766790739968, 5260810195684184064, 14717787780453253, 6342513514652893632, 427280526475280, 74])
  | 7, 110 => (fromLimbs [1839016949891368, 9268568858180995210, 8406608694264219682, 2882303762288869376, 558446354104664162, 1328561890105753600, 2251799824695301, 5923107865755648, 1173680284954230784, 703687441981440, 325424655496161280, 23089744196096, 8246337213056, 629902689504, 498216372264, 34])
  | 7, 111 => (fromLimbs [5269291912124244229, 5764607542898458630, 2594078922517774337, 2233785415276429312, 486388760041226321, 1333065489772969984, 9556638420172275714, 15143365880925126656, 2903062542669845760, 10164712322491547648, 109388212824229888, 23089744192000, 6871947675392, 5766334306047500576, 240518168898, 148046])
  | 7, 112 => (fromLimbs [11143173301008900648, 8070450544595959808, 11240984673272201217, 2449958198329738116, 5314247560339128320, 22519785390604324, 9843929837150928896, 8279326924363008, 597289902334541824, 437535603316555776, 52776659402752, 329368603704965632, 8521222488709, 1471699502336, 687194767544, 62])
  | 7, 113 => (fromLimbs [4611686072114479133, 9559347902283790402, 8358680912560391698, 2882303761617780736, 612489723528955010, 22517998166212608, 34902897123131392, 8162775433084928, 1759219150979072, 545357767630848, 145187159488512, 22842354067059200, 3848290701568, 2130303779584, 10208558146818360, 34])
  | 7, 114 => (fromLimbs [4612926836626685973, 8070450549964683329, 8935141663790071809, 360288804721917952, 612492197505269969, 148618787772432384, 620558075173535744, 13918093176134866228, 4650459196470165512, 369435907122515, 37196109035157504, 4954565421014452736, 9345848841221, 2130303779808, 360777253160, 115278])
  | 7, 115 => (fromLimbs [9223372049739677721, 8070481458696814595, 7205759407685108242, 2233785416316616704, 612489549582434304, 112589990713622528, 30399297501003776, 9570149209997312, 2614914078800576512, 5480968707440287744, 254624902760435712, 9332654696573525, 5710863394669696, 39426837704606528, 638403938877552, 655882])
  | 7, 116 => (fromLimbs [4611686048849248808, 8120157550269169671, 576463540810942994, 2882303762758631424, 414331165996302466, 140922310543540224, 13510820512137216, 9570149211701248, 1688849860722688, 510173395312640, 61761706342400, 39582418604544, 4672924423040, 990528029920, 145221434212648, 185697358])
  | 7, 117 => (fromLimbs [9413157725313487143, 5764607537529749512, 11240987458290075920, 2089670228149867272, 450359962980319232, 1333065489754095616, 9517231912548040710, 5910974514987009, 1507019216650240, 87960930459648, 145135534940160, 4634809847471163904, 6836529769550885, 1732234939828536224, 532576405816, 54])
  | 7, 118 => (fromLimbs [13835093873161928718, 9223402965451147337, 11240984674480196882, 2666130979807428872, 486388759772790784, 54043195593457664, 38329003550441472, 9288683396923392, 3479593662098112512, 442056450924224512, 37326220739791696, 653346347008937472, 9070970934272, 583222200902880, 360777252976, 704750670])
  | 7, 119 => (fromLimbs [13835217020611723295, 8070459470759735433, 4899916397934562578, 1380916529108877312, 4701758011310342144, 1175439502773060144, 9843756101428838402, 6473926646600705, 2392537302433792, 686095727910912, 39762892240896, 9895900499968, 5772440802304, 999117440224, 370042900792, 66])
  | 7, 120 => (fromLimbs [4611686089294348297, 5764607540214104071, 2594083320564285442, 1516315751072399360, 594475771771224064, 1328561890145599488, 28147497683124301, 5910978840625152, 351843721347072, 369435907203072, 61572651198464, 15393181814272, 4614089550845710848, 962072675401, 990230480357696, 66])
  | 7, 121 => (fromLimbs [4611686067819811112, 3459224268057945154, 11240984673943289856, 2810246168049616004, 563688898585165857, 5251406128742400, 32651097315737600, 3940649679060992, 597289900580831232, 650910883749888, 92358976792576, 36284043251200, 7971533263872, 1786706395680, 532575944968, 18])
  | 7, 122 => (fromLimbs [13835058091789385745, 10376304695491700809, 11529257416994591248, 2882303761820553992, 5314247560490125521, 99079191846191128, 38280596845756416, 4785074606833664, 211383544414208, 439804651347968, 1443579602432747520, 18691697679573, 4626474174944154496, 1855425872325, 56275374392, 1250559056])
  | 7, 123 => (fromLimbs [13835058059577131029, 8070459487254751305, 1441151883577133586, 360288667282969092, 5314247631206088737, 104884665891946568, 28147497691512832, 8725724281831424, 5208908437841477632, 246290604892160, 61572651202560, 4652824245980642816, 6871947677586, 2748779069504, 687194767632, 68])
  | 7, 124 => (fromLimbs [4611686102179250182, 5764607536456007687, 8977932528186818561, 1801439851787059200, 9925933856085508096, 13510842451054656, 23643898059948032, 7036874420518912, 4073998444443992064, 439804651391312, 1371522008394780672, 4684349443372237973, 235394169586094997, 6092282260359487776, 427297706344601, 66])
  | 7, 125 => (fromLimbs [4611686080704422184, 9223372055108386825, 11324308483802660866, 2840083220693779332, 594475462525190144, 1333065533272096768, 27021597782048784, 7000845620750843904, 633318697795584, 1230186386018328576, 109388212824205312, 7696581401600, 157707075940518784, 2545574102272, 240520563000, 70])
  | 7, 126 => (fromLimbs [9223372081951932455, 8070481458696814599, 4899916398739849217, 2810246167948951552, 612489549607600128, 1328561890143502336, 1125899927290064, 6473925576753152, 2344686557217423360, 492581209481569, 21990232614912, 22804970692825088, 10720238372992, 1718793553120, 240518168824, 38])
  | 7, 127 => (fromLimbs [4611686097884282883, 17293822576618897417, 7205759405000753153, 2882304458610442240, 558446354104352930, 2486180578230009856, 37154696934742089, 15143353822234017792, 2392537302746376, 5197857657427632128, 22643169376344, 630828303762064384, 11340088089285632, 1443109012064, 103079215240, 28])
  | 7, 128 => (fromLimbs [13835058128296607781, 10376603762809648265, 8935141665266470160, 1813404480092241920, 414331166028464128, 13510919759855616, 38280616315191296, 2460935796581859328, 1196268652233089, 869905700061773824, 136339441907712, 630828303762080256, 9070972015616, 5766052765169370368, 286560217989291, 74])
  | 7, 129 => (fromLimbs [4611686091441831953, 5764607530550427654, 2594073389257719809, 2666130980409967492, 432345564563111936, 1333066151747387392, 9521735512172789774, 13990432244612726786, 914793674999108, 369435907104768, 13194224023552, 37383395359232, 158832975854736256, 1709190825378464, 576199233856, 38])
  | 7, 130 => (fromLimbs [4611686048492159013, 1153090987774443529, 8358680912963043330, 1008806317671841792, 414331165743251456, 2485986994386108416, 15762598713624594, 2388878127348187136, 2744381023911937, 581668039372840960, 74766808072192, 9282524662917511680, 4584688719533061, 2336462209312, 51542100288, 33358])
  | 7, 131 => (fromLimbs [13835058139034050855, 10376313491584712711, 4035302267505606657, 2810246168720703488, 378302368816907394, 1328561890139308032, 9517231912561672205, 4694721136558866432, 351844267458560, 10097774052006666240, 37176687276345684, 34084873177600, 19221662276784768, 618475291296, 9927060990724416, 62])
  | 7, 132 => (fromLimbs [45986386472, 10376293561346962570, 8358680911218215952, 360287971330490368, 414331165894246400, 148618787768238080, 9555512509383311360, 5910974513676288, 844424930885632, 293437663221063680, 1460468101681854464, 34084860473856, 3848291779200, 20286539288282080, 498220927016, 66])
  | 7, 133 => (fromLimbs [4611686054934609957, 1152921506217459721, 11240984673272201216, 1801439852055494656, 378302368908836864, 96440382232985600, 27021597777330176, 3940649677750272, 2326672157491167232, 10164712320377618433, 326682496798322688, 36283888046594, 7971459305600, 1583510209760, 85899741256, 598608])
  | 7, 134 => (fromLimbs [9223372103426768910, 6917529038915371011, 8358680912291954689, 2378183471106359296, 378302577340579840, 153122387343179776, 3377699731537920, 7036874420387840, 1171569221815042048, 246290604924928, 110509714684538880, 63341765373087381, 7971459303936, 1580547965920, 6139541658120749224, 42])
  | 7, 135 => (fromLimbs [15177255072893026856, 8070450545893052553, 11240984671795824658, 939564315383763720, 529876923157839872, 139611674966491136, 37154696945205248, 8725724281307136, 3767753669505777664, 1306729987799326721, 171523931977752, 347101527399338496, 9345848838784, 1717987714272, 635655457088, 16906])
  | 7, 136 => (fromLimbs [13836290141812949019, 10376293559715244105, 11240984671795806209, 2449958198195519488, 9943947977510879232, 63050394861654024, 19140298429431808, 1407374885781504, 351843721805824, 5553629555543302144, 61572802756608, 40838715691008, 8635034440576, 1717986919488, 427280526475464, 50])
  | 7, 137 => (fromLimbs [13835058108969254949, 9223372053497776201, 11240993505642807842, 2377900603722826248, 252659392908886016, 1333065489720541184, 5629525458681865, 6992131993317015552, 2181431070326784, 404620616982528, 3749418213599932416, 329087128728250453, 5769262580388335488, 6074267861847639213, 154618822824, 34])
  | 7, 138 => (fromLimbs [4611686024869880103, 10376293559178362885, 11240984673272201217, 1224979099483636356, 180143985270980608, 40533093051793408, 24110110590107648, 4766778730600071168, 1477743628301632, 149312167563550720, 26388313227264, 25288929070592, 9088288237294208, 1992864826272, 708772683055336, 42])
  | 7, 139 => (fromLimbs [5368379900019417384, 8070455088671358984, 11240989107557502482, 2233786249708044676, 5332332813217693696, 114454780740371008, 9844868785440817152, 8725727001182722, 1970324838285312, 1014014325628919808, 146538511703525376, 18691697692885, 6608883094400, 4040329748856186112, 363629842752, 4])
  | 7, 140 => (fromLimbs [66571993127, 10376293548977960010, 11529224976703947280, 2882303762557305348, 54043507252592770, 112589990719913984, 30399460848697344, 4785074608406528, 914793675390976, 603256481185792, 74818448865280, 23123829064879616, 6322191862453, 583290918535264, 584115620160, 148046])
  | 7, 141 => (fromLimbs [53410065817861, 17293822580377000010, 4035225268674101249, 432345564328230912, 558446354070765568, 1333065489749901312, 621822234372603921, 5910981529081092, 3497537692407857152, 686095255847266, 171523813990400, 40681930238464, 3848290702336, 578187535314846432, 426765130399944, 184656976])
  | 7, 142 => (fromLimbs [4611686084999380993, 17293822590040670217, 6052841233288527873, 2810246725992710144, 252201890845032481, 2481483394741960704, 332140472521937925, 7036874421567489, 844434736709632, 5269915251465510912, 171523813996632, 15393324421120, 2323622943331200, 40552668891972512, 635957416248, 40])
  | 7, 143 => (fromLimbs [4611721838454636567, 5764607533234782215, 2882303766885827856, 2912141364521074688, 612489549593267458, 1333065489726832640, 19140298423664717, 4788380727508992, 597219531836784640, 246290604695552, 2523313215099191296, 45360352357142528, 824633725312, 1168231104960, 240518168760, 148046])
  | 7, 144 => (fromLimbs [4611686059229577250, 3458777866336993288, 11240984673272201216, 2047449273993265796, 108086391316938752, 1193453901301415936, 4944952564954169346, 3940649676963858, 211107583262720, 510173395525632, 163295068910804992, 329054143379417600, 4672929698688, 5765208337419338176, 10737013207404283946, 82450])
  | 7, 145 => (fromLimbs [4611686067819511848, 16145418154078633985, 11240984671258935297, 2810246168596185416, 90071992824234145, 1328562509170343936, 5629521163714569, 10459610134571515904, 2181431069966336, 653732952240611328, 181445806862174208, 15393162808832, 4672924422016, 2542620639904, 6134756600696537224, 42])
  | 7, 146 => (fromLimbs [13835058100379320345, 9223372044460112009, 8442602306894302754, 2377902537295527936, 9925933578842013696, 63051606582706216, 23643898056802304, 6473924466180096, 2181431347642368, 725783227448614912, 92499714221545472, 22804970671706773, 3023656980096, 5768304630882632768, 532575945002, 34])
  | 7, 147 => (fromLimbs [9223416586403053582, 5764638467736731649, 11529220578657435649, 1513209475635348612, 666533228370198528, 139612791660085248, 26361912551276544, 4686276887260037120, 5208975919008415744, 35184372260864, 1317474415432706048, 19011698184212, 8246341440384, 1649267442208, 567674179904, 1180202])
  | 7, 148 => (fromLimbs [4611686102179287335, 9223394185464255554, 11240986908668465682, 216172782517879624, 4773818115748265984, 2481483394758738484, 23643898058920974, 9570226552307712, 2744381024043008, 437552851296829440, 145325697349632, 40682100248576, 6871953998976, 1717986919456, 566935683272, 598608])
  | 7, 149 => (fromLimbs [677868245876763, 2305843024782950410, 7205759406879801346, 2810246168620040192, 54048042729685138, 135107988844183552, 5233182771454672896, 9288674234225667, 1479925068608045056, 10165315539946499392, 102426431537152, 28587302339072, 6871947677568, 1145212899706112, 429496729768, 62])
  | 7, 150 => (fromLimbs [13835058108969275687, 8070490273580318727, 11324867585520977954, 2810246168183832836, 5314247560475771106, 135196105527787544, 28147497684172800, 13990150774467723264, 2040695469868424, 246290604752896, 1298334116403484672, 9332654696579072, 5772436048000, 206176920800, 145221434212600, 1147472])
  | 7, 151 => (fromLimbs [9223372081951932428, 8070450545669701639, 577596621768884225, 2449958481059381248, 594477764636049408, 1328561890151890944, 4943826490965360645, 7118241034797075, 4920675174389612544, 1306747579817844738, 74766790717480, 23409727917568, 4616341155240547200, 2130303779817, 206159022120, 58])
  | 7, 152 => (fromLimbs [4611686072207069735, 6100134787182374977, 7205759408221978625, 2377900604325363712, 5314248009448423424, 103582877949624628, 9555512509382262784, 7000845620749271042, 2322168558682112, 442038858738065408, 236610504285043284, 9287028262549212820, 824633723266, 1143835690271904, 360777253008, 62])
  | 7, 153 => (fromLimbs [13916194402729992487, 9223530506652491849, 7205759409161504274, 1369094287559491584, 9943947977477324800, 76561821351288872, 620370887461830656, 7599824371897345, 1618481117298688, 437007493967683584, 26388279126016, 36283904839168, 6871952954368, 5767460137234866336, 1523070565089280225, 16976])
  | 7, 154 => (fromLimbs [9223425449068068878, 10711820805609762880, 11529218379634215952, 1441151881228714632, 720580753225678848, 63050394839810048, 32651097314689024, 10977526273409024, 2814749767565312, 422212465238016, 118747255812096, 347102626749358592, 6322265822080, 4805415569195392, 5071617642201320, 42])
  | 7, 155 => (fromLimbs [4611686102179250190, 9223372055108393025, 6052845635361573394, 1801440685480476672, 108086391174332416, 94575592235597824, 332140472530632704, 3940649674080276, 1618481116839936, 369435907121152, 171523814002688, 5497558154752, 9070970932864, 1425310666982464, 1271705456607368, 60])
  | 7, 156 => (fromLimbs [13835058134739058709, 9412545507252779081, 11240984674938671138, 1513209475769569860, 9925933718646554624, 94575592236466208, 332608886235725824, 10531678731310596097, 2603643534750976, 158330146578432, 236614902297446400, 32343261990548, 14718062649412608, 2542621434016, 360781875520, 46])
  | 7, 157 => (fromLimbs [4611686081593905704, 9243656123179859976, 7205759408411773474, 2882303762825740288, 486388760069865506, 153122387336888320, 332309960806891520, 844424935374849, 2181431070523392, 369435907047424, 14474074470400, 63374750713385472, 3848290701184, 962072675296, 15348910332064039128, 33290])
  | 7, 158 => (fromLimbs [53687669032, 17293822576372625546, 11529222782244093953, 1801440548055491592, 4701758011260010496, 1333065489770872872, 38606063300771858, 4785074606571520, 2181431750262784, 409705659031552, 37330618786285568, 635614935302557184, 4617466975726638021, 1443109011625, 1590694928244015368, 1778426960])
  | 7, 159 => (fromLimbs [4611686059229577247, 16140901073622667329, 11529215046336905216, 2882304458342015748, 666849683699664017, 94593305777537024, 9556638409291202560, 2533274794721283, 1618481116774400, 437007494135742464, 109951162853376, 36601740939264, 7075306757948511232, 1706785643692833, 5423478542958760, 41490])
  | 7, 160 => (fromLimbs [12884901902, 10376293544168075402, 7205759408758853136, 2810246167781179392, 252201579325685760, 85568392995536896, 31525197408894976, 562957508280320, 1191694682649690112, 703687441952064, 8796093050880, 37703379079168, 8521218298880, 2061584302176, 10664885227442143480, 16974])
  | 7, 161 => (fromLimbs [4611686072114479125, 2305843025319821317, 11529215049423912962, 2233785415645528708, 612489895142752256, 2483920532079116288, 5232056888709567492, 13908523027459085859, 1759218604834820, 369435907170304, 176093744150528, 40681930240512, 91279095795094400, 2130303779520, 635655160128, 28])
  | 7, 162 => (fromLimbs [79457472807, 5764607539677307978, 2594073388720848897, 2460796789087797248, 558446353819107328, 58546881673822208, 38280596835270656, 3940649678405632, 2181432958222336, 246290604703744, 37194279344467968, 635333002901070336, 9345849922560, 1992866669824, 145822729634088, 714736720])
  | 7, 163 => (fromLimbs [13835058085346934805, 10376324486164119559, 7782220160793837569, 2840224645376901120, 162129863946272993, 175640385511489536, 9555512509384359936, 16223948353024425986, 2322169371852800, 686095255756800, 61572651225088, 25288767446016, 5772436050304, 2552997282063584, 635657554232, 42])
  | 7, 164 => (fromLimbs [9223372081951932418, 5764774791072448519, 2605372590696431618, 2449960543650316288, 666532745127657472, 1328737933351452672, 4944952390865387661, 6990994001969938433, 844424930820096, 292892305453719552, 2523163681466939392, 15393162799616, 2323542947400832, 581160616600832, 635991167288, 62])
  | 7, 165 => (fromLimbs [9871961935203794975, 3458775651207610371, 1441151884382437376, 2810246168586486020, 594475150888403169, 153122387366248448, 30399297501003776, 9570149209341952, 2392537302859776, 562949953626112, 149533581441024, 27487790711296, 85640136059032448, 1146172152480832, 223343053112, 16976])
  | 7, 166 => (fromLimbs [4612926901051236648, 5764607541287845896, 1441151883845566465, 2089670227737444484, 252201718962454528, 9007217053270016, 9843742885542887424, 5910974514203139, 1477743628713984, 369998856886435840, 74485315712133712, 23089744196244, 3848290700928, 1717986919328, 154621348160, 10])
  | 7, 167 => (fromLimbs [13835058141181509655, 9254937113017861193, 1441151885629197602, 2449958198531063808, 9943947977410215936, 153122387383111984, 28147532185468928, 5847642641166630912, 2395287978213376, 545358038228992, 8796093069312, 9332654696576512, 10214463024173952, 1168231105056, 1446298265191876920, 28])
  | 7, 168 => (fromLimbs [4611774539850891560, 1630312157553885185, 1441151886127267841, 648528800459522048, 522417627969093921, 2481483394716794880, 9555512509389681677, 8725724282880003, 2814749768187904, 246290604826624, 13194215565312, 9332654696579584, 5772436048000, 1746441880832, 566935683088, 16893008])
  | 7, 169 => (fromLimbs [13835058121854156837, 8070760752903882825, 2594073390739361314, 2882303762557313796, 5332261958999605345, 94575592246083872, 15920945838948352, 6063259091206144, 2392537303252992, 686095459483648, 101155682729984, 34084881566208, 5771514655079927680, 1717986919401, 145805549764840, 1249944654])
  | 7, 170 => (fromLimbs [6530308606351688231, 8070609020836118534, 10664523918303299618, 2089670227301236736, 558446354003656704, 1333065489731026944, 28147652445077518, 6514095365685248, 2181431070621696, 369435907170304, 37330618786314240, 10995149967872, 5783211807744, 2267742733024, 515400665104, 16906])
  | 7, 171 => (fromLimbs [13835058066019581980, 14987979575458415689, 6052837899588599809, 2696108632667324416, 252201579417960448, 153123633489772544, 15762598708903936, 10414574140129280, 985162418683904, 52776627380224, 92358994116608, 26388283412480, 5998946436262134400, 962072675365, 586968207680, 82450])
  | 7, 172 => (fromLimbs [83751862297, 17293822578229510152, 11240984674480160769, 2882323012878410504, 4773886184540946690, 139611588509303092, 25895697864720384, 11259038294736896, 2181431069573120, 439804651151360, 131941395376128, 18691697684480, 6322232267776, 3958585457378336, 15348558471163281672, 1712718])
  | 7, 173 => (fromLimbs [4611686037754740767, 2305851963683635202, 9511602415825059842, 216172782214447104, 5332261959049936896, 166633186248360224, 37154696933146624, 6473924464738304, 1759218604998656, 10165310454231179264, 145135644524544, 15393162801664, 235394169512660864, 3679446942876704, 360777451832, 637633614])
  | 7, 174 => (fromLimbs [13835058128296607774, 9223394169358123017, 11240984674882816530, 2089670227583566152, 5332261959133822976, 2485987115114954800, 9521735520912749581, 16215491933327458307, 2344616187256537088, 299067162977616, 162727771846656, 15393162805760, 7971533263744, 2336462209472, 292057776224, 1250018382])
  | 7, 175 => (fromLimbs [13835058091789385762, 2305871755429806087, 10664523920968777730, 1945555039393153024, 450360033679507456, 2485986994337873920, 9843742907155166284, 6473924468151553, 1759220224720896, 153808482586615808, 73355645429037652, 15414667267584, 9345848838272, 1658932184320, 584115552456, 62])
  | 7, 176 => (fromLimbs [756685085498933262, 1152921521249847370, 8935141664058507265, 2017612633632407552, 378302368908836864, 1328561976592302080, 4910049493761130510, 7599824375250945, 1618481394221056, 5197840065241522176, 61572651184212, 18691697684992, 9070970933504, 1718005933312, 533247234360, 148046])
  | 7, 177 => (fromLimbs [13835058127042531879, 10376333282794086473, 11240984673809072129, 966727062985376132, 558446353835884544, 2486725987536994304, 15762598707025040, 10977525199667200, 211108121280512, 246290604695552, 217474603881089024, 26553794973184, 10170482559616, 1729422705920, 360777252992, 28])
  | 7, 178 => (fromLimbs [4611686069966995470, 14987979580826976260, 4035225268003012609, 360287970659401728, 9946622406460178721, 180143985176691252, 10133127233536000, 6473924469587968, 2614832164898504704, 598134325714944, 149533581449216, 25288767446016, 82271782182061824, 824636088608, 635655160056, 115210])
  | 7, 179 => (fromLimbs [13836334122278060053, 8070620015952408649, 11240984674345945618, 648518347482333576, 720575940429611105, 121597189945294848, 34903197914497024, 6991075912935538688, 2322168558649344, 247012364976128, 164552910212990976, 9614129673293334, 9070970932885, 1145210079806496, 5141987124744504, 54])
  | 7, 180 => (fromLimbs [4611686091441889541, 10997819173156945927, 7205759405671877648, 1513209475903782912, 450359962745438208, 2486620382881120256, 38280596850095244, 3987383285317632, 1618491325186048, 686095255904256, 73205484177401856, 22843453578681344, 6871947677568, 2267742732736, 360777252936, 1712720])
  | 7, 181 => (fromLimbs [13835058055282163746, 9223391986977875015, 11240984673277971746, 2377900603957641608, 522417556892418048, 63050394812547072, 23643898061520896, 2460977509337923584, 1750141036443145472, 299067634933760, 94180085940224, 18691697687552, 10720243651456, 1443109012544, 429496729672, 598608])
  | 7, 182 => (fromLimbs [4611686048492158981, 9223372048129064961, 8935141661105720850, 1008806317504069632, 378302368875282432, 2481483394750349312, 9555543334642602125, 11259003402190852, 1477743628550144, 437535259110752256, 136339441920000, 5497558146048, 5776017979829388416, 2542620640037, 429496863032, 49744])
  | 7, 183 => (fromLimbs [13835058100379320353, 8070450544595959814, 864691130334187026, 1801439852223266816, 558446353970102272, 63050394812547072, 316377873839030272, 4797171988561922, 1196268651708416, 404620279136256, 149533581436928, 15393162801152, 9345848837376, 2130303779360, 360777253112])
  | 8, 0 => (fromLimbs [13835058066019606824, 5764607525718732873, 11240984671124717568, 1008807151096837124, 90071992589352960, 121597310816747520, 4944952390873251840, 10977524092895233, 2814749768122368, 246290604900352, 235489002390564864, 15393192300032, 11340362937308032, 2061584302528, 687194966328, 16976])
  | 8, 1 => (fromLimbs [35817879765031, 9223829592605720586, 11529215049423932434, 2882303761550672452, 720575940496722177, 1328561890080587776, 3377704170684421, 3940652933840896, 2903062543206711296, 299067162869760, 73359415856150528, 22842354083975168, 14717787809289216, 1580547965472, 85899346240, 80])
  | 8, 2 => (fromLimbs [4611686076409446423, 8070617816392269832, 11240984673943290386, 1945555040164904960, 306244774988349440, 103582791511310336, 23643898064142336, 13918093176134828032, 2744381301063684, 369435907260416, 235489002390632448, 42881247235584, 10995225367424, 2835090732221472, 360779614520, 78])
  | 8, 3 => (fromLimbs [47244640265, 5764612079457667146, 11240984675151249408, 1008834913731879684, 252201579459903488, 153122387401900032, 6755399444201472, 7036874422878208, 70368744341504, 35184372113408, 39582452760576, 9895604666368, 10995116281984, 2680069039360, 670014898424, 131662])
  | 8, 4 => (fromLimbs [9223372094836834309, 5764607543972200451, 864691133286973442, 2882323150308114432, 378302817850359808, 27022259807846400, 45035996276326400, 9306688635368505344, 211106233614340, 87961402400768, 127543500421120, 36283883727360, 11340088050978432, 5086890545906944, 427297706344488, 107088])
  | 8, 5 => (fromLimbs [106186623942695, 3458786662966895690, 11240984673272201216, 2882303762859295620, 666537592048582689, 130604389216813056, 9556638409287532544, 10977563321958401, 3767824038249594880, 703687441850369, 175921860507648, 9895604652544, 4584963487827072, 2267743528160, 10138167225354560, 28])
  | 8, 6 => (fromLimbs [10737418271, 16140901082212597770, 11529215046739558400, 2810247414328328324, 5314250174120329216, 27021701462098228, 28147497684172800, 6473924469456896, 2181431069605888, 686095255805952, 171523864870912, 5497591844864, 2473901162624, 2748789171424, 154618822776, 74318])
  | 8, 7 => (fromLimbs [85899345929, 9223682258047673418, 5188146771938791442, 1945557522823774208, 90071992622907392, 76561280183304192, 45035996287860736, 10977524093943808, 4055984045657554944, 650910883971072, 101155069822976, 40856752576535552, 9345848841088, 20567945545516288, 990230479896888, 18])
  | 8, 8 => (fromLimbs [85899673895, 10376293562399600714, 11529215049423912960, 360287970961391616, 5314252510574149632, 22517998155726896, 19140298436771840, 10977524092502016, 2744381301030912, 87960930263040, 109388212824258560, 15393162809344, 549755814528, 40552737611449120, 154619218232, 4])
  | 8, 9 => (fromLimbs [4611686048492159005, 9223548117092139010, 11529215048887044370, 2810246168452277252, 702561541911740641, 180144088794791936, 332140472519098368, 2533274794459171, 633318698909696, 598134325649408, 37330618786293760, 40856752576544256, 4672924423040, 1427647139292416, 584115552576, 78])
  | 8, 10 => (fromLimbs [13835058139034026018, 8070450544595959815, 11240992406092382210, 2810248101523095684, 720576252099952640, 1328563127645634560, 37154696946253901, 1407374885388288, 1477743627894784, 149304882959278080, 101155069765632, 36354252460805632, 10720238375936, 39426768985129248, 670014898248, 1704526])
  | 8, 11 => (fromLimbs [13835058061724614685, 8070450533321670656, 11529215047947519250, 2882303762288874052, 198161134858011905, 180144088794791936, 32651118927937536, 1407374888665088, 2814750850547712, 439804651429888, 109951314378752, 42880982994944, 81145882277352320, 343597383968, 708755507775800, 54])
  | 8, 12 => (fromLimbs [85899383080, 1152921515881283658, 2594073388183977985, 2810246864606068736, 414331443079020544, 40532414446960640, 19140298421043200, 2389159602323587072, 2903062541049626625, 5193354057800032256, 181441410561032192, 9895604669952, 157707350818427776, 2835022012744960, 395137190208, 80])
  | 8, 13 => (fromLimbs [49392189736, 8070450534932285514, 2594113007378236434, 2522015791897903104, 18014398685642752, 1328561890080587776, 332140472531681284, 1688849865375796, 2903132909794426880, 158329674702848, 136339441926144, 23089744192000, 158833250732643200, 2680061961472, 687194767672, 655952])
  | 8, 14 => (fromLimbs [13835058139034025990, 2305856362267017225, 11529215046336905218, 216174166401875968, 90071992857788416, 1328561890156085248, 4943826490950680590, 11258999071178787, 2814749767270400, 869898415524454400, 162727720990720, 42880953502208, 81146157153124992, 2680061437184, 5423478542958792, 42])
  | 8, 15 => (fromLimbs [4611686029165383975, 8070450534932283398, 7205766040591007745, 1224998487435771904, 378305119961219072, 63050394793672704, 32651097318883328, 15071296152995627008, 2322168559140868, 474989023526912, 175921860526080, 63374750713383424, 4398046511488, 2130303779616, 16])
  | 9, 0 => (fromLimbs [83751862311, 8070450553185894410, 5234491394])
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 14 0 (CN s)
def cutCheck (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry Dom0.dm Dom0.roots 4 s ws hint
  | 1 => checkCutEntry Dom1.dm Dom1.roots 4 s ws hint
  | 2 => checkCutEntry Dom10.dm Dom10.roots 5 s ws hint
  | 3 => checkCutEntry Dom11.dm Dom11.roots 5 s ws hint
  | 4 => checkCutEntry Dom12.dm Dom12.roots 5 s ws hint
  | 5 => checkCutEntry Dom30.dm Dom30.roots 7 s ws hint
  | 6 => checkCutEntry Dom13.dm Dom13.roots 5 s ws hint
  | 7 => checkCutEntry Dom3.dm Dom3.roots 4 s ws hint
  | 8 => checkCutEntry Dom14.dm Dom14.roots 5 s ws hint
  | 9 => checkCutEntry Dom31.dm Dom31.roots 7 s ws hint
  | 10 => checkCutEntry Dom15.dm Dom15.roots 4 s ws hint
  | 11 => checkCutEntry Dom4.dm Dom4.roots 4 s ws hint
  | 12 => checkCutEntry Dom16.dm Dom16.roots 5 s ws hint
  | 13 => checkCutEntry Dom17.dm Dom17.roots 5 s ws hint
  | 14 => checkCutEntry Dom32.dm Dom32.roots 6 s ws hint
  | 15 => checkCutEntry Dom5.dm Dom5.roots 4 s ws hint
  | 16 => checkCutEntry Dom6.dm Dom6.roots 4 s ws hint
  | 17 => checkCutEntry Dom18.dm Dom18.roots 5 s ws hint
  | 18 => checkCutEntry Dom7.dm Dom7.roots 4 s ws hint
  | 19 => checkCutEntry Dom19.dm Dom19.roots 5 s ws hint
  | 20 => checkCutEntry Dom20.dm Dom20.roots 5 s ws hint
  | 21 => checkCutEntry Dom33.dm Dom33.roots 6 s ws hint
  | 22 => checkCutEntry Dom8.dm Dom8.roots 4 s ws hint
  | 23 => checkCutEntry Dom21.dm Dom21.roots 5 s ws hint
  | 24 => checkCutEntry Dom22.dm Dom22.roots 5 s ws hint
  | 25 => checkCutEntry Dom34.dm Dom34.roots 6 s ws hint
  | 26 => checkCutEntry Dom9.dm Dom9.roots 4 s ws hint
  | 27 => checkCutEntry Dom23.dm Dom23.roots 5 s ws hint
  | 28 => checkCutEntry Dom24.dm Dom24.roots 5 s ws hint
  | 29 => checkCutEntry Dom35.dm Dom35.roots 6 s ws hint
  | 30 => checkCutEntry Dom25.dm Dom25.roots 5 s ws hint
  | 31 => checkCutEntry Dom36.dm Dom36.roots 6 s ws hint
  | 32 => checkCutEntry Dom26.dm Dom26.roots 5 s ws hint
  | 33 => checkCutEntry Dom37.dm Dom37.roots 6 s ws hint
  | 34 => checkCutEntry Dom38.dm Dom38.roots 6 s ws hint
  | 35 => checkCutEntry Dom27.dm Dom27.roots 5 s ws hint
  | 36 => checkCutEntry Dom28.dm Dom28.roots 5 s ws hint
  | 37 => checkCutEntry Dom39.dm Dom39.roots 6 s ws hint
  | 38 => checkCutEntry Dom29.dm Dom29.roots 5 s ws hint
  | 39 => checkCutEntry Dom40.dm Dom40.roots 8 s ws hint
  | 40 => checkCutEntry Dom41.dm Dom41.roots 8 s ws hint
  | _ => false
def otherHints : Nat → Nat → List (List Nat × Nat)
  | 7, 1771065033 => [([11529215048752824320, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], 9)]
  | 7, 2197992406 => [([11529215048752824320, 12249977906276641280, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], 49417)]
  | 7, 3330985936 => [([11529215048752824320, 12297829382473034410, 14757395258967641292, 17294086455919964160, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], 573705)]
  | 7, 2415487734 => [([12297829382473034410, 13835058058503389184, 14757395258967641292, 17361376567555522560, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320], 9)]
  | 6, 540671447 => [([12297829382473034410, 14757395258967641292, 16140901068253954048, 17149969068787297792, 17361641481138401520, 18446462603027742720, 18446744069414584320], 889213449)]
  | _, _ => []
def selectedHint (s h : Nat) (ws : List Nat) (base : Nat) : Nat :=
  match (otherHints s h).find? (fun ent => ent.1.length == ws.length && ent.1.all (fun w => ws.contains w)) with
  | some ent => ent.2
  | none => base
def cutH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && cutCheck s ws (selectedHint s h ws (fld (CV s (i / 32)) 31 (i % 32)))
def cut (s : Nat) (ws : List Nat) := cutH s (hk 0 ws) ws
theorem cutSound {s ws} (h : cutH s (hk 0 ws) ws = true) : ¬ RunD dm (tar &&& dm) s ws := by
  unfold cutH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold cutCheck at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom0.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom1.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom10.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom11.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom12.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom30.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom13.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom3.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom14.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom31.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom15.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom4.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom16.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom17.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom32.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom5.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom6.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom18.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom7.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom19.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom20.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom33.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom8.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom21.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom22.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom34.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom9.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom23.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom24.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom35.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom25.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom36.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom26.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom37.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom38.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom27.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom28.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom39.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom29.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom40.lower _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Dom41.lower _ hc
  · contradiction
def Z (s : Nat) := bar dm (tar &&& dm) pairs as₁ as₂ (maskP pairs.length) SD SS NN htAt idxH orient 0 [] cutH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x0 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x6 : ∀ i, 6 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x12 : ∀ i, 12 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5x18 : ∀ i, 18 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 18 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split (range_split z5x0 z5x6) (range_split z5x12 z5x18))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x0 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x6 : ∀ i, 6 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x12 : ∀ i, 12 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x18 : ∀ i, 18 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x24 : ∀ i, 24 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x30 : ∀ i, 30 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 30 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x36 : ∀ i, 36 ≤ i → i < 42 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x42 : ∀ i, 42 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x54 : ∀ i, 54 ≤ i → i < 60 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x60 : ∀ i, 60 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x66 : ∀ i, 66 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x72 : ∀ i, 72 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x78 : ∀ i, 78 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x84 : ∀ i, 84 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x90 : ∀ i, 90 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x96 : ∀ i, 96 ≤ i → i < 102 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x102 : ∀ i, 102 ≤ i → i < 108 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x108 : ∀ i, 108 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x114 : ∀ i, 114 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 114 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x120 : ∀ i, 120 ≤ i → i < 126 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x126 : ∀ i, 126 ≤ i → i < 132 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x132 : ∀ i, 132 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x138 : ∀ i, 138 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x144 : ∀ i, 144 ≤ i → i < 150 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x150 : ∀ i, 150 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 150 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x156 : ∀ i, 156 ≤ i → i < 162 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x162 : ∀ i, 162 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 162 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x168 : ∀ i, 168 ≤ i → i < 174 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x174 : ∀ i, 174 ≤ i → i < 180 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 174 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x180 : ∀ i, 180 ≤ i → i < 186 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x186 : ∀ i, 186 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 186 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x192 : ∀ i, 192 ≤ i → i < 198 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x198 : ∀ i, 198 ≤ i → i < 204 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 198 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x204 : ∀ i, 204 ≤ i → i < 210 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6x210 : ∀ i, 210 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 210 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 216 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6x0 z6x6) (range_split z6x12 z6x18)) (range_split (range_split z6x24 z6x30) (range_split z6x36 (range_split z6x42 z6x48)))) (range_split (range_split (range_split z6x54 z6x60) (range_split z6x66 z6x72)) (range_split (range_split z6x78 z6x84) (range_split z6x90 (range_split z6x96 z6x102))))) (range_split (range_split (range_split (range_split z6x108 z6x114) (range_split z6x120 z6x126)) (range_split (range_split z6x132 z6x138) (range_split z6x144 (range_split z6x150 z6x156)))) (range_split (range_split (range_split z6x162 z6x168) (range_split z6x174 z6x180)) (range_split (range_split z6x186 z6x192) (range_split z6x198 (range_split z6x204 z6x210))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x0 : ∀ i, 0 ≤ i → i < 6 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x6 : ∀ i, 6 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x12 : ∀ i, 12 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x18 : ∀ i, 18 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x24 : ∀ i, 24 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x30 : ∀ i, 30 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 30 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x36 : ∀ i, 36 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x42 : ∀ i, 42 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x48 : ∀ i, 48 ≤ i → i < 54 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x54 : ∀ i, 54 ≤ i → i < 60 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x60 : ∀ i, 60 ≤ i → i < 66 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x66 : ∀ i, 66 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x72 : ∀ i, 72 ≤ i → i < 78 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x78 : ∀ i, 78 ≤ i → i < 84 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x84 : ∀ i, 84 ≤ i → i < 90 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x90 : ∀ i, 90 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x96 : ∀ i, 96 ≤ i → i < 102 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x102 : ∀ i, 102 ≤ i → i < 108 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x108 : ∀ i, 108 ≤ i → i < 114 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x114 : ∀ i, 114 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 114 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x120 : ∀ i, 120 ≤ i → i < 126 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x126 : ∀ i, 126 ≤ i → i < 132 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x132 : ∀ i, 132 ≤ i → i < 138 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x138 : ∀ i, 138 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x144 : ∀ i, 144 ≤ i → i < 150 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x150 : ∀ i, 150 ≤ i → i < 156 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 150 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x156 : ∀ i, 156 ≤ i → i < 162 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x162 : ∀ i, 162 ≤ i → i < 168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 162 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x168 : ∀ i, 168 ≤ i → i < 174 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x174 : ∀ i, 174 ≤ i → i < 180 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 174 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x180 : ∀ i, 180 ≤ i → i < 186 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x186 : ∀ i, 186 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 186 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x192 : ∀ i, 192 ≤ i → i < 198 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x198 : ∀ i, 198 ≤ i → i < 204 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 198 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x204 : ∀ i, 204 ≤ i → i < 210 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x210 : ∀ i, 210 ≤ i → i < 216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 210 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x216 : ∀ i, 216 ≤ i → i < 222 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x222 : ∀ i, 222 ≤ i → i < 228 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 222 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x228 : ∀ i, 228 ≤ i → i < 234 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x234 : ∀ i, 234 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 234 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x240 : ∀ i, 240 ≤ i → i < 246 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x246 : ∀ i, 246 ≤ i → i < 252 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 246 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x252 : ∀ i, 252 ≤ i → i < 258 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x258 : ∀ i, 258 ≤ i → i < 264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 258 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x264 : ∀ i, 264 ≤ i → i < 270 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x270 : ∀ i, 270 ≤ i → i < 276 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 270 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x276 : ∀ i, 276 ≤ i → i < 282 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x282 : ∀ i, 282 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 282 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x288 : ∀ i, 288 ≤ i → i < 294 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x294 : ∀ i, 294 ≤ i → i < 300 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 294 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x300 : ∀ i, 300 ≤ i → i < 306 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x306 : ∀ i, 306 ≤ i → i < 312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 306 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x312 : ∀ i, 312 ≤ i → i < 318 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x318 : ∀ i, 318 ≤ i → i < 324 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 318 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x324 : ∀ i, 324 ≤ i → i < 330 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x330 : ∀ i, 330 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 330 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x336 : ∀ i, 336 ≤ i → i < 342 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x342 : ∀ i, 342 ≤ i → i < 348 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 342 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x348 : ∀ i, 348 ≤ i → i < 354 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x354 : ∀ i, 354 ≤ i → i < 360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 354 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x360 : ∀ i, 360 ≤ i → i < 366 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x366 : ∀ i, 366 ≤ i → i < 372 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 366 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x372 : ∀ i, 372 ≤ i → i < 378 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x378 : ∀ i, 378 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 378 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x384 : ∀ i, 384 ≤ i → i < 390 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x390 : ∀ i, 390 ≤ i → i < 396 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 390 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x396 : ∀ i, 396 ≤ i → i < 402 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x402 : ∀ i, 402 ≤ i → i < 408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 402 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x408 : ∀ i, 408 ≤ i → i < 414 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x414 : ∀ i, 414 ≤ i → i < 420 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 414 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x420 : ∀ i, 420 ≤ i → i < 426 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x426 : ∀ i, 426 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 426 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x432 : ∀ i, 432 ≤ i → i < 438 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x438 : ∀ i, 438 ≤ i → i < 444 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 438 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x444 : ∀ i, 444 ≤ i → i < 450 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x450 : ∀ i, 450 ≤ i → i < 456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 450 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x456 : ∀ i, 456 ≤ i → i < 462 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x462 : ∀ i, 462 ≤ i → i < 468 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 462 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x468 : ∀ i, 468 ≤ i → i < 474 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x474 : ∀ i, 474 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 474 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x480 : ∀ i, 480 ≤ i → i < 486 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x486 : ∀ i, 486 ≤ i → i < 492 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 486 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x492 : ∀ i, 492 ≤ i → i < 498 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x498 : ∀ i, 498 ≤ i → i < 504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 498 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x504 : ∀ i, 504 ≤ i → i < 510 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x510 : ∀ i, 510 ≤ i → i < 516 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 510 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x516 : ∀ i, 516 ≤ i → i < 522 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x522 : ∀ i, 522 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 522 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x528 : ∀ i, 528 ≤ i → i < 534 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x534 : ∀ i, 534 ≤ i → i < 540 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 534 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7x540 : ∀ i, 540 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 540 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 544 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7x0 z7x6) (range_split z7x12 (range_split z7x18 z7x24))) (range_split (range_split z7x30 (range_split z7x36 z7x42)) (range_split z7x48 (range_split z7x54 z7x60)))) (range_split (range_split (range_split z7x66 z7x72) (range_split z7x78 (range_split z7x84 z7x90))) (range_split (range_split z7x96 (range_split z7x102 z7x108)) (range_split z7x114 (range_split z7x120 z7x126))))) (range_split (range_split (range_split (range_split z7x132 z7x138) (range_split z7x144 (range_split z7x150 z7x156))) (range_split (range_split z7x162 (range_split z7x168 z7x174)) (range_split z7x180 (range_split z7x186 z7x192)))) (range_split (range_split (range_split z7x198 (range_split z7x204 z7x210)) (range_split z7x216 (range_split z7x222 z7x228))) (range_split (range_split z7x234 (range_split z7x240 z7x246)) (range_split z7x252 (range_split z7x258 z7x264)))))) (range_split (range_split (range_split (range_split (range_split z7x270 z7x276) (range_split z7x282 (range_split z7x288 z7x294))) (range_split (range_split z7x300 (range_split z7x306 z7x312)) (range_split z7x318 (range_split z7x324 z7x330)))) (range_split (range_split (range_split z7x336 (range_split z7x342 z7x348)) (range_split z7x354 (range_split z7x360 z7x366))) (range_split (range_split z7x372 (range_split z7x378 z7x384)) (range_split z7x390 (range_split z7x396 z7x402))))) (range_split (range_split (range_split (range_split z7x408 z7x414) (range_split z7x420 (range_split z7x426 z7x432))) (range_split (range_split z7x438 (range_split z7x444 z7x450)) (range_split z7x456 (range_split z7x462 z7x468)))) (range_split (range_split (range_split z7x474 (range_split z7x480 z7x486)) (range_split z7x492 (range_split z7x498 z7x504))) (range_split (range_split z7x510 (range_split z7x516 z7x522)) (range_split z7x528 (range_split z7x534 z7x540)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x0 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x6 : ∀ i, 6 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x12 : ∀ i, 12 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x18 : ∀ i, 18 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 18 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x24 : ∀ i, 24 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x30 : ∀ i, 30 ≤ i → i < 36 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 30 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x36 : ∀ i, 36 ≤ i → i < 42 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x42 : ∀ i, 42 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 42 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x48 : ∀ i, 48 ≤ i → i < 54 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x54 : ∀ i, 54 ≤ i → i < 60 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 54 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x60 : ∀ i, 60 ≤ i → i < 66 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x66 : ∀ i, 66 ≤ i → i < 72 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 66 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x72 : ∀ i, 72 ≤ i → i < 78 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x78 : ∀ i, 78 ≤ i → i < 84 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 78 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x84 : ∀ i, 84 ≤ i → i < 90 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x90 : ∀ i, 90 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 90 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x96 : ∀ i, 96 ≤ i → i < 102 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x102 : ∀ i, 102 ≤ i → i < 108 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 102 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x108 : ∀ i, 108 ≤ i → i < 114 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x114 : ∀ i, 114 ≤ i → i < 120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 114 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x120 : ∀ i, 120 ≤ i → i < 126 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x126 : ∀ i, 126 ≤ i → i < 132 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 126 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x132 : ∀ i, 132 ≤ i → i < 138 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x138 : ∀ i, 138 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 138 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x144 : ∀ i, 144 ≤ i → i < 150 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x150 : ∀ i, 150 ≤ i → i < 156 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 150 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x156 : ∀ i, 156 ≤ i → i < 162 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x162 : ∀ i, 162 ≤ i → i < 168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 162 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x168 : ∀ i, 168 ≤ i → i < 174 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x174 : ∀ i, 174 ≤ i → i < 180 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 174 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x180 : ∀ i, 180 ≤ i → i < 186 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x186 : ∀ i, 186 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 186 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x192 : ∀ i, 192 ≤ i → i < 198 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x198 : ∀ i, 198 ≤ i → i < 204 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 198 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x204 : ∀ i, 204 ≤ i → i < 210 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x210 : ∀ i, 210 ≤ i → i < 216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 210 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x216 : ∀ i, 216 ≤ i → i < 222 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x222 : ∀ i, 222 ≤ i → i < 228 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 222 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x228 : ∀ i, 228 ≤ i → i < 234 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x234 : ∀ i, 234 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 234 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x240 : ∀ i, 240 ≤ i → i < 246 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8x246 : ∀ i, 246 ≤ i → i < 247 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 246 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 247 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8x0 z8x6) (range_split z8x12 (range_split z8x18 z8x24))) (range_split (range_split z8x30 z8x36) (range_split z8x42 (range_split z8x48 z8x54)))) (range_split (range_split (range_split z8x60 z8x66) (range_split z8x72 (range_split z8x78 z8x84))) (range_split (range_split z8x90 (range_split z8x96 z8x102)) (range_split z8x108 (range_split z8x114 z8x120))))) (range_split (range_split (range_split (range_split z8x126 z8x132) (range_split z8x138 (range_split z8x144 z8x150))) (range_split (range_split z8x156 z8x162) (range_split z8x168 (range_split z8x174 z8x180)))) (range_split (range_split (range_split z8x186 z8x192) (range_split z8x198 (range_split z8x204 z8x210))) (range_split (range_split z8x216 (range_split z8x222 z8x228)) (range_split z8x234 (range_split z8x240 z8x246))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9x0 : ∀ i, 0 ≤ i → i < 6 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9x6 : ∀ i, 6 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 6 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9x12 : ∀ i, 12 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9x18 : ∀ i, 18 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 18 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split (range_split z9x0 z9x6) (range_split z9x12 z9x18))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10x0 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := z10x0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
theorem hbar (s : Nat) (hs : s < 11) : ∀ i < NN s, ¬ RunD dm (tar &&& dm) s (SS s i) :=
  bar_all (T := tar) (ori := orient) (seed := 0) (pool := []) (by decide +kernel) rfl rfl rfl SD_eq (by decide +kernel) (fun h => orient_sound h) cutSound checked s (by omega)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootsOK : ∀ s : Fin 11, xsM.length ≤ s.val + 1 → (!coversP pairs s.val xsM || cut s.val xsM || found SS NN idx s.val xsM) = true := by decide +kernel
theorem exFull : ∀ s < 11, ¬ RunD dm (tar &&& dm) s xsM :=
  closeRoot pairs (by decide +kernel) (by decide +kernel) hbar (fun s hs hh => rootsOK ⟨s, hs⟩ hh) cutSound
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dm roots tar 11 :=
  closeLower pairs exFull (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Dom42

def dom_63 : Nat := Dom42.dm
def roots_63 : List Nat := Dom42.roots
def goal_63 : Nat := Dom42.tar
theorem low_63 : Lower dom_63 roots_63 goal_63 11 := Dom42.lower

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

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [6, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387781351560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨circuit, by simp [circuit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem tableBits : ∀ r : Fin 64, goal_63.testBit r.val = (17215265387781351560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387781351560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215265387781351560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 tableBits (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_78325__k11_aux

theorem PEqualNP.Outside.V_meta_78325__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387781351560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215265387781351560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78325__k11_aux.upper, PEqualNP.Outside.V_meta_78325__k11_aux.lower⟩
