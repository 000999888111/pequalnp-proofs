import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_75807__k10_aux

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
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 64 then 18446744073709551615 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let a0 := (((w &&& 4294967295) ^^^ seed) * 2654435761) &&& 4294967295
  let a1 := (((a0 ^^^ (a0 >>> 16)) * 2246822519) +
            ((((w >>> 32) &&& 4294967295) ^^^ seed) * 3266489917) +
            ((((w >>> 64) &&& 4294967295) ^^^ seed) * 668265263) +
            ((((w >>> 96) &&& 4294967295) ^^^ seed) * 374761393) +
            ((((w >>> 128) &&& 4294967295) ^^^ seed) * 1274126177) +
            ((((w >>> 160) &&& 4294967295) ^^^ seed) * 2869860233) +
            ((((w >>> 192) &&& 4294967295) ^^^ seed) * 1640531527) +
            ((((w >>> 224) &&& 4294967295) ^^^ seed) * 2654435761)) &&& 4294967295
  let y := ((a1 ^^^ (a1 >>> 16)) * 2246822519) &&& 4294967295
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
def RunK (d y : Nat) (t : ℕ) (nn : Bool) (ws : List Nat) : Prop :=
  ∀ P : ℕ → Bool → List Nat → Prop, P 0 false [y] →
    (∀ {s nn xs zs}, List.Perm xs zs → P s nn xs → P s nn zs) →
    (∀ {s a r} (next_nn save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s next_nn (negD d a :: kept save a r) → P (s + 1) true (a :: r)) →
    (∀ {s nn a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) nn (a :: b :: r)) → P t nn ws

section
variable {d y : Nat}

theorem RunK.done : RunK d y 0 false [y] := fun _ dn _ _ _ => dn
theorem RunK.perm {s nn xs zs} (p : List.Perm xs zs) (h : RunK d y s nn xs) :
    RunK d y s nn zs := fun P dn q u b => q p (h P dn q u b)
theorem RunK.one {s a r} (next_nn save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunK d y s next_nn (negD d a :: kept save a r)) :
    RunK d y (s + 1) true (a :: r) := fun P dn q u b => u next_nn save h0 hd hm (h P dn q u b)
theorem RunK.two {s nn a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunK d y s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunK d y (s + 1) nn (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem RunK.fold {P : ∀ t nn ws, RunK d y t nn ws → Prop}
    (done : P 0 false [y] RunK.done)
    (perm : ∀ {s nn xs zs} (hp : List.Perm xs zs) (h : RunK d y s nn xs),
      P s nn xs h → P s nn zs (RunK.perm hp h))
    (one : ∀ {s a r} (next_nn save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunK d y s next_nn (negD d a :: kept save a r)),
      P _ _ _ h → P _ _ _ (RunK.one next_nn save h0 hd hm h))
    (two : ∀ {s nn a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunK d y s nn ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ _ h → P _ _ _ (RunK.two c ka kb h0 hd hm h))
    {t nn ws} (h : RunK d y t nn ws) : P t nn ws h := by
  have hex := h (fun s nn xs => ∃ h' : RunK d y s nn xs, P s nn xs h')
    ⟨RunK.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨RunK.perm hp h', perm hp h' ih⟩)
    (fun next_nn k h0 hd hm ⟨h', ih⟩ => ⟨RunK.one next_nn k h0 hd hm h', one next_nn k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨RunK.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem runD_to_runK {d y s ws} (h : RunD d y s ws) :
    RunK d y s false ws ∨ RunK d y s true ws := by
  induction h using Run.fold with
  | done => exact Or.inl RunK.done
  | perm hp _ ih => exact ih.elim (fun h => Or.inl (RunK.perm hp h)) (fun h => Or.inr (RunK.perm hp h))
  | one save h0 hd hm _ ih =>
    exact ih.elim (fun h => Or.inr (RunK.one false save h0 hd hm h))
      (fun h => Or.inr (RunK.one true save h0 hd hm h))
  | two c ka kb h0 hd hm _ ih =>
    exact ih.elim (fun h => Or.inl (RunK.two c ka kb h0 hd hm h))
      (fun h => Or.inr (RunK.two c ka kb h0 hd hm h))

theorem runK_to_runD {d y s nn ws} (h : RunK d y s nn ws) : RunD d y s ws := by
  induction h using RunK.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp ih
  | one _ save h0 hd hm _ ih => exact Run.one save h0 hd hm ih
  | two c ka kb h0 hd hm _ ih => exact Run.two c ka kb h0 hd hm ih

theorem runK_zero {d y t nn ws} (h : RunK d y t nn ws) :
    t = 0 → nn = false ∧ ws = [y] := by
  induction h using RunK.fold with
  | done => simp
  | perm p _ ih =>
    intro ht
    obtain ⟨hnn, hws⟩ := ih ht
    rw [hws] at p
    exact ⟨hnn, List.perm_singleton.1 p.symm⟩
  | one => simp
  | two => simp

theorem runK_len {d y s nn ws} (h : RunK d y s nn ws) :
    ws.length ≤ (if nn then s else s + 1) := by
  induction h using RunK.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one next_nn save _ _ _ _ ih => cases next_nn <;> cases save <;> simp_all [kept] <;> omega
  | @two _ nn _ _ _ conj ka kb _ _ _ _ ih => cases nn <;> cases conj <;> cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem runK_bits_le {d y s nn ws} (h : RunK d y s nn ws) (hnn : nn = false) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using RunK.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih hnn (fun w h => hw w (hp.mem_iff.1 h))
  | one => simp at hnn
  | two conj ka kb _ _ _ _ ih =>
    apply ih hnn
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hm
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false,
        Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · rw [mem_kept, mem_kept] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem applyMoves_runK {d Y s nn} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunK d Y s nn ws) :
    RunK d Y s nn (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using RunK.fold with
  | done => exact RunK.done
  | perm hp _ ih => exact RunK.perm (hp.map _) ih
  | @one s a r next_nn save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine RunK.one next_nn save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s nn a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine RunK.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem pickMin_runK {dm Y u nn} (seed : Nat) (orig : List Nat) (h0 : RunK dm Y u nn orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunK dm Y u nn best →
      RunK dm Y u nn (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runK seed orig h0 rest _ _ hok.2 (applyMoves_runK ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runK seed orig h0 rest best bestH hok.2 hb

def coversK (pairs : List (Nat × Nat)) (nn : Bool) (ws : List Nat) : Bool :=
  if !nn then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversK_ok {d T s nn} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunK d (T &&& d) s nn ws) : coversK pairs nn ws = true := by
  cases nn with
  | false =>
    simp only [coversK, Bool.not_false, ↓reduceIte, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runK_bits_le h rfl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  | true =>
    simp only [coversK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd (runK_to_runD h) u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def coversDK (mp : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat)) : Bool :=
  if !nn then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversDK_eq (pairs : List (Nat × Nat)) (nn : Bool) (ws : List Nat) :
    coversDK (maskP pairs.length) nn (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversK pairs nn ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  cases nn with
  | false =>
    simp only [coversDK, coversK, Bool.not_false, ↓reduceIte]
    apply Bool.eq_iff_iff.2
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
  | true =>
    simp only [coversDK, coversK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.2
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

theorem cov3_coversDK (mp : Nat) (nn : Bool) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    ((cov3 mp (!nn) rest).1 ||| colB mp (!nn) dw.2 == mp) = coversDK mp nn (dw :: rest) := by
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
  cases nn <;> simp only [coversDK, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact congrArg (· == mp) (hf true)
  · exact congrArg (· == mp) (hf false)

def nextK (dm s : Nat) (nn : Bool) (ws : List Nat) (f : Bool → List Nat → Bool) : Bool :=
  let len := ws.length
  let maxBin := if nn then s else s + 1
  ws.any fun a =>
    let ra := ws.erase a
    (nn &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         ((len ≤ s + 1 && f false (w :: ra)) ||
          (len + 1 ≤ s + 1 && f false (w :: a :: ra)) ||
          (len ≤ s && f true (w :: ra)) ||
          (len + 1 ≤ s && f true (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            ((len - 1 ≤ maxBin && f nn (w :: r)) ||
             (len ≤ maxBin && (f nn (w :: a :: r) || f nn (w :: b :: r))) ||
             (len + 1 ≤ maxBin && f nn (w :: a :: b :: r))))

theorem nextK_one {dm y a rest} {next_nn save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunK dm y s next_nn (negD dm a :: kept save a rest))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s true ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := runK_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (negD dm a) = false := by
    cases h' : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h')) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  unfold nextK; dsimp only
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  simp only [Bool.true_and, h0b, hdb, hnc, Bool.not_false]
  have ht := hf next_nn _ (RunK.perm ((keep_perm pr save a).cons _) h)
  cases next_nn <;> cases save <;> simp [kept] at ht hh <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, ht⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨by omega, ht⟩))
  · exact Or.inl (Or.inr ⟨by omega, ht⟩)
  · exact Or.inr ⟨by omega, ht⟩

theorem nextK_two_sorted {dm y a b rest} {nn conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunK dm y s nn ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s nn ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := runK_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h' : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h')) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  unfold nextK; dsimp only
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf nn _ (RunK.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp only [kept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht hh ⊢
  · exact Or.inl (Or.inl ⟨by cases nn <;> simp at hh ⊢ <;> omega, ht⟩)
  · exact Or.inl (Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, Or.inr ht⟩)
  · exact Or.inl (Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, Or.inl ht⟩)
  · exact Or.inr ⟨by cases nn <;> simp at hh ⊢ <;> omega, ht⟩

theorem nextK_two {dm y a b rest} {nn conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunK dm y s nn ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : Bool → List Nat → Bool) (hf : ∀ b ys, RunK dm y s b ys → f b ys = true) :
    nextK dm s nn ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextK_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextK_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply RunK.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextK_complete {dm y t nn ws} (h : RunK dm y t nn ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : Bool → List Nat → Bool,
      (∀ b ys, RunK dm y s b ys → f b ys = true) →
      nextK dm s nn zs f = true := by
  induction h using RunK.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one next_nn save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextK_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextK_two p h0 hd hnm h f hf

def nextK_decor (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (f : Bool → List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let maxBin := if nn then s else s + 1
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (nn &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         ((len ≤ s + 1 && f false (dw :: ra)) ||
          (len + 1 ≤ s + 1 && f false (dw :: da :: ra)) ||
          (len ≤ s && f true (dw :: ra)) ||
          (len + 1 ≤ s && f true (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            ((len - 1 ≤ maxBin && f nn (dw :: r)) ||
             (len ≤ maxBin && (f nn (dw :: da :: r) || f nn (dw :: db :: r))) ||
             (len + 1 ≤ maxBin && f nn (dw :: da :: db :: r))))

theorem nextK_decor_gen (dm mp s : Nat) (nn : Bool) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (ws : List Nat) (g : Bool → List (Nat × Nat × Nat) → Bool) :
    nextK_decor dm mp s nn (ws.map dec) g = nextK dm s nn ws (fun b zs => g b (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextK_decor nextK
  simp only [List.length_map, List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextK_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (s : Nat) (nn : Bool) (ws : List Nat) (g : Bool → List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextK_decor dm (maskP pairs.length) s nn (ws.map dec) g =
      nextK dm s nn ws (fun b zs => g b (zs.map dec)) := by
  intro dec
  apply nextK_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def nextK_cov (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (f : Bool → List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let maxBin := if nn then s else s + 1
  let covB := cov3 mp (!nn) dws
  let covT := cov3 mp true dws
  dws.any fun da =>
    let a := da.1
    (nn &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let u0f := len ≤ s + 1 && ((takeOne covT (colB mp true da.2) ||| colB mp true pneg) == mp)
       let u1f := len + 1 ≤ s + 1 && ((covT.1 ||| colB mp true pneg) == mp)
       let u0t := len ≤ s && ((takeOne covB (colB mp false da.2) ||| colB mp false pneg) == mp)
       let u1t := len + 1 ≤ s && ((covB.1 ||| colB mp false pneg) == mp)
       (u0f || u1f || u0t || u1t) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((u0f && f false (dw :: ra)) || (u1f && f false (dw :: da :: ra)) ||
           (u0t && f true (dw :: ra)) || (u1t && f true (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := len - 1 ≤ maxBin && ((takeTwo covB (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp)
          let ok1a := len ≤ maxBin && ((takeOne covB (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp)
          let ok1b := len ≤ maxBin && ((takeOne covB (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp)
          let ok2 := len + 1 ≤ maxBin && ((covB.1 ||| colB mp (!nn) pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f nn (dw :: r)) || (ok1a && f nn (dw :: da :: r)) ||
              (ok1b && f nn (dw :: db :: r)) || (ok2 && f nn (dw :: da :: db :: r))))

theorem nextK_cov_eq (dm mp s : Nat) (nn : Bool) (dws : List (Nat × Nat × Nat))
    (g : Bool → List (Nat × Nat × Nat) → Bool) :
    nextK_cov dm mp s nn dws g =
      nextK_decor dm mp s nn dws (fun b dzs => coversDK mp b dzs && g b dzs) := by
  unfold nextK_cov nextK_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hnn, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      subst hnn
      refine ⟨rfl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hct : cov3 mp true dws = cov3 mp true (da :: ra) := cov3_perm mp true hp
      have hcf : cov3 mp false dws = cov3 mp false (da :: ra) := cov3_perm mp false hp
      have hc0f : ((takeOne (cov3 mp true dws) (colB mp true da.2) ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: ra) := by
        rw [hct, takeOne_eq]; exact cov3_coversDK mp false dw ra
      have hc1f : (((cov3 mp true dws).1 ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: da :: ra) := by
        rw [hct]; exact cov3_coversDK mp false dw (da :: ra)
      have hc0t : ((takeOne (cov3 mp false dws) (colB mp false da.2) ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: ra) := by
        rw [hcf, takeOne_eq]; exact cov3_coversDK mp true dw ra
      have hc1t : (((cov3 mp false dws).1 ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: da :: ra) := by
        rw [hcf]; exact cov3_coversDK mp true dw (da :: ra)
      rcases hfx with ((⟨⟨hl, hu⟩, hf⟩ | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩
      · left; left; left; exact ⟨hl, hc0f ▸ hu, hf⟩
      · left; left; right; exact ⟨hl, hc1f ▸ hu, hf⟩
      · left; right; exact ⟨hl, hc0t ▸ hu, hf⟩
      · right; exact ⟨hl, hc1t ▸ hu, hf⟩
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
      have hc2 : cov3 mp (!nn) dws = cov3 mp (!nn) (da :: db :: r) := cov3_perm mp (!nn) hp
      have hca : cov3 mp (!nn) dws = cov3 mp (!nn) (db :: da :: r) := cov3_perm mp (!nn) (hp.trans (List.Perm.swap _ _ _))
      have hc0 : ((takeTwo (cov3 mp (!nn) dws) (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: r) := by
        rw [hc2, takeTwo_eq]; exact cov3_coversDK mp nn dw r
      have hc1a : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: r) := by
        rw [hca, takeOne_eq]; exact cov3_coversDK mp nn dw (da :: r)
      have hc1b : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: db :: r) := by
        rw [hc2, takeOne_eq]; exact cov3_coversDK mp nn dw (db :: r)
      have hc2' : (((cov3 mp (!nn) dws).1 ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: db :: r) := by
        rw [hc2]; exact cov3_coversDK mp nn dw (da :: db :: r)
      rcases hfx with ((⟨⟨hl, hu⟩, hf⟩ | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩) | ⟨⟨hl, hu⟩, hf⟩
      · left; left; exact ⟨hl, hc0 ▸ hu, hf⟩
      · left; right; exact ⟨hl, Or.inl ⟨hc1a ▸ hu, hf⟩⟩
      · left; right; exact ⟨hl, Or.inr ⟨hc1b ▸ hu, hf⟩⟩
      · right; exact ⟨hl, hc2' ▸ hu, hf⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hnn, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      subst hnn
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hct : cov3 mp true dws = cov3 mp true (da :: ra) := cov3_perm mp true hp
      have hcf : cov3 mp false dws = cov3 mp false (da :: ra) := cov3_perm mp false hp
      have hc0f : ((takeOne (cov3 mp true dws) (colB mp true da.2) ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: ra) := by
        rw [hct, takeOne_eq]; exact cov3_coversDK mp false dw ra
      have hc1f : (((cov3 mp true dws).1 ||| colB mp true (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp false (dw :: da :: ra) := by
        rw [hct]; exact cov3_coversDK mp false dw (da :: ra)
      have hc0t : ((takeOne (cov3 mp false dws) (colB mp false da.2) ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: ra) := by
        rw [hcf, takeOne_eq]; exact cov3_coversDK mp true dw ra
      have hc1t : (((cov3 mp false dws).1 ||| colB mp false (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) = coversDK mp true (dw :: da :: ra) := by
        rw [hcf]; exact cov3_coversDK mp true dw (da :: ra)
      rcases hfx with ((⟨hl, hc, hf⟩ | ⟨hl, hc, hf⟩) | ⟨hl, hc, hf⟩) | ⟨hl, hc, hf⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc0f.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inl (Or.inl ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((_ ||| _) == mp) = true := hc1f.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inl (Or.inr ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc0t.symm ▸ hc
        exact ⟨rfl, Or.inl (Or.inr ⟨hl, hu⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩)⟩
      · have hu : ((_ ||| _) == mp) = true := hc1t.symm ▸ hc
        exact ⟨rfl, Or.inr ⟨hl, hu⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hl, hu⟩, hf⟩⟩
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
      have hc2 : cov3 mp (!nn) dws = cov3 mp (!nn) (da :: db :: r) := cov3_perm mp (!nn) hp
      have hca : cov3 mp (!nn) dws = cov3 mp (!nn) (db :: da :: r) := cov3_perm mp (!nn) (hp.trans (List.Perm.swap _ _ _))
      have hc0 : ((takeTwo (cov3 mp (!nn) dws) (colB mp (!nn) da.2) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: r) := by
        rw [hc2, takeTwo_eq]; exact cov3_coversDK mp nn dw r
      have hc1a : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) db.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: r) := by
        rw [hca, takeOne_eq]; exact cov3_coversDK mp nn dw (da :: r)
      have hc1b : ((takeOne (cov3 mp (!nn) dws) (colB mp (!nn) da.2) ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: db :: r) := by
        rw [hc2, takeOne_eq]; exact cov3_coversDK mp nn dw (db :: r)
      have hc2' : (((cov3 mp (!nn) dws).1 ||| colB mp (!nn) pz) == mp) = coversDK mp nn (dw :: da :: db :: r) := by
        rw [hc2]; exact cov3_coversDK mp nn dw (da :: db :: r)
      rcases hfx with (⟨hl, hc, hf⟩ | ⟨hl, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩) | ⟨hl, hc, hf⟩
      · have hu : ((takeTwo _ _ _ ||| _) == mp) = true := hc0.symm ▸ hc
        exact ⟨Or.inl (Or.inl (Or.inl ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc1a.symm ▸ hc
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hl, hu⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩))⟩
      · have hu : ((takeOne _ _ ||| _) == mp) = true := hc1b.symm ▸ hc
        exact ⟨Or.inl (Or.inr ⟨hl, hu⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hl, hu⟩, hf⟩)⟩
      · have hu : ((_ ||| _) == mp) = true := hc2'.symm ▸ hc
        exact ⟨Or.inr ⟨hl, hu⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hl, hu⟩, hf⟩⟩

def kIdx (s : Nat) (nn : Bool) : Nat := 2 * s + (if nn then 1 else 0)

def barK (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Bool → Nat → Bool
  | 0, false, i => !(S 0 i == [Y])
  | 0, true, _ => true
  | s + 1, nn, i =>
    let dws := SD (kIdx (s + 1) nn) i
    !(nextK_cov dm mp s nn dws fun next_nn dzs =>
        let zs := dzs.map Prod.fst
        (next_nn || !(scr dm Y s pool zs)) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s next_nn) h cz)))

theorem barK_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ k j, SD k j = (S k j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u nn ys}, RunK dm (T &&& dm) u nn ys → RunK dm (T &&& dm) u nn (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ nn : Bool, ∀ i < N (kIdx s nn), barK dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s nn i = true) :
    ∀ s ≤ cap, ∀ nn : Bool, ∀ i < N (kIdx s nn), ¬ RunK dm (T &&& dm) s nn (S (kIdx s nn) i) := by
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
    intro hs nn i hi hh
    have hb := hc s hs nn i hi
    cases s with
    | zero =>
      obtain ⟨hnn, hws⟩ := runK_zero hh rfl
      subst hnn
      change S 0 i = [T &&& dm] at hws
      simp [barK, hws] at hb
    | succ s =>
      by_contra! hn
      let F (b : Bool) (zs : List Nat) :=
        coversK pairs b zs && (b || !(scr dm (T &&& dm) s pool zs)) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s b) h cz))
      have hF (b : Bool) (zs : List Nat) (hz : RunK dm (T &&& dm) s b zs) : F b zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd (runK_to_runD hcz) (hcut h)
        have hscr : (b || !(scr dm (T &&& dm) s pool zs)) = true := by
          cases b
          · simp [scr_no pool (runK_to_runD hz)]
          · simp
        simp only [F, coversK_ok hd pairs hpairs hz, hscr, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) b _ hj (RunK.perm p hcz)
      have hN := nextK_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [barK] at hb
      rw [hSD, nextK_cov_eq, nextK_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun b zs => coversDK (maskP pairs.length) b (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           (b || !(scr dm (T &&& dm) s pool zs')) &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH (kIdx s b) h cz)))) = F := by
        funext b zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversDK_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def dom_n1 : Nat := 0xcccccccc00000000
def goal_n1 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n1 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n2 : Nat := 0xaaaa00000000
def goal_n2 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n2 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n3 : Nat := 0xaaaaaaaa00000000
def goal_n3 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n3 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n4 : Nat := 0xf0f0000000000000
def goal_n4 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_n5 : Nat := 0xf0f0f0f000000000
def goal_n5 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n6 : Nat := 0xff00000000000000
def goal_n6 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_n7 : Nat := 0xff00ff0000000000
def goal_n7 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_n8 : Nat := 0xffff00000000
def goal_n8 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n8 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n9 : Nat := 0xffff000000000000
def goal_n9 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n9 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_n10 : Nat := 0xffffffff00000000
def goal_n10 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n10 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_n11 : Nat := 0xcccccccccccccccc
def goal_n11 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n11 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_n12 : Nat := 0xffffffffffffffff
def goal_n12 : Nat := 0xe888a880a888a880e888a880a888a880e888a880a888a880e888a880a888a880
def roots_n12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_n1
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (35, 51), (38, 39), (42, 43), (46, 47), (46, 62), (50, 51), (54, 55), (54, 62), (58, 59), (58, 62)]
def r1sG : List Nat := [35, 35, 35, 38, 42, 46, 46, 50, 54, 54, 58, 58]
def r2sG : List Nat := [39, 43, 51, 39, 43, 47, 62, 51, 55, 62, 59, 62]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50728835885863, 50728768775979, 50728768779051, 50728835887911, 59524928908071, 59524727580467]
def xsM : List Nat := roots_n1.map (· &&& dom_n1)
def goalM : Nat := goal_n1 &&& dom_n1
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x59992d7b53214e9f070c42ac
  | 5, 0 => 0x53214e9f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000c0c0c0c0000000000000000000000000000000000000000000000000000000004444444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x665468c46884
  | 5, 0, 0 => 0x68c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000c7000000000000000000000000000000000000000000000000000000000000003680000000000000000000000000000000000000000000000000000000000000ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x18d00000000000000000000000000000000000000000000000000000000000005bf0000000000000000000000000000000000000000000000000000000000000fc40000000000000000000000000000000000000000000000000000000000000e720000000000000000000000000000000000000000000000000000000000000b690000000000000000000000000000000000000000000000000000000000000a40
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n1 == dom_n1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n1 goalM u ys) : RunD dom_n1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_n1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_n1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n1 roots_n1 goal_n1 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n1 goal_n1 := by
    have h0 : isConstB dom_n1 goal_n1 = false := by decide +kernel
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
end S_n1
theorem low_n1 : Lower dom_n1 roots_n1 goal_n1 6 := S_n1.noCircuit

namespace S_n2
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (37, 39), (37, 45), (41, 43), (41, 45)]
def r1sG : List Nat := [35, 35, 37, 37, 41, 41]
def r2sG : List Nat := [39, 43, 39, 45, 43, 45]
def mpG : Nat := 0x3f
def pool6G : List Nat := [40832944909095]
def xsM : List Nat := roots_n2.map (· &&& dom_n2)
def goalM : Nat := goal_n2 &&& dom_n2
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf881e026
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000000000000000000000000000000000000000000000000000a0a0000000000000000000000000000000000000000000000000000000000000888800000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n2 == dom_n2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n2 goalM u ys) : RunD dom_n2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_n2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n2 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n2 roots_n2 goal_n2 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n2 goal_n2 := by
    have h0 : isConstB dom_n2 goal_n2 = false := by decide +kernel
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
end S_n2
theorem low_n2 : Lower dom_n2 roots_n2 goal_n2 4 := S_n2.noCircuit

theorem low_n3 : Lower dom_n3 roots_n3 goal_n3 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 35, 51)] (by decide +kernel) (by decide +kernel) low_n2

namespace S_n4
def pairsG : List (Nat × Nat) := [(53, 55), (53, 61), (54, 55), (54, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [53, 53, 54, 54, 60, 60]
def r2sG : List Nat := [55, 61, 55, 62, 61, 62]
def mpG : Nat := 0x3f
def pool6G : List Nat := [59602271878455]
def xsM : List Nat := roots_n4.map (· &&& dom_n4)
def goalM : Nat := goal_n4 &&& dom_n4
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10775f9e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000000000000000a0a0000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n4 == dom_n4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n4 goalM u ys) : RunD dom_n4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_n4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n4 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n4 roots_n4 goal_n4 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n4 goal_n4 := by
    have h0 : isConstB dom_n4 goal_n4 = false := by decide +kernel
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
end S_n4
theorem low_n4 : Lower dom_n4 roots_n4 goal_n4 4 := S_n4.noCircuit

theorem low_n5 : Lower dom_n5 roots_n5 goal_n5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 46, 62)] (by decide +kernel) (by decide +kernel) low_n4

namespace S_n6
def pairsG : List (Nat × Nat) := [(57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3f
def pool6G : List Nat := [64017498258747]
def xsM : List Nat := roots_n6.map (· &&& dom_n6)
def goalM : Nat := goal_n6 &&& dom_n6
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3eb20695
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000000000000aa00000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n6 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n6 == dom_n6) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_n6 goalM u ys) : RunD dom_n6 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_n6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_n6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_n6 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit : Lower dom_n6 roots_n6 goal_n6 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n6 goal_n6 := by
    have h0 : isConstB dom_n6 goal_n6 = false := by decide +kernel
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
end S_n6
theorem low_n6 : Lower dom_n6 roots_n6 goal_n6 4 := S_n6.noCircuit

theorem low_n7 : Lower dom_n7 roots_n7 goal_n7 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 46, 62)] (by decide +kernel) (by decide +kernel) low_n6

theorem low_n8 : Lower dom_n8 roots_n8 goal_n8 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_n2

theorem low_n9 : Lower dom_n9 roots_n9 goal_n9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 57, 61)] (by decide +kernel) (by decide +kernel) low_n4

namespace S_n10
def pairsG : List (Nat × Nat) := [(35, 39), (35, 43), (35, 51), (37, 39), (37, 45), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (46, 62), (49, 51), (50, 51), (53, 55), (53, 61), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [35, 35, 35, 37, 37, 38, 41, 41, 42, 44, 46, 46, 49, 50, 53, 53, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [39, 43, 51, 39, 45, 39, 43, 45, 43, 45, 47, 62, 51, 51, 55, 61, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [50728835885863, 62823379184939, 58472695475495, 50728768779051, 59524727581491, 59524727580467]
def xsM : List Nat := roots_n10.map (· &&& dom_n10)
def goalM : Nat := goal_n10 &&& dom_n10
def NN : Nat → Nat
  | 11 => 4
  | 12 => 2
  | 13 => 5
  | 14 => 1
  | 15 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 11, 0 => 0xb6d902046af7e9c82d58b5f40f0bee48
  | 12, 0 => 0x86d0fda30b21ee42
  | 13, 0 => 0x987c81c586d0fda35add4df10efc35b50b21ee42
  | 14, 0 => 0x3c80cdb2
  | 15, 0 => 0x3c80cdb2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000a0a0a0a000000000ff00ff0000000000f0f0f0f00000000055555555000000000000ffff00000000ffff000000000000cccccccc00000000aaaaaaaa000000000f0f0f0f0000000000ff00ff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 11, 0, 0 => 0x832155483615873655432105
  | 12, 0, 0 => 0x43287a64837296
  | 13, 0, 0 => 0x48321543287a6087325504873654837296
  | 14, 0, 0 => 0x487325
  | 15, 0, 0 => 0x487325
  | _, _, _ => 0
def stateW : Nat → Nat
  | 11 => 24
  | 12 => 28
  | 13 => 28
  | 14 => 24
  | 15 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc00e00000000000000c0180000000000fc0fc00000000000c3ce380000000000f32f200000000000000fff0000000000fff0000000000000332d2700000000000cd0df00000000003c31c7000000000003f03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xea8e90000000000049c6b90000000000fe8fd20000000000ebceb90000000000a2080000000000000007fb0000000000fff8040000000000b77d6f00000000005df7ff0000000000143146000000000001702d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (k j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (k j : Nat) :
    SD k j = (SS k j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (k i : Nat) : Nat := fld (HT k (i / 64)) 32 (i % 64)
def idxH (k h : Nat) : Nat := bsr (htAt k) h 4 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3c80cdb2
  | 5, 0 => 0xf43abf78b33100ec97a1655f7dbb0b88401bd7b43e1efd5a3c80cdb232abba3d29b0b4dc0adcafe2
  | 6, 0 => 0xf8b87a3ff399c810ccc6b69bc666c17c997e360c902937aa6ae6fd206a83f482673efc0857354cd941da939c4196ea934171f6a33c80cdb2356ab77221bf57751c89b6771a80d54f06aefcd1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x21000000000006100000000000e1000000000006100000000000e10000000000000010000000000000000000000000200000000021000000000000005
  | 6, 0 => 0x4000000000000200000000000000000000000001000000000000200000000000010000000000004000000000000000000000000000000000000000000000000000200000000000000000000000004000000000000000000000000010000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n1 roots_n1 6 s ws hint
  | 1 => checkCutEntry dom_n3 roots_n3 5 s ws hint
  | 2 => checkCutEntry dom_n5 roots_n5 5 s ws hint
  | 3 => checkCutEntry dom_n7 roots_n7 5 s ws hint
  | 4 => checkCutEntry dom_n8 roots_n8 5 s ws hint
  | 5 => checkCutEntry dom_n9 roots_n9 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n9 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n10 == dom_n10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n10 goalM u nn ys) : RunK dom_n10 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
private theorem zk8 : ∀ i, 0 ≤ i → i < 0 → ZK 4 false i = true := by omega
private theorem zk9 : ∀ i, 0 ≤ i → i < 0 → ZK 4 true i = true := by omega
private theorem zk10 : ∀ i, 0 ≤ i → i < 0 → ZK 5 false i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11 : ∀ i, 0 ≤ i → i < 4 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 4 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12 : ∀ i, 0 ≤ i → i < 2 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 2 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13 : ∀ i, 0 ≤ i → i < 5 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 5 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14 : ∀ i, 0 ≤ i → i < 1 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15 : ∀ i, 0 ≤ i → i < 1 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 1 0 = true)
theorem checked : ∀ s ≤ 7, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
  intro s hs nn i hi
  interval_cases s <;> cases nn
  · exact zk0 i (Nat.zero_le i) hi
  · exact zk1 i (Nat.zero_le i) hi
  · exact zk2 i (Nat.zero_le i) hi
  · exact zk3 i (Nat.zero_le i) hi
  · exact zk4 i (Nat.zero_le i) hi
  · exact zk5 i (Nat.zero_le i) hi
  · exact zk6 i (Nat.zero_le i) hi
  · exact zk7 i (Nat.zero_le i) hi
  · exact zk8 i (Nat.zero_le i) hi
  · exact zk9 i (Nat.zero_le i) hi
  · exact zk10 i (Nat.zero_le i) hi
  · exact zk11 i (Nat.zero_le i) hi
  · exact zk12 i (Nat.zero_le i) hi
  · exact zk13 i (Nat.zero_le i) hi
  · exact zk14 i (Nat.zero_le i) hi
  · exact zk15 i (Nat.zero_le i) hi
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 7) (nn : Bool) (h : RunK dom_n10 goalM s nn xsM) : False := by
  have hlen := runK_len h
  by_cases hbad : xsM.length > (if nn then s else s + 1)
  · omega
  · by_cases hscr : !nn && scr dom_n10 goalM s pool6G xsM = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hscr
      have hsc := scr_no pool6G (runK_to_runD h)
      rw [hsc] at hscr; exact Bool.false_ne_true hscr.2
    · by_cases hcut : cutHit s (ori xsM) = true
      · exact cutHit_sound hcut (runK_to_runD (ori_ok h))
      · have hf : found SS NN idx (kIdx s nn) (ori xsM) = true := by
          interval_cases s <;> cases nn <;> first | (exfalso; revert hbad; decide +kernel) | (exfalso; revert hscr; decide +kernel) | (exfalso; revert hcut; decide +kernel) | decide +kernel
        rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
        exact barK_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs nn _ hf.1 (RunK.perm hf.2 (ori_ok h))
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_n10 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n10 roots_n10 goal_n10 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n10 goal_n10 := by
    have h0 : isConstB dom_n10 goal_n10 = false := by decide +kernel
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
end S_n10
theorem low_n10 : Lower dom_n10 roots_n10 goal_n10 8 := S_n10.noCircuit

theorem low_n11 : Lower dom_n11 roots_n11 goal_n11 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000, 30, 62)] (by decide +kernel) (by decide +kernel) low_n1

namespace S_n12
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (6, 7), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (17, 19), (18, 19), (21, 23), (21, 29), (22, 23), (25, 27), (25, 29), (26, 27), (30, 31), (30, 62), (35, 39), (35, 43), (35, 51), (46, 47), (46, 62), (53, 55), (53, 61), (54, 55), (54, 62), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 6, 9, 9, 10, 12, 14, 17, 18, 21, 21, 22, 25, 25, 26, 30, 30, 35, 35, 35, 46, 46, 53, 53, 54, 54, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 13, 7, 11, 13, 11, 13, 15, 19, 19, 23, 29, 23, 27, 29, 27, 31, 62, 39, 43, 51, 47, 62, 55, 61, 55, 62, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [59571784846142, 63969831356222, 62900383975181, 62823376684811, 58425397283591, 62823377079563, 58403975990535, 38612531808019, 66220762925886, 38612733135623, 38612531809043, 62801988946701, 58425397677319, 38612666025739, 58472695467271, 66203515946814, 58403875325709, 59602271866119, 50728835879687, 64004190570302, 50728768770827, 66168854611774, 58403875328781, 66168854612798, 64004375119635, 59524727573267, 58403553741581, 66203214351166, 62801600251661, 66220394219326, 59524928899847, 58424944692487, 63922505647883]
def xsM : List Nat := roots_n12.map (· &&& dom_n12)
def goalM : Nat := goal_n12 &&& dom_n12
def NN : Nat → Nat
  | 8 => 23
  | 9 => 30
  | 10 => 121
  | 11 => 170
  | 12 => 336
  | 13 => 545
  | 14 => 214
  | 15 => 307
  | 16 => 18
  | 17 => 22
  | 18 => 1
  | 19 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 8, 0 => 0xe9960a40e828180de7c318f8cec16985c6d9ce56b6375fd4ab9a76a4a846f1e89947599575c362036715f5775fb5165a4e9d2e694806521a4689fdc6392013022fce86c11de7b1671802fe04159ed2ff0d2c34cc0c34f97905aebe35
  | 9, 0 => 0xe9960a40e828180de7c318f8dee24e33c6d9ce56baf1e852b6375fd4ab9a76a4a846f1e89947599593359ef67705db5975c362036715f5775fb5165a4ec3f79e4e9d2e694806521a4689fdc63e0963883ab26492392013022fce86c11de7b1671802fe04159ed2ff0d2c34cc0c34f97905aebe3501b5ecc1
  | 10, 0 => 0x57346db5564bfc0f53bb1d424e9e233d4a216ee1498d1c8547f0e33b479e8f8347562c6945f1f67c403db0663feda1cd3e930fce3cc7cf193a08d0523839032437b5808c35494478339f208a2ef9e3f62ed6ffb62d6a30292d3774182c77da6e2c7090892935b2d727c68d4f2601eecb23bc9f2123286e4f20f794f6204a6dec1b610c7e1ae5d1e81a821f1e1a6f9d5c1a4cbe931a1a50bd166bf38216698ec514d078e21482d59f144d2b0b12ccca9c112483011119c925110208c510a3960b0f9951430c88d2f30b6488cb0b3ffb400b1255d509f40d1c09e5ec6f0983fe4d05f6557105b04fc805127d8904edf77904db0090040cbb5b03ce442a02deb2b4
  | 10, 1 => 0xf6076234f044072def9051a9ee8b42d1eda2e03cec95e123eb9550f8e3a0c66dd7918370d6f8bc66d619b364cfa72731cf48721dcec62eafce2528d9ce0eaad0cda9abbbc612384ec51b9ea3be95fcf8b8928da0b6ab8ebdb4a7fc48aea21e79ae10edd5adfe51aaadf40d9aa39a11faa287007ca00d1fcd9cb18a9998fd28ca96d23a6e96989a519162f9538f8c75e38cd8602a88cf8bf48558a0a68138b29d7e5ad42e7d0bb5eb7c78f04776e1466b71357af5703871c96fd03edb6e6870896d9eea856b08d9556709d19665346c456161c95a605fa5965db90b8658837b08585a3d26
  | 11, 0 => 0x2ed6ffb62d6a30292d3774182c77da6e2c7090892ad0dcd0296129672935b2d72601eecb23eff64b23bc9f2123286e4f22d3a26d22bcb07e223a925821f295ba21559d9920f794f620456aff1b610c7e1b3afe9e1ae5d1e81a821f1e1a6f9d5c1a4cbe931a1a50bd17c0d0c9170f2e6c166bf38216698ec514d078e21482d59f144d2b0b135b911d12ccca9c112483011119c925110208c510a3960b0f9951430ebebf680e78e3f40c88d2f30b6488cb0b3ffb400b1255d509f40d1c09e5ec6f0983fe4d08f51dc60779503a06bbb47205b04fc805127d8904edf77904db0090047b015d040cbb5b03ee08d603ce442a034c0a7302deb2b401fe6a71001b971e
  | 11, 1 => 0x8f5d9b2e8cd8602a8a47fdd888cf8bf48558a0a682a4e16b826eed1a8138b29d7e6d49d57e5ad42e7d77d7d47d2577b17d0bb5eb7c78f047792a198b791c31b9777317fc76e61f7576e1466b71357af5703871c96e6870896d9eea856b08d95567b14c1e67698c2b672453976709d19665346c456161c95a605fa5965f1c61e55db90b865bf5c02458837b08585a3d26578e756557346db55657351a564bfc0f53bb1d425181cc964e9e233d4e217dd64c0e99294a216ee1498d1c8547f0e33b479e8f8347562c6945f1f67c420d224341769c73403db0663feda1cd3e930fce3cc7cf193a08d052398211e838b7fb053839032435494478339f208a2ef9e3f6
  | 11, 2 => 0xfd2e9b21f1617748f044072def9051a9eda2e03cec95e123eb9550f8e66939b7e3b16e90e3a0c66de2c9a016de460d87d8070dced7918370d6f8bc66d2a78b53cfefc02ccf48721dce0eaad0cda9abbbc612384ec51b9ea3c39c75a8bf14ed39be95fcf8b8928da0b6ab8ebdaea21e79ae10edd5adfe51aaadf40d9aace854f0acc8dce9aa46e365a39a11faa287007ca00d1fcd98fd28ca96d23a6e96989a519162f9538f8c75e3
  | 12, 0 => 0x226097b4214ba953213ef30220b117562099089a205240921e966afa1e1f95e71d8e7a121d2459031cfe3d1f1c77009f1c1c501e1bbad9d31b384ddc1b1f67921b079dbd1abb9fa21a409d48195897ff17733cb8174cfed416de8e58166e75e9165b9d751618fca514df7cf2142a2ce60fd60af60f16d2ee0ed22c5f0e807c910e0116f10dc00e240dad20120d4051ab0d3ccf1f0cc81d060cc0c29e0c8dbfed0c5c63a00c402aa60bafc9da0b85c89c0b2953ff0afc6f3f0a8733700a17cb260909600308dbdc4008500e4406c09a3b0546f0bf0522f6ab04893a50041d86cb03b7e8de0366216d0304a23e0302938902e8544b01e587c50068b1e10056301f
  | 12, 1 => 0x47926ba24660438f46463859458b667145618b3d4514bbac43bb56db4328bf6a4318035b42ce320d429a6ee8420d946841ad4d3341853ef4415e69bf40afafe13fd902d03f68f4203e00c45f3c1e8cd13b33146b3a8893423a4ba3dd399bce6e395e910b3768fb8c3738eb6736ca022936836b8936732664351a9a7b3463700133efd71331d77656315dc52b3131be9f3060f9383046edea2f7a15702e1d13a92e00e5252dfa66df2df7f75a2c581e8a2bd8893f2a8a3daa2a79c8382a2a813f2a29a3f329e115f1295b5ebe2925b97328638434282d56172823d69b280151f1271336ee251832b224e4ace924920cc5241cb5f02368ca742315bc5c2302ad89
  | 12, 2 => 0x71fb247c7071ffc2702e6891700d65cd6f6ecfdd6f48e0536e516e416dbc5afa6d28dc656d145a2f6d0fe9156cd503056c1a14006b2f4dad6af75c7e6a6745bc6774fd3267425d01671f45606651956b6523330d64c00739649a200a62dfea5661be5d5b617a6a206153f3336112d9ca609eed7b606b366460685093603fe598600bbef85f7e4db45ef503e35da0b74b5c12e8e65b5f4ad45af570705a97e7db59d241435740deef57326d7256d6504d5527f58f544754f45425a31953782d485277a8d050e1d7c150a9359e507bbd304fd0da834fbdaf764ef10a954e84563a4df24e384d29d23d4c741b424c5686774c04686949c2cd32497c116d485b3996
  | 12, 3 => 0xa27917d2a22c13059e7d265d9e7920639df0e4309db2e9479d619d609d1b9e9a9c8546f79c71aea19b739ffb9ab6e84c9a3229b698bb4332973428c995fc59a59476df2593ec161292e530dc92c1f17b922f05a891c1bdd69155d02b90c6b8a790611f298fb613c18f40a76a8eb4c2fc8e7ca7a68d95af498d50f04d8cc761e9898fe18988e12e3e88a00ac3889a653787a17e4f833ee9fe830654fc82fbe70e82981d5c80f2f7538080517e7fdaee5c7f36f83b7e1ff6397ccd0d5e7c7f2d147c2112797c0d73b479ff576679898d0b798569d077498c167739e8d2771925c175783fbc74843f7473ccbf8373b546ea72efdff972db63a972bef2ed72b03260
  | 12, 4 => 0xe36a1661e034da77df29208cdcfe0171dbedf4f7db2feb70d9e3ac24d8ee493dd6d0a7a4d6ccf103d6c514acd56fd5c7d4df1317d4942a91d45e0d5ed452e7b2d3ee20f4d38972ffd3606732d07d74b4cec86e48ce0a61a5cddb24d1ccaa1337cc17d412cbf079d7cadbb13cc9875930c84c2e2ac7c4f61bc761bb9ec58c2fa9c4a45bf7c39e9b54c18da0d6c0e05b20c0cb143bbf54da64beb54a48bd652374bc28e0d5bb5a7c6db8f02f00b87a7f4ab49d7fd9b40bbb9cb2a0ed8db06cf9efaf8230faadecac28acd40432acd3c7dbac5503ccabf8cb11ab0d2a38aaf2f612aa59f5e0a9e285f0a98112aba7db45a9a73d0de5a6d3f036a3d2f86ba398f2a5
  | 12, 5 => 0xfe064831fdaf4e54fb9bfb21f9318f88f7489e95f3590797f2a93f74f29f863bef2e7310eef410fded081a13ec940039eaf9104ce7dbd13ae698a197e65caaf4
  | 13, 0 => 0x16d8e055166e75e9165b9d751618fca515d65b1e15aa038314df7cf214c5a1fd142a2ce613382e4d131acc5b10d30e880fd60af60fba10220f7dd35b0f16d2ee0ed22c5f0ecb0f850e807c910e7cd10b0e0116f10dc00e240d4051ab0cc81d060cc6183e0cc0c29e0c8dbfed0c5c63a00c4b307f0c402aa60c31472e0bafc9da0b85c89c0b2953ff0afc6f3f0a8947c30a8733700909600308dbdc40085a5eba08500e4406f7874f06c09a3b06bd8bb7066a8ec8063491730607f63e05d7d08005d43cab05af67d90546f0bf04893a50041d86cb03e8855f03b7e8de0366216d0304a23e0302938902e8544b0214acba01e8551f01e587c50068b1e10056301f
  | 13, 1 => 0x2a29a3f329e115f1295b5ebe2925b97328b92288282d56172823d69b280151f127c37aca275fb875271336ee26f9dcb126d2bfee2695db0e268dac4a2608e28725ead4f42542806624fecc7d24e4ace924b587df24920cc5241cb5f02368ca742315bc5c230809542302ad89226097b4214ba953213ef30220b11756209b6aa92099089a205240921ff2f5921fe67faf1f68a4ab1f47edee1ebaf5671e966afa1e6d92971e1f95e71d596c6c1d3da1071d2459031cfe3d1f1cb0a8801c77009f1c1c501e1c02a7051bbad9d31b79f6341b75ae7e1b384ddc1b079dbd1abb9fa21a409d48197c19f5195897ff18a719cb17733cb8174cfed416e2da0c16de8e58
  | 13, 2 => 0x3f68f4203e2bc25a3e00c45f3c3dc7dd3c1e8cd13b4c64523b33146b3b2166d93a946e523a8893423a4ba3dd399bce6e39644dc23908988e38aa3480387ba00738773643381d3bf93768fb8c3720c49f36ca022936836b89367326643667b35d362f787035dabad6351a9a7b34db886e34cf567e34637001345d190d33efd71333e5a8dd33a82e133358b056324254bb31d77656315dc52b313e8eca3133068e3060f9383046edea300d95242f7a15702ed906b42e76c1c42e43c1292e1d13a92e00e5252dfa66df2df7f75a2dd64ad52d76eaa22d49524e2c581e8a2c53f1372be34d8d2bd8893f2b7f4cd82b7d32fc2aa2ee792a8a3daa2a79c8382a2a813f
  | 13, 3 => 0x567d5c425527f58f544754f45425a31953782d48535d6d9652bff193528a72d151fd7a4a5168af475108690d50e1d7c150a9359e507bbd304fd0da834fbdaf764ef10a954e84563a4df24e384d29d23d4d25fc264c7982834c741b424c5686774bf244f64a2961c149f489fe49c2cd32499c693a497c116d485b399647926ba246bd2ae246a1f5854660438f464638594619d28c4604031f458b667145618b3d4514bbac449f5dfa448ec87643cf438843bb56db437dba874328bf6a4301661b42f0c20042dc9d3c42ce320d429a6ee8420d946841ad4d3341853ef4415e69bf4139570e4133d6c440afafe1409f541b403bfc26401d83813fd902d03fa4fbf1
  | 13, 4 => 0x6ffba4da6f6ecfdd6f48e0536dbc5afa6d28dc656d145a2f6d0fe9156cd503056c1a14006b2f4dad6af75c7e6ad097e46a6745bc6a4f21706842bec46774fd326746fcf567425d01671f456066f7ff3766d9279a66b49930669040ac66819ff765f46b2c6585572a6523330d64dac72864c00739649a200a63da4bff63a47c426314c6d362dfea5661c33766617a6a206153f33361321e646112d9ca60f0b2af609eed7b606b366460685093603fe598603b30e7600bbef85f7e4db45ef503e35e6502765e47bf125e069e685da0b74b5cd364e05c466c595c12e8e65b5f4ad45af570705a97e7db59d241435922ff835740deef57326d72570ee98056d6504d
  | 13, 5 => 0x90611f298fb613c18f40a76a8ef6eb888e7ca7a68d95af498d50f04d8cc761e98a066b74897972ed8936b5e788e12e3e88a00ac3889a65378839eef487a17e4f873c7c55867cd888846ffa58833ee9fe830654fc82fbe70e80f2f75380afb2d68080517e7fdaee5c7f36f83b7e2002ae7e1ff6397ccd0d5e7cb0d9be7c8cb8f57c7f2d147c2112797c1f50ae7c0d73b47b92582779ff576679898d0b798569d07774dda077498c167739e8d2771925c175fffa1f75783fbc7557a87c7557a5917513f1a874843f747478409073ccbf8373b546ea72db63a972bef2ed72b032607298f6fb71fb247c70889d617071ffc27032d46d702e689170132ce9700d65cd
  | 13, 6 => 0xb49d7fd9b340ccaab2a0ed8db06cf9efadecac28ad0981baacd40432acd3c7dbac5503ccac22870eabf8cb11abd94270ab0d2a38aaf2f612aa59f5e0a9e285f0a98112aba9233359a8f70c3ea7db45a9a73d0de5a3d2f86ba398f2a5a3620f45a27917d2a22c1305a17bba96a04b54249fbe5b9d9e7d265d9e7920639e128db29df0e4309db2e9479d85952b9d619d609d1b9e9a9d1a8c269cd147889c8546f79c71aea19b739ffb9afe2ab99ab6e84c9a3229b69a2d2ca19a269e0c98bb4332975f489497587662973428c996d2500d9699f24395fc59a595e5074995c2446f9476df2593ec161292e530dc92c1f17b922f05a89155d02b90c6b8a790b47946
  | 13, 7 => 0xdd342d23dcfe0171db2feb70da14b415d9e3ac24d9dfb139d8ee493dd7579386d73fa749d6d0a7a4d6ccf103d6c514acd5a11911d56fd5c7d4ffb14fd4942a91d45e0d5ed452e7b2d3f0e496d3ee20f4d38972ffd3606732d17daf9dd07d74b4cf537f80cec86e48ce35d0fcce0a61a5cdf4e89ccddb24d1ccb50d81ccaa1337cc9b8355cbf079d7cbd75ad6cb608953cb4a624fcae50b8ccadbb13cc9875930c84c2e2ac7c4f61bc761bb9ec6d70635c6756a2ec58c2fa9c4a45bf7c48d65bbc39e9b54c354114ac305a730c278aea9c18da0d6c0cb301ec0cb143bc030f0d6bf54da64bea15efabe67abe0bd652374bb5a7c6dba742298b8f02f00b87a7f4a
  | 13, 8 => 0xffc596e4fe064831fdaf4e54fb9bfb21fa4a6b91f987440ff9318f88f7489e95f2db9cd5f2a93f74f026d6fbef2e7310eef410fded081a13ec940039eaf9104cea7f4927e7dbd13ae7444e7ee698a197e65caaf4e4fff7c5e447f3e2e3775330e36a1661e3152de4e2677ea0e20b34b0e05d31b9e034da77df29208cdf2237b7de619c99
  | 14, 0 => 0x31f97244318bcc33311e09012f02f9252ec8ea7f2ebb3c2f2de3b0072d884ff22c2c5b3e2bc551c52bbea6812b0e66b72b00834c28b4c4d02895c691285136ec27c4aa0c277c8c34260e8477251a3d1424dc6ec424c21b0d229bc5e12283d14b2206b0062107ad781fcdbbed1dec90fa1d2460561831ef611824200f1805a09f17b81ab316ed0b1115c59d23136894821256fa5d121c441310ec635810eb7a680e0a695e0d64ae260ccf71420ccd21b50c57737b0bd68bfe0bace5120b5a05500b363a4d0aa079970a6dfcd9091c2527074a244305dfbf6005b5b84c058cdf9e0549dcae03d11a9a039e5668034578e802e4cfe2027e0ee40260fff001c96ff3
  | 14, 1 => 0x754c576a744e242172c1743072adf4ac71daa4de716993b06e7182d56e55a9796e1e49556d6248b96cc05dbe6c5485246af718c869a29dd167eb498d661d2fdf61cdee82613093d15fb8c3165d7fbe095d55a76a5b0a335c5a653fc15998eea25896c52357f62e6756877f9755b2a04155305ab254634da453b447915338cc6c52f794404eb5be134e44f5064e12b2a74dcf368b4c4857f64c2d19e648c7eb3b48582296467b324445ffbab9457aab6c43d5986c42fac58942b7c299410249154086f13f3f5a00073e7c7fe43e0872ba3daf64fd3d405d0e39bff05337c3c698370907c9351866ce345e04c43434863633cbe93d33889b0e333fb1eb32a88176
  | 14, 2 => 0xcf143295c9b7243ec9219bcec7465e4ac58dd2ccc427c6d2c3d0ccf5c37246f4c325c1f3bb25ccc8b97a8638b8c0b416b83e6362b2070e1db16090a5af53ded8af4f9eebaf167c8aaa288201a80e42fda614c9b5a4eb1125a44e3ea3a3d6dc3ca06543a39fdd74709fa9df8a9f6b09bd9ed40d339e03cf3a9d04b65a9cb643e39c6debfe99cd493a97f7f92397b534c794cdb1d3949783b69311c96e8fd2f8138e9263b58800c45d87f9a56a87f994958701d9c186c90d8386aef9ff85c5b6eb82c3f39782832a4482339eab8047e3027f8e61a67be2ec687b5c800c7abefe7a7a2ca48479624b4b792af03d78f8c97578aaba5177eff63b77c78fc076ad4b6a
  | 14, 3 => 0xff4f5e7bfc38a35afb1c1c08fb095d87f9bf15c6f538c4a7f34c97caeea005bded2ec103eb4cb9ebe5f3baaae52ddff6df18224bdef6746bdc44bf03d84acd31d60d69bed4dc6df7d42cf47cd2bac932d27a41dccfee7983
  | 15, 0 => 0x229bc5e12283d14b2206b006216ba5a62107ad782066993c1fcdbbed1ef2f6661e8747c71dec90fa1d2460561caf53f21b0728471831ef611824200f1805a09f17b81ab316ed0b11168620541648be0615c6bb1715c59d231539c290152a6b39149eb830136894821256fa5d12464e5c121c441311b955d510ec635810eb7a680e0a695e0da9f7420d64ae260ccf71420ccd21b50c57737b0bd68bfe0bace5120b5a05500b363a4d0aa079970a6dfcd9091c252708538a2d07fa73df074a244306feed1805dfbf6005b5b84c058cdf9e0549dcae0488c15304121ab003d11a9a039e5668034578e802e4cfe20286647b027e0ee40260fff001c96ff300dd09cc
  | 15, 1 => 0x4c4857f64c2d19e64b56874b4aaf720048c7eb3b485822964759e95346b1f0a7467b324445ffbab9457aab6c44f9ed7844dae32d444deaa643e3b1af43d5986c42fac58942b7c29941bab870410249154086f13f4022a3b93f5a00073e0872ba3daf64fd3d405d0e3b2324ff39bff05337c3c69837a2b844370907c9351866ce345e04c43434863633cbe93d33983aef33889b0e333fb1eb32a8817631f97244318bcc33315a643f311e09012f02f9252ec8ea7f2ebb3c2f2df90a0c2de3b0072d884ff22c2c5b3e2bc551c52bbea6812b0e66b72b030e712b00834c28b4c4d02895c691285136ec27c4aa0c277c8c34260e8477251a3d1424dc6ec424c21b0d
  | 15, 2 => 0x7b353d247abefe7a7a2ca48479624b4b792af03d78f8c97578aaba5177eff63b77eaadbe77c78fc076ad4b6a76408175754c576a7496efa2744e242172c1743072adf4ac71daa4de716993b06f9514186f081b916efa4ca66e7182d56e55a9796e1e49556d6248b96cc05dbe6c5485246b65b13d6af718c869a29dd167eb498d67038f80661d2fdf658cd72b61cdee82613093d15fb8c3165e4c14f45e110caf5dbf1c6d5d7fbe095d55a76a5bd365b45b466d2d5b0a335c5a739f0b5a653fc15998eea25896c52357d2b9da56877f9755b2a0415585cb5055305ab254634da453e4521d5338cc6c52f79440517f277e4eb5be134e44f5064e12b2a74dcf368b
  | 15, 3 => 0xb16090a5af53ded8af4f9eebaf167c8aabe88adfaa288201a996c289a874d78ca80e42fda7e7df05a616b0f7a614c9b5a508a0ada4eb1125a4c213e2a44e3ea3a3f791a6a3d6dc3ca06543a3a00d1abb9fdd74709fa9df8a9f6b09bd9ed40d339e03cf3a9d04b65a9cb643e39c6debfe9b6bac7699cd493a984ad8e597f7f92397b534c7970eb60f94cdb1d3949783b69311c96e925502939100657e90d760ca90c4c16b9037c8e48fd2f8138e9263b58af1098189c39a0b8800c45d87f9a56a87f9949586c90d8385c5b6eb84892a8184364abf834d07ab82c3f39782832a4482339eab8047e3027f8e61a67e9b27be7e0e2f377d15b2667be2ec687b5c800c
  | 15, 4 => 0xff4f5e7bfd991519fc38a35afb1c1c08fb095d87f9bf15c6f5aabe5ff538c4a7f438c57bf34c97caeea005bded2ec103eb4cb9ebe5f3baaae52ddff6e2f72045df18224bdef6746bdc9d020cdc44bf03d84acd31d60d69bed4dc6df7d49e4facd44b6fead42cf47cd3ef255dd2bac932d27a41dcd18e3965d144f4c7cfee7983cf24d2fecf143295cd2ad791c9b7243ec9219bcec7465e4ac58dd2ccc427c6d2c3d0ccf5c37246f4c325c1f3c1a430aabb25ccc8b8ca4f11b8c0b416b83e6362b4cb1d0cb43e2485b2070e1d
  | 16, 0 => 0xf7e5f433ecb210a1ba39642aad6c76b4a0c8326371b40a4d6e339d9256f77e8a51980d953ee46f7b3d8fd2663118976930c5b7a72fdc749329a51f4e27ccb24710b86c42046226c2
  | 17, 0 => 0xf7e5f433ecb210a1cb82634eba39642ab7c0b4eaad6c76b4a0c8326371b40a4d6e339d9256f77e8a51980d953ee46f7b3d8fd2663118976930c5b7a72fdc749329a51f4e27ccb24710b86c420862d29c07d5da15046226c2
  | 18, 0 => 0x645021d2
  | 19, 0 => 0x645021d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaccccccc0ccccccc0ffff000000000000f000f000f000f000aaaaaaa0aaaaaaa0f8f8f8f888888888c888c88888888888fafa0000aaaa0000fa00fa00aa00aa00ff00aa00aa00aa00e0a0e0a0a0a0a0a0aa00aa00aa00aa00ffaa0000aaaa0000cc88cc8888888888ccccccccccccccccaaaaaa00aaaaaa00cccc0000cccc0000e0e0a0a0a0a0a0a0ee00aa00aa00aa00ffffa0a0ffffa0a0c8c8c8c888888888a0a0a0a0a0a0a0a0ffff0000ffff0000c8c8888888888888ff00ff00ff00ff00aaaa0000aaaa0000cccc888888888888f0f0a0a0a0a0a0a0f0f0f0f0f0f0f0f08888888888888888ee00ee00aa00aa00eeee0000aaaa0000
  | 0, 1 => 0xeaea0000aaaa0000fafaaaaaaaaaaaaafffff0f0fffff0f0ccc0ccc0ccc0ccc0cc880000cc880000ffaaaaaaaaaaaaaae0e0a0a0e0e0a0a0f0f0f0f000000000cccc8888cccc8888aaaaa0a0aaaaa0a0ff0fff00ff0fff00fff0fff0fff0fff0cfcf00000f0f0000eeeeeeeeaaaaaaaaffffaaaaaaaaaaaacc88cc88cc88cc88cccccccc00000000f0a0f0a0a0a0a0a0ffaaffaaaaaaaaaa7777777777777777337733777777777711ff11ff55ff55ff55ff55ff55ff55ff00ff00ff00ff00ff0000ffff0000ffffffffffff00000000cccc8880cccc8880e0e0e0e0a0a0a0a0ff00ff0000000000eeccaa00eeccaa0033333333ffffffffcc88000088880000
  | 0, 2 => 0xfafa0000fafa0000ee00aa00ee00aa00ff88ff00ff88ff00f0a0a0a0a0a0a0a08888000088880000ffff888888888888f000f00000000000ccc8ccc888888888c8c8c8c8c8c8c8c8ccccc8c888888888ffaaffaa00000000ff0f00000f0f0000ff00000000000000ffffff00ffffff00f8f8000088880000e0a0e0a0e0a0e0a0c8c8000088880000ff00fa00aa00aa00ffffaaa0ffffaaa0fafafafaaaaaaaaafaaafaaaaaaaaaaaeeeeaaaaaaaaaaaac888c888c888c888ffccff00ffccff00cc00000000000000cc888888cc888888ffaa0000ffaa0000f0a0f0a0f0a0f0a0eeaaeeaaaaaaaaaaaaa0aaa0aaa0aaa0ff00aa00ff00aa00c0c0c0c000000000
  | 0, 3 => 0xccff000000ff00000000ccccccccccccf0fff0f0f0fff0f0aaaa5555aaaa555511111111555555550f0f5f5f5f5f5f5ff0f00f0ff0f00f0fa5a5a5a5a5a5a5a51111ffff5555ffff0f0f00000f0f0000ffff0f0f0f0f0f0f5555aaaa5555aaaa0055ffff5555ffff33337777777777770f0f0f0f0f0f0f0f55555555555555550505050555555555333333333333333305ff05ff55ff55ff00cc00cccccccccc0ff00ff00ff00ff0fffa0000aaaa0000f0f0a0a0f0f0a0a0fcfcf0f0fcfcf0f0cccc000088880000eecceeccaa00aa00cc88888888888888fffffff0fffffff0faaa0000aaaa0000c8c8c8c800000000cccc00000000000022222222aaaaaaaa
  | 0, 4 => 0xfff0fff0f0f0f0f0aa00aa0000000000fffffafaaaaaaaaaf0f00000000000005050505000000000faaa0000faaa0000f0a0f0a000000000f8f8f0f0f8f8f0f0ffffc0c0ffffc0c0ff88ff8800000000ffffaa0000000000ffff8800ffff8800ffffffaa00000000fcfcfcfcf0f0f0f0ff0fff0f00000000f0a0a0a0f0a0a0a000ff00ffffffffffffffff0000000000000033330000ffffffffaa00ffffaa00ff000000ff000000eeaaeeaaeeaaeeaafcfcf0f000000000ffaaffaaffaaffaaffffaaaa00000000f00ff00ff00ff00f3737373777777777337733773377337700005555555555555555ffff5555ffff55aa55aa55aa55aa00ffff0000ffff00
  | 0, 5 => 0xcccccc88cccccc88f0000000f0000000fafafafafafafafaffa0ffa0ffa0ffa0eeeeaaaaeeeeaaaafafa000000000000ffffa0a0a0a0a0a0fa00fa0000000000cc000000cc000000cc00cc000000000055ff55ff00000000fafaf0f0fafaf0f0ffff00ff00ff00fff0fff0ff00ff00ffcccc888800000000fafafafa000000008888888800000000eeeeaaaa00000000ffaaaaaaffaaaaaac8c80000c8c80000eeaaeeaa00000000fa00fa00fa00fa00fffffff000000000f8f8f8f8f8f8f8f8c0c0c0c0c0c0c0c0fff0f0f00000000000ffffff00ffffffffffa0a0ffff0000f000ff00f000ff00faaafaaafaaafaaacccccc00cccccc00f0f00000f0f00000
  | 0, 6 => 0xff55ff55ff55ff55f800f800f800f8000f0f0f0ffffffffffaaafaaa00000000cccc8080cccc8080fffafffa00000000f5f5f5f500000000fffff00000000000fff0fff000000000ccc0ccc0000000005555ffff00000000eaea0000eaea0000ff00ffff000000000000ffffffffffffffa0ffa0a0a0a0a055ff000055ff0000c000c00000000000ff88ff88ff88ff88f8f0f8f0f8f0f8f0fffa0000fffa0000ffaaaaaa00000000ffaaff00ffaaff00ffffc0c0000000000f0fffffffffffffffaaff000000000000550055fffffffffffff0f0ffff0000ffffaaaaffffaaaaf0f0ffff0000ffffffff8888ffff8888fcf0fcf0fcf0fcf000ff000000ff0000
  | 0, 7 => 0xfffafffaaaaaaaaaaaaa000000000000faf0faf000000000ffff555500000000ffaaff00aaaa0000fffff000fffff0007777777700000000ffffccccffff000000005555ffffffffcccccc00000000005555555500000000ccc8ccc8ccc8ccc8fcf0fcf000000000ffff5555ffff5555fffff0f0f0f0f0f0ffff0f00ffff0f00f8f80000f8f80000ffff0055ffff0055ff00ff55ff00ff55f0f0a0a000000000ff0f0000ff0f0000ff05ff05ff05ff05ccccffff0000ffffff00aa0000000000ffaa000000000000fff0000000000000ffffa000ffffa000f000000000000000f0f0f0a0f0f0f0a0f0f0f00000000000cfcfcfcf0f0f0f0fffff00ff00000000
  | 0, 8 => 0xf000f000f000f000000aaaa0000aaaa33330000ffff0000f5f5f5f5f5f5f5f5ccffccff00ff00ff00f000f0f0f0f0f00f0f0000ffff0000f0f0fffff0f0ffffff0fff0f0f0f0f0ff000f0f0f000f0f0000f000f000f000fff00ffff0000ffffffff00ffffff00ff3333ffff3333ffff0f0fffff0f0fffff00000f0f00000f0f00ff00aa00ff00aa000000ffffffffffbbbbbbbbffffffffaaffaaffaaffaaff00aa00aa00aa00aa00ff55ff00ff55ff333377773333777705050505ffffffff00fa00fa00fa00fa0000ff00ff00ff00000000ff000000ff0000cccc0000cccc5555000000000000ffff8888000000004444444400000000eeeeccccaaaa0000
  | 0, 9 => 0xaa000000aa0000004444444444444444ff00ffffff00fffffff0fff0ff00ff00cc00cc00cc00cc000055ffff0055ffff000f000fffffffff0f5f0f5f0f5f0f5f00550055005500553737373737373737505050505050505030303030f0f0f0f055550000555500000c0c0c0ccccccccc00005f5f00005f5f3f3f3f3fffffffff0a0a0a0a0a0a0a0a0fff0fff0fff0fffa0a0ffffa0a0ffffaaaaffffffffffff5f5f5f5f5f5f5f5faaffaaffffffffffffff00f0ffff00f00000ffaa0000ffaaaaaaffffaaaaffff00005555000055553333fffffffffffff0fff0ff00000000f0ff0000f0ff00000fff0fffffffffff0000f0f00000f0f0ff0fff0fff0fff0f
  | 0, 10 => 0xf000f000f000f0550055005500550000cc00cc00cc00cc0000ff000000ff000505050505050505ffff0f0fffff0f0fc000c000c000c000a000a000a000a000ffffffaaffffffaafff00000fff00000fff0ff00fff0ff0033ff33ff33ff33ff8800880088008800fffff0f000000000fffafffafffafffaf0f0f000f0f0f0000c0c0c0c0c0c0c0cffccffccff00ff00ffffff00ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 8, 0, 0 => 0x1c141a07a000121401865000090502c2e80003828160f40004414180ba00006070801500011030102c800048080e1540000c2813092000220708011000070103c1c80001808120d40001c140c05a0000e0a048210000703014088000180802004
  | 8, 0, 1 => 0x4c1c0f89500009010044880001808462240480c042100a8000614090810001f0e8703c80008874381b4
  | 9, 0, 0 => 0x8828301740480c521240181c200540881808164048080e154048a0042440389c140b401850261240881c20044038081e0e401808120d403828180b40382812084038180a04401808020040389c04244
  | 9, 0, 1 => 0x130703e254048080224401808462240480c5801401850242040480c282b40f874381e408874381b403828340f404850061940480c042a4048a0140b4048281617403828160f4
  | 10, 0, 0 => 0x980614180ed4000308850123a50000c121f02859400260380812395000242830018e140026038dc063650009822090e06d400110f80c6a1d51307c040f1a071800070f80c223350001c060219001400070881862045000240614180bd40009088505a2e50001c220f0f839400030a0b4220f5
  | 10, 0, 1 => 0x24061411849400260890406365000240e02051014000301050460f50001c06110f8fd400030a0c0121d50001c2206018f940007088283e1850001c22060f811400260f824381e5000240614118c1400070187c1e0550000012030a04900011018f43e1650001c06020f801400260f83c383c5
  | 10, 0, 2 => 0x487c042f1a0718000908850064b50001c06060f8154000701818224a500098121401925400030f84490475000240e0a0882d40009038283e0b5000240e110f855400260185012465048085e07019098002608914881450001c060618815400070187c300b50002406140890d41211178703e426
  | 10, 0, 3 => 0x441e070f8b9400090187c161750000c0e520f815400030883c3e1650009806061b90540009088283e1750001c221f01945400070780c3e0b50000c22071884140026048080e50500044061f0c05d400070880c3e4f50004412030f93940026088703e4d50001c220a06131400090380806245
  | 10, 0, 4 => 0x1c06112516d400070187c1e5a5000240614168494000903828060b50001c12110f839412110e1643e426000240e1105069400090380c3e58500098121418111400070882898185000980e0a0615d400070480c3e5650002406020390d400090195428305000443e0303951400030f84490535
  | 10, 0, 5 => 0x440e030f98d4000903828ae6250007c0e030e879400070887c080c50000c22610f97541207018085e606000440e030e86d400260397c145750000012030100500009018085e0150000c22520f85940026018081e5e50001c3e0f01869400030887cba1d50001c060207929400110481c3e5c5
  | 10, 0, 6 => 0x980e030f89540e03088843e0060f844d06103871800070187c0a6751302422020e10981207018084232600024221f00891400030f88c2222500024060203999400070187c164f5000240e030f86540026018080e225000980e0a2b83d41203088843e0160000c12070f995400110f9903a1c5
  | 10, 0, 7 => 0x4c020781c06426000440e030f9a940009018083e015130441e1c0f9098000701808124a500044121f0b011400030887c02005000240602190054002608818d2415
  | 11, 0, 0 => 0x887c06350ea89812710a0c1412073800c16a0903844146f50387c061119a81c06021900140e11030c408a0901850602f5039b8121f0228242214168b9422280487c08a070883c3e0e504844061f36a80c282d0883d4061f0781cd8a26048443e6b5
  | 11, 0, 1 => 0x480c2823182824066e0a0b540e030f83c0aa000480c281240880c7a1f0b281c06020f80144c1f0787078a2601850603b50380c121f39280c227004859406110a02474a030487c0a1651301c04091ca8242830018e144c071b80c6ca2608824381b5
  | 11, 0, 2 => 0x1301c06113a282406140890d422710387c26a0901850461250389c061f05a8982241018d9412070102880a0301050460f50380c221f1fa80c283004875406110387ce6a09089c00e2e5038440c031f281c220a0f86140e110307c08a260f824381e5
  | 11, 0, 3 => 0x13024280324a80c3e112411d412070504416a09038283e0b50481c221f0aa8444e070f8b940e030887ceea260185012465130448a440a282450110f89140e03030c40aa070187c300b5038443e763aa80c50090f815406111387c2ca110f81ce2545
  | 11, 0, 4 => 0x383c061f05a80c22071884144c090101ca0a073700c3e185018a0221f002844061f0c05d40e110187c9ea110480c3e4e513044381f26a81c220a06131412031400864a09089c4282d50481c040312282422140192d40e030307c0aa0701818224a5
  | 11, 0, 5 => 0x480caa141828980e03089f14221f0181ca8a030f84490535048a0061f05a8441e070f8b94120701808f6a090187c161750181ca41f02a81c22090f9e9406110787c2ca26038443e795130240e113c289806061b905412110507c2ea070887c06515
  | 11, 0, 6 => 0x380cdc0618a80c2228030c5412030a0b424a0903828060b503824221f0728240e1105069412070187cb0a260485060445049b80e1f17281c22710f861412111407c5ca0708828981851301c140c2ba81c12030f959412030101c86a070889c144c5
  | 11, 0, 7 => 0x13024061140a89806020797944c0713828aea070f83c061a5018443e5d0ea89806110fa014061f088a0fea07018081e4a50380c3e0f3f284412070f971412073887c16a260480c523050380c224a2da81c061f079694221f141f43aa09018443e2a5
  | 11, 0, 8 => 0x1301c145707a80c12070f9954221f3207438a110380c3e6350481c14573128240611148b540e0308a0862a03089c00e1350f81c061d0f281c221f02031406113087cbaa110380c3a1b51301cbe0a2ba80012030100501203010bc02a03089483e165
  | 11, 0, 9 => 0x13024221f4328240e03160c9412070187d0aa2608818d24151301c061f12a81c067004815412033804402a070187c0a675048443e0112280c3e2308889412030101ccca070187c164f513024061442281c06110320d412070187c32a26018080e225
  | 11, 0, 10 => 0xe031380864a07019c0220050881c061f35282406020f80540e030102494a110487c2c045018443e0100281c06270f815406270887c02a090180864015
  | 12, 0, 0 => 0xc3e11039203ac000187c0e110491d800030887ca40729b00006110487c822360000c221f2923916c070187c220917a35c0026038443e691eb00006110487c621660009806110fa3116c0013024061408a29800070f844060f44b0004c0901851103060001c22090fa1cd2c001307c0e0304879800090387c1411203000061f0a08c220f6
  | 12, 0, 1 => 0x1c061f03044c2c000481c061f0882d812111781c061f21380006110387c129560887c14070e0243ae001300c221f03a518001f0883c0e032cb00006110f8243a41600098221f0499038c000380c2206048c5800030881c3e0949b0000e030883c3e316000240e1f08a4880c00048443e0303a4580026088240e1f483024221f03a3c06597
  | 12, 0, 2 => 0x1c3e11178f540c00048443e074f96580009018440e2d4f30000e110480c3e9d60001c3e11019a0c2c00038443e0601a7180009038443e034db0004c110380c3e9a60002422070f80d32c000181c3e550883d8000901844280716b00012110f8d038596000980e110f82530c000387c06114b875800070887d0e031eb00012030887c0e966
  | 12, 0, 3 => 0x9822030f97d54c000887c0e0304aa5800070887c7aa01c3000120308a20aa1460009812070faa14ec001300c0e1f228c1800110f8240e0353300012070887c06246018443e0903a94a6e000384406380fa9180009018080e1417b0000e1f0883cd0386000240e110102870c00130443e0901a8d80026048442803513098061f010240ea17
  | 12, 0, 4 => 0x2406070f8c05ec000380c121f08ac5800090881c3e2d17300012110187d60aa60f8441e1d0380c38e00018441e070f8b58002603808060a07b00012070184464af60009812110f82954c090f8085e07018d1c000701824221f5730004c03088180ead6000980e030f95d58c001301c3e110791180000130240e0a2ba8001203038443eab6
  | 12, 0, 5 => 0x98221f03824fac000184412070f8e9800260187c22485bb024061f088840eb67000240e1f1800c70c00038443e3d5007580009018440e1f5ab000061f089840e5260009812110a22088c00038443e035a075800030887c0e0959b0000e03088183e3160009812070887ca0c00048443e0701ac9800110f8f5400711b0004c110380c3e4d6
  | 12, 0, 6 => 0x98221f01af8a4c000181c3e3004875800030881c3e452ab0004c0708af4140c60009812110faf038c001301c060608aed800070880c3e095d300012030f81c463061300c22020481c20e000887c0e5201a7184c090f8080e031e38000e110187c12b960001c3e020780c70c000002406070f849400090880c3eaa5c30004c030387c223b6
  | 12, 0, 7 => 0x1c22030f93030c001301c2206621a5800090181c221f21b0000e030f8081e1d60001c221f0480d86c001301c061f6103d800260487c22c10e300006110f81d801d60f8441e610380c38e0013024060203a2980007018443e092d30004c070f8441e6960009806070f8257ec001301c22a00f8d980007018443e5b0eb00012030388c3e126
  | 12, 0, 8 => 0x38443e0901a7190e000481c220a0f931800070184588870330004c070897c3e0a60000c22090f81d8ec00130443e8c0187180009038443e030d30004c030481c3e4660009812030f95d54c000887c0e1c1e875800030881ca41f18b0000e030fa1c220f60480c22070f9558ce000187c0e1d08a85800070887c06c54e300006110387d18956
  | 12, 0, 9 => 0xc3e110781d1cc00130440e1f01b31800090f81c22c11c300012070187c980b60001c06113087cb6c00048440e1f220e18002604844381f21300012110380c3e4b60000c22090387d96c000481c22b00f82980026018443eca45b00000030881c3e135000240e1f088bc88c00038443e3d50271800260481c061f24b0000e1f0184412c96
  | 12, 0, 10 => 0xc221f0a024a6c00018440e1d0f84180007018441e1f25309812110a07c141c7000243e070880d9ec000181c3e8c088bd800090887c0e232230004c070887c0c696038443e02018f43ae0013024061167051800090881c3e0317300006110388c3e1360000c22090f81c2cc0013024221f03b358000003844121f0228000e030f8081e616
  | 12, 0, 11 => 0x1c221f0600c70c0003844121d0f8118002601845880708300006110f8240ed360001c3e090880d12c000002406110a0b5406110f81ca41d6938004c0708af4be0a60001c06114387c0cc001300c221f46105800090880c3e0768b0004c030881c3ed0600024061f0101d6cc001301c121f1b9a5800110387d18031c300022070f910121d6
  | 12, 0, 12 => 0x9822090f904d2c00130240e1f0515d800030881c3e8c0eb0003e110781c06d760002406110a08c5ac000480c222f0f80580026018441e1f2eb0004c070f8dc063d60001c06090fa1c6ec000487c220701b59800070487c222f34b0000e03088243ed560f8454e070e0243ae001301c06110fb5180026018441e1f2f30004c090380814a76
  | 12, 0, 13 => 0x38443e036e82538e000387c1211340e1800090881c061f6e30004c0701845765b6000980e030f845b6c00088243e690388d800090881c3e036d30004c110f9a40e5260481c06111787cc0e00048443e346b87180009038443e036cb000221f0380c12d86000000e030487c0aa000481c061f5815d800260481c14112bb0000009018443e015
  | 12, 0, 14 => 0x9822070f825c6c000887c120701b89800260f8441e340e30004c030f844908b6000240e1f01845c2c070187c222104985c00030887c0e097030001207018085e3260002406110fb7c46c00018440e1f0484d80007018243a1f02b00c221f04b480e537000240e030f95cc4c001301d7a0a0883d80026048443e036f30004c07018081ebb6
  | 12, 0, 15 => 0x98221f0181dd6c001302422030fba9800070187c121174b0004c030387c22226000000e030887c00a0001844121f20ba1800070187cbe1117b00006110387c8ae76000443e0701825ccc000187c22070791d800110f81c06640eb0004c110387c06e56000443e0701825c8c000380c222f0f801800260380c3e5707b00000090380c04325
  | 12, 1, 0 => 0xf82422610380c38e000487c0e1101bcd800090887c28032cb00022030f97c0e2360001c06110fbc83ac000480c0e1f08999800070887c12f14e30004c110f80c0ef06000980e110f80ddec001300c22070fbb98002601844121f76b00006110f851182360001c22090f80dd8c260f8441e6803871c002601844280956b0000e110f97c06386
  | 12, 1, 1 => 0x243e11178d038c000002422070f8b94000701b100c1117b0983e020781c061c700098120701828aec000481d7a0a088bd80e03088243e877bb800061f088240ef661302422020380c84e000380c3ef50883d800260380c0cc41bb0000e030883c3eae6000980e030f83c6ec090380c22210f8c9c00070880c3e5f0eb0004c090387c06f46
  | 12, 1, 2 => 0xc22090f81df6c000380c12110f929800000380c220618a800221f0380df41d6000240e030887df2c00048451014018e1800090881c461f1730000e030f8081261613024221f010d038e000380c3e117c185800090887c681c1c300012030887c640160001c06090f8c40ac00038458806018e1800030f8441e0729b000120708af414386
  | 12, 1, 3 => 0x1c06110307462c000380c121f08c018002601824221f2f300012110380c3eff6130441e070187c84e000380c220918bf9800110f8d038090eb0000e030487c220560001c06110f82400c000380c22c403075800260487c38111e30004c070187c0c3760481c061f010bc42e00038457a0a04875800090881c3e037eb0000e030887c12fc6
  | 12, 1, 4 => 0x983e0f0380c78c001301c061f8203d800070187c121d1bb0004c070180812bb60009822070182436c260f8081e07018d1c0007018443e0981b0243e021781c061c7000240e030f844c4c000481c06020f8c980007018443e098130000e090f8dc063860001c06110f8c800c000481c061f08c0580007018243e3758b0000e030487c6e2f6
  | 13, 0, 0 => 0x1300c221f82a2d80e030f8444ee96018443e524722d84c070887cd23d601844121f1885980e031387c042f61300c221f4622d84c0901850228a60387c220307a2584c09018511030603844121f439a584c09089c006aa61301c2270049a584c1f0380c121e60481c3e0a089018061f0a08c220f6
  | 13, 0, 1 => 0x380c220f0f8c5812070f84524406048443e0303a45812030f8a0222161304412070fa418061f0881c901d60187c0e110491d84c09018a03e306018443e520394d80e1f37024069c601844121f2088d84c07018243f0960887c500901a71812070880c3f0861302422030fc1d806110f8240f066
  | 13, 0, 2 => 0x38443e87018f580e03383d4220f60480c221f03a5984c031407c040f60380c3e0608985812070187c220b6018440e1f04a5584c030887c0e9461302406118642d83e110781c06596018443e090e90584c110f824c81c61300c22090fc2980e0308818123160380c227004a1d806110387c12936
  | 13, 0, 3 => 0x18443e0903c3984c110380c3e9a6048440e1f01a65806070f954220f6130444e030faa984c070889c3e6960480c2214038b584c07381c4220f6048443e340e16581203089c00e8f61300c3e6e1409d812033707c282361301c221f04a6181207018443f0d6038444e1f050e180e1f018452e1d6
  | 13, 0, 4 => 0x481c2202050e180e03370243e316130443e0901a8d84c070887c7b1160184450090f8c584c090885006a260387c222f1ea81812110f81d3e5960480c220716a7980e110f80e201d60384412030fa7584c03088243f0f60387c22033418580e110f818069c6039c0220f018e1812070887c069b6
  | 13, 0, 5 => 0x130240e1f5429d84c030387c8a3060380c22270fa1d80611380240e8e60480c50110f8c981207019b8e0f560480c2228383d58221f0481c06a66038443e0901b21812070887c062460380c3e1107b498121f3701c065960384406380fa91812030101c282f6048443e280196580e1f0883cd0386
  | 13, 0, 6 => 0x380ce0110787584c09039c0dc7161301c067008c4980e03048443eae6130242270141c584c03088180ead61301c061f2bab184c070f8441e4460009812070515d40e1f38824226160480c0e110faad84c110187cbeaa60887c0e0304aa580e110f8f5403860480c22882a85181203380a0222f6
  | 13, 0, 7 => 0x480c0e1f180bd80e030487c22b16048440e1f168b9812110187d60aa6018443e0713c51806110781c3e2d61301c04030503d812070184464af60380c2209383f181207381b80638613024221f052a9806110f89c0e8f604844e028018e1812033701c3e5561300c221f89b0181203088a03e556
  | 13, 0, 8 => 0x1302422144411180e110f80d681d6018443e0704acd80e030f9b812d26130443e0713c59806110f8a012d260380c22060f8c580e110f9c4129c60481c22700193184c09038443e5060487c50030890184c07089c0065f613024221f8a871812110f81c06b260887c7aa00388d84c110380c3e4d6
  | 13, 0, 9 => 0x13024dc070f911806110f89c0e8e61302422280f91181207089c006b060184412070f8e984c030f84490b76130443e09388d580e110f80e301d60481c3e30018e180e110f8f5401d60480c22701408d812030881c3eb56048443e0738c5d84c030f8a02304613024e2070f8c18061f089840e526
  | 13, 0, 10 => 0x130443e283889d81203088a03e2d60887c0e5201a7180e110f80c1319603844061f04ae580e1f0103c063860002406070f84940e03381b8121d604844e21f0a08d80611380a0121d604844061f552e1806110f82450e060380c22090fbdd84c030387c223b60187c5027088bd84c110f81c127d6
  | 13, 0, 11 => 0x181c3e300487580e030887c0cd26018440e1f2295581207018443e7b61301c22bd050318120701844e101613024221f5e07180e1f3709c063860887c5027018e184c070181822bb603844061f04ae9812030f81c4630604844e00701b5d80e1f3700c7a1d60480cdc070f8b58221f1400c7a1d6
  | 13, 0, 12 => 0x1300c22280fa31812030f844511b613024060203a2980e030887c125a61301c3e11079a584c030387c12bf61301c22a00f8d980e030887cb61d6048443e0701c6984c030f9b8a48b60480c0e230f84980e03380441e6160480c501f010bd84c090184510296130443e035f14980e111380c3e4c6
  | 13, 0, 13 => 0x380c22700307580e030f844131d61301c2206621a581203038443e4360380c22093840d80e111380c3eb060380c3e020787580e110f82406c361301c061f6103d84c070187c051260380c3e09089f9806110f8a04e236130243e116087184c033701c3e8c6018443e076007581207089c238386
  | 13, 0, 14 => 0x481c221f0186984c030481c3e46613024061f2baa98221f038707a1d60887c4e0701b5d812033801c22b66018440e520f8c580e030fa1c220f604844e2070f95580e030f9b84e1d61304450030f8318061f0387422a16018443e281387580e110f80d8a9c6018440e1f4625580e110187c98186
  | 13, 0, 15 => 0x387c2304018e1812070f8445e446038443e3d5027184c090380c3e4960387c061104b258061f0883c0e8f61302422701a07184c07370243e6961304450090f9a5812070f9c4224060380c221f8f07581207088283e4c60380c22c44381984c070897c3e0a601844121f03b1d84c110fa30061c6
  | 13, 1, 0 => 0x38443e711e875806110f81ca4d2604844e2070f8b5812070187c980b60380cdc090fa1d80611140243e8760380c22610f96d812110387c8838613024221c0f909812110380c3e4b60184412070fb2d84c090887e411f60481c22b00f82984c030887d948b6130240e700195d800030881c3e135
  | 13, 1, 1 => 0x130443e031448d84c070887c0c696048443e0701c8984c09018459c146048440e1f018b984c070889d7a0a6018440e230f84d84c070887e3121601844121f0385984c090887c0ecd60001c22090f81140e030f8081e6160187c4e0708ad98061f0883c0e8e6130440e1f01b318121f0384582386
  | 13, 1, 2 => 0x1301c06119301980611038743e1060380c220f0f92983e280883c0638601844e0072907580e030f82423256130443e712922d84c110f89c681c6048443e031449180e030f846081d60487c0e1101b3d84c1f141c4220f60181c3e8c088bd812110f81c464460480c3e6e03a3d80e03088243e836
  | 13, 1, 3 => 0x18443e2804a3980e1f04844068960002406110a0b544c0708af4be0a60380c22870f81984c030887d1841604844061f03b4584c030881c3ed060480c3e0203ad984c070487c6e6960881c3e8c018e184c071380c3e5760881c3e4404875812070880ce09b61301c061193c79806110f85012536
  | 13, 1, 4 => 0x1300c3e2808c498121f0881c06d661301c0670048dd80e090f8445e6960380c22090fb5584c07018443ed461300c220f0f97984c090380814a76130443e03144a580e110f830063860187cdc0903a3980e11048743e0460187c50230883d84c0308b100e1061300c22070fca1806110f8240ed36
  | 13, 1, 5 => 0x2406110f80544c110487c826961301cdc030f97d84c090387c145761304450030f97d806110387d181d60f8441e0701b5d8120308850462d60487cdc28018e181203088bc3e0161300c220f0f97584c070f8dc063d60187c50110787580e030487d0e3760480c22070fca984c090f9b850716
  | 13, 1, 6 => 0x1844e0090394d8061f370a0121d613024221f1a4b9822090f9a40e236048440e1f01b6984c110f9a40e526048443e346b871812030f9b8502360481c221f01b658221f0380c12d860001c06090f81544c070880c3f2d60481c061f5815d84c0903828225760380c22090fcb1812070887e56386
  | 13, 1, 7 => 0x480c221f6f88d806110387c121360380c121d0f81580e030887c4ef560481c061f2b98984c075e828220f613024221f01b7984c07018081ebb60487cdc0701b5d812110f8a006d76048443e7103a3d80e1f04844d0386048440e030fb7184c0701845765b61301c06270f8dd84c070187c22db6
  | 13, 1, 8 => 0x380cdc1f03075812070f80c233061301c061f2b83d806111407c0c1d60487c5071088bd800090380c043250887ce20903a39812070887e5e386130440e1f04b8d8221f0481c06e261307c220f1a07184c030f844908b60481c3e0308b85806110f81c12e060481c0602178c98061f140441e616
  | 13, 1, 9 => 0x1c06110f801406110487c82e861302422285e82980e030f97c222f6018440e1f22b9d80e1f08c4806386048443e28388e18221f0380c12e660187c22070791d8221f0380cc81d6018443e270394d84c110387c06e560887c0e0304b9184c070880c3f316038443e713b07580e03088bc3e006
  | 13, 1, 10 => 0x1300c22090fbb584c07089c07aa060481c3e0308cc9806110f8511823603844121f01bb184c030885012ad6038443e5f018e184c090f9b8681c6130443e0303bad84c090880c3eea61301c22710f97d84c07019b9880661300c22286201980e030f82422e961300c0e1f0888984c09039b97a0a6
  | 13, 1, 11 => 0x1301c061f078dd84c070187c580f603844061f2f87584c090387c06f460487c0e1101bcd80e033802422616048443e1401965822030f97c0e2360380c221f7907580e030f846241d60480c0e1f089998221f141c4121d6038443e0978a7184c110f80c0ef061301c221f01bbd84c030881c3eee6
  | 13, 1, 12 => 0x2422070f8b9412070f844073461301c06703709d84c03089c0502760380d8806088bd80e030f89c22616130240e030515d81203089c0282360481d7a0a088bd84c0701845e53361301c06700103d8061f088240ef660380c3ef50883d81207019c0222161301c0606620dd80e030883c3eae6
  | 13, 1, 13 => 0x4844e0070196580e030f845f06160481c061f373d580e03089c0123160480c221f143d584c090380c3f366048443e340e0e1812030887c640160380c121f1881580e1162018063860187c220f0394d80e030f84624616130240e118e4d58120708af4143860487c222f1a07184c03140243e376
  | 13, 1, 14 => 0x48440e1f01bf580e030887c12fc60481c220338365806110487c0efb60380c12110f92980007018440c315018443e09142cd8221f0380df41d60481c0670088c981207018443ef960380c3e27088858121144050063860481c221f05375812110388c3e2e60380c221f4107580e030f80812616
  | 13, 1, 15 => 0x380c227004b49812110380c3eff60380c220918bf9812070187c042160887c681c0487584c090881c3f3860380c121f0881584c070187e25046018443e0713b4d80e030887c120060380c22c40307584c090f870223c61301c06116220984c070187c0c3761302406119b85180e115e828121d6
  | 13, 2, 0 => 0x481c061f08c05812070880c3e6f60380c121f1bac580e030487c6e2f60481c061f160bd80e033809c222f61300c22070fce980e03088183a3160380c4e110f8c980e030889ce0f56048443e0701ce58221f1381c065960380c121f08c0184c03048443e5e60380c22270f8c584c07019c023046
  | 13, 2, 1 => 0x1307c1e07018f184c070187e080f60380c3e090e8dd80e030f8441f2560380c22701387584c070180812bb6130440e030486d84c03089c00e8c60380c221f04c0d81207019c0042f60481c061f0898981207018083e3260380c221f04c0980e090f8dc063860380c221f1900180e113809c06386
  | 13, 2, 2 => 0xe03089c1e41d6
  | 14, 0, 0 => 0x980e030887c12c27000980e030887c12f27000980e030f824231270002422070f8500638700098121f08cec061c70002406110f8080e2370009812110f80c0f2070000c3e090883c0e23700098061f0883c0e527000240e1f018454e407000004c090380c3e57600024061f0388c22b670002406070f850222f7000004c0901845101460000c22070fa20121d700098061f0883c0e8b7
  | 14, 0, 1 => 0x2406110388c3e9e70001c06090f818222f7000980e110f82812a070000006110f81ca41d60002406110f8500e2370009812070187c233e7000980e110187c125f700098221f0380c12be7000980e030f828220f70009806110f8240f3d700098061f0384412b7700024221f0181c713c7000980e110f82407217000980e03088243f2670001c06110f808121d70001c061f0883c121d7
  | 14, 0, 2 => 0x1207018443ef560009812070f80c234270001c061f048441e61700024061f0881c5f4170009812110187d7aaa70001c221f0487406f170009806110f8180e8b7000243e0708cec0638700098221f0187012527000004c07018243e376000004c030881c3e4560000c221f03824474070001c22090f818063870009806110387c133f70000c22070f850121d70009812110f81c07157
  | 14, 0, 3 => 0x4c03088243e4160000c3e0708cec121d700098121f0384406c17000980e110f80c1276700098221f0380c12fa7000240e03088bc3eaf70009812110387c074470009812110387c064470001c06110f818121d70009806110487c0eca700024061f08cec0e23700098221f0481c07437000980e03088243e827000981203038443e8a70009812110187c0ebc70009812030387d10307
  | 14, 0, 4 => 0x9812110380c3ea270009812110f81c072e71300c221f010240e5280000c221f03824465370000c221f0481d16537000443e090394806387000443e0903a2c063870009812030887c0f4670000c3e11178240e527000980e0308b1012067000980e030fb10220f7000000e110f824074560000006110f8240e5360000c3e11178240e8b7000980e030883c3e5b70009812110f8280e1c7
  | 14, 0, 5 => 0x98120708af43e0a70009812070880c3f2b7000980e110187d7a5f70009806110f8240ea57000983e110781c061c70000c221f03948121d7000980e110487c066970000c221f03a2c121d70009812110380c3e4270000c221f049480e2370002406110387d105570009812030f81c234770000c221f048740e5370000c221f04a2c0e2370009806110f9480e8b700098061f038a0220f7
  | 14, 0, 6 => 0x240e030f8445e2170009812030887c0edf70009812070887c07357000980e030487d883770009812070187c22577000980e1f048440668700098221f0480c0f487000000e030f824226160009812070f82822a771300c221f0481d16a58000240e110f80c70dd7000004c070887c7aa06000980e0308b103e0670001c061f088245e6171302422070a00c3e0a80009812070f80806a77
  | 14, 0, 7 => 0x9806110fb100e5270009806110387c134a700024061f038a0222f7000980e030883c3ebb700098221f0394806a0700098221f0380c134970009806110487d8841700024221f0380c68d77000980e030faf4220f7000980e1f01844129770000012030887c282360001c22090fb1006387000004c070187c040f60001c061f04874226170009812070880c3f2f70001c06090fb10222f7
  | 14, 0, 8 => 0x240e1f0880c5e4070000012030881c3e5560002406110f8a00e237000983e110781c06347000243e111781c061c7000001207018443e3260001c06110fb10121d7000980e030487c2237700024221f0181c70597000981207018443e2c70000012110f81c0659600024221f038a0063870009806110387c288c7000000e03088243e316000980e110f82407107000240e03088bc3e327
  | 14, 0, 9 => 0x98121f03844074c70001c06110f8243ad27000980e030f89c220f700098120708af4060a7000443e0701870121d70000012030881c3e2d60009812110387c074b7000004c090881c3e446000980e110f8f412a070000c221f038a0121d70001c0611048743e3170000012070f80c2240613024221f0101c061c80009812030887c0ece71307c12110781c061c800024221f0387006387
  | 14, 0, 10 => 0x2422030faf40e237000980e03088243f277000980e030887c1333700098061f0481c22a17000240e110faf406387000980e110f80c134d7000980e030f9c0220f7000980e030f808120f700098061f0881c1eb77000240e030faf4222f7000980e030887c125b7000004c030881c3e8c60002406110388c3e2d7000980e030f8441f1270009812110f8d0061c70000012070187c042f6
  | 14, 0, 11 => 0x24221f0380c385970001c061f0489c222f70009806110481c3ead7000443e07018d0121d70009806110481c3e10700098121f0380c223c7000980e030f82423047000000e1f0883c063860001c221f0480c7b4570009812070880c3f4e713024221f0101c06348000000e03088243e87600024221f038d006387000243e111781c06347000981203088080e147000980e03088243f1e7
  | 14, 0, 12 => 0xe030887c0c1d6000980e1f0880c1e687000000e030f8441e6160001c06110f9c0121d70000012110f81c06d76000980e030f818220f7000980e03048443ebb70001c06110f89c121d7000240e110f9c0063870009806110387c128c7000240e030f9c0222f70001c061f088245ef87000240e030887ce0f570009812030881c3f0c7000000e030f8441e1d60001c221f0489c06387
  | 14, 0, 13 => 0x4c090887c681c6000004c0701845880660001c0611048743efe70009812110f80c0f1f700098221f0380c126470001c06110487d88877
  | 15, 0, 0 => 0x1302422710387c28e09018443e020388dc4c090887c060790380c3e090883c0e2371300c3e110781ca4e26038443e2701a81c4c030887c0e27a7b8240e1f018454e4070009812070187caec090187c0e2308ad9c12030387c281117b80012110f9c40e23600098120308a2028c030881c3e8804875c4c030f8441e0745b8981203089c00e287
  | 15, 0, 1 => 0x1301c061f050441ee2604844e00701871c4c030887c12079eb898061f0384412b77048443e03038e278e26038443e0901c85c4c0701844121f93381c06110f808121d70380c3e11078243ae260380c221f04b09c4c07018443e097938980e030f82423127048440e1f0a00c70e00038443e710487584c07018444e1f623898121f08cec061c7
  | 15, 0, 2 => 0x480c22071187d3ce07018243e06088bdc4c07018443e278f38980e030887c4f2771300c3e6e0481ca4e26038443e0a04a81c4c030887c500929389812070880ce11c71300c221f038a04ee00018443e0729075812030887c280711b898061f370240e8b7130240e030f8467ce26018443e2804a2dc4c070880c3e092fb898221f0380c12be7
  | 15, 0, 3 => 0x1300c221f0301d16e090f81c233b018e1c4c110f80c3809293898221f1381c061c7000980e030487c6ec260487ce20708cedc0026018440e1f22b0004c0701844e0276130240e6e0187c14e030887c0e0911d01c0e110487c0c031c389812030f844515071301c22710487c0ce26018440e1f04cfdc06110387c28090eb89812110f81c07157
  | 15, 0, 4 => 0x1302422070f80c88e07018443e0604875c4c03088243e07653824061f08cec0e237130443e090380e86e260380c3e1113c11c4c0701844121f4138981203038443e8a71302422030f81d78e260480c0e1f440c1c00090380c221f7ab09812070f80c234270380c3e090883cc2e090187c220717d05c4c090880c3ebd55381c221f0487406f17
  | 15, 0, 5 => 0x1301c061f620441ee00038443e0901d15800030887c120729b09812073800c22a770187c222f0481d16e260380c220f0f96dc4c090887c14070e38004c03088243e4160187c0e119d8243ae260481c221f38cbdc4c090f81c220360b8980e110f80c12767130443e0701825f4e090380c222f0fabdc4c0903844e0035eb89812110387c07447
  | 15, 0, 6 => 0x18443e094581c46e26018443e5203a2dc4c070889c061f5eb898061f038a0220f71302422070187d44e2604844e007018d1c4c090887c0e0397380c221f0382446537018443e0903a2ca6e110f8240e52018e1c4c110f9c412072938443e0903a2c063871302406110f81e8ce260887ce20903a2dc061f088bc12072938980e0308b1012067
  | 15, 0, 7 => 0x18443e07290243ae2603844121f019a5c00260380ce01107b09812030881ce1517018443e07458243ae26048440e030f909c4c070f89c061153b8980e1138024063d7018443e092901c46e09018440e1f44155c4c090187c0e11a3b89806110f82450c071301c066e0487d88e260184450090fb11c4c0903844e21f05380c221f048740e537
  | 15, 0, 8 => 0x1c061f04844c2c260481c3e0a08a9dc4c0701844e00913b8240e110f80c70dd7000980e110f8f540c000481c221f01b7584c0701845881f03381c061f088245e617130443e270380c68e260481c3e0201a9dc4c09038457a1f05389812030f9b80e287130240e110187e56e2603844061f5e97dc4c030887c120752b8983e110781c061c7
  | 15, 0, 9 => 0x240e030f84442c07018243ec4088bdc4c090380c22709f38240e030f8445e2171302406110f81dbee260481c221f01cd5c4c090f9b80e030e38980e0308824e0f2713024221f1400c38e260380c121f620ddc4c090380c3e112bb8004c090380ce06e6000981203089c050c260387c1211019a1c4c070887c4e031eb898221f0480c0f487
  | 15, 0, 10 => 0x1301c06110787d76e260887c0e5201a81c4c110f81c0609a4b8004c070187cdc2760009806110f8a04ec26048443e28019c5c4c03088243ec420b824221f0380c68d771301c061f5e8441ee260387c061104a5dc0009018443e1411b01c22090fb10063871300c221f048a226e001301c061f0103d80e030f8243a1130b89812070880c3f2f7
  | 15, 0, 11 => 0x240e03089c1eac260380c121f088ddc12110f80c0e382cb8981207018443e2c700024221f0380cb2c090887c0e28018e1c4c030881c3e144638000e03088243e3161301c06110f9c04ee26038443e0901c41c1207018445e1f19389812030887c510c71300c221f6201ca4e26018443e0713cf5c4c030881c3e09a53824061f038a0222f7
  | 15, 0, 12 => 0x240e1f0184480c260480c221f03b39c12110f81c38031c38981207019c0220271301c0670048441ee000481c2270018e1812070f844062f20380012030881c3e5560480c221f1401c46e260f8441e07018d1c121f088bc0e030e389812073700c3ebd71302422280187d7ae000481c0670088bd800090380c221f19301c06110fb10121d7
  | 15, 0, 13 => 0x130240e115e80c14e00038443e27018e18221f0380c38090eb80012030881c3e2d61302422070f80e96e000380c22700487584c0901844e0070a38000e030f89c222f6130243e6e0380c68e26048443e28018d1c0026048440e1f2230980e110f8f412a07000980e030f84608c000380c221f04b49806110f81c50090eb81c0611048743e317
  | 15, 0, 14 => 0x130240e113887d7ae260380c3e020483dc4c030f8440e0f5bb89812110f80c515270481c061f5e8445ee260380c221f0496dc0026018440e1f46302406110388c3e2d71301c061f0883e24e26048443e3401871c00090380c3e0217b098121f03844074c700098061f140441ec07018443e090eb49c4c070189c221f0138980e030f89c220f7
  | 15, 0, 15 => 0x1302406110101c28e260380c22090fc79c12110187d7a0711b8980e03088243f2770009812030f9b850c260380c221f04ccdc4c090387ce21153b8980e030f9b8122771300c3e090384542e26018443e280489dc0007018443e270eb0240e110faf4063871301c0611380240ce26038443e0304d35c4c030889c0e1f0a38980e030f9c0220f7
  | 15, 1, 0 => 0x380c3e09138445ee260184412070fab5c221f0380c68090eb89806110481c3e107130243e070184478e260380c3e0908c11c00070f8441e031c301c221f0480c7b4571300c22700481d16e260481c22030fd39c4c07018444e1f0338000e03088243e876048443e071a00c70e260481c061f381b9c4c09018443e701438243e111781c06347
  | 15, 1, 1 => 0x481c221f3800c70e26018440e1f04a31c12070187ce01117b81c061f088245ef871302406280887c04e260187c50090883dc1207018443e707ab80012070f9b8063861302406110387e18e000380c3e1107875800260380c3e118930004c090887c50716038443e091380c70e26048443e0738c81c12110f81c061c2cb80012030f8a0222f6
  | 15, 1, 2 => 0x380c22090e87dfce26048443e0303c7dc4c110f81c06093238980e03370243e0670380c22090fb110ee260380c227004b11c0007018443e060eb0980e1f0880c1e6870001c061f0883cc2c07018443e7004875c00090887c0e036bb0980e030f818220f70001c061f370243ac260380c12110faedc0e030887c4e090eb80012030887c50236
  | 15, 1, 3 => 0x13024221f1a07184c0701844127099b8004c070184588066
  | 16, 0, 0 => 0x13024221f0380c38e260480c221f038a1c4c0701844121f62389806110f8240e5271300c221f0481d16e260480c3e0708cedc4c0701844121f0338000e030887c121d61302406110387c28e260481c06110f809c4c070187c121107b80012070887c06386000240e030f8445ec260480c22070fa21c4c090380c221f3838980e030887c12277
  | 16, 0, 1 => 0x260380c3e1107b09812110f81c06347
  | 17, 0, 0 => 0x1301c06110487d88e26018443e0903949c4c030887c120745b89812030f81c233b71301c06110487c0ce000380c221f0487584c09018440e1f0a38981207018443e0271301c061f048441ee000481c221f018e1800090380c3e1117b09812030881c3e887130240e030887ce0e00130240e030f9b9800260480c221f1430980e030887c12277
  | 17, 0, 1 => 0x260380c3e1107b09812110f81c06347000980e030887c4ec26048443e0701871c00260481c061138309812030887c0e287
  | 18, 0, 0 => 0x4c090380c221f6
  | 19, 0, 0 => 0x4c090380c221f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 8 => 49
  | 9 => 40
  | 10 => 58
  | 11 => 49
  | 12 => 67
  | 13 => 58
  | 14 => 76
  | 15 => 67
  | 16 => 67
  | 17 => 67
  | 18 => 58
  | 19 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcce368df00000003331c95200000000ffc0000000000000c0318060000000000cc0368d80000000c3fe000070000000003e000070000000cfc0368000000000cc30300c00000000fc00300c0000000000f00601800000000c00300c00000000fcc0368000000000303e000070000000333fc952700000000cc0368c000000003301c9000000000003c00601800000003c00300c00000000ffc1ff8180000000033e00007000000000c0060180000000ffc1ff8000000000030e000070000000fc31f07c000000000cc0368000000000330e000070000000c3c0060180000000c3f18e6380000000000e0000700000003c30300c000000003fc036800
  | 0, 1 => 0xfc0368000000000cfce368df0000000fff1ffe3800000003331c852000000003001c00000000000fcce368df000000003c18e0180000000c3f0000000000000330fc900700000000cc0368180000000fc31f1fc00000000fff1fe7f800000003f007180000000003ffe368df0000000ffce368df0000000303fc05070000000333e000000000000c0f0060180000000fcfe368df0000000fff1ffff80000000cfc1ffff80000000c3cfcff3f0000000f3ffcff3f000000003ce0f83f0000000003e007ff0000000fffe0000000000003301c9000000000003f0060180000000fc300000000000003f01f90c00000000ccc1fffff0000000300000000
  | 0, 2 => 0xcfc1be80000000003c01f00c00000000fc31f07c00000000c0c00601800000000000000000000000ffce000070000000c030000000000000333e000070000000033f884270000000333e000070000000fcfe000000000000fc00718000000000fc00000000000000fff1fffc00000000c3c000000000000000f18641800000000300000000000000fc30300c00000000ffc1ff8d80000000cffe368df0000000ccfe368df00000003fce368df0000000003f804070000000ff31f97c000000003000000000000000300fc00070000000fcc1f68000000000c0f18661800000003cfe368df00000000cc0360d80000000fc01f00c00000000033000000
  | 0, 3 => 0x33c00f8000000000003fc95270000000c3f18fe3800000000cf036f200000000c001c972000000003c3ff9fe70000000c3cf8e1c7000000030c0471180000000c03fc97ff00000003c00718000000000ffce719c70000000f30fc90df0000000033fc97ff0000000ccf1ffff800000003c0e719c70000000f331c972000000003001c97200000000ccc036ad8000000033cfcff3f0000000030fc952700000003fc07e1f80000000ffc0368000000000c3c18e0180000000f3f1cf638000000033000000000000003f3e300c00000000300e000070000000fff1ffff80000000ccc0368000000000033e00000000000033000000000000000cc0368df
  | 0, 4 => 0xfff18e63800000000c00000000000000fffe368df0000000c3c0000000000000c330000000000000ccc1b68000000000c0f0000000000000c3f18e6380000000fff1ffc200000000fc3e000000000000ffc0000000000000ffc1ff8000000000fffe000000000000f3ff8e6380000000fc3e000000000000c0c186018000000003cffffff0000000fff00000000000000000007ff0000000ffc1ff8c00000000fc01f000000000003cfff6ddf0000000f3f0000000000000fcfff6fdf0000000ffce000000000000c03f81e070000000fcc1ffff80000000cfc03faf800000000031c97200000000f33fc97ff0000000f0ffc6f1f000000003f00ffc0
  | 0, 5 => 0x333fc95070000000c001800000000000cfffbeeff0000000fcf1f67d800000003fcfff8df0000000cfc0000000000000ffc0060180000000cc300000000000003001c000000000003030000000000000f3fe000000000000cff1bee380000000ffce0f83f0000000c3fe0f83f0000000330e000000000000cffe000000000000000e0000000000003fce000000000000fccff68df000000003018800000000003cfe000000000000cc31b06c00000000fff0000000000000c3ff8e63f00000000331884200000000fff000000000000003fe0ffff0000000ffc1ff8000000000c031807c00000000ccffb6edf00000003331c95000000000c3c18e000
  | 0, 6 => 0xff31f97e00000000c0318060000000003c0ffffff0000000ccfe0000000000003301c90000000000fffe000000000000f3f0000000000000fff0000000000000fff00000000000003330000000000000f33e0000000000000fc1be8000000000fc3e000000000000003ffffff0000000fcf0060180000000f3c1cf80000000000030000000000000fc3ff07c70000000c3f18e6380000000ffc1fe8000000000fcce000000000000fcf1f6fc00000000fff00000000000003c3ffffff0000000fcf00000000000000301fffff0000000fff1ff8000000000ffcfff8df0000000c3fe007ff0000000ffcfff8070000000f3f1ce738000000003c00f800
  | 0, 7 => 0xfffe368df00000000cc0000000000000cff0000000000000fff0000000000000fcf0368000000000fff1ffe000000000fff0000000000000ffffff80000000000031fffff00000003330000000000000f330000000000000333fc85270000000f3f0000000000000fff1fff200000000fff18e6380000000ffc1ff9c00000000c3c18e0000000000ffc1ff8200000000fc31f07e00000000c3c0000000000000fc01f18000000000fc31f17c00000000333e007ff0000000fc00000000000000fcc0000000000000ffc0000000000000ffc1ff8000000000c000000000000000c3f18e6180000000c3f00000000000003f3e719c70000000ffce00000
  | 0, 8 => 0x3c00701c00000000000e000df0000000ccc1ff8000000000f3f1cf738000000033fe0f83f000000003c18e63800000003c01ff8000000000c3ff8e7ff0000000fc3e719c70000000c031806380000000000e018070000000fc3e007ff0000000ffcfff83f0000000ccfe36fff00000003c3e71fff0000000000e001c7000000003ce0f81f0000000000ffffff0000000cccffffff00000000fce3f8ff000000000ce0681f000000003fe0ff3f0000000ccf036ff800000003001fffff000000003ce0e83f00000000031f07c00000000000e0003f0000000003e005270000000f300000000000000ffce00000000000033300000000000003ffe36800
  | 0, 9 => 0xc003000000000003331c95200000000fc3ff07ff0000000fff1f07c000000003031c05000000000033e097ff0000000000ffffff00000003f0e799e700000000300090200000000fcc077bd80000000c331886200000000c0c18e6380000000f301c90000000000300fc95270000000003e007e70000000fccffffff00000000c0e308c700000003fce7f9ff000000000fe067ff00000000cfffffff0000000ff3ff9fe700000000fcffffff0000000ffc1ff8380000000003e007df00000000cfe36fff00000000030007200000000ccfffffff0000000c3fe000000000000c3c18f80000000003fcffffff00000000030006380000000fc3ff1fc7
  | 0, 10 => 0x3c00e0380000000f031c07000000000030e0902700000000030007c000000003000411000000000ffcfff9c7000000000318040000000000000000000000000fffffffdf0000000ffc1fe0000000000fff1fe7c00000000cfce3faff00000000000000000000000fff0000000000000fffffefff0000000c3f18e6000000000300e411070000000ff3ff07c00000000fff1ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ddefffff0000000b77fdbd6f0000000ffe9000000000000eab1a469000000005ddefffff0000000ffffdbd6f0000000b77fdbd6f0000000ffe9ff8040000000feb5f47d20000000feb5f47d20000000ebf3ae6b900000005c94f47d20000000ffe9ff8040000000b77fdbd6f0000000b77fdbd6f00000005ddcfffd60000000b769db8040000000ebf3ae6b90000000feb5f47d20000000fffbffebd0000000b77fdbd6f000000049d2ae6b90000000ffe9ff8040000000b77fdbd6f0000000feb5f47d200000005dc8ff8040000000b77fdbd6f0000000ebf3ae6b90000000ebf3ae6b90000000155edbd6f0000000feb5f47d20000000ffe9ff804
  | 0, 1 => 0xffe9ff8040000000fffffffff0000000fffbffebd0000000b777da56b0000000b769db8040000000fffffffff0000000ebf3ae6b90000000ebf3000000000000b77fdbd6f00000005ddaffebd0000000febdf5fd60000000fff7fe7fb0000000b769518040000000fffffffff0000000fffffffff0000000b77fdbd6f0000000b77f000000000000ebf3ae6b90000000fffffffff0000000eaa12429000000004880242900000000014a0b82d0000000a36b0b82d0000000014a0b82d00000000016007fb0000000ffff000000000000b77fdbd6f0000000ebf3ae6b90000000feb5000000000000fffdfffd600000004880fffff0000000b769db804
  | 0, 2 => 0xffe9ff8040000000feb5f47d20000000fffdfffd60000000ebf3ae6b900000001548db8040000000ffffdbd6f0000000eab1000000000000b77fdbd6f0000000b77fdbd6f0000000b77fdbd6f0000000ffff000000000000fea9518040000000fea1000000000000fffdfffd60000000ffe9db8040000000ebf3ae6b90000000b769db8040000000feb5f47d20000000fffffffff0000000fffffffff0000000fffffffff0000000fffffffff0000000b77fdbd6f0000000fffdfffd60000000b621000000000000b77fdbd6f0000000ffe9ff8040000000ebf3ae6b90000000fffffffff00000005dd6fe7fb0000000feb5f47d20000000a37300000
  | 0, 3 => 0xb7690b80400000000016dbd6f0000000ebfbafebd00000005dc8ff80400000000000000000000000140c519460000000ebe5ae142000000049d2ae6b900000000016007fb00000001408518040000000ffed519460000000a237007fb00000000016007fb00000004880242900000000140c519460000000a22100000000000000000000000000004880242900000000014a0b82d0000000014adbd6f000000015465a16b0000000ffe9ff8040000000ebf3ae6b90000000fffbffebd0000000b769db8040000000fffff47d20000000b77fdbd6f0000000fffffffff0000000ffe9ff8040000000b77f000000000000b7690000000000004880fffff
  | 0, 4 => 0xfff7ae6b900000005c94000000000000fffffffff0000000ebe1000000000000a221000000000000ffe9ff8040000000ebf3000000000000fffbffebd0000000fffbffc2d0000000ffff000000000000fffd000000000000fffdffd460000000ffff000000000000ffffae6b90000000febd000000000000ebf3ae6b90000000014afffff0000000fffd0000000000000000007fb0000000fffdfffd60000000fea1f40000000000fffffffff0000000fffb000000000000fffffffff0000000ffff000000000000eab9a5e940000000488024290000000048802429000000000000000000000000a237007fb0000000a36b0b82d0000000015c0bfd6
  | 0, 5 => 0xb77fdbd6f0000000eaa1a40000000000fffffffff0000000fff7fe7fb0000000fffffffff0000000ffe9000000000000fffbae6b90000000feb5000000000000b621d00000000000b635000000000000a36b000000000000fffbffebd0000000ffeb0b82d0000000ebfb0b82d0000000b77f000000000000ffff000000000000155e000000000000ffff000000000000fffffffff0000000b769db8040000000ffff000000000000feb5f47d20000000ffff000000000000fffffffff0000000a3738a4290000000fff3000000000000015e0bfff0000000fffbff8040000000eab5a47d20000000fffffffff0000000b77ddbd460000000ebe1ae000
  | 0, 6 => 0xfeb5f47d20000000feb5f47d20000000140cfffff0000000ffff000000000000b77bdbc2d0000000ffff000000000000ebf3000000000000fff9000000000000fff7000000000000b777000000000000a237000000000000ffe9ff8040000000feb70000000000000016fffff0000000fff7ae6b90000000a3690b8040000000a231000000000000fffffffff0000000fff7fe7fb0000000ffe9ff8040000000ffff000000000000fffdfffd60000000fffb000000000000141efffff0000000fffd0000000000000000fffff0000000fffbff8040000000fffffffff0000000ebf7007fb0000000ffffffd6f0000000fff7fe7fb000000001480b804
  | 0, 7 => 0xfffffffff00000005dc8000000000000fff7000000000000ffe9000000000000fffdff8040000000fff9ffe940000000eaa1000000000000ffffff80400000000000fffff0000000b77d000000000000a221000000000000b77fdbd6f0000000fff7000000000000ffe9ff8040000000fffbae6b90000000ffedff9460000000ffe9ff8040000000ffe9ff8040000000feb5f47d20000000ebf3000000000000fea9f58040000000feb5f47d20000000b77f007fb0000000feb5000000000000ffe9000000000000ffe1000000000000fff9ffe940000000eaa1000000000000ebf3ae6b90000000ebf1000000000000b77f519460000000ffeb00000
  | 0, 8 => 0x14045014200000000016007fb00000004880ff8040000000ebf3ae6b90000000b77f0b82d00000000142ae6b900000001408ff8040000000ebf7ae7fb0000000febd519460000000eab3a46b900000000008018040000000feb7007fb0000000ffebff82d00000004896247fb0000000141e51fff00000000004001420000000014a0b82d00000000002fffff00000005ddefffff00000005ddefffff0000000014a0b82d0000000014a0b82d000000048802429000000000000fffff0000000014a0b82d00000000014f47d20000000000200029000000000160056b0000000a221000000000000ffff000000000000a221000000000000ffffff804
  | 0, 9 => 0x5c80f40000000000a221000000000000feb7f47fb0000000fff7f47d20000000b635d054200000000016007fb00000000008fffff0000000140c51946000000000000000000000004880242900000000a2210000000000004880ae6b90000000a221000000000000140cdbd6f000000000040014200000005c8cfffff0000000140c519460000000154e5b96f000000049d6ae7fb00000005ddefffff0000000b62d5194600000005ddefffff0000000ffebff82d00000000016007fb00000005ddefffff000000000000000000000004896fffff0000000ebfb000000000000ebe9af8040000000154efffff00000000012006b90000000febdf5fd6
  | 0, 10 => 0x1420a0290000000a221000000000000014a0b82d00000000014007d200000000000000000000000ffedff9460000000a2318040000000004890a46900000000fffffffff0000000ffe1fe0000000000fff5fe7d2000000049ca2fabd00000001414d05420000000fffb000000000000fffffffff0000000ebf1ae6900000000140c519460000000fffff47d20000000fffdff804
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 339 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 339 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 339 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 339 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (k j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (k j : Nat) : List Nat :=
  let packed := fld (stateB k (j / 256) (j / 16 % 16)) (stateW k) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (k j : Nat) :
    SD k j = (SS k j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (k i : Nat) : Nat := fld (HT k (i / 64)) 32 (i % 64)
def idxH (k h : Nat) : Nat := bsr (htAt k) h 11 0 (NN k)
def idx (k : Nat) (zs : List Nat) : Nat := idxH k (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 60
  | 6 => 280
  | 7 => 231
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x96989a5111248301
  | 5, 0 => 0xf53c8f78f04feb53ee745be4e8a83594de9d3597d3606732d18e2973ce79ce4ac39e9b54c1fb112fc04c04c6c02b9f52b17e32c6ac6665a4a409ee609f3401829df0e43094ba4e42872dd0b7851aa1e1815c544a7f36f83b7eec3a2e7e1d965b7c7f2d147a5333f77158f37d6f48e0536de76171645021d262f6a15c60d615e9606850936007104e56d6504d42937773420394fa3e89810f379ebd4c3673266435397f8b2aa02ba527a18bbe2315bc5c2230472521a34e9e211576c52091ddde1de860651dd23c4619ae66d916571f09106d09261014ff750a4b26eb0a19ecb00836062807ba9d1a046a2c0d02360a48
  | 6, 0 => 0x27c4aa0c2692446b25e4cc7c22bfdae922a07fbe212863302107ad781ff59d321fcdbbed1f3c0e161f3136e61ef4e6021eea14ac1e6618061e3401ba1de860651d139a0f1d01d1d11d006a061c5072811b8f66f61b67b2221af152061ad4e5aa1a31c81819e509cd18b7ad9b172405fe1719bc1016970d77143d553e143ac1ef138328831368948210ab84c7106860bb100d7c830febb96a0f78bec90efe2c850ef7781e0e393a670e0b6fa70dea21970ccb5c820c3e63fb0bdf13b80b16404a09cc63de092efd13092a526c0862d29c082d613207f1cd1707e15eba07d5da150627f74404ee05b904134032039e566803416ca203221661020aeee101866a3c
  | 6, 1 => 0x51650d6c513d5483504606fd501762944fd3595b4f236bce4d4f4f584cb07d214c8f1d964bae0a714a879aaf4a65cde449f4f0434929208b491ed34947e638844776f62146d837ce42db462e40f3af804066b6f93f7e5d403ee46f7b3ca152273c3b96333b9d58ca3b6993b73b3fe7033ad2ea0d3a63673f3a576e6438a1f4e0386efb393661aae535d4b25e350c2c9c34ea11943477e8e2344da0583408e01233cbe93d3316896a327ffb6732371d1731f9724431bee4803076d117301220e52fdc74932fd68b9e2f062d182f03ba4b2e77b7702d09407d2c2c3bd12c0c455f2b635dd329dce09229abf74529a51f4e286cafd1282cea39282751eb281de7ae
  | 6, 2 => 0x858cc41a858b726584fcb41f8497f662848b538983b8a71c832bae95816a0ba380f6b332808bf642805e75687e1d965b7d8ebb9c7b353d247ac858d9792af03d77eff63b778e77da76f5e16f76d2820a768cf2a675a0ea2f7542e84e74f341df73f24a4773f037077384d224733bc8b373115534727cf863713d885b70484b937011534d6ec481cf6e7b3d316d9fb8036d8ed6ff6d5c47696cf290336b65821e6a7628d967cc3e636784f7be65a944d0657dadcb645021d2637e0f9b61cdee8260c0a9f25fa04a375f4fa6d05f1351b05e4949135c75b1ca5b300a9b5998eea2580d53d556b47a75569aae6a54f6fd5454b55de45428655d53914f545366301e
  | 6, 3 => 0xde4e5168db4ff2b4d7e8e2b8d60b0b75cb82634eca61a92ec8cff7aec732cc4ac681e84cc5a78369c0878a14c0533b90bf77ad40be5c9c86be3df5e2bc293ed0bb9db844ba00b50fb7c0b4eab6fd59cfb6ae8331b67ad465b6653e93b5966436b48190d4b391ed71b3495836b237a86baff1c482af64cbfbad413ad9aa68a365a6c99fa0a39e6d1ea36dd7afa2b92601a17ff3f8a1789ca4a0b7d4c59fe87e869f8ce9f09f74e6199f6b09bd9c85a6e59b03c8cc996eebc497362552972a1ec596e336e196386e94962a069995ce27ce949783b6942b9ee9924efa1b914171cd9108d4ab8fd2f8138e27458a8c96b3a88af1098187f9949587d3bd8d869bf5b7
  | 6, 4 => 0xffd70ab4fdab9f6cfa9961e1f909ae1ef7e5f433f7b5694bf7adbc6af563c0e3f4bb19cef3da0d4af1dbca83f0f5db87efb3aaa7ef693815ed2ec103ea57ed9ce99a99b1e88ccfb5e80bf4e8e46fa847e3f3bae7e308ff73e158ed26df2026b4
  | 7, 0 => 0x2ed154592e7e50f12e445bd22dcccb472da6765f2c8c691d2b4e17942a4ce45c29b686602958393528c1f9502837c093277b7693276f211a255e3e8422f87dee22b01c3222a4228922786149226b85672144214e2087ce5f1ef7d2141ee115551e5475f01c4c7c061b691c301aa720371987aebf18db5acc186c81cb17df894417aadf671638e13515f4d7fc15e60173151b57d81447232912df8650127b9f85122d074f1212639210b86c420fc39ff30eea52b70dd708e10cecfc130bdf13b80b69e5fc0a8a4cd4096486e308d78e5c07efa3620747bbf30705ee8906eed37706a8dd90059fdbe1046226c20343e75d02a0391702227db001eb4e1d006ae674
  | 7, 1 => 0x88c948e488a1d01586c0939a85e87c2f843a58a1816f231b7d5df0417bd949a377bebf5e73bd7a3873115534718d29dc6d42ede96ce2a8786c2db8e7697af0f569663eb369414ac368bb574b68b8abb86609fd27645021d2621a239e61b6ea9261ab3e405f06549e5d4b9d665d3a0b925cdc74325a5d02b558257db857d0bb2d576fac9456d45419561a174555c16e2a54f6fd5453914f545353e75e4f4892e94eb4a31d4df53c2e4bae42bb4b5b62f94aa2bf1e491ac5ce48ddf608483ba4f8469b545142625d994154753e3dfe7acd3cae71473c17c8563a13c8e838b948e336b857613683717b354289b734632a7532f1426232a2c3b930b64bc9300451fa
  | 7, 2 => 0xca919e23c94c651ac8022206c7ca6419c64cc250c642b057c610fbd7c5f88955c4ae69cac1849432c14d8a2cc1368577bfd9a692bd3af1afbb8d996dbb5dddb5baff3032b8c26931b84c8e7fb58ab6b6b4a5d297b374debbb3489f2eb28b13ecb0aa9eaab0a2ad1aaea051c3adeeb4acad6c76b4abf118a8a8ffe3eba886b6baa84d739ea5c26beca5991b06a50c227fa46fd009a235bf44a1986f2c9f59adf69e2e0d3e9e0a61599ce0feb69c2b53ac9bf8a4fd992feaf998376fd8973d720396b0797c951c3c9d94df9cef94ba75cd948bc53a92b65140928cc080924efa1b908327cf9012a9bf8f0e50288e1a7b778a6c5eda89e8590b894005178906b0da
  | 7, 3 => 0xfc62c643f9e892bcf7e06321f66d94e5f61ab523f5d8b60ef5aff5fff4993611f2b05335f1f0e50beece55ffee36159ced90b740ed831c68ecd0e4e3e982708ee86bbb61e6180ea0e112d0a7dfa5f652de2f36a7dd063dffdb8c127ddb0e7c8cd52b4833d518f6bfd4d86871d4cf0f7cd4c72d7bd3fb405cd256603cd22ba569d1d25a6dd03e805fce4edfd3cdfc0011cdb7d018ccede215cc841795
  | 8, 0 => 0xfa84a916f5aa32b6f32ac139c28444e48abea38f7ee5cd247459d1016551d619645021d2621a239e5f1a80d45bef23d249706b9e411b322236fbcbc201866a3c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4053041300000c0510c1300
  | 5, 0 => 0x3904200000000000000000000540c120000000059042000000052101200000005448020000000540c120000000510c12000000053101201000000000e100000000000000000000510c12000010c5010d3000010053101300000000010410000080510813000000000006100000000000e100000005448020000000521012010000000000000000000090420000100511013000004052041300000c4500c53000000052101201000005310120000000540412000008051081300000c0520c1300000000000a1000000000012100
  | 5, 1 => 0x5210120100000000021000000053041200000000000000000000401012000000000002100000005110120000000520c1200000000000610000080510813000000053081200000000010410000000520122000000005904200000c8500c93000000054041200000805408130000000001041000000000012100000000000a10000000511012000000000104100000000000000000000530412000008051081300000000000210000000300c1200
  | 6, 0 => 0xe100000000010d1000000000002101000000000a101000000000000100000540c520000000001011010000000002100000000010c1010000000006101000000000e10100000000000000000001812200000000381220000000000000000000000006100000005010d200000000000e10000000001081010000000006100000001010420000000001081010000000000000000000000e100000005110120000000540c1200000000081220000000510812000000000104100000000000000100000510c12000000000000000
  | 6, 1 => 0x21000000000000000000004100a2000000000012100000000000000000000000021010000051101200000000010110100000540c120000000530852000000000000000000000000a1000000000000000000000080a2000000051081200000000000000000000500c52000000000000000000000000a10000000000021000000000104101000000010410100000000000010000000104101000000010410000000324c82000000000006101000000181220000000531012000000003812200000000000000100000000c0100
  | 6, 2 => 0x104101000000180a200000000380a2000000000006100000000000e10100000000000000000000108101000000000e100000000010c1000000000002100000005101220000000000121000000053101200000000000210100000009042000000000012100000000000000000000000061000000000000000000000000e101000000010c10100000520c120000000000000000000000104101000000010c101000000010c101000000010c101000000000000000000000000000000000000000000005101220000000544c0200
  | 6, 3 => 0x20480200000000000e1010000010104200000000090420000000001041000000000000000000000000000100000531012000000052101200000000080e200000000000a10000000510c12000000054041200000000180e2000000000000001000000010c101000000001210000000001041010000000806200000000080e200000000000a101000000000000000000544c02000000000000000000005110120000000000000000000000000000000004250820000000540c1200000004350c2000000003904200
  | 6, 4 => 0x510122000000005904200000000380a20000000000000010000000000001000000000a1010000000006100000000010010000000048062000000000040100000000010410100000000000000000000000001000000000000000000000021010000000006100000000000a10100000000061000000000002100000000000e100000000480e20000000001041000000000000000000000010410000000000021010000000806200000000000000000000000021000000001812200000000381220000000000000000000000000001
  | 6, 5 => 0x101042000000000000000000000000a100000005304120000000544c02000000000006100000000000e100000000000000000000000000000000003904200000000000e101000000000000000000000000000000000002100000000000000000000000c810000000001011000000040500200000000000e1010000000000000000000010c101000000000e101000005408120000000520c1200000000000000100000510122000000000104101000000010410000000000121000000000000000000000000a1010000042508200
  | 6, 6 => 0x38062000000000000000000000001210000000000021010000000104100000000000210000000000c110000000039042000000000002101000000010410000000544c020000000324c82000000000000000000004050020000000204802000000041040200000000000e10100000000121000000000000000000000000000000000000c11000000000000000000000000a100000000010c101000000180e20000000520c1200000000000000000000500c92000000051012200000000008410000000000021010000000000000
  | 6, 7 => 0x10000000104101000000000a1010000005904200000000001210000000001041000000054406200000000010110000000008122000000000012100000000000e1000000000002101000000000a100000000000000000000511012000000000812200000000000000000000544c0200000000000210000000000000000000005904200000000000e101000000380a200000000010c10100000000121000000000000000000000000a10100000000000010000000006100000000000e100000000000000100000520c1200
  | 6, 8 => 0x104100000000010c10100000000121010000000806200000000010410000000000121000000000000000000000001210100000000000000000005904200000000000a1000000000012100000000010110100000000021010000000104100000000010c10100000000021000000000904200000000004110000000324c82000000000002100000000000000000000405002000000020480200
  | 7, 0 => 0x8010000000000401000000000002100000000010410000000000000000000000081100000000000a10000000001041000000000000000000000000e10000000000021000000000000001000000010d100000000010910000000000c11000000000000000000000010c100000000000a1000000000006100000000000e100000000010410000000000c9100000000000000000000000000000000000000000000000000a10100000000121000000000006100000000000e1000000000104100000000010d100000000000a100
  | 7, 1 => 0x610000000000c4100000000000e10000000000000010000000104101000000000e100000000000210000000000000010000000012100000000000610000000001001000000000002100000000010410100000000000010000000006101000000000610000000000c010000000001041000000000000000000000000e10000000000000010000000100100000000001210000000000021010000000104100000000000000100000000c9100000000000e101000000000000100000001041000000000006100000000000e100
  | 7, 2 => 0xc8100000000010d1000000000104100000000000000000000000021000000000000000000000010c1000000000000001000000000a100000000000210100000000401000000000104100000000000e1000000000002101000000010d1000000000104100000000000210000000000c110000000000000000000000101100000000010c10100000000c4100000000000000100000000061000000000100100000000010c101000000010410000000000000010000000080100000000000e1010000000108101000000000a100
  | 7, 3 => 0x10c100000000000e10000000001041000000000101100000000000000100000000000010000000084100000000000000100000000811000000000000001000000001210000000000c410000000000000010000000000001000000010010000000000000010000000040100000000010c10000000000000010000000012100000000000e10000000000000000000000006100000000000e1010000000104101000000000000100000000401000000000002100000000000e101000000001210000000000c01000000000000001
  | 7, 4 => 0x1210000000000000010000000006100000000000e100000000000000100000000c0100000000001210000000000c81000000000012100000000000a101000000000210000000000061010000000000001000000000a10100000000000010000000006100000000000e10000000001041000000000006101000000000000100000000021000000000012100000000000e100000000000a1000000000000000000000000000000000001041000000000000001000000000210000000000c910000000000000010000000000000
  | 7, 5 => 0x104100000000000e101000000000e1000000000002100000000001210000000000c01000000000104101000000000000000000000000010000000000001000000000a10000000001041010000000000001000000000000100000000000000000000101100000000000000100000000021000000000000001000000000210100000000000000000000000001000000000000100000000021000000000002100000000001210000000000c81000000000002100000000000e100000000001210000000000000010000000012100
  | 7, 6 => 0x10c10100000001041000000000012100000000010010000000001011000000000000001000000000610000000000000010000000012100000000000610000000000121000000000000001000000000000000000000021000000000104100000000001210000000000061000000000000001000000010c101000000000000100000000c8100000000000000000000000000000000000002100000000004010000000000c9100000000010c10100000000401000000000104100000000000000100000001001000000000012100
  | 7, 7 => 0x104100000000001210000000000021010000000000001000000000000100000000021000000000000001
  | 8, 0 => 0x1000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_n10 roots_n10 8 s ws hint
  | 1 => checkCutEntry dom_n11 roots_n11 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_n12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_n11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_n12 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_n12 == dom_n12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u nn ys} (h : RunK dom_n12 goalM u nn ys) : RunK dom_n12 goalM u nn (ori ys) :=
  pickMin_runK 0 ys h symsG ys (hk 0 ys) symsG_ok h

def ZK (s : Nat) (nn : Bool) := barK dom_n12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s nn
private theorem zk0 : ∀ i, 0 ≤ i → i < 0 → ZK 0 false i = true := by omega
private theorem zk1 : ∀ i, 0 ≤ i → i < 0 → ZK 0 true i = true := by omega
private theorem zk2 : ∀ i, 0 ≤ i → i < 0 → ZK 1 false i = true := by omega
private theorem zk3 : ∀ i, 0 ≤ i → i < 0 → ZK 1 true i = true := by omega
private theorem zk4 : ∀ i, 0 ≤ i → i < 0 → ZK 2 false i = true := by omega
private theorem zk5 : ∀ i, 0 ≤ i → i < 0 → ZK 2 true i = true := by omega
private theorem zk6 : ∀ i, 0 ≤ i → i < 0 → ZK 3 false i = true := by omega
private theorem zk7 : ∀ i, 0 ≤ i → i < 0 → ZK 3 true i = true := by omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk8 : ∀ i, 0 ≤ i → i < 23 → ZK 4 false i = true :=
  span_ok (by decide +kernel : span (ZK 4 false) 23 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk9 : ∀ i, 0 ≤ i → i < 30 → ZK 4 true i = true :=
  span_ok (by decide +kernel : span (ZK 4 true) 30 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk10 : ∀ i, 0 ≤ i → i < 121 → ZK 5 false i = true :=
  span_ok (by decide +kernel : span (ZK 5 false) 121 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11_0 : ∀ i, 0 ≤ i → i < 128 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk11_1 : ∀ i, 128 ≤ i → i < 170 → ZK 5 true i = true :=
  span_ok (by decide +kernel : span (ZK 5 true) 42 128 = true)
private theorem zk11 : ∀ i, 0 ≤ i → i < 170 → ZK 5 true i = true := range_split (zk11_0) zk11_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_1 : ∀ i, 128 ≤ i → i < 256 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk12_2 : ∀ i, 256 ≤ i → i < 336 → ZK 6 false i = true :=
  span_ok (by decide +kernel : span (ZK 6 false) 80 256 = true)
private theorem zk12 : ∀ i, 0 ≤ i → i < 336 → ZK 6 false i = true := range_split (range_split (zk12_0) zk12_1) zk12_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_0 : ∀ i, 0 ≤ i → i < 128 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_1 : ∀ i, 128 ≤ i → i < 256 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_2 : ∀ i, 256 ≤ i → i < 384 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 256 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_3 : ∀ i, 384 ≤ i → i < 512 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 128 384 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk13_4 : ∀ i, 512 ≤ i → i < 545 → ZK 6 true i = true :=
  span_ok (by decide +kernel : span (ZK 6 true) 33 512 = true)
private theorem zk13 : ∀ i, 0 ≤ i → i < 545 → ZK 6 true i = true := range_split (range_split (range_split (range_split (zk13_0) zk13_1) zk13_2) zk13_3) zk13_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk14_1 : ∀ i, 128 ≤ i → i < 214 → ZK 7 false i = true :=
  span_ok (by decide +kernel : span (ZK 7 false) 86 128 = true)
private theorem zk14 : ∀ i, 0 ≤ i → i < 214 → ZK 7 false i = true := range_split (zk14_0) zk14_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_0 : ∀ i, 0 ≤ i → i < 128 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_1 : ∀ i, 128 ≤ i → i < 256 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 128 128 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk15_2 : ∀ i, 256 ≤ i → i < 307 → ZK 7 true i = true :=
  span_ok (by decide +kernel : span (ZK 7 true) 51 256 = true)
private theorem zk15 : ∀ i, 0 ≤ i → i < 307 → ZK 7 true i = true := range_split (range_split (zk15_0) zk15_1) zk15_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk16 : ∀ i, 0 ≤ i → i < 18 → ZK 8 false i = true :=
  span_ok (by decide +kernel : span (ZK 8 false) 18 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk17 : ∀ i, 0 ≤ i → i < 22 → ZK 8 true i = true :=
  span_ok (by decide +kernel : span (ZK 8 true) 22 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk18 : ∀ i, 0 ≤ i → i < 1 → ZK 9 false i = true :=
  span_ok (by decide +kernel : span (ZK 9 false) 1 0 = true)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem zk19 : ∀ i, 0 ≤ i → i < 1 → ZK 9 true i = true :=
  span_ok (by decide +kernel : span (ZK 9 true) 1 0 = true)
theorem checked : ∀ s ≤ 9, ∀ nn : Bool, ∀ i < NN (kIdx s nn), ZK s nn i = true := by
  intro s hs nn i hi
  interval_cases s <;> cases nn
  · exact zk0 i (Nat.zero_le i) hi
  · exact zk1 i (Nat.zero_le i) hi
  · exact zk2 i (Nat.zero_le i) hi
  · exact zk3 i (Nat.zero_le i) hi
  · exact zk4 i (Nat.zero_le i) hi
  · exact zk5 i (Nat.zero_le i) hi
  · exact zk6 i (Nat.zero_le i) hi
  · exact zk7 i (Nat.zero_le i) hi
  · exact zk8 i (Nat.zero_le i) hi
  · exact zk9 i (Nat.zero_le i) hi
  · exact zk10 i (Nat.zero_le i) hi
  · exact zk11 i (Nat.zero_le i) hi
  · exact zk12 i (Nat.zero_le i) hi
  · exact zk13 i (Nat.zero_le i) hi
  · exact zk14 i (Nat.zero_le i) hi
  · exact zk15 i (Nat.zero_le i) hi
  · exact zk16 i (Nat.zero_le i) hi
  · exact zk17 i (Nat.zero_le i) hi
  · exact zk18 i (Nat.zero_le i) hi
  · exact zk19 i (Nat.zero_le i) hi
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunKFull (s : Nat) (hs : s ≤ 9) (nn : Bool) (h : RunK dom_n12 goalM s nn xsM) : False := by
  have hlen := runK_len h
  by_cases hbad : xsM.length > (if nn then s else s + 1)
  · omega
  · by_cases hscr : !nn && scr dom_n12 goalM s pool6G xsM = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hscr
      have hsc := scr_no pool6G (runK_to_runD h)
      rw [hsc] at hscr; exact Bool.false_ne_true hscr.2
    · by_cases hcut : cutHit s (ori xsM) = true
      · exact cutHit_sound hcut (runK_to_runD (ori_ok h))
      · have hf : found SS NN idx (kIdx s nn) (ori xsM) = true := by
          interval_cases s <;> cases nn <;> first | (exfalso; revert hbad; decide +kernel) | (exfalso; revert hscr; decide +kernel) | (exfalso; revert hcut; decide +kernel) | decide +kernel
        rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
        exact barK_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs nn _ hf.1 (RunK.perm hf.2 (ori_ok h))
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_n12 goalM s xsM) : False :=
  (runD_to_runK h).elim (noRunKFull s hs false) (noRunKFull s hs true)
theorem noCircuit : Lower dom_n12 roots_n12 goal_n12 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_n12 goal_n12 := by
    have h0 : isConstB dom_n12 goal_n12 = false := by decide +kernel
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
end S_n12
theorem low_n12 : Lower dom_n12 roots_n12 goal_n12 10 := S_n12.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16755827684168738944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem row_data : ∀ r : Fin 64, dom_n12.testBit r.val = true →
    roots_n12.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_n12.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_n12, Avail mask256 roots_n12 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_n12 hfan 0 roots_n12 roots_n12 rfl hsup0
  set out := (execN C.gates roots_n12).getD C.output 0
  have hout : out &&& dom_n12 = goal_n12 &&& dom_n12 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_n12.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_n12 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_n12 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_n12).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_n12)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_n12).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdF : dom_n12 &&& mask256 = dom_n12 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_n12 = goal_n12 &&& dom_n12 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_n12, hdF, hout]
  have hncT : ¬ IsConst dom_n12 goal_n12 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_n12 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdF]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_n12 roots_n12 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_n12, hdF]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdF hdF hnc_m hrun (show NatReach dom_n12 roots_n12 0 roots_n12 from rfl) hwsD
  have hL := low_n12 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_75807__k10_aux

theorem PEqualNP.Outside.V_meta_75807__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827684168738944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755827684168738944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_75807__k10_aux.upper, PEqualNP.Outside.V_meta_75807__k10_aux.lower⟩
