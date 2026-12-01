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

namespace PEqualNP.Outside.V_meta_97349__k11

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

def dom_63 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_63 : Nat := 0x3575777075757770357577737777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_f0v0 : Nat := 0x55555555555555555555555555555555
def goal_f0v0 : Nat := 0x3575777075757770357577737777777
def roots_f0v0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f0v0
def pairsG : List (Nat × Nat) := [(30, 14), (30, 22), (30, 26), (58, 26), (30, 28), (60, 28), (92, 28), (58, 42), (60, 44), (62, 46), (58, 50), (60, 52), (62, 54), (58, 56), (60, 56), (92, 76), (94, 78), (92, 84), (94, 86), (92, 88), (94, 90), (122, 90), (122, 106), (124, 108), (126, 110), (122, 114), (124, 116), (126, 118), (122, 120), (124, 120)]
def r1sG : List Nat := [30, 30, 30, 58, 30, 60, 92, 58, 60, 62, 58, 60, 62, 58, 60, 92, 94, 92, 94, 92, 94, 122, 122, 124, 126, 122, 124, 126, 122, 124]
def r2sG : List Nat := [14, 22, 26, 26, 28, 28, 28, 42, 44, 46, 50, 52, 54, 56, 56, 76, 78, 84, 86, 88, 90, 90, 106, 108, 110, 114, 116, 118, 120, 120]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f0v0.map (· &&& dom_f0v0)
def goalM : Nat := goal_f0v0 &&& dom_f0v0
def NN : Nat → Nat
  | 4 => 4
  | 5 => 28
  | 6 => 21
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xf0f351fbd880bf1fcc687631647a1541
  | 5, 0, 0 => 0xf53e893ef04f56bfe92c37f0cce4524ac9348153c329bbfbbecc8b07b853cd28996273558e2cd84d80efe07973ee34146829e63866c0451565e2210262b9189b5b78691a5062dbb34cf89cd946dc4b973122e2432abb762a29bc56cc258c09a116051ac910ea93f21028c82702bfc695
  | 6, 0, 0 => 0xfc8a66e2f2e7445fe4f57f30d8a8a026cce4524acb7ab127ca9c8d14c77384adc032d52cab96b7a98f75e23c7abf86db75a50004691863816829e638677a32a74de6a402333a0bd127e4280d2386f7191d0e393a
  | 7, 0, 0 => 0xcce4524a
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555555555555555555500000000555555555555555544444444444444445555555555555555000000000000000055555555505050505555555500000000555555550000000055555555000000005555000055550000555500005555000055550000555500000000000000000000555500000000000055550000000000005500550055005500550055005500550055005500550055000000000000000000550055000000000055005500000000005500000055000000550000005500000055000000550000000000000000000000550000000000000055000000000000005454545454545454444444444444444450505050505050505050505050505050505050505050505000000000000000005050000050500000505000005050000050005000500050005000500050005000500000005000000050000000500000004444444444444444444444444444444444440000444400004444000044440000440044004400440044004400440044004400000044000000440000004400000011111111111111111111111111111111050505050505050505050505050505050055555500555555005555550055555500550055005500550055005500550055000055550000555500005555000055550000000055555555000000005555555500000000000000005555555555555555
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffe8fffedb7ffff8040ffffffa3fe07fa8fffffffffff8040ff81fea3ffffffffffe0103fe07fa8fffffffffff8040ff81fea3fffb6dfb67f6dded9f8040b67f6dded9fdb77b67f6dddb75369f6dd4da7db75369f6dd4da7e48ac960498092200000000000000000000000007e015c0007fbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff80fffe5a3ffff8000ff1ffe03fc07f80f8f9f1fbe3e0000f801f0031f9e3fdc7e600031c06380c0e181f30380000c0018000ff7968f361e6dccd878000301861c81818371000001c0b75168f28d05038171028d00c0003348ae970c9e19230fc79f83381870081c1838100fe01fc0007fff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x386838b438285914343c8134143c99b4
  | 5, 0, 0 => 0x70d0f144d401c343c4135003c5133479401a1e4c51d5006878a2661401c343c50450070c8a1851401c343c31350068c961e41401c1e2809350070d161235401c346440c5006850f1c4d401a1e2899550070b0a1a5d401c343c4935
  | 5, 0, 1 => 0x6878a2649401c342898b5007078a265d4e1a325878a60064b0a1e6d401c342861350070d0a1a4d401a1e2801350070d0f261d401c1e289945007078a2645401c34282935
  | 6, 0, 0 => 0x3868c8f2c218c961e28d1e63464b0f14758d161e28c9863868c961e198e192c3c50163464b0a1e398d191e28b156386878a2c4d801c343c51353868b0f32258e161e28c9763868c8f140d8e1a3228b0c63868b0a32358d192c3c5006
  | 6, 0, 1 => 0xe1a1e28c936386478a2c518e1a2c3c50263868c9614158e1a325878a6
  | 7, 0, 0 => 0xe1a325878a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 30 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 30 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 31 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 31 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f0v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f0v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f0v0 == dom_f0v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f0v0 goalM u ys) : RunD dom_f0v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f0v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 16 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_f0v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f0v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f0v0 roots_f0v0 goal_f0v0 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f0v0 goal_f0v0 := by
    have h0 : isConstB dom_f0v0 goal_f0v0 = false := by decide +kernel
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
end S_f0v0

theorem low_f0v0 : Lower dom_f0v0 roots_f0v0 goal_f0v0 8 := S_f0v0.noCircuit

def dom_f1v0 : Nat := 0x33333333333333333333333333333333
def goal_f1v0 : Nat := 0x3575777075757770357577737777777
def roots_f1v0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f1v0
def pairsG : List (Nat × Nat) := [(45, 13), (77, 13), (53, 21), (85, 21), (60, 28), (92, 28), (61, 29), (93, 29), (45, 37), (53, 37), (45, 41), (45, 44), (60, 44), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57), (77, 69), (85, 69), (77, 73), (77, 76), (92, 76), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (109, 101), (117, 101), (109, 105), (109, 108), (124, 108), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [45, 77, 53, 85, 60, 92, 61, 93, 45, 53, 45, 45, 60, 53, 53, 60, 60, 61, 77, 85, 77, 77, 92, 85, 85, 92, 92, 93, 109, 117, 109, 109, 124, 117, 117, 124, 124, 125]
def r2sG : List Nat := [13, 13, 21, 21, 28, 28, 29, 29, 37, 37, 41, 44, 44, 49, 52, 52, 56, 57, 69, 69, 73, 76, 76, 81, 84, 84, 88, 89, 101, 101, 105, 108, 108, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f1v0.map (· &&& dom_f1v0)
def goalM : Nat := goal_f1v0 &&& dom_f1v0
def NN : Nat → Nat
  | 3 => 3
  | 4 => 20
  | 5 => 24
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x889b1bc3634f39792a4e0bf0
  | 4, 0, 0 => 0xfb0644a5f3cabf9ae74a4b1fc836ae37bc3e59c1bbf88061b9892254ae89871aabd44fada15a5f128f3580ae8b2b15ef7447e9d47352666b6c0be1c269e99e6439aefc8d34a9ae8320088b2c024cc94e
  | 5, 0, 0 => 0xfd0a81a7f881c1d0f83be870f5cc8a63dd9dc721db495ba0da07e806d3cb8978c76e7dfeb951cc66a84f49d1a15a5f1277b7cb7b75f2649c6eabdff366605ef43ff6c8063dc2fa50374c1eed3749acb43496e780300e27a9238db32e21110b5d
  | 6, 0, 0 => 0xde51ed16ddc8d982dd9dc721b8d0bf7cb3fb338aac504b01814459a380fe80437e8f223666605ef462ca7fd95ff86ef05d54736c503115d1300547b6
  | 7, 0, 0 => 0x66605ef4
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333333333333333333330000000033333333333333333030303000000000333333333333333300000000000000003333333330303030333333330000000033333333000000003333333300000000333300003333000033330000333300003333000033330000333300000000000033003300330033003300330033003300330033003300330033003300000000003030303030303030303030303030303030303030303030303030303000000000303030303030303000000000000000003030303000000000303030300000000030300000303000003030000030300000303000003030000030300000000000003000300030003000300030003000300030003000300030003000300000000000222222222222222222222222222222222222222222222222222222220000000020202020202020202020202020202020202020202020202020202020000000001111111111111111111111111111111103030303030303030303030333333333030303030303030303030303030303030033003300330033003300330033003300003333000033330000333300003333000000003333333300000000333333330000000000000000333333333333333300000000000000000000000033333333
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffffffffffffffffffc00aaffffffffffff003ff55fcbf2fcbf3f2fcbf2fce779de77cf9de779df3ffffffffffffffffffffffff002abff003ff55fcbf2fcbf3f2fcbf2fce779de77cf9de779df39be6f9bf3e6f9be6fcf9be6f9bf3e6f9be6fcf64190640c0000000000000000000062188620c0340d0340c00ffc00aa00000ffd54000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffff00fffff36c03ffffc0000ffcdbffc03ff003ff00f83e0f83f3e0f83e000c731cc73cf1cc731c0036cdb36ffcdb36cdb0036cdb00000db000db00300c0303f0c0300c00006018063cc18060180089e2789f3e2789e270000c0300f3c0300c0300761d8760c324c9324ffc9324c9000e338ce30c07c1f07c0c00ffc00ff00000ffffc0000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x151038c58c1c65c40c3
  | 4, 0, 0 => 0x2a2c90f42a2c90342e2c90d42a2479c42e2469c42e5459242e5490842e2c9044163479c42e4c51442e5451242e2c90c42e2c91442a4c51642e545864262ca164
  | 4, 0, 1 => 0x2a2c91642e5490942e5490742a2c90e4
  | 5, 0, 0 => 0x5c98b087140172a2c8115005ca93382940002e545924005ca8b34494017262ce145005ca8b38494d182e5498b6005ca8b266d40172a2c99250068c15123d4015262ce1650068c17123540172a4c49c5005ca930e7140172a2cc125
  | 5, 0, 1 => 0x68c0b1a3d4015164c79c5005498b06714017164c69c5005ca93167140172a4c5805005ca8b0a7140172a2c9995
  | 6, 0, 0 => 0xd172a2c9906305ca8b264580172a4c59c53460b9526258b95262cd1c63460b95261d8d182a2c98f63460a93160d8d182e2c98d63460b95262d8d182e545856345ca9316098b95262cc1c63460b9316118c172a4c5816
  | 7, 0, 0 => 0xd182e5498b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 38 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 38 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 29 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 29 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f1v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f1v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f1v0 == dom_f1v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f1v0 goalM u ys) : RunD dom_f1v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f1v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_f1v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f1v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f1v0 roots_f1v0 goal_f1v0 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f1v0 goal_f1v0 := by
    have h0 : isConstB dom_f1v0 goal_f1v0 = false := by decide +kernel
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
end S_f1v0

theorem low_f1v0 : Lower dom_f1v0 roots_f1v0 goal_f1v0 8 := S_f1v0.noCircuit

def dom_f2v1 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_f2v1 : Nat := 0x3575777075757770357577737777777
def roots_f2v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f2v1
def pairsG : List (Nat × Nat) := [(7, 5), (7, 6), (15, 13), (45, 13), (77, 13), (15, 14), (30, 14), (23, 21), (53, 21), (85, 21), (23, 22), (30, 22), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (39, 37), (45, 37), (53, 37), (39, 38), (45, 44), (60, 44), (47, 46), (62, 46), (53, 52), (60, 52), (55, 54), (62, 54), (71, 69), (77, 69), (85, 69), (71, 70), (77, 76), (92, 76), (79, 78), (94, 78), (85, 84), (92, 84), (87, 86), (94, 86), (103, 101), (109, 101), (117, 101), (103, 102), (109, 108), (124, 108), (111, 110), (126, 110), (117, 116), (124, 116), (119, 118), (126, 118)]
def r1sG : List Nat := [7, 7, 15, 45, 77, 15, 30, 23, 53, 85, 23, 30, 30, 60, 92, 31, 61, 93, 39, 45, 53, 39, 45, 60, 47, 62, 53, 60, 55, 62, 71, 77, 85, 71, 77, 92, 79, 94, 85, 92, 87, 94, 103, 109, 117, 103, 109, 124, 111, 126, 117, 124, 119, 126]
def r2sG : List Nat := [5, 6, 13, 13, 13, 14, 14, 21, 21, 21, 22, 22, 28, 28, 28, 29, 29, 29, 37, 37, 37, 38, 44, 44, 46, 46, 52, 52, 54, 54, 69, 69, 69, 70, 76, 76, 78, 78, 84, 84, 86, 86, 101, 101, 101, 102, 108, 108, 110, 110, 116, 116, 118, 118]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f2v1.map (· &&& dom_f2v1)
def goalM : Nat := goal_f2v1 &&& dom_f2v1
def NN : Nat → Nat
  | 5 => 8
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xf4086ae8cd034d99ae890dc09e07800b778e44ab7526ec902681467d165be507
  | 6, 0, 0 => 0xff960beecb25b0dec633eabea9e494cba4d05c7aa3aa0dfd9ce6eb72778e44ab6768e335451569162681467d212dc725
  | 7, 0, 0 => 0x778e44ab
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0505050505050505050505050505050503030303030303030303030303030303000f000f000f000f000f000f000f000f00000f0f00000f0f00000f0f00000f0f000000000f0f0f0f000000000f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000000000000f0f0f0f0
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffffffffffffffffffd8c63ffffff326def7ffffff00090843fff327ffdbdeffff000fff48423e93e93e93ffc0af2af2af2fe1f33273273249ce755f55f55fe1efea82a82a807840336336336d8c61435435434078305b05b05b000fc003ffc002def7000000fff6f7bc0000000009ce7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffffc0c62fffffffff00003ffffff3200c62ffffff00000003fff323ffc0c62fff000fff00003c03c03c03ff800f00f00f0fc1f33233233200c62007007007e0e77fe3fe3fe07c62337337337fce77c3fc3fc3c0f830ff0ff0ff001fc003ffc003ffff000000fffffffc000000003ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x284880c3d400a121c410500284870a3d400a122038051a2c509101d800a101c20f500284880e3d4009101c18f5
  | 6, 0, 0 => 0x1a2c5090e15868a121c40c61a2c5080e118509101c58f614244071a3d858a121c40e616284880e05868b142440761a2c4880e0d868b1424406600284880e3d468a12203826
  | 7, 0, 0 => 0x68b14244076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 17 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 17 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f2v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f2v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f2v1 == dom_f2v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f2v1 goalM u ys) : RunD dom_f2v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f2v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_f2v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f2v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v1 roots_f2v1 goal_f2v1 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f2v1 goal_f2v1 := by
    have h0 : isConstB dom_f2v1 goal_f2v1 = false := by decide +kernel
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
end S_f2v1

theorem low_f2v1 : Lower dom_f2v1 roots_f2v1 goal_f2v1 8 := S_f2v1.noCircuit

def dom_f3v1 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal_f3v1 : Nat := 0x3575777075757770357577737777777
def roots_f3v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f3v1
def pairsG : List (Nat × Nat) := [(11, 9), (11, 10), (15, 13), (45, 13), (77, 13), (15, 14), (30, 14), (27, 25), (27, 26), (30, 26), (58, 26), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (58, 56), (60, 56), (59, 57), (61, 57), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [11, 11, 15, 45, 77, 15, 30, 27, 27, 30, 58, 30, 60, 92, 31, 61, 93, 43, 45, 43, 58, 45, 60, 47, 62, 58, 60, 59, 61, 75, 77, 75, 77, 92, 79, 94, 92, 91, 93, 91, 94, 122, 107, 109, 107, 122, 109, 124, 111, 126, 122, 124, 123, 125]
def r2sG : List Nat := [9, 10, 13, 13, 13, 14, 14, 25, 26, 26, 26, 28, 28, 28, 29, 29, 29, 41, 41, 42, 42, 44, 44, 46, 46, 56, 56, 57, 57, 73, 73, 74, 76, 76, 78, 78, 88, 89, 89, 90, 90, 90, 105, 105, 106, 106, 108, 108, 110, 110, 120, 120, 121, 121]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f3v1.map (· &&& dom_f3v1)
def goalM : Nat := goal_f3v1 &&& dom_f3v1
def NN : Nat → Nat
  | 5 => 3
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x600b2f365898c10e07abc4fa
  | 6, 0, 0 => 0xc60a6f68bdfead66a95342a6a66270838df2207b6903d4715898c10e456391a022a3dfa8222da8760985dd10
  | 7, 0, 0 => 0x5898c10e
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff00ff00f000f000ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff000000ff000000ff000000fc00fc00fc00fc00cc00cc00cc00cc00f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa0055005500550055005500550055005500330033003300330033003300330033000f000f000f000f000f000f000f000f000000ff000000ff000000ff000000ff0000000000ff00ff0000000000ff00ff000000000000000000ff00ff00ff00ff00
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffed063fffffeb9b6ff7ffffff80048043fff5f5fffb418fff8007ffa5023ffffffffffffffa8fe87d47ff03fffffeb9b6ff7af257d5797e9f2bc95f400120105cdeb2ae693f9f15ce5f8afc1bf3a8c681d40f9028c8535465b01850da82a868160c15c05e0ae003f0007ff8005afdc000001ffedfef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff80003fffffe1980762ffffff80000003ffc0f1ffe0000fff0007ff80003c0ff07e07ff9df00fc07807fe003f38f819807620f003c0787e1f03c00f000000000cce3206601d8b00c607807c09d3fce7e1fe0fd8bccc737e67f89df0ffc3f8781e0c3fc0fe1fe007f000fff8007fffc000001fffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd161848a51e345890e19800b0e1848e5
  | 6, 0, 0 => 0x78d161c303616243861a45878d121c30c61a2c3861221868b121839061e344870c09878d162438661e345890c11878b121c30161a2c4870c01878d16243856
  | 7, 0, 0 => 0x78d16243866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 18 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 18 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f3v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f3v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f3v1 == dom_f3v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f3v1 goalM u ys) : RunD dom_f3v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f3v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_f3v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f3v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f3v1 roots_f3v1 goal_f3v1 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f3v1 goal_f3v1 := by
    have h0 : isConstB dom_f3v1 goal_f3v1 = false := by decide +kernel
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
end S_f3v1

theorem low_f3v1 : Lower dom_f3v1 roots_f3v1 goal_f3v1 8 := S_f3v1.noCircuit

def dom_f4v1 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal_f4v1 : Nat := 0x3575777075757770357577737777777
def roots_f4v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f4v1
def pairsG : List (Nat × Nat) := [(19, 17), (19, 18), (23, 21), (53, 21), (85, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (58, 26), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [19, 19, 23, 53, 85, 23, 30, 27, 27, 30, 58, 30, 60, 92, 31, 61, 93, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94, 122, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [17, 18, 21, 21, 21, 22, 22, 25, 26, 26, 26, 28, 28, 28, 29, 29, 29, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90, 90, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f4v1.map (· &&& dom_f4v1)
def goalM : Nat := goal_f4v1 &&& dom_f4v1
def NN : Nat → Nat
  | 5 => 3
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa4ed94b960e0d17f439e90e5
  | 6, 0, 0 => 0xf986451ef68578e2efbc2f3eb92ef7bea5e8d65e93f7715a900afa3c60e0d17f42a1c0b222e7a21c13b889f8
  | 7, 0, 0 => 0x60e0d17f
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff000000000000ffff0000ffff0000cccc0000cccc0000ffff0000ffff00000000000000000000ffff0000f0f00000ffff000000000000ffff000000000000ffff000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff000000ff000000ff000000ff000000fcfc0000fcfc0000cccc0000cccc0000f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa000055550000555500005555000055550000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f000000ff000000ff000000ff000000ff000000000000ffff000000000000ffff00000000000000000000ffff0000ffff0000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffed063fffffeb9b6ff7ffffff80048043fff5f5fffb418fff8007ffa5023ffffffffffffffa8fe87d47ff03fffffeb9b6ff7af257d5797e9f2bc95f400120105cdeb2ae693f9f15ce5f8afc1bf3a8c681d40f9028c8535465b01850da82a868160c15c05e0ae003f0007ff8005afdc000001ffedfef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff80003fffffe1980762ffffff80000003ffc0f1ffe0000fff0007ff80003c0ff07e07ff9df00fc07807fe003f38f819807620f003c0787e1f03c00f000000000cce3206601d8b00c607807c09d3fce7e1fe0fd8bccc737e67f89df0ffc3f8781e0c3fc0fe1fe007f000fff8007fffc000001fffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb0e1848e51e345890e19800d161848a5
  | 6, 0, 0 => 0x78d162430461e345870c0d878d121c30c616243861a45878d121c30261e2c4870c05868b121c30061e345890e19878d162438561a2c3861221868b12183906
  | 7, 0, 0 => 0x78d16243866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 54 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 54 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 18 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 18 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f4v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f4v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f4v1 == dom_f4v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f4v1 goalM u ys) : RunD dom_f4v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f4v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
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
  scr dom_f4v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f4v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f4v1 roots_f4v1 goal_f4v1 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f4v1 goal_f4v1 := by
    have h0 : isConstB dom_f4v1 goal_f4v1 = false := by decide +kernel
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
end S_f4v1

theorem low_f4v1 : Lower dom_f4v1 roots_f4v1 goal_f4v1 8 := S_f4v1.noCircuit

def dom_f5v0 : Nat := 0xffffffff00000000ffffffff
def goal_f5v0 : Nat := 0x3575777075757770357577737777777
def roots_f5v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

namespace S_f5v0
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (77, 13), (15, 14), (30, 14), (19, 17), (19, 18), (23, 21), (85, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (30, 28), (92, 28), (31, 29), (93, 29), (67, 65), (67, 66), (71, 69), (77, 69), (85, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 77, 15, 30, 19, 19, 23, 85, 23, 30, 27, 27, 30, 30, 92, 31, 93, 67, 67, 71, 77, 85, 71, 75, 77, 75, 77, 92, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 26, 26, 28, 28, 29, 29, 65, 66, 69, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f5v0.map (· &&& dom_f5v0)
def goalM : Nat := goal_f5v0 &&& dom_f5v0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 66
  | 6 => 146
  | 7 => 47
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb4d36873
  | 5, 0, 0 => 0xe8e00757e829cbd1e032cefadeb1fd76dd0f5b37d7f698c9d2e4374bc0494dfcb30e8d7eb28f8c83b0f3d6b7a526108c9fbdcc9b906dd6e28b7c935988c7c7ed8844e00685c88068844bf2098207ad4e8089e4947d3c07017cd0df1d78e2985571346d4f6fdce7166e47d60b6c5d53b36ada9abf65e3428f64b41f725f2ff7275edbbeb859ecb40353e090b9522c36344fb29a4b4d608fe749dfd49547fce795476e13e141f8c65840730f3e3e07c3d737242deb33c386ba3149ead12e76f58e2cfa81bb2905646724747dbf235ae57c1f4c385118bb7e71180ab15615dc7f5e14d02fdd100e46140a17b6ab0966072c07a5418a069a185e0152b41200b8cecf
  | 5, 0, 1 => 0xfcb21b10f087e504
  | 6, 0, 0 => 0x74aa78a26f53a8bc6c9725886bfd40456be1cc1969991d8b67f68c866760575766bc7c276606b0dc64a5a5055f6ed6d45d41ae43587607f65851a88956eccbed563649c255502dc05517f296544dda32508487734efb4b6a49f66eec481bb75544bfa0bb439c0b0a405e2e303d7eef0e3c755d953aa0f7a73747ed1b37280c2c36e77e4635e52ab835d5515a344c155133e592fa2ed3317c2e7150b82bcbde942ad6f74a291c998b267c854a261de408217bae472119c0e21f1bd9731c38482d1a5d909619b9b1b5195cd72115cc6dd91529b449146dcd251433b84413bb25850ffb6e700e7e86b40bb4ce3e06e927f1067e000d03e7302b03e0cebb01b259c0
  | 6, 0, 1 => 0xe2f96d61e1e60246e07573d2deb1fd76de0b17a9ddf6a77fdd8db1a9dc78dec5d92b0132d7a1c529d61f0c35d427415fd154c8cacf643792cdd480acca20302ec8a7906dc3cacaa1c0494dfcbe9137f4bd70a7aabb1ef158baf70bc1ba134b17b9ab3a15b9780b46b632850ab2b28557b0f3d6b7ae2fa08fae097749ac2e115cac13330aa5621b27a4498529a3893470a362cccba2689f61a15966769e057c1c9d31d1309b834ef199bb67049688ccec948498d39391ce6e9313281c91e82bd3906dd6e2902326488e4781cf8cbe45c68a65efbf896389a888e97bec88b1e81288328e0e85b122c0859a497284110d69834c6e537e7b51337beb67f878e29855
  | 6, 0, 2 => 0xfe3f81fcfc73c723f9be970cf65f346af60a74a3f40c3963f3f57f66f20f14b7f13ece56ef90637fed4c1ec4ec229416ec03fee3eb484709ea136dabe8155093e5d704c7e356c686
  | 7, 0, 0 => 0xff782ea1fe5745e0f4954cedf231549cea455cd6dc8b6dddd154c8cac8a7906dc0949f36bf924ba8afc321b4a73e719da42c5ed9a40ab1869f3f0b399cf33be79b834ef1975c4eca96bb0d869391ce6e8d94511b8a604ae9850b93bc7fc5897d7bd34f3b78e298556822335967b8389962816a6861a3a5e05549165d53f74bfa5346ff6e520ddefe49f66eec44bfa0bb3aa0f7a735d5515a344c15512f0f3c1729c37add296505ca2833924a28073d4d1c38482d0d9c938409ab51ad
  | 8, 0, 0 => 0x78e29855
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ffffffff00000000cccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccc888800000000cccc888800000000cccc000000000000cccc000000000000cc88cc8800000000cc88cc8800000000cc00cc0000000000cc00cc0000000000c8c8c8c800000000c8c8c8c800000000c0c0c0c000000000c0c0c0c000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000008888888800000000aaaaaaaa000000000000000000000000aaaa000000000000aaaa000000000000aa00aa0000000000aa00aa0000000000a8a8a8a800000000a8a8a8a800000000a0a0a0a000000000a0a0a0a000000000888888880000000088888888000000005555555500000000555555550000000033333333000000003333333300000000333333330000000000000000000000000fff0fff000000000fff0fff000000000f0fffff000000000f0fffff000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000003f3f3f3f000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff0000000000f000f00000000000f000f0000000000000ffff000000000000ffff000000000000f0f0000000000000f0f0000000000000000000000000ffffffff000000000000000000000000f0f0f0f000000000000000000000000033333333
  | 0, 1 => 0xff00ff0000000000cc00cc0000000000ff00ff00000000000000000000000000ff00f00000000000ff00f00000000000ff00aa0000000000ff00aa0000000000ff00000000000000ff00000000000000fcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000cccccccc00000000fcfcfcfc000000000000000000000000fcfc000000000000fcfc000000000000fc00fc0000000000fc00fc0000000000fafafafa00000000fafafafa00000000fafafafa000000000000000000000000fafa000000000000fafa000000000000fa00fa0000000000fa00fa0000000000f8f8f8f800000000f8f8f8f800000000f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0000000000000f0f0f0f000000000f000f00000000000f0f0f0f000000000c0c0c0c000000000f0f0f0f000000000c0c0000000000000f0f0f0f000000000c000c00000000000f0f0f0f0000000000000000000000000f0f0f00000000000f0f0f00000000000f0f0a0a000000000f0f0a0a000000000f0f0a00000000000f0f0a00000000000f0f0000000000000f0f0000000000000f0f0000000000000c0c0000000000000f0a0f0a000000000f0a0f0a000000000f0a0f00000000000f0a0f00000000000f000f00000000000f000f00000000000f000f00000000000c000c00000000000eeeeeeee00000000eeeeeeee
  | 0, 2 => 0xffffffff00000000aaaaaaaa00000000ffffffff000000008888888800000000ffffffff000000000f0f0f0f00000000ffffffff000000000000000000000000ffffff0000000000ffffff0000000000ffffff00000000000000000000000000fffff0f000000000fffff0f000000000fffff0f0000000000000000000000000ffffcccc00000000ffffcccc00000000ffffaaaa00000000ffffaaaa00000000ffffaaaa000000000000000000000000ffffaa0000000000ffffaa0000000000ffff888800000000ffff888800000000ffff0f0f00000000ffff0f0f00000000ffff000000000000ffff000000000000ffff000000000000ff00000000000000ffff000000000000f0f0000000000000ffff000000000000cccc000000000000ffff0000000000000000000000000000fff0fff000000000fff0fff000000000fff0fff0000000000000000000000000fff0000000000000fff0000000000000ffccffcc00000000ffccffcc00000000ffaaffaa00000000ffaaffaa00000000ffaaffaa000000000000000000000000ffaaff0000000000ffaaff0000000000ffaa000000000000ffaa000000000000ff88ff8800000000ff88ff8800000000ff0fff0f00000000ff0fff0f00000000ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00000000000000ff00ff0000000000f000f000
  | 0, 3 => 0xffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000f0f0f0f000000000ffffffff00000000cccccccc00000000ffffffff00000000cccc000000000000ffffffff00000000cc00cc0000000000ffffffff00000000c0c0c0c0
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd65cb3afdf7fd65cb3afdf7fd65cb3800000d65cb3afdf7fd658002fde00d65cb3afdf7fd40ca02f8370d65cb3afdf7f860c122cd34c72f5ffe37dff72f5ffe37dff72f5ffc0208072f008637c007005e46301f072f5ffe37dff22a55e6071cc5254b3a35d7f8d0a001c820029a34c50208029a34c50208052f0bb837c3f5055f7830dff5050a1afdf7f5050a1830c335050a1830c3302f01b807c0f02a01a00700c0005f78001ff0005560001cc0000002fdf7f0000002cd34c000000000000
  | 0, 1 => 0xfd0fe47f83f0fd0fe4500080fd0f447f83c0fd0fe47f83f0fd0a007f8200ffffffffffffffffffffffffffffffd02080fffa087ffe00fd0fe47f83f0ffffffffffffffffffd02080fffa087ffe00fd0fe47f83f0ffffffffffffafaf5e7cf3ccafaf5e7cf280afaf5e7ca3c0afaf5e7cf3ccafaf5e7cf280afaf5e7ca3c0afaf5e502080afaf4c7cf3c0afaf5e7cf3ccafaf4c7cf3c0afaa087cf200afaa087cf200afaf5e7cf3ccafaf4c7cf3c0ad0f447c83c0ad0f447c83c0f6fdffefffff
  | 0, 2 => 0xfffffff37dfffffffff37dffffffffd32cb3ffffffd02080ffffec7ffff0ffffec502080ffff5e7fffccffff5e502080fffebbffff7fffffffffffffffffffd02080ffffec7ffff0fffebbffff7ffffaa9fffe33fffa087ffe00fffa087fa200fffa087cf200fffa087ffe00fffa08502000ffaffe7ff3fcffaffe502080ffaa087ff200ff5ff7ffdfffffffffffffffffffffd02080ffffec7ffff0fffa087ffe00ff5ff7ffdffffd5fe5ff8ff3fd0fe47f83f0fd0fe47f8280fd0fe47c83c0
  | 0, 3 => 0xfffffffffe80ffffffffa3f0fffffffcf3ccfffffffffffffffffffffe80ffffffffa3f0fffffffcf3cc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc64c917fffffc64c9106cb2ac64c91000000c6400006c800c6400006c800c00c80060320c00c80060320060c1000c308060c1000c30830306ee134d530306e80000030306e8000003030006134003000606100d000000e6030c400000e6030c4000000000000cfcf911ecb2a39b36ef934d539b36e800000fff0ff87fc3ff87fff870ffff870e1fffffff870e1ff3cf7f870e1870c3307f01f80fc0f07801e00f00c000fff8003ff000f1e0003cc0000007fffff00000078f3cc0000007934d5
  | 0, 1 => 0xf80fe0060320f80fe0000000f80f007f03c0f800607f00d0f800007f0000c7cf9f7efbeec7cf9f06cb2ac7cf9f000000c7c0007ef800c00f807e03e037bf7ef9f7dd37bf7e80000037b00079f400300f607903d0078f1e78f3cc078f1e78f3cc078f1e78f000078f1e7803c0078f1e00c308078f1e00c000078f1e000300078f1e000000078f0078f3c007800e78f0c407800078f0c007800078f00007800000c000000f0e7833c4000f007833c0000f007803c0000f00000300f67cffe7ffff
  | 0, 2 => 0xffffffe134d5ffffff800000ffffff870c33ffffff800000ffffe07ffff0ffffe0000000ffff1e7fffccffff1e000000fffc917fff2afff06efffcd5fff06e800000fff0607ffcd0fff0007ffc00fff0e1fffc33fff0007ffc00fff0007f0000fff00078f000fff00006c800fff000000000ff8ffe7ff3fcff8ffe000000ff80007ff000fe4ff17fcbfaf83feeff37f5f83fee800000f83fe07f37f0f830007f3400f80fe07f03f0f87fe1ff0ff3f80fe07f03f0f80fe07f0000f80fe07803c0
  | 0, 3 => 0xfffffffffc00ffffffff03f0fffffff8f3ccffffff86cb2affffff86c800ffffff860320ffffff80c308
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2c790a54
  | 5, 0, 0 => 0x144f1664a9405ca2788a2501461162ee540423c597cd50144b1e5a8540513c3912a500c0b1e7f39405c3d08b2750170f1652ed40512c3512a5014611630a9405c3c39126501461163c21405c3d44b2350078b064ca9405c2c351265
  | 5, 0, 1 => 0x108b263ce540303c5ad3b50144f16968940422c796a650108b1e709940422c796845010981e2b3940512d08f2b5017211e2299405184b4b0f50144b223ce540512c796bf50108f0e4ca940512c796a250144b1e708940422c3532a5
  | 5, 0, 2 => 0x108b1e5a9540513c5973e50108f161299401e2c8932a50144f1616a9401e2c1112a50078b0244996e5184c0f1660170f16169940518478aad500c0f16a0f940164498f6350170b1e6c9940513c584a250108b513cb140423c5a7aa5
  | 5, 0, 3 => 0x14611e5a3940516078abf501461165a3540423c5932a50170f16948940513c5a02a50108f1614a940513c5912a50144b1e5a1940423c599aa50170f164499405c3c5852250108b1e5b3940518458f2d50170b1e6e89405c3c59ea65
  | 5, 0, 4 => 0x108f16b09940303c5a0cd5
  | 6, 0, 0 => 0xb878b22a299ae423d44b286a30981e2d79a11e2d728af6b908b303cddae513c583c36a308f302cd1a8c2607b1956b878b5184a5ae423cc0b3368478b2660a9a11e2c1182a68478b026099ae513c5914c6b90981e2759a1303c581046
  | 6, 0, 1 => 0xb944f160e89ae513c588226b90981e2c11a8c26058f636a278b5c6101ae423c5980a6a278b4244a9a8b02d08f616b8c0f512d19a8c23c595646a2c0b5c3cfda8c26058f006b9461301e81ae5184c068e6b878b424499ae513c598226
  | 6, 0, 2 => 0x84c0f512d55ae423c583a666078b518569ae423c588266b908f16081da8c22c1cf636a308f1660a9a11e2d4532a6a30981e2c09a1302c7b1ce6a3098163c31ae516108b1a6b8c0f512cf1ae423c598266b9458163325ae518478b316
  | 6, 0, 3 => 0xb944f0e6089ae303d08b546a278b0660a9ae512c358226a30981e297da8c22c7b1ad68478b516161a8b03c581066b878b426129ae5184c0b186a308f160ea9a8c23c581076b878b066099ae303c582066a30985c3c55a8b02c18f636
  | 6, 0, 4 => 0x1461163cb568c2605868c6b90981e0839a8c26038f636b908b0d6099ae518458bba6b944f302cc9a8c22cc0f60684c0b5c3d39ae426058dd76b9098160835a8c260586e36a308f166005a1302d44f626a2c0f167d95ae5184c0f166
  | 6, 0, 5 => 0xb8c0f16776dae512c88f3a684c0f169b99a8c23ca8b356b9098512c71a8c23c3982a6b944f166015ae426078b536a30981e0439ae516078b066a308b0d60a9981e2d721506a3098160435ae518478b076b908f0e6099a8c26058f1f6
  | 6, 0, 6 => 0xb9461302c35ae422c98f3a60144f1644a96e516078b446a308b1e60b5a11e2d7184f6a308b303ce1a8c26058ee36b8c0f422d15a8c23c5985d6b944f160c1dae5184c0f1160170f16449968c22d70f2d6a278b5c84b9ae513d08b246
  | 6, 0, 7 => 0x6078b5ca305a8b02c7b1bf6b908f16600d80423c5932a5a278b22b8a9ae1e2c898266a278b42612dae513c5980b6b878b046089a8966088f636b944b303cd9a8c23c583dd6b9461303c39ae423c598526a308b1e2ea9a8c22cc0f396
  | 6, 0, 8 => 0xb944f16610dae423c59359684598263d8dae1e2d4583d6b94581e0c39a8b03d08b47684c0b043d8da8c23c598096a278b2260a9ae5184788356b94611e0e39ae51605830d6b908f160f49a89e2c098226a3098161f8dae51845838d6
  | 6, 0, 9 => 0xb94581e2521a11e2c9ae2a6
  | 7, 0, 0 => 0xb9461303c587bdca2c0b423c65e8c2605ae1ec6e028c23c5982a601461303c581300b908f166099805c84c0f1608c028c26058f636b9461166079d3dca308b303c5dee42605a89e36f461302d70f1d7b94581e84589380b944f166089a1303c5ae519af728b03c5a1067
  | 7, 0, 1 => 0xb9461303c590380b94581e2c19ae42607a89626f0981e2d728e6701728c23c583b5ca278b426131ee513c5a13044f4611e2d718647a30981eb858a3dc84c0f512d59c05ca30981e2cd721302d44f577a308f16b8c153d184c0f16b809ee423c5a8b0b2f7181e2d4613b7
  | 7, 0, 2 => 0x5ca308f302cd5ee5184c0f161cf728b02d08f497b9461302c786bdca2c0f422d21e8b03c5ae427ce02e5184c0f0e601728c260586b5ca308f16601dee51847981620f461303d70b5f7b8c0f16a30adbd16078b5c8595ee423c5a8b04cf721303c5a8847
  | 8, 0, 0 => 0x2e5184c0f166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 48 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 48 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 103 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 103 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 39 64 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 103 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_64)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 103 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 103 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f5v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f5v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f5v0 == dom_f5v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f5v0 goalM u ys) : RunD dom_f5v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f5v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 66 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 64 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 66 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_144 : ∀ i, 144 ≤ i → i < 146 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 144 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 146 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 47 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 32 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_f5v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f5v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f5v0 roots_f5v0 goal_f5v0 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f5v0 goal_f5v0 := by
    have h0 : isConstB dom_f5v0 goal_f5v0 = false := by decide +kernel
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
end S_f5v0

theorem low_f5v0 : Lower dom_f5v0 roots_f5v0 goal_f5v0 9 := S_f5v0.noCircuit

def dom_f6v0 : Nat := 0xffffffffffffffff
def goal_f6v0 : Nat := 0x3575777075757770357577737777777
def roots_f6v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f6v0
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (15, 14), (30, 14), (19, 17), (19, 18), (23, 21), (53, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (58, 26), (30, 28), (60, 28), (31, 29), (61, 29), (35, 33), (35, 34), (39, 37), (45, 37), (53, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 45, 15, 30, 19, 19, 23, 53, 23, 30, 27, 27, 30, 58, 30, 60, 31, 61, 35, 35, 39, 45, 53, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 26, 26, 26, 28, 28, 29, 29, 33, 34, 37, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f6v0.map (· &&& dom_f6v0)
def goalM : Nat := goal_f6v0 &&& dom_f6v0
def NN : Nat → Nat
  | 5 => 207
  | 6 => 933
  | 7 => 743
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x514d6d974c82d6ee4b227d7d48a5b4d74863440c47a1dee1478d898e46840f9244dd482f4430c1e843eecc86438fe12b426c3997424df20c420ba19e40ffca753a283fa5386c447c37d28f6d36ed034c36e5b9a9366f508435f793ba34a7a2a733c0b050300084262ff575452e5ba1ca2dca0d2a2bd2f234255f99902558fdcc252fc34e24e589fa238de249227ff3412237d1fb20344a1a1e5c71ed1e4b1fa41730bcf7119cbddf11681424108bffb910326a650f7e532a0f0e3a5e0e5d95570dcea31e0d8a09d20d603d370d5a660d0d2b05800c4ccdba0c3332b20b10440c0a8a181407435aa604919a4d041c8eab0351e3ca0322833d02b634b70082862a
  | 5, 0, 1 => 0x9b41b4e7997f8fdf98f4b566965bfb80955a50e193fa4b9d91dc65cf91a5fab4910a41338f41b2818d5003c58a5d0dd0899bf639898503318935d73488fc1e6688ecbb2e859f13b685823b7b854e476d85297eb28468ba7f845b9fac82f19b8982264cbf80f5dff88090355d7ff2b0ae7d4d027a7cbe62987bc377317b0b1ac37a60383c78b04a2276590e8775ea2e6b759bd6d674e699d77348892c71a5ad8e70cf046d6ef1c3a66d93fb896c86862b69ea9970694006e969045699675380ca653e326c64bd70466435b7a462f7e2a360d4eb905e83f5065e5494795d06c7985a96d61f5a41531859a6d6e9589d2ebd5818b7985602740954062b7352fd434f
  | 5, 0, 2 => 0xe83d4cc1e73a285be5536188e50e8350dfda2477df4b4879ded6f52ddd17588edc069a68dbb4c514d5924978d4ce72ead42612cbd2645350d11c3fa7d10aea11d061ad18cf221263ce7292b6ce04f530ca5eca33c85bd10dc818e6b7c7168bc0c5884885c4d9f23cc4721825c44c6ce1c1aafc75c138ad81c0ec7269bf6270c0bedad230bb5e32ddbb381c1cba5aa6b4b9913dcdb734c600b559ee7db3aee024b39454fdb30a56f4b28e3536b255f605b156a055b043cd36aee591bdaddf01feadaaf635ad1a300cab4d3b38ab27241da9d945d9a9b8d6b2a74e4469a63aa083a12beb35a02897599e5fc6009e45967e9e17d6129d2d54ea9c7e58839c6bbdb4
  | 5, 0, 3 => 0xfe56f3dcfd026c7afca573f3f7e649b3f71ff08bf530a22af3b3b936f2c46a1cf23550a2f142aa9ef01848afeab0b234e9cd793be9ab36f3e917695b
  | 6, 0, 0 => 0x1182f320116d79e0112e514e10c257db108bffb90fb01c4b0f6ca2e20eced3d70ebe0cb80e3f4ebf0e2a50140da709620d3e6ca40c99b5140c7b21910be0d72c0baa8e720b3e400b0b33435e09fe9a6209959660095fa29d092b6c1f08d3792108b46f52089a2966088cc5440888656d086cdfda084578000814b218078aac43074248b60707f67106e716c206b9d59806679de70621985305dd860d05c1646e05a79a080596f862055d6ef804fb0f4604afedc004a5886f0493c91804906548040dc63304074d7003edd68b037fee6003641dc102f28f4a029c9ef80237a43601fc513d01769af30165a0ae0161a86b00eabbaa00bdbab6009955070072d030
  | 6, 0, 1 => 0x2332414622dc4f272273253521d91fdd21842ae9212306d52102e95220b1ec51208551412063081f2062efbb201fd78b1fef4ad61fdecc5e1fb7efa01faa59831f8cc8c71effd8651e16dfe61dfe71b31d62d0351cbd3cc71c48159d1bfacf091be2b5c41bd5deb51bc214761b4072e01a78546f1a0188ea19752525195602b7193d17db1929bf0318af80db188d282f18684bd8185d5670181fe0c017d09d9a17cc075117b12138172a2bc116bbce1616a106b0161755481607c03115bb728a15b9b74815b1285d157a3dce15426d14142e8f3013d33d5f13cbc00f136824e01315a58513032b05127fcace1278d0ba120369f511e039cf11c5872511a69700
  | 6, 0, 2 => 0x31a5d7e731a43ffa315723ea30a110b0308f54cd300084262fe5750f2fe55a462f93ec712f65b9bd2f5ca9c32f50f2502e89b9182e7507a32e628a732e38c7302e11a1fb2dd013742da1ede32d7e680c2d7440682d6a5fa72d35c0682ca3db2a2c6b46e02c5061832c4b0acf2bd2f2342b9a7e4e2b88df262b406e252a8dc6b72a887eef2a77363d29bea022297eab392979078c295b6c5f2941d15728b2e637287e655828688484281ee2b12817a99527a782b9279a47d1276b52782680e8eb2666800f2604380f25d2195c25a07c7c25858ef02548c18624daaf8a24c9edff248f0d9f245a0830242c7703242c6d8723dba52b23c52f1c238de249234ef1cd
  | 6, 0, 3 => 0x44dd482f43d58ce74362fc8742fbcc0042edf70242db8fef42bda89c42704b01426c3997419dd8a241979212417a48b241591212411cafad40e2954240c65ef0409c80ee409b3a41409aa95840804a9c407cda7f407b6631406414bc400e21f7400a83e43f3a27863eb7fd403eab25c13e704cda3e622c413dfe2c853d9fb85d3d76905f3d4f69ca3d1a391e3cfa1f0d3c770bda3c115fb43bacc23d3b7873503b221cad3b1afe433ad8343a3a7d60653a3feedd3a05fd4239e48eda39020da53829b49c37f30bc737d4628e3692271535c779793515621d34ccd89f3446f46933e8507a3299ccda3292a056328fdda8328811d132694cac3249109b32409d82
  | 6, 0, 4 => 0x595db0335900572358799f55586bd7af5816a53e56eaf36756c2cb6f565f8d99561db8b155ee582455bd581155bba54155a121bf559a1d1e5465d6d25438a43e53b5c30f53ad5af4531e95ae5206c224520215a251a2b6225191ae79510de58550bce2765083f0344ff432354f93fc054f709b074eb7b8bb4e7deff64e41b9944e3c52824e109db64e0339944dd039624dcaf20f4cf2ec794cc02cf24ca360524c7e6ac14c1bba384b3fba204b2f5ad94b2b93024976090b4955eefa49265c7748d0d3ae4894376c48613f684825eaab4805d09a47c7499e4722bb6146c8b5be467c5028466f66a1463ba379463ae7f1461b4e494616891d4575b099453f28bb
  | 6, 0, 5 => 0x68de01cc68a4ac9b686d0778686a318f685bf5e8683b1a496836bf516819d4e96816834067de309067becc8767a7b894677a3d8d6758a1346725774766c99e416681a347667af546662247fd65cc276764fc796b64e1f11f6491b3d96453cea46314438a61ee8e7d61ebe6d461cfb08260d9ab4460d66b3a60bd1b2260b6e730604609aa5f5ea1ea5f553d555edc08145ed57f895ec8ca955e83f5065e7c0c9f5e5494795e3eb07b5e227f2d5e039c7f5dee65685d9f058b5d18b2635ce65b425cd01f2d5c9d60065c19c5ba5be65d6c5bdb1b8c5bcb7f185bc894035bc2c3a35baacf9d5b9a30bc5b8c3cb25ab8e1645aabbcfd5a3626065a0469bb59cc3c34
  | 6, 0, 6 => 0x78eb89547894e171784a612577ce568a77a5978577943481772dc708771c4c3776b5758e768af728763ef1d87619e7da75ca1c8575c72885759a695f758a8c5d7579612d755be95f7513818c75061d6a74aff2f57495efb2745bd03f74311643741e06947312b6537302aed672a456e87296486171d54fce7149668470d22084706ef0667021b7537015aa857008ea306f22b16c6f158fef6f0aff586e809ad26df6e7346dbb203d6d46e3386cecfdc36bc8ccaf6baf72446ba983f36b87f9036b7ac8896b70507e6b5c537d6b314f766ae7899b6accfb1f6ac59d656a9eb41e6a4996386a48b3e669e6790969e38b5569e1311669917593695c615068fcf793
  | 6, 0, 7 => 0x8c992fb18c8d3adc8bdce0158bd321ec8a83038c891b8fce8910541088fc1e66887d9023887240508852bdaa8832be9787ee893a870b1bd386b7258e86630ba686590992864ea8028612f53e85f066dd85d58c0a8591e00185849647849ab5158490bd4584880e1c84495bc784219a1183bc2f4f83ac0491839e9c478383f17782a05b658290ad6e81f376a581d71dd681ca9fa981bbc53a813df41f810b93c381053ffb80917293807a81497f8c196c7f7c832b7f7751ff7f112cff7ed4395c7e94b10c7e40bf527e3bf2437e305d757e254b327d37d2717cc459397cb753eb7b7e9d377b765d597b5963be7b482bfd7ab8a6e579bd68b979a156e7793a063c
  | 6, 0, 8 => 0x9fa8dfcb9f9078759f46a5979f0d61009eee99f89e8be2349e5b88e99e43764d9e1f300d9e1ab0099de24bff9cdc92fd9c6167b79c5ecd359a9138b999cd013d99bfd5c499411a5998e90ac9984c4a5a983deb0f982c304997cb67a5979c28f49798ec6996f08e6396b0e57096a5068f968459d59673157095f8035f955e6e92955a50e1950a705594a49843946e9f599450bf94943af40a92644cf992491b04921df0af91c4385190d9d48b908204e99075a0a19003a87d8fbfa1588f99dbd38f59b8b38f0079338eec7d5b8ed3bd8a8eb424378e8fa3048e3568cc8db179a68d9c5efb8d8c73ba8d8230868d7290bf8d2aae868cf4148c8cd651368cd01134
  | 6, 0, 9 => 0xb5de6778b5b7fa5cb433bc7db39cc29bb335ef9cb335025eb30d3d83b2f92608b2c6acfab20d0055b1158cbfb10f5dbfb057304eb0223c35b015286eafe8ee25af752426af698665af54e815aebae999ae26bc38ae18dfd8ade37bc8ad5ab408ad25fe13ad0c5c73acc3bfb5ac193c52abfe955fabeef3b2ab79b040ab508d02aab90ec9aa082829a9ad7b5ea8d53c34a7c4aa15a7945669a77fa3a9a7098271a6c1c6c0a69538f0a6748bb5a6501f94a624b484a5fe60d3a5ee86b9a5715c6ba46e33e9a2a86116a25257cea2056600a1f02b48a1efd5dfa1d292b5a1ba2f8ba137c996a1129ef3a0fafd4ca0b3d5dea0b35c36a0b08c86a096c3f7a01209dc
  | 6, 0, 10 => 0xc7359f0dc7251523c70cef06c6214d18c5f0f599c5d117bcc5410dbcc51c0d65c5028dbcc4edc64fc4c28706c4721825c46a28ecc42ce9b6c418de1bc3644b8dc2f0c3e6c236b037c22ecee7c1fbaf7dc1d99c0cc0f40febc00e61a4bff89288bfce70a3bfbab400bf690d70bef78c65bef64c06bea87428be5d0cb9bde1e8cfbda544debd873dabbd5b16f3bd3735febd1aea64bc0bdbd0bc0bcbc4bbef2c5ebb5c6493ba59e45fba17d8cbba105bd8ba0790c5b9d2448fb9c3e817b9b89aecb9772596b8ffb79db895125eb8792326b8666595b831b522b82716d1b8027378b7d119c9b7709a6db763364bb74bd6f6b70744beb6f88e34b6e196c2b6122b7f
  | 6, 0, 11 => 0xd8551c40d837c1e2d73aaca1d7180c44d673c6abd60156fcd5924978d56b2c39d4d02d03d4b363d3d47ff6bdd42fbfb5d3eede20d33cc9bed30adb41d2b4d857d29e0238d26f2bc1d24cc586d1cf628bd162ea63d149963cd11c3fa7d10b0bffd0fecf6cd0fd2510d0bff503d0bd7ec9d0a0e0f8d084c986d06c4766d0464edacff977dccee218cdce653eface4c99fdce38e038ce0659f7cdf34405cdceb469cd6af25bcd59df08cd53cbb0cd53036acd2c0d23cc77f930cc6a3191cc37bbb6cbb861f3cb8706b9cb1a1331caa73b4dca3eaf65ca16e3e7c9e15db3c9a89e4ec8b60352c866c880c84851cbc8352abdc7cee22bc78e51e0c7639936c74113f9
  | 6, 0, 12 => 0xe762b82ae729b136e6d7451fe67ee059e6639021e62a4a2ee613f65be5d9923be5b08406e570b31ae56a6fb2e50e3997e4e066e8e4dc10bbe46fc235e42ea66be3791485e31d6570e28c1fede1ca78c5e10f33c0e0d52865e07c48eee02a082ce015b4d8dfdca948df94efe0decea7cfdebbe616deb602b3de21a626ddd5c131ddc2beaaddab2620dd5a46bcdd044feedcfcb0e5dbf4d6aedbe970d5dbd00dc5dbac9285dba96ef3dba0f4eedb7a2b33db7a0e66db561819db4df178db141725dad2be98dac43f23daa9633bdaa869eada6baee6da50d68eda4d165cd9f9a43ed9d0c8fed99fd731d958ac0cd9584b8ad94da744d914e32dd90747efd89c70d2
  | 6, 0, 13 => 0xf6fc5bb2f6e62022f6ba2d40f69aeb64f67eb512f63cd81cf5dbd449f599f5c8f54f50eaf477d1bdf462df6ff461eac9f4258ab1f4054ea0f3c506f8f30a1038f2d56c51f2b53040f284b1cbf23a3405f20c53f3f1de7fa4f1cb2c51f1c63f9ff1b200f6f1656802f137e0a8f0e9a8fcf0bc3593f076213fefe7c248efd4e472efb90649ef917ca6ef72f1f5ef6d0546eee492feeed82165ee88ecd0ee84c612ee43f7cfee0ea7faed8196c8ed13b0b0ecf3d96fece4580decd66cebec44bcf4ec057192ebf0aa25ebef1a34ebd1cef3eaf49e94ea494175e9f88db4e9f16f4ae9e63573e9677a08e88504f3e830eb4be7dd40f7e7bf4c18e7a97eb3e78e4c13
  | 6, 0, 14 => 0xffe4568cffc18f18ffbd6100ff6d9c56ff478356ff255b0dfefecab7fec7e9d3fe5d8695fd636c1dfd5d7ab3fd5460fdfd4578e9fd42cb4bfd39c673fce445d4fcc24b46fc6b2a71fc104df8fbf55a89fbf464b7fbe29dc2fbb8e22bfb443c51fb266689faf22b3ffa977fa5fa8b46d5fa20ab34f94fa95cf93ed6ebf9388c78f8f8d045f84c7a12f7e1077bf7be7e2bf72095c7
  | 7, 0, 0 => 0x159ed14c1571c44715426d1414d4ecf6149be99f148b6bab134c83e313032b0512c6348612849cc21239cb3611dc34831195afc01170c33c114bbbaf10c4f63b0feec9080fa6e4b40f0d8cf40ee9b23e0eced3d70e3f4ebf0def98f30de7d4c70db118f30d9751450cc640a30ca6622c0c55a1d20b9d52b40b782da00b60cec00aee281a0a88de170a77eee80a2da2c60a280f400938bfb70924dff6089a2966088cc544086daaad0839709d0835906d07e99b1b0765e338075534640707f67106d89dc6068119860668978205ddf65c058bc7d305844011053a3f1a048168080455794c03b2f2440397e1ea031a8c7e030e769c01926a80007b3729001792f8
  | 7, 0, 1 => 0x2b0fd9752ad159752a77363d2a64ddf429a666a3297eab392941015828ec2bd42717ddd926fafb4926d3919026b57d23257f2d97253fd83024d2af1124223e0d23623a8f234eace92307604022885e6e227325352210f9e8212306d521186ee420d7ffa52081142a204b290320363154201fd78b1ffb06121f5945db1efed1b01e4ef9d61e1453a71daa25ef1d685feb1c3c9e351c35a8151bf0dd9d1b6500a91b4072e01b2f8f1e1b285a891acd2f2e1a4b68e01a1567031a0ce8e019adfe061982ce521979c91619684ef41961092119590fa418fb4a8018d7c3e618bcca80188d282f1829437a18038d0317f81b3617b99b361617554815d8f6f715ad960c
  | 7, 0, 2 => 0x4068a9a4403e7a514019381e400e21f73ff8eb0a3f83677f3f658d883f3b4b073eab25c13e8107db3e33491f3de05e713d715eb53d3cfc3b3d3019d53d1a391e3d04563e3cb570093be3c7d53bd7d0cc3b1afe433b11e2073af541603a75539a39b7995838e5c22f384e9f853803e8d037f81b7937b99b793779c7b837354ac836f1acde36631b8636556e0e36298bf2357f90823532c8c43446f4693427b02433a94602339ce0a3335483b4332797923234d5673219dfa231d06a7d31a5d7e7318b7f07316f4a2030c8d35f30b35e52307e0dfa2fe5750f2fd8516d2fc4e19e2faa7cd62e5a5e762e58183a2e2ac0502d572f2c2be064622bd2f2342b1c076b
  | 7, 0, 3 => 0x568fb8ff55bd581155a99cc454ca1bc8549a47a2548a3eb353fe91df53bdf37f532bba9b531856a7530c0cd752a7152e527094e9526dd51f51f3bbe051d43d4b51bce59251a2aa4b516aa5d5512c5a84510de5854f97d20d4f93fc054f43d3d64eb4768c4e98403a4e2ebb664d571bbc4c7d8cb44c4d0ad64c1bba384bda3df14ba11a814b3030bf4a3c2e5e4976090b49755b67492966944917796a48ec0ffe484977614825eaab47e8e0b447b63ad9476223924722bb61464ac85844501412442d3b3a43b57de343735904430477d442fbcc0042f3c17342db8fef4267e47f41bae33141b5a626418e98b14179796f40e2954240cd153640bfe029409c80ee
  | 7, 0, 4 => 0x67fed2be6762d99a672fc7f266c8604566acaed8668cf3f56668715e664e73f56502aa046491b3d963c0e720637e05466330697561ebe6d461d0136461bc0f6f619edac9619bc8006193cd636161d37860e60ea060d9ab4460539f5f6044f84b5fe8a6055f95f0405f6c1f2e5f4f91e75f2a00265f06cca65ec9f3265ebc7f4f5e92c0f65e18b57f5d882a715d2745af5d12f13c5cf5baf95cc8971f5c3f745b5c380c115bc567d55ba17de15b34dcc75b2cd3305ae838975a5402755a4e6eef5a4a855e59c47af759b63c3c59ae3aa65985aa7f595f1f66591ac6805904c00a58add791586bd7af5845db8057fcea6e57d37558578f177e56eaf36756accc0e
  | 7, 0, 5 => 0x7cff06107c2c772a7c2c571f7baee7b07ba213697b6842907b4858117b1bd09b7a51f50979a3bfa7794ec5bf79128cca789a71277894e1717859ac8d773e3d8877098e2d761df808761222ad76065ee374b5b220745bd03f742c676a73f45294739b89737369a06c73087ec57302aed672db3a4971dda18f71b86065719558b27156d8b27149668470b5311b70a33623702ea51c6fefd9996fdb52446f7888cf6f46437c6eb775a86e899eb26e4c9b066cff402c6ca2d4786bfddca06bab61d46b19ed566aa349b16a9eb41e6a5b43746a05d06d6983159c6958142a6944cf62693aae246921aa2f68e32a2f6865f1eb68590fa1684ac5a4683f0b216832f73c
  | 7, 0, 6 => 0x942aeadc92c8eb3d9273ec79924bc95391c8670991c57fcf91c438519064da009048a3ae8fc5f3f48f01b6948e59a8ce8d9da7bc8d8c9ed28d63cb4c8d5157cb8d2898e48cd651368c1ed0598c12ee518bd321ec8bc13ca88b2d22e48ac333fe8a83038c8a33a36a8a28d3e989c6886289c46d9f8958146d88585e5a882a955387a427fe87911c7187184b0a86eb5273869964ae8654099e85d267ca85cbc71e85c82caa8578d0348550da5484cd6b2c84c4fd60842f83a3842d705e83f77c2b8336c6b98207fe2281ca9fa981ba07ff81626d49815a3c2580883757807a81498061c0567f8c196c7f7751ff7f544f497f3818f77f1655277e80be257e34e9ad
  | 7, 0, 7 => 0xad935e93aceef6ceacc3bfb5ac5e6bc0ac41e62aabf6c03fabeef3b2ab741457aafa6001a9eadaa6a9c8b989a941262fa8c58a3fa85d1ffba7c6d797a78b3a2da7796fcda7154f19a6d32bbda645102da5747d0ea4990c90a3b73331a3792befa36ce5daa366e33ba348ee30a2dabd3da29434cea26714d1a245bee6a21cc77aa1c8d1cba163e587a1199830a01638c99feb51a29fc4e33f9f8a5a869ee3e7e79ed593b69ebd07fc9e7b345a9d4e78af9d1ad7d69c7e81bf9b24f63099126fad98f6395b9865eccd9859bc88984c4a5a983d3ca3982c304997dc9a88975b6344971115ed9684a3d695b2a21c9558ffca9534857694f9c9c294af24c99431562c
  | 7, 0, 8 => 0xc48e00efc45b684bc448354ec43a062cc3f73275c320a3f8c2f551a6c2b91aacc27ce5f4c271cac2c1fbaf7dc1dec014c077ea05bf369f4dbefe7484bea2af45be7d55bbbe2ef7e5be080f2fbdc1fadbbd941035bd339be4bc0142e2bbef2c5ebbd09faebb8f6071bb2dceb2bb13f2c0ba81a323ba4f3fddba3fb30bba0790c5b9957328b967f1bab85956ebb8304256b74bd6f6b6d0a7bbb6aae7c9b58ec1e8b573ba22b4b7aaf2b431566fb3cee903b2e094c2b2b6b28eb2798281b2654009b1e70b83b1e4e7a3b1a15470b16c6e56b0c96c38b070ee9bb0538f1fb03814c7b020da3fafbc4fefafacd183af46da40aef2a5daae981e7faddc663badad4802
  | 7, 0, 9 => 0xdc47b67cdc062b0adbba04b3dbac9285db954bb3db121997dab6d569daa9633bd9c2c725d92ee156d8eb303cd8e194b1d7eeb12dd73edb59d6c73991d67a694dd5ee8c59d5db4e50d59b0255d591519cd55c8255d54d94abd4ccd1e2d43e3f49d43789b6d3d6b623d3d01d1ed3b21d1fd38d31d3d261febfd229001cd219bd76d201be56d15ecf75d0b19ff6d0ae5326d0a0e0f8d00517f3cfd54b9fcfae70accf61f4a6cf5e78a6ce9bb1a8ce745567ce5e0b22cdedf3f8cd256ab8ccb975f2cc70dd00cbffdbb9cbd5475fca91fc65ca7854b8c9b62808c831db49c7564d32c72feddcc6ffb481c6c7c715c69b82f8c5d8778cc5a5ee69c54b6498c4cac399
  | 7, 0, 10 => 0xf360247ef3268519f2f21f0df28d7480f2713e2ef2656b1ef2432729f23d248af2136010f1d4e010f15319c0f0e7ab33f062235df02828c3efbf62e3efaac68cef6d0546ef0a4796ee5aa82cedce93a8ed90b976ed5778e2ed4c9240ed0d8686ec49a00debcda76febbd6826eafa164beaba38dcea4afd01e9e63573e9677a08e952a48ce91e02d6e81d6951e80aa91ee7bf4c18e706c8f1e5c753b1e577b38de55ae525e53eaed3e5398c8de5295225e387ed35e3856618e34ef69fe323eadae2b19c7ce1cb75eae12f0a46e1013db3e0b1b699e06daabae02a082cdff83d85def3c450deee17d0deb602b3de88e3fdddc2beaadd944a3cdd0a2313dcfcb0e5
  | 7, 0, 11 => 0xfff81773ffeeaf81ffde353dff6b32e3ff1c5db3fec52179fe8e16ddfe2d0e2afdcfcb3bfd91d2b5fd8e0384fd8ae793fd1c707ffd03fca2fcde3226fc0d05e3fbe896c5fbe29dc2fbca3736fba86b06fb09d110fad300f4fa92b02bf9ef1938f8cb8bc1f8452dfaf6d00794f69aeb64f579d2c3f532c43ff52b19c4f4b99ff9f4b5a249f4a2953df429b463f3ec23faf39d2a51f3826550f36f4ddf
  | 8, 0, 0 => 0xf9ef1938f36f4ddff28d7480f2432729e55ae525dcfcb0e5dbac9285daa9633bd67a694dd5ee8c59d0a0e0f8cf5e78a6cbd5475fca7854b8c72feddcc1dec014ba81a323b85956ebafbc4fefaceef6ceac5e6bc0a6d32bbda29434ce99126fad984c4a5a9064da008e59a8ce7f544f497e80be25714966846921aa2f68e32a2f5a4e6eef595f1f664eb4768c445014123e8107db3be3c7d52be064622bd2f23422885e6e20d7ffa51571c447
  | 9, 0, 0 => 0x2bd2f234
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfc0000fcfc00000000000000000000f0f00000f0f000000000000000000000cccc0000cccc00000000000000000000aaaa0000aaaa000000000000000000007777000077770000000000000000000055ff000055ff000000000000000000005555ffffffff0000000000000000000055550000555500000000000000000000333300003333000000000000000000000f0fffffffff000000000000000000000f0f00000f0f0000000000000000000000ffffffffff0000000000000000000000ff000000ff000000000000000000000000ffffffff000000000000000000000000ffffff00000000000000000000000000fffff0f0000000000000000000000000ffffaaaa000000000000000000000000ffff0000000000000000000000000000fff0fff0000000000000000000000000ffaaffaa000000000000000000000000ff00ff00000000000000000000000000fcfcfcfc000000000000000000000000f0f0f0f0000000000000000000000000cccccccc000000000000000000000000aaaaaaaa00000000000000000000000077777777000000000000000000000000555555550000000000000000000000003f3f3f3f000000000000000000000000333333330000000000000000000000000f0f0f0f00000000000000000000000000ff00ff0000000000000000000000000000ffff
  | 0, 1 => 0xff00ff00f000f0000000000000000000ff00ff00cc00cc000000000000000000ff00ff00000000000000000000000000ff00f000ff00f0000000000000000000ff00aa00ff00aa000000000000000000ff000000ff0000000000000000000000fc00fc00fc00fc000000000000000000f000f000f000f0000000000000000000cc00cc00cc00cc000000000000000000aa00aa00aa00aa0000000000000000007700770077007700000000000000000055ffff0055ffff0000000000000000005500ff005500ff000000000000000000550055ffffffff00000000000000000055005500550055000000000000000000330033003300330000000000000000000fffff000fffff0000000000000000000f000fffffffff0000000000000000000f000f000f000f00000000000000000000ffffffffffff00000000000000000000ffffffff000000000000000000000000ffff3333ffff00000000000000000000ffff0f0fffff00000000000000000000ffff00ffffff00000000000000000000ffff0000ffff00000000000000000000ffff0000ff0000000000000000000000ffff0000f0f000000000000000000000ffff0000cccc00000000000000000000ffff0000000000000000000000000000fff00000fff000000000000000000000ffaa0000ffaa00000000000000000000ff000000ff00
  | 0, 2 => 0xf0f0f0f0fff0fff00000000000000000f0f0f0f0f0fffff00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f000000000000000000000f0f0f0f0f000f0000000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f0000000000000000000f0f0a0a0f0f0a0a00000000000000000f0f00000f0f000000000000000000000f0a0f0a0f0a0f0a00000000000000000f000f000f000f0000000000000000000c0c0c0c0c0c0c0c00000000000000000a0a0a0a0a0a0a0a0000000000000000070707070707070700000000000000000505050505050505000000000000000003ff03ff03ff03ff00000000000000000303ffff0303ffff000000000000000003030303ffffffff0000000000000000030303030f0f0f0f00000000000000000303030303030303000000000000000000ffffff00ffffff000000000000000000ffff0000ffff00000000000000000000ff55ff00ff55ff000000000000000000ff0fff00ff0fff000000000000000000ff00ffffffffff000000000000000000ff00ffff00ff00000000000000000000ff00ff33ff33ff000000000000000000ff00ff0fff0fff000000000000000000ff00ff00ffffff000000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff0000
  | 0, 3 => 0x444444444444444400000000000000003f3f3f3f3f3f3f3f00000000000000003f3f3f3f0000000000000000000000003c3c3c3c3c3c3c3c000000000000000033ff33ff33ff33ff000000000000000033cc33cc33cc33cc0000000000000000337733773377337700000000000000003333ffff3333ffff00000000000000003333cccc3333cccc00000000000000003333777733337777000000000000000033333333ffffffff000000000000000033333333cccccccc000000000000000033333333333333330000000000000000333333330000000000000000000000003333222233332222000000000000000033330000333300000000000000000000332233223322332200000000000000003300330033003300000000000000000030303030f0f0f0f000000000000000003030303030303030000000000000000022222222222222220000000000000000111111111111111100000000000000000fff0fff0fff0fff00000000000000000ff00ff00ff00ff000000000000000000f5f0f5f0f5f0f5f00000000000000000f0fffff0f0fffff00000000000000000f0ff0f00f0ff0f000000000000000000f0f5f5f0f0f5f5f00000000000000000f0f0fff0f0f0fff00000000000000000f0f0f0fffffffff00000000000000000f0f0f0ff0f0f0f000000000000000000f0f0f0f3f3f3f3f
  | 0, 4 => 0x8888ffff8888ffff000000000000000088888888ffffffff000000000000000088888888888888880000000000000000888888880000000000000000000000008888000088880000000000000000000088008800880088000000000000000000808080808080808000000000000000007777777777777777000000000000000077777777000000000000000000000000777700007777000000000000000000007700770077007700000000000000000070707070707070700000000000000000666666666666666600000000000000005f5f5f5f5f5f5f5f00000000000000005a5a5a5a5a5a5a5a00000000000000005757575757575757000000000000000055ff55ff55ff55ff000000000000000055ff000055ff0000000000000000000055aa55aa55aa55aa00000000000000005555ffff5555ffff00000000000000005555aaaa5555aaaa000000000000000055555555ffffffff000000000000000055555555aaaaaaaa000000000000000055555555777777770000000000000000555555555555555500000000000000005555555544444444000000000000000055555555000000000000000000000000555500005555000000000000000000005500ff005500ff00000000000000000055005500550055000000000000000000545454545454545400000000000000005050505050505050
  | 0, 5 => 0xaaaaaaaaaa00aa000000000000000000aaaaaaaaa8a8a8a80000000000000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaa888888880000000000000000aaaaaaaa555555550000000000000000aaaaaaaa000000000000000000000000aaaaaa88aaaaaa880000000000000000aaaaaa00aaaaaa000000000000000000aaaaa8a8aaaaa8a80000000000000000aaaaa0a0aaaaa0a00000000000000000aaaa8888aaaa88880000000000000000aaaa5555aaaa55550000000000000000aaaa0000aaaa00000000000000000000aaaa0000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000aaa0aaa0aaa0aaa00000000000000000aa88aa88aa88aa880000000000000000aa55aa55aa55aa550000000000000000aa00ffffaa00ffff0000000000000000aa00aa00aa00aa000000000000000000aa00aa00000000000000000000000000aa000000aa0000000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a8a8888888880000000000000000a5a5a5a5a5a5a5a50000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0000000000000000000000000a0a00000a0a000000000000000000000a000a000a000a0000000000000000000999999999999999900000000000000008f8f8f8f8f8f8f8f000000000000000088ff88ff88ff88ff
  | 0, 6 => 0xccccc0c0ccccc0c00000000000000000cccc8888cccc88880000000000000000cccc3333cccc33330000000000000000cccc0000cccc00000000000000000000cccc0000000000000000000000000000ccc8ccc8ccc8ccc80000000000000000ccc0ccc0ccc0ccc00000000000000000cc88cc88cc88cc880000000000000000cc888888cc8888880000000000000000cc33cc33cc33cc330000000000000000cc00cc00cc00cc000000000000000000cc00cc00000000000000000000000000cc000000cc0000000000000000000000c8c8c8c8c8c8c8c80000000000000000c3c3c3c3c3c3c3c30000000000000000c0c0c0c0ffffffff0000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0000000000000000000000000c0c00000c0c000000000000000000000c000c000c000c0000000000000000000bbbbbbbbbbbbbbbb0000000000000000afafafafafafafaf0000000000000000abababababababab0000000000000000aaffaaffaaffaaff0000000000000000aaff00ffaaff00ff0000000000000000aaaaffffaaaaffff0000000000000000aaaaaaaaffffffff0000000000000000aaaaaaaabbbbbbbb0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa88880000000000000000aaaaaaaaaaaa00000000000000000000aaaaaaaaaa88aa88
  | 0, 7 => 0xeeeeeeeeaaaaaaaa0000000000000000eeeeeeee000000000000000000000000eeeecccceeeecccc0000000000000000eeeeaaaaeeeeaaaa0000000000000000eeee0000eeee00000000000000000000eecceecceecceecc0000000000000000eeaaeeaaeeaaeeaa0000000000000000ee00ee00ee00ee000000000000000000ecececececececec0000000000000000eaeaeaeaeaeaeaea0000000000000000e0e0e0e0e0e0e0e00000000000000000dddddddddddddddd0000000000000000cfcfcfcfcfcfcfcf0000000000000000cfcfcfcf0f0f0f0f0000000000000000ccffccffccffccff0000000000000000ccddccddccddccdd0000000000000000ccccffffccccffff0000000000000000ccccddddccccdddd0000000000000000ccccccccffffffff0000000000000000cccccccccccccccc0000000000000000cccccccccccc88880000000000000000cccccccccccc00000000000000000000cccccccccc88cc880000000000000000cccccccccc00cc000000000000000000ccccccccc8c8c8c80000000000000000ccccccccc0c0c0c00000000000000000cccccccc888888880000000000000000cccccccc333333330000000000000000cccccccc000000000000000000000000cccccc88cccccc880000000000000000cccccc00cccccc000000000000000000ccccc8c8ccccc8c8
  | 0, 8 => 0xf0f0f0f0c000c0000000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0505050500000000000000000f0f0f0f00f0f0f0f0000000000000000f0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c00000000000000000f0f0f0a0f0f0f0a00000000000000000f0f0f000f0f0f0000000000000000000f0f0f000f0f000000000000000000000f0f0f000f000f0000000000000000000f0f0e0e0f0f0e0e00000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a00000000000000000f0f0a0a0f0f000000000000000000000f0f0a000f0f0a0000000000000000000f0f03030f0f030300000000000000000f0f00f0ff0f00f0f0000000000000000f0f00000f0f000000000000000000000f0f00000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000f0c0f0c0f0c0f0c00000000000000000f0a0f0a0f0a0f0a00000000000000000f0a0f0a0f000f0000000000000000000f0a0f000f0a0f0000000000000000000f0a0a0a0f0a0a0a00000000000000000f030f030f030f0300000000000000000f00ff00ff00ff00f0000000000000000f000f000f000f0000000000000000000f000f000000000000000000000000000f0000000f00000000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccc
  | 0, 9 => 0xf8f8f8f8f0f0f0f00000000000000000f8f8f0f0f8f8f0f00000000000000000f8f0f8f0f8f0f8f00000000000000000f5f5f5f5f5f5f5f50000000000000000f5f5f5f5000000000000000000000000f5f50000f5f500000000000000000000f500f500f500f5000000000000000000f3f3f3f3f3f3f3f30000000000000000f0fff0fff0fff0ff0000000000000000f0fcf0fcf0fcf0fc0000000000000000f0f5f0f5f0f5f0f50000000000000000f0f0fffff0f0ffff0000000000000000f0f0fcfcf0f0fcfc0000000000000000f0f0f5f5f0f0f5f50000000000000000f0f0f0fff0f0f0ff0000000000000000f0f0f0f0ffffffff0000000000000000f0f0f0f0fafafafa0000000000000000f0f0f0f0f3f3f3f30000000000000000f0f0f0f0f0fff0ff0000000000000000f0f0f0f0f0f0ffff0000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0000000000000000000f0f0f0f0f0f0c0c00000000000000000f0f0f0f0f0f0a0a00000000000000000f0f0f0f0f0f000000000000000000000f0f0f0f0f0c0f0c00000000000000000f0f0f0f0f0a0f0a00000000000000000f0f0f0f0f000f0000000000000000000f0f0f0f0f00000000000000000000000f0f0f0f0e0e0e0e00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0c0c00000
  | 0, 10 => 0xfcfcfcfcc0c0c0c00000000000000000fcfcfcfc000000000000000000000000fcfcf0f0fcfcf0f00000000000000000fcfcf0f0f0f0f0f00000000000000000fcfcf0f0000000000000000000000000fcfcccccfcfccccc0000000000000000fcfccccccccccccc0000000000000000fcfc0000fcfc00000000000000000000fcfc0000f0f000000000000000000000fcfc0000cccc00000000000000000000fcf0fcf0fcf0fcf00000000000000000fcf0fcf0f0f0f0f00000000000000000fcf0fcf0000000000000000000000000fcf00000fcf000000000000000000000fcccfcccfcccfccc0000000000000000fcccfccccccccccc0000000000000000fc00fc00fc00fc000000000000000000fc00fc00f000f0000000000000000000fc00fc00cc00cc000000000000000000fc00f000fc00f0000000000000000000fafafafafafafafa0000000000000000fafafafaf0f0f0f00000000000000000fafafafaaaaaaaaa0000000000000000fafafafa000000000000000000000000fafaf0f0fafaf0f00000000000000000fafaaaaafafaaaaa0000000000000000fafa0000fafa00000000000000000000faf0faf0faf0faf00000000000000000faaafaaafaaafaaa0000000000000000faaaaaaafaaaaaaa0000000000000000fa00fa00fa00fa000000000000000000f8f8f8f8f8f8f8f8
  | 0, 11 => 0xff00ff00f000f0000000000000000000ff00ff00f00000000000000000000000ff00ff00ee00ee000000000000000000ff00ff00cc00cc000000000000000000ff00ff00cc0000000000000000000000ff00ff00c000c0000000000000000000ff00ff00aa00aa000000000000000000ff00ff00550055000000000000000000ff00ff0000ff00ff0000000000000000ff00ff00000000000000000000000000ff00fc00ff00fc000000000000000000ff00fa00ff00fa000000000000000000ff00f000ff00f0000000000000000000ff00f000ff0000000000000000000000ff00f000f000f0000000000000000000ff00ee00ff00ee000000000000000000ff00cc00ff00cc000000000000000000ff00aa00ff00aa000000000000000000ff00aa00ff0000000000000000000000ff00a000ff00a0000000000000000000ff003300ff0033000000000000000000ff0000ffff0000ff0000000000000000ff000000ff0000000000000000000000ff000000000000000000000000000000fefefefefefefefe0000000000000000fefefefe000000000000000000000000fefe0000fefe00000000000000000000fe00fe00fe00fe000000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf8f8f8f80000000000000000fcfcfcfcf0f0f0f00000000000000000fcfcfcfccccccccc
  | 0, 12 => 0xffaa0000ff0000000000000000000000ffa0ffa0ffa0ffa00000000000000000ffa0ffa0000000000000000000000000ffa0ff00ffa0ff000000000000000000ffa00000ffa000000000000000000000ff88ff88ff88ff880000000000000000ff88ff88ff00ff000000000000000000ff88ff00ff88ff000000000000000000ff80ff80ff80ff800000000000000000ff55ff55ff55ff550000000000000000ff33ff33ff33ff330000000000000000ff33ff33000000000000000000000000ff330000ff3300000000000000000000ff0fff0fff0fff0f0000000000000000ff0aff0aff0aff0a0000000000000000ff03ff03ff03ff030000000000000000ff00ffffff00ffff0000000000000000ff00ffccff00ffcc0000000000000000ff00ff55ff00ff550000000000000000ff00ff0fff00ff0f0000000000000000ff00ff00ffffffff0000000000000000ff00ff00ffaaffaa0000000000000000ff00ff00ff33ff330000000000000000ff00ff00ff0fff0f0000000000000000ff00ff00ff00ffff0000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff00f0000000000000000000ff00ff00ff00cc000000000000000000ff00ff00ff00aa000000000000000000ff00ff00ff0000000000000000000000ff00ff00fc00fc000000000000000000ff00ff00fa00fa00
  | 0, 13 => 0xfff0fff0000000000000000000000000fff0ff00fff0ff000000000000000000fff0ff00000000000000000000000000fff0f0f0fff0f0f00000000000000000fff0f0f0000000000000000000000000fff00000fff000000000000000000000fff00000ff0000000000000000000000fff00000f0f000000000000000000000ffeeffeeffeeffee0000000000000000ffeeffee000000000000000000000000ffee0000ffee00000000000000000000ffccffccffccffcc0000000000000000ffccffccff00ff000000000000000000ffccffcccccccccc0000000000000000ffccffcc000000000000000000000000ffccff00ffccff000000000000000000ffccccccffcccccc0000000000000000ffcc0000ffcc00000000000000000000ffc0ffc0ffc0ffc00000000000000000ffaaffaaffaaffaa0000000000000000ffaaffaaff00ff000000000000000000ffaaffaaaaaaaaaa0000000000000000ffaaffaa000000000000000000000000ffaaff88ffaaff880000000000000000ffaaff00ffaaff000000000000000000ffaaff00ff00ff000000000000000000ffaaff00000000000000000000000000ffaaaaaaffaaaaaa0000000000000000ffaaaaaaaaaaaaaa0000000000000000ffaaaaaa000000000000000000000000ffaaaa00ffaaaa000000000000000000ffaa0000ffaa0000
  | 0, 14 => 0xffff000fffff000f0000000000000000ffff0000ffffffff0000000000000000ffff0000ffffaaaa0000000000000000ffff0000ffff33330000000000000000ffff0000ffff0f0f0000000000000000ffff0000ffff00ff0000000000000000ffff0000ffff00000000000000000000ffff0000fff000000000000000000000ffff0000ffcc00000000000000000000ffff0000ffaa00000000000000000000ffff0000ff0000000000000000000000ffff0000fcfc00000000000000000000ffff0000fafa00000000000000000000ffff0000f0f000000000000000000000ffff0000f00000000000000000000000ffff0000eeee00000000000000000000ffff0000cccc00000000000000000000ffff0000cc0000000000000000000000ffff0000c0c000000000000000000000ffff0000aaaa00000000000000000000ffff0000555500000000000000000000ffff00000000ffff0000000000000000ffff0000000000000000000000000000fffcfffcfffcfffc0000000000000000fffcfffc000000000000000000000000fffc0000fffc00000000000000000000fffafffafffafffa0000000000000000fffafffa000000000000000000000000fffa0000fffa00000000000000000000fff0fff0fff0fff00000000000000000fff0fff0ff00ff000000000000000000fff0fff0f0f0f0f0
  | 0, 15 => 0xffffeeeeffffeeee0000000000000000ffffeeee000000000000000000000000ffffccccffffcccc0000000000000000ffffccccffff00000000000000000000ffffcccccccccccc0000000000000000ffffcccc000000000000000000000000ffffcc00ffffcc000000000000000000ffffc0c0ffffc0c00000000000000000ffffaaaaffffaaaa0000000000000000ffffaaaaffff00000000000000000000ffffaaaaaaaaaaaa0000000000000000ffffaaaa000000000000000000000000ffffaa88ffffaa880000000000000000ffffaa00ffffaa000000000000000000ffffaa00ffff00000000000000000000ffffaa00000000000000000000000000ffffa0a0ffffa0a00000000000000000ffffa0a0000000000000000000000000ffffa000ffffa0000000000000000000ffff8888ffff88880000000000000000ffff8888ffff00000000000000000000ffff8800ffff88000000000000000000ffff8080ffff80800000000000000000ffff5555ffff55550000000000000000ffff3333ffff33330000000000000000ffff3333000000000000000000000000ffff0f0fffff0f0f0000000000000000ffff0a0affff0a0a0000000000000000ffff0303ffff03030000000000000000ffff00ffffff00ff0000000000000000ffff00ccffff00cc0000000000000000ffff0055ffff0055
  | 1, 0 => 0xffffffff0a0a0a0a0000000000000000ffffffff030303030000000000000000ffffffff00ff00ff0000000000000000ffffffff00cc00cc0000000000000000ffffffff005500550000000000000000ffffffff000f000f0000000000000000ffffffff0000ffff0000000000000000ffffffff0000cccc0000000000000000ffffffff000055550000000000000000ffffffff00000f0f0000000000000000ffffffff000000ff0000000000000000ffffffff000000000000000000000000fffffff0fffffff00000000000000000fffffff0000000000000000000000000ffffffccffffffcc0000000000000000ffffffcc000000000000000000000000ffffffaaffffffaa0000000000000000ffffffaa000000000000000000000000ffffff00ffffff000000000000000000ffffff00ffff00000000000000000000ffffff00ff00ff000000000000000000ffffff00000000000000000000000000fffffcfcfffffcfc0000000000000000fffffcfc000000000000000000000000fffffafafffffafa0000000000000000fffffafa000000000000000000000000fffff0f0fffff0f00000000000000000fffff0f0ffff00000000000000000000fffff0f0f0f0f0f00000000000000000fffff0f0000000000000000000000000fffff000fffff0000000000000000000fffff00000000000
  | 1, 1 => 0xffffffffffffcccc0000000000000000ffffffffffffaaaa0000000000000000ffffffffffff00000000000000000000fffffffffff0fff00000000000000000ffffffffffccffcc0000000000000000ffffffffffaaffaa0000000000000000ffffffffff00ff000000000000000000ffffffffff0000000000000000000000fffffffffcfcfcfc0000000000000000fffffffffafafafa0000000000000000fffffffff0f0f0f00000000000000000fffffffff0f000000000000000000000fffffffff000f0000000000000000000ffffffffeeeeeeee0000000000000000ffffffffcccccccc0000000000000000ffffffffcccc00000000000000000000ffffffffcc00cc000000000000000000ffffffffc8c8c8c80000000000000000ffffffffc0c0c0c00000000000000000ffffffffc0c000000000000000000000ffffffffc000c0000000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaaaa00000000000000000000ffffffffaa00aa000000000000000000ffffffffa0a0a0a00000000000000000ffffffff888888880000000000000000ffffffff888800000000000000000000ffffffff880088000000000000000000ffffffff808080800000000000000000ffffffff555555550000000000000000ffffffff333333330000000000000000ffffffff0f0f0f0f
  | 1, 2 => 0xffffffffffffff000000000000000000fffffffffffff0f0
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x57bc0007fc0014ac0001cc000459c0005fc0015ef0001ff000122000020000002700000f00000015f7dfc000000000000000122000020000014357df7f000050c0000cc00002757df7f000009c00003c00000057df7f00000015f7dc000000057df4c00000015f7dfc00000057de0000000015f4df000000057df7f00000015e0dc000000057df7f0000001534d3000000057df7f00000010d75fc0000001482000000000520800000000030c330000000000000000000030c33000000001703c00000000017f
  | 0, 1 => 0x5700dc01c03015c037007c0f05700dc00800015c034007c0c05700dc01f03c15c010007c0005700dc01f03c14803400700c045009c01703c15c037007c0f01200400080000015ef0001ff000009c00003c00000057df7f000000000000004801000200000557bc0037fc01400357df7f005000c00300c0015ef57dfff00057bd5f7a000015ef0001ff00057bc0c37fc0015ef005dff00057bc0007fc0015ef0001f000057bc0007300015ef0001ff00057bc0002000015ec0001fc00057bc0007fc0015c80001f0
  | 0, 2 => 0x50d0d0c2d70fd4343430b0d7f50d0d0c2c30cd4343430b0c0050d0d0c2c00c14343430b0c3350d0d0c2000014343400b0c3050d0d0c2c30cd4342000b0c0050d0d0c2c30cd4203400b003050d0d0c2c30cd014143030c33108080020000042020008000005700dc01f03c0015ef0001ff00000015f7dfc000000030c33000000000000015d5ff007dff057576001f7c015c037007c0f05705dc01f0fc15c03757ff7f05700dd5e8dc015c037007c0f05700dc0df0fc15c037007d7f05700dc01f03c15c037007c00
  | 0, 3 => 0x1888800720803cfcfdbab2cb3f3f3f6ea08203cfcfdbab2cb3a7732fe81f23e994cafa05c8fa3232628082028c9dffa021ffa3265de8085fe8c8c98a02080a323263dffffe8c8c98f7ffffa3232628082028c8c98a02080a3232628082028c8810a02000a323262808202880c88a00080a323263d3cf328c8c98a02080812126200820088080020000055f0ddc2df0fd5683740b703c50d0d0c2c30cd4357ef0b0dff50d5ab02c37314343430b0c3350d0d9c2c30fd4343435fdf7f50d0d0d734d314343430b0c33
  | 0, 4 => 0x44557bd0d77fd11516757df7f445459d0d75fd11516700000044500010d70010011404301700404091014532eeae98bca280bbaba62a08202eeaa10bca200ba8ba22f20a02acac98b4a28099a9a62728a01eb6b433f8e336a5a50cde38ccea2a003c82003ffa8dcf3f83cffea103cfe003ffa8dcf3f83cea3fef3c83ff3a8ffbcf20ffcea2a007fdf7f3a8a801ad75fcea2a003c82003a8a800f20800ea2a003c82003a8a800a00000ea2a003c82003a8ff20f20fc0ea2a003c82003a8a800f20800a82800348200
  | 0, 5 => 0xc5757ff0c87c315d5ffc37dffc5757ff01c73315d5ffc37dffc5757fe528a0315d5ff802080c5757ff0df7ff15d5d8c37df0c5757ff0df7ff15d4bcc37dccc5745df0df5ff15c010c37c00c5700430df00315c010802000c5757ff0df7ff1495fcc371fcc4557bf0d77ff0015c8c301f0c0057bf0c07ff0015c8c301f0c005722000203000000c30000c5757ff0df7ff15d5ffc37dff95a5af321c7321494bcc071cc85252f2008202148010c070008005223000701995967635d7f54d4d9d2d75fd15d177437d7f
  | 0, 6 => 0x5cdc8917f7d317373675fdf7f5cd9a217f7a017362005fde005cd88002000017373675fdf7f5c8cd917f4df17373675fdf7f5cdcd9d7f7dfd66b3505fa370588cd017e0dc162334008000058888017e080131716757df7f0c0c091534d3030302457df7f0c0c091534d303030240000000c08001534800203000548340e7777ff8df7ff57d7ffcb7dffc5757ff0df7ff15d5ffc37dffc5700df0df03f15d5ffc37dffc5757ff5fffff15d5ffc37dffc5757ff0df7ff15d5ffc37dffc5757ff0df20315d5ffc37dff
  | 0, 7 => 0xddfdfff2df7ff77f7ff882080ddfcddf7ffdff77f7ffdfffffddf88437ff8037377efdfdfffddfdfff7fffff6237c8df83f0ddfdfff7fffff35f5ffd7ffff8d2d2f353cf31fb7b677fdf7f5cdcd9d7f7dfd7373670b0c335dfcddd7ffdfd7373675fdf7f5cddfbd7f7ffd7373675fdf7f5cdcd9d7f7dfd7373675fdf7f5cdcd9d7f7dfd7373675fde005cdcd9d7f7dfd7373675f83705cdcd9d7f7dfd7373675cd34c5cdcd9d2d75fd7373670800005cdcd9c2000017373675fdf7f5cdcd017f7dc17373675fdf7f
  | 0, 8 => 0xaf2f2f3d28f02bcbcbce071ccaf2f2f2d28a02bcbcbca32cb3af2f2f2808202bcbcbcf4f3ccaf2f2f3d3cf32bcbc98f4f3c0af2f263d3ca02bcbc98f4a3c0af2f2f3d3cf32bcb834f4f34caf2f2f3d3cf32bcbcbcf4f280af2f263d3cf02bcac98f4f280af2a54fd3c8cebca810f4f200af2a042808002bcbcbcf4f3ccae0f2b3d34f32bcbcbcf4f3ccaf2f2f3d28f02bcbc98f4f3c0af2f2f3d3cf32acbc98f4a3c0aa5f22fd23f0ea83c88f483c0aa0f222800202a82800f48200ddfdfff7fffff77f7ffdfffff
  | 0, 9 => 0xef7f7ffd3cf33bdfcbcf7ffccef2f7f3dfcff2febebcfcf3ccbfafaf2a08202feaa10fcf200ba8fa23f20f02bcbcbcf4f3ccaf7f2ffd3ff3ebdfcbff4ffcfaf2f2f3d3cf32bcbdfff4f3ffaf2f7ffd3cffebcbcbcf4f3ccaf2f2ffd3cf3ebcbcbcf7ffffaf2f2f3dffffebcbcbcf4f3ccaf2f2f3d3ff3ebcbcbcf4f3ffaf2f2f3d3cf32bcbcbcf4f3c0af2f2f3d3cf32bcbcbcf4f3ccaf2f2f3d3ca02bcbcbcf4f3ccaf2f2f3d3cf32bcbcbcf4a3c0af2f2f3d28a02bcbcbcf4f3ccaf2f2f3d3cf32bcbcbcf4f280
  | 0, 10 => 0xffffffff3cf33ffffffa82080ffffaf3ffff33fffebcfcf3ccffffaf2a08203fffb77ffff7ffffeddffffdffffea10fffe00fffa843f3c803ffea10fffe00ffafff3ffcff3febffcfcf3ccffafff2a08203feaa10fff200fedffbfff7ffffb7fefffdffffa8ff23fe0fc3ea3fc8fc83c0fa8ff23fe0fc3ea3e88ff83c0ef7f7ffdfffffbdfdfff4f3ccef7f7ff8df7ffbdfdffa02080ef7f2f3dfff33bdfdfff7ffffef7a043dff803bcbdfcf7f3fcef7f7ffdfffffbdfdfff7ffffea0f723de0fc3bdfdfff7ffff
  | 0, 11 => 0xfa8ff23f20f03ea3fc8fc8280fa8ff23fe0fc3ea3fc8ff83f0fa8ff23fe0a03ea3fc8fc83c0fa8ff23ac07c3ea3fc8bc8280fa8ff22a1723fea3fc8a80080fa8ff23fe0fc3ea3fc8ff83f0fa8fa23fe0f03ea3e88ff8280fa8fa23f20f03ea3fc8ff83f0fa8ed03fe0dc3ea3fc8ff83f0fa8ff23fe0a03ea3e88ff83c0fa8ba23fe0a03ea2a27ff820ffa8a803fe0803ea2a00a80000fffffffffffffffffffa82080fffa843fff803ea3fc8ff83f0fffffffffffffffffffffffffffffffff3cf33ffffffffffff
  | 0, 12 => 0xfffa843fe8803febffcfff3fcffafff2a08203febfd8fff3f0ffaa843ffc803fb7fefffdffffedffbffe0fc3fb7fc8ffdff0fe8ffb3ff4ff3ea3fc8ff83f0fbaff63fe8fc3eebfd8a82080fbaa843fe8803eb7fcbff8ff3fadff2ffe3fcfea3fc8ff83f0fa8ffbffe0fffea3fefff83fffa8ff23fe0fc3ea3fcbff83f3fa8ff23ff7fffea3fc8ffdffffa8ff23fe0fc3ea3fc8ff8ff3fa8ff23fe0fffea3fc8ff83f0fa8ff23fe0f03ea3fc8ff83f0fa8ff23fe0fc3ea3fc8ff8280fa8ff23fe0fc3ea3fc8ff83f0
  | 0, 13 => 0xffafff2a08203febfd8fff3f0ffaff62a08203febebcfff3ccffafaf2a08203feaa10fff200ffaa843fe8803feaa10fcf200fffffffffffffffffffa82080fffa843fff803fb7fefffdffffedffbffe0fc3fb7fefffdffffedffbea00203fb7fc8ffdff0feded9fff7dfffb6a00ffde00fe8ffb3ff4ff3ffffffffffffffffffffe8fc3ffffffeb7dffffffffea08203fffffffffffffffff63ffffc3ffffd8ffa3f0fffff62a08203fffffffffffffffffffadf7ffffffffa82080fffff63ffffc3ffea10fffe00
  | 0, 14 => 0xfffa84ffff80fffea10ffff7ffffa843fffdffffea10fffe00fffa843fff8cfffea10fffe0ffffa843fff803ffea10fff200fffa843fff803ffea10fffe00fffa843fe8803ffea10fffe00fffa843fff803ffea10fcf200fffa843f28803ffea10fffe00fffa843fff803ffea10ffa200fffa843f3c803ffea10eb7c00fffa842f28803ffea10a8217ffffa842a08003ffffffffffffffffffea08203ffea10fffe00fffffffffffffffffffa82080fffa843fff803febffcfff3fcffafff3fe8fc3febffcfcf3cc
  | 0, 15 => 0xfffffffffffffffffffa82080fffeddffffdfffffb77fffe00fffeddffffdfffffb77a82000fffed43fffdc3fffa34ffff4cffffffffffffffffffffffe80fffffffadf7ffffffffa82080fffffffffffffffffd8fffff0fffff63fffa03ffffd8a82080ffffaf3ffff33fffebca82080ffffa63ffff03fffb77ffff7ffffeddffff803fffb50ffff70fffe8d3fffd33ffea10fffe00fffba63fffa03ffee98a82080fffad4ffff8cfffeb53fffe33fffa843fff803ffea37fffe0ffffa8dffff83fffea10fffe00
  | 1, 0 => 0xffffffeacb2cfffffffa82080ffffffea1f23fffffffa87c8fffffffea08203ffffffa82c83ffffffea087ffffffffa821ffffffffea08203ffffffa820b3ffffffea0823fffffffa82080ffffff3fffff3fffffca82080fffffffffffffffffffa82080fffffffffffffffffffa82080fffff63ffffc3ffffd8fffe80fffff63fe8fc3ffffd8a82080fffffffffffffffffffa82080fffffffffffffffffffa82080ffffaf3ffff33fffebcfffe80ffffaf3f3cf33fffebca82080ffffa63ffff03fffe98a82080
  | 1, 1 => 0xfffffffffffffffffffffffffffffffffffa03fffffffff3fcfffffffffffffffffffffffffffffffffe8fc3ffffffffa280fffffffffffffffffffffffffffffffff3cf33fffffffcf280ffffffff28f03ffffffffffffffffffffffffffffffffffe80ffffffffe8fc3ffffffffffffffffffff3cf33fffffffcf280ffffffff28f03ffffffeb7dfffffffffadf203ffffffeb21f0fffffffa1c733ffffffeb7dfffffffffadf203ffffffeb21f0fffffffa1c733ffffffbca280ffffffea08203ffffffab2cb3
  | 1, 2 => 0xfffffffffffc3ffffffffffcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcf8000fb8003c3c0003cc000cc88000ca80000dd0000d5000fffc000ffc003f3f00032f000fc8bfffffc003f2200032a00033740003540003c3ffffff0000f0c0000cc00003fffffff00000fc00003c000000ffffff0000003ffffc0000000ffffcc0000003fff354000000fffc000000003ffcff0000000ff37f50000003fc0fc0000000fefbee0000003c3cf300000000ecb2a000000304d354000000ffffff0000000fb2ca8000000ff3cf70000003c4d3540000000f0c33000000003f03c0000000003ff
  | 0, 1 => 0xff00fc03c0303fc03f00c80a0ff00fc0000003fc03c00fc0c0ff007403f0143fc00000fc000fc00f803e0383c003c00f00c0cc008803202800c01d0034050ff00fc03f03c3f3fff00cbff0fc00fc03203c3f0022ffffff0fc00880320280cc01d00340500ffffc003ffc03c003ffffff00f000c00300c003fffffffff000fffffff000003ffff137ff000fffc3c3ffc003fff00ffff000fffc000ffc003fff0003f0000fffc000f30003fff00032a000fffc000000003ffc0003fc000ff74000fd4003fc00003f0
  | 0, 2 => 0xf0f0f0c3ff0ffc3c3c30f0ffff0f0f0c3c30cfc3c3c30f0c00f0f0f0c3c00c3c3c3c30e0822f0f0f0c000003c3c3c00f0c30f0f03043c3047c3c0000f0c00f030f043c10c7c003c00f003000c0c0838208b00c0c1010411f0f0f0c3c30ccc303020e0822fff03fc07f07fc0ffff0107fff030307ffffffc0c0c10f0c33f0303040410443fffff00ffff0ffff0003ffc03fff3f00ff2f0ff0ffc03f0fc3fc03fffffff0ff00fffc0fc03fc03ff1fcdf0ff00fc3ff0fc3fc03f00ffff0ff00fc03f03c3fc03f00fc00
  | 0, 3 => 0xcccc883b2cabcfcfdfff3cf7f3f3f7c0000000f0f1efe38e6fff33ffc7f37ff30ce2f1c8dafff33ffc7f37fccfffff137fff33cc8bc4dcabccfffff137fff333377ffffffccccdd0ecb2af333377c4d357ccccdd000000f330377c4d357ccc000f13400f033377c4d357c00cc0f100d00303073c3cf300c0c1cf030c4c03037704d354cc0c00300000fff0ffc3ff0fffc03fc0ff03cfff0f8c3f30efc3ffff0f0ffff0ff0f03c3f33c3ffe30f0f3bf0f0ffc3c30ffc3c3c3fffffff0f0f0fc3cf33c3c3c3ff3cf7
  | 0, 4 => 0xfffc000ffc000000ffffff000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffc000003ffc000fffc00f00ff03fc0fc03c3c3cf0f3ccccfcfff3fffffffffe33fcf3bcf3f384c71c67ffffe33fcf3b3fffcfcfbfcbcffc0003efc00303fc74f8dc94ff3fff3ecbff3fc0374fb2354ff3f22ffffff3fcfc8b04d354ff3f22ffffff3fcfc88fb2ca8ff3f220ecb2a3fcfc88000000ff00003ec800300ff00f80fc0c03f003e03200fcfc88fb2ca83c3c2030c308
  | 0, 5 => 0xc03037704034300c0ddc030c4c03037700c31300c0dd000000c030374fb2cab00c0dd000000c03030304d34300c0c0c134d0c03007304d31300c01cc134c4c03000304d00300ff22c1372ac03000304d00300c000000000c00037304c3530000dcc130d4c0003030403433f00e2c1c8dac00ffff040fff0000c0c100d0c000300000003000000c10000000007300c31000001c00000030c0c7b38e39800001cc030c40000070000000000000c030000000003000300cc0c00300000f0f0f0c3c30cc3fc03f00fc0f
  | 0, 6 => 0xccc0803b2c203300000ec8000cc33743b23543300000ec8000cc00000000003033200ec3280c0cc803b0ca00033000e032000000003800000cf31d0e3725000cc00380c80003300000000000000038000030302000c308fc3c384071c64303020ffffff0c0c080030c203030200000000c00000030000003000000300f333377c4d357c3c3dfcf3cf7f03037704d3573fc0ffc1fcdfcff00ff07f03f00ffffc137ffc030377ffffff00c0ddf134d5c03037704d35700c0ddc13400c03037704d00300c0ddc100d0
  | 0, 7 => 0xccfcfff04d35733f3ff000000ccfcc8b3ffcab33c0ddcffcd5ccf00033ff0033333e2cfcbfac03cf773cdfd70033c0cf03f00ccccfb3befbb30f0fdc1f7dd0c0c0f303cf30ff3f223ecb2afcfcf8c3f3ceff3f3e30f0c330ffccfc3bfcbc3f33220ecb2a0ccfffc3b2ffc333f220ecb2a0cccc8bfffffc3333220ecb2a0cccc883b20003333220ec8000cccc88380c803333220e03200cccc88030c2033332200c3080cccc88000000333322f134d50cccc880000003333000ecb200cccc003b2c803330200ecb08
  | 0, 8 => 0xf0f0f0000c003c3c3cc030c40f0f0f0c30c203c3c3c0f0c330f0f0f00000003c3c20f0f3c80f0f073c3cf103c3c00f0f3c00f0f003c3c0003c3c00f003c00f0c0f3c3cf303c3020f0f3080f00073c3c3103c001cf0f0000f00003c3c3003c0c1cf0f0c40f00f0fc3c0cc3c0000f0f0000f00000000000303c3cf0f3cc0c0f083c30f20003c1cf033c4000f073c00f00003c00f033c00000073c0c3100c3c1cf033c400ff00fc03f0c003c00f003c0000f000000000000000f00000ccfcfff3fffff33f3ff0ecb2a
  | 0, 9 => 0xf0f0f3c3cf303c3c3cf0f3cc0f0f0f3c3cf30ff3f3efefbee3fcfcf8000000ff0000fef800300fc03f80f83fcfcfdf1f7dd0fff0ffc3ff3c3f3c3ef0fbce0fcf0fbc3ef383c3ffff0f3ff0f0fcfbc3cfb83c3f3ef0f3ee0f0f0ffc3cf3c3c3c3cffffff0f0f0f3c7df743c3c3cf1f7dd0f0f0f3c3ff3c3c3c3cf0f3ff0f0f0f3c3cf303c3c3cf0f3c00f0f0f3c3cc203c3c3cf0f0c40f0f0f3c3c0003c3c3cf0c3c80f0f0f3c0cf103c3c3cf003c00f0f0f3c000003c3c3cc0f3cc0f0f0f0030c203c3c3c00c000
  | 0, 10 => 0xfcfcf8030c203f3f3e0000000fcf0f3fbef303f3c3cf0f3cc0fcf0f00000003f3322fefb2a0fccc883b2ca83f0000fef8000fc0003c3c0003f00000ec8000f0fcf3fbcfb03c3f3cf0f3cc0f0fcf00000003c0000fef0000ccfc8bfb2fa8333f220ecb2a000fc03f80f80003f00f003c0000fc00380c80003c00fe03c0cf3f3f7c7df773cfcfdf0f3cccf3f3f704d3573cfcfd000000cf3f0f3c7df333cc0ddf1f4d5cf30003c7d0033c3cfcf1f3dcc03f377c4df5700c0ddf134d5c00f303c40f403c3c3cf0f3cc
  | 0, 11 => 0xf00ff03c00f03c03fc0f00000f00ff033c0fc3c03fc00e0320f00ff00380003c03fc0000300f00ff03040343c03fc03e0320f00ff0003f03fc03fc0000000f00fc03fc0f83c03cc0ff03d0f00f003fc0f03c03c00ff0000f00f003c00f03c033c0ff03f0f00cc03fc0c83c000c0ff00d0f000303fc0003c00000ff00c0f003303fc0343c0003fff000ff000003fc0003c00000000000cffffffffffff3fffff000000cff0003fff003003fc0ff03f00fcfcfbfbefb83f3f3ef0f3cc0fcfcfbc3cf303f3f3e0ecb2a
  | 0, 12 => 0xf030003fc0003c03fdcff33f4f00ff70000003c03fc0ff33f0f000003fcc003c03fc0ff03f0f00ff03fc0fc3c03fc0ff03f0f00ff03fc0fc3ff3fe2ffcbfaf33ff77fcdfd7ccffdd000000f330003fcd003c3ffc3ff0ff3f03ff07fc1fc7c0ffc1ff07f1f00fffffc0fffc03fe2ff03faf00ff8bfc0febc03fc3ff03f3f00ff03ffffffc03fc0ff37f5f00ff03fcdfd7c03fc0ff0ff3f00ff03fc0fffc03fc0ff03f0f00ff03fc0f03c03fc0ff0320f00ff03fc0343c03fc0ff0000f00ff03f80f83c03fc0f103d0
  | 0, 13 => 0xff0fff0000003fc3fc0fff3f0ff0ff00000003fc3c3cfff3ccff0f0f0000003fc0000fff000ff00003fc0003fc0000f0f000fcffffffffffff3ffff000000fcf0003fff003f33fe2ffcbfafccff8bfc0fc3f33fe20ecb2afccff88000003f33fc0ffcbf0fcccc8bff2cabf30000ffc800fc0ff83ff0fe3c0ffddff37f5f03ff77fc0fc3c0ffddc134d5f03ff74000003c0ffc0ff37f0f03ff03fcdfc3c0ffc0ff03f0f03ff00000003c0c0ddff34d5f03037704d357c0c0dd000000f030303fcd343c0c000ff3400
  | 0, 14 => 0xfff000ffff00fffc000fffffffff0003fff357ffc000fffcd5fff0003fff0cfffc000fffc0ffff0003fff003ffc000fff000fff0003ff2003ffc000ff3400fff0003fc0003ffc000fef800fff0003c7d003ffc000f0f000fff0003c00003ffc000cffc00fff00003b2003ffc0000e0000fff0000030003ffc000c13400fff0000fb2003ffc0000003fffff0000000003ff3ffefffbfeffcfff8000003ff0000fff800ff3fff7ffdff7fcfffd000000ff30003ffd003fc3ffcfff3fcff0fff3fc0fc3fc3ffcf0f3cc
  | 0, 15 => 0xfffcffffffffffff3ff000000fffcc8bfffcabfff322fffc00fffcc883b2cabfff322000000fffcc03fffc83fff020ffff08fff0377fff357ffc0ddfffc00fff037704d357ffc0dd000000fff0303fff343ffc0c0fffcd0fff0303fff003ffc0c0000000fff0073fff313ffc01c000000fff0003fff303ffc000fffc00fff0003fff003ffc000fffc00fff0003fff003ffff22ffff2afff3377fff357ffccdd000000fff0f0ffff0cfffc0c1fffc11fff0307fff047ffc03ffffc0ffff008bfff02bffc022fffc0a
  | 1, 0 => 0xffffffc041047ffffff010411ffffffc03f03fffffff00c80affffffc03202bffffff000c03ffffffc000fffffffff00032affffffc000cabffffff000033ffffffc00003fffffff000000ffffff3fffff3fffffc000000fffff8bffffebffffe2000000fffff77ffffd7ffffdd000000fffff03ffffc3ffffc0fffc00fffff03fc0fc3ffffc0000000ffffcfbffffbbffff3e000000ffff3f7ffff77fffcfd000000ffff0f3ffff33fffc3cfffc00ffff0f3c3cf33fffc3c000000ffff003ffff03fffc00000000
  | 1, 1 => 0xffffffffffcabfffffffffcd5ffffffffff003fffffffff3fcfffffffff2febffffffff37f5ffffffffc0fc3ffffffff0000ffffffffbefbbfffffff1f7ddfffffffc3cf33fffffff0f000fffffffc00f03ffffffcfffffffffffc3b2cabffffff0ec800ffffffc380c83ffffff00c308ffffffc030c23ffffff00c000ffffffc000c03ffffffc134d5fffffff04d003ffffffc100d0fffffff00c313ffffff000000ffffffc000003ffffff000000ffffffc000003ffffff3ecb2afffffffc4d357ffffff0f0c33
  | 1, 2 => 0xfffffffffffc3ffffffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xec30d8648dc95001d9618ec30c615001d9618c33996050012b30e0a1cd6950018630e021cd0e5000ec30dd96ed045002143b0c30bd045000ec30e146e5045002147652b3b0ae5002144acec2e569500214764a933d4f5002143b11830da450012b3b20a21d695001863b20221d0e5000ec30e145c50e5001863b0c3449c95
  | 5, 0, 1 => 0x2144acec2d56e500214764d82b10a5001d93b0c3411bf5001d930d7f3b1215002147652b30c7a50012b3b20a30da45002147658630c7c50012b30cec5edc95000ec30d245d9d550018630cec55d1b5001863b0c374d1b5001d93b0c346d7f5002143b0c35cc665000ec30e021050e5002147652b30cd65000ec30e0a175695
  | 5, 0, 2 => 0x1863b1d221d1b5001d96195e30cd25001d930d241cd7650012b3b0c367d765001863b0c349c2c50018630cec7351b5002143b0c35b10e50012b30cec841695001863b0c37b90e50012b3b0c35d9d55001863b0c3748625000ec30d8645dc95001d93b12421d765851d96192b3b0c36001863b0c3179c95002144acec30d6a5
  | 5, 0, 3 => 0xec30e1445d695002143b0c366d045001864acbc38dcf5002143b0c34604a50018630cec735215000ec30d866ed0e5002146192b30c775000ec30dd21051b5002143b0c3411ba50018630dd21cd1b5001d93b0c36fc6950012b3b0c36082c5002143b0c3461695001d94acd82b1a95000ec30d730490e5002143b0c34456e5
  | 5, 0, 4 => 0x2143b0c36e86950012b3b0c38284a5001d94acec30d775002144acec2e1a450018630dd23b15e50012b3b0c35a60a5001863b0c343a02500214764ec30d055000ec30e14459695002143b11830da05000ec30dba411bf500214765864ac935000ec618c3445f05000ec30d7f09d1b5000ec30d866e11b5000ec30d2b745765
  | 5, 0, 5 => 0x2143b17321d0e5001864acde2cdf450012b3b20a30da050012b3b18221dc95000ec30d27105c950018630dd23b16050018630d271cdc95001d93b0c36011b500214618ec30d0f5001d93b0c3425765001d96192b3b0bb50012b3b0c369569500214618de2cd135001863b12721dc95000ec30dbf09d045001d9618c33b15f5
  | 5, 0, 6 => 0x1d94acec30c455002143b0c311d0e5001d9618c339d1b5000ec30d2b6f569500214765863b09150021430d731cd0e50012b3b0c3695a05000ec30d867451b50012b3b0c37c1695000ec30d82175c9500214765864aca250012b30d821cdc95002146192b3b0b45000ec30dd96f5045002144acec30da15001d96192b30c745
  | 5, 0, 7 => 0x1d93b0c317d765001d930cec5395e5001863b0c3808665001d930cec47d765001863b0c346dd25001d96192b3b0895001d93b0c310d1b5002143b0c318d695000ec30e146e10450012b3b0c3754465001863b0c30a51b5000ec30dd95c51b5000ec30d185a60a5001d9618a933d5e5002144acec2bda05001d93b0c3491765
  | 5, 0, 8 => 0x214618ec30c655001863b0c30590e5001d9618ec30d1c5001d93b0c35fc625001d96192130ce55002146192b3b08b50018630dd23b12150012b3b0c3109c95000ec30d27609c95001d930cec54d04500214618a933d585001d96192b30ce45000ec30d2b6e5765001d9618bc38d215000ec30d2b5c9c950021430cec5310e5
  | 5, 0, 9 => 0x21430cec549045002147652b3b08d5000ec30dd948d7650018630cec481c95002144acde2cd6e500214765863b0a75001d93b17f21d1b5001d93b0c3675045001d930cec5e91b5002143b11830d6e5000ec30d2b801695002147658630cd15000ec30dba049045002143b0c3421695000ec30d18049695001864acec30c2b5
  | 5, 0, 10 => 0x2143b0c34456950012b3b20a30d6e5000ec30d2409d765001d930cec5391b50012b30cec739765001d93b1bf21d045002143b0c3421a05001864acec30dca5001d930cec5e92150021430cec469695001863b0c349dc95000c3850ec539575002146192b30cdd50012b3b0c30a17650012b3b0c3051695001d930d7f1cd1b5
  | 5, 0, 11 => 0x1d93b0c3490465002143b11821d695000ec30d868010e5000ec30dd9459765000ec30dd51757650012b3b0c35b5c950012b30dd51cd7650018630cec55d5e5001d930d7f3b15e5000ec30dd95f91b5002143b0c34397350012b3b1d521d765000ec30d7f46dd25001d930dbf1cd0450012b3b0c3609c95002144acec30c495
  | 5, 0, 12 => 0xec30d2b5f9c95000ec764c3421a55002144acd82b1a050018630cec56d0e5001d93b0c30b9045000c34acec5e9cd50021430dba1cd0450012b3b0c37c16e5000ec30e145c90e50021430d181cd695001d930d7f3b160500214764ec30c685000ec30d7343a025002143b1ba21d045001d94acbc38d7c5
  | 6, 0, 0 => 0x850ec30e055cd0e6765863b0c38511d6618ec30e147652c66192b3b0c3851eb68512b3b0c37657068512b3b16e30cb36851864acec30c9f6851d9104ec30d406618ec30e024ad0e67658630d2b39a316850c34acec53c2768512b618ec30df36851863b0c3159e567652b30c4138e316618ec30df44ad0e68512b3b1ac680ac6
  | 6, 0, 1 => 0x7658630c734ae2d6765864acec2ea2a6850c34acec560416850ec6192b6e88768512b3b0c3765986764ec30d248517668512b30d863b1e16850c37658646073676586850ec4848768518630cec5605d6851864acec070c66850ec30d2b5a5be67652b3b0c366a2666192b30c12371fd68518630d2b560736765864acc31d6316
  | 6, 0, 2 => 0x765864acec2a55e6851d9618c312ccf67652b3b18630c0c6764c3618ec851266764c31052b3b22d67658621e143b16164acec30e0d829696851864acec30c1b67652b3b0c361a246851d9618ec2994b64acec30dd98518266192b30cec7263067652b3b0c35d9ab67658630c5d3b22d6850ec30dd9460416764ec30e144ad886
  | 6, 0, 3 => 0x6192b3b0c3765fe6851d9618ec30c5166192b3b1d930c196850c36192b6e8736001d93b0c35fd1b57658630e14484736764ec8512b5fc8766192b30cec851cf6851d93b18630d356851d9618c333d636765863b12b21d3b6764c34acec8517a67658630e143b04c68512b3b0c35a5f26851863b0a97650e68512b7658630cd76
  | 6, 0, 4 => 0x618ec764c3851286765863b0c38513f6618ec4acc3765ee6851d94acec30d9a6764ec30d864ac2e67658630cec5823568512b3b0c3619b567658630c73851616850ec30d2b6e8416764ec30d86851246618ec30dd28511b6851863b0a6765466764c3850ec4844167652b618c3361a96850ec30d866e85d6851863b0c30550e6
  | 6, 0, 5 => 0x7652b30cec5f0126851d93b186428876851d9618c314cf367652b3b0c35da3967652b618c3360126764ec30da94ad046851864acc3371ec64acec76586828876851d93b0c34ad646850ec4acc37656c6765863b0c34ae2364acec850c37656d68512b30d6e3b1fd6851864acec09c876851d94acec0d8c86764c3106143b1616
  | 6, 0, 6 => 0x851864acc31e1fd67658630cec3991b66192b850ec2f1cf68512b3b0ac765a46851863b08743a0568512b3b1d92e1ac68512b3b1d930c836765864acc33b22e6851864acec30c966851d9618ec2a54068512b618ec764b96765864acec30e266764ec30e145fc5d67652b618ec850c06764c38512b5fc7367658630cec58e2d6
  | 6, 0, 7 => 0x851d9618c34287363b0c3765868285d68512b3b0c309c4164acc3765868287363b0c3765868512a6851863b0c309c5d6618c33b121765c963b0c36192b851d86851864acec2a5586764c3618ec8511f6618ec30d2b726046851864acc309c736851d93b0c3175916764ec30e146185b6850ec6192b7654267652b30cec1061c6
  | 6, 0, 8 => 0x851d9618ec30c9466192b30dd91cde66765864acec30c9e68512b3b0272b1ac6851d93b0c3428416764ec30e146185f6851d93b0c34ad396851d94acec23dac6851d93b0a66194368512b3b1d95b88768512b3b02730da764acec30dd9828416765864acc300ce363b0c37652b5cc126001d93b0c36fd0457658630d63578cf6
  | 6, 0, 9 => 0x765864acec2f2266851864acec2cdf76850ec30c4143a0568512b3b18630df26765864acc31ca2163b0c3765864adbb6850ec30d864ac2f6851d93b1ac428ac68512b3b0c3619ea6764c34acec53c1263b0c38512b619b96764c3850ec4ad4e68518630d2b3b1e364acec30dd97557668518630c7343a0564acec30d86754126
  | 6, 0, 10 => 0x850ec4acc3619ed67652b3b0c3851786851d94acc3361b46764ec30d865fd1b66192b30cde851c96618c34acec766086851864acc3378276764ec30d2b491766851d94ad012759a66192b3b0c3725f668512b3b0c3669ec6851d96192b3b0c364acec30d698520b6764c38517f3b1636850ec30dd94ac3c6851d96192b261016
  | 6, 0, 11 => 0x851d93b0c3411c26851d93b041174876851d94acc31b9956851d94ac411cc876618c3764ec8512960012b3b0c3755765851863b0c3765136850ec30dd96193168512b764ec30da86850ec764c35b85d68512b30c27355b46851d96185d1cc876851863b1f744cb364acec30c125a60d68512b764c35b87363b0c38512b5fdd26
  | 6, 0, 12 => 0x8518630d63560cf6618ec850c3765126851864add930cee67652b3b1866a48763b0c37652b8517e6851d96192b3b0816618ec4acc3766066765863b0c346e3564acec764c369da568512b3b0c35ba0d68512b30d861cd9366192b30e3173ce36851d930cd84ad046765864ad012762666192b3b0c37b2266851d9618c31b1386
  | 6, 0, 13 => 0x851863b0c37653e66192b3b1f77d0b36765864acec048876851864ac87371fd6850ec30dd96e9046851864acec2a4276851d930c411747368512b764c33796e67652b30cec619946765864acec850bc67658630d6333e2d6851d93b0c35019a6764c34acec8b57a6850ec30d18765696851d94acec30c956618ec30dd24ad1b6
  | 6, 0, 14 => 0x764ec30d2b619bf6764ec4acc3619c467652b618c36a4736764ec30dbf6190468512b3b18630c8e6765863b0c35022668512b618c3764e26618ec30d2b766026851d93b0c30e13764acec30da08517668512b3b1862e1f766192b3b0c3765f468512b30dd91cd6b68518630d2b3b04e6851864acc305cdc6851863b0c3439ef6
  | 6, 0, 15 => 0x2143b0c36e9045618c3850ec485cf6851863b0c34ad3a6851d96192b2750167652b3b0c36a4416851864acec30dec6618ec764c344df46765863b0c3025306002143b0c3461695764ec618c36a45d6618ec30d27851c96850ec30d6e4ad0e6618ec30e1449c276765864acec2162267658630cec4ad5e6764c33b15e619046
  | 6, 1, 0 => 0x7658630e14399636850ec30d2b5a6016618c37652b851596765863b0c30485d68518630c5d371fd66192b3b0c3049dd6765864acc30487367658630d2b3b0d067652b618c3850e96764ec30dc26fd0464acec618c3851d667658630cec4863567652b3b1ac6a4ac6850ec7658630d076851863b12b30de463b0c376586851236
  | 6, 1, 1 => 0x8512b3b18630cad6851863b0272994b64acec30e14608276764c34acec8518166192b30e143b02464acec30dd5619766764ec30d2b5d9c167652b3b0122b1ac66192b3b0272ea2a68512b3b0c3619a064acec30e146182864acec049d930da76764c34acec619c767652b3b0c30484168512b30c41371fd64acc3618ec766106
  | 6, 1, 2 => 0x8518630c2733d6364acc3764ec851846764c38512b3b14d6851d93b0c31a5c26851864acec2d5f76851d94acc33559a67652b850ec5f0876851d9618ec30d406851d94ad863608768512b3b0c304d6967658630ccf851606765864acc338e316851864acec211e86764c34acec61a2b6851d930cec6190664acec30d82851c96
  | 6, 1, 3 => 0x7652b3b0c30498a68512b3b1d930d8d63b0c3851864902767658630d2b3b22d6851d9618c31f9636850ec30d86765186618c33b15e7650e67652b30c12355b464acec30e0a765696618ec30e027650e68518630cec4ad5864acc3764ec8517b6850c33b158619046618ec30d1b7660364acc3618ec851ce66192b764c3378126
  | 6, 1, 4 => 0x618ec30e147645e6764c3850ec5f05d6850ec7652b5cc876618ec30d2b7481266192b3b0c30b23d67658630d2b3b21e6851d9618c33605d67652b3b18630e1b68512b3b1d930cc767652b30e145f07368512b3b18630c2168512b09cec30d9a6765863b21430d2f6850ec4acc3619c36851864ad01275ec6851d94acc30dcf16
  | 6, 1, 5 => 0x851d94adac360ac6850ec30d18619696765863b0c30091b6765864ae312f0e364acec85186754876850ec30d864addf60012b3b0c38296954acec30e14618266001863b0c38090e5851d94ac9d618f966192b764ec850c264acec30c275da396851864acc31c1e767658630d2b3b04d6851d94acc33604166192b3b0c308e196
  | 6, 1, 6 => 0x764ec30d864ae1a6851863b0c34ade96850c37652b5cc7363b0c385186765176851d94acec30c3566192b3b0c3851d067658630e143b1616850ec30d04765bc6765864acec2a4126618ec30dd946e346850ec30d2b619ba6850ec30dba6190467658630cec851216764c3850ec5854e6851d94acec53c8766192b09cec30e266
  | 6, 1, 7 => 0x4acc385186754736850c34acec7657568512b30dd93b18e6764ec30d0446d766618ec30dd949c126765864acec850be6851d961901275406618ec30d2b49dc96851863b0c3501ec66192b30cdc851fb6850ec30dc26e90468512b3b1a730df76764ec30d0a851766850ec30dd94ac476850ec30dd95cc5d68512b3b0875a60d6
  | 6, 1, 8 => 0x618ec4acc3851d36851d9618ec2a54b6851863b0c37651564acec30e14754416851d93b18630c676618c34acec5615e6851d930d2b53c736764ec30d2b8517f68512b3b1d930c3b6765863b11b30e366851863b1d930d326851d96189d4acf763b0c3851867545d6850ec4acc36199b6765863b0c34ad3b6618c34add23b2316
  | 6, 1, 9 => 0x618c3764ec8515c676586850ec2f1216851d93b12b30d9166192b3b0c3001c967658630e143b06063b0c3851d96191668512b3b18630c1a67652b30d863b21c68512b3b18630de066192b3b0c3766256765864acec014ba64acc33b17c765c96851d930cec53c5d6618c3850ec4ad5768512b3b0b3619a46765864acc3396316
  | 6, 1, 10 => 0x4acc3618ec851d76851863b0c344c276765863b0122994b64acec30dd9608126765864ae143b0c46851d9618ec148ca6851d93b0c36190a66192b3b1d930c0f64acec30e14765876764ec30e355fd1b64acec30d867660a68518630cdc4ad5a6618c38512b3b1566850ec30c5d5a60d66192b3b0c309e1468512b30c735a60d6
  | 6, 1, 11 => 0x7652b3b0c3619b66851863b0c343a056851d930cec4115567652b3b0c311a396850ec764c369d0868512b30d693b21166192b30cec765e66850ec30c27411c263b0c36192b6e9bf6851d930d2b3b1906851d94ad8630cf06618ec30d0e852046764c36192b851506618c34acec7662c6618ec30d13851c96764c3618ec851546
  | 6, 1, 12 => 0x851d930cec105366851d94acec30ca066192b3b0ba765f568512b3b1f75b8b36850c3764ec4ad4c68512b3b0c35b9f26851863b0c3079346851d96192b3b0c967658630cec46e2d64acec30e0a619696850ec30d8643a0166192b30cec73c1267658630c1233d636618ec30c2746e3567658630cec579616850ec30d734ad0e6
  | 6, 1, 13 => 0x851d93b0c36193d66192b3b01209c876764ec30d1b619c068512b3b1a030cac6851d94acec1048767652b048ec30d9a6851d94acc30c0d568512b3b0c30818f64acec764c3619a566192b850ec2f0276851d9618ec1748768512b3b0c37656e6764ec30d86490126851d96192b1cc8767658630d213b0e36851864acc3379fd6
  | 6, 1, 14 => 0x618c34acec5782767652b30e143b04463b0c36192b6fc276765868512b3b0a86851d93b0c36190c6765864acec2f22a6618ec30d2b8082767658630e31484e36618ec30d2b726346850ec30dd94ad8c6618c34acec851d466192b3b0c37d02768512b30cec6199368512b3b0c36920d6850ec764c344d6e68512b3b087765a76
  | 6, 1, 15 => 0x6192b30c1209c736851864add93788768512b3b0c30e9e26851d94acc3104736851d9618c3174736851d94acec0c4ac6851d96192b3b0906001d93b0c34917654acec30dd95da386851864ac272750167658630ce3586316764ec30d2b5da336851d9618c33496367652b3b0c302d8b6851d94acec2a54f6851864acc3764e06
  | 6, 2, 0 => 0x6192b30dd93b2186851d94ac732b1ac64acec30c1209c416618ec30dd94ac166851d94ac87355b46850ec175d930da766192b3b0877263d6764ec30d7f8511b6618ec30c1209c5d68512b1cdd930da764acec30e147644067658630cec4862d6850ec30d864ac226618ec30dd97491b6851d93b0c31045d6618ec30e058090e6
  | 6, 2, 1 => 0x1863b0c37491b56192b30c2738e316850ec618c3429a06851d930d2b3b03964acec618c37c9f06618ec8512b7488764acec764c35b9f467652b30cd5851b26851d930d2b3b04f67652b3b0c3619a964acec30dd961a156618c34acec851cd68512b3b0c36b1f26851d93b05d2b1ac64acc3850ec5f1cf68512b30cec7656b6
  | 6, 2, 2 => 0x851d930c5d355b46618ec30c5d7263d68512b764c33784166192b3b0c3049d966192b30c737263d6851864acc3371fd6618ec30e144addb66192b3b0c3039de685186764c33785d66192b3b0122cdf76765863b0c31761f64acec618c3765f068518609cec30d406851d9618ec140a664acec0498630df26851d94acc33619a6
  | 6, 2, 3 => 0x850ec30d0e619bc66192b764c3850eb6618ec30e147485d67652b30cd88517666192b3b21421dcb6764ec30d864ac0d6851d930d6353ccf6618c38512b748736764ec30c12411c263b0c3765864620a6618c309d2b3b22d6850ec30dd9618586850ec30d86460276618ec764c344c1264acec30c417263d63b0c37652b619bd6
  | 6, 2, 4 => 0x618c3850ec585576765864acec01cc56851864add930c7667658630e143b0f268512b3b1d930c486851d93b0c34119e6765863b0c34ad6664acc33b1cf6197663b0c385186491d56765863b0c3851226851d96192b1a89d68518630dd93b1336764ec30e146fd046618ec851d949c8763b0c38512b748416618ec30dd94ae166
  | 6, 2, 5 => 0x618c3851d949c736618c309e143b16168518630cde4ad0e6765863b21421d1d6851d94acec2a4416765864acec2f01264acec30e14619da6764ec618c38512564acec30e397557668512b3b0c32e1696851d9618ec2a45d6618c3850ec484276850ec30dd9618636618ec30dd94ac106764ec30d24619766851d96192b2a4736
  | 6, 2, 6 => 0x765864ac122750167658630e143b06d66192b048ec30dec6618ec30e144ac2567658630cec46d6163b0c3851864adb868512b30cec09d8e64acec851d96088764acec30dd58517663b0c3851d949c4167652b30cec8517c68518630dd91cd106765864acec2ea266851d94acc3618d866192b3b1d930e176765863b12130e2a6
  | 6, 2, 7 => 0x765864ac732ea2a6765863b15e30d4b6764ec30d7f4ad1b66192b850ec73c8767652b30cec5da2f6851863b0c319a056851d96188733d6367658630d2b3b00a6851d93b0c30b50464acec618c3681a964acec618c3851f168518630cec4395d6618c3851d23b1636765864ac9d8510063b0c38512b5fc2767658630d5e3b0cf6
  | 6, 2, 8 => 0x618ec30e3d49dc96851d9618ec2994064acec618c36801264acec30d868282763b0c3851d96085d67652b3b0412ea2a6764ec30d8646e336851d94acec209966764ec85186490876851d9618732994b64acc3851d9608736850ec30d2b7657368512b30cec105e16851864acec231f76765863b05d2ea2a64acec30d767660b6
  | 6, 2, 9 => 0x6192b30e1473c73676586048ec30d4067652b3b0875da396764c3618ec4ad536618c34acec8b5cd6618ec30d27765c967652b850ec2f17c6851d930cec4ad4f64acec764c38518367658630e143b12e6764ec30e144ac3f6851d94ac873b19a64acec30d86851d56850ec618c3428276851d93b0412994b6764ec30d04851c16
  | 6, 2, 10 => 0x851d96192b1fcf46618c34acec560126851d9618ec2494b68512b3b0c35a60d6764c3851864907364acec850c36199f6765864ac873b22664acc3850ec73c416851864acec060b36765864acc3020ed6851d930c4133d636764ec30d04851c06851d9618ec30ca16618c3850ec73c5d6765863b0c3166206850ec7651830dac6
  | 6, 2, 11 => 0x764ec30dbf4ad046765863b0c30492f63b0c36192b7660064acec30e3d609c96851863b0271748764acec76586851a364acec30d6e851c96851d9174ec30d9a68512b3b0c35b8276851864ac271cc876850ec764c3619086001863b0c349dc95851d96192b1accb6764ec30e14490416851d94ac7330d9a63b0c376586460126
  | 6, 2, 12 => 0x764ec4acc38518063b0c37652b5ce02676586174ec30e266765864acec30c066851d94acc31edb46765864ac7330e26676586850c33b1626851d93b12b21d3964acec30d82765c96764ec30c5d5da396851864add930c7168512b3b0c312a0d66192b30e143b1dc68512b3b18630c3467652b30c735da3968512b3b027104876
  | 6, 2, 13 => 0x8518630c27174736765863b0c318a3563b0c36192b6e81268512b3b087619f26764ec30e146192d67652b3b0bc619766618ec30d0e8520368512b30da03b1b46851d930d863b1366851863b1d930c576765864acec22a2a67658630cec484126850ec30d737650e6765864acec30c9767652b104ec30e2668512b618c3361a06
  | 6, 2, 14 => 0x7652b3b21421d7864acec7658630da26850ec30c271045d6850c33b14f7650e63b0c37652b8518568512b30c271047360012b3b0c3609c957658630c123b1616764c34acec53d5e6618ec30d0e46dc96850ec30d04439696764ec4acc36199d6765864acec21e1467652b30e315f0e36851864acec764b76851d9618ec2013c6
  | 6, 2, 15 => 0x8512b1cd8630df26765864ae143b08864acec618c36a4276764ec30d2b5fc126851d93b087411c26851d93b0c3151926002143b0c35cd0e54acec30dd96181466192b30cec09e186851863b1d944c876851d94acec618b16765864ae143b08663b0c38512b765726851d930cd54ad5167652b3b18630c326850ec30da04ad046
  | 6, 3, 0 => 0x851863b1d930c6464acec30dd9618116765864acc31ce1468512b3b04130df264acec30d867260c6851863b05d2cdf76764ec618c3429a964acec7660a30dac68512b3b0c36820d6618c3764ec4ad5b6850c3618ec7651a6850ec1758630df26851864ac732cdf76765863b08746e356851d9619632a4cf63b0c3851d949d826
  | 6, 3, 1 => 0x6192b3b0c30482764acec30e147644268512b3b0b369df763b0c36192b851d167652b3b0c31061467652b30e143b1896850c3618ec4ad526851863b0c34ad656765863b0c31761464acec30e148296968512b3b0412cdf767658630e143b05a6618ec30e148090e6850ec4acc37659c66192b3b21430ddd64acec30d86726386
  | 6, 3, 2 => 0x6192b3b1d97d08767658630c7346e356850ec618c37c9116764c3850ec4857c6850ec764c344c416764ec618c3428126851d930c73411c26851d94acec2b1ac6850ec4acc3765746850ec6191830df76765864acc3850e76851864acc3074ef685186764c344c7368512b3b1d930da767658630d613b23168512b3b1ac2b1f26
  | 6, 3, 3 => 0x618ec30e144ac2968512b3b0c35a5a76765863b12b30e1f64acec764c3851a66851864adf7378b368518630cec09d336850ec30d2b461696850c34acec53d586765864acec578876764ec30c4146e356764ec6192b6fc876618ec30c1243a056850ec618c3765116618ec7652b8088763b0c3851d94ad716764c34ad7f3b2316
  | 6, 3, 4 => 0x4acec764c35b8126765864ac121cc876764ec30e144ac43685186764c337913676586850ec2f05d67652b3b0c38517d67652b30d861cd946765864ae142f0736851d94acc3355b466192b3b0c37263d6850ec30dba4ad046851863b12b21d3a66192b30e143b02a6851864acc3764de6851864ac873b1ec64acec30d695d9c96
  | 6, 3, 5 => 0x7658630d2b5787363b0c36192b766126764c36192b6fc736618ec30d2b851d26618c37652b808736851d93b18630c556850c34acec619c66618ec764c37d05d67652b3b0121048764acec30d86609c966192b764c37d0736850ec30e0d461696765863b0121748767652b3b21430d8a6851d94acec2bdac67652b850ec2f0416
  | 6, 3, 6 => 0x851d96185d27501685186174ec30dec6850ec30d865cd0e64acc3850ec5f0276764c34acec5784168512b3b1d930c336618c3764ec851206764ec30d2b6fc416851864ac7330dec68512b618c33602763b0c37652b8084168512b3b1866808767658630cec5785d6764ec30d866fc5d6618ec30dd98085d64acec764c37d0416
  | 6, 3, 7 => 0x7658630c12174736850ec618c3765196851d94acc3618da6851d9618ec4aca96851d93b0a96190464acec618c37660e6851d9618873b14067652b3b0c30f61d6851863b0c3175e46851d9618c33610a67658630d2b3b07d6765864ac8738e316851d94ac412750168512b104ec30dec6764c33b1216197667658630d2b3b0046
  | 6, 3, 8 => 0x618ec30dd9851276850ec765864608766192b3b0bc765c96618ec30e147645c68512b618c36807366192b764c3379f46851864acec5608766192b3b0c3851cb6764ec30c121045d67652b30e143b03e6851d94ad8630c796764ec850c36190967652b30c12104736618ec30e357491b67652b3b0c38519967652b3b0ba619aa6
  | 6, 3, 9 => 0x7658630ce34ad6068512b3b0c3681a76851864acc3379ec6851d94ad8630c6f68518630d2b3b01f64acec30d698520c6851d930d861cd0668512b3b0c36804168518630cec7651067658621d2b3b22d67652b3b0c3005766850ec30d2b5cc276850ec30d04765be6851d93b0c34ad976850ec618c36805d64acec61a0a30df76
  | 6, 3, 10 => 0x851d96187330d4067658630cec57a356764ec30e394917667658630c5d38e316851864ac9d764fc6
  | 7, 0, 0 => 0x851d94acc3355866d1dd9618ec850c34ad1e76192b30e143b1d973ddd94acc3618ec850d47765863b0124acc3299d864acc3850ec8c5cf7851d9618c352cec58ddd9618c3850ec4ad2177652b3b0c385041875e146192b3b1d930c1c7851864acec76487211e14764c34acec619c87851864acc33b1d979de143b0c3765868351876192b30dd93b2147e9e144acec764c37dd6e7
  | 7, 0, 1 => 0x851d96192b3b0c31a9e147652b30c413b0d57851d94acc3618731b9e14765863b0c3174527851863b0c3175d9815e14764c3175863b0d578518630c737652b815c00851d9618ec2994b60012b3b0c3851d96099863b0c37650e8511b77658630e143b12b585e147652b30c73618d577658630cec8c52b8d5d864acec764c3850b276192b3b027850c32e9c00765864acec2ea2a6
  | 7, 0, 2 => 0x8512b30c27618ec6d1e147652b30cec6199577652b3b0c3049868e5dd94acec618c3851a97001864acc3850ec73d800851d9618c333d6366192b3b087851d9725e14765863b0a630d4b7851864acec7642721ddd96192b3b0c38522276192b30dd93b21436dd864acc309e143b0e37765864acec2e8c38a9e14764c34acec619ad7850ec30c417652b815e14764c36192b3b0d97
  | 7, 0, 3 => 0x851d9618c34ac731b1dd96192b3b0c304a147002147652b3b0c3669a143b0c309d864ad047851863b12b30dd9515e14618c34acec7660976192b3b012764c32cdc00764ec30e14619246765863b12b30e14295d2b3b0c376586852387764ec30d864ae148cdd2b3b0c3851867660c7765863b0c38505d881e14765864acec21c7f7851864acc309cec1cddd9618c33b0e34ad1b7
  | 7, 0, 4 => 0x7652b3b0c3850410f5e143b0c37652b619be7765864ac123b0c3405e146192b3b0c3765e877652b3b0c38518662dd863b0c317614765c976192b3b012764c37dde14618ec30dd909c5d7001d94acec30d768e59d96192b30cec850727851d93b18630d2b429d864acc31ce14765c97851864acc3764271cdc00851864acec09c8768512b30d863b1d934ddd94acec618c36b1a97
  | 7, 0, 5 => 0x851864acc3764731c1e14618ec30d2b765e574acec30dd961a0d829e14765864acec21cf47851863b0c34392b815dd94acec0498630dac78512b3b0c309d86835e146192b3b02730c877001d96192b3b0c3899a14764ec30d2b105377765864ae143b0c33fddd94acec850c36197974acec30c41851d9725dd96192b850c33b10078512b3b0c376427105d864acec30e1409c237
  | 7, 0, 6 => 0x851864add930cec3f5e147652b3b087618ac7851d94acec30c41321dd96192b30e143b2317002144acec30c27105a146192b3b0b3765f7700214618ec30c27175a144acec618c3765f276192b3b0c3851d98f5e14764c34acec58d4f7851d9618ec2752b299e14765863b12b21d3c7002146192b30c271cda14618ec30dd94ac667851863b12b30dd97bdd2b3b0c376569851767
  | 7, 0, 7 => 0x618ec30d2b43a14725e14618ec30c274ad0e7002146192b3b0b37dda146192b3b1d930cc67851d9618ec30d2b201c008512b3b18630df266192b3b0c376614865e144acc3618ec765ae7851d93b0c36185d649d864acc3049d93b1fd77652b3b18630e148a1d864acec851d930cc174acec30e1476586609e14764ec4acc3619c57765864ac123b0c3275e14765863b12b174877
  | 7, 0, 8 => 0x8512b3b0c376441789e147652b30dac3b1b474acec30e1461a39755d864acec30dd90480e7851d93b0c31052b175c00851863b1d930d136851d94ad8630dac361e146192b3b0b330df77851d94acec104c32b1e14764ec1758630cac7765864acec048c32e9e147658630d2b174737851d94ac73618c32b1e144acec30dd961969700214765864acec30d9d96192b3b0c3048077
  | 7, 0, 9 => 0x7652b30c12618ec6d1e14765864acec30ccb7851d93b12b410c36b1d864acec850c3765cc77652b3b0c35d9868e5e147658621d2b3b1637001d9618ec30d1b8d5a14765864ac9d3b1017765864acc3048ec38ddd94acec30e146180b7851864acec764c3231dd9618ec21e144ae357851d94acec30d86669e144acec30dd96184a7765864ae143b2312f1c00851d93b0c3411c26
  | 7, 0, 10 => 0x765863b12b46cc38a9e144acec618c37660f77652b3b0c3851865d9dd93b0c3049864ad047001d96192b850ec2f19d9618ec30e144ad307851d9618c34ac734e1e146192b3b0c3765ec7851d94acc3618ec1edd864acec09e1430e2a7765864acc3048ec1cdd863b0c309e144ad1b76192b30cec37214725e146192b30c273b0dc7851d94acec30d86659dd9618c34acec850ce7
  | 7, 0, 11 => 0x765864ae143b0c32f1e147658630c5d3b16374acec30e147658682dc00618ec30dd94ae0266192b30dd93b2148c1dd93b0c3106144ae3578512b3b0c309d86105e147658630c734ad637001864acec764c37d1a147658630d2b3b0cf7765863b0c3176148d5e14765863b0874aca678512b3b0c36b1d9835dd94acc3618ec8522f77658630c738512b8d5c00765864acec048876
  | 7, 0, 12 => 0x851d96192b3b0c33d9e144acec618c3765a07851864acc37dcec7f5e14618ec30d2b09d34700214765864ac9d40592b3b0c3049d961a0d7002146192b3b0c37b19d96192b3b01230c8778512b30dd93b1865bde146192b3b1d930c187851d930c414acec58de147658630d2b3b0f37001d9618c34acec5799d9618ec4acc3852277765864acc338cec8c5c00764ec30d864adbf6
  | 7, 0, 13 => 0x851864acec21dd92cde14764ec30d2b618547851d93b0414acc3299c007652b3b0c30484167652b3b18630e148e9e146192b3b0c309c1c7765864acec276142e9e14765863b05d30ca67851d96192b274c3405c00765863b0c30485d6851d9618734acc3299e147658630cec1745377652b3b087851868e5c00765864acc3048736851863b0c37652b079e14765863b12b30d4b7
  | 7, 0, 14 => 0x851d96192b21cec405dd96192b30cec048ed77652b30c73851868e5e146192b3b087765f7700214765863b0c3501a144acc3765863b1af7001d96192b30ce38c59d9618c33b163852357851d93b0c36192b709e14764ec30d04619c27851863b1d94acc3519e14618c34acec7655877652b30cec356145d9d864acc3764ec8523f7002144acec618c3681a144acec30d867643a7
  | 7, 0, 15 => 0x8518630d2b3b1d9335c008518630d2b3b1586851864ac73764c32cddd94acec30cba6197678518630d2b3b1d97e1e147652b3b087619ac7765863b0c38512b025dd94acec30c418523977652b3b0c361a14875dd93b0c36192b8523c76192b3b1d930e148f9e14765863b12b30c927851d93b12b30d8628ddd93b0c31761461a397618ec30e144ae35749d863b0c3049d94ad0e7
  | 7, 1, 0 => 0x765864acc385073885e14618ec30dd91745678512b3b1d930cb369ddd96192b3b21430c057850ec30d864add96e9e147652b30d863b0d57765863b0c38505d165e144acec30dd9618207851d94acec618c30c5c007658630d2b3b22d68512b30dd9618ec385e144acec105d930cb37618ec30e144add9811dd9618c3850ec8c5217002143b0c376586461a14618ec175d930cb37
  | 7, 1, 1 => 0x851d94ac73618c36b1e147652b104ec30d0178512b3b041764c37dde14765864ac873b09d7850ec30d864add9805e144acec618c3764aa7851d96185d3b0c3405e14764c34acec618cc7851863b05d764c37dde14765864ac7330d017851d94acc33b1861b9e146192b1cdd930df77851d96192b3b1632a5d864acec30e14048277851d9618ec4acc3149e14618ec30dd94ae057
  | 7, 1, 2 => 0x851864acc3764ec075e144acec30cac7656977658630cec33e1446de147652b30cec104f17851d94acec104c36b1c007658630e143b1216851864acc3764ec05de14764ec6192b30d437765864acec048c38a9e14764ec1758630dac78512b3b0c37dd86835e146192b21dd93b1fd7851d96192b30c731addd9618ec30c124ad1b7851864acec30dd9211d864acc3049d93b0dc7
  | 7, 1, 3 => 0x6192b30c27850ec8c5dd9618ec8511b30d4b7851d96192b1ccc3275e147658630cec4ac6c7765864acec21e142e9d864acec30dc98523d77652b3b0c304986105d864acec30c278523d78512b3b0c37658604dc007658630e143b16166192b3b21430dd97d9dd93b0c36192b709bf77652b30e14618ec3a1c00850ec30d864adba6851d94acc3618ec0c1dd9618ec30d2b852207
  | 7, 1, 4 => 0x7658630d2b3b0cf8b5d864acec851d930df57001d93b0c38512b5fda14618c3175d93b1fd7851d93b0c36192b4dde147652b104ec30c9d7851864acc31cdd97f5e143b0c36192b766137851864add93b0c33f1d864acec30e14765c97851864acec30c27765e144acec30dd96198f77652b3b0c361a140f5e146192b764c37dcde7851d94acec30d863e1e1476586174ec30c9d7
  | 7, 1, 5 => 0x8512b3b0c309d865a5c00851864acec30c276765864ac73850c32e9e14765864acec1cc877851863b0c3439d9815e14618ec764c34ad477851864acec30c27319e146192b30cec764707851d94ac87618ec6d1d864acec30e1409e197618ec30dd94ae05809e14618ec4ad0e30df77765864acc38a8ec8c5e14765864acc33b07f7765864ac87850ec38de144acc3105d93b1fd7
  | 7, 1, 6 => 0x7658630c5d850ec38de143b0c36192b765027851864acec30dd93eddd96192b30c73850e37765864acc3850ec021c00851d93b18630d0a6851d93b0876192b411d864acec30e14765de7851d93b0c34ac410e1e147652b3b18621c8277652b3b041850c32e9c004acec30dd961a0a67652b30e14618ec6c9e147652b3b18630cc87765863b05d850c32e9d2b3b0c361969851c97
  | 7, 1, 7 => 0x851d94acc3104ec1cde144acec618c32b1f27765864acc3850ec1d5e147658630c5d3b0737851d94acc3104ec6d1e14765863b0c34ad3c78512b3b08776586835dd94acc3618ec8523b7851d930c5d618ec6d1e146192b30dd93b0787851d94acc31cd866d1dd9618c38512b3b0e67851d96192b30cec3d1c00851863b0c343a0567652b30c41850ec38de14764ec30d2b619927
  | 7, 1, 8 => 0x851864acec30dd926dd864acec30cba765c97002147652b3b04121d9d9618ec850c34ad4a7850ec30dd96192b6f1d2b3b0c309e14619767851d93b0c31052b411c00851d9618ec1748768512b3b0c3619d9789c008512b3b1d930d6e600214765864ac7321da14765863b0c31752b7851d93b0c317586411dd9618ec8512b30cbd7851d94acec618c32b1e14764c31cd864ad047
  | 7, 1, 9 => 0x8512b3b0c3105d9835dd93b0c38512b6197f7851d94acec104c321ddd94acec30e14618017765864acec85087215e143b0c3175d961a0d77652b3b0c36181262ddd94acec618c3850ab7851d9618ec174c321ddd93b0c34ad1b6197678512b30c7376586835e143b0c36192b709ba7851d96192b1ccc321ddd96192b3b0c3852327765864acec2ea148a9e14618c309d2b3b0cf7
  | 7, 1, 10 => 0x765863b0c38512b189c00851d93b0c31045d6851d9618c33b12b4e1e144acc3618ec766117002147652b30c411cda14618ec30d2b09c1e7851d94ad863b0c32bde147652b3b0c3619b77002147658630c5d1cd9864acc3851d93b1fb7851863b0877652b439e14618ec09d2b30d4b7764ec30e1461a39491e146192b30cdc3b1fd7851d9618c34acec1f9dd96192b3b21430c8a7
  | 7, 1, 11 => 0x850ec30c276192b709e14618c3764ec4ad5d77652b3b21430d866addd96192b3b21430cc57851864acc3764ec3bde14618c37652b3b0df7001d94acec618c36a5a147658630d2b3b1637851d930d86410ec58de146192b30cdc765fd7765864acc3048ec8c5dd9618ec30e144ae357851864acc3275d9371dd9618ec8512b30d497851d9618c34acec12dd864acec30c127663d7
  | 7, 1, 12 => 0x851d93b0c329986411dd96192b3b0c38522674acec30c12765865a5c00765864acec30c126765864acec21e148a9c00851864acc3371fd6851d9618c34acec14ddd9618ec21e144ad1b7851864ac87764ec371e143b0c3105d94ad0e77652b3b0c35da148e5e14764c3618ec4ad557851863b0c3175d9439e14618c37652b3b15a7851d94acc33b0410dde14618c31cdd94ad0e7
  | 7, 1, 13 => 0x851d94acec30c9d669dd9618c31ce144ad1b7851864acc31cdd9371dd94acec30d860480b7851d96192b3b0c3261e14618ec30c274ae057618ec30e147652b49de14765863b0c3174ca78512b30c27618ec355e147652b3b1861048778512b3b0c361827081dd9618c34acec852377851d94ad8630cec361e144acec764c36196e77652b3b0c385186119e14765863b12b30ca67
  | 7, 1, 14 => 0x6192b3b0c3851d9001e146192b30cec09c1d7851864acec764c32cde14618c37650e3b16377658630d2b3b163579dd94acec1061430e2a7764ec30c418512b46ddd94acc3850ec8c57c78512b30c41764ec371e147652b3b0c3104367765863b05d850c38a9dd94acec8517630dac77652b3b0c3851868e5dd9618ec30c5d8511b7765864ac73850c38a9e14618c3175d93b0dc7
  | 7, 1, 15 => 0x8512b30dd95a4ec6d1e14765864acec30d017001d94acc3850ec5f1a146192b3b1d930df77851d9618ec2992b52dd863b0c37652b852407002147652b618c33619d96192b30cec8522177658630c124acec33de14618ec30d2b764567851d93b0c361841175dd9618ec30d2b850597851d94acc3618411cddd94acec30c12619767765864acec30c9d899dd9618ec30d2b049307
  | 7, 2, 0 => 0x851d9618c333d2b58de146192b30dd91cde774acec30e14619d9755dd9618ec30d1b852357765863b0124acc352de14618ec764c37dd137851d96192b3b0c31ade147652b30d863b0f17851d9618ec30d2b59de147652b3b18630dac7618ec30e147652b80de144acec30cb3619697851863b0c3299d9439d864acec30c27851c978512b3b0c36182763dd864acc3850ec765fc7
  | 7, 2, 1 => 0x8512b3b0c35a5d9835dd9618ec30e144ac027851d96192b3b0c3275e14765864acc33b0d27002143b0c37652b5cd9d94acc3618ec851b17764ec30e146192b491e147652b618c33b0fa77652b30d865d8ec8c5e14618ec7652b30cb678518630cec3712b439e14764c36192b3b1517765864acec30e14271d863b0c34ad1b765c97850ec30d2b411d95a5dd96192b3b21421e227
  | 7, 2, 2 => 0x851d94acc361873655e146192b3b1d921de877658630d2b3b214579dd93b0c36192b851bf7851863b12b30dd981dd863b0c37652b852027618ec30dd94ae148d1c00851d930d2b3b14f66192b3b1d930e147d1e146192b3b0c3765ff7764ec30c126192b709e144acec7658630cb87851864acc3764ec7f5e14618c34acec58d587765864acec8501221dc004acec30e14619d56
  | 7, 2, 3 => 0x851d93b18630d2b511dd9618ec4acc3852367765864acc3850121cdd864acec30e147640e78512b3b027618c32b1e147652b3b18630c8f78512b30d865a4ec7f5d864acc3851d93b0ea7764ec30d2b412145d9e14764ec30d864ac387002144acec30d698359d96192b3b21430cba7765863b0c34ac12025d864acec764c37ddf47851d93b12b30d86679dd96192b3b21430c077
  | 7, 2, 4 => 0x851d9618ec30d2b265d2b3b0c376586852417851d96192b30c733b1dd94acec8518630cbf7851d94acc3618ec6d1dd94acc3850ec6197c7851d94ad863b0c33e5dd96192b21e143b2317765864acc3850ec38ddd96192b30e141cc727618ec30c127652b815dd94acec30e140484177652b30c12618ec355d864acec21e147663d7765863b0c385012175e14618ec30c274ac5d7
  | 7, 2, 5 => 0x4acec30c41851d98f5dd96192b30c73852317618ec30c5d851d98f5e144acec21dd961969700214765864acec21da144acec618c36b1a07851d93b0c36192b0b5d864acc31ce147663d7851864acec30c9d7b1e14764ec30d864ad047851d94acec30d86209e14765863b12b21c807851864add93b0c32d5e14618ec30dd9175e57764ec30e144ae355fddd96192b30ce3852317
  | 7, 2, 6 => 0x851d96192b3b08730de14618c309d2b3b16376192b3b0c3049d9725dd9618c34acec8522d76192b3b0c3049d909de14764ec30d044adc278518630dd93b12b451e143b0c37652b6197376192b3b0c37661408de14765864acc33b0f77618ec30c278512b8d5dd94acc3106143b2317851863b1d930d2b44ddd9618c3176143b2317851d9618ec4acc3141dd9618c38512b3b1607
  | 7, 2, 7 => 0x851d94acec61887659dd93b0c3851864adc07850ec30c5d765865a5c00851d9618ec30c5d66192b3b0c3851d90b1e147652b30cd53b1b478512b30c73765865a5c00851d96192b30c7367652b30e143b1866cde14764c3618ec4ad0b7851864add930cec379e14764c34acec6194f7765863b0c346d2b8d5e146192b30cec09cef7764ec30e144ad86705e144acec30dd961a0d7
  | 7, 2, 8 => 0x6192b30dd9724ec8c5dd96192b3b0c3850857765864acc33b012021d864acec30dc97663d77652b3b087851865d9d864acec30dd9049de7002147652b3b0ac6b1a14764c33b0d54ad047851863b12b30dd9291e144acec30d6961a0d7002144acec764c369da14618ec09d2b30ca67001864acec30c1209da14765863b0c32754078512b3b0c3105d95a5c00851d94acec30c416
  | 7, 2, 9 => 0x618ec30dd94ae14435e14765863b0874ad4b7851d94acec30d86269d2b3b0c309e1461a397002146192b764c33799863b0c38512b765d27850ec30dd94ae055cde147652b3b0ac30dac7851863b0c37652b439e143b0c3619047650e7851d96192b30c7332ddd96192b30e143b0ed77652b3b214618c36a9e147652b30d863b0377851d9618874acec33ddd96192b850c33b0e57
  | 7, 2, 10 => 0x1863b0c38512b749a14765863b12b30cca7851d9618c3174ec33de143b0c34ad0e6196978512b3b1d9618c3691e147658630c734accf7851d93b12b30d86505dd94acec30c41851767851864acec09cc32cddd9618ec30c124ac5d7764ec30c5d851865d9dd94acec0498630cac77652b30c73851865d9dd93b0c36192b851037002147652b30cd56d18006192b3b0c37263d6
  | 7, 2, 11 => 0x851863b0c37652b055e14765861cd2b30d4b74acec30dd961a145a1dd9618ec30e144ad1b7764ec30d864121446de146192b09cec30d017851864acc3764ec371e147652b3b18630c3676192b3b214724c37dde146192b3b02730df77851d9618c33b05d3cdd863b0c3851d98f5277851d9618ec30d2b3d5d2b3b0c3765868520a7851d93b0c36192b1a5e14764c31052b3b0cf7
  | 7, 2, 12 => 0x851d94acec30c41619d864acec764c3852297851d93b18630dac429dd96192b30e143b003700214765864acec2a5a14764ec1052b30d4b78512b3b027618c36b1dd96192b3b0c3850fe7851d94acc327586355e14765863b0c34ad407765863b12b30e14521e14765863b05d30d4b78512b30d863b1d97e5e144acc3764ec619b07851d93b0876192b709dd96192b3b21430e2a7
  | 7, 2, 13 => 0x851d94ac87618ec355e146192b09cec30c9d74acec30e147663d609e14618ec30dd94ad347851d930c736192b709e147652b3b0ac619ac78512b3b0c3764410e9dd9618c30492b3b16374acec30d865d9d9725e14765864acec30ca97001863b0c3851d949da14764ec6192b30cb078512b3b1d930d8669de14764ec30d86174547765863b0c30492b8d5e143b0c3765864ad187
  | 7, 2, 14 => 0x2146192b30c273b1fd77658630e143b0e3585e14764ec30c414adc27851d9618c333cec58de14618ec21dd94ae057765864acec30c12315e14764ec30c5d619c27
  | 8, 0, 0 => 0x851d9618ec30d2b175e147652b3b18630cac7002146192b3b0c309d9864acec30e14765c97851864acec30dd909de14618ec30dd94ae057851d94acc3618ec355e14764ec30d864adc27851d9618ec4acc352de147658630d2b3b0cf77652b3b0c3851865d9e144acec30dd961969700214765864acec30d9d96192b30e143b23176192b3b0c3851d98f5dd96192b3b0c3850127
  | 8, 0, 1 => 0x851d93b0c36192b411e14765864acc33b0737851d94acc3618ec6d1dd96192b30e143b0e37765864acec850c32e9e146192b30dd93b1fd7851d96192b3b0c3275e147652b3b18630dac7851d96192b3b0c3405e146192b3b1d930df77851864acec764c32cddd94acec30e1461a397851d9618ec4acc3299c00765864acec30c126851d9618c34acec58ddd9618ec30e144ae357
  | 8, 0, 2 => 0x2147652b3b0c3618417765864acec850c38a9dd9618ec30e144ad1b7851864acc3764ec371e14618ec30dd94ad0e7002147652b3b0c3105800851d9618ec30c5d600214765864acc31cda144acec30dd961a0d7851d96192b3b0c321dc00851d96192b3b0876
  | 9, 0, 0 => 0x851d96192b3b0c36
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 64
  | 6 => 64
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 50 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 50 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 578 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 128 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_128 : ∀ i, 128 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_192 : ∀ i, 192 ≤ i → i < 256 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_256 : ∀ i, 256 ≤ i → i < 320 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_320 : ∀ i, 320 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_384 : ∀ i, 384 ≤ i → i < 448 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_448 : ∀ i, 448 ≤ i → i < 512 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_512 : ∀ i, 512 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_576 : ∀ i, 576 ≤ i → i < 578 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 2 576 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 578 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 (range_split wireD_ok_all_192 wireD_ok_all_256))) (range_split (range_split wireD_ok_all_320 wireD_ok_all_384) (range_split wireD_ok_all_448 (range_split wireD_ok_all_512 wireD_ok_all_576))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 578 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 578 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f6v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f6v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f6v0 == dom_f6v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f6v0 goalM u ys) : RunD dom_f6v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f6v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_192 : ∀ i, 192 ≤ i → i < 207 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 192 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 207 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_928 : ∀ i, 928 ≤ i → i < 933 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 928 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 933 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_736 : ∀ i, 736 ≤ i → i < 743 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 736 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 743 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_32 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 32 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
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
  scr dom_f6v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_f6v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f6v0 roots_f6v0 goal_f6v0 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f6v0 goal_f6v0 := by
    have h0 : isConstB dom_f6v0 goal_f6v0 = false := by decide +kernel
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
end S_f6v0

theorem low_f6v0 : Lower dom_f6v0 roots_f6v0 goal_f6v0 10 := S_f6v0.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (77, 13), (15, 14), (30, 14), (19, 17), (19, 18), (23, 21), (53, 21), (85, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (58, 26), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (35, 33), (35, 34), (39, 37), (45, 37), (53, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (71, 69), (77, 69), (85, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (99, 97), (99, 98), (103, 101), (109, 101), (117, 101), (103, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 45, 77, 15, 30, 19, 19, 23, 53, 85, 23, 30, 27, 27, 30, 58, 30, 60, 92, 31, 61, 93, 35, 35, 39, 45, 53, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61, 67, 67, 71, 77, 85, 71, 75, 77, 75, 77, 92, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94, 122, 99, 99, 103, 109, 117, 103, 107, 109, 107, 122, 109, 124, 111, 126, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 13, 14, 14, 17, 18, 21, 21, 21, 22, 22, 25, 26, 26, 26, 28, 28, 28, 29, 29, 29, 33, 34, 37, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57, 65, 66, 69, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90, 90, 97, 98, 101, 101, 101, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x3ffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x93f2c81c
  | 7, 0, 0 => 0x93f2c81c
  | 8, 0, 0 => 0x93f2c81c
  | 9, 0, 0 => 0x93f2c81c
  | 10, 0, 0 => 0x93f2c81c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffffffffc0000009008100ffffffe000000ffffffd2810203ffea10fffd043ffea10ffffc00fa8ff23fa1fc8fa8ff23ff81fc2bcbcbc57d7af2bcbcbcfd3e7cc5cdcd9facb9675cdcd9c9fcf9ff15d5ff397afff15d5ffe0dfbff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffffffffc0000000000000ffffffc000000ffffffc0000003ffc000fff8003ffc000ffff800f00ff03f01fc0f00ff03ff01fc03c3c3c03c78f03c3c3cfc3e7cc0cccc8b8c99220cccc880ec58ab00c0dd181837700c0dde04e9d5
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1828406080807
  | 7, 0, 0 => 0x1828406080807
  | 8, 0, 0 => 0x1828406080807
  | 9, 0, 0 => 0x1828406080807
  | 10, 0, 0 => 0x1828406080807
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 53
  | 7 => 53
  | 8 => 53
  | 9 => 53
  | 10 => 53
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 106 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 106 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 7 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 7 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

def htAt (s i : Nat) : Nat := fld (HT s (i / 1024) (i / 64 % 16)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def CN : Nat → Nat
  | 7 => 9
  | 8 => 47
  | 9 => 47
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0xdefd82c1d9f421b4d5d94cefafd4c60591572fbc8d83c2a04ec8fed5397a255d11aa3835
  | 8, 0 => 0xfa3c7ba9f7554521defd82c1d9f421b4d9bead33d7c7d879d5d94cefd5766fbcd32eff1bd121be80d05f9618c49b8b14c0c81df8be074495b6d72508afd4c605ac93d171a8539c17a30598419702ad6d95d3cb0f91572fbc8d83c2a07f66e1277b8b841f77d3b6345c62630a5b7ab6dc597c434d4ec8fed54692599344ee938d3f473da13e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1756166a1241de1911aa38350715c4320403650b
  | 9, 0 => 0xfa3c7ba9f7554521defd82c1d9f421b4d9bead33d7c7d879d5d94cefd5766fbcd32eff1bd121be80d05f9618c49b8b14c0c81df8be074495b6d72508afd4c605ac93d171a8539c17a30598419702ad6d95d3cb0f91572fbc8d83c2a07f66e1277b8b841f77d3b6345c62630a5b7ab6dc597c434d4ec8fed54692599344ee938d3f473da13e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1756166a1241de1911aa38350715c4320403650b
  | _, _ => 0
def CV0 : Nat → Nat → Nat
  | 7, 0 => 0x144100000000000210000000000121000000000000000000000014110000000001511000000000006100000000000e1000000000016100
  | 8, 0 => 0x100000000000000000000000001000000000000300000000000010000000000005000000000000500000000000020000000000000000000000000400000000000000000000000001000000000000200000000000000000000016105000000000000300000000000000000000000001000000000000100000000000040000000000003000000000000300000000000030000000000002000000000000000000000000020000000000002000000001610500000000000000000000000000
  | 8, 1 => 0x100000000000050000000000002000000000000100000000000030000000000002000000000000500000000000010000000000000000000000000200000000000000000000000001000000000000500000000000010000000000002
  | 9, 0 => 0x21060000000041106000000000000100000000000000000000000001000000000000300000000000060000000000005000000000000500000000000020000000000006000000000000600000000000000000000000002000000000a10600000000000000000000000006000000010c10600000000000000000000000004000000000000100000000121060000000000005000000000000300000000000030000000000002000000000000500000000000050000000000006000000000000600000000000040000000000000
  | 9, 1 => 0x10000000000005000000000000600000000061060000000000003000000000000200000000000050000000000005000000000000000000000c810600000000000020000000000006000000000000500000000000010000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_f0v0 roots_f0v0 8 s ws hint
  | 1 => checkCutEntry dom_f1v0 roots_f1v0 8 s ws hint
  | 2 => checkCutEntry dom_f2v1 roots_f2v1 8 s ws hint
  | 3 => checkCutEntry dom_f3v1 roots_f3v1 8 s ws hint
  | 4 => checkCutEntry dom_f4v1 roots_f4v1 8 s ws hint
  | 5 => checkCutEntry dom_f5v0 roots_f5v0 9 s ws hint
  | 6 => checkCutEntry dom_f6v0 roots_f6v0 10 s ws hint
  | _ => false
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f0v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f1v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f3v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f4v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f5v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f6v0 _ hc
  · contradiction
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && (checkCutByIdx s ws (fld (CV0 s (i / 32)) 52 (i % 32)))
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hc := h.2
  all_goals exact checkCutByIdx_sound hc
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 128, roots_63.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 128, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 128 := by decide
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441187814106119171519831328549205879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (4441187814106119171519831328549205879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441187814106119171519831328549205879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (4441187814106119171519831328549205879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_97349__k11

theorem PEqualNP.Outside.V_meta_97349__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441187814106119171519831328549205879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441187814106119171519831328549205879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97349__k11.upper, PEqualNP.Outside.V_meta_97349__k11.lower⟩
