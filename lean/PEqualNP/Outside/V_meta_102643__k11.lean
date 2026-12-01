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

namespace PEqualNP.Outside.V_meta_102643__k11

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
def goal_63 : Nat := 0xfffffff0fffefff0ffffeac000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (8, 72), (9, 41), (9, 73), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 41), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (40, 41), (40, 56), (40, 104), (42, 43), (42, 46), (42, 58), (42, 106), (44, 45), (44, 46), (44, 60), (44, 108), (64, 68), (64, 72), (65, 69), (65, 73), (65, 81), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (80, 81), (80, 82), (80, 84), (80, 88), (80, 112), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 40, 40, 40, 42, 42, 42, 42, 44, 44, 44, 44, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 80, 80, 80, 80, 80, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [68, 69, 38, 70, 39, 71, 72, 41, 73, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 48, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 41, 49, 38, 50, 39, 43, 51, 38, 52, 100, 39, 45, 53, 101, 41, 56, 104, 43, 46, 58, 106, 45, 46, 60, 108, 68, 72, 69, 73, 81, 70, 74, 82, 71, 75, 83, 81, 82, 84, 88, 112, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [46331159726123, 106812251055717, 106812253152869, 40713342562343, 38531499569195, 39729795056678, 38514318389287, 73766671757395, 40782062039079, 88240777341265, 88245005198930, 6623026817318, 37529512592422, 6623951340582, 7726666100774, 7726717748262, 37530133612582, 6623464801318]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 120
  | 7 => 828
  | 8 => 746
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8853a774
  | 5, 0, 0 => 0x99b30f695b9f1e525038903e4939e485
  | 6, 0, 0 => 0x4d89d2b54d24b3264ce057234aa625c34964cebe480cff9547b08a3b479e5e4545e39e7c457088ed4528741043cec17741d605ef3fccf0523f7920fe3f1a2e593cfa6bab3c5d16373a4789fd396a598038cc286b37c87ab337816df835f9dd2b327831e1312d99a931138ac42f1c3c7f2e35f2632d614d6b2d28326a2c0d0333278381b6262599bd25c7edae25a47e28255ec6a92460e3d21dd849be1d3febac1bcf634718e9211818aa312a1785cc2a14edb21b14694a5110a7124d0e4a8c210bd4490a0aed16d30accb72a0a71f8540a2b57700860096e05a84f39054ef9f5053e3375034943130341ef3d031b873202b07f730296708e01af02f001032424
  | 6, 0, 1 => 0xfc5cc008f2ba35afeaf70f2ae31b4047d1058932d0ecb34bd013f70ecee5f783cbd57c82c31f2cc7bf8b573ebe1825f6bcaa1d0ebc8df237b217c05aa9dbdc1ca3303285a0e1dff399f1f62794abff3293f2c81c938b2c4d922df9fa91dc6f5890acb4068d1cf8dc879ef5138328aaa08178c16080f95f567a4f40c37a3ec45b78f0b56178a2289276da9efd737a98d06d7347f76adbdb9f6a8c5f4b6619eaf863f8050463c80d4562e94edd61d3f1525f8503525eacf7db5e559f905c1d8e275b3eb1e45a6aa3e959685e925876a1d2564fcf2453f646025286f4114f1ade8e
  | 7, 0, 0 => 0xaefa7b60acd28510ac810a00a5b91ee0a1e9d830a1212c409f90d9b09db6f3a097b5968096b73dc091eff7008782df608344bd90822df3f080c2367080971ea0800dc3807efe27807bdd1b207ab6b8e07788284071c4b3d065970cc0643cb7c0640bd2905f52582058df1cc0511033104fb380004f1462f04e8e55e04d8566d04d7499804d6b17d04a7a729042227a40421d5a403f5976403a9f98b03a578480341ef3d030dbb0502ff5f0a02dea859027c1df10279205f026550e2024fc069022ee226021d83c802018e80019aae2d0178fef601476d6d00eb314700d75d2200ce04c900ccf31f00bb65c600956b350090a98900745e8f0062d2d200062c87
  | 7, 0, 1 => 0x155879d8153e12e515384884150535a814694a5114205d0313ed4fc113de8f9b13d24e68139c374f137e60fa133a1f4c13159eca1309b79c12ba499612b87fbc12862d391281c8861263be2912461ab111fde1b711d04a0911aa383511627554112fcbc5112d944e111c193e10f14b6310d3d9d3109663801070c643106ef6a41065381e103259ff102e546b101212b1100c19820f90bd7b0f58d00c0f3117d10ea73b880e7574d40e70104d0e18775d0d99a1d50d975f3d0d868bed0d74677e0d6f593f0d1fecd50d08b5a00d01b7ef0cef17ff0ce818ec0cd859d90c9866010c8a7b3c0c89973d0c812f0c0c6165c10bf93dc70bd76a600b8fc6c80b1406f4
  | 7, 0, 2 => 0x21b03f39218743242110408520a43e93205c37e72040bce3200544f01fd96f641fc926271fb0c73d1f5cb62d1f1024731efa118c1ec0a6421eb8297b1ea136641e355e391e2938931dac05561d9799841d5afcdf1d491c551d3eb0951cdb9f341cbdd1d11caef1081c7962841c73c29a1c4163221c3038941be8bb741bdadf7f1bdaa6871ba01dd11b784a611b2fd16c1b1ce7181aa0c8bc1a951d821a3febd11a3f1e651a39672d19f680a119e7629319c34d2a19b23ae319a9d1ec18e49f7018d6b49518d1479c18704b84183b31c81820c5eb17c00aba177418c31761e85d1723b3fd16f2bf4a16ca765a16b40803169646e516595bce1613d96315771db5
  | 7, 0, 3 => 0x2e40da442e10aa512dd9ca922dc45c2b2dae48322d8c361e2d22b0052d0212442c834cfc2c7d948b2c7baf6f2c59e39d2c3cdf772c1ed7812c0d476d2bb981b82b0f35142aa388032a9c716a2a9953272a7ae0272a490d872983238829213bb229113d5a2909fa5228d3740b28b98070289df1f128589114285056cc283e5e3328220ab227d619af27cfb1eb27c47c6227b8ba6d278bebad2744f98a2737c1a9271e19b426ed91f826c2897726b14ecc26920265267ea53d265c2f8b2655aa1925cbca8225bdd01c2571aa73255d5751255a7379254d56a2253d977724f06c012471d6df2456907a23e2da212323c1dc228302a22264be87221bb48f21fa4c94
  | 7, 0, 4 => 0x38968dfd38717c47385ec4f53859f18b384aa19b382793973815426837d08e5637bca4703771b0673719922336640aae36519b293650efd83618997635c93e1f35b339663591c2033541eddc3532c3e6352848dc350ec7763509689734febc8f34ea8c0e346ea1cc33aebcd23365ff94335ecc363337461c33163de0329ceceb3297fdc8329789a532882f913275f9823273449a321568eb3214b0a332078a4c31fdc4b131f3991231b9428a31a73de33169985231238c22310dc55030fd6b52308bd4c53057e2203048e9402fcfc8ea2f9dc0c02f96acb82f8e4f4a2f2598632f242a862efd782c2ed585602eaf2afa2e7e0f592e7cb4e02e509c512e4bb210
  | 7, 0, 5 => 0x47aac4b5476023964758ab6d473cc6df4704479046a2c83d45d40f6f45b995de45b004e34524303a44bd332c44a61595443fbc75443738184431f84043b1afd4438e03f4435f83c94313b4ed42ecd440422a5c12421920b642157f0741fdd77b41f4aedb41e6a86c419ec1194197581f415dc61540ae1274409f98c04098d545408602324043a54f4015e48f3fc0a0a83fbea8323f97e6ff3f4fdac73f4d8cae3f4372c13ee226633ea4f62b3e6fe57b3e42d1443e387d8f3deccb693d80be043d24f3273d1f3b463c5f984a3c521d073b6addf53b2e0dc53ac083eb3a9c301a3a4a968739d6a77939d3e9ae39c07261397a255d3950c4ae38f0f03638c7d07d
  | 7, 0, 6 => 0x584a4dca57df4de05792497857708e4357424f5757401c615727aafe5721f71d57131de5569607ef5653e86855d4dbaa55a9b7ba555c234654f96c5854e541be545ee610545637935429d0c55393cb5b5390bd0852db73715257e84d51dd3fbb51a1c62b5114c1cf5112c33c50dae4f7508f226350896d9850536dd0500e4b5b4ff148494fdcc4ed4fb58a794f7e99cf4ea4f7554e8d98964e0235d04daea5124d9ca29d4d89d2b54cafe0b84c9751c04b71f19b4b6b49634b5c39ff4b1eeec94aa9c2274a51b29c4a21ac4049ea286049e0fa9e49d6674b49c8aa544996596d49707ee34941eeb24933148a4904adee48d563cb48266922480c53aa47e6d740
  | 7, 0, 7 => 0x6978aa3d69539aa7693d9e2168250f8d6804f3dc67d881af67ccc0d367b56ed26700ecb266f9d1cb66da088066d113b566ba5ba466b10c6b66a04cbf66379dbd6617dba1660ce32e65d8471065bc253e655d24d36499328964330ded6419df2663f2f5f863cfb065633aa95662d25a9a6284c62662660abd621b5bb161e79b18615273a5613950fe612d8ea96117678960b2229a6060a936604457576041696f5ff0ac115fef1d365fedb7515f2049e85f03201b5eff33d75ed074cc5dfb86285dc8a6555dbd18f05db210785cd955bf5cc7bdc55bc0102c5b27572e5b11b8c05b0f39995ac4244c5ac1380d5a65075f5a4adc1e58fca30958ac8a7a586406d3
  | 7, 0, 8 => 0x7b10210e7b0247d17aab60997a9c27587a98203a7a5212237a25018f7959b8f97953bb6b79411bd078c3ceb477c1357177a8652b77a20e15779ef8c777820d7e7722ec1a771948b976ef55e976bd45907610fcd874729c51744604bc741b8ce17408141873b13ec573a0f92f738d8fb6735f01827309a8e772d9d1b7727eee23720ea10571fc061471f3763871d9675371ccf4dd716b020b70ba3e72704a6e3c6f941cb86f75c9446f72baf16f0934d86e6dd8316e5317276e4376c36df3cc406de9b5286dceaff76d91e3f46d825a5b6d6a0c4f6bdb18136b521d4a6b3b6e906ae1aa556aaafcbe6a33389569fa493a69e1959769b636be69b624ac699f3f40
  | 7, 0, 9 => 0x8f9c33908f1260878eafafbf8e89372e8e82f2c98e8094f98dca822d8d8b219e8d42ddd28d10a0878d05739c8d0264b38bc2e3208b7cde408b7cb59f8b1698f38b0f15ca8ae1490c8a326a3f8a25138c896c40bf88894d1087e8020487d4037987b28d8386c9974c86af886786a3b7ff85b84c518562365c85513b2b84e9d85184e37ffb84c1b046849279ff84104c7883dd47ba83cd2d3f829497478249048d81a5acdd8143f48a80c8e42e80c8ab36809618728066ec7e8063227780210927801a3af27fea4d327fc5f9617fc57c687f4922b27f306f0f7f0942697ed4c8bb7e7149f97da7e1ff7c5249707c346d1b7bc1d2b07b7500047b60aa307b5aa5c6
  | 7, 0, 10 => 0xa8c08d53a8bf7841a8861fbea7dd4528a7cfbbe0a7c74887a7afeff8a7853fd3a7005c37a486eee6a46b4af9a3f0ca01a38aa5bda36d1508a3666839a3507891a3142697a27876e6a1f1870ca173d886a149c797a130c421a111bc98a106cebba0cb63fba0c6a582a0a3ae2fa08ffca0a00d58569ff33d909fb6305e9da8dc649d8b33fc9d6576ff9d2904969c4be7d49beb7a099bcc4b1b9b5d7cde9b5cedfb9afea4f19ad398449a7e29269a4a8ba69a39ee349a0f0b059989dfe8990e2fd1987610d897cfea37977f8946976e17159742a81996a5965e9634100c95ebd91395ad48ab957a502e94b8843a93f2c81c93414ad39317d9fb92197b058ffa3a11
  | 7, 0, 11 => 0xc43a7b5ac38b7919c2d712f1c274a345c1d10afdc1d0d205c13120a9c049159dc038d7bdbfb5cbf0bf8f0c81bf8e66d2bf3bb63bbf2d773bbee5ea13bd9015cabcd3a2edbcbacba5bc99967cbc3b3e78bc3896f6bb3e0978bab0dc59ba6339adb9be5685b9514824b94774e8b8bc00d0b865048eb8576a6bb7319576b6fe612bb69ea24db68bc93fb5ce4cb5b5c17c8bb58ea87ab484aca0b46bb90fb4090b42b2ea33ffb1d821a4b1baf216b132fba1b0f19f97b08ac968b0225a79afd4c605aea27384ae79f340ad883979acff7e0aacdb6218ac918191ab8c9ed1ab6db023ab021057aada201eaa86ee1aaa2751a6aa168c30a9141ce9a9075acba8e0569e
  | 7, 0, 12 => 0xfdeb6414fb5f5218fac5f3cbf9181a49f741a460f6641cc8f5d61f9df4592c81f2114f24f208df4cf01ea6daece008aeec2a257eebdda727e9cafa77e928527ee8864819e844627ae7f8e6bee4b141e4e495f1c6e2bd4a66e04ea244dfd2b026df4bfbd2dd192114db1239cfdaba2127da92ddb1da4e8238d9778045d7daa089d6d704b4d5d94cefd42ae8f1d313935fd14b3b74cf71a671cf5a476bcf0e742bce84ec67ce763ba1cdae3da8cc8457a7cc045862cb7ba471c9a6d21dc8b09d5fc74fe710c6f8420ac6c84ba6c6a83519c6859db4c65bc453c5eba6cac5c752f9c4cf80a2c4749f48c4719decc45a3856
  | 8, 0, 0 => 0xd4184630ca652c30c98ed460c76df7b0c2c66f30c2c436e0b7e551a0b669ac50a9ce4ac0a780ebe0a0bf20509c6793a09a3ae72096ffb3d0943fbe008de54660800dc3807d5c2b707b677c3075c2f200715c43206d8864f06c9779006bad77106b2b01c0692144306820fe70635c33f05ab6ed60564a122054da4640528621e0517e1d804deb48f04854f56040f32a304089e2d0403650b03e619b303d09c0d03b7863e037fdb64033246f00322261e02eb63fe02eafacf02dea85902dc1db702dbca0502d61c5902c980de02b7f01402b76b2102aea2cb028db085023b976d021acad801e9c04b0178fef601768ab20168904c0102141d010095d3002aaa10
  | 8, 0, 1 => 0x18e6435e18cbd48c1803737217d51b63175cf48f1756166a17444dc01723181816fa5eb716b63e901691b9d71660efb01650ed95162b7b2f161e799215fe681715fd9d4c15d901ff1585827e15710767156b739915598cd7152d660a151583ee1512e0b614ba1d861454950b14527a061442d34b1437ccfe1422e10c1419104113a9746713a0d198138b3b281337430a1308435312a926da12a75c8f129425101259c16a1251847d12461aeb1241de1911aa3835114834651118420910f80bf110ddd07410473bb81041ce5e10150ca10f3a1b830f2c439a0f12632b0ee8ab340e6d54710e4dbe1d0e32fed10e2ab6fd0e15cce70df5bf9b0defaaa20dc6d3e2
  | 8, 0, 2 => 0x27ad0268276fb2fb26ddaade26dcfbae268ec42c268a3f53266a59e22668e68f266450a326296d3a260b0c3025daae3625a687a82581b7d72577d10324ee3e6824c108ce24bc570d24bb817424956aaf248e050d23bd170323b82a8f2332ccc822f7c21b229c3a7621da44e021b2ed8b218ac3602154ae3e2148efc82112e16020f043e820bd085a2060f75f205c46b3202e08b01fda8b651fc764931fc006cb1f8aecd01f12e8651ee029911e6933a71dc932111d84fac61d5b13751cbc9ba11ca9a8741c2ed5a11c1ed3891bdaa6871ba532061b77c9541b4254d31aeef4731a96b13219ff83a319ae5d4c19a4387a1937195d193058b3191b8cb31914432d
  | 8, 0, 3 => 0x3650efd8361a77b135863663355b3aab3532c3e63519f87c3519541b350ec77634c6292334a7ee0e348e952133f51d473388299a336dde3f333814533336192732a9eced32a97a7f329d74303216e14831a17bd4305b635a300e1d212f16a1f32f013f562ee2db502ec17cb72ea8a5392e9ca0882e99737a2e897d552e823b4c2e7e0f592e63d5782e3b84402d8c361e2d51a29f2d22b0052cc5843f2cba46602c7ef51c2c7d948b2c0d476d2b9b85722b6e7f0e2af2455b2ada5f492ad939f02a8a4f0c2a83b6552a4b418a2a0824ed2a04ca4229f582fb293706d22936cdda2901db4728d3f0a728cf81a5285348c62800646c27f6251c27cfb1eb27bf0f62
  | 8, 0, 4 => 0x45fef35a45e9e9de45e29c4345c2cc4b44f05c5844eefae844ee938d44e3d93044bd332c44982e3944221c4042ffad2042d6868342ac879f42651bd44252fb2d4234833441e6a86c41d03bff41bf669b413d9bd440ae1274406475ac403dd541400b2bce400860c03fefa53b3f5d48273f4c0e493f473da13f4306ce3f282ecd3ef827de3ee226633e90b1373e7f8e113e7f8c7d3e628a893e5da76b3dd90faf3d03d7dd3cb6ae303c8a0aae3c8857383c23007c3bbeb4ae3ba7d3433b58b66c3a43c70639e74fa339a63f4c399d1f31397a255d393bc9f4393aaea73936bb8638b6ac54386cbd76379a84e037609ddc36ff42a136b848f536ac83c13661bad8
  | 8, 0, 5 => 0x573ab4555727aafe56477c6755cef94555b59862557f489255613e35555c234654b8bb515460ed8754609cf05414825253f1aa2753bbbf2d5393cb5b5390bd08535e873a532ddfd552a927185274d56c521b2eb2520c64d851d8e42651b744f2519a3406518c4d5351849b6351757d6f515b7a8050e66f344fb251044f7ff1934f3491e24ed92e994eca08084e7e1cef4e0a7b6e4ddaf9584dcca7084dc6c7414d8da3c44d801d484d171dca4cc8f7374c7080394be28b314b1eeec94a5e18d94a3ddcf04a1f2c404a04bea349b2ad8e498a43ab497de28c49707ee34910a6fb48fc4905488cf58247fd523947b12b9a4758ab6d4740013f46a2c83d466c4cf5
  | 8, 0, 6 => 0x6ab3c6966ab397556aaafcbe6aa09a556a5034856a3c525c69f189f569b984276987252968f2c18f688f1372688bed2e6805c5e067dabcfa67426c69672df75866f9d1cb66da0880664f7b3965800aac65146ca16507b920644a5e96643a640f642b574f63cb3b4a638ea1d66347cf3f6329d2d06284c6266274577c62433f60620eef2061e0fbe060d091766086997c6012f0585fd1c9f85f6c72375f43d1925f2049e85e4ae21a5ddbcefa5d8f9ce25d850e475c64701a5c62630a5c5e82495bc0102c5bacd5c45b7ab6dc5b039c385af4092a5a40a70d5a3b9e4f59aacdff597c434d597bf86c596058fb594f6788593c9b3d58be316058b26883586406d3
  | 8, 0, 7 => 0x7fc5f9617f66e1277f167e787ed558357eb197907e634a217dbb6c6a7da7e1ff7d919a2f7d84f1d57d4f35ba7d3f3b3f7d3b6d777cf5e2417c4c8e167c498c377b8b841f7b68e6a77b60aa307afdccfd7a9d06c57a5212237a4e2f5b79af7039799fc680799353de78ef4fb678dd7b4e78b65c5c784460f377d3b63476a91bc17677756e765cbcf276406ec375d572f475d0367e755e4136751a0d96750cb53a74fd024774f1a19d7498e45f73781e1972804eb471ad5bc1712ee14f70ecdcf270b744b67082cca76fcd3f616f0310066eba773a6eb3a8b46e8fd2ea6e6e5f766daf3c5c6d825a5b6c70d3df6bfdc3fe6bfb07ac6bdb18136aed829d6ac49492
  | 8, 0, 8 => 0x963e4c9e950d8683950b2288949b024f93fa54f093f2c81c93c7b52293af5e5c9283b3be923fa74e9237a047923333f0904ca67590045c3a9001bf398ecfb2228eb720d78e79b14c8d523e618d10a0878cd7a6488ccedadb8c64ca908c64955f8c4827bd8bf59fc48bda69128ba8622b8b8c8bc78a9c72a58a77d89a893d667c8901fd3788894d1088266fdd8770f20586e0b18286d518608618eb2885e721cd85deff3c858743b885530208851eac4084cd344b84c1b04684920acf844f4280842aca8c83d1bea182cf51f182acae5f82872afb8227961381e855ba81c1873f818177b28180d3498088b76c80787b698077360a800d528f7ff4d7ec7fea4d32
  | 8, 0, 9 => 0xb2f27536b269517ab1b5c8f8b1b491c9b18e7070b131e852b0225a79afd4c605af934f46af611268aef2edabaea3a6eeaea27384ae8d46c6ad21c9d7acd9c438ac9d2173ac93d171ac6c3c91ac69b1efab90793aab8d2616ab7c1823ab021057aa86ee1aaa7d37dbaa3e35e8aa349f0aaa054542a8fb831da8f0a556a8539c17a841bf25a797c631a7659531a6735546a4da64c4a366ef7ea3059841a2d8cdcda2267fc0a1b56c39a1b09ccfa17c1074a0e658b49fac569e9f679da79eb3c21b9e96d8a89e48e7dd9d6576ff9d613baf9cdca2629b62c8209b48df109afea4f19a00492898fa2a6798a979c0984c14789807ea7c9803a61a976d820896f2c95b
  | 8, 0, 10 => 0xd6c6766bd5d94cefd57d158dd3ae5b39d32eff1bd2c46212d27764b4d22c4d23d121be80d1030017d0a0d847d011ac4dcf11871ece1b9945cdf635b5cd167a8ccd0fb786cd0609a4cc17b2becc0f3ac8ca45e220ca06168bc922bd84c903c7c0c875cf5ac741b3c4c6d16af3c6c97de9c62616c4c45a3856c414ef5dc2c53a79c2a720c7c28ceee7c1ebfaebc14cbec9c0c81df8bea31826bdd50fccbd7c8c4bbd7208f2bd2ce596bcdd73abbc34b42ebc0d505fbbce2428bb907fc8bb72fa8cbb6bac35baff3c3bba85a029ba4f3b00b9c75bb9b9c5c453b9102685b8b827fbb78353d3b7319576b6d72508b62197c2b5f46b9eb5016dadb4b08949b3285238
  | 8, 0, 11 => 0xff39dd78fd5c81fbfd1e5140fa860f1cf9c1bb4df8569dd9f854fd5ef79e93aef76c0a37f7554521f6641cc8f62eed25f5e68b79f5d61f9df5a0ab1cf505fe05f39b169cf0e63fa5f0834d9cef084eaaee7a5644ee54f5afee3a3cc0ecfc567dec3d5de6ec2a257eeaad708eea75f0cee820ce44e7b29073e68d5101e44e1f80e2a7803ae0e013addd3a4f2ddb861a7dda92ddb1da19d323d9fb37fbd8d80c1fd74533b6d733b366
  | 9, 0, 0 => 0xf7554521ecfc567dd5d94cefd32eff1bd121be80cf11871eca45e220c0c81df8baff3c3bb6d72508afd4c605ad21c9d7ac93d171a8539c17a305984193f2c81c7f66e1277b8b841f77d3b6347082cca75c62630a5b7ab6dc597c434d46a2c83d44ee938d3f473da13e90b1373b58b66c397a255d2c7ef51c2a8a4f0c23b82a8f1756166a1241de1911aa38350715c4320403650b
  | 10, 0, 0 => 0x93f2c81c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff000000ff00ff00ff000000ff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000555555555555555555555555000000003333333300000000ffffffff00000000333333330000000033333333000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000555555555555555500000000000000003333333333333333000000000000000000ff00ff00ff00ff00000000000000000000ffffffffffff00000000000000000000ffff0000ffff000000000000000000000000ffffffff
  | 0, 1 => 0x555555005555550055555500555555005500ff005500ff005500ff005500ff00550055005500550055005500550055003f003f003f003f003f003f003f003f00333333003333330033333300333333003300ff003300ff003300ff003300ff0033003300330033333333333333333300330033003300330033003300330033000f00ff000f00ff000f00ff000f00ff000f000f000f000f00ff00ff00ff00ff000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffffffff00000000000000000000ffffffff00000000ffffffff00000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaaaaaaaaaa000055ff000055ff000055ff000055ff0000555500005555000055550000555500003f3f00003f3f00003f3f00003f3f000033333333333300003333333333330000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f000f000f000f00ff00ff00ff00ff000c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a050505050505050505050505050505050303333303033333030333330303333303030f0f03030f0f03030f0f03030f0f030303030303030333333333333333330303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff000000000000000000ff00ff00000000ffffffff0000000000ff00ff0000000000ff00ff0000000000ff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f000f000f000f000f000cc00cc00cc00cccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa00aa00aa00aa
  | 0, 3 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff3333ffff3333ffff3333ffff3333ffff3333cccc3333cccc3333cccc3333cccc33333f3f33333f3f33333f3f33333f3f33333333ffffffff33333333ffffffff3333333333333333cccccccccccccccc33333333333333333f3f3f3f3f3f3f3f333333333333333333333333ffffffff333333333333333333333333333333333333333333333333303030303030303033333333333333330000000000000000333333333333000033333333333300003333333300000000ffffffff00000000333333330000000033333333000000003333000033330000333300003333000033003300330033003300330033003300303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2222aaaa2222aaaa2222aaaa2222aaaa151515151515151515151515151515151111555511115555111155551111555511111111111111113333333333333333111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff00f0fffff0f0fffff0f0fffff0f0fffff0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 0, 4 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a00099999999999999999999999999999999888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000888800008888000088880000888800008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55ff000055ff000055ff000055ff000055555555aaaaaaaa55555555aaaaaaaa555555555555ffff555555555555ffff5555555555555555ffffffffffffffff55555555555555555555555555555555555555555555555555555555000000005555555555555555000000000000000055555500555555005555550055555500555500005555000055550000555500005500ff005500ff005500ff005500ff00550055005500550055005500550055005050f0f05050f0f05050f0f05050f0f0505050505050505050505050505050504444444444444444cccccccccccccccc44444444444444444444444444444444
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa22222222aaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa00000000aaaaaaaa00000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa00ffffaa00ffffaa00ffffaa00ffffaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000
  | 0, 6 => 0xcccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc00cc00cc00cc00cc00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333333333333333bbbb3333bbbb3333bbbb3333bbbb3333bb33bb33bb33bb33bb33bb33bb33bb33afafafafafafafafafafafafafafafafafaf0f0fafaf0f0fafaf0f0fafaf0f0faf00af00af00af00af00af00af00af00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 0, 7 => 0xccccffffccccffffccccccccccccccccccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffcccccccceeeeeeeecccccccceeeeeeeeccccccccccccccccffffffffffffffffccccccccccccccccffffccccffffccccccccccccccccccccccccccccffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000cccccccccccccccccccccccccc00cc00cccccccccccccccccccccccc00000000ccccccccccccccccccccc0c0ccccc0c0ccccccccccccccccc8c8c8c8c8c8c8c8ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c000000000cccccccccccccccc0000cccc0000cccccccccccccccccccc0000000000000000cccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000cccccccccccc0000cccccccc00000000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc44444444cccccccc44444444cccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc00cc00cccccccccc00cc00cccccccccc00000000cccccccc00000000cccccccc000000000000000000000000ccccccc0ccccccc0ccccccc0ccccccc0cccccc00cccccc00cccccc00cccccc00ccccc8c0ccccc8c0ccccc8c0ccccc8c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc0c0cccc0000cccc8888cccc8888cccc8888cccc8888
  | 0, 8 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeee00000000eeeeeeee00000000eeeeeecceeeeeecceeeeeecceeeeeecceeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccceeeecccceeeecccceeeecccccccccccccccccccceeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee0000eeee0000eeee0000eeee0000eecceecceecceecceecceecceecceecceecceac0eecceac0eecceac0eecceac0eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ee00ee00ee00ee00ececececececececececececececececececececececececcccccccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeaeac0eaeaeac0eaeaeac0eaeaeac0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaddddddddddddddddddddddddddddddddcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccfcfcfcfcccccccccfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcccfcccfcccfcccfcccfcccfcccfcccececececececececececececececececcffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffff
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f0f0f0f000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeecccceeeeeeeeeeeeeeeeeecceecceecceecceeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 0, 10 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafafafaf0fafafaf0fafafaf0fafafaf0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaeaeafafaeaeafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaafafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faaafaaafaaafaaaaaaaaaaaaaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f33333333333333333f0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 11 => 0xff00ff00ff00ff00aa00aa0000000000ff00ff00ff00ff000000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00f000f000ff00ff00f000f000ff00ff000f000f00ff00ff000f000f00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff000000ff000000ff000000fefefefefefefefeccccccccccccccccfefeccccfefeccccfefeccccfefeccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccfcfcccccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccccccccccccccccccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ccccc0c0ccccc0c0fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccccccccccccccccccfcfcccccccccccccfcfcccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfcccccccfcccccccfcccccccfcccccccfafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaeaeaeaeaeaeaeaea
  | 0, 12 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaa00000000ffaaffaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ffaaff00ff00ff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaa00ffaaaa00ffaaaa00ffaaaa00ffa0ff00ffa0ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff88ff88ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff555555ff555555ff555555ff555555ff50ff50ff50ff50ff50ff50ff50ff50ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff333333333333333333ff333333ff333333ff333333ff333333ff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ffffff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 13 => 0xfff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff000000000fff0fff000000000fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ff00fff0ff00fff0ff00fff0ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeccccccccccccccccffeeff00ffeeff00ffeeff00ffeeff00ffeeccccffeeccccffeeccccffeeccccffeeaaaaffeeaaaaffeeaaaaffeeaaaaffccffccffccffccffccffccffccffccffccffccffccffccffccccccffccccccffccffccffccffcceecceecceecceeccffccffccffccffccccccccccccccccccffccffccff00ff00ffccffccff00ff00ffccffccccccccccccccccccccccccccffccffcc00000000ffccffcc00000000ffccff00ffccff00ffccff00ffccff00ffccccccffccccccffccccccffccccccffccccccccccccccffccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ffc0ff00ff00ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaffaaaaaa
  | 0, 14 => 0xffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000cccc0000cccc0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000eeee0000ffff0000eeee0000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff00000f0f0000ffff00000f0f0000ffff00000000ffffffff00000000ffffffff000000000000ffffffffffffffffffff000000000000ffffffff00000000ffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcff00fffcff00fffcff00fffcff00fffcf0f0fffcf0f0fffcf0f0fffcf0f0fffcccccfffcccccfffcccccfffcccccfffafffafffafffafffafffafffafffafffafffafffafffaaaaaaaaaaaaaaaaafffaff00fffaff00fffaff00fffaff00fffaaaaafffaaaaafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00fff0ff00fff0fff0fff0fff0ffc0ffc0ffc0ffc0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0faf0faf0faf0faf0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000
  | 0, 15 => 0xffffccccfcfcccccffffccccfcfcccccffffccccccccccccffffccccccccccccffffcccc00000000ffffcccc00000000ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaaaafafaaaaaffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffff0000ffff0000ffffa000ffffa000ffffa000ffffa000ffff8888ffff8888ffff8888ffff8888ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555ffff3333ffff3333ffff3333ffff3333ffff333333333333ffff333333333333ffff0f0fffff0f0fffff0f0fffff0f0fffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffffffffffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000
  | 1, 0 => 0xffffffc0ffffffc0ffffffc0ffffffc0ffffffaaffffffaaffffffaaffffffaaffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffaa00ffffaa00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ffccff00ffffff00ffccff00ffffff00ffaaff00ffffff00ffaaff00ffffff00ff00ff00ffffff00ff00ff00ffffff0000000000ffffff0000000000fffffafafafafafafffffafafafafafafffffafa00000000fffffafa00000000fffffaf0fffffaf0fffffaf0fffffaf0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffffc0c0ffffc0c0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f00000000000000000fffff0f0fff0f0f0fffff0f0fff0f0f0fffff0f0fefef0f0ffffc0c0eeeec0c0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff000fffff000fffff000fffff000fffff000fffff000ffff0000ffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeee00000000ffffeeee00000000ffffccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccccccccccccccccccffffccccffffcccc0000000000000000ffffccccffff0000ffffccccffff0000
  | 1, 1 => 0xffffffffcccc0000ffffffffcccc0000ffffffffcccc0000ffffffff00000000ffffffffc0c0c0c0ffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaa00aa00ffffffffaa00aa00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff33333333ffffffff33333333ffffffff333333333333333333333333ffffffff0f0f0f0fffffffff0f0f0f0fffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff00000000ffffffff00000000ffffffffffffffffffffffff00000000ffffffff00000000ffffffff00000000ffff000000000000ffffffff00000000ff00ff0000000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0ffff0000ffff0000fffffff0fffffff00000000000000000fffffff000000000fffffff000000000ffffffccffffffccffffffccffffffcc
  | 1, 2 => 0xffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffccccffffffffffffccccffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0fffffffffff0fff0ffffffff00000000ffffffffffccffccffffffff00000000ffffffffffccffccccccccccccccccccffffffffffaaffaaffffffffffaaffaaffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffff000000ffffffff00000000fffffffffcfcfcfcffffffff00000000fffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f00000fffffffff0f00000fffffffff000f000fffffffff000f000fffffffff000f000ffffffff00000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeffffffff00000000ffffffffeeeeeeeeccccccccccccccccffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000
  | 1, 3 => 0xffffffffffffffffffffff00ffffff00ffffffffffffffffffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff00000000000000fffffffffffffffffafafafafafafafafffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f00000f0f00000fffffffffffffffff000f000f000f000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c000000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa000000000000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff8888888800000000ffffffffffffffff5555555555555555ffffffffffffffff3333333333333333ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffff
  | 1, 4 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffccccccccffffffffffffffffffffffff00000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff001fffc0003fff8003ffff07ffffffffc00000007fffffff07ff001fffc00000000003f000fffffffffffffffffffffff000ffffffffffc000000000000000ffff0000003ffffffffffff000ffff0000000000000000000000f8000000003fffffff8000000000000000003fffc0007ffc000000000000003fc03fc07f03f00007e00000003c3c3c3c78e3c000071c001e39b333333366db2000071c0000003333333366db2000f8e3ffe1c64ccccccc9924d000f81f0000003ffffffffffff000f81f00000003c3c3c3871c3000ffff0000003ffffffffffff000ffff000000003fc03f80fc0000ffff00000000003fff8003f00007ff000000000000007ffff0000000fffffffffffffffffff0000000ffffffc00000000000000000000000003fffffff800000000000ffe0003fffc0007ffc00000000f01fc03fc03fc07f03f00000000f003e3c3c3c3c78e3c0000000ffe1c64ccccccc9924d0000000f0ffc1c3c3c3c3871c30000000001fffc0003fff8003f0000000fffffffffffffffffff0000000ffffffc00000007ffff00000000000003ffffffffffff
  | 0, 1 => 0x1c7f8e3ffe1c640000ccc9924dfffffff001fffc0000ccc8003f1c7f8e30001c640000ccc8000dfffffff001fffc00003ff8000303ff81ff0ffc1c00003c3871c3fffffff001fffc00003c38003f03ff81ff0ffc1c3c3c3c3871c303ff81f001fc1c00003c380003fffffff001fffc000003f8003ffffffff001fffc0003fff8003ffffffff00003fc000003f80000fffffffffffffffffffffffffffffffff0000000000000000000ffff800ffffffffffffff80000fff07ffffffffffffffffffffffff07ff0000003fffffff80000fff07ffffffffffffffffffffffff07ffffffffc00000007fffffff07ffffffffc000000000000fff07ff0000000000000000000fff0000ffffffc0000000000000000000ffe0003fffc0007ffc00000000ffe000000000007ffc00000000f01fc0000000007f03ffc007e00f003e0000000078e3ce38071c001e39b333333366db2fff07ffffffffc00000001927f1c700e3ffe1c6400000001924dfff07ffffffffc000000007fc303ff81ff0ffc1c3c3c3c3871c303f001ff0ffc1c0000000071c3fff07ff0fe03fc000000000fc0
  | 0, 2 => 0xfffffff0fe03fc03fc03f80fc0fffffff00000000000000000000000000ffe0003fffc0007ffc0fc007e00f003e3c3c3c3c78e3cfc007e00f003e003c003c00e00e38071c001e398033003366db2e38071c0000398033003300d801c7f8e30fe006400cc00c8024003ff81ff0ffc1c003c003871c3fffffff0fe03fc003c00380fc003ff81ff0ffc1c3c3c3c3871c303ff81f00e001c003c003801c0fffffffffffffc0003fffffffffffffff001fffffffffffffffffffffffffffffffffffffffffffffffffffe0003fffc0007ffc0fffffffffffffccccffff9927ffffffff001fffffffffffffffffffffff001fffc0003fff8003ffffffff001fffc000000000000fffffff001e398000333300032fffffff0000000000000000000fff0000ffffffc000000000000fff0000001fffc000000000000000f8000000003fffffff80000000f80000000000003fff800000000000f01fc000003fc07f03f0000000001fc000003fc00003ffc007e00f003e3c3c3c3c78e3cfc007e000003e00003c3c0003ce38071c001e398000333366db2e38071c001e398000333300032
  | 0, 3 => 0xfffffffffffffc3ffc3ff87fc30000000ffe00003ffc00007fc0fc007e0ff1ffe03fc03fc07e03ffffffff0ffffc3c3ffff871fffffffffffffffc3c3c3c3ffffffc0ffe00f003e03c3c3c3f8e3cfffffffffffffc3c3c3c387fc303ffffff0ffc1fffffffffffff03ff81f0f003e3c3c3c3c78e3c03ff81fffffffc3ffc3ff87fc303ff81ff0ffc1fffffffffffff03ff81ff0ffc1c3c3c3c3871c303ff81ff01fc003c003c00700303ff81f000000000000000000003ff800f0ffc1c3c3c3c38000003f0000ffffffc00000000000003f0000f0ffc1c000000000000000f80000000003c3c3c3800000000000f0e00003c3c000071c00000000f01fc003c003c007003e38071c001e398333033306d82e38071c001e398303030366db21c7f8e3ffe1c640ccc0cc812411c7f8e3ffe1c640c0c0c09924d007f803f0ffc1c3c3c3c3871c3007f803f0e1c040c0c0c081041fffffff0fffffc03fffff80fff00000000fffc0003fffc000ffffffffffffffffc03fc03ffffff000f800f01fc0003fc03fff03ffffffff0fe03fffffffffffffffff00000fe03fffc03fc07f03f
  | 0, 4 => 0xe000700001e383330333066c321c7f8e30ffe06730cf30ce62720000000001e003300330066032000000000000000000000000000000000001e0000000000000000000000000000330033000000000000000000003300000066000e07ff03f0e1f870f0f0f0e1c71e0007000000383030303060c30e0007000000000000000000000e000000000038000000000000000000000000003030303000000000000000000030003000600301fff8ffffffc7cfcfcfcf9f3cf1f800fc0f1e078f0f0f0f1e38efffffffffe1ffccffccff99fcde38071cf001f98cf30cf319d8d000f8000000000cccffff800001c7071cffe1c67333333366db21c7ffffffe1c64cccccccfffff1c7f8e3fffffffffffffffffff1c7f8e3ffe1c64ccccccc9924d1c7f8e3ffe1c640000000000001c7f8e30000000000000000000000f800ffe0000ccccccc99240000f8000000000ccccccc800000000000ffe0000cccc0007ffc00000000ffe0000cccc000192400000000f01fc00cc00cc07f03f0000000f001c00cc00cc01900d1c000e00f003e3c3c3c3c78e3c1c000e00f00060c0c0c0c1820c
  | 0, 5 => 0xe38071c001e39b030303060c30e38071c001e398000000000000e38071c0000003333333300000e38071c001e003333330066db2e38071c0000003333000066d80e38071c001e003300330066032e38071c0000383030303060c30e38071cffe1c64ccccccc9924de38071c001e398000000066db2e38071c0000000000000000000e380000001e39b333333366d80e380000001e39b333333366032e380000001e39b333333300000e380000001e39b300330066032e380700001e39b030303060c30e38f8e3001e398ccccccc9924de38001c001e398303030306182e38071c001e398033003300d80e380000001e398000000000000e0007000000383333333366db000000000000003333333366d8000000000000003333000066d800000000001e39b333333366db20000000000000333333330000000000000000000000000000000000000000000000000000000000000000001e003333330066db2e0007000000383333303066db0fff07fffffffff33300007ffff000071c0000003333333366db200000000000003333000066d8000000000000000000000000000
  | 0, 6 => 0x3f001ff0ffc1fc3c3c3c071c300000000000003c3c3c3c0000000000000f00003c3c000078e00e0007000000383c303c3078c3c1c000e00f00063c0c3c0c7823c03ff81f00e001fc03fc03f81fcfffffff001ffffc003ffff803ffc007e000003e3c003c3c7803c00007e00000003c3c3c3c78e3c00000000000003c003c007803c0000000000000000000000000000000000000003c003c0000000e3fff1ff0fff9f3f3f3f3e7df3e3fff1ff0ffc1c3c3c3c3871c303ff81ff0ffc1f3f3f3f3871c303ff81ff0ffc1f3f3c3c3e7dc3fffffff0ffe3ff33ff33fe6ff2fffffff0fe03ff33ff33f80fc000000000fe000333fc00066fc0ff807fc001e3fb3333f3f66dbefff07ff001e39b333333366db2fff07ff001ffff333333366dbfe38ffff001e39bffffffffffffe38071c001e39bffff3337fff2e38071c001e39bff33ff37fdbfe3807fc001e39bf3f3f3f7efbee3807ff001e39b33333337ffffe38071cfffffffffffffffffffe38071c001e39bfffffffe6db2e38071c001ffff3333fffe6dbfe38071c001e39b333333366db2e38071c001e39b333000066d80
  | 0, 7 => 0xfff07ff0f003e3c3c3c3c78e3cfc0ffff0f003e3fffffffffffffc0ffff0000003fffffffffffffc007fc0f003e3f3f3f3f7efbefc007e0ffffffffffffffffffffc007e00f003e3ffffffff8e3cfc007e00f003e3fffffffffffffc007e00f003e3c3c3c3c78e3cfc007e00f003e3c3c3c3c00000fc007e00f003e3c3c000078e00fc007e00f003e0000000000000fc007e00000003c3c3c3c7803cfc007e00000383c303c3078c3cfc007e00000003c003c007803cfc007e00000000000000000000fc007e00f003e0000000078e3cfc007e00000000000000000000fc007000f003e3c3c3c3c60c30fc000000f003e3c3c3c3c00000fc000000f003e0000000000000fc000000f003e3c003c007803cfc000e00f003e0c0c0c0c1820cfc007e00f003e003c003c00e00fc007e00f003e00003c3c0003cfc000000f003e0000000000000fc00000000000000000000000000000000f00003c3c3c3c78e3c00000000f00003c3c3c3c78e0000000000000003c3c3c3c78c3c00000000000003c3c3c3c7803c00000000000003c3c3c3c00000e0007000000383c3c3c3c60c30
  | 0, 8 => 0xff807fc0000000000000000000ff8071c0f1e3fb333333366db2ff8071c0f003e0000000000000ff8071c001e39b333333366db2ff800000f1e3f8000000000000fc007e00f003e3f3f3f3f7efbce38071c001e39bf3f3f3f7edbefc007e00f003e3f3f3f3f78e3cfc007e00f003e3c3c3c3c78e3cfc007e00f003e3c3c3c3c78e3ce38071c001e39bf3f3f3f66db200000000000003f3f3f3f00000fc007e00f003e3f3f3c3c7efbc00000000000003f3f3c3c7edbce38071c001e39bf3f333366db200000000f00003f3f00007ef80fc007e00f1e3e3f3c3f3c7ee3efc007e00f003e3c3c3c3c78e3ce38071c001e39bf333f337edbee38071c001e39b333333366db2e38071c001e39b333333366db200000000000003f333f337edbce38071c001e39bf333f3366db2e38071c001e39bf3333337edb2fc7ffe3ffe1fe7cfcfcfcf9e7dfffffff0fe03ffc3ffc3ff8ffcfff07e00fe03ffc3c3c3c78e3cfffffff0fe03ffc3ffc3f80fc0fc007e00fe03e3c3ffc3c78ffcff807fc0f003fbc3f3c3f78fbcfffffff0f1ffffc3c3ffff8e3ffff07fffffffffc3c3c3c7ffff
  | 0, 9 => 0x3fc03fc07803c00000000000003fc03fc0000000000000f000003fc03c007f03c0000000f000003fc000007f00000000000000003c003c007803c00000000fe03fc03fc03f80fc00000000f01fc0000000007f03f000000000000000000000000000000000f01fc03c003c007803c0000000f01fc033003300660320000000f01fc000003fc00003f0000000f01fc000000000000000000000f000003fc03fc07f00000000000000003fc03fc07803c0000000001e003fc03fc066032fff07ff0fe03fffc03fc000fc000000000000003fc03fc00000000000000000000000000000000000000000000000000000000000000000f000003fc03c007f03c0000000f01e003fc033007f032ffffffff0003fffc0003fff0000000000f000003fc000007f000000000000000000000000000000000000f00000000000000000000000000000003fc0000000000ff807fc0f1e3fbf3f3f3f7efbeff807fc0f003e3f3f3f3f78e3cff807fc0f003e3f3f3c3c7efbcff807fc001e39bf333f337edbeff807fc0f003e3c3c3c3c78e3cff807fc001e39b333333366db2
  | 0, 10 => 0xe38071c001e39b333333366db2e38071c0000000000000000000e380000f01ff9bfc03fc07f03fe38071cf01ff9b333333366db20000000f01fc03ff33ff37fdbf0000000f01fc03ff33ff37f03f0000000f01fc03fc03fc07f03f0000000f01fc03fc03fc07f03fe38071c001e39bff33ff37edbee38071c001e39bff33ff366db2e38071c001e39b333333366db200000000000003ff33ff3000000000000f01fc03ff33fc07fdbfe38071c001e39b333333366db20000000f000003ff300007fd800000000f01fc03ff03ff07f03f1c7f8e3ffffc67fccffccff27f03ff81ff0ffc1c3c3c3c3871c3ffffffff01fffffc03fffff03ffffffff001fffc0003fff8003ffff07ffffffffffc03fc07fffffff07ffffffffc00000007ffff000fffff01fc03ffffffffffff000ffff0000003ffffffffffff0000000fffffffffffffffffff0000000f01fc03fffffffff03f0000000f01fc03fc03fc07f03f0000000f01fc03fc03fc0000000000000f01fc03fc000007f0000000000f01fc03c003c007803c0000000f01fc033003300660320000000f01fc00000000000000
  | 0, 11 => 0xffe0003fffc000000000000000ffe0003fc000007f0000000000ffe000003fc00000fc0000ffffffe00000003fff8003f0000000ffe00000000000000000000000000000000000000000000000000000003fffc00066d8000000000000003fffc00000000ff807fc0f003e3c3c3c3c78e3cfc007e00f003e3fff3fff78e3cfc007e0ff1ffe3ffc3ffc7fe3ffc007e00f003e3ffc3ffc78e3cfc007e0f01fc03fc03fc07f03ffc007e00f003e3c3c3c3c78e3cfc007e00000000000000000000fc007e0ff1ffe3c3c3c3c78e3cfc007e00f003e3c3c3c3c78e3c0000000f01fc03ffc3ffc7f03f00000000000003c3c3c3c7803cfc007e00f003e3ffc3ffc78e3cfc007e00f003e3c3c3c3c78e3cfc007e00f003e3c3c3c3c78e3c00000000000003ffc3ffc000000000000ff1fc03ffc3fc07fe3f0000000f01fc03fc03fc07f03ffc007e0ff003e3ffc3c3c7fe3cfc007e00f003e3ffc3c3c78e3ce38071cf01ff9bff33ff37fdbfe38071cf01fc03fc03fc07f03fe38071c001e39bf333f337edbe
  | 0, 12 => 0xe38071cffe0003fffc0007ffc0e38071c001e39b333333366db2e38071c0000000000000000000e380000fffe39bfffc0007ffc0e380000fffe3980000000000000000000ffe0003ffff3337ffc00000000ffe0003fffc0007ffc00000000ffe0003fffc0007ffc0e38071c001e39bffff33366db200000000000003ffff33366d800000000ffe0003ffff3007ffc0e000700ffe0383ffff0307fff00000000ffe0003ffff0007fff01c7f8e3ffe1c67fffccccfffcd1c7f8e3ffe1c67fffcccc9924d0000000ffe1c03fffccc07ffcd03ff81fffffc1ffffc3c3fffc303ff81ff0ffc1c3c3c3c3871c303ff81ff0ffc1ffffc3c3871c3fffffff0fe03fffffc03f80fc0fff07ffffffffffffc0007ffff0000000ffe0003fffffc07ffff0000000fffffffffffffffffff0000000ffe0003ffffffffffc00000000ffe1c67fffccccfffcd0000000ffe0003ffffffffffff0000000ffe0003fffc0007ffc00000000ffe000000000000000000000000000003fffc0000000000000000f00003f3f00007ef8000000000f00003c3c000078e0000000000000003333000066d80
  | 0, 13 => 0xffffc03fffc0007ffc00000000ffe0003fffc0007ffc00000000ffffc03fc03fc07f03f0000000ffffc000000000000000000000ffe0003fffffc07fffc0000000ffe0003fffffc07ffc00000000f01fc03fffffc07f03f0000000f01fc03fc03fc07f03f0000000f01fc03fc03fc07f03f00000000000003fffffc000000ff807fcfffe3fbfffff3f7fffeff807fc0f003e3c3c3c3c78e3c0000000ffe0003fffff3f7ffc0fc007e00f003e3fffff3f78e3ce38071c001e39bfffff3f66db2fc007e0ffe03e3ffffc3c7fffcfc007e00f003e3ffffc3c78e3cfc007e00f003e3f3f3c3c7efbcfc007e00f003e3c3c3c3c78e3cfc00000ffe03e3fffc0007ffc0fc007e00f003e3c3c3c3c78e3cfc00000ffe03e00000000000000000000ffe0003ffffc3c7ffc0fc007e00f003e3ffffc3c78e3cfc007e00f003e3c3c3c3c78e3c00000000000003ffffc3c000000000000ffe0003ffffc007fffc0000000ffe0003fffc0007ffc00000000ffe0003fffc0007ffc00000000ffe0003ffffc007ffc0e38071cfffe39bffff3337fff2e38071c001e39bffff33366db2
  | 0, 14 => 0xf8000000003c3c3c3c00000000f8000000000000000000000000f8000000003fffc00000000000f8000000003c3c3c3c00000000f800ffffffc00000007ffff000f800000000000000000000000000000000003fffc0000000000000000000003fc03fc00000000000000000003f3f3f3f0000000000000000003c3c3c3c0000000000000000003333333300000000f800000000003fc03f8000000007ff000000000000007ffff0000000fffffffffffffffffff0000000ffffffc0000000000000000000000000000000000000000000000000000000000000000fc007e0fffffe3ffffffc7ffff0000000ffe0003ffffffc7ffc00000000f01fc03ffffffc7f03ffc007e00f003e3ffffffc78e3ce38071cfffff9bffffff37ffffe38071c001e39b333333366db20000000ffe0003ffffff37ffc0e38071c001e39bffffff366db20000000ffffc03fffffc07ffff0000000ffe0003fffffc07ffc00000000ffe0003ffffc007fffc0000000ffe0003fffc0007ffc00000000f01fc03ff33fc07fdbf0000000f01fc03fc03fc07f03f00000000000000000000000000
  | 0, 15 => 0xfc007e00f003e3ffc3ffc78e3cfc007e00f003e3c3c3c3c78e3cfc000000f003e0000000000000000f8000f00003ffffffff8e00000f8000000003ffffffff803c000f8000000003fffffff80000e38ff1c001e39bfffffffe6db2e38f800001e39bfffffff80000e38071c001e39bffff33366db2e38071c001e39bff33ff366db2e38071c001e39bf3f3f3f66db2e38071c001e39b333333366db2e38071c001e39b333333366db2e380000001e398000000000000000f8000000003fffffffe6d80000f8000000003fffffff80000000f8000000003fffffff80000000f8000000003fffffffe6000e00ff000000383fffffffe0c30000f8000000003fffffffe00301c7f8e3ffe1c67fffffff9924d03ff81ff0ffc1ffffffff871c303ff81ff0ffc1c3c3c3c3871c3fffffff0fe03fffffffff80fc0fffffff001fffffffffff8003ffffffff001fffc0003fff8003f000ffff0000003ffffffffffff000f8000000003ffffffffffc0000f800fffffffffffffffffff000f8000000003ffffffffffff000f8000000003fffffff80000000f8000000003fc03fc000000
  | 1, 0 => 0xf800ffe0003fffffffffffce38ff1cfffe39bfffffffffff2000f800ffe0003ffffffffffc0000f8000000003fffffffe6d80000f8000000003fffffff80000000f800ffe0003fffc0007ffc0000f800ffe0003fffffff80000000f8000000003fffffff800000000000ffe0003ffffc3c7ffc00000000ffe0003ffff3337ffc00000000ffe0003fffc0007ffc00000000ffe0000000000000000e38071cf01ff9bff33ff37fdbfe380000f01ff98000000000000000f800f01fc03fffffffffdbf000f800f01fc03fffffffff03f000f8000000003ffffffff803c000f8000000003fffffff80000000f80000000000000000000000000000f01fc03fffffc07f03f00000000000003f3f3f3f7803c0000000f01fc03fc03fc07f03f0000000f01fc03fc03fc07f03f000f800f000003fffffffff000000f8000000003fffffff80000ff8fffc0f1e3fbffffffffefbeff800000f1e3f8000000000000fc0ffe00f003e3ffffffff8e3cfc0ffe00000003fffffff80000fc0ffe00f003e3c3c3c3c78e3cfc0ffe00000000000000000000fc0f8000f003e3fffffff80000
  | 1, 1 => 0xfff0000fffffffc3c3c3c00000fff0000ffffffc000000000000fff0000ffffffc000000000000fff071cfffffff333333366db2fff071cffffffc000000000000fff071c001e39b333333366db2fff071c001e39b333333366db2fff071c0000000000000000000fff0000fffffff333000066d80fff0000fffffff300330066032fff0000ffffffc000000000000fff0700fffffff030303060c30fff0700ffffffc000000000000ffff81fffffffc3c3c3c3871c3ffff81ff0ffc1c3c3c3c3871c3fffffffffffffc03fc03f80fc0fffffffffffffc0003fff8003ffff07ffffffffc00000007fffffff07ffffffffc000000000000fff0000ffffffffffffffffffffff0000ffffffc000000000000fff00000000000000000000000fff0000ffe0000000000000000fff00000f003e0000000000000fff0000001e398000000000000fff00000000003fffffffffffffff00000000000000000000000000f800ffffc03ffffffffffff000f8000000003fffffff80000000f80000000000000000000000000000ffffc00000000000000fc0ffe0ffe03e3fffffffffffc
  | 1, 2 => 0xfffffff0000000000000000000ffff800fffffffffffffffffc0fffffe0fffffffffffffff8e3cffff800ffffffffffffff80000ffff800ffffffc000000000000ffff8000000003fffffff80000ffff8000000000000000000000fff0000ffffffffffffc07fffffff0000ffffffc000000000000fff07e0ffffffc000000000000fff07e00f003e3c3c3c3c78e3cfff071cfffffffffff3337fff2fff071c001e39b333333366db2fff0000ffffffffffc0007ffc0fff0000ffffffc000000000000fff0000ffe0003fffc0007ffc0fff00000000000000000000000fff0000ffffffc000000000000fff07e0ffffffc000000000000fff071cfffffffff33ff37fdbffff0000ffffffffc03fc07f03ffff0000ffffffc000000000000fff0000ffffffffc03fc000000fff0000ffffffffc000007f000fff0000ffffffc000000000000fff07fcffffffff3f3f3f7efbefff07fcffffffc000000000000fff07fc0f003e3c3c3c3c78e3cfff07e0fffffffc3c3c3c78e3cfff07e0ffffffc000000000000fff07e00f003e3c3c3c3c78e3cfff07e00000000000000000000
  | 1, 3 => 0xfffffffffe0003ffffffffffc0fffffff001e39bfffffffe6db2fffffff0000003fffffff80000fffffff0000000000000000000fffffffffffc03fffffc07ffffffffffffffe39bffff3337fff2fffffffffe0003fffc0007ffc0fffffffffe0000000000000000fffffff0000000000000000000ffffffff01ff9bff33ff37fdbfffffffff01fc03fc03fc07f03ffffffff0000003fc03fc000000ffffffff000003fc000007f000fffffff0f1e3fbf3f3f3f7efbefffffff0f003e3c3c3c3c78e3cfffffff0f003e0000000000000fffffff0000003c003c007803cfffffff0000000000000000000fffffff001e39b333333366db2fffffff001e398000000000000fffffff0000003333333300000fffffff0000000000000000000fffffff0000003333000066d80fffffff001e003300330066032fffffff0000383030303060c30fffffff0000380000000000000fffffffffe1c64ccccccc9924dffffffff0ffc1c3c3c3c3871c3fffffff0fe03fc03fc03f80fc0fffffff001fffc0003fff8003ffffffffffffffc00000007fffffffffff0000003ffffffffffff
  | 1, 4 => 0xfffffffffffffffffffff80000fffffffffffffffffc0007ffc0ffffffffffffffc3c3c3c78e3cfffffffffffffc000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2493db500134a00002aaa0003f249012533375a800000002a4bf249012500134a000000000003f0007fff776efffffffffffffff0007fff776efffffffffffffff0007fff0000002aaaaaaa55b6b0007fff0000002aaaaaaa55b6b0007c900000002aaaaaaa00000000424a0000002aaa800055b4000021250000002a802a805502b00017e00000002828282850a280000f1c112e39b333333366db20000f1c000000222222224492200070e36640c64ccccccc9924d000681f0000000282828205143000681f00000002828282051430005eda000000002a802a00b400005eda000000002a802a00b400003db500000000002aaa0002b000036f0000000000000055b6b0000000776effd5555555aa4940000000776effd5555555aa49400000004448a555555555800000000000776410955540002a4800000000720eca154015402a014000000027027e141414142841400000006640c644444444880040000000506c81c1414141820800000000000aef4000155580014000000033265a800000002a494000000033265a800000002a49400000000000000000000000000
  | 0, 1 => 0x1c7b0e3aa81c640000ccc9924d34db1a50013ce40000ccc8003f145b0a10001c640000ccc8000d92dbc950019a5400003ff8000303fa81f90bd81c00003c3871c326da935001bcb400003c38003f02da815507d81c14143c38208302da815001981400003c380003b6d9db500136f4000003f8003f9249c90000aef4000157f800149249c900000254000003f800006db7fffbbb75aaaaaaaaa7ffff6db7fff8891002aaaaaaa55b6b6db7c90bbb75aaaaaaaaa2a4946db036fffffffd5555555fffff6db036fccd9a555555555d5b6b6db036fbbb75a800000007ffff6db036fbbb75a800000007ffff6db036fbbb75a800000007ffff6db036f8891000000000055b6b6db0000bbb75a800000002a494492424abba410aaaa80007ffc0492024abba410800000007ffc02490125b2174a000000007f03f6c003602b025a0000000078e3c6180f1c113618a222222266db22cb0167aa934a000000001927f0c30063aa8142000000001924d49b024f99b5108000000007fc301b681f90b50082828282071c301b000f90b50080000000071c3492024a09a0108000000000fc0
  | 0, 2 => 0xdb6deda0de035c03fc03f80fc0db6deda088000002a802a00b40492424a7fe410957fc0002afc0d8016c02f027e143c143c28e14d8016c00d0034003c003c00e00e380f1c1136398033003366db2c300e180120318033003300d80186d0c20cc004400cc00c8024003fc81f90f501c003c003871c34b6ca5a09e011c003c00380fc0036c81a50ec81c143c143821c0036c81a00e001c003c003801c0fffbfffbbbfffc0003ffffffffb6dffff001bef6aaabfffd5b7fb6dbdb5777fffd5557fffaa4bfb6dbdb577751095556aaa2a4abb6dbdb5665bef44447fff8803fb6dbdb5001bef40003fff8003fb6dbdb5001bef40003fff8003fb6dbdb5001bef40003fff8003fb6dbdb5001b2900003bbb0003bb6dbdb500110000002aaa0002bb6d8000777fffd5555555aa494b6d8000001bef4000155580014924bc904448a555557fff80000924bc900008a540003fff800002492125b21fca00003fc07f03f2492125001bca00003fc00003fb4015a027027e14143c3c2843cb4015a000026e00003c3c0003ce380f1c113e398000333366db2a280d14001a290000333300032
  | 0, 3 => 0xdbffedfddfdb5c3ffc3ff87fc3492424adde41083ffc00007fc0d8936c5dd1db403fc03fc07e03b7ffdbfd0ffefc3c3ffff871ff6ffeb7ffbffdbc3c3c3c3fffff6e4eb706b4adb43c3c3c3f8e3c4bfea5fd9fd91c3c3c3c387fc303fffffd0fd81ebebebebd7beb03fe81fa7937e169696962d55703fe81fd5fdb5c3d7c3d7875c303fe81fd0fd81c3c3c3c3871c303fe81fd0fd81c3c3c3c3871c303fe81fd09d8003c283c20714303fe81f809100028282820514303fe810d0fd81c3c3c3c38208003f8000f7ffffd5555555aa49403f8000d0fd81c141414182080024e81040488143c3c3c380000012400ad0e40083c3c000071c00092005d01d8003c003c007003c380e1c113c318333033306d826380b1c113e198303030366db2187f0c3ccc18440ccc0cc812410c7e063eac1c240c0c0c09924d007e003d0ed81c1c1c1c1830c1007e003c0c18040c0c0c081041fffffff0dfbffc03fffff80fff6db636f0dfbda803fffc000ffffffdfffbff77fc03fc03ffffffb6dddb5b6576f403fc03fff03fdb6ffff0de035eabfeabfd5febdb6a1250de035ea956a95d54ab
  | 0, 4 => 0xe080704111e383330333066c3238ed1c61cde0c730cf30ce62722080104101e083300330066032208010400100022002200440222080000101e0811001100220100000000000800330033000000000000001004003300000066000e07e703c1c3b870f0f0f0e1c71e0007000102383030303060c30e0007000000002020202040820e000000010238101010102041080004000000203030303000000200010000020830003000600301fff8fffefdc7cfcfcfcf9f3cf1f818fc3e3c478f0f0f0f1e38edf7fefbefe1f7ccffccff99fcdc712e39e321f38cf30cf319d8d924fc904448a54cccffff800001c78f1ceec1c666666666cc9261c7f3efeec1c64cccccccddb6f1c7f0e3ffefffddddddddbb6dd1c7f0e3eec1c64ccccccc9924d1c7f0e3eec1c64ccccccc9924d1c7f0e38881000888888811249186f0c2eec0844ccccccc99240104f0804440844ccccccc80000492424affe4108cccc0007ffc00824042eec0000cccc000192402492125f217ca0cc00cc07f03f0412021e201c20cc00cc01900d1c010e02f027e1c1c1c1c3861c1c010e02e00460c0c0c0c1820c
  | 0, 5 => 0xe380f1c113e39b333333366db2e380f1c113e39b333333366db2e380f1c0018213333333344922e380f1c113e18b333332266db2e380f1c113410b333222266da2e380f1c101e083322332266932e380f1c0112383232323264d32e380f1c6650c666666666cc926e380f1c113618a222222266db2e380f1c0010002222222244922e380e18113e39b333333366d90e380d14113e39b3333333664b2e380c10113e39b333333322490e380104113e39b3113311664b2e380700113e39b131313162cb0e3870e3113e3999999999336d9e38081c113e399313131326592e380e18113e399133113322d90e380000113e399111111122490e300f18112e39b333333366db0c300e18112c31b333333366d80c300e18112410b333222266d808200c10112e39b3333333224908200c1000082133333333000008200c10000000222222220000082000000008211111111100000618030c113e18b333330066db2e100708112638b333303066db06db036fbbb75ab33300007ffff4100f1c112410b333222266da24100208112410b333000066d8041002080000002222000044900
  | 0, 6 => 0x91b148f94b524bc3c3c3c071c390014800400243c3c3c3c0000048002402f00103c3c000078e00e40072023027a3c303c3078c3c3c011e02e024e3c0c3c0c7823c276c93a22e24bfc03fc03f81fcb6dbdb5221bef7c003ffff803fb4015a022026e3c003c3c7803c24017e022024a3c283c2878a3c240012022024a3c003c007803c240000022024a140014002801400000000000003c003c0000000e3fef1fd1ffb9f3f3f3f3e7df3e3fef1fd0fd81e3e3e3e3c79e383fec1fd0fda1f3f3f3f3871c343fea1fd1fd91f3f3c3c3e7dc3fbedfde1dfe3df33ff33fe6ff2db6deda0de835f33ff33f80fc0492424a1de410b33fc00066fc0f781fbc113e7fb3333f3f66dbeefb0f7f99bf39b333333377ffbe790f3d113f7bb333333366dbfe387fff113e39bbbbbbbb77ffbe384f5e113e39bbbbb33377ff2e382f3d113e39bbb33bb377dbbe381ffc113e39bb3b3b3b76fbae380f7f113e39b333333377ffbe380f1c777efff7777777eedb6e380f1c557ebdf7777777e6db2e380f1c113efff3333777e6db6e380f1c113e39b333333366db2e380f1c113e39b333333366db2
  | 0, 7 => 0xfdb17efaf937e3c3c3c3c7df7ffc07fff2f027e3ebebebe7df7ffc07fff0800002aaaaaaa55b6bfc01ffc2f027e3e3e3e3e7cf3efc017e07f6efffd7d7d7dfaebcfc017e06f4aff7d7d7d7df8e3cfc017e02f027e3c3c3c3c78e3cfc017e02f027e3c3c3c3c78e3cfc017e02f027e3c3c3c3c78e3cfc017e02f027e3c3c3c3c78e3cfc017e02f027e3c3c3c3c78e3cfc017e02e026e3c3c3c3c78a3cfc017e02b027a3c383c3878e3cfc017e02a024a3c283c2878a3cfc017e02a024a3c283c2878a3cfc017e02b025a2828282878e3cfc017e00800002828282850a28fc017802f027e3c3c3c3c68c34fc014802f027e3c3c3c3c28414fc014802f027e3c3c3c3c28414fc001202f027e3c143c147843cfc010e02f027e1c1c1c1c3861cfc016c02f027e143c143c28e14fc015a02f027e14143c3c2843cfc000002f027e1414141428414fc000000800000000000000000fc017e02f027e3c3c3c3c78e3cd8016c02f00343c3c3c3c78e00f4017a027027e3c3c3c3c78c3cb4015a026026e3c3c3c3c7803cb40148026026e3c3c3c3c28014f00178005023c3c3c3c3c60c30
  | 0, 8 => 0xff81ffc0810002a2a2a2a54b2aff80f1c3f3e7fb73737376edb6ff80f1c2f127e363636366cd36ff80f1c193e39b333333366db2ff800003f3e7f951515152a494ff01ff83f2e7fbf3f3f3f7efbcf781fbc373e7fbf3f3f3f7edbefe01ff02f0a7f3f3f3f3f78e3cfe01ff02f027e3e3e3e3e78e3cfe017e02f0a7f3d3d3d3d78e3cf381f9c153e3dbf3f3f3f66db29201c900408253f3f3f3f00000fd017e83f267ebf3f3c3c7efbcf5017a837267ebf3f3c3c7edbce380f1c153e39bf3f333366db249002483f2410bf3f00007ef80fc817e43f1e7e3f3c3f3c7ee3efc817e42f127e3e3c3e3c7ce3ee780f3c333e7bbf333f337edbee780f3c113e39bb333b3376dbae780f1c333e7bb73337336edb6e700f38332e7bbf333f337edbce380f1c113e39bf333f3366db2e380f1c333e39bf3333337edb2fc7f7e3efc3fe7cfcfcfcf9e7dff6dffa2fe27ffc3ffc3ff8ffcff697e02fe27ffc3d7c3df8ebcdb6deda0de035fc3ffc3f80fc0fd257ea2fe27ebc3ffc3c78ffcff01ff82f227fbc3f3c3f78fbcfedbff52f1bff7c3c3ffff8e3ffdb17efbfb77ebc3c3c3c7ffff
  | 0, 9 => 0x2492125e21bca3fc03fc07d03f2492125c019803fc03fc05502b2492125f2174a3fc03e807f03f2492125f215003fc02a807f02b2492125a2134a3e803e807d03f2492125857135ea956a95d54ab2492125b2174a2a802a807f03f24921258011002a802a805502b2490120f21fca3d403d407a03c2490104f21fca374037406e0362492125f21fca15403fc02a03f2490000f21fca154015402a0140002000f20c803fc03fc07f0002402120620aca3fc03fc07803c2082104501e883fc03fc066032492224a49a890bfc03fc000fc000020004008803fc03fc00000000020000000002a802a8000000000000040088015401540000002400120f2064a3fc03c007f03c2080104f21e083fc033007f0329249c90f204257fc0003fff0000000000f204003fc000007f00000000008000002a800000550000000000f20400154000002a00000000004000003fc0000000000ff81ffc3f3e7fbf3f3f3f7efbeff81ffc2f1a7f3f3f3f3f7cf3eff81ffc3f367ebf3f3e3e7efbeff81ffc3b3e7bbf3b3f3b7efbeff81ffc2f127e3e3e3e3e7cf3eff81ffc193e39bb3b3b3b76fba
  | 0, 10 => 0xe792f3d913f39bbb33bb377dbbe792f3d8011002aa22aa25592be792125f33ffbbfd13fd17f4bfe790f1cf33ffbb77337736edb6e792f3df33ffbbff33ff37fdbfa692d35f21feb3ff33ff37f03fa692d35f21fca3fe23fe27f03fa692125f21feb3fd13fd17f03fe782f3c733efbbff33ff37edbee382f1c513eb9bff33ff366db2e382f1c113e39bbb33bb366db28202c104008a13ff33ff300000659232df33fdabff33fc07fdbfe380f1c913e39bbb3333377db24100208f32410bff300007fd80a492525f21fea3ff03ff07f03f3cff1e7fedfce7fccffccff27f27fe93fd0fd81ebc3ebc3d71ebb6dbdb5f21fef7fc03fffff03fb6dbdb5801bef6a803fffd503f6db236ffbbfdabfc03fc07ffff6db236fbbb75aaa802a807ffff2497ffff21fca3feabfea7fb7f2497fff8011002aaaaaaa55b6b2492125f77fffffd57fd5ff4bf2492125f65fef7fd57fd5ff03f2492125f21fca3fc03fc07f03f2492125f21fca3fc03fc07f03f2492125f21fca3fc03fc07f03f2492125f21fca3fc03fc07f03f2492125f21fca3fc03fc07f03f2492125f21fca3fc03fc07f03f
  | 0, 11 => 0x492424a99a410bbbb800077fc0492424a8880002aaa800055b404924000ffe410bfffc0002a4804920000ffe410bfd540007f480492424affe410957fc0002afc04923db5ffe41095556aaa2a4ab4920000ffe410955540002a480492000088800000000000000004104208556410bfffc00066d8000040004440003fffc00000000ff93ffdaf137e3ebe3ebe7df3ffe03ff06f0aff3fff3fff78e3cfc937e5ff1ffe3ffc3ffc7fe3ffc937e5ef1bfe3ffc3ffc7de3ffc937e5fa1fca3fe83fe87fa3ffc937e5af137e3ebc3ebc7de3ffc937e58811002aa82aa855a2bfc917e0ff1ffe3d7c3d7c7ae3cfc917e0af137e3c3c3c3c78e3cb4935a5f61fee3ffc3ffc7f03fb4935a5a6136e3ebc3ebc7d03ffc037e06f0afe3ffc3ffc78e3cfc037e02f027e3ebc3ebc78e3cfc017e06f0afe3d7c3d7c78e3c90034804408a43ffc3ffc000006c92365ff1fda3ffc3fc07fe3f6c92365fa1fca3fe83fc07fa3ffc017e0ff067e3ffc3c3c7fe3cfc017e06f027e3ffc3c3c78e3ce792f3df33ffbbff33ff37fdbfe792f3df21fca3fe23fe27f93fe792f3db33f7bbfb33fb37fdbf
  | 0, 12 => 0xeba4f5efff410bfffe2227ffe2eba4f5e99be39bbbbb33377ff2eba4f5e8890002aaaa22255b62eba424afffe39bfffd1117ffd0eba0000fffe39955551112a490cb24e5affec31bffff3337ffc0cb24e5affe410bfffe2227ffc0cb2424affec31bfffd1117ffc0e384f1c557e39bffff33366db2c304e18556c31bffff33366d80492424affec10bffff3007ffc0e92474affe638bffff0307fff0692434affe618bffff0007fff05d7f2ebffe5d6ffffccccfffcd1c7f0e3eec1c67fffcccc9924d4d3626bffe5d2bfffccc07ffcd4bfea5ffffd91ffffc3c3fffc34bfea5fd8fd81ebebc3c3d7bc303fe81fd4fd81ffffc3c3871c3db6deda4de035ffffc03f80fc06db436ffff75abfffc0007ffff492636fffe410bfffea807ffeb492424affeeffffffd555fffd4492424affecb5ffffd555fffc0492424affe4d6ffffc444fffc4492424affe410bfffc0007ffc0492424affe410bfffc0007ffc0492424affe410bfffc0007ffc0492424accc0003fffc00055b40492424abfa410bfbf80007ffc0492424aaf80103ebe80007df40492424a99a410bbbb800077fc0
  | 0, 13 => 0x6db424affffdabfffd5407ffd46db424afff510bfffc0007ffc06db2125ffffdabfd57fc07f4bf6db0000ffffda955555402a4946d2636affeedabfffffc07fffc492624affec90bfffffc07ffc02496125f65fca3fffffc07f03f2496125f21fca3feabfc07f03f2492125f65fca3fd57fc07f03f00060004448803fffffc000000ffa5ffefffe7fbfffff3f7fffeffa5ffeaf927e3ebebe3e7df7edb25edaffec35bfffff3f7ffc0fe05ff06f4a7f3fffff3f78e3cf385f9c557e3dbfffff3f66db2fd257eaffe67ebffffc3c7fffcfd257eaefc27e3ffffc3c7df7cfd257eabfa67ebfbfbc3c7fffcfd257eaaf827e3ebebc3c7df7cfd2424affe67ebfffd4147ffd4fd217e0af827e3c3c3c3c78e3cfd20000ffe67e955554142a494d9256caffe434bffffc3c7ffc0fc057e06f427e3ffffc3c78e3cfc017e06f427e3d7d7c3c78e3c90054804440243ffffc3c000006d2436affe65abffffc007fffc6d2436affe410bfffe8007ffe86d2424affe65abfffd4007ffd4492424affe410bffffc007ffc0eba4f5efffe39bffff3337fff2eba4f5eddfe39bffff33377ff2
  | 0, 14 => 0x924fc904448a57fffffff80000924fc904448a57fffffff80000924fc904440003fffeaaa00000924fc900400243ebebebe00000924fc9033265aaaaaaaaa2a494924fc900000002aaaaaaa00000924c0004448a57fffd55580000924a0004448a57fd57fd5800009249c904448a57f7f7f7f8000092494804448a57d7d7d7d800009248c104448a57777777780000924dc904448a5557fd57f80000924836f4448a555555555d5b6b9248000776effd5555555aa4949248000776effd5555555aa49492480004448a5555555558000092480000000000000000000000fdb77effffffebffffffc7ffffd9276caffecb4bffffffc7ffc0b4975a5f65fee3ffffffc7f03ffc077e06f4afe3ffffffc78e3cefb6f7ffffffbbffffff37ffffefb6f7f99bf39bbbbbbb377ffbcb26e5affecb1bffffff37ffc0e386f1c557eb9bffffff366db26db636fffffdabfffffc07ffff6db636ffffd90bfffffc07ffeb6db636ffff75abffffe807ffff6db636ffff510bfffea807ffeb6db636ffbbfdabffbbfc07ffff6db636ffa9fca3feabfc07fb7f6db636f8891002aaaaa8055b6b
  | 0, 15 => 0xfe4b7e06f4aff7ffd7ffdf8e3cfe497e06f4aff7d7d7d7df8e3cfe480006f4aff55555555a8414da4fed06f48b57ffffffff8e00b64fdb0664aef7ffffffff803cb64fdb04448a57fffffffd0028f3cff9c557ebdffffffffe6db2f3cfc90557ebdffffffffa2490f3ccf1c557ebdfffff777e6db2f3caf1c557ebdfff77ff7e6db2f3c9f9c557ebdff7f7f7fe6db2f3c8f1c557ebdf7777777e6db2f3c8f1c113e39b333333366db2f3c8000557ebdd5555555a2490d34fe98556cb5ffffffffe6d80d34fc90556cb5ffffffffa2480b2cfd944458a57fffffffc4022924fc90544ca57fffffffe6000f24ff90454abd7fffffffe0c30b24fd90444aad7fffffffe00309e7fcf3eec9e77fffffff9924d93ffc9fd4fda5ffffffff871c393fe81fd4fda5d7d7d7d7871c3db6feda4de8b5ffffffff80fc0b6dfdb5445bef7fffffff8003fb6dbdb5445bef55557fff8003f924ffff4448a57fffffffd5b6b924feda4448a57fffffffd5b40924fc90776effffffffffaa494924fc904448a57fffffff80000924fc904448a57fffffff80000924fc904448a57fffffff80000
  | 1, 0 => 0xff6fffaffeeffffffffffffffcfbeffdefffebdffffffffffff2db6fedaffecb5fffffffffffc0db6fedaddecb5fffffffff7fc0db6fedaccc8a57fffffffd5b40db6fedaffe410bfffeaaa7ffc0db6fc90ffecb5ffffffffaa480db6fc90ccc8a57fffffff80000db6d6caffecb5fffffd7dfffc0db6ce5affecb5fffff777fffc0db6c24affecb5ffffd555fffc0db68000ffecb5d5555555aa480f7daf3df77ffffff77ff7ffdbff7d8000f77fffd5555555aa494f7dffbdf77fffffffffffffdbfb6dfdb5f65fef7fffffffff03fb6dfdb5e65bef7ffffffffd03fb6dfdb5c459a57fffffffd502bb6dfdb58011002aaaaaaa5502bb6de125f65fef7fffffd5ff03fb6dbdb5e65bef7fff7ffffd03fb6da125f65fef7fd57fd5ff03fb6da125f21fca3fc03fc07f03f924fc90f64ca57fffffffff000924fc90c448a57fffffffd5000ffcfffc7f7efffffffffffefbeffc80007f7effd5555555aa494fe4fff06f4aff7ffffffff8e3cfe4fff04c48a57fffffffd0a28fe4fff02f027e3ebebebe78e3cfe4fff00800002aaaaaaa50a28fe4fc906f4aff7fffffffa8414
  | 1, 1 => 0xfff9480fffffffd7d7d7daa494fff9480fffffffd7d7d7daa494fff8120fffffffd557d55fa4bcfff8f1cfffffff7777777eedb6fff8f1cfffffff7777777eedb6fff8f1cddffbdf7777777e6db2fff8f1c99bf39b333333366db2fff8f1c8891002222222244922fff8208fffffff7775555eed94fff8104fffffff7557755ee4b6fff8104fffffff7557755ee4b6fff8700fffffff5757575eacb4fff8700fffffff5757575eacb4fffe81fffffffd7d7d7d7af5d7fffe81fd8fd81c3c3c3c3871c3fffdedaffffffd57fd57faafd4fffbdb5ffffffd5557fffaa4bffff836fffffffd5555555ffffffff836fffffffd5555555ffffffff8000ffffffd5555555aa494fff8000ffffffd5555555aa494fff8000ccd9a55555555580000fff8000fff510955540002a480fff8000af937e1414141428414fff800099bf399111111122490fff80008891000000000000000fff80008891000000000000000fffffffffffffffffffffffffffffffffccd9a57fffffffd5b6bfffffff8891002aaaaaaa55b6bfff8000ffffffd5555555aa494ff6fffaffeeffffffffffffffc
  | 1, 2 => 0xfffffff8891002aaaaaaa55b6bffffedafffffffffffffffffd4ffffff0fffffffffffffffaebcffffc90ffffffffffffffaa494ffffc90ffffffffffffffaa494ffffc90ccd9a57fffffff80000ffffc908891002aaaaaaa00000fffe36fffffffffffffd5ffffffffe36fffffffffffffd5ffffffffd7eafffffffffffd7dffffcfffd7eaaf937e3ebebc3c7df7cfffcf5efffffffffff777ffff6fffcf5e99bf39bbbbb33377ff2fffc24affffffffffd555fffd4fffc24affffffffffd555fffd4fffc24afff510bfffc0007ffc0fffc24a8891002aaa800055b40fffc000ffffffffffd555aa494fffb7e5fffffffffd7ffdffebffffaf3dfffffffff77ff7ffdbffffa125ffffffffd57fd5ff4bffffa125ffffffffd57fd5ff4bffffa000ffffffffd57fd5aa494fff8000ffffffffd55555ff494fff8000ffffffffd55555ff494fff9ffcffffffff7f7f7ffefbefff9ffcffffffff7f7f7ffefbefff9ffcaf937e3e3e3e3e7cf3efff97e0fffffffd7d7d7dfaebcfff97e0fffffffd7d7d7dfaebcfff97e0af937e3c3c3c3c78e3cfff97e08891002828282850a28
  | 1, 3 => 0xffffffffffdb5fffffffffffebfffffffddffbdfffffffff7ffbfffffffccd9a57fffffffd5b6bfffffffccd9a57fffffffd5b6bfffffffffffdabfffffea7fffffffffffffff39bffffbbb7fffbffffffffff510bfffeaaa7ffebffffffffff510bfffeaaa7ffebfffffffccd1003fffeaaa55b6bffffffffbbffbbffbbffb7ffffffffffffa9fca3feabfea7fb7ffffffffc899803feabfea55b6bffffffffa95003feaaaaa7fb6bfffffffbfbf7fbfbfbfbf7fffffffffffaf937e3ebebebe7df7ffffffffaf937e3ebebebe7df7ffffffffaa934a3eaabeaa7db7ffffffffaa934a3eaabeaa7db7ffffffff99bf39bbbbbbbb77ffbfffffff99bf39bbbbbbbb77ffbfffffff8899213bbbbbbb55b6bfffffff8899213bbbbbbb55b6bfffffff99b510bbbbaaaa77febfffffff989f083baabbaa77b7bfffffff8993383abababa75f7bfffffff8993383abababa75f7bfffffffeed1c66eeeeeeeddb6ffffffffd8fd81ebebebebd7bebfffffff8df135eabfeabfd5febfffffff889bef6aaabfffd5b7ffffffffbbb75aaaaaaaaa7fffffffffff8891002aaaaaaa55b6b
  | 1, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18597cc18ae0b5
  | 5, 0, 0 => 0x97e2b784c1449c666165f4ecc18add7697e2b388c1719f16785854ed258ae6c6
  | 6, 0, 0 => 0x97e2b305457ee1d6c1c0097de1615453e0b060025f8ad85515197ed8008ad453e25f679f160022b3065f3e1c483d80097e2b3e05f685f160025f8ad853e0c14c18008ad853040b5b20460022b615453e0c10c180097d853041a5cdfb60025f8ad453e19787580097e2b514f86cdf960022b785456025f485800785453e18097e3b60025f8ad854615a7e580097de1615453e08d6
  | 6, 0, 1 => 0x25f8ad8530574841a5f8ad85305f1514e370022b78545614c11dd80097e2b785855149160025f8ade1614f82798008ad8597cf85820f60025f8acf86155b7c580097e2b515853047a60022b614c197d7284180097d453e22b7e616697e2b78585514f8429de16165f4ecc18ae46797e2b614ab514f87edc0097e2b514f8669f960025f8ad853e0c118980097e2b6156a55a106
  | 6, 0, 2 => 0x1e1614c1516429bd80097e2b785854695b60025f8acc11356c81180097e2b3058572e1060025f8ad85304215b180097e2b3e15a669f960025f78545304f85e980097e2b7850d6c1c660022b514f897d9d7c58008ad4597d85485f16001453e25f615f18ed80097e2b614c115a0460025f8ad85304205a980097e2b6148a5aa1060025f8ad85435737ed8008acf8784ab97dc16
  | 6, 0, 3 => 0x25f8ad453e1a17c580097e2b785853047d6001e151585482429c580097e2b3e145729f160025f8ad45614c137d80097e2b305456a5fb60025f8ade161545261a5f8ade12acf8359c670025f8acf8559ba84180097e2b785736950d60025f514f8069978758008ade197cc16b9c26785858acc13e13b9b1c0097d853062b7fe106001e1615458ad259998008ad853040b5cdfb6
  | 6, 0, 4 => 0x25f8ade1614c136980097e2b3056a6ea1060025f8acf8589c67c580097de1614f830460697e2b305b081210719c008ad8597d3b7851560022b785853e0c14e980097d453e22b669f8600145304f886e519e580097e2b51474669f960025f8ad453e0256859e1615458ad259b27170025f514f80699a7e5a5f8acc171a1d3e1fb797e2b3e1857c611589c008acf897d807855a6
  | 6, 0, 5 => 0x1e1615453e0c1899a5f614f8785f45161270025f8acc15cda57ed8008ad453e25f67a1c60025f8ad453e03f8758008ad453e00b65e1d60022b78545304f8141a5f6162b305627fa10797cc1615c68adfe841c0097d85514f83043260025f8ad454619a7e58008acf83065f705f160022b78585514f82e1945614c18add797e71700145304f88565c9f180097e2b785853e08f6
  | 6, 0, 6 => 0x7858597d3b4962b2b5c0097e2b614c15b1fb697e2b3e0c17c611719c0097e2b3e05f65e1d60025f8ad45615187c580097d85514b33b5d0697e2b3e1f9515ca875c008ad853065f5ce0f6001e1615458ad219b180097e2b784f830464697e2b3e1e17c5c6589c0097e2b614c1151fb697e2b78585514f8305c0097e2b51474685f160025f8ad453e21d65980078585514f83041b6
  | 6, 0, 7 => 0x22b614c197d717ed80097e2b784f83052a60022b614c197de15ad80078585516399068060022b784c13ca5f70d80097d85514f8305d360025f8acc1615cc8118008ad85514f8305db6
  | 7, 0, 0 => 0x1e1614f83045f8968070025f8acf8229e1515ba797d453062b785856c1fe8001e1614c197e2b5007470025f8ade1304f81345f700145614c10ba5f3e24270025f8acc1785455a9ba70022b78545304f81467970022b785453e00b285a170025f8ade1614c1514db70025f8ade1614742756270022b784f86154597dc970022b784f86154597d5270025f785853e1458acae70025f514c18ace7785a970022b78585305453c80b7
  | 7, 0, 1 => 0x185514f88acc17866a70022b514f897cb6615f1700145614c197e2b3d42e7001e1615453e0c100225797e2b3e0c178610615ca80022b785453e2792ed7e70025f8acf830545719f170022b78585305385c27570000097e2b514f865e1d600185514f8785f497e8070022b615453e0c10c67d70025f615453e0c17425c70022b615453e0c10b2617001e1515853040b8ae417001e1614f83053497e4a70022b784c13e25f5154c7
  | 7, 0, 2 => 0x1e1614f83065f5164a70025f785453e22b614c870022b614c1784f897d3f70022b785453e25f3044b70025f614f88acc17855870022b785853065f5145c70025f51585305e13b41a70025f8acc13e04d4be107001e1514c13e00b0684d70022b614f83045f76a7d70022b3e0c197dc3786107001e1514c13e25f612517001e151585304e797e4270025f8ade1515852912570022b785453e25f601a170022b3e0c197d4570e0e7
  | 7, 0, 3 => 0x25f515853062b7847170025f78545614f8068c670022b7854502d853051370022b785453040b1347470025f8ad453e1853048e7001e1514c13e17e9467970025f615453e22b784c570025f8ad45304f814e1d70025f8ade13e0c15159070022b785453e25f3044f70025f515853062b37a0070022b785853e08a4e27570025f8ade1615453050270025f8acc1514f8695fb70025f8ad453e02e1348a7001e1515853064197e807
  | 7, 0, 4 => 0x185514f83065f8ac2f70025f8ad85305e13e10470025f8ad45304f869a1d70022b785855165f3046770025f78545614c1040e770025f8acc1514f8785a270025f8ad453e1852a1f170025f8ad855148a37a047001e15158597cf84824270022b784c1614f897d6570025f8ad453e1852ac2e700145304f897e2b6102e70025f614f822a2b7860a7001e1514c13e25f8ac4c70025f8acc13e1e14cdc6700145304f81362b7867c7
  | 7, 0, 5 => 0x22b514c13e17e86e7970025f8ad853e02e17c8a70025f8ad45304f8119e770022b514c197dad7861d70025f615453e0c1031d070022b78585514c197d7570025f8acf8514c1785c870025f614f8785458acb470025f61545784c18acee70022b614f802de1515567001e1514c11365f3e24270022b785853e13857e7570025f8ad8551525785ed7001e1614c18ad4597cf170022b78585514c197cf370025f51585304e77863f7
  | 7, 0, 6 => 0x1e151585306803d62570022b785853040b17c7470025f78585304744d24b70025f8ad855148a7851870025f8acc117de13e1a97001e1514c197e2b3d44d7001e1615453e0c102e2b70022b514c13e02e5fa7970022b3e0c10ba5f515c370025f8ade1514f80f4a170025f8ad85305e15147970022b7858597d3b3052570025f785855162b2552570025f8ad85305455b204700185514f83062b7840270022b615450ba5f305217
  | 7, 0, 7 => 0x25f8ad8551518785f970025f8ad853e0c178550700145614c197cf87863e70025f8ade13045f3e1a570000097e2b514f8669f960025f614c1069e13e16c7001e1514c13e25f614497001e13e0c16154597e4770025f8ad85304f84ca1070022b614f83065f4fa10700145304f88ad8597e18700145614c18acf897ddf70022b514f897cc16021c70025f514c13e02e8ae1570025f785456162b1d0af700145614c197de18acec7
  | 7, 0, 8 => 0x25f8ade1514c10e0dd70025f8ad85304f859e1070025f8ad853e0c1515ec70025f8ad85304747856c7785855162b3e12597e6c8001e1514f897d856781a70025f8ad8530545389fb797d858ade1514c1589fe897cc18ade1614f86c20a80022b7858597cf85156070022b784c13e17e706797001e1515853065f3e0707001e1614c117e5f3e24270025f8ade1514c1441b0797cc15158571a2b785fe8001e1515858acf897d1c7
  | 7, 0, 9 => 0x25f78545614c10687470025f8acc1784e2615c670025f8ade13e0c1195c670025f8ad45304f8785b370022b784f83040b4a5c670025f514c13e22b7841f7001e1614c18acf85166e7001e1514c13e2806122570022b785855148a3be71797d453062b740f86c21d8001e1614c197e2b3d45f70025f8ad85785453e11970025f8ad85784c14615a7001e1514c18ad8597e5570025f8ad453e1e12ac4d797e2b305453e1fb6161f8
  | 7, 0, 10 => 0x25f8acf8514c17859570022b784c197cf84edc470025f8acc13e1766e61d70022b785451365f3052170025f8ade13e05f1348a700145304f88ad857867770022b785453e0b66166970025f515853041a785fe70025f785853062b17d0570025f8ade161545228db70025f785855141a25d2570025f8ad45615e1304d170025f514f8069e16159770025f8acc1785453884d70022b514f83065f5f9f170022b7854597d85678747
  | 7, 0, 11 => 0x1e1304f897e2b6105f70025f614f83062b17dd470022b785453065f614437001e1615453e0c10728070025f8ad451d1e1615977001e1615453e0c197e337001e1515853065f8ac7570025f8ad453042e615a870022b78585306714ecef70025f8ad45305e16158d70022b784c197d3b615b07001e1614c197d455c24a7001e13e0c16154597e5770025f615453e08a7425c7001e1614c197cf85163d70025f8ade1614f8515087
  | 7, 0, 12 => 0x1e1615458acad97d2170022b7858517e5f3052170022b514f897cc16002e70025f8ade13e1452299070022b514c13e25f7858870025f615453e02e8adf470022b785853e0c101d477001e1514f88ad8597e5370022b785453065f6143970025f8ade13e1a1285537001e1614f822a5f5164a7001e1615453e0c18e28070025f8ad45305e13e03a70022b785853053b97cef7001e1514f88acc197d7f70025f515858acf8785f57
  | 7, 0, 13 => 0x25f3e0c1069e1515ba70022b614c197d453c82e70025f8ade1614c1359737001e1615453e0c102a2c70025f784f83062b5158a70022b78585304f84e26f70022b6154597de130524797cf8305c6786108ad7980022b514f897cc16161c7001e1515853065f3d642778545614c18ae4697e7180022b784f83045f5fa797001e1615453e22b2f80b70022b784f83045f97dc370025f514f8785858acb570025f8ade161545198977
  | 7, 0, 14 => 0x97e2b304f8785fb615c680025f8ad853e1567861070025f8ade1614f8164cf70025f8acf8785852ad5b70025f8ad45614f8785b1700145614c10ba5f8ae417001e1614f897d4557e4a70025f8ad85306103892f70022b784f83065f5145d70025f8ad85305453e0237001e1515853065f8ae3170022b78585305455c00b70025f8ad453e02e285a170025f3e0c117e2b7861570025f8ad453e0a17859a7001e1514c13e00b5e6527
  | 7, 0, 15 => 0x22b785456165f2e52570025f514c13e01a0b84d70022b785453040b615ad70025f78585514f804cc9797cf8305855162b7422480022b78585514f802c8a70022b614f83065f5160e70025f8ad453044d785a8797e2b785852ad453e17380025f8ad453e1e13059a70025f785853e0c10393470022b614c102de15156a70025f8acc11d1e1515ba70022b514f802d85305f170022b785453e25f614bb70025f8ad45305e1391b07
  | 7, 1, 0 => 0x25f784c18acf8515a3700145304f897e2b7784d70025f8ade1514c11b58f70025f8acc1785856a1b97001853e0c18ad4597de070022b785453e25f614c27001e1615453e22b8e26d70022b615453e0c1005da70025f8ad453e1e15dda170025f8ad85304de5b20470025f8ad853e1e1304ce70022b615453e1e197ccb70025f8ad85514f82a1f97001e1614f83041a4e27570025f8ade1614c144d53797cc13e14571a2b7421d8
  | 7, 1, 1 => 0x25f8ad450b9853051370022b78585304744e2757001e1515853065f3e01170025f514f81362b785f470025f784f8305458ad7b70022b785453e25f2859f70022b7854597d85305237001e1514c197e2b3d58470025f614f83041a7860a700145304f88ade18567c70025f8ade130545134d870025f8ad45614c14520470025f8ad853e145551f970022b5158597d2078604700185514f83068077a2570025f514f88acc1786167
  | 7, 1, 2 => 0x22b78585514f82226570025f8ad85784f8515577001e1614f8514c197e3570025f8ade13e1853055370025f8acc117de1615a870025f78585514f82b63c70022b614f802de13055a70022b784c197d453c84d70025f615453e0c10ae2e70022b784c197cf2615c670022b51585305e197cf070025f8ad453e185685f170025f515853065c3b5d070025f514f88acc1615f070022b78585304f84ec0b70025f515853041a37a047
  | 7, 1, 3 => 0x25f8ad85784f84556c70022b785853e00b2756270022b7858597cf84ed6070025f8acf8305856da1070025f61545069e1305187001e15158530625906807001e1615453e0c18ae6670025f8ade1514f82119270025f785456141a1d08a7001e1514c11365f8ae4170025f614c18ade17fa0a70022b78585304d697d7070022b615453e25f784a970025f615453e22b784b370025f614c11d22b7860a70022b514f897d9e7861d7
  | 7, 1, 4 => 0x22b785853065f3c85f70025f785853062b17ce97001e1514f88ad8597cc070025f8ade1304d6615ce70025f8ad453e1e16159170022b515853065f0b8ff70022b784f897cc16005f70025f614f817e2b785f470025f8ad453e1977861d70022b514c13e25f614477001e1614c197d3b8ae437001e1614c1514f897e4d70022b615453e0c10ba5f7001e1614f83062b5000b7001e1515853065f3e0fd70022b785853065f514767
  | 7, 1, 5 => 0x22b615453e02e2da6d7001e1515853041a3be7170025f3e0c1615457862170025f8ade15144d3051370022b614c197d45785697001e1614c117e5f8ae4170025f785453e185068a2700185514f83062b7843370025f514f88acc17859870022b784c13e25f615c170025f8ad85305e15145770025f8ad853e1e130483700145614c18ade197cf770022b785453e25f3058770025f8ade13e05f285a170025f514c18acf8786177
  | 7, 1, 6 => 0x25f8ad45305a97860470025f784c13e01a1345f70022b514c197de1615af70025f8acf83042e4a5c6700145614c18ade13b40b700185514f83062b77a7c70025f78545614c11e24370022b784c1614f897d3d70025f8acf861545785c770025f8ad85305453e1fb70025f78585069453e10d7001e1515853062b3be7070025f8acf8305c67860870025f8ade1514c1375b07001e1514c1614f897e5670025f8ade1615453e0697
  | 7, 1, 7 => 0x22b614f8305e102d4670025f8ad853e1e14c5627001e1615453e0c18968070025f615453e22b755f970022b614f87855a97e6d70022b78545304f81365f70022b614c17856c97e7170025f8ade1614745150d70025f8ade1304f84b1c67785858acc18f25f3e13b80022b785456165f3e12070025f8ad853056c3e2047001853e0c18ad458427c700185514f88ade17d27c70022b614c197d455c20e70025f8ade16148a359737
  | 7, 1, 8 => 0x25f614c18ad45784e170022b785456165f304d270022b51585305e102cfa70025f784c13e22b1353570025f51585305d07fa5c70025f785453e185068c870025f784f83062b49dc670025f514c13e22b615e470025f8acf8305e1615b970022b785853065f51473700185514f8305e102dd170022b614f822a5f5160e700145614c197e2b3d5de700145614c197de18124270022b78545614c147e7170025f8ade117d85305137
  | 7, 1, 9 => 0x22b614c102de13e16c70025f8acf8784c15699a7785855165f3062b3e11d800185514f8305d097e5b70022b614f897d4557e0e70025f8ad45305766a21d7001e1614c11d25f5164a70022b785453e04d2da6d700185514f88ade197df370000097e2b514f8685f16001e1515853065f8a2437001e1614c18ad4597d6d70025f8ad453e19a785f970022b7858597cf85150c70022b784c13e1457027970022b615453e0c176a7d7
  | 7, 1, 10 => 0x22b514f822a5f6161b7001e1614f88acc197d4170025f8ad853042e5156a70025f8ad853e0c14be107001e1615453e0c102c1a7001e1515853040b39e4370022b78545614c197db470025f8ad853e0a8569f970025f8ad85514d67851570025f8ade13e08a615537785855162b3066c3e27180025f8ade1514f8134cc700145304f897e2b611de70022b614c197d455c02e70022b3e0c1615457862270025f514c13e02e5e6527
  | 7, 1, 11 => 0x22b785855140b25d2570025f785855162b304fc70025f8acf8785853055b70025f8ad453e0c165e1d700185514f83065f0ba2d70022b514f897de1615a070025f8ad45305e13e1a970025f78545304f81222f70025f8ad45614de4560470025f8acc1784f8515bb70025f78545304f814a5270022b785853e05f2da6d70022b514c10ba5f615ad70025f8ad85514f80b88a70025f8ade13e0c15159370025f8ade13058517d037
  | 7, 1, 12 => 0x25f8ad85229453e1fb70025f8ad45304f80a58b70022b784c197d455c04d70025f8ad853e02e3055a70025f8ade13e0c117ccd7001e1515853065f3e24270025f8ade1305453e0d970022b784c197d856b5c17001e13e0c18ad4597dbe70022b784f822a5f615c17001e1614f83065f51548797e2b3054578604615ce80025f8ad453e1e12ada170025f8ade1305453e07e700145614c102e2b785fe700185514f83062b7867c7
  | 7, 1, 13 => 0x25f8acc1135e15156a70022b78585514f8014b670025f8ad453e1e16144170025f8ad453e04d305f170022b78585305455be7170025f514c13e22b7842a70025f615453e22b7842670025f8ad853e02e2756270022b78545304f897d8270022b784f86154597cbc7001e1514c18ad8597cf67001e1515853062b97cf570025f614f8305d082a5c70025f8acf8514c1615ee70022b614c1784e297d3870022b614f897d45785557
  | 7, 1, 14 => 0x97e2b3e18528562786108001e13e0c18ad3497dc370022b785853065f5c05f70025f615453e22b7848c70025f784f83045f5e65270022b3e0c16154597e077001e1514c13e25f8ac4e70022b614c17854597cf470022b3e0c102de1515ba70025f514c13e22b785e67001e1615453e08a8968070022b785453044d97dad70025f8ade1514f81348a70025f615453e1e17ca3c7001e1614c18acf897d4270025f78585305458ad057
  | 7, 1, 15 => 0x25f8ad853045f7856a7001e1514c13e22b5fa7870025f8acf817d85305f170022b784f81365f5155f70022b785453e25f674a1700185514f8305e18aa8070025f8ad85514f8090a870025f8acc1515857856370022b615453e08a76a7d70025f8ad453e185784ab7001e1514c13e22b97d8470025f615458ade12cced70022b7854597d852852170025f614f8305458add47001e1514f897d852863b70025f8ad453e1e1614877
  | 7, 2, 0 => 0x22b515857851597e717001853e0c102e2b7860a70022b614f8305458367d70025f514c13e22b7861570025f8ade13e04d2756270022b78545304f85fa7970025f8ad853054559e0470025f8ade1615452010770025f8acc1514f8785cd70025f8ade1614f817c8a70022b7858597d453c92270025f515853062b3b42e70022b514c13e00b0b84d70025f785853041a3597370025f8ade15150d615b070025f784f8305450698a7
  | 7, 2, 1 => 0x22b7854597d852ec7470025f8acc151585784e570022b78585514b64866d7001e1615453e0b68ee6d70025f78545614c11be3270025f8ad45614c11ee04700145304f897d857864e70025f8ad853e0c10812f797e2b304f86c1457862480025f8ad853e08a4be107001e1615453e00b0688a7001853e0c106a5f5160e70022b515853040b37a0470025f8ad453e1e13043e70025f8ad853052f5aa107001e1514f897d852ec1a7
  | 7, 2, 2 => 0x25f514c18ade13b44d70025f784f8069853055370025f785453062b134e870025f8ade1514c11f1b070025f8ade1229453e1a570022b78545614c1018fb700185514f822a2b7867c70022b6154502de1305187001e15158597e2b3d4be70025f304f88ad857860c70025f8ad45615e13e06870022b785855148a1d00b7001853e0c17860a97e8070025f8ad45229e13e1a970025f8ad45614f8495f170025f8ad451d1e13059a7
  | 7, 2, 3 => 0x25f78545614742b63c7001e15158597e2b3d48a70025f515853042e39e4370022b514c13e25f6141e7001e1515858acf897cbf70025f8ad45305e1615a870022b614f8514c197def70022b615453e25f784c370025f78585514c18acea70022b784f8305c397e7570022b785855165f3048170025f8ad853042e3e16c70025f8ade1615453e06b7001e16154522a5f3e24270022b78585304f297d3870025f8ad853e1e15145a7
  | 7, 2, 4 => 0x25f8ad855142e25d2570022b785453e0c197d8070025f615453e22b785f470025f8ad45614c109d0070025f614c18ade13b45f70022b784c13e00b1345f70025f8ade130585514d87001e1614f83065f5140f70025f8ad85304f85cdfb700185514f83062b97dde70025f615458ade12cc7470025f8ade1514a144da17001e1514f897e2b2f98470025f614c18ace77856c70025f615453e0c10682e797e2b785852ad453e0d68
  | 7, 2, 5 => 0x22b784c11d25f615c17001e1515853065f8ae4170025f8ad453e1a1785f170025f8ad453e08a5da1d70025f8ad453e185304a370025f614c1069453e1fb70025f785453041a375b070025f78585305458ace970025f8ad45615e13e06a70025f8ade1304f81114d70022b784f897d85679c17001e1304f806a5f615c1700185514f83040b7425c70025f514c13e1e18525270025f8ade1614c116d0670025f8acf8305ba786107
  | 7, 2, 6 => 0x25f615453e0c1061e5700185514f83062b785d270025f8acf8305e15143770025f615453e0c10d25c70025f515853062b7842270025f78545304f80684d70025f8ad8530474515fb70025f785453044d39e43797e2b305453e1fb6161d80022b785855148a97d217001e1615453e08a97e3b7001e15158506a5f3e1207001e1614f83040b5164a70025f8ad85785453888a70022b514f897cc17859970025f8acc1135e13e16c7
  | 7, 2, 7 => 0x22b78545304f812a627001e1615453e25f2fa3c70022b614f83065f0b93970025f514f88adf46161d7001e1514c13e18593e807001e1304f897e2b61140797d853e22b785f45161380025f785853e22b514c770025f8ade15144d25d2570025f8ade15158530513700185514f83041a76a7d700185514f897de18ae3a70025f8acf83042e515ba70025f514c13e185069e470022b614c197cf8515fa70022b78585514f822e6d7
  | 7, 2, 8 => 0x25f8ade13e0a1589c670025f514f88ad85785f770025f8ade1614c11fd737001e1615453e25f8ac8970025f615453e01a0b88a70025f8acf861545589f170025f8ad45229e1615a870025f8ade13e1852956270025f614c18ad457856870025f614f83041a4be1070022b614f83065f5154a70025f8ade1615453e0c1797e2b305856c204516108001e16154597e2b8e641700145304f897de18765170025f785853045f39e437
  | 7, 2, 9 => 0x25f8ad453e1a1285f170025f8ade13e0c14a5c670025f8ad4530474785a970022b78545304f800d7e70025f8ad855142e3051870022b785453e25f6008a70025f8ad855148a1d02e70025f514c18ad85785a770022b78585514f82da6d7001e1615453e25f8ac1470025f8ad853056a51610700185514f83041a7867c70022b784c13e25f4f1c670025f8ade13054561503700185514f897e2b7788a70025f514c1069e13e1a97
  | 7, 2, 10 => 0x25f8ad453e1852adf970022b615453e25f0b8b770025f8ade13e145304cd797e2b3e162615c6785f980025f614f8514c1786127001853e0c197d4583a4a70025f8acf83045f785ba7001e1515853065f3d41a70022b785453065f605b07001e1515853065f8acf97001e16154522a5f8ae4170025f8ad453e1e1614ca70025f8ade1615452492570025f8ad45785852ad1a70022b614c197d3b784de70022b78585514c197d0e7
  | 7, 2, 11 => 0x1e1514c13e25f6101a70025f8ad85305738121070025f8ade1514742284d70022b785853065f5154e7001e1304f88ad8597d4370025f8ad85305e13896c7001e1514c18ad8597dab70025f8ad45614c144df170025f8acc13e02e1345f70025f8ade1305453e03c70025f785453e01a1348a70022b6154597cc17851770025f515858ace778515700185514f83062b77a7d70025f8ad453044d37a0470025f8ad85514f8219eb7
  | 7, 2, 12 => 0x25f8ad85305457856a70025f8acc1514d6785a97001853e0c10ba5f5164a70025f8ad45135e13e1157001e1514c197e2b6107470025f785853e01a17c8a70025f8ad853045f37a0470025f8ad85785455a95670022b785853065f5157070022b614f83040b5160e70025f78545304f85e652797e2b304f86c1c67861080022b784c197cf8515a470025f8ad45135e13051870022b784f8304a197dc170025f514f8785852ac1a7
  | 7, 2, 13 => 0x25f614f88ad45785f670025f8ade151585304d070022b785853e14557a6d70025f8ade1514c1495a570025f514c13e04d7425c70025f514c18ade17fa1570025f514c13e22b7661d70022b615453e1e102ca970022b784f802d853055370025f8ade13e10d615c6700185514f8305e197e2d70025f785853062b514d7778545614c197d1f8ace780025f8ad85514f87850970022b785453065f615ad70025f78585514f822a2b7
  | 7, 2, 14 => 0x97d45305e1741853e1aa80025f615453e0c17860570022b784c13e00b615c170025f8ad453e1e13048570025f514c1069e1615a87001e1615453e0c1066607001e1304f81365f5164a797e2b305c67861d3e0d680025f304f88ad85785b770022b785853065f5145570025f8ade13e08a4a5c670025f8ad45614f8784ac700185514f83065f8ade270022b785456152097e7170022b615453e0c102c2e70025f785858acf85150b7
  | 7, 2, 15 => 0x25f8ade13e0c10d5297001e1514c13e25f8ad867001e1614f83045f97e4a70022b785456140b3e12070022b785453e25f679807001e1514f897cc16001a70022b3e0c197de1515c570022b784f83065f5143670025f8ad45614c1785b270025f515853062b785e97001e1615458acc197e44700185514f83065f7781a70025f8acf8305e16158c7001e1514c13e25f6125270022b614f897cc17855970025f615458acc1785167
  | 7, 3, 0 => 0x22b7854522a5f615ad700185514f83065f785d170025f3e0c18ade182a1570025f8ad85515e138125700185514f83065c7427c70025f8ad45305b0785fc70025f515858ade17f9f47001e1515853041a97e4170025f785853e0c10594970025f614c1515fb8ae4370022b7854597cc16007470025f515851d22b785f470022b3e0c16154597e2370025f8ad45305e16143b7785858acc12b65f3e13b80022b78545304f802c4d7
  | 7, 3, 1 => 0x25f8ade16154525d257001853e0c18ade197e097001e1515853040b3e24270022b304f897d85785b870022b615453e0c1025e37001e1615453e0c106a5f7001e1615453e0c197e4570022b615453e00b0b88a70022b614f83040b4be1070025f785853e145068c77001e1515853064297e717001853e0c18ade197d44797cf830585515bc785d080022b784f897cc1615c2797e2b3e18551562785f180022b7858597d455c15f7
  | 7, 3, 2 => 0x25f8ad45304f80b84d70025f8ad45614f878511700185514f83062b76a7c70022b614f8305e197d39700185514f83065f8ac2d70025f785853e08a4d24b70022b614f83045f97e0e70022b514f8785852ac0b70025f8acc13e1e1614457001e1515853064397e707001e1615453e25f8ac1270022b304f81365f5160e70025f784f83041a4a5c67001e1304f897d85706517785855162b2b52597e7180025f8acf80b985305537
  | 7, 3, 3 => 0x185514f83042e8ae7c700185514f83062b7780b70022b784f8305c697e73700185514f83040b0682e70025f615453e0c18add770025f8ad85515e13051870025f8ade1615452287470022b514f897de1614aa70022b785855152597e677001e1514c106a5f615ad70022b785453065f6158e700185514f83042e896807
  | 8, 0, 0 => 0x25f78585514f83041a04e0008ade151585304f802c06897de13e0c18ad45615346fe40097de1614c18acf8514d580025f785853062b39d455ce00078585514f83041a97e8080025f8ade1514c11d18537600097d85514f83062b785e580025f78545304f88ad8505e0008ad85514f83042e97dda80000097e2b784c13e04d17dc0097d85514f88acad784a880025f8ad853e05f784c12a200097e2b614f80b9453049d80025f8ade1514c11d1856c200078545304f88ad8597d788
  | 8, 0, 1 => 0x22b78585514f897cc131200097de1614f83062b5146180025f8ade1514c13e1856d600097d45614c18acf8785d680022b78545614c11d25f3be00097e2b78585514f8228c180025f8ade161545358c149600097e2b78545305851d18f88ade13e185305a197d459d64008ade1514c197d855f9ad80022b785453e08a97d855fa0008ade1514c13e18597c4a80025f784f83062b515855f200097d45304f8785858ae5e80000097d85514f8305d0971c0097de1614f830545068168
  | 8, 0, 2 => 0x785853e0c197d45929c0078545614c18acf897e7080022b78585514f83065f47e0008ad85514f897de1304bd80025f8ad85514f8784c17e625f8acf8614c1285e1516109001e1515853047497e2ba0200097e2b785853e0c151493897d853e22b785d0514c158a62b78545304f897d8502d899001e1515853041a97cf89c600097e2b615453e0c1785ed8001e1615453e25f8ae258e625f3e0c16154571a2b785d09001e1515853065f3e22b90a00078585514f83062b02e2c8
  | 8, 0, 3 => 0x25f78545614c18acf8042000785853e0c18ad3497d3880025f8ad853e08a785454be0008ad85514f897cc1784a780025f615453e0c1069e174200097e2b784c1135453e173897e2b784f8305625158571a40097e2b614c1785454bd6a80022b78545614c11d25f9c622b785853065f02d453e17390025f615453e0c17862b8ba0008ade1615453e25f2288880022b785853e25f514c157e00097de1615453e0c18ac9580022b615453e0c17840b0260008ad85514f822a5f7867d8
  | 8, 0, 4 => 0x25f8ade130545614f859200097d45614c11d22b785d080025f8ade1304f86c14571a00097de1614f8305458ae3080022b515853065f3e1e177225f78585514f806a2b3063c90022b514c13e04d97de176a00097e2b785853e09d305628001e1615453e25f3062b89e25f8ade13e0c125d85515c6997e2b784f8614c1514a154e40097e2b784f8135453049d80025f785853e22b305454da00097de1614f8305450694980025f514c13e1e16162b85200097d45614c1784f88ae3f8
  | 8, 0, 5 => 0x25f78545614c13e22b1be00097de1515858acf83051e8001e1514c13e00b8ad8594a00078585514f822a5f8ae2580025f784f83041a615454a600097e2b78585514f82290780025f8ad453e02e614c16860008ade1514f8614c197e7a80025f8ad453e1e13058566a00097e2b784c1514d6615b080025f785853e01a514c158a0008ade1614f83065f515388000008ade1615453e0c102dc0097d45614c18ade1741fe8001e1615453e0c197e2b02a00097de13e0c106985515c68
  | 8, 0, 6 => 0x25f51585305e13e22b97600097e2b514f8305f96161d80022b785855165f304b648600097d853e0c1786108ae4b8001e1615453e25f304b68ee0008ade1614c197cef514d680025f8ade13e1453058554600097de161545068f83049780025f8ade1304745158571a0008ade1515853040b3e07480025f785456162b3e0c12c600097e2b785853045f3e17380022b615453e0c197de10c600097de1514c18acf8615ac8784f83065f515388ad8594a40097e2b78585514f83590d8
  | 8, 0, 7 => 0x22b785853065f516753ca00097d853e0c1785458ae4980025f8ade1614c1514f81fe000615453e0c197de18ae2a80025f78545614c1068f890e00097de1614f83062b5153480022b515853065f784f880a00097e2b784c11d1456152980025f8ade1304f85144d53600097e2b614f8305450b94b80025f8ade1514c1495856c200097e2b785851d1453056280025f8ade1614f817cc127625f8acf8514c1589e16161d90025f785855148a8acf839e1e1614c13e22b06a5f516759
  | 8, 0, 8 => 0x22b785453065f3e18560600078545614c197e2b3e0f580022b785453e25f3058567e0000025f78545614c10687470025f514c13e01a7858587600097de151585304748ae43897d45305e16161d8acf890e40097e2b514c13e1b07861d80025f785853e22b514c12ca00097e2b51585305e11d06e80025f785853e0c10694517e00097e2b78585514c13e080897de13e0c1515348ad8594a40097e2b7854561474304978001e1514c13e18594a5fa020008ad45304f897de16161a8
  | 8, 0, 9 => 0x22b615453e0c197c2e98600078585514f802e2b304ad897e2b784f8614a1514c158a4008ade1614c1514f897d6f80022b78545614c14965f9c60008ade1614f83053897e7580025f8ade1304f86154511200097e2b514c11d1e16161d80025f785453e1852862b8f225f8ade13e0c128545615c69001e1514c13e22b6165fa0a0008ad853e0c197d457852e80025f8ade1614c15145f1d200097d45304f88ade16157d80022b615453e02e97cc19b60008ad853e0c17854597e748
  | 8, 0, 10 => 0x22b514c13e1e16165f9fe0008ad45304f897d85785dd80025f78545304f88ad8503622b78545614c197cf802cfb90025f78545614c13e01a3fa22b784f897d855f9453056290025f78585514f88acc18f200097e2b514c13e1e10b84d80025f8ad85514f8229e17e600097e2b785853e0c15154f80025f8ade13e1453058526600097d45304f88ad857861980025f8ade1614f8514c12421e1614f88acc12b65f51538997de1514c18ace7614f86c240097d853e0c10ba2b5164b8
  | 8, 0, 11 => 0x25f8ade1514f83044d10200097e2b51585304f80b90080025f8ad453e185305e187a0008ade15158597cf8304b980025f8ad85305e1514f838a00097e2b78545304dd615b080025f614f83062b785d082a25f785853e0c12b62b5153490025f8ade13e0c14a54571a1e1614f897cc12da2b5164b90022b785853040b514f835a00097de1514f806985304a180025f8ad45305e1615766a20008ade1514f897cc1614a0897de151585304a18acf890e40097d85514f83062b0682e8
  | 8, 0, 12 => 0x22b785853e0c197d459d60008ade1514f81365f3066d80022b785855140b3e0c14960008ade1514f897d853059e878585514f88ac1a97cc12da40097e2b785451d185304a180022b785453e25f6157e67a00078545304f806a5f6157e80025f8ade1614f83054520a1e1514c197d855fa2b3e24398ade1615453e00b97cc19b640097e2b615453e0c17848680025f8ade1514c1614f810a0008ade16154597cc13e12180000097e2b78585304d65cdc0097e2b51585304de786048
  | 8, 0, 13 => 0x97e2b615453e0a87e5c0097e2b3e0c1615457862480025f784c13e04d8ad4592e0000022b78585514f802c8a70022b785453047497d855fa0000022b614f83065f5160e70025f8ade1614c1514f815200097e2b614f8514c17849a80025f8ade1514c13e04d6160000025f8ad453e1e13059a7000008ade1514f897d852edc0097e2b78585514c13e10f80025f8ad45614c13e02e09e00078545614c18acf897ce680022b615453e0c197c2e0b2000615453e0c102e2b7865c8
  | 8, 0, 14 => 0x22b785853e05f97cc19b625f8ade1514f85cd85305a190025f614f83041a785454be00097de1514c13e22b0684d80022b78545614c13be5f9c600097e2b78585304f85146c80025f78545305853e22b6aa00078545304f88ad8597e7880025f8acc13e145719e1876000615453e0c106a5f7867d80025f8ade16154525cc14960008ade1615453e25f3048b80022b78545304f86140b0220008ade1514c1615b097e7180025f8ad453e1e1614c165e0008ade13e0c16154597e738
  | 8, 0, 15 => 0x97d85514f88ade12cde2b78545614c197cf802c0690025f8ade1615453e08a20225f784c18acf839d45615c690000097e2b784f8614c154dc008ade13e0c16154597d2880022b785853e0c15165f98e0000025f78585514f82b63c70025f8ade1614f8514c116225f8ade13e185685453049d90022b614f83040b785458420008ade1515853065f3e004897e2b784c1514f86157373a65f8ade13e185305456852b90025f785853e08a8ad454d200097e2b614c1514f8784d48
  | 8, 1, 0 => 0x22b785453040b614f837600097d85514f8305d07865c80025f8ade1514c13e1856521e1614f88acc12b65f5167590000097e2b615453e0c10b9c0078585514f83041a97e2580025f785453e1853062b8de00097e2b784f8304a1515c680022b785453040b614f86c21e1615453e0c197e2b02e2c90022b785853e0c197d4501e00097e2b514c1785853e1a880025f8ad45304f87844d11a00097e2b614c11d1e15152f80025f8ade13e185514c129600097de1614f83045f8ae4b8
  | 8, 1, 1 => 0x25f78545304f88ac4d1220000022b784c13e25f615c170022b78585514f897cc12da00078585514f83040b8ae808001e1514c13e22b6165f93e25f784c18ad454d1853e1b090022b785853065f3e1454ee0008ade1614f83065f5154780025f8ad45305e13e1856a600097e2b514c13e185785e780025f8ad45614c10b8f81d222b615453e0c197de102c0990025f78545614c1068f839e0008ade1515853040b3e0ef80022b785853e1453065f9da00097e2b51585305e13e0de8
  | 8, 1, 2 => 0x97e2b3e145615c6784c17e64000025f8ad85305453e1fb7001e1515853065f8acf890600097de13e0c1615458adbc8001e1515853062b3e25f9020000025f8ade1514c1375b070025f8ad85514f8784c109200097de151585304748ace780025f8ade1305453e18569625f514c18acf839de16161d997de13062b51534614f83764008ade1614c197d453e0f280025f8acc13e1e1615454ce00097e2b514c13e1e16157680025f615453e0c17841a062000615453e0c18ade197dcf8
  | 8, 1, 3 => 0x8ade1305453e0d697d859e640097de1615453e01a3048a80025f8ad85305455cde18120008ade1614f897d45304ba897de1614c18ac1a514f85ce40097d85514f83062b0b82b80022b78585514f83040b97e00097e2b785853e145228828000008ade15158597cf8481c00785853e0c197e2b5154080025f615453e0c17841a79600097e2b3e0c1785454bdba80025f8ad45305853e1e17f200097d85514f8785f98ae3c80025f8ad453e185285e12a20008ade1515853040b3e2718
  | 8, 1, 4 => 0x97de15162b3e0e7614c128640097e2b78545614c13e11380025f8ade1615453048a1d200097e2b785453044d3e07480022b615453e0c197de178e00097e2b614f8514c17855480000097e2b304f8785856e5c0078545614c18ae4397e7180025f615453e01a784c17e600097d85514f80ba2b304ad800185514f83040b8ade174200097e2b615453e0c17860680000078585514f830625a01c008ad45304f897d7e7861d80000097e2b78545304f8135c008ade1614f822a5f516758
  | 8, 1, 5 => 0x25f8ade13e0c1615451960008ade13e0c102d855152980025f615453e22b305e17e200097e2b51585784f83051580025f8ad45304f85d98587600097e2b614c10b9453e0d68785456165f3e0ef8acc18f240078545304f897e2b61650800185514f8305e17425fa020008ade1514f822a5f6167980025f8ad4561474784c17e60008ade13e0c102d85515c6897de1305453e0d68ad855e640097de1614c18ad453e16e8000008ad85514f8305da9f5c0097de1514f88acc16159c8
  | 8, 1, 6 => 0x25f514c13e22b7858585600078545614c102e2b3e24380025f615453e0c10ba2b97225f784f83062b4d185515c690025f8ad855142e3e0c149600097d853e0c18ad457852d80025f8ade1614c117cf81d20008ade1514c13e17e61679897e2b784f8514c15898554640097d85514f83062b7843480022b784f83065f5158570e0008ade1514f8304a197d7e80025f78585514f83062b8d20008ade16154502cf83049780025f8ad45304f8785850a600097d85514f88ade1970b38
  | 8, 1, 7 => 0x25f8ad855148a784f837a0000025f8ad45305e13e1a970025f8ad85305453e0d67ee00097de1515858ace73052580025f785453e04d8acc12b60008ade1614f83040b5145f80025f785853e0c14d14592e0000025f8ad85514f80b88a797de13e185305a18ad4592e5e1615458acc18f25f3e27190025f8ade1514c13e04d40600097de1514c13e1798ae5280025f785453e08a8ad855e60008ade151585304f897e6480000097e2b614f83052f841c00001e1615453e0c102c1a7
  | 8, 1, 8 => 0x78545614c197cf8909c00615453e0c18add097dda80025f8ade1614f8514c127600097e2b784c1135453e0d6897cc13e22b615797854584240097e2b784f8614c15152b80022b785853e1453065f27200097de1515853062b1d06f80025f8ade1614c1514f85ce0008ad45614c1784f897e0180022b785853e1453065f57a22b785853065f02d453e0d690025f785853e0c1069454d200078545614c13e24397e8080025f78545614c13e22b8ca00000185514f83062b7867c7
  | 8, 1, 9 => 0x22b78545304f897d8500e22b78545304f897d8502c0890022b78585514f897c0b22a00097e2b514c10b9853e1b080025f784c13e22b615456f600097d45304f81362b7865c8785853e22b5164b97cc19b640097e2b78545134f83052580000078545614c197e2b3d5c0097d853e0c18ad45785d880025f785853e05f8acc12b622b785855165f02cf83052590022b615453e25f2d9e17e600097e2b514c13e1e16141d80022b615453e0c197de176a00097e2b614f83042e516108
  | 8, 1, 10 => 0x97e2b514f8785852adc00001e1514c13e25f8ad84700185514f83042e97e2ba020008ade1614c1514f897e6f80025f8ade1614c13e05f41a0008ade1514c13e00b6157e80025f8ade1304f86154553600097de1514c18ace7615b080022b614f83065f515e183a0008ade1514f897cc19b58080022b515853042e97cf83be1e1615453e22b06a5f3066d90025f8ade1614c117cf835a0000025f8ade1514f81348a70025f8ad85514f8229e12a222b784f8614c12865f515389
  | 8, 1, 11 => 0x22b615453e0c102de19f61e13e0c18ad454d25f6157e90000097e2b785853e05f229c0097de1614c18ad453e0eb80022b78545614c13e25f1ca00097e2b784f8614c1515ca80025f8ad853e1e1304a856a00097de1515851d22b3063c80025f8acc13e04d7854584200097e2b785453e0a1615a1897de16162b304ad514f85ce40097e2b51585304f8785ea80025f785853e1453062b8da0008ade1614f8514c197e688001e1515853062b39e5f3be00097de1515853062b3e0788
  | 8, 1, 12 => 0x22b785453044d97cf83be00097e2b615453e0c10b9e180025f615453e0c10ba2b74222b78545614c102e5f3e0ef90025f785853e1453062b26e0008ad85514f8784c197e6b80025f8ade1305453e0d66960008ad853e0c102de15152f80025f8ade1514c1134f86c20000025f514c13e22b786157001e1614f83041a97d459d600097de1514f8614c18ad9b88ade1514c197c0b614f86c24000022b78545304f85fa7970025f785853062b3e1454de00097de13e0c1615458ae488
  | 8, 1, 13 => 0x97e2b305e13e0de6154571a40097e2b78585305451d06c80025f8ade161545304f837200097e2b784c117d853e1b080022b514c13e25f7858560e00097e2b78585229453e17380025f8acf830585515e182200078585514f83040b8ae2580025f8ade1514f8614c110225f785853e22b305452b55d90025f8acf83042e6154571a00078545304f81365f8ae8080025f8ade1514c16144d1d200097e2b614f83045f7861080025f8ad853e0c17854552e00097e2b785453e0c1615928
  | 8, 1, 14 => 0x25f785853e0c18ad4592e0008ad85514f8305e197e6180000097d85514f83041a0b9c0097d45614c10ba2b3e2438001e1615453e0c18965fa020000025f8ad45305e1615a87001e1615453e0c18ae5f98222b784f85158571a5f304b690025f8ad85305e13e0de5b225f78545305855e62b3e24390025f8ad85305453e1e17ee0008ade1614c117e5f3e0ef80025f8ad855142e3e0c125e0008ad85514f822a5f785da80022b78585514f897cc19b600097e2b3e0c10b985515298
  | 8, 1, 15 => 0x97d85514f88ade17d1c0097de1615453e0c106a2b80022b78585514f897c8a9960008ad853e0c17854597e0d80025f78545614c139e2b90e0008ad85514f8305da97e7d80022b78585514f83065f9ca00000185514f83065f8adde7001e1615453e0c197e2b00200097de13e0c1615458ad2780025f8ad853e0c10b94517e00097d45614c1069e13e0de80022b785853e0c197c5f17a00097d45304f81362b785d080022b78545304f897d8514600097e2b615453e0c1785148
  | 8, 2, 0 => 0x8ade16154597c0b3e0c125e40097e2b784c13e04d5152980022b78585514f83040b31200097e2b615453e0a8305f9897e2b785453049d614f86c24008ad85514f8305da7867d80025f8ad45614c1784f840200097e2b784c13e04d515c680025f515853062b784f83b625f8ade1514f835985305a1997e2b784c151573614f86c240097e2b785853e0c117c598001e1615453e01a97cc12da22b784f83065f02d85515c690025f615453e22b305e129a0000022b785453e25f305807
  | 8, 2, 1 => 0x25f8ade1514f8229856860000025f78545304f80684d70025f785453044d8acf890e00078585514f83065f8ae2c80022b784c13e14571a5f9e600078585514f83065f02c1a80025f8ad853e0c15142e0a200097e2b51585305e13e02780025f8ade15144d3e0c125e00078545304f897d855fa5180022b615453e0c17865f0b20008ade1515853065f3e00680022b615453e00b784c17e6000001e1515853065f8ae4170022b785456147497cc12da00097e2b514c13e185784468
  | 8, 2, 2 => 0x185514f83062b785d09f225f78585514f806a2b304ad90025f784c13e22b5e54571a0000025f8ade1515853051370022b514c13e02e97d855fa00097e2b785453e1852299280025f8ad85514f87842e22a00097e2b614c178545840e280025f78545304f86162b12200078545614c197e2ba00f580022b514c13e25f6157e86e000615453e0c18ade197e7c80022b615453e0c197de102600097e2b614f83052f7861080025f8ade1304f81354517e00097de1615453e0ad3063c8
  | 8, 2, 3 => 0x25f8ad853e0c10b9454be000785853e0c102e2b51534897e2b784c1614f86c14573a65f8ade1304f85cd85515c690025f8ade1515853e0c134e0000025f8ade1615453e0c1797de1614c18ac1a514f835a40078545304f897e2ba018480022b615453e0c10ba5f9f60008ade1304f897d855f9c180025f8ade1514c13e18544200097de1614f8514c18ae4c80025f785853045f8acf890e25f8acf8614c1685e15161090025f8ad453e1e1305855de00078585514f83062b02c0a8
  | 8, 2, 4 => 0x22b615453e1e13065f9fa000615453e0c106a5f785da80000097e2b784f830529719c0097de1614f8069453049d800185514f83042e97e2b89600097de1614c1069453e17380025f78585514f88ac1a22a0000022b78585514f82da6d70022b78545304f81365f5fa00097e2b51585305257860480025f8ade1615453e0c124a22b785453e0c102e5f6157e997de1615458ac1a3e0c149640097d45614c18ade13e1fe80025f785853e08a8ad4592e00097e2b514c1614f8786208
  | 8, 2, 5 => 0x22b785853e0c102d459d600097e2b514c1785853e0e480025f8ad45305856c1e181225f785453062b069853e1b09785855165f304b68acf839e40097e2b304f8135e15152f80025f78585514f88acc12b600097e2b614f8305e117de880022b784f83045f97d855fa00097e2b51585784f83791580025f8ade1514c1614f840600097e2b785851d1453049d80025f78545304f88ac4d8be0008ad45304f81365f7867d80025f615453e0c17862b0ae00097de1515853062b1d2328
  | 8, 2, 6 => 0x25f8ad85514f80b8c17e600097e2b78585514f83052580025f615453e0c17422b97225f78585304f88ad450681690025f8acf830585515e149a00097e2b614f83045f7852f897e2b784f8614a1514c12764000022b785853065f5157070000097de1514c13e179949c00615453e0c197e2ba01de80025f8ade1614c1514f841a25f784c1514f835a2b616529001e1514c13e04d97e2b89600097e2b78585514f83049f897de1515853062b3e01a05640097e2b78585305453e0d68
  | 8, 2, 7 => 0x8ade13e145615c697cc19b640097d85514f83041a7842e80025f785453e08a8ad8594a00078585514f83062b97c198001e1614f83065f5162b92a00097d45614c1784f88adfd8000008ade1514c197d856b5c000025f8ade1615453e08a70025f615453e0c18ac2e8ba00097de1614f88ad453055c80022b51585305e137a5f9c625f78545614c16862b3e24390000097e2b614c1785455a9c0097e2b51585305e11d1ea80025f615453e0c18ade197222b784c1514f85ce5f6157e9
  | 8, 2, 8 => 0x22b78545614c13bcf89c600097e2b78545305853e1b0897de13e0c18ac1a6154571a40097d85514f83062b7840c80022b785853e25f3054558600097e2b514f8135e1305f980022b515853040b784f837a25f3e0c1785458422b61652997de1614c13e22b5141a5264000022b615453e0c102c2e70025f8ad853e0c17854584200097d853e0c18add05161080025f8ad85305453e1e159e1e13e0c18ad454d25f61679900185514f83065f8ade177a00097de1615453e0c18ae468
  | 8, 2, 9 => 0x1e1514c13e25f6162b8a60008ade1615453e0c197c9680025f8ad853e05f784c17e600097e2b61545784c13e0e08001e1615453e0c197e2ba0225f785855162b068f83049790022b785456147497cc19b600097de1515853062b3e01580025f785853e0c10694592e0008ad45614c197cf87860380025f614f83042e8ad454d200078585514f83065f06a6080025f8ad45614c1784f81ee00097de1514f8614c18ae5480022b785853e0c15140b51e25f784f8305454d22b615799
  | 8, 2, 10 => 0x25f8ad453e0c1685e187600097e2b784c1614f85156680025f8acf8305e1515856ea00097de1614f83062b5154980025f615453e0c18ade174200097de1304f81362b51534800185514f83062b7865f96600097d85514f822a2b7865c80025f8ade161545228f84960008ad85514f8305e102de380022b784f8305855165f70200097e2b614f8305e15146380025f8ad85514f8305e12520000022b78545304f802c4d700185514f83062b7865fa0e00078545614c18acf897e818
  | 8, 2, 11 => 0x185514f83065f8ade196a0000025f78585514f83041a70025f8acf830585515e16da1e1615458acc12b65f3e27190025f8ade1615453e0c125e1e1514f83062b06a5f6157e90025f8ade1304f85144d11200097de1614f83045f8ad3480025f8ade13e0c1615454a60008ad85514f83065f784018001e1615453e0c197e2b0720008ad853e0c10ba5f5167580025f8ade13e0c16154571a25f78545614c18acf8068fe90022b784c13e25f615454f20008ade1614c15157397e718
  | 8, 2, 12 => 0x22b78585514f83065f99e0008ad85514f83065f02c2e80025f8ad853e1e1305454c625f8ade13e0c149585515c6900185514f8305e19f62ba020008ade1514c13e04d97e7980025f78545614c18acf83fa00097e2b515853042e3e0de80022b784c13e04d97d459d622b78585304f802e5f5167590000097e2b7858551497495c008ad85514f83040b785da80025f78585514f83062b46e0008ad853e0c15161097e7d80025f8ade1514f8284c16860008ade1614c102d453e1738
  | 8, 2, 13 => 0x97e2b61545784c1461c0097e2b614c117de13e0de80025f8ade13e0c1615450d60000025f8ade1615452287470025f8ad453e08a785858760008ade13e0c16154597e7b8001e1615453e0c197c1a06600078585514f8306258ae80897de13e22b51534614c168640097d85514f83041a7865c80025f785855141a3e0c149600097e2b7858530474514d680022b615453e0c102de10ba0008ad85514f83065f7867d80022b78545304f897c4d98a0000025f8ad45304f80b84d7
  | 8, 2, 14 => 0x25f784f8305855162b96200097d85514f83062b784188001e1615453e0c102e2b06a22b615453e0c197de102de3900185514f83065f7862b96e00097e2b78585514f830466897e2b785453e0d6614c12864008ade1514c13e25f02c4d897e2b785853e1b0514c158a40078585514f83065f8ae258
  | 9, 0, 0 => 0x97e2b785853e1453049d897e2b78585305453e17380025f8ade1514c13e04d78ade1615453e0c197c0b897e2b514c13e1e16157688ade1615453e25f304b6897e2b51585305e13e0de80025f8ad85514f83042e797e2b78545304f86144d88ade1614f83065f51675897de1615453e22b3063c897de1614f83062b5153488ade1614f83065f5153880022b78585514f83040b797e2b615453e1e1305f9897e2b78585514f83048a8
  | 9, 0, 1 => 0x97e2b784f830585515c6897d85514f83062b785d0878585514f83065f8ae80897e2b78545305853e1b0897e2b614f8305e15161080025f8ade1615453e08a797d85514f83062b7865c897e2b78585514f830525897e2b78585305453e0d6897de1615453e22b304ad80025f8ade1615453e0c1797de1615453e0c18ac1a897de1614f83062b5164b88ade1615453e25f3066d897e2b615453e0c17842e88ad85514f83065f785da8
  | 9, 0, 2 => 0x78585514f83065f8ae2588ad85514f83065f7867d80025f78585514f83041a797e2b78585514f830497897e2b784f830585515298
  | 10, 0, 0 => 0x25f8ade1615453e0c17
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 104 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 104 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 644 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_576 : ∀ i, 576 ≤ i → i < 640 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_640 : ∀ i, 640 ≤ i → i < 644 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 4 640 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 644 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 (range_split wireD_ok_all_192 wireD_ok_all_256))) (range_split (range_split wireD_ok_all_320 (range_split wireD_ok_all_384 wireD_ok_all_448)) (range_split wireD_ok_all_512 (range_split wireD_ok_all_576 wireD_ok_all_640))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 644 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 644 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := [[(0x22222222222222222222222222222222, 1), (0xf000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
theorem z6_112 : ∀ i, 112 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 112 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 120 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_816 : ∀ i, 816 ≤ i → i < 828 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 816 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 828 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_736 : ∀ i, 736 ≤ i → i < 746 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 736 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 746 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 (range_split z8_384 z8_400)) (range_split z8_416 (range_split z8_432 z8_448))) (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split z8_512 (range_split z8_528 z8_544)))) (range_split (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))) (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split z8_704 (range_split z8_720 z8_736))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732514816546888744429168885760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (340282365732514816546888744429168885760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732514816546888744429168885760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340282365732514816546888744429168885760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_102643__k11

theorem PEqualNP.Outside.V_meta_102643__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732514816546888744429168885760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732514816546888744429168885760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102643__k11.upper, PEqualNP.Outside.V_meta_102643__k11.lower⟩
