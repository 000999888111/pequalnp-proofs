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

namespace PEqualNP.Outside.V_meta_96683__k11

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
def goal_63 : Nat := 0x3575757035f575f03775777337f777f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_f0v1 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_f0v1 : Nat := 0x3575757035f575f03775777337f777f
def roots_f0v1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f0v1
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (35, 3), (7, 5), (69, 5), (11, 9), (15, 13), (45, 13), (77, 13), (23, 19), (27, 19), (51, 19), (23, 21), (85, 21), (27, 25), (31, 29), (61, 29), (93, 29), (35, 33), (39, 37), (45, 37), (101, 37), (43, 41), (45, 41), (51, 49), (55, 53), (61, 53), (117, 53), (59, 57), (61, 57), (69, 65), (71, 67), (75, 67), (99, 67), (75, 73), (77, 73), (85, 81), (87, 83), (91, 83), (115, 83), (91, 89), (93, 89), (99, 97), (101, 97), (107, 105), (109, 105), (115, 113), (117, 113), (123, 121), (125, 121)]
def r1sG : List Nat := [7, 11, 35, 7, 69, 11, 15, 45, 77, 23, 27, 51, 23, 85, 27, 31, 61, 93, 35, 39, 45, 101, 43, 45, 51, 55, 61, 117, 59, 61, 69, 71, 75, 99, 75, 77, 85, 87, 91, 115, 91, 93, 99, 101, 107, 109, 115, 117, 123, 125]
def r2sG : List Nat := [3, 3, 3, 5, 5, 9, 13, 13, 13, 19, 19, 19, 21, 21, 25, 29, 29, 29, 33, 37, 37, 37, 41, 41, 49, 53, 53, 53, 57, 57, 65, 67, 67, 67, 73, 73, 81, 83, 83, 83, 89, 89, 97, 97, 105, 105, 113, 113, 121, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f0v1.map (· &&& dom_f0v1)
def goalM : Nat := goal_f0v1 &&& dom_f0v1
def NN : Nat → Nat
  | 4 => 13
  | 5 => 73
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xeebf867be518c0b8a287a5988497f8a77f30484d76e38a835d824a1032831cc22e369e3d279dd1be15a0d18b107640460e5bcaec
  | 5, 0, 0 => 0xd7fa3d6ed54d9060d480c2c2d317d4a4ce8f0ebfcc915a58c8f63d60c45403d1c3d42fa6bf6ec61bbe616461bd2a0642b8063932b6f30c90a88a9336a42a1687a17f192a9d00bc8b9b471995988d7b0b9648bb3293af03f69182e4dd917e645e89cb63a18915af7d8539b68e8497f8a780b6cbdb804be8f17ed0ee477a9dce1a77077e466b26028c66c2084762ea189159d580cb4f3db4ce4c391e9d4ae0ceda4a5db53d4a10da4f446ba7bd3b4fb7b82f35e1c22e65ed372ddaa2812c212d5e298e28a829544e5326b97d0423a35a6e212d3b50211a9a641874c5cd16b237ae166942cd1076404610137bc90d9d9fe80ba6a6fe0b58e00f0b0e8fec01bd925f
  | 5, 0, 1 => 0xfc2edb70f8c28abdf709e9d3f256c357efadf2f7ea58f416e8207a89dbd7ab1ada0c5179
  | 6, 0, 0 => 0xfcbf5e9df8c28abdf4c46691f1807a71efadf2f7ee993629eb3def64d6bf1679c2464475b32ffbeba36073d8a2053001a17f192a9e5dbd0a971a295c90d80d3585f37367833e4f9b7a9dce1a7a10dfc3798ca97c6b26028c4225bcda3f1067113e6155623d78bd5c2eea29f62e65ed372c212d5e257efb4715c3eba71076404605a9df12
  | 7, 0, 0 => 0x10764046
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0088008800aa00aa0088008800aa00aa0000000000aa00aa0000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888a8a8a8a8a8a8a8a80000000000000000a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0a8a8a8a800000000a8a8a8a800000000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a800a800a800a800a800a800a800a800a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08080808080808080a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a000a000a000a000a000a000a000a0008888888888888888aaaaaaaaaaaaaaaa888888888888888888888888888888888888888888888888000000000000000088888888000000008888888800000000880088008800880088008800880088008080808080808080808080808080808022222222222222222222222222222222222222222222222200000000000000000a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0202020202020202222222222222222200aa00aa00aa00aa00aa00aa00aa00aa00000000aaaaaaaa00000000aaaaaaaa0000000000000000aaaaaaaaaaaaaaaa0000000000000000a0a0a0a0a0a0a0a000000000000000002222222222222222
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa0000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8888888800000000aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88008800aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaa0aaa0aaa0aaa00000000000000000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa88aa88aa00aa00aa88aa8800000000aa88aa8800000000aa80aa80aa80aa80aa80aa80aa80aa80
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccd34d34f178b334d00020100cc514d347138b300034d10080fffffffffffffffffdb6eff7ffffff20888443febaffffbbddff208fff42213bb7dfefbf7fbccd34d34f178aaa38eebbb3d9aa8e328aacd66aa38c8222110aa000bae402022208249381c05579edf777bbd55e7934cde6f5579e000000015482134c08044451441031188002082089249aa861b2cc8642aa18482221105571cdf777bbd55c711444c260000092440200ccb2cb2c3a1d00df7000bddec000037dddeef000009a664b24000024910080
  | 0, 1 => 0xffffffffca653fffffcf3e5f2ffffff3cc8643ffffeebbb3d9fffff6dbbfdffffffdb6e2914fffff618b95cbffffca2ab359fffff6599b4dbffffc8222110fff3cffff379bffcf3fff0984fff3cf3cf178bfebaffffbbddffaebfffca653febac8222110ff79efff77bbffdc73ffdcce6ff28afff66b37fc823ffd0884ff20820800003bb7dfefbf7fbeedf7f3cf97cbbb7dc8222110ddfbedf7f7fbf77cf37dfcde6dd208df742213336db6dbd7eb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccc30c30f0783330c00000000cc000c3000003300030c000000038e38eeff7c00e380000e070038e0000000000000e3bb1d80000038e0000000000e3bb1d800000000e070000000e3bb1d800000000000000000000000000000038e000000000000381c00038efffffffc00e380000e070038e000000000000000000000000000000000000000000000ffc71ffffc7e3ff1c40000000ffffffffffffffffff1c44e27ffc71ffffc7e0ccf3cf3c3e1f00fff000ffffc00003fffffff0000038eec76000003ffff1f8
  | 0, 1 => 0xffffffff00003fffff0c3c1e0fffffc3000003ffffce3bb1d8fffff0000381fffffc0000000fffff00000003ffffc0000000fffffc711389fffffc0000000ffc30ffff0783ff0c3ffc0000ffc30c30f0783fc003fffb1d8ff000fff00003fc0000000000ff38efff0381ffc003ffc0000ff000fff00003fc003ffc0000ff00000000003330c3efbf1f8ccc30c30f0783330c00000000ccfbec30f3f9f330c30c3c1e0cc000c3000003330c30c3c1e0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x507c31a400a0f940a800f83286900283e50d2005050d25400507307480141f266d001f28696a0028397bb4005073172801404286919283e5072801c512ad4
  | 5, 0, 0 => 0x64a07104cac8a281c75540e28492aa83e504885647ca0e52aa0f8e0ccd541f1c503a9f280c7375507c71270ac941f283959143e3952b23e50189564a07040caa0f892849540e64512ab250507155
  | 5, 0, 1 => 0x507ca0e32aa0f941c0954143e39aaa83e18737564a0f8612aa0f8e284d59283e38b2a83e5091a5507ca0212a7c7032849541f2838429f28a07365507d91434ac8f941c0d591f5038c2a83e38a125
  | 5, 0, 2 => 0x64a0a0e08ac8f941c5d591f1c4572b23e381865507c70624aa0a0e3ce959283e28da941ca0fb95505020e6ea7ca0e040d4a0e647d8280507ca1a464a0a0412ac8a1f1c854a0e64a17ab2507c7065
  | 5, 0, 3 => 0x507ca096eaa0f8e041959141c718aa83e38a015507ca1b6eaa0f941cd15928282d1a9f1ca0a2c5507ca0e34ac8a0e06114f8e64516aa81c10a125647ca0c56aa0f8e28cd59282839029f28393bb5
  | 5, 0, 4 => 0x2828381045507ca0e6eaa071f28915914503912b2507ca095507ca0e00aa0f941add541f28387a9f1c5092d5
  | 6, 0, 0 => 0x64a0f941c298032507c706564a0a1f1c8d8f941cc943b600a0f941c0959283e38a066507ca321c3599141ca0f9c6647ca0e500d99283e50709600c8f941c0d40283e38a12564a0f941c6d941f2839902600c941f283959141ca0fb16
  | 6, 0, 1 => 0xa0f941cdd4f941cc9427664a0a0e3e118032507ca09564a0a1f1c2d991f1ca0a116507c7322849941f1cc8a38664a071f2899941f28c8737650507323e7980325050704564a071f2841991f1ca0a2e6647ca281cad991f28a070c6
  | 6, 0, 2 => 0x14141cc8fba6
  | 7, 0, 0 => 0x32507ca0e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 50 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 50 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 60 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 60 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 60 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 60 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 60 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f0v1 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f0v1 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f0v1 == dom_f0v1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f0v1 goalM u ys) : RunD dom_f0v1 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f0v1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
theorem z5_64 : ∀ i, 64 ≤ i → i < 73 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 64 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 73 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_f0v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f0v1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f0v1 roots_f0v1 goal_f0v1 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f0v1 goal_f0v1 := by
    have h0 : isConstB dom_f0v1 goal_f0v1 = false := by decide +kernel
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
end S_f0v1

theorem low_f0v1 : Lower dom_f0v1 roots_f0v1 goal_f0v1 8 := S_f0v1.noCircuit

def dom_f1v0 : Nat := 0x33333333333333333333333333333333
def goal_f1v0 : Nat := 0x3575757035f575f03775777337f777f
def roots_f1v0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f1v0
def pairsG : List (Nat × Nat) := [(69, 5), (45, 13), (77, 13), (85, 21), (60, 28), (92, 28), (61, 29), (93, 29), (45, 37), (101, 37), (45, 41), (45, 44), (60, 44), (60, 52), (61, 53), (117, 53), (60, 56), (61, 57), (69, 65), (69, 68), (77, 73), (77, 76), (92, 76), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (101, 97), (101, 100), (109, 105), (109, 108), (124, 108), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [69, 45, 77, 85, 60, 92, 61, 93, 45, 101, 45, 45, 60, 60, 61, 117, 60, 61, 69, 69, 77, 77, 92, 85, 85, 92, 92, 93, 101, 101, 109, 109, 124, 117, 117, 124, 124, 125]
def r2sG : List Nat := [5, 13, 13, 21, 28, 28, 29, 29, 37, 37, 41, 44, 44, 52, 53, 53, 56, 57, 65, 68, 73, 76, 76, 81, 84, 84, 88, 89, 97, 100, 105, 108, 108, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f1v0.map (· &&& dom_f1v0)
def goalM : Nat := goal_f1v0 &&& dom_f1v0
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x66605ef4
  | 6, 0, 0 => 0x66605ef4
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333333333333333300000000000000003333333300000000333333330000000033330000333300003333000033330000330033003300330033003300330033003030303030303030303030303030303022222222222222222222222222222222
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff20ab7ff003ff52fc3f0fc3e39ce737df6fffffffffe6f9becfcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00003ff003ff00f83e0f83e31cc731cf6368da3effe25896c7cf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x28406080806
  | 6, 0, 0 => 0x28406080806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 38 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 38 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 6 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 6 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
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
  scr dom_f1v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f1v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f1v0 roots_f1v0 goal_f1v0 7 := by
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

theorem low_f1v0 : Lower dom_f1v0 roots_f1v0 goal_f1v0 7 := S_f1v0.noCircuit

def dom_f2v0 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_f2v0 : Nat := 0x3575757035f575f03775777337f777f
def roots_f2v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f2v0
def pairsG : List (Nat × Nat) := [(11, 3), (35, 3), (11, 9), (11, 10), (26, 10), (26, 18), (27, 19), (51, 19), (26, 24), (27, 25), (35, 33), (35, 34), (43, 41), (43, 42), (58, 42), (51, 49), (51, 50), (58, 50), (58, 56), (59, 57), (75, 67), (99, 67), (75, 73), (75, 74), (90, 74), (90, 82), (91, 83), (115, 83), (90, 88), (91, 89), (99, 97), (99, 98), (107, 105), (107, 106), (122, 106), (115, 113), (115, 114), (122, 114), (122, 120), (123, 121)]
def r1sG : List Nat := [11, 35, 11, 11, 26, 26, 27, 51, 26, 27, 35, 35, 43, 43, 58, 51, 51, 58, 58, 59, 75, 99, 75, 75, 90, 90, 91, 115, 90, 91, 99, 99, 107, 107, 122, 115, 115, 122, 122, 123]
def r2sG : List Nat := [3, 3, 9, 10, 10, 18, 19, 19, 24, 25, 33, 34, 41, 42, 42, 49, 50, 50, 56, 57, 67, 67, 73, 74, 74, 82, 83, 83, 88, 89, 97, 98, 105, 106, 106, 113, 114, 114, 120, 121]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f2v0.map (· &&& dom_f2v0)
def goalM : Nat := goal_f2v0 &&& dom_f2v0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xfdcfa7bd
  | 5, 0, 0 => 0xfdcfa7bd
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc82ffc82fc3f0fc3f0e737de737dffffffffff9becf9becf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83e0c731cc731c368fb368fb896c7896c7
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x406080805
  | 5, 0, 0 => 0x406080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 40 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 40 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 5 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 5 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f2v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f2v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f2v0 == dom_f2v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f2v0 goalM u ys) : RunD dom_f2v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f2v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f2v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_f2v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v0 roots_f2v0 goal_f2v0 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f2v0 goal_f2v0 := by
    have h0 : isConstB dom_f2v0 goal_f2v0 = false := by decide +kernel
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
end S_f2v0

theorem low_f2v0 : Lower dom_f2v0 roots_f2v0 goal_f2v0 6 := S_f2v0.noCircuit

def dom_f2v1 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_f2v1 : Nat := 0x3575757035f575f03775777337f777f
def roots_f2v1 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f2v1
def pairsG : List (Nat × Nat) := [(7, 5), (69, 5), (7, 6), (15, 13), (45, 13), (77, 13), (15, 14), (30, 14), (23, 21), (85, 21), (23, 22), (30, 22), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (39, 37), (45, 37), (101, 37), (39, 38), (45, 44), (60, 44), (47, 46), (62, 46), (60, 52), (55, 53), (61, 53), (117, 53), (55, 54), (62, 54), (69, 68), (71, 70), (77, 76), (92, 76), (79, 78), (94, 78), (85, 84), (92, 84), (87, 86), (94, 86), (101, 100), (103, 102), (109, 108), (124, 108), (111, 110), (126, 110), (117, 116), (124, 116), (119, 118), (126, 118)]
def r1sG : List Nat := [7, 69, 7, 15, 45, 77, 15, 30, 23, 85, 23, 30, 30, 60, 92, 31, 61, 93, 39, 45, 101, 39, 45, 60, 47, 62, 60, 55, 61, 117, 55, 62, 69, 71, 77, 92, 79, 94, 85, 92, 87, 94, 101, 103, 109, 124, 111, 126, 117, 124, 119, 126]
def r2sG : List Nat := [5, 5, 6, 13, 13, 13, 14, 14, 21, 21, 22, 22, 28, 28, 28, 29, 29, 29, 37, 37, 37, 38, 44, 44, 46, 46, 52, 53, 53, 53, 54, 54, 68, 70, 76, 76, 78, 78, 84, 84, 86, 86, 100, 102, 108, 108, 110, 110, 116, 116, 118, 118]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f2v1.map (· &&& dom_f2v1)
def goalM : Nat := goal_f2v1 &&& dom_f2v1
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8f493a02778e44ab
  | 6, 0, 0 => 0x778e44ab
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f0f00000f0f00000f0f00000f0f00000f000f000f000f000f000f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffeb36dfeffffff20124222ffc00fffd2010fa3e8fe83ff80af2bc97cbf8f8ccb32cb249dcd55d57797f877f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffc3200cc4fffff00000000ffc00fffc0000f03c0fc03ff000f03c03c3f0f8ccb32c3200cc400000381f833b
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x101820019428406080806
  | 6, 0, 0 => 0x28406080806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 52 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 52 (i % 32)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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
theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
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
  scr dom_f2v1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_f2v1 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f2v1 roots_f2v1 goal_f2v1 7 := by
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

theorem low_f2v1 : Lower dom_f2v1 roots_f2v1 goal_f2v1 7 := S_f2v1.noCircuit

def dom_f3v0 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_f3v0 : Nat := 0x3575757035f575f03775777337f777f
def roots_f3v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f3v0
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (7, 5), (69, 5), (7, 6), (23, 19), (51, 19), (23, 21), (85, 21), (23, 22), (35, 33), (35, 34), (39, 37), (101, 37), (39, 38), (51, 49), (51, 50), (55, 53), (117, 53), (55, 54), (69, 65), (71, 67), (99, 67), (69, 68), (71, 70), (85, 81), (87, 83), (115, 83), (85, 84), (87, 86), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (115, 113), (117, 113), (115, 114), (117, 116), (119, 118)]
def r1sG : List Nat := [7, 35, 7, 69, 7, 23, 51, 23, 85, 23, 35, 35, 39, 101, 39, 51, 51, 55, 117, 55, 69, 71, 99, 69, 71, 85, 87, 115, 85, 87, 99, 101, 99, 101, 103, 115, 117, 115, 117, 119]
def r2sG : List Nat := [3, 3, 5, 5, 6, 19, 19, 21, 21, 22, 33, 34, 37, 37, 38, 49, 50, 53, 53, 54, 65, 67, 67, 68, 70, 81, 83, 83, 84, 86, 97, 97, 98, 100, 102, 113, 113, 114, 116, 118]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f3v0.map (· &&& dom_f3v0)
def goalM : Nat := goal_f3v0 &&& dom_f3v0
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68713095
  | 5, 0, 0 => 0x68713095
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff000000000000000000ff00ff0000000000ff00ff0000000000f000f000f000f000f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff42108ffc84ffc42d6b7be73bdad6d6bdef7ffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00000ffc00ffc00c6318e739ca52d694a7318ce76b5ef
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x406080805
  | 5, 0, 0 => 0x406080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 40 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 40 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 5 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 5 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f3v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f3v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f3v0 == dom_f3v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f3v0 goalM u ys) : RunD dom_f3v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f3v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_f3v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_f3v0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f3v0 roots_f3v0 goal_f3v0 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f3v0 goal_f3v0 := by
    have h0 : isConstB dom_f3v0 goal_f3v0 = false := by decide +kernel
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
end S_f3v0

theorem low_f3v0 : Lower dom_f3v0 roots_f3v0 goal_f3v0 6 := S_f3v0.noCircuit

def dom_f4v0 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_f4v0 : Nat := 0x3575757035f575f03775777337f777f
def roots_f4v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_f4v0
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (35, 3), (7, 5), (69, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (77, 13), (15, 14), (35, 33), (35, 34), (39, 37), (45, 37), (101, 37), (39, 38), (43, 41), (45, 41), (43, 42), (45, 44), (47, 46), (69, 65), (71, 67), (75, 67), (99, 67), (69, 68), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (79, 78), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (107, 105), (109, 105), (107, 106), (109, 108), (111, 110)]
def r1sG : List Nat := [7, 11, 35, 7, 69, 7, 11, 11, 15, 45, 77, 15, 35, 35, 39, 45, 101, 39, 43, 45, 43, 45, 47, 69, 71, 75, 99, 69, 71, 75, 77, 75, 77, 79, 99, 101, 99, 101, 103, 107, 109, 107, 109, 111]
def r2sG : List Nat := [3, 3, 3, 5, 5, 6, 9, 10, 13, 13, 13, 14, 33, 34, 37, 37, 37, 38, 41, 41, 42, 44, 46, 65, 67, 67, 67, 68, 70, 73, 73, 74, 76, 78, 97, 97, 98, 100, 102, 105, 105, 106, 108, 110]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f4v0.map (· &&& dom_f4v0)
def goalM : Nat := goal_f4v0 &&& dom_f4v0
def NN : Nat → Nat
  | 4 => 5
  | 5 => 44
  | 6 => 184
  | 7 => 50
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x580205e454d6050c5426c7974d8a77d623b6af94
  | 5, 0, 0 => 0xfcf3e247fc873940faaae91af8cfe17abcc3e985bafb878bb9409415b933f376b733fae2b614933db3481bebb1da6364aec906079c5319ac9877db5f8e821d5588f9711b871fca81811202ae804c9f12739a7ffc72dc846b6696b9fe662a65555ab446de5a5008a252ce60804fa25fa84856d27242837e28423245013ae6b7cb31006e0c277a7d7821b75eac2088de301d5cdd581aacac2716115022153118b0124c04780f3f6706053d082a0370534c
  | 6, 0, 0 => 0x5f69b5605e8f08d75df7de465dcd1f665a5a481659822c785958e43858635546581ebf06581e282a556db2bc4eb1aee14cea1acc4a2dd70349be19f446dc24024650754145d8c01445908aba43c4485f432f754742728cbe426489e2424668963efbfce23dc04e8f3da2da843d7bb7ed3bd661383b8f15533b18fcac3657410435944980348afbc3336832613077f1ef2af57cfd299baebf28908382286ce31228543714275ecb3d24c1637320c7d9d51f11670f1caf98711b05de471aacac271a5b053f1983979914c82a0412380a63119c292c106e23820da8e6290c4e8ef80b08013709186a410692abc102bfda8502beb2d6022e729c012c724b0114fd4d
  | 6, 0, 1 => 0xb2c92b20b238d081b1762919b11304aeb04b8481ad63d637aa827f77aa7b791da9c77778a98db5b7a94930aca8942522a630e17aa498e9eca399656ba208c3b9a0d733369e49730d9d77b31f96959f6d95cddcb094c6b29193f4ba7b90aa099d9013f4ca8e1030608ce78b4a8c581b4e89af59a1889dd7a186e864de868358c9844a6d598361d5b482cd45ef8144478f7fa145177f37cb937edc3d2c7ea872527a68595e79d1f99278fcdccb78ab83217855b7e17775d446765e0fb675c17fa4739a7ffc730ec94c7247451b707bbd356ee738176db63a486cd86f6866aafd08665caa36662a6555658ed9ad64fab9e864d9f1f862c4e27c6295b63860b2744a
  | 6, 0, 2 => 0xfd91a7ddfd8c0d98fd85073efc1b1db3f9e08cabf6e96c99f6b48bd3f6a2f38cf62b772cf5c528aceff2c25bef68fe9def49637aee9ecd85ee446bd1e9b0c5d5e8a5019de89afa76e57736dfe47e2edae265389fe1fa6bdce1bd4418e02afdd3dddb3a4bd9d82938d66f10b0d66b63d5d5e86c57d50b2502d4625615d31e44e8d20377ecd0d7744dcf11d3c3cf0f9af3ce9cdf21cd4a84e3cb70de49c9b35f82c8075f04c6687131c5631676c4e9de09c445c6efc165cdf0be8102c4bc48f5b2bb30a4ceba3c0a75b8044809b7cf5790b7c02e1db72d9833b43f0586b2ea0208
  | 7, 0, 0 => 0xfaddd428f9e08cabf6b48bd3ef68fe9def0cd621ec985c28e31e5425e1972e81ddb64fbcda924b58d7e3e538d50b2502c71e59b7c66b5eeebd4df093b27414bbad0d506faa7b791da648d36ea399656ba23395469c6fd2ce941cdc948a3a766887a5680a8361d5b475562f656db63a48668e7baf665caa365f1674345a47abf457bce42247d0d10c467f527643a23ef541091f0b3d7bb7ed39d576f3359449802edbf1d92c560100275ecb3d21e6e6be20f5d3011aacac27144eae2d0da8e6290afbaf2306e3f33b
  | 8, 0, 0 => 0x1aacac27
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c00000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00008888000088880000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aa000000aa000000aa000000aa000000a8a80000a8a80000a8a80000a8a80000a8a80000a8a800008888000088880000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000000000000000000088880000888800008888000088880000777700007777000077770000777700005f5f00005f5f00005f5f00005f5f000055ff000055ff000055ff000055ff000055550000ffff000055550000ffff00005555000055550000ffff0000ffff0000555500005555000055550000555500003333000033330000333300003333000033330000333300000000000000000000222200002222000022220000222200000f0f00000f0f0000ffff0000ffff00000f0f00000f0f00000f0f00000f0f00000a0a00000a0a00000a0a00000a0a00000303000003030000333300003333000000ff000000ff000000ff000000ff000000aa000000aa000000aa000000aa000000000000ffff000000000000ffff000000000000aaaa000000000000aaaa00000000000000000000ffff0000ffff00000000000000000000f0f00000f0f000000000000000000000aaaa0000aaaa00000000000000000000333300003333
  | 0, 1 => 0xfc000000fc000000fc000000fc000000fafa0000fafa0000fafa0000fafa0000fafa0000fafa00000000000000000000fafa000000000000fafa000000000000fa000000fa000000fa000000fa000000f8f80000f8f800008888000088880000f5f50000f5f50000f5f50000f5f50000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000c0c00000c0c00000f0f00000f0f00000a0a00000a0a00000f0f00000f0f000000000000000000000f0f00000a0a00000f0f00000a0a00000f0f0000000000000f0f0000000000000f0a00000f0a00000f0a00000f0a00000f0000000f0000000f0000000f0000000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000eeee0000eeee00000000000000000000eeee000000000000eeee000000000000ee000000ee000000ee000000ee000000ecec0000ecec0000cccc0000cccc0000e0e00000e0e00000e0e00000e0e00000dddd0000dddd0000dddd0000dddd0000cccc0000cccc0000ffff0000ffff0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc00008888000088880000cccc0000cccc00000000000000000000cccc000088880000cccc000088880000cccc000000000000cccc000000000000cc880000cc880000cc880000cc880000cc000000cc000000cc000000cc000000c8c80000c8c80000c8c80000c8c8
  | 0, 2 => 0xffff0000cccc0000ffff0000cccc0000ffff0000cc000000ffff0000cc000000ffff0000c0c00000ffff0000c0c00000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa00000000000000000000ffff000055550000ffff000055550000ffff000000000000ffff000000000000ffff000000000000aaaa000000000000ffff0000000000000000000000000000fff00000fff00000fff00000fff00000fff00000fff00000ff000000ff000000fff00000fff000000000000000000000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ff000000ffcc0000ff000000ffcc000000000000ffcc000000000000ffc00000ffc00000ffc00000ffc00000ffaa0000ffaa0000ffaa0000ffaa0000ffaa0000ffaa00000000000000000000ffaa000000000000ffaa000000000000ff550000ff550000ff550000ff550000ff000000ff000000ff000000ff000000ff000000ff000000aa000000aa000000ff000000ff0000000000000000000000ff000000cc000000ff000000cc000000ff000000aa000000ff000000aa000000ff00000000000000ff00000000000000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000cccc0000cccc0000fcfc0000fcfc00000000000000000000fcfc0000f0f00000fcfc0000f0f00000fcfc000000000000fcfc000000000000fcf00000fcf00000fcf00000fcf0
  | 0, 3 => 0xffff0000ffff0000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000ff00000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000ffff0000ffff0000cccc000000000000ffff0000ffff0000cc000000cc000000ffff0000ffff0000c0c00000c0c00000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00008888000088880000ffff0000ffff00005555000055550000ffff0000ffff00000f0f00000f0f0000ffff0000ffff00000000000000000000ffff0000ff000000ffff0000ff000000ffff0000ff000000ffff000000000000ffff0000ff000000ff000000ff000000ffff0000f0f00000ffff0000f0f00000ffff0000f0f00000ffff000000000000ffff0000f0f00000000000000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x84211424929ffffffffffffffffd77dfffffff810410ffc047ff204f83e27c8fc2ffffffffffffffffd77dffd6b59ebcf39d6b59810410ad6b75679ef52948a98610294a61430c607c1d83703d003fb800dfb000007efbef0000000000052948a986105294881041052948a98610294a67efbef294a61430c6294a61430c60000028820007c1d83703d07c1d83703d003fb800dfb003fb800dfb000007efbef000006acb29000007efbef00000288200
  | 0, 1 => 0xf83e27c8fc2ffffffffffffffff810410ffc047ff204f83e27c8fc2fffffd77dffd6b59ebcf39d6b59ebcf39d6b59c34d39d6b59ebcf39d6b59810410d6b59ebcf39d68006bc200d6b59ebcf39d0340688f00ffffffffffffffffd77dfffffff810410ffc047ff204f83e27c8fc2fffffd77dffd6b59ebcf39ad6b75679efad6b77efbefad6b75679efad6b75679efad6b7000000ad6b75679efad404567004ad6b75679efa82a25409c2ad6b75679ef
  | 0, 2 => 0xffeb77ffbefffea67ffbc6ffe157ffb2dffffffffffffffff810410ffc047ff204ffc047ff204ffc047ff204ffc04010000febfbffcffbfebfbfd8fd2febfb810410fd7f77effeffd7e67effc6fd4047ef204fc3f37ecfebffffffffffffffff810410ffc047ff204f83e27c8fc2f83e27c8fc2f83e27c8fc2f83e2000400f82a27c8bc2f83e27c8fc2f80007c8200ffffffffffffffffd77dfffffff810410fff5dffff3dffc047ff204febfbffcffb
  | 0, 3 => 0xffffffff614ffffffd8fd2ffffffd8610fffffebcf39fffffd77dfffffffd77414fffffd50dd2fffffc34d39ffffffffffffffffd77dfffffff810410fffff9534d6fffff810410fffe67fffc6fffe67ff604fffe67d8fc2fff5dffff3dfff5dfff614fff5d810410
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8421042082018c678dd75f18c6780000718c6780000018c000dd000180600c07400000701c71f000070000070000001c7180000000000000007000007ffff8fffff8ffffffe38e7e7f9ff3f8bfe73fff22fffe73987fffffe73987228a05ad68add7585ad6880000018c608dd75839ce7ffffff39ce79c30c718c678c104718c60add75807c1f83f03f00c0781d01f003ff800fff0006780075f000007fffff0000063cf38000000dd75f000002dd758
  | 0, 1 => 0xe0380700f80def7fefdf7fdef7f800000dec006fd000d83606c0f40c631f000007e739873efb8c631863cf38c6318420820c631801c718c6318000000c600063c718c600063c000c030061cf18c0300600f00bdef7dfffffbdef7d228a7bdef7800000bdc005ff000b82e05c0fc0a52975228a78421043cf38e739f7228a7a52977fffffa52975228a7a5297000007a5297000000a5007522007a5000522000a0287500887a028050088084217420827
  | 0, 2 => 0xffe977ff8a7ffe807ff880ffe107ff820ffc67fff75fffc67800000fff987ff8a0ffc007ff000ffc000dd000ffc00000000fe3f87fcff8fe3f87c0fc0fe3f8000000fd3f77e2fe7fd3e07e2fc0fd0007e2000fc3f07e0fe0f8fe7fddfdff8fe7800000f8c007dd000ff3f87e2fe0f83e07c0fc0f83e00c0740f83e0000000f82807c0880f80607c0740f80007c0000e739f73efbfe739f5228a7e739f000000e731873ef38e700073e000e639873cfb8
  | 0, 3 => 0xffffffff000ffffffc0fc0ffffffc0000fffffe3cf38fffffd228a7fffffd22000fffffd00880fffffc20820fffff8dd75ffffff800007ffffff228a0fffff9c30c7fffff800000fffe07fffc0fffe07ff000fffe07c0fc0fff187fff38fff187ff000fff18000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xb32cb984b2e0c1a4b32cbba496e0c1b4b32db994
  | 5, 0, 0 => 0x12cf1b7111405996e0f2b5019ac952e6940669654b9b500e139ec9c54066b32d5155016659e2ead40599654b9c50165c153471735996e139e6012dc1536714059965cae95016659e70214066b32cc9f501665b833b940593ce22555
  | 5, 0, 1 => 0x12dc273a6d405996e0f185016659e70e9404b3c15c44501665952fb940664e5cd1b5019a5852a5d40593c1dc445016659e71114066b21ca975016659e15114066b32ca97500e139ecbc140599679bc55016659e2f1140593c69c445
  | 5, 0, 2 => 0x1665972c554059963dc445019accb405d40273ce2ae15019accb285d4066b32c995501665a73a5d40599654bb5500e139ec7c94059709ce9a5012cf3889854059960ca975
  | 6, 0, 0 => 0xcd6539e0e29acb83c693ee6cd2d3853c5da5b83c6d3ee6cce13853c69b3383d653d26cd665a73c29b35996e070f6b32dc273da1accb70793af6cd653873c5d9c273d665f06cd665b81ea5b3594e798d66b32dc273c05b35996e0f146
  | 6, 0, 1 => 0xcd2dc273c15b34b4f64f346cd665b81e55accb3c293ee6cd2dc271f69b3383d2d3de6cd2d39e0a299c273d9ace36cd2dc273cb5b359709cf076b32cf384f0daccb3ce13eb6cd65c27353daccb3c5d3ee696e13e63d61b35996e139e6
  | 6, 0, 2 => 0xcd2d3b83cf1b3599678fc56b32d3833c5daccb4e79c026cd65c273cb1a5a73c6dc356b2e13833c69b3384e782876cd665b83c81accb7038f1c6cd65c273c19accb70793ee6b32cf388bb9acb84e7a4f1696e13833c6db34b4e799e26
  | 6, 0, 3 => 0xcd65c0e3c69b3384f64f476b32dc271e71accb70793806969cf667185accb7078ae96b32d39e0629a5b83c153ee6cd665a72a5db34b7038f1b6b32dc663c99b359969cf136b32d39e2ed5acb83c1d3ee6b29cf1a70d5b35996e0ab06
  | 6, 0, 4 => 0x16659e71116cb84e781876cce0f594f21b34b709cf046cd65c1e434daccb4e79c356cd665a73ce5a5b84e7abf26b32dc273c0d8066b32ca975b32cf384f11accb3d99c446b32dc153c71b359709c7cc6cd6658e3c5daccb4e785356
  | 6, 0, 5 => 0xcce139e8d95b35996e0f0e6cd665a71e5da5b84e781856cd65c271e69b34b7054f1b6b32dc1e4ea1b3383d2d3d16b29cf0770d5b35996e0f296cd665a72ef9accb70792ee6cd2dc271e6daccb707938d6cd6659e1439b3593ce13bf6
  | 6, 0, 6 => 0xb32dc273cb9b34b707828e6cd6658a3c55b359969c50f6b32d3e63cd9b34b7164f246b32dc271fa1accb4e78b966cd65c1e0e39accb4e79aef6cd2cf384f75b3593d2d3c06cd665953c5da5a73c15c356cd65c4b3c89b3597054f1a6
  | 6, 0, 7 => 0xcd66595705db34b70791df6b32d3b83c59acb84e68f1c6cd65c270e3da5a73ce1ae16b29cf667155b35996e0f15696e139b3c71accb709cf106cd2cf594f09accb3c9dc376b32dc1e1db9a5b84f64f5b6cd665b84e3db34b709cf5a6
  | 6, 0, 8 => 0xb32d38a3c71accb703d3ee6cd2dc053c55acb84f98f4a6cd64f384f41acb84f2cf4e6cd2dc270a3db359709cf126cd665a73ca9accb4ee0f3d6b32cf386b11accb709ce6a6b32d39e702db359701cf156b32d3973c71b3384f2cf4d6
  | 6, 0, 9 => 0xb32d39e719db359709cf4c6cd653b83cedaccb3c39c356cd653973c69accb709cf1c6cd665b84e65b34b709cddc6969cf597181accb4e785676b32dc1e0639aca73d2dc546cd2d3973c6daccb7078aee6cce139a3c6daccb709cf696
  | 6, 0, 10 => 0xb32dc033c55b359969c7b9696e13853c71b34b709cf1b6b32dc27063da5b83d653ed6b2e0f4b4fb1b3594e28f1a6cd665b83c31b34b709cf116cd665a73c259c273d9a5e46cd2d38a3c6db34b3ce13c16b2e13873c71accb707870d6
  | 6, 0, 11 => 0xb32dc273c75aca73ce1ad56b32cf1570d5b3384e1cf1b6cd665a73c5db3594f2cf326cd65c273c69accb4e3dc356
  | 7, 0, 0 => 0xcd665a77078bbe6b29cf4b7159f34b709cf590ae02ccb70793ee6cce139eb32f2b80cd2dc273c15accb707b327dcf99c273d665c67019acb84e783b6696e13d93d71eccb709f31ed4e0335996e139e6b2e139ecd2f8b80cd665a73c29b3599679c278af9a5a73d65c627
  | 7, 0, 1 => 0x96e139ecd679380cd665b84e3db34b4e7acb866f9accb709cf157cd6659e709cfbe6b2e0f4b4f4deccb4e7b338dee0335996e0f0e6cd665b83c9c7380b32d39e70d5b359709e59e9ee02ccb709cf036b32d39ecce1abe6b32d39e7029eccb709cf6606f665b83d993a57
  | 7, 0, 2 => 0x19acb84e78d300cd2dc273c6dacb84e7b34b92f9a5b83d653a37cd65c273d2c3be6b29cf4b70c5f34b707aca7bef9accb709cf30796e139ecd66bb80b32dc273c71b35996e139e1ef665b84f98f1c7cd665a77079f3e6b2e13cb3c69f359707a5a742e0335996e0f156
  | 7, 0, 3 => 0x334b709ec9e36e03359969cf176
  | 8, 0, 0 => 0x335996e139e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 44 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 44 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 115 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_0 : ∀ i, 0 ≤ i → i < 64 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_64 : ∀ i, 64 ≤ i → i < 115 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 51 64 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 115 → wireDOK i = true := (range_split wireD_ok_all_0 wireD_ok_all_64)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 115 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 115 then wireAt i else 0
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
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_f4v0 goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_f4v0 goalM u ys := cutHitH_sound h
def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_f4v0 == dom_f4v0) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435761 zs symsG zs (hk 2654435761 zs)
theorem ori_ok {u ys} (h : RunD dom_f4v0 goalM u ys) : RunD dom_f4v0 goalM u (ori ys) :=
  pickMin_runD 2654435761 ys h symsG ys (hk 2654435761 ys) symsG_ok h
def Z (s : Nat) := bar dom_f4v0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435761 pool6G cutHitH s
theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_32 : ∀ i, 32 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 32 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
theorem z6_176 : ∀ i, 176 ≤ i → i < 184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 176 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 184 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
theorem z7_48 : ∀ i, 48 ≤ i → i < 50 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 48 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48))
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
  scr dom_f4v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_f4v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f4v0 roots_f4v0 goal_f4v0 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_f4v0 goal_f4v0 := by
    have h0 : isConstB dom_f4v0 goal_f4v0 = false := by decide +kernel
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
end S_f4v0

theorem low_f4v0 : Lower dom_f4v0 roots_f4v0 goal_f4v0 9 := S_f4v0.noCircuit

def dom_f5v0 : Nat := 0xffffffff00000000ffffffff
def goal_f5v0 : Nat := 0x3575757035f575f03775777337f777f
def roots_f5v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

namespace S_f5v0
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (69, 5), (7, 6), (11, 9), (11, 10), (26, 10), (15, 13), (77, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (23, 21), (85, 21), (23, 22), (30, 22), (26, 24), (27, 25), (30, 28), (92, 28), (31, 29), (93, 29), (69, 65), (71, 67), (75, 67), (69, 68), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (92, 76), (79, 78), (94, 78), (85, 81), (90, 82), (87, 83), (91, 83), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [7, 11, 7, 69, 7, 11, 11, 26, 15, 77, 15, 30, 26, 23, 27, 23, 85, 23, 30, 26, 27, 30, 92, 31, 93, 69, 71, 75, 69, 71, 75, 77, 75, 90, 77, 92, 79, 94, 85, 90, 87, 91, 85, 92, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [3, 3, 5, 5, 6, 9, 10, 10, 13, 13, 14, 14, 18, 19, 19, 21, 21, 22, 22, 24, 25, 28, 28, 29, 29, 65, 67, 67, 68, 70, 73, 73, 74, 74, 76, 76, 78, 78, 81, 82, 83, 83, 84, 84, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f5v0.map (· &&& dom_f5v0)
def goalM : Nat := goal_f5v0 &&& dom_f5v0
def NN : Nat → Nat
  | 5 => 5
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd30ba3b6a0966bff906dd6e278e29855415693c2
  | 6, 0, 0 => 0xebdf5c7ed154c8cac8a7906d9b834ef19391ce6e78e2985549f66eec44bfa0bb35d5515a344c15511269955c
  | 7, 0, 0 => 0x78e29855
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000cccccccc00000000ffffffff000000000000000000000000ffffaaaa00000000ffffaaaa00000000ffff000000000000ffff000000000000ffaaaaaa00000000ffaaaaaa00000000ff00ff0000000000ff00ff0000000000ff00aa0000000000ff00aa0000000000ff00000000000000ff00000000000000fcfcfcfc00000000cccccccc00000000f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000c0c0c0c000000000f0f0f0f0000000000000000000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa0000000055555555000000005555555500000000333333330000000033333333000000000f0f0f0f000000000f0f0f0f0000000000ff00ff0000000000ff00ff000000000000ffff000000000000ffff000000000000000000000000ffffffff
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffffff410208fffffffffffffffea01fff880fffffffffffffeabfc9fc5fe2faaff27f17f8beaaa01fc5880ffffffffffffebd7cb7e7af1daf5f2df9ebc76bd7cb74102085cecdb2fbf7df1755ff93e77f3a2a801b062028c4c9341020850a0d2061438815403603a01d00057f8001dfc000000befdf7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff819f34ffffffe000000fff033fffccbfffc001fff000f0d033fe78cbfc03fc1f80fe0f000307e00c83c00001f800000fefcf019f34c3c3c31e78f1c0f0f0c01830403c3c300000000ceccb019f34f0340cf91e32f3f2fcc1b87343cc4cd3f9832cf0f0f3861c38c3fc03e07f01f000fff8003ffc000001ffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x12141c30d50040706142d40101c183895244070a0e198012141c70f5
  | 6, 0, 0 => 0x90a0e1870c6244070a0e1589101c28304624405070c0989101c1c3036244070a0e19880e0e18508620385070c01890e141c301620385060e4d890e141c3116
  | 7, 0, 0 => 0x9101c283866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 50 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 50 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 20 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 20 0 = true)
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_f5v0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_f5v0 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_f5v0 roots_f5v0 goal_f5v0 8 := by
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

theorem low_f5v0 : Lower dom_f5v0 roots_f5v0 goal_f5v0 8 := S_f5v0.noCircuit

def dom_f6v0 : Nat := 0xffffffffffffffff
def goal_f6v0 : Nat := 0x3575757035f575f03775777337f777f
def roots_f6v0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_f6v0
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (35, 3), (7, 5), (7, 6), (11, 9), (11, 10), (26, 10), (15, 13), (45, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (51, 19), (23, 21), (23, 22), (30, 22), (26, 24), (27, 25), (30, 28), (60, 28), (31, 29), (61, 29), (35, 33), (35, 34), (39, 37), (45, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [7, 11, 35, 7, 7, 11, 11, 26, 15, 45, 15, 30, 26, 23, 27, 51, 23, 23, 30, 26, 27, 30, 60, 31, 61, 35, 35, 39, 45, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [3, 3, 3, 5, 6, 9, 10, 10, 13, 13, 14, 14, 18, 19, 19, 19, 21, 22, 22, 24, 25, 28, 28, 29, 29, 33, 34, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_f6v0.map (· &&& dom_f6v0)
def goalM : Nat := goal_f6v0 &&& dom_f6v0
def NN : Nat → Nat
  | 4 => 48
  | 5 => 395
  | 6 => 1290
  | 7 => 838
  | 8 => 45
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xeb51054be68a93adda66bdbad638081dd29168e1d206459ecfd93896cf2be77ecb96521fbaff7571b595a1adb29a4c2f97e6943195b6572f9220c1d08eb80e298e65156f8516a1347cf626417bd558ee758ac2e56f3a040468b1f1fb66c5123366bf605e656f41fe647638ab62b28f58601bbc695ef862a7500a44a44b4989e94868f9ce43847ad632425888311ece88293cff092524bdba21d19bad1e7964741b8bc2d51598df6b130beafb128c2fa9094ec8e506d32eb9049ce4ea02c0abde
  | 5, 0, 0 => 0x29e5c4742979429529680c0f294a7137293cff0929112ddf28f219f727afb4f82664ae0825b0037a2558fdcc252fc34e24e589fa2470569a2467b5582237d1fb220342a421f07b4920d6c2b41fb314311f0393751e5c71ed1d422fe51c36e5db1bcfea2e1a8611861a68e32d19663ba817e2402816cfbfc3146a543b133d91f212d477cd1187d85210dd996a10bfd6ad1022fb040f2b0f170f0e3a5e0ed6165c0e4c61410d8a09d20d603d370cfc42e10bf913970aece1530aa08af60a8a1814080e573f079913cd07103ed5068e081b0672930005b8ed7804a83ca904919a4d03817df702fdbbfa02c0abde00fb755200e20aa800d4b1350093d746004ecb86
  | 5, 0, 1 => 0x53de737c530583af52ba4ef1525c3ba9523abbd751aca96c50a97a22509831bd4f8c3efc4f595bc24f2456614f16e6264ed9442b4dd0a6934b942d964b8b58254b227d7d4b1f02ad4aa4299f49ac5d9f49a0fa55490edcb6490348e74874f47d486f42a847f13280478d898e471f2448461bf4fe44e0551544c23dec446271a243deafa5426b31bf424df20c40a844f13f9878123e87f6363d489ddd3d3087883c5373863c0b44b93adb49a33a59a5613a02f2a9399af2293932287537cbf61237b7b61836f2222536c8c6c834530eef33a5810d3323900433101ed232bb1b9a318f20f330d2c7602faee9b62f92fe322e8e8f4e2e8aaa6a2cc044852bd2f234
  | 5, 0, 2 => 0x7fa4f7ab7f97c6607ebeac857d4d027a7cdc96f87bd7532d7ba4673d7b70c49e7b0b1ac378b04a22781bdc3d77663979775368ef769099c4745b260c7307604172d3bda271d91ad571bb731a719a17eb70cf046d70c54be86da256ad6d93fb896d6c55116d4db4db6c7f4e386b72ee926b0493db6a5eb24c69ea997068b9ea8b685d076d68003ab9675380ca66c6837e668d9f056642c18164dc652d64b98cf36435b7a463bca6996346dfd0632759fe62cd40e762c0018662b28f5860fddfd060b1636e601a33145fe03dcc5ea6088b5e46f3285df120dc5d22a2905d06c7985a4c53035a3007ee592cd8a4589d2ebd57c049ed573aa52f56b6e332569a9087
  | 5, 0, 3 => 0xa4ec0d0ea44d0156a4454e38a38e6c3da3421eeea235ecaaa1d3091ba082eabb9f7fbb719f2554d19f1b2f8d9edd0c299e5fc6009e45967e9d01f8cf9cbc701f9caf57bb9c8378499c0c56589aca894e9a21146d99399cab9905fa0c974583f7973a61d095ca915b9584444f95580c6a9530822394d8159794c8bb8b93fa4b9d93f3c61b92de062e92dbcad691a6881f90ec3c2c906657f68f84e1ac8e4b7fe48d34d3b28c04d89c8bb3b0048bb1fc3a8b9cd0e68b8283aa8a36755089068d9388ecbb2e884798ac87f255c186aa09998627e6b985297eb284edda84834c256a81e0ee1381dc44ab81a6b70881996e5480c584948090cfb38090355d8032bcc9
  | 5, 0, 4 => 0xc7168bc0c605dc96c4ea3898c4b8e685c3748ca4c2b11f11c27a61ffc1aafc75c0b11766bf04af68bef8c04fbe01801ebd90c7b0bd2e9b2abd28ab21bcf90ed1bc7ead6ebc16a516bc16a004bb5e32ddbae34d0ebacee857b9c3525ab9913dcdb7e7ea67b7839c6eb734c600b716b077b6879b3cb667a86cb5a313dbb595a1adb57ca10db5647922b48b3b3cb4277aabb3814297b32593d8b2d75c4bb255f605b1891ae0b0dbc9c8b05807cbaf7f8fbdaf018a9caecb16feaebc8da9ae68ea78addf01feadc106c1adaaf635ad2f6558ac95a44eac4e3e2cabb35f92ab4d3b38aaccce33aa56679da9b8d6b2a8a7ab42a7cbaabea6c185d1a5ac8b3fa561c9f9
  | 5, 0, 5 => 0xf882cea6f87e30c2f7d9b9eef6bd09cef67c301df5515408f4bbcd45f46bade7f43c11f3f4380b48f3ec9002f3b84ff6f338e2a9f0a94a6aefe32a27ef9f8274ede39bdeec8e7408eb4f453beb423a66eafeab2feafac64beab0b234e9cd2683e917695be8ac9e69e6a26719e64cc734e4d05a72e46f5fe8e33e08e4e2826f33e1fedb10e0bcbce3df6c9e83df5db79bde81e536dd638065dc99e4d6dbc8eaffdb96b58cd69ad475d63e4e59d5e80d53d5d58959d580e787d546c0a2d53b1f0fd39c7eddd315a6f5d10aea11d0b72f62d07b33ccd05079d0ce41e90dce41bd30cd00e795cce4bbcdcb9caa65cb1768fbca2e352cc83a75f7c7b6b3fac77bb70a
  | 5, 0, 6 => 0xff63bb35fe818604fe71bb5bfd3ba51ffca573f3fbafdc02fa5d7cc8fa5a6f89fa2d0798f91d4c9ff8dce938
  | 6, 0, 0 => 0xaece1530ac110290abc558a0a9b3e1e0a9b23060a7a55f709fe9a6209959660096c372a095fa29d09266c48090e5a5b08d3792108b46f52089a2966088bd6190888656d087dcf4d086cdfda086907e00845780007a74b86074248b60707f67106e716c206dad13906c4d2c206b9d598068e081b06865e72064e755e0638eb2306083c5f05dd860d05a79a080596f862058df69e055d6ef804fb0f4604a5886f0493c918049065480486b96203cbe932037fee6003641dc103576011033676700321017d02fdbbfa02f28f4a02ba5fa7029c9ef80286a4fe02278f9b01769af30165a0ae0161a86b00eabbaa00bdbab600ba200b0097a6630072d030006ed131
  | 6, 0, 1 => 0x16a106b016458de8161755481607c0311606a08215d3ae0415c8071715bb728a15b9b74815b1285d157ef0bd151c839814c4d7cd1478ba78146e2a43146afde4145485af14031b7313d33d5f13cbc00f138acec21374b96d136824e01315a58512c176371294bb101278d0ba120369f511f41e6611e039cf11c5872511afcdc911a697001182f320115e163a11449cb01141b23c112e514e110dd7e910f5123910c257db10416d66103a8cb40fb01c4b0f7ba4f40f54c1870f2b0f170ed12d640ecff3190eced3d70ebe0cb80e3f4ebf0d81970b0d3e6ca40cac63a50c99b5140c9052280bfe1e3f0be0d72c0bdbb37c0baa8e720b3e400b0b33435e0afa5381
  | 6, 0, 2 => 0x245a08302411c8e4240d7d2b23dba52b238f5c222380706e234f5169234ef1cd2340d9612332414622fb0de82273253521dac0aa21cc132f213e003b212306d52100d6b220bee25620b1ec51208aa24a20855141201fd78b2009dd111fb7efa01f8cc8c71f5518c61f24c7251effd8651e35779c1e16dfe61dfe71b31dfe23a11d62d0351d50e2261d4742a01d2479901c4b0a141c00c3c61be2b5c41bc214761b5602da1b01f7281afd947c1ab5ee321a0188ea19dba4a619b373c2195602b7193d17db1935a3731929bf031920070918d8755c18af80db188d282f18684bd81859ee2c181fe0c017f0033b17cc075117aec3fe172a2bc11709cfcc16b2fd42
  | 6, 0, 3 => 0x2f5ca9c32f50f2502e89b9182e7507a32e628a732e11a1fb2df802652db982652d95eb6f2d7440682d6a5fa72d425f332d35c0682cc044852c5061832c1d776a2c047cea2bd2f2342bd2050b2bb259692b9a7e4e2b7ddc332b440daf2af585412ae1e1292aab837b2a8dc6b72a77363d29eb0b8b29bea022297eab392979078c2941d15728b2e63728a6da012885f89b28822e56287e655828688484282b9e23281ee2b127f4aaec27bf823027b527ca27a782b927a7539a276b52782756bba1272cc1dd270aedbb26f221f22697b8452680e8eb267220362664ae0826538c5725a77be625a07c7c25858ef0255083162503a0c224caffeb24c9edff248f0d9f
  | 6, 0, 4 => 0x3d09c5e03cfa1f0d3cbaa2ec3c166f873c1472be3c115fb43bfd616b3bfc354d3bc6f7453bacc23d3b7873503b28f3f23b1afe433b069a873af4503e3ad8343a3a801bf73a19866a39f1bb5c39ab2dce38ab1f2a38a19cfc385bb572385923923829b49c37d4628e37cbf612379e6db23772dd4a3727b7563709363436dc9ae236c8c6c83692271535b917d435b57596358724923515621d350a93c934e0a99334ccd89f34b5e88a346b66213446f4693446a0b733605a6f32cb1a493299ccda3292a056328fdda832409d82320defe631a95dc231a5d7e731a43ffa315723ea3152682930a110b0308f54cd306bf2ae2fe5750f2fac95602f92fe322f65b9bd
  | 6, 0, 5 => 0x47c7499e478de772475c27b24722bb61471ed44446c8b5be467c5028463ba379463ae7f14638c57f46388dfc4620e971461b4e494616891d458de7a14575b0994554eecb44e0e23f4486063a446fe3d0446271a2444e1a74442aa77f43f2bac243deafa543d58ce7438eacc64362fc87436022da435f602c4357165b42fbcc0042edf70242db8fef42bda89c42704b01421edc51419dd8a2417bb4f7417a48b2411cafad4114dc0541084fcf40e29542409d0c92409b3a41409aa958407cda7f406414bc400fe446400a83e43f2aa3c33eb7fd403eab25c13e622c413e0e60ff3dfe2c853dfad3153de69e973dc260603d9fb85d3d55f1523d4f69ca3d1a391e
  | 6, 0, 6 => 0x5465d6d2544452825438a43e53c0515153bb2f1b53b5c30f53ad5af453300104531e95ae52129bb85206c224520215a251e9b78e51d6b42651a2b6225191ae795161ad94513a07ac50d82f0150bce2765099992e5083f0344ff432354fbbba864f9669e44f93fc054f8eb16c4f709b074ed594f84eb7b8bb4eacd80d4e8a37a04e628ab64e50f4484e3c52824e2e65564e109db64dd039624dcaf20f4cbdf7504ca360524c7e6ac14c1bba384bd5e5c94b9b971a4b6f7a834b3fba204b2b93024b0f03544abf817a4a44f2ad4a1be27b49b2acd849b01d034976090b495643c54955eefa49265c774910bb154909382f490348e748d0d3ae4825eaab4805d09a
  | 6, 0, 7 => 0x61ebe6d4616afc5f6154d9f560df863260d9ab4460d117f860bd1b2260b70bda604609aa5fb079e05f553d555edc08145ed57f895ec8ca955e7c0c9f5e3eb07b5e2a9b2c5e227f2d5e039c7f5dee65685de8c7e35da519b45d9f058b5d3014be5d22a2905d18b2635cf416085ce65b425c9d60065bdb1b8c5bcb7f185bc894035bc2c3a35b9a30bc5b8c3cb25b82a4f45b6e2dba5b43e6f75b4309175a7573f15a3626065a0469bb5a0306bb59cc3c3459a983eb599296d9599246b859005723586bd7af584fa15d5816a53e58103ecb5807aa88574eb32b56aa2ba4565f8d99564b94e9561d52d5560e7cc555bd581155427009553b323654be5e6554bc663b
  | 6, 0, 8 => 0x7021b7537008ea306ff1229f6f22b16c6f0aff586eedf3556eeb130a6e4a7cb96df6e7346d46e3386d05625c6c6aca666c2723756be306866bc8ccaf6ba983f36b5c537d6b4d0b456b3b54226b314f766ae8a4096ae7899b6accfb1f6ac59d656a4996386a4241266a0204556a00e9a169e6790969e38b5569e1311669917593694d59c7691bbe0d69076ab968de01cc68dd970d68a4ac9b684617dd6843b378683b1a4967de309067becc8767ad9bf7676a8d0467302f7b672bf7b566c99e4166c72e1f667af54665ee66c665a5a39464e5711264e48c0364e1f11f64a9ef53649e48666491b3d963c47479639b191c6314438a62d95cc262a28da462704df1
  | 6, 0, 9 => 0x7cb753eb7c5f5f027be9387a7be812e07bbfb0b57b7e9d377b482bfd7b22d8877b0569147afd98e27ace26347ab8a6e57aa2f8e779bfff3779bd68b979a156e778eb895478c69a5378c660c27894e17178777665785daa79784a6125781bb0eb77ce568a777d1b5077767bf37749476a771c4c3776c5de94768af72876734ca9763ef1d8762f5bce75e12f0a75ca1c8575c72885758a8c5d7579612d755be95f7513818c74f7277374c384d474aff2f57495efb27492a825745bd03f7431164372d7eb5472a456e87296486171d54fce71c54f0471b8a5ff719db7a5719127d471496684714140ff7134c3f670d2208470b101f9706ef066706d329b703b7f95
  | 6, 0, 10 => 0x8a3e4e2c891b8fce8910541088ee2fcc88c7fcab887240508852bdaa882f695087ffc7ef87f255c187eb0082871981a7870b1bd386b7258e86b5184a86630ba686590992864ea80285f5d32085f066dd85e0555385df778385d58c0a8586ed13849ab51584495bc784219a1183bc2f4f839e9c478389358682a05b658290ad6e81d71dd681cd7d3081ca9fa9813df41f810b93c380917293807a8149802335e77ff0c9d37fe1f6aa7fd7d6037f8ca1457f8c196c7f7751ff7f57fb597f4c75867f43da207f2e8dfd7f21a21e7f112cff7eff57027ed4395c7ea7c1fb7e6bcb5e7e3bf2437e305d757e2ac58d7d37d2717d2faf217cf763327ccf7ec27cc45939
  | 6, 0, 11 => 0x983deb0f982c3049981cae6698032b6297dfc80c979c28f49798ec699752f625974583f7973104a097197f1c96f08e63967f31ca9673157095f8035f9549ffb9950a705594a49843946e9f599446d06f9438da569434d0dc93b7b31d938012b3932af1ce92f6b20f92644cf992491b049224fc62921df0af91c43851918bdf4790bcab3490ab9f959003a87d8ff9ac528fbfa1588fb688a38f93a9e18f4eacee8f3c8d7f8f0079338eec7d5b8edf47a28eb424378e5326068e3568cc8d9c5efb8d7290bf8d3644698d2aae868d045bc28cd651368c992fb18c98a1af8c8d3adc8c55d3a28c0646128c04d89c8bdce0158bd321ec8b5eed788b1097a68a83038c
  | 6, 0, 12 => 0xa5d0961ca58a621aa5715c6ba4e4be14a4cd66d2a3e8a8f5a2db01b7a2a86116a25257cea2342603a2056600a2007cb8a1f02b48a1efd5dfa1e07b49a1d3091ba1d292b5a1c7c1a7a17ede10a1254764a1129ef3a0fafd4ca0e8dd07a0bff8dda0905ce9a087b40da082eabba06f779f9fe6d7e09fd9b2959fa8dfcb9f9078759f8d2d9f9f7fbb719f44726f9eee99f89eab6d299e5b88e99e1f300d9de24bff9dd509b39dcbc04f9d10ccb39c932f589c5ecd359b50c1839aca894e9ac4e48f9aa06b689a9138b99a74a9019a37e6d49a20072f9a07cb6999c0778099bfd5c49992d508996cccc69951a08c99411a5998e90ac998d4d39698842248984c4a5a
  | 6, 0, 13 => 0xb66e963cb66dd27cb5de6778b5d8dfe7b57e82f3b5376e38b4f5a7e3b4c4a815b462a235b39cc29bb37c5bedb335ef9cb335025eb30d3d83b2f92608b2c6acfab20d0055b1158cbfb10f5dbfb0b7648fb0223c35afe8ee25afd6d98fafc48645af752426af698665af54e815af2b7064aef83b86aebd4d68aea1ea28ae949e17ae26bc38ae08e874ad4bbe11acc3bfb5abfe955fabeef3b2ab79b040aad3da19aa5987a3aa56679daa313d5baa082829a9ad7b5ea8f740efa876b991a84fd112a81a5d93a8046534a7c4aa15a7945669a77fa3a9a720b47ca7098271a6f9741da6c1c6c0a6c060b8a69538f0a6748bb5a66b1382a65f8862a6501f94a5e7e749
  | 6, 0, 14 => 0xc2dbe6cdc29ce3afc29b1688c272b11ac23fc091c236b037c22ecee7c1fbaf7dc1e31386c0f40febc0c6186fc01c5cd6c017824ebff89288bfce70a3bfbab400bf690d70bec5716ebea87428be78da73be5d0cb9bdbe8e80bda544debd5b16f3bd38aa4abd27dcf0bcf38fa0bcea7c50bcde6919bc0bcbc4bbef2c5ebbd7be90bbce78d4bb5c6493bb1dd238bad48f46baca6bb8ba978dc8ba59e45fba0790c5ba072606b9ff0297b9d2448fb9c3e817b9bbc84fb8ffb79db8d72af0b895125eb8576f9eb845a615b831b522b8027378b7c87743b7bcf1a1b7709a6db763ccb6b7544054b71e2e65b7197f5fb70744beb6f88e34b6e196c2b6cf328db6953aa1
  | 6, 0, 15 => 0xd0147142cff977dccf52b4e8cee218cdceccef1cce653eface4c99fdce44c63fcde45485cd59df08cd53cbb0cd53036accfc363bcceab73bcc8d70f4cc37bbb6cbed81e1cbe4eef9cbaf5e7dcb55ebd3cafb4170ca79498eca3eaf65ca0ccf65c9dbaa63c9d44b23c9c2a087c955ca9dc8bad755c8b794d5c8ac2c5ac88b30d1c866c880c850f30dc84851cbc8352abdc7cee22bc7c8fcacc7bd3f1dc79cdba2c78e51e0c76f1577c7639936c7598863c748cff0c74113f9c60beeffc5f0f599c5e3df17c5d117bcc5aa13a8c5745262c5440d55c5410dbcc5059d1dc5028dbcc4edeb2ec4edc64fc46a2931c46a28ecc462dae1c40cb424c3714076c2f0c3e6
  | 6, 1, 0 => 0xdb73b2d6db4df178db1f15a4db14ca3cdb141725dae2da44dad2be98daaf4f2ddaa9633bdaa869eadaa021b2da551356da50d68eda4d165cda481c7dd958ac0cd9584b8ad94da744d9295cd6d914e32dd9148f7bd90747efd8e940e1d8cdd870d8a07b9bd885b1e6d8551c40d837c1e2d7992281d799090dd75af4f8d73aaca1d695f337d67b5c7bd673c6abd62056edd604dac3d60156fcd5b95e23d5637255d4b363d3d47ff6bdd42fbfb5d3a987a1d33cc9bed30adb41d2e3ee32d2dffd69d26f2bc1d267beecd24cc586d24b27b4d1549bd1d149963cd117a08cd10b0bffd0fecf6cd0c4a190d0b72f62d0a0e0f8d084c986d06c4766d0676995d0464eda
  | 6, 1, 1 => 0xe7a97eb3e75eb6a4e729b136e6ba60d1e6b0e343e6639021e5d9923be5b08406e5ae57dbe570b31ae5705f68e563ef6ce55d5fe7e50e3997e48a1920e45d9599e4204108e3f4d8fae3e902cbe3791485e339fac0e31d6570e31d11bee2b48d5be2a4ba9ae2966416e291ecf2e27c26dae26dfda6e236cb76e1f20d04e1ca78c5e1a18b50e15d8d90e12c087ae11a2015e10f33c0e0d63309e0d52865e0b1a871e07c48eee0661c78e02a082ce028d930e015b4d8df4e0abbdf1e7081decea7cfdebfaa20debbe616de791c92de21a626ddd5c131ddc2beaaddbe6abadd2a5a1fdcfcb0e5dc51e211dbf4d6aedbe970d5dbd00dc5dbac9285dba0f4eedb7a2b33
  | 6, 1, 2 => 0xf1b14306f1656802f13abdabf0e9a8fcf0bc3593f0b6bc98f0a94a6af046def8f032fa9befd4e472efb90649ef65ab68ef4cb453eee9d13feed82165ee8eb40fee88ecd0ee84c612ee52301bee43f7cfed8f8fd7ed8369baed8196c8ed27201cecf3d96fece59520ec843d8dec44bcf4ec057192ebf0aa25ebd701bcebd1cef3ebcb12a3eba9daa8eb96e6a5eb94779eeb58b71ceb0e532feaf49e94ead4ec7fead3d272eabf7727ea790c5bea59bc48ea494175e9f16f4ae9e63573e9cb6125e9cb5bade984ce1fe9677a08e9568cfee94d0e0ae949e18ce9250cfee8c82c63e8aa66ece89db6afe8819ed5e8430e15e830eb4be7ee9b1ae7dd40f7e7bf4c18
  | 6, 1, 3 => 0xfe27cbc6fd636c1dfd4d8620fd4578e9fd39c673fd22cc24fce445d4fc9797a1fc104df8fbf55a89fb45a12cfaf22b3ffa977fa5fa8b46d5fa24f189fa20ab34f9f582ccf94fa95cf94f1442f93ed6ebf9388c78f905a242f8f25382f84c7a12f84b8436f7e9bb4ff7be7e2bf7be710df77d0f8df72095c7f71e98e4f6fc5bb2f6f037d8f6e62022f6ba2d40f69aeb64f63cd81cf5f6f5cbf599f5c8f54f50eaf54154d1f531d33af477d1bdf46bade7f462df6ff461eac9f44e095ef43db3b4f4380b48f429a01ef4258ab1f4054ea0f39a67d1f35fdccbf33b4c19f30a1038f2d82eeaf2d56c51f2b53040f259e3f6f258cfa9f23a3405f20c53f3f1b200f6
  | 6, 1, 4 => 0xffc18f18ff6d9c56ff478356ff255b0dff0e99e7fec7e9d3febbe659feb3985bfe5d8695fe4be053
  | 7, 0, 0 => 0x148b6bab134c83e312c6348612849cc21239cb3611dc34831195afc01170c33c114bc9a0114bbbaf10c4f63b0feec9080fa6e4b40f9ea1940f0d8cf40ee9b23e0eced3d70e3f4ebf0def98f30de7d4c70db118f30d9751450cc640a30ca6622c0c55a1d20bfe1e3f0b9d52b40b782da00b73c8730b60cec00aee281a0a88de170a77eee80a2da2c60a280f400938bfb70924dff6089a2966087dcf4d0846052a0839709d0835906d07e99b1b077274060765e338075534640707f67106d89dc6068119860668978205ddf65c05b9777b058bc7d305844011048168080455794c03b2f2440397e1ea031a8c7e030e769c0262c7bb0232f155007b3729001792f8
  | 7, 0, 1 => 0x257037a0253fd83024d2af112484da0724223e0d23623a8f234eace92307604022885e6e227325352210f9e82204258e21450482213e003b212306d521186ee420d7ffa52081142a204b290320363154201fd78b1ffb06121f5945db1f3d70381e4ef9d61e4ca57a1e1453a71de572ca1d685feb1c3c9e351c35a8151c24271b1bf0dd9d1b6500a91b2f8f1e1b285a891af84b451acd2f2e1a4b68e01a1567031a0ce8e019adfe061982ce521979c91619684ef41961092119590fa419568fe118fb4a8018d7c3e618bcca80188d282f1829437a18038d0317f81b3617b99b36174b5eaf1617554815d8f6f715ad960c159ed14c1571c44714d4ecf6149be99f
  | 7, 0, 2 => 0x39ab2dce38e5c22f38ae05d0384e9f853803e8d037f81b7937b99b793779c7b837354ac836f1acde36631b8636298bf235e0acaf35872492357f90823532c8c43446f4693446a0b73427b02433a94602339ce0a33397251633605a6f335483b43327979232cb1a493234d5673219dfa231d06a7d31a5d7e7318b7f073152682930c8d35f30b35e52307e0dfa2fe5750f2fd8516d2fc4e19e2faa7cd62e5a5e762e58183a2e2ac0502d572f2c2be064622bd2f2342b85eaaf2b1c076b2afc0cf12afa1e1a2ad159752a77363d2a75b86d2a64ddf429a666a3297eab39294bae282941015828ec2bd427bf82302717ddd926fafb4926d3919026b57d23257f2d97
  | 7, 0, 3 => 0x4a3c2e5e4a1be27b4976090b49755b67492966944917796a48ec0ffe484977614825eaab47e8e0b447b63ad9476223924722bb6146f4b65e4685c616464ac85844c2558f448116524457765844501412442d3b3a43b57de343735904430477d442fbcc0042f3c17342db8fef4267e47f41bae33141b5a626418e98b14179796f414b0ccc40e2954240cd153640bfe0294068a9a4403e7a514019381e3ff8eb0a3f83677f3f658d883f3b4b073eab25c13e8107db3e64d1893e33491f3de05e713d3cfc3b3d3019d53d1a391e3cb570093bfd616b3be3c7d53bd7d0cc3b6eb2613b1afe433b11e2073af541603a8d8e253a801bf73a75539a39f1bb5c39b79958
  | 7, 0, 4 => 0x5ba17de15b34dcc75b2cd3305ae838975a5402755a4e6eef5a4a855e5a1b499059fc9ab559c47af759ae3aa6599296d95985aa7f595f1f66591ac6805904c00a58add791586bd7af58502e875845db80580b809057fcea6e57d37558578f177e5728250f56e423af56accc0e568fb8ff55bd581155a99cc454ca1bc854c6fd40549a47a2548a3eb353fe91df53bdf37f536a0a99532bba9b531856a7530c0cd752a7152e527094e9526dd51f51d43d4b51bce59251a2aa4b516aa5d5512c5a845021a3bd4f97d20d4f93fc054f43d3d64eb4768c4e98403a4e2ebb664d571bbc4cc3c2954c7d8cb44c4d0ad64c1bba384bda3df14ba11a814b3030bf4ad075f5
  | 7, 0, 5 => 0x6a0204556983159c6958142a6944cf62693aae246921aa2f68e32a2f6865f1eb68590fa1684ac5a4683f0b216832f73c67fed2be67302f7b672fc7f266c8604566acaed8668cf3f56668715e664e73f565ee66c66569697c6502aa04649e48666491b3d963c0e720639b191c6330697562d95cc262c21d7261ebe6d461dce61d61d2cde961d0136461bc0f6f619edac9619bc8006193cd63616afc5f6161d37860e60ea060d9ab4460539f5f6044f84b5fe8a6055f95f0405f6c1f2e5f4f91e75f2a00265f06cca65ee0423a5ec9f3265ebc7f4f5e92c0f65e18b57f5d882a715d2745af5d12f13c5cf5baf95cc8971f5c7ee7b45c3f745b5c380c115bc567d5
  | 7, 0, 6 => 0x7f8c196c7f7751ff7f544f497f3818f77f1655277e91a68b7e80be257e34e9ad7cff06107c6103c07c2c772a7c2c571f7baee7b07ba213697b7f2a617b6842907b4858117b34dd0a7b1bd09b7a51f50979a3bfa7794ec5bf79128cca789a71277894e1717859ac8d777d1b50773e3d8877098e2d761df808761222ad76065ee374b5b220745bd03f742c676a73f45294739b89737369a06c73087ec572db3a4971dda18f71c73c1471b86065719558b27156d8b27149668470b5311b70b101f970a33623702ea51c6fefd9996fdb52446f7888cf6f46437c6eb775a86e4c9b066ca2d4786c2723756bfddca06bab61d46b19ed566aa349b16a5b43746a05d06d
  | 7, 0, 7 => 0x9431562c942aeadc92c8eb3d9273ec79924bc95391c8670991c57fcf91c438519064da008ffa3d2e8fc5f3f48f01b6948e59a8ce8e3d727c8d9da7bc8d8c9ed28d63cb4c8d5157cb8d2898e48cd651368c1ed0598c12ee518bd321ec8bc13ca88b2d22e48ac333fe8a83038c8a33a36a8a28d3e989d61bcc89c688628958146d88c7fcab88585e5a882a955387f255c187c7fdcc87a427fe87911c7187184b0a86f46ca886eb5273869964ae8654099e85df778385d267ca85cbc71e85c82caa8550da5484cd6b2c84c4fd60842f83a3842d705e83f77c2b8336c6b982e0cf198207fe2281ca9fa981ba07ff81626d49815a3c2580883757807a81498061c056
  | 7, 0, 8 => 0xabf6c03fabeef3b2ab7a144fab741457ab07e351aafa6001a9eadaa6a9c9b586a9c8b989a941262fa8c58a3fa85d1ffba78b3a2da7796fcda7154f19a6d32bbda5747d0ea4e4be14a4990c90a3b73331a3792befa36ce5daa366e33ba348ee30a29434cea26714d1a245bee6a21cc77aa1861e30a163e587a1199830a0bff8dda01638c99feb51a29fc4e33f9f8a5a869ee3e7e79ed593b69ebd07fc9e7b345a9e637a289d4e78af9d1ad7d69c7e81bf9b24f63099126fad98f6395b98d888839865eccd9859bc88984c4a5a983d3ca3982c304997dc9a88975b6344971115ed96cd57519684a3d695b2a21c9558ffca9534857694feffa994f9c9c294af24c9
  | 7, 0, 9 => 0xc2b91aacc271cac2c1fbaf7dc1dec014c0cd056ec077ea05c017824ebf369f4dbefe7484bea2af45be7d55bbbe2ef7e5be080f2fbdc1fadbbd941035bd339be4bc253535bc0142e2bbef2c5ebbd09faebb8f6071bb2dceb2bb13f2c0ba81a323ba4f3fddba3fb30bba0790c5b9957328b967f1bab8d72af0b85956ebb8304256b82ffe72b6d0a7bbb6aae7c9b58ec1e8b562a551b4d21a43b4c4a815b4b7aaf2b431566fb3cee903b2e094c2b2654009b1e70b83b1e4e7a3b1a15470b16c6e56b0c96c38b070ee9bb0538f1fb03814c7b020da3fafbc4fefafacd183af46da40aef2a5daae981e7faddc663badad4802aceef6ceacc3bfb5ac5e6bc0ac41e62a
  | 7, 0, 10 => 0xd59b0255d591519cd55c8255d54d94abd4ccd1e2d448f5e2d43e3f49d43789b6d42c8716d3d6b623d3d01d1ed3b21d1fd38d31d3d2ec033bd261febfd229001cd219bd76d201be56d15ecf75d0b19ff6d0ae5326d0a0e0f8d00517f3cff7caadcfd54b9fcfae70accfa39c5fcf61f4a6cf5e78a6ce9bb1a8ce745567ce5e0b22cdedf3f8cd41c9f3ccb975f2cc70dd00cbffdbb9cbd5475fcaa75c07ca91fc65ca7854b8ca526e97c9b62808c831db49c79cdba2c772bdbcc7564d32c72feddcc6ffb481c6c7c715c69b82f8c5d8778cc5a725eac5a5ee69c54b6498c4d57db6c4cac399c48e00efc45b684bc448354ec43a062cc3f73275c320a3f8c2f551a6
  | 7, 0, 11 => 0xebbd6826eafa164beaba38dcea4afd01e9e63573e9677a08e952a48ce91e02d6e8508043e8430e15e81d6951e80aa91ee7bf4c18e706c8f1e577b38de5705f68e55ae525e5398c8de5295225e4204108e387ed35e3856618e34ef69fe34024d0e323eadae31d11bee250d547e1cb75eae12f0a46e1013db3e0b1b699e06daabae02a082cdff83d85def3c450deee17d0de88e3fdde623adcddc2beaadd0a2313dcfcb0e5dc47b67cdc062b0adbfdc2b8dbba04b3dbac9285db954bb3db121997dab6d569daa9633bd9c2c725d92ee156d9148f7bd8eb303cd8e194b1d8509052d7eeb12dd7d22729d7a62c6dd73edb59d6c73991d67a694dd5ee8c59d5db4e50
  | 7, 0, 12 => 0xfe8e16ddfe2d0e2afdcfcb3bfd8e0384fd8ae793fd1c707ffd03fca2fcde3226fbe896c5fbe2fc62fbca3736fba86b06fb65cd90fb09d110fb012303fad300f4fab6d5acfa92b02bf9ef1938f8cb8bc1f8452dfaf6d00794f69aeb64f60467f9f5f6f5cbf579d2c3f532c43ff52b19c4f4b99ff9f4b5a249f4a2953df429b463f3ec23faf39d2a51f3826550f36f4ddff360247ef3268519f2f21f0df28d7480f2656b1ef2432729f23d248af2136010f1d4e010f1b14306f15319c0f0b6bc98f0a94a6af062235df02828c3efbf62e3efaac68cef0a4796ee5aa82cedce93a8eda3af80ed90b976ed5778e2ed4c9240ed0d8686ec49a00dec293d2debcda76f
  | 7, 0, 13 => 0xfff81773ffeeaf81ffde353dff6b32e3ff1c5db3fec52179
  | 8, 0, 0 => 0xf9ef1938f36f4ddff28d7480f2432729e55ae525dcfcb0e5dbac9285daa9633bd67a694dd5ee8c59d0a0e0f8cf5e78a6cbd5475fca7854b8c72feddcc1dec014ba81a323b85956ebb4c4a815afbc4fefaceef6ceac5e6bc0a6d32bbda29434ce99126fad984c4a5a9064da008e59a8ce7f544f497e80be25714966846921aa2f68e32a2f5a4e6eef595f1f664eb4768c445014123e8107db3be3c7d53446a0b72be064622bd2f23422885e6e20d7ffa51571c447
  | 9, 0, 0 => 0x2bd2f234
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f000000000000000000000cccc0000cccc00000000000000000000aaaa0000aaaa00000000000000000000777700007777000000000000000000005f5f00005f5f0000000000000000000055ff000055ff000000000000000000005555ffffffff0000000000000000000055550000ffff000000000000000000005555000055550000000000000000000055000000550000000000000000000000333300003333000000000000000000000f0f00000f0f0000000000000000000000ff000000ff000000000000000000000000ffffffff000000000000000000000000ffffaaaa000000000000000000000000ffff0000000000000000000000000000ffccffcc000000000000000000000000ffaaffaa000000000000000000000000ffaaaaaa000000000000000000000000ff00ff00000000000000000000000000fcfcfcfc000000000000000000000000fafafafa000000000000000000000000f0f0f0f0000000000000000000000000cccccccc000000000000000000000000aaaaaaaa000000000000000000000000555555550000000000000000000000003f3f3f3f00000000000000000000000033ff33ff000000000000000000000000333333330000000000000000000000000f0f0f0f00000000000000000000000000ff00ff0000000000000000000000000000ffff
  | 0, 1 => 0xff00ff00cc00cc000000000000000000ff00ff00000000000000000000000000ff00aa00ff00aa000000000000000000ff000000ff0000000000000000000000fc00fc00fc00fc000000000000000000f000f000f000f0000000000000000000cc00cc00cc00cc000000000000000000aaaaaa00aaaaaa000000000000000000aa00aa00aa00aa00000000000000000055ffff0055ffff000000000000000000555555ffffffff00000000000000000055555500555555000000000000000000550055ffffffff0000000000000000005500550055005500000000000000000033ffff0033ffff000000000000000000330033ffffffff000000000000000000330033003300330000000000000000000fffff000fffff0000000000000000000f000f000f000f00000000000000000000ffffffffffff00000000000000000000ffffffff000000000000000000000000ffff3333ffff00000000000000000000ffff00ffffff00000000000000000000ffff0000ffff00000000000000000000ffff0000ff0000000000000000000000ffff0000cccc00000000000000000000ffff0000000000000000000000000000fff00000fff000000000000000000000ffcc0000ffcc00000000000000000000ffaa0000ffaa00000000000000000000ff000000ff0000000000000000000000fcfc0000fcfc
  | 0, 2 => 0xf0f5f5f0f0f5f5f00000000000000000f0f0f0fffffffff00000000000000000f0f0f0ff0f0f0f000000000000000000f0f0f0f5f5f5f5f00000000000000000f0f0f0f3f3f3f3f00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0000000000000000000000000f0f0a0a0f0f0a0a00000000000000000f0f00000f0f000000000000000000000f0c0f0c0f0c0f0c00000000000000000f0a0f0a0f0a0f0a00000000000000000f0a0a0a0f0a0a0a00000000000000000f000f000f000f0000000000000000000c0c0c0c0c0c0c0c00000000000000000a0a0a0a0a0a0a0a000000000000000005050505ffffffff00000000000000000505050505050505000000000000000003ff03ff03ff03ff0000000000000000030f030f030f030f00000000000000000303ffff0303ffff000000000000000003030303ffffffff0000000000000000030303030f0f0f0f00000000000000000303030303030303000000000000000000ffffff00ffffff000000000000000000ffff0000ffff00000000000000000000ff55ff00ff55ff000000000000000000ff00ffffffffff000000000000000000ff00ffff00ff00000000000000000000ff00ff33ff33ff000000000000000000ff00ff00ff00ff
  | 0, 3 => 0x3f3f3f3f3f3f3f3f00000000000000003f3f3f3f0000000000000000000000003c3c3c3c3c3c3c3c000000000000000033ff33ff33ff33ff000000000000000033ff33ff00000000000000000000000033cc33cc33cc33cc000000000000000033777777337777770000000000000000337733773377337700000000000000003333ffff3333ffff00000000000000003333cccc3333cccc00000000000000003333777733337777000000000000000033333333ffffffff000000000000000033333333cccccccc00000000000000003333333333333333000000000000000033333333000000000000000000000000333322223333222200000000000000003333000033330000000000000000000033223322332233220000000000000000332222223322222200000000000000003300330033003300000000000000000030f030f030f030f0000000000000000030303030f0f0f0f000000000000000003030303030303030000000000000000022222222222222220000000000000000111111111111111100000000000000000fff0fff0fff0fff00000000000000000ff00ff00ff00ff000000000000000000f5f5f5f0f5f5f5f00000000000000000f5f0f5f0f5f0f5f00000000000000000f3f0f3f0f3f0f3f00000000000000000f0fffff0f0fffff00000000000000000f0ff0f00f0ff0f0
  | 0, 4 => 0x88888888888888880000000000000000888888880000000000000000000000008888000088880000000000000000000088008800880088000000000000000000808080808080808000000000000000007777777777777777000000000000000077770000777700000000000000000000666666666666666600000000000000005f5f5f5f5f5f5f5f00000000000000005f5f00005f5f000000000000000000005a5a5a5a5a5a5a5a00000000000000005757575757575757000000000000000055ff55ff55ff55ff000000000000000055ff000055ff0000000000000000000055aa55aa55aa55aa0000000000000000557755775577557700000000000000005555ffff5555ffff00000000000000005555aaaa5555aaaa000000000000000055555555ffffffff000000000000000055555555aaaaaaaa00000000000000005555555577777777000000000000000055555555555555550000000000000000555555554444444400000000000000005555555500000000000000000000000055550000ffff000000000000000000005555000055550000000000000000000055445544554455440000000000000000550055005500550000000000000000005500000055000000000000000000000054545454545454540000000000000000505050505050505000000000000000004444444444444444
  | 0, 5 => 0xaaaaaaaa555555550000000000000000aaaaaaaa000000000000000000000000aaaaaa88aaaaaa880000000000000000aaaaaa00aaaaaa000000000000000000aaaaa8a8aaaaa8a80000000000000000aaaaa0a0aaaaa0a00000000000000000aaaa8888aaaa88880000000000000000aaaa5555aaaa55550000000000000000aaaa0000aaaa00000000000000000000aaaa0000000000000000000000000000aaa8aaa8aaa8aaa80000000000000000aaa0aaa0aaa0aaa00000000000000000aa88aa88aa88aa880000000000000000aa88aa88888888880000000000000000aa55aa55aa55aa550000000000000000aa00ffffaa00ffff0000000000000000aa00ff00aa00ff000000000000000000aa00aa00aa00aa000000000000000000aa00aa00000000000000000000000000aa000000aa0000000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a8a8888888880000000000000000a888a888a888a8880000000000000000a5a5a5a5a5a5a5a50000000000000000a0a0ffffa0a0ffff0000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0000000000000000000000000a0a00000a0a000000000000000000000a000a000a000a0000000000000000000999999999999999900000000000000008888ffff8888ffff00000000000000008888aaaa8888aaaa
  | 0, 6 => 0xcc008800cc0088000000000000000000cc000000cc0000000000000000000000c8c8c8c8c8c8c8c80000000000000000c3c3c3c3c3c3c3c30000000000000000c0c0c0c0ffffffff0000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0000000000000000000000000c0c00000c0c000000000000000000000c000c000c000c0000000000000000000bbbbbbbbbbbbbbbb0000000000000000bbbbbbbb000000000000000000000000bbbbaaaabbbbaaaa0000000000000000b0b0b0b0b0b0b0b00000000000000000afafafafafafafaf0000000000000000abababababababab0000000000000000aaffffffaaffffff0000000000000000aaffaaffaaffaaff0000000000000000aabbaabbaabbaabb0000000000000000aaaaffffaaaaffff0000000000000000aaaaffff0000ffff0000000000000000aaaaffaaaaaaffaa0000000000000000aaaaaaaaffffffff0000000000000000aaaaaaaabbbbbbbb0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa88880000000000000000aaaaaaaaaaaa00000000000000000000aaaaaaaaaaa0aaa00000000000000000aaaaaaaaaa88aa880000000000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaa8a8a8a80000000000000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaa88888888
  | 0, 7 => 0xccddccddccddccdd0000000000000000ccccffffccccffff0000000000000000ccccddddccccdddd0000000000000000ccccccccffffffff0000000000000000cccccccccccccccc0000000000000000cccccccccccc88880000000000000000cccccccccccc00000000000000000000ccccccccccc0ccc00000000000000000cccccccccc88cc880000000000000000cccccccccc8888880000000000000000cccccccccc00cc000000000000000000ccccccccc0c0c0c00000000000000000cccccccc888888880000000000000000cccccccc333333330000000000000000cccccccc000000000000000000000000cccccc88cccccc880000000000000000cccccc00cccccc000000000000000000ccccc8c8ccccc8c80000000000000000ccccc0c0ccccc0c00000000000000000cccc8888cccc88880000000000000000cccc3333cccc33330000000000000000cccc0000cccc00000000000000000000cccc0000000000000000000000000000ccc8ccc8ccc8ccc80000000000000000ccc8c8c8ccc8c8c80000000000000000ccc0ccc0ccc0ccc00000000000000000cc88cc88cc88cc880000000000000000cc888888cc8888880000000000000000cc33cc33cc33cc330000000000000000cc00cc00ffffffff0000000000000000cc00cc00cc00cc000000000000000000cc00cc0000000000
  | 0, 8 => 0xf0c0e0c0f0c0e0c00000000000000000f0a0f0a0f0a0f0a00000000000000000f0a0f0a0a0a0a0a00000000000000000f0a0a0a0f0a0a0a00000000000000000f080f080f080f0800000000000000000f00ff00ff00ff00f0000000000000000f000f000f0f0f0f00000000000000000f000f000f000f0000000000000000000f000f000000000000000000000000000f000a000f000a0000000000000000000f0000000f00000000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeeecccccccc0000000000000000eeeeeeeeaaaaaaaa0000000000000000eeeeeeee000000000000000000000000eeeecccceeeecccc0000000000000000eeeeaaaaeeeeaaaa0000000000000000eeee0000eeee00000000000000000000eecceecceecceecc0000000000000000eeaaeeaaeeaaeeaa0000000000000000eeaaaaaaeeaaaaaa0000000000000000ee00ee00ee00ee000000000000000000ecececececececec0000000000000000eaeaeaeaeaeaeaea0000000000000000e0e0e0e0e0e0e0e00000000000000000dddddddddddddddd0000000000000000dddd0000dddd00000000000000000000cfcfcfcfcfcfcfcf0000000000000000cfcfcfcf0f0f0f0f0000000000000000cf0fcf0fcf0fcf0f0000000000000000ccffccffccffccff0000000000000000ccddddddccdddddd
  | 0, 9 => 0xf0f0f0f0fff0fff00000000000000000f0f0f0f0f5f5f5f50000000000000000f0f0f0f0f3f3f3f30000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c0c00000000000000000f0f0f0f0f0f0a0a00000000000000000f0f0f0f0f0f000000000000000000000f0f0f0f0f0c0f0c00000000000000000f0f0f0f0f0a0f0a00000000000000000f0f0f0f0f0a0a0a00000000000000000f0f0f0f0f000f0000000000000000000f0f0f0f0e0e0e0e00000000000000000f0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0808080800000000000000000f0f0f0f00f0f0f0f0000000000000000f0f0f0f000f000f00000000000000000f0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c00000000000000000f0f0f0a0f0f0f0a00000000000000000f0f0f000f0f0f0000000000000000000f0f0e0e0f0f0e0e00000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a00000000000000000f0f0a0a0a0a0a0a00000000000000000f0f00f0ff0f00f0f0000000000000000f0f00000f0f000000000000000000000f0f00000000000000000000000000000f0e0f0e0f0e0f0e00000000000000000f0e0e0e0f0e0e0e00000000000000000f0c0f0c0f0c0f0c00000000000000000f0c0f0c0c0c0c0c0
  | 0, 10 => 0xfc00a800fc00a8000000000000000000fc000000fc0000000000000000000000fafafafafafafafa0000000000000000fafafafaf0f0f0f00000000000000000fafafafaaaaaaaaa0000000000000000fafafafa000000000000000000000000fafaf0f0fafaf0f00000000000000000fafaaaaafafaaaaa0000000000000000fafaaaaa000000000000000000000000fafa0000fafa00000000000000000000faf0faf0faf0faf00000000000000000faaafaaafaaafaaa0000000000000000faaafaaa000000000000000000000000faaaaaaafaaaaaaa0000000000000000fa00fa00fa00fa000000000000000000f8f8f8f8f8f8f8f80000000000000000f8f8f8f8f0f0f0f00000000000000000f8f8f8f8000000000000000000000000f8f0f8f0f8f0f8f00000000000000000f5f5f5f5f5f5f5f50000000000000000f5f50000f5f500000000000000000000f4f4f4f4f4f4f4f40000000000000000f3f3f3f3f3f3f3f30000000000000000f0fff0fff0fff0ff0000000000000000f0fff0fff0f0f0f00000000000000000f0fff0ff000000000000000000000000f0f5f5f5f0f5f5f50000000000000000f0f5f0f5f0f5f0f50000000000000000f0f3f0f3f0f3f0f30000000000000000f0f0fffff0f0ffff0000000000000000f0f0f5f5f0f0f5f50000000000000000f0f0f0f0ffffffff
  | 0, 11 => 0xfefefefefefefefe0000000000000000fefefefe000000000000000000000000fefeaaaafefeaaaa0000000000000000fefe0000fefe00000000000000000000feaaaaaafeaaaaaa0000000000000000fe00fe00fe00fe000000000000000000fe00aa00fe00aa000000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcfcf0fcf00000000000000000fcfcfcfcf0f0f0f00000000000000000fcfcfcfccccccccc0000000000000000fcfcfcfcc0c0c0c00000000000000000fcfcfcfc000000000000000000000000fcfcf0f0fcfcf0f00000000000000000fcfcf0f0f0f0f0f00000000000000000fcfcccccfcfccccc0000000000000000fcfca8a8fcfca8a80000000000000000fcfc0000fcfc00000000000000000000fcfc0000cccc00000000000000000000fcf0fcf0fcf0fcf00000000000000000fcf0fcf0f0f0f0f00000000000000000fcf0f8f0fcf0f8f00000000000000000fcf0f0f0fcf0f0f00000000000000000fcf0a8a0fcf0a8a00000000000000000fcf00000fcf000000000000000000000fcccfcccfcccfccc0000000000000000fcccfccccccccccc0000000000000000fcccfccc000000000000000000000000fccc0000fccc00000000000000000000fca8a8a8fca8a8a80000000000000000fc00fc00fc00fc000000000000000000fc00fc00cc00cc00
  | 0, 12 => 0xff00ff00ffffffff0000000000000000ff00ff00ff33ff330000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff00cc000000000000000000ff00ff00ff00aa000000000000000000ff00ff00ff0000000000000000000000ff00ff00fc00fc000000000000000000ff00ff00f000f0000000000000000000ff00ff00ee00ee000000000000000000ff00ff00cc00cc000000000000000000ff00ff00aa00aa000000000000000000ff00ff0000ff00ff0000000000000000ff00ff00000000000000000000000000ff00fc00ff00fc000000000000000000ff00fa00ff00fa000000000000000000ff00f000ff00f0000000000000000000ff00ee00ff00ee000000000000000000ff00cc00ff00cc000000000000000000ff00aa00ff00aa000000000000000000ff00aa00ff0088000000000000000000ff00aa00ff0000000000000000000000ff00aa00ee00aa000000000000000000ff00aa00cc0088000000000000000000ff00aa00000000000000000000000000ff00a800ff00a8000000000000000000ff00a000ff00a0000000000000000000ff008800ff0088000000000000000000ff0000ffff0000ff0000000000000000ff000000ffff00000000000000000000ff000000ff0000000000000000000000ff000000cc0000000000000000000000ff00000000000000
  | 0, 13 => 0xffaaff00ffaaff000000000000000000ffaaaaaaffaaaaaa0000000000000000ffaaaaaaff8888880000000000000000ffaaaaaaff0000000000000000000000ffaaaaaaeeaaaaaa0000000000000000ffaaaaaacc8888880000000000000000ffaaaaaaaaaaaaaa0000000000000000ffaaaaaa000000000000000000000000ffaa0000ffaa00000000000000000000ffaa0000ff0000000000000000000000ffa8a8a8ffa8a8a80000000000000000ffa0ffa0ffa0ffa00000000000000000ffa0a0a0ffa0a0a00000000000000000ffa00000ffa000000000000000000000ff88ff88ff88ff880000000000000000ff88ff88ff00ff000000000000000000ff88ff88000000000000000000000000ff88aa88ff88aa880000000000000000ff888888ff8888880000000000000000ff880000ff8800000000000000000000ff80ff80ff80ff800000000000000000ff55ff55ff55ff550000000000000000ff555555ff5555550000000000000000ff550000ff5500000000000000000000ff33ff33ff33ff330000000000000000ff330000ff3300000000000000000000ff0fff0fff0fff0f0000000000000000ff0fff0f000000000000000000000000ff0f0000ff0f00000000000000000000ff03ff03ff03ff030000000000000000ff00ffffff00ffff0000000000000000ff00ff55ff00ff55
  | 0, 14 => 0xfff0fff0000000000000000000000000fff0ff00fff0ff000000000000000000fff0faf0fff0faf00000000000000000fff0f0f0fff0f0f00000000000000000fff0aaa0fff0aaa00000000000000000fff00000fff000000000000000000000fff00000ff0000000000000000000000ffeeffeeffeeffee0000000000000000ffeeffee000000000000000000000000ffeeeeeeffeeeeee0000000000000000ffeeeeee000000000000000000000000ffeeaaaaffeeaaaa0000000000000000ffee0000ffee00000000000000000000ffccffccffccffcc0000000000000000ffccffccff00ff000000000000000000ffccffcccccccccc0000000000000000ffccffcc000000000000000000000000ffccff00ffccff000000000000000000ffcceeccffcceecc0000000000000000ffcceecc000000000000000000000000ffccccccffcccccc0000000000000000ffccaa88ffccaa880000000000000000ffcc0000ffcc00000000000000000000ffcc0000ff0000000000000000000000ffcc0000cccc00000000000000000000ffc0ffc0ffc0ffc00000000000000000ffc00000ffc000000000000000000000ffbbaaaaffbbaaaa0000000000000000ffaaffaaffaaffaa0000000000000000ffaaffaaff00ff000000000000000000ffaaffaaaaaaaaaa0000000000000000ffaaffaa00000000
  | 0, 15 => 0xffff0033ffff00330000000000000000ffff000fffff000f0000000000000000ffff0000ffffffff0000000000000000ffff0000ffffaaaa0000000000000000ffff0000ffff33330000000000000000ffff0000ffff00ff0000000000000000ffff0000ffff00000000000000000000ffff0000fff000000000000000000000ffff0000ffcc00000000000000000000ffff0000ffaa00000000000000000000ffff0000ff0000000000000000000000ffff0000fcfc00000000000000000000ffff0000f0f000000000000000000000ffff0000eeee00000000000000000000ffff0000cccc00000000000000000000ffff0000cc0000000000000000000000ffff0000aaaa00000000000000000000ffff0000555500000000000000000000ffff00000000ffff0000000000000000ffff0000000000000000000000000000fffcfffcfffcfffc0000000000000000fffcfffc000000000000000000000000fffc0000fffc00000000000000000000fffafffafffafffa0000000000000000fffafffa000000000000000000000000fffafafafffafafa0000000000000000fffafafa000000000000000000000000fffaaaaafffaaaaa0000000000000000fffa0000fffa00000000000000000000fff0fff0fff0fff00000000000000000fff0fff0ff00ff000000000000000000fff0fff0f0f0f0f0
  | 1, 0 => 0xffffaaaaffff00000000000000000000ffffaaaaffaaaaaa0000000000000000ffffaaaaff00aa000000000000000000ffffaaaaeeeeaaaa0000000000000000ffffaaaacccc88880000000000000000ffffaaaacc0088000000000000000000ffffaaaaaaaaaaaa0000000000000000ffffaaaa000000000000000000000000ffffaaa0ffffaaa00000000000000000ffffaa88ffffaa880000000000000000ffffaa00ffffaa000000000000000000ffffaa00ffff00000000000000000000ffffa8a8ffffa8a80000000000000000ffffa0a0ffffa0a00000000000000000ffffa0a0ffff00000000000000000000ffffa000ffffa0000000000000000000ffff8888ffff88880000000000000000ffff8888ffff00000000000000000000ffff8800ffff88000000000000000000ffff8080ffff80800000000000000000ffff5555ffff55550000000000000000ffff3333ffff33330000000000000000ffff2222ffff22220000000000000000ffff0f0fffff0f0f0000000000000000ffff0a0affff0a0a0000000000000000ffff0303ffff03030000000000000000ffff00ffffff00ff0000000000000000ffff00ffffff00000000000000000000ffff00f0ffff00f00000000000000000ffff00ccffff00cc0000000000000000ffff00aaffff00aa0000000000000000ffff0055ffff0055
  | 1, 1 => 0xffffffff000000000000000000000000fffffff0fffffff00000000000000000ffffffccffffffcc0000000000000000ffffffcc000000000000000000000000ffffffaaffffffaa0000000000000000ffffffaa000000000000000000000000ffffff00ffffff000000000000000000ffffff00ffff00000000000000000000ffffff00ff00ff000000000000000000ffffff00000000000000000000000000fffffcfcfffffcfc0000000000000000fffffcfc000000000000000000000000fffffafafffffafa0000000000000000fffffafa000000000000000000000000fffff0f0fffff0f00000000000000000fffff0f0ffff00000000000000000000fffff0f0f0f0f0f00000000000000000fffff0f0000000000000000000000000fffff000fffff0000000000000000000ffffeeeeffffeeee0000000000000000ffffeeee000000000000000000000000ffffccccffffcccc0000000000000000ffffccccffff00000000000000000000ffffcccccccccccc0000000000000000ffffcccc000000000000000000000000ffffcc00ffffcc000000000000000000ffffc0c0ffffc0c00000000000000000ffffaaffffffaaff0000000000000000ffffaaaaffffaaaa0000000000000000ffffaaaaffffaa000000000000000000ffffaaaaffffa0a00000000000000000ffffaaaaffff8888
  | 1, 2 => 0xfffffffff000f0000000000000000000ffffffffeeeeeeee0000000000000000ffffffffcccccccc0000000000000000ffffffffcccc00000000000000000000ffffffffccc0ccc00000000000000000ffffffffcc00cc000000000000000000ffffffffcc0088000000000000000000ffffffffcc0000000000000000000000ffffffffc0c0c0c00000000000000000ffffffffc0c000000000000000000000ffffffffc000c0000000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaaaa00000000000000000000ffffffffaa00aa000000000000000000ffffffffa0a0a0a00000000000000000ffffffff888888880000000000000000ffffffff880088000000000000000000ffffffff808080800000000000000000ffffffff555555550000000000000000ffffffff444444440000000000000000ffffffff333333330000000000000000ffffffff0f0f0f0f0000000000000000ffffffff0f000f000000000000000000ffffffff050505050000000000000000ffffffff030303030000000000000000ffffffff00ff00ff0000000000000000ffffffff00f000f00000000000000000ffffffff005555550000000000000000ffffffff005500550000000000000000ffffffff003300330000000000000000ffffffff0000ffff0000000000000000ffffffff00005555
  | 1, 3 => 0xffffffffffffff000000000000000000fffffffffffff0f00000000000000000ffffffffffffcccc0000000000000000ffffffffffffaaaa0000000000000000ffffffffffff00000000000000000000fffffffffff0fff00000000000000000ffffffffffccffcc0000000000000000ffffffffffaaffaa0000000000000000ffffffffffaaaaaa0000000000000000ffffffffff00ff000000000000000000ffffffffff00aa000000000000000000ffffffffff0000000000000000000000fffffffffcfcfcfc0000000000000000fffffffffafafafa0000000000000000fffffffff0f0f0f00000000000000000fffffffff0f00000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x52e0001c6400116e00057f00057f8001dfc000490000200000051800019800002e00001d0000002fdf7ec00000000057b0000000000000000000000000000124000080000014600006600000b8000074000000bf7dfb0000002fdf7ec000000bf78800000002fdf7ec000000bf7dfb0000002fdf7ec000000bc5de20000002fdf7ec000000b76d7b00000029cb464000000bf7dfb00000024d95ec0000002c1880000000061438800000003201900000000000000000001850e200000000c806400000000057b
  | 0, 1 => 0x5300b80e807414c02e00800405300b80e807414c00003a00005300b80e807414002803201905300b80e807414d5fe03a77f05300b80e80740015fe00077f0000002fdf7ec0000000000000000002fdf7ec00000000000000057f8001dfc000000bf7dfb000000000000000d5fe00877f00300180200100015febf7fff00057fafdea100015fe00077f00057f80c9dfc0015fe00077f00057f8001d980015fe00077f00057f80008100015f800077b00057f8001dfc0015fe00077f0005740001d880015fe00077f
  | 0, 2 => 0x5070d1863439941c346bffdff5070d1a9eb47541c3463cd8e65070d1863439941c34618d0e65070d1863439941c34610c0665070d1802001141c34618d0e6507080063420141c34618d0e65070d1863439941c34618d0e65040d0061438941c34618d0e64030518430198410200bf7dfb104080020420014c02e03a01d00300180200100015fe00077f0000002fdf7ec0000001850e2000000000000014d5fe03a77f05357400e9d8814c02e03a01d05300bafff7fc14c02ebcdde605300b80e807414c02e03a01d
  | 0, 3 => 0xf2f3f5d634b9bcbcfd7408204f2f3f5d634b9a9eccbf43a21da7b32fd0208129eccbf43a21da2832450008028a0c91400200a2877fd001dfe8a196f40057fa2832450008028a0c91ff7ffba283247fdffee8a0c91400200a2832450008028a0c91400200a2820050000028a0c91400200a2832450008028a0c91400200a7832e50c88668a0c91e72f19a283245000802080491000200208200100000155c36e1bf0ff5540da06dc3ed41c34618d0e65070d1863439941c34618d0e65075ff8635ffd41d6b818d799
  | 0, 4 => 0x45345ba4f95fd14d16e00800445300024f800100114090456205040a20c9466eb2e916c1a80baca805b062026926912c1a8078fad19f36399e3ea007cd88068ba519d32198e32a006c18803dfa8b9bee274f7ea006fb8803dfa8b9bee274e32a006c188038cfff9b07ffce33ffe6c1fff38ca803fdf7ece32a00d3657b38ca801b06200e32a006c188038ca801b06200e32a0040000038ca803fde200e32a006c188038ca801b06200e32a006c188038ca801b06200e32a006c1880288a0019020006122002c1880
  | 0, 5 => 0xc7357fcb26a131cd5ff008204c7357fe4f9dff1cd5d193e762c7357fe4f9dff1cd4b993e719c7345be4f95ff1cc00193e000c7300064f80031cc001008000c7357fe4f9dff1c15f993677bc7357fe4f9dff1cd5ff93e77fc205746411d8b0815ff90477fc205746411d8b0815d1904762c205744000803080001904000c7357fe4f9dff1cd5ff93e77fc7357fe4f9dfe5d16b98b379987057fe0c9dfe1c14b983271987052e40008021c00018320008205246001c0196d96ed3e57f45357fa4f9dfd14d5fe93e77f
  | 0, 6 => 0x584cd02f17789612200bc58804d3c5badfb5fc343028a72d190d0c0a2fdf7ec343028a72d190d0c0a0000000342000a72800080c0029034039eddffd3e77fe7b77fd0208139eddffd3e77fa7872e70c9c675dd7ff9bf7ffc7357fe4f9dff1cd5ff93e77fc7357fe4f9dff1cd5ff93e77fc7357fe4f9dff1cd5ff00877fc7357fe4f9dff1cd5ffbfffffc7357fe4f9dff1cd5ff93e77fc7357fe4f9dff1cd5ff93e204c7357fe4f9dff1cd5ff93e77fc7357fe431d9b1cd5ff93e77fc7357fe0e9c771cd5ff93e77f
  | 0, 7 => 0x5d7cdbafff7fd75f7febfffff5d7cdbafff7fd75f36ebffdff5d7cdbafff7fd75f36ebffdff5d7cdbaffe21175f36ebffdff5d7cdbafff7fd75f36ebffdff5d7cdbaf3779975f36ea7ad1d5d7cdba4f95fd75f36e0080045d7cdb802001175f36ebffdff5d7cd02fff78975f36ebffdff5d7c8a2fff66575f36ebffdff5d79a42ffea0175e200bff8805d7880002000175f36ebffdff5d7cdbafff7fd753368bf7dfb5d7cdbafff7fd75f36ebffdff584cd02f17789613340bf7dfb584cd02f17789613340000000
  | 0, 8 => 0xaf8f2e79cbc66be3cb9e72f19af8f2e70c9c66be3cb9e72f19af8f2e79cbc66aafc97e48f04aa8f2479cbc66aa3c91e40f00aa8f245000802aa3c91e40f00aa8a0079020037df7ffbfffffdf7dffeffffff7df7ff93e77fdf7dffc0208137df36fbffdffdf7dffeffffff7de201bff880df7dffeffffff7df7ffbfffffdf7dffeffffff6937d1bc5fe2df7dffeffffff3cf5ffb7ef7f8f0d2e69cbc65f7fb6efffdff7dfa803ffe20175f36ebffdff5d7cdb863439961f346bcdde65d7cdbafff7fd75f36ebffdff
  | 0, 9 => 0xaf8f2e7fdffeebe3cb9ef3f99af8f2e79cbc66be3cb9e72f19af8f2e79cbc66be3cb9e72f19af8f2e79ca802be3cb9e72f19af8f2e79cbc66be3cb9e72f19af8f2e7903c02be3cb9e72f19af8f2e79cbc66be3cb9c32719af8f2e70c9c66be3cb95852e2af8f2e50c8866be3cb9400200af8f2e79cbc66be3cb9e72f19af8f2479cbc02be3cb9e72f19af8e0a79cb466be3cb9e72f19af8f2e70c9c66be2947e72866af8a0079ca002be2801400000af8f2e79cbc66be3cb9e72f19af8f2e79cbc66be3cb9e72f19
  | 0, 10 => 0xfacff47f17f8beb2a01fc5880efbf7ffdfbdffbefdffe7af1defbf7ff4f9dffbefdff408204efbf2e7dfbc67befdfff7ef7fefbf7fd020813bee801f7e800ef8f7e7ddbdefbefdfff7ef7fefbf7fd020813befdfff7ef7fea8f747d13d8bbefdfff7ef7fefbf7ff9ebc77befdff408204ef8f7e7ddbdeeff3eb9ef3f99bfca807bce202ff3eb9ef3f99af8f2e79cbc66befcbfe7af1dafbf2ff9ebc76befcbf408204af8f2e79cbc66be3cb9e72f19af8f2e79cbc66be3dffe72f7faf8f2e79cbc66be3cb9ff7ffb
  | 0, 11 => 0xfffffffffffffffffff408204fffffffffffffffea01fff880fffffffffffffeb3fd1fc5fe2facff47f17f8bfffffffffffffffffffffffffffffffe7af1dfffffffffffffffffffe7af1dffffffd020813fffeb9ffff99ffffae79ebc67fffb6ffffdfffffffffffffffffea01fff880fffa807ffe203ff3ff9ff7ffbffcffe79cbc67ff3ff9ff7ffbffcfae7fdfe67ff3ff9ff7ffbffca807fde203fffffffffffffffffffffffffffffff408204fffa807ffe203fffffffffffffacff47f17f8beb3fd1fc5fe2
  | 0, 12 => 0xfacff47fdffefeb3fd1fc5fe2facff47f17f8beb3fd1fc5fe2facff47f17f8beb3fd1fc5a80facff47f17f8beb3fd1e40f00facff47f17f8beb3fd1fc5fe2facff47411d8beb3fd1432219facff45000803eb3fd1fc5fe2facff47f17f8beb3e91fc5f80facff47f17f8beb3b41fc5de2facff47f17f8beb3fd1fc5fe2facff47f16a03eb3fd1fc5fe2facff47f17f8beb3fd1400200facff47f17f8beb3e91fc5f80faced07f1778beb2a2ffc589dfaca807fde203eb2a01fc5880faca807f16203eb2a01400000
  | 0, 13 => 0xfffff47ffff8bffffffffffffffffffffffffffffffffcda84ffffffffffffffffffffffffffffffff4f9dffffffff408204fffa807ffe203ffea01fcd880fffffffffffffff3ff9ff7ffbffcfae7fdfe67ff2a01ff7880ffffffffffffffffffffcdfe6ffffffd020813fffffffffffffffedbffff7ffffea01fff880ffcffe7fdffefeb3fd1fc5fe2faca807f16203eb2a01fc5880facff47f17f8beb2a01fc5880fafff5ff37f9bebffd7408204fafa807f36203eb3fd1fc5fe2facfffff17fffeb3fd1fc5fe2
  | 0, 14 => 0xffcffe5000803ff3fd1ff7fe2ffcffe7fdffefff3eb9ff7f99ffcffe7fdffefff2a01ff7880ffca807f16203ffffffffffffffffffd020813ffffffffffffffffffd020813fffffffffffffffa807ffe203ffffffffffffffffffff37f9bffffffffffffffffffd020813ffffd1ffffe2fffffffffffffffffff408204fffedbffff7fffffffffffffffffa807ffe203ffea01fcd880fffa807ffe203ff3ff9ff7ffbffca807fde203ffffffffffffffffffffffffffffffffcdfe6fffffff4f9dffffffff408204
  | 0, 15 => 0xfffa807ffe203ffea07fff884fffa807fff7efffea01fffdfbfffa807ffe203ffea01fff899fffa807ffe203ffea01fff880fffa807ffe203ffea01fff880fffa807f36203ffea01fff880fffa8079ea003ffea01fff880fffa807ffe203ffea01fcd880fffa8074f8003ffea016c9880fffa8050215efffea01408000fffffffffffffffffff408204fffa807ffe203ffffffffffffffffffd020813ffffffffffffffffffd020813fffffffffffffffa807ffe203ff3ff9ff7ffbffcffe7f17f8bff3ff9e72f19
  | 1, 0 => 0xfffffffffea13ffffffffffffffffffff37f9bffffffffffffffffffffffffffffffffcdfe6fffffff4f9dffffffff408204fffffe7ffffeffffffffffffffffff47ffff8bffffd1fffa80ffffffffffffffffeb9ffff99ffffae7ffea03fffe91ffff80fffedbffff7fffffb6ffff884fffed07fff78bfffa29fffd99fffa807ffe203ffee91fffa80fffba47ffea03ffeb47fff8e6fffad1fffe39bffea01fff880fffa8bfffe277ffea2ffff884fffa8a7ffe267ffea2ffff89dfffa8bfffe277ffea01fff880
  | 1, 1 => 0xffffffd020813fffff9fffffbfffffffffffffffffff408204fffffffffffffffffff408204fffff47ffff8bffffd1fffa80fffff47f37f8bffffd1408200fffffffffffffffffff408204fffffffffffffffffff408204ffffae7fffe67fffeb9fffa80ffffae79ebc67fffeb9408200ffffa47fffe03ffffffffffffffffffd020813fffb6ffffdfffffedbfffe213fffb6ffffdfffffedbd020013fffb41fffde2fffe8a7fff667fffffffffffffffffffffffffffffffffffe6ffffffffffe77ffffffffffff
  | 1, 2 => 0xfffffff923c13ffffffffffffffffffffffffffffffffffa84ffffffffffffffffffffcdfe6ffffffff37f9bfffffffcda84fffffff9ebc77ffffffe7aa04fffffff923c13ffffffd3e77ffffffff4f8813ffffffd0c766fffffff0e9c77ffffffd3e77ffffffff431d9bffffffc3a71dffffffdb26a13ffffff6c9a84ffffffd020813ffffff58d2e6ffffffd634b9bffffff489284ffffffd020813ffffff43a21dffffffd0e8877ffffff408204ffffffd020813ffffff408204ffffffd021dffffffff408204
  | 1, 3 => 0xfffffffffff9bffffffffff9dffffffffffffffffffffffffffffffffffea13fffffffffffffffffffffffffffffffffffffffffffffffffffffffffcdfe6ffffffff37f9bfffffffcda84ffffffffffffffffffff7ef7ffffffff9ebc77ffffffe7aa04
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0e0003c60003324000cd70000368000cbc003ffe000ff8000ff980033dc003f3e000cdf000fc97fffffc003f24000fff000fc90003340003f00000cc00003368000ca00003c60000e700000f800007c000001ffffff0000007ffccbc000001fff0000000007fbffdc000001f9efef0000007e78cbc000001f80fe000000079fff7c000001f7ef3f00000079c3c6000000006fcd70000006478cbc0000006e1cd00000007e7cfbc000001fff33f0000007e40ca000000018f0e700000001fc07c000000000fff
  | 0, 1 => 0xff00f81bc05c3fc03e0000000ff00681fc03c3fc00007f0000fe00f01fc07c3e00380700180c600901bc05c0c40da01e32f031006807803c33bffe061fff0cefc97fffffc33bf24061cd00ce0097fffffc338024061010039fff8043ffc0e401bffffff039006804002001fffe00ffff007001803c01c003fffffffff000ffffffc000003ffff90fff000fff81ffffc003ffe000fff000fff8003f80003ffe000cd7000fff8000000003ff8000ff8000ff90003fdc003fda000fef000ff00003f80003f3c000fdf
  | 0, 2 => 0xf07ff9863f3dfc1c3c7fffffff070f1f9c3c63c1c3c67efcf7f070f1fe7cfbfc1c3c618f0e7f070f1803c31fc1c3c610e027f070f18000003c1c0c218f027f07000063c003c183c418f0e7f010f0863839fc040c218e027f000f0060038001830400f0c7c01030843809cc18305ffffff3060c10204303ffc0fe1ff03ff07031863c09fc07ffe180ffff01030fffffffc040c218f0e7f0103086000803ffffe07ffff0ffff001fff803fff3e07fcdf0ff00fffffffc3fc03ff80fe00ff00ffffccfc3fc03e07f01f
  | 0, 3 => 0xf3f3f7fe7cfbfcfcfde00000003e3c7787cf3fffccfffff33ffff33f8000003f18ce5fef337ffffffffc7fe3ffccffff1338f39ffffe43fffce7325f90cd7f39ffffe43fe3ce4cdbfffffff3933681bf35fce4cdbf90328f393368000003ce40dbf90328f390007e40003cc4cdbf90328f31036fe40ca3c00cc1f803200f830e79c0c600e0c19e70f180383067840c230c40db9103283083001a00003ffc3fe1ff0ffff80fe07c03e3f3ffe61efcf7fcf0f987bc3dfcfc3de19f0eff07fff863ffffc1fc3818ff18
  | 0, 4 => 0x3801c00000000000000000000380000000000000000000000000003ffffffff1ff8fff0007fc40033df3ff971ff8fcfff99fbf3dff3c0007ef000cc9f389dbb0dff3ffe67e1cf03fffcf9bff37cffc0006ff000331fc69a7b33cffff3e6f1cd83cefff9b87ffcf380da6e132f3cefc97fffffcf3bf2591e32f3cefc97fc7fe0f3bf246e1cd03cefc90187340f3bf240000003ce0007ffc000f380006e10003c6fc91b87340c03f00680cc03000001a0000033bf24661cd00c8f08198304031b324061cd0
  | 0, 5 => 0xc310369b873430c40da000000c310306478c9f0c40c191e320c310066478c3f0c401991e308c31000647801f0c7f2591ecd0c3100064780030c4000000000c300366478cbf0c00d9910328c000306438c9f0000c000e007cce0396584cc3003fff900fffc00ff06403f830000c1900320c0003000000030000019000000300066078c3c0c001800e0070000006038c1ccd831d8913c8030fffe043ffc0c001981030803000600000000c00018100000000006000c00c20c0068e007000fff803bffc0000da00e32f
  | 0, 6 => 0xc0c0801bb05ff070e21e0c300c0c087fffffc303020060c100c0c080000000300000060000000c000003003ce4cdbf9e32ff393368000003ce40dbf9e32f0383067840c23cdc3df99f3eff31036e678cbf3fffff97ffffcff03fe5fccff0e40db91e32fc31fffe47bfff0c7ffe000fffc31ff6e47bfbf0c40dbffffffc31036fe78cbf0c40db91e32fc31036e47801f0c40db91e000c31036e440ca30c40db90e327c31036e400c830c40db81e30fc31036e040c230c40da00e007
  | 0, 7 => 0xcecc901bf35c31bffe06ffff0c6fc901bf35c31b325ffffff0c6cc901bf35c31b32406f0070c6cc901bc00031b324060cd00c6cc9003b31c31b32400e0070c6cc9000330031b324060c100c6cc9003801c31b325f903280c6cc9000000031b30006fcc70c6cc001bf30031b02006fc170c6c0801bf04031800006f0070c633681bcca031800006f0000c6000000000030332006ecd70c0c0801bb05c303320060cd0000cc0003b31c00000000e007039cc68043320003301ffffff000cc00003300003300000000
  | 0, 8 => 0xc0c087983c400c3c19e10f08030f066040c200c0019e10308000f007803c0001fc07e0ff07000f0079c3c60003c01e00f00000f000000000000001e0030000000078000033df3ff97ffffcf7cff81bf35f3df3ff91e32fcf7cff80000033df32597fcd7cf7036e5fccbf3dc00197f000cc6cf965bffdf0c73db91efefc31036e478cbf0033c1900fe00f6ccf61fff7f3c70fb97ef3f0f0c0e61c3c60f3bf246efcd73ce0001bbc003f1f3e61efcf7fc7cf9863c39fc1f3c618fce70ffccf81ff37c33bf2406fcd7
  | 0, 9 => 0xf8f0e7fc3fe03e3c39ef1fd80f8f0e7fc3ce03e3c39e70f180f8f0e79c30403e3c39e703080f8f0e79c00003e3c39e60f100f8f0e7843c203e3c39e103080f8f0e7803c003e3c39870f180f8f0e01830403e3c398103080f8f0e00000003e3c3818f0e70f8f0e01c00603e3c380000000f8f0879c3c403e3c19e70f080f8f0079c3c003e3039e70f180f8c0879c30403e0019e703080f80066040c203e03c7e700e70f800079c00003e00000000000f0f0e79c3c603c3039e70f180c0f087983c40303c20060c10
  | 0, 10 => 0x7800c00000001e00000cf9f3efdfbcff3e7cfbe70f18cf9f3ee478cbf3e7cfa000000cf9f0e7dfbc633e40dbf7e32fcf903680000033e4001f7e000cf8f3e7dc3ce30c7cdbf1ef2fc31f3680000030c40dbf1e32fc00f307c03c803e3c39e7ef1f0f8f0e79c3c603e3c380000000f8f0e79c3c60ffbf3def1fd83fe0007bc40003fbf3de71fd8ff9f3effc3ce03ffc3fe7ff1f0fff0ff9c3c603ffc3e0000000fefcf79c7f603fbc3de71f180f9f0ef9c3c603e3fffe70fff0f8fcf79c3f603e3c39ffffff
  | 0, 11 => 0xcffffffdfffff3ffffe000000cff036fdfccbf3fc001f7f000c31036fc78cbf003fc1f00fe0c000307c00c803fbf3de7ffdf0fefcf79c3f603fbf3de70f180fefcf01bf35c3fbf3c060c100fefcf00000003fbc39e7ff180fef0e79c3c603fb325e7fcd70fe00679fcc3c3f8001e7f0000fe00001bc0003e3f39e70fd80f8fce79c3c603e3c39e70f180f8f0e79c3c603e0019e703080f800079c000031bf25e6ffd70c6fc901bf35c31bf240000000c600079bc0000c0019e1e30f000fc07803f00003f00000cc0
  | 0, 12 => 0xf00ff07ffffffc03fc1f90fe8f00ff07e03f83c03fc1f80cc0f00ff07e00c83c03fc1f80000f00ff07803f03c03fc1e00f00f00ff06403f83c03fc0000cc0f00ff06400c83c03fc007f01ff00ff00000003c03f01f80fc0f00f307e03c83c03c01f80f00f00cf07e03f83c03301f80cc0f000307e00c83c000c1f80000f000307e00003c000c1900320f000300000003c000c0000000f000007e00c03c00001f80300f000007e00003c0003ff8001ff000007ffc003c00001f80000f000000000003c00000000000
  | 0, 13 => 0xf31ff07e7bf83cc40dbf9e32ff31036fe3801fcc40dbf80000f31036e478cbfcc40da00e007f31036e478cbfcc40da000000f310007e78003cc4001f80000f300067e78c3fcc3fd9f90fe8f300067e40c23cc0001f90000f00ff07e3bf9fc03fc1f80fe0f00ff00000003c000c1f8e327f000007e3801fc00001f8e000f00ff07e03f83f3bfe5fe1ff0fcefc97f87343f38001fe1000f39ff6fe43fa3ce4001f90000f07ff1fe3ff9fc1ffc6000000f070007e3c003c07fc3f80fe0f00ffffe03fffc03fe5f80ff0
  | 0, 14 => 0xff8ffe0000003fe3fc1ff0fe0ff8f3e7fc3ce3fe3c39ff0f18ff80367fc0ca3fe0001ff0000ff80007e00003fdffffffffffff7fff8000003fdf3ffffffffff7cff8000003fdc0dbfff32fff70007ffc003f1bfe5fefff7fc6ff97e03f83f1bfe406fcd7fc6ff90000003f1bfc1feffe0fc6cf97fbffdff1b3e4000000fc6cc97fbf35ff180c1fef327fc60007fbc003f18001f80000fc600001bc003f03fe1fe0ff0fc00007f80003ce40dbf9e32ff31ff6fe7bfbfcc7fdbf80fe0f31ff6e478cbfcc7fda000000
  | 0, 15 => 0xfff006fffc023ffc007fff007fff0007ffffffffc001fff32ffff0007ffcca3ffc001fff01ffff0007ffc003ffc001ff0000fff0007fbc003ffc001f9e000fff0007e00003ffc001e7f000fff00079c0003ffc00197f000fff00001bc003ffc000000000fff0006478003ffc0006e1000fff0000003fffffc000000000ffefff7ffffffffbffc000000ffe0007ffc003fe7ffbffefffff9ffe8000003fe7cfbffef3fff9f3e8000003fe40dbffe32fff90007ff8003fe3ff9ff0ff8ff8ffe7e03f83fe3ff9e70f18
  | 1, 0 => 0xfff036fffc003ffc0dbf9e32ffff036fe00c83ffc0db97f32ffff03681bc01fffc0da000000fff036e478cbfffc0da000000fff0367ffcca3ffc0c1fff327fff0307ffcc83ffc0c1fff000fff0067ffcc3fffc019fff308fff0067ffc003ffc001fff300fff0007ffc01fffc001fff000fff0007ffc003ffc001fff000ffffc97fff343ffccdbfff328fff036fffcca3ffc3c7fff0e7fff030fffc09fffc0c3fff020fff00ffffc07fffc03ffff000fff00e7ffc063ffc025fff017fff006fffc03fffc025fff010
  | 1, 1 => 0xffffff8000003fffff9fffff8fffff97ffffdfffffe4000000fffff6fffffbfffffda000000fffff07ffff83ffffc1fff000fffff07e03f83ffffc0000000ffffcf7ffff7fffff3c000000ffff3effffcfffffcfa000000ffff0e7fffc63fffc39fff000ffff0e79c3c63fffc38000000ffff007fffc03fff3fffffffffffcff8000003fff325fffcd7fffcc97ffc003fff32406fcd7fffcc90000003fff301fffcc0fffc087fff043ffc0fffff33ffff036fffccbfffc0dbfff320fff036fffcc23ffc0dbfff007
  | 1, 2 => 0xfffffff803c03ffffff97ffffffffff81bf35ffffffe06f000ffffff8183343fffffe000cc0ffffff8000003fffffe000000ffffff8183043fffffe060000ffffff8003003ffffff91e32fffffffe478003ffffff900320ffffffe040c23fffffe00e007ffffff8000003fffffe000000ffffff9b87343fffffe061cd0fffffffe40ca3fffffe18f0e7ffffff8600383fffffe0810c0ffffff8600083fffffe07f01fffffff81c0063fffffe061cd0ffffff8184043fffffe010008ffffff8003ffffffffe000cd0
  | 1, 3 => 0xfffffffffff83ffffffffff18ffffffffff35ffffffffff32ffffffffffc003ffffffff0ff8ffffffffbffdffffffff9efeffffffffe78cbffffffff80fe0fffffffe00c83fffffff80000fffffff9fff7ffffffff7ef3ffffffff9c3c63ffffffe70000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8fd9d39d1c43ed1c635b848fd3c385ae43ed8d479c048fd9d3911c48fd3c3944444f218674e444f19d1e5b844f19d0d4e444f18d3961848fd28674e448fce41698d44f0e4635b848fd8d3952848fd9d190e448fd3c634e54
  | 4, 0, 1 => 0x7e4c83d16048fd3c3904448fce44718d43ecc16352e44f18d3921844f18d3941244f18d395c048fd8d3912844f0e4101b84674e4169b844f19d3d9b848fd3c3918d44f19d6e8f148fce42b91c48fd3c6347848fd8d3951e4
  | 4, 0, 2 => 0x4f0e42b9b848fd3c63ce448fce41011c44f19d754e443ed32634be48fd3c37dae4674e4471b844f0e40498d48fd3c1e58d48fd9d488e444f19d391b848fd8d3945a43ed8d568a64674e40491c48fd9d1e51c48fd9d588da4
  | 5, 0, 0 => 0x23f4f18d320e550013c3ecc86364050019d320ec4a21850023f4f0fb635c350023f4f1be390ae50013c3ed73675be50023f4f19d0d10050023f7e4ab3696150013c3ee18675be50019d4f0ec322185000008fd3c634e540023f4f0fb3217950023f4f19d391d650023f4f0fb3218750013c3218d3ee5950023f4f0ec635be5
  | 5, 0, 1 => 0x23f4f19d3edae50023f4f0fb2b9ad50023f4f0fb6756250013c3ecc86226550023f4f0fb429be50023f4f0fb27d8d50023f7e53c320e35001f9321333c59650013c3ec12101be5001f9674fb3205d5001f9674c83d1755000fb0485a675be50013c04872675be50023f3ed9d471be50023f3ed28635c350023f7e53c3ecb15
  | 5, 0, 2 => 0x13c634fb27e1850013c3ee3f635b950023f7e59d3911c50023f4f18d674e550023f4f18d3ed0c50023f7e59d3207d50013c3ed9d6fa5750013c3218d3ee5a50023f4f0fb5857b50023f4f19d6f86d50023f674fb3911c50013c3ed8d70e1850023f674c85bcda50013c3ecc80484450013c3c59d6fa5d50023f4a0fb27d8d5
  | 5, 0, 3 => 0x1f93219d3d53350023f3ecc81598d50023f3ed76675be50023f675823911c5000008fd9d3911c40023f4f19d0d0e450023f4f0fb111c35000fb8fd32675be50023f4f0fb2b9be50023f3ed33675be50023f4f0fb3218450023f4f0fb2e58d50023f7e4e52b91e50023f4f0e46f98d50023f4f0c81c18d50023f7e53c3207a5
  | 5, 0, 4 => 0x23f4f0fb0d1aa50023f3ecc817d8d50023f4f0723218d50023f3ecc876d1850023f88d28674e55001f93219d3e12e50013c6763f3edba50013c674e48fdb850023f4f0443ec9f50023f3ed282298d50023f674c84a8ec50023f4f19d3962350013c3ecc86e18d50023f674c83911c50023f4f0fb2298d58fdf96753c3ecc86
  | 5, 0, 5 => 0x23f4f0ec3218d50013c88e18674e55001f94f0e52b9c050023f3edbe470ae50013c3ed8d22a1850013c3ed9d6e2675001f932176675d050013c675be390125000fb4f15a675be50023f4f18d1c8d650023f321281c98d50013c3ed8d8fdc150023f4f0fb675b550023f4f19d6f87950023f3ed1e675be50023f3ec5a3218d5
  | 5, 0, 6 => 0x19d4f0c03c5f150013c8fcfb659bb5000fb3218d16a1850023f4f0fb675c450013c3218d1ca1850023f4f0fb6343750023f4f0fb6743450023f3ed28635be50013c3edbe6e04050023f320ec4a18d50023f6753c320765000fb675be6e05a50013c675be6e0725001f9321613ee5750023f4f182390ae50023f4f0fb635be5
  | 5, 0, 7 => 0x23f4f0fb3918d50023f3ecc84b18d50023f6353c3ecab50013c3ecc88e98d50013c8fcfb675bd50023f3ec40169be50023f4f0401c9be50013c8fcfb3218c50013c8fcfb3218a50023f16872675be50023f4f0fb1108a50023f3ed8d70d1e5001f9321613697350023f3218d3ed6c5001f93219d59a5750023f4f18d27ce15
  | 5, 0, 8 => 0x19d320ec0492850013c3223f3ed8950013c8fcfb3018c50023f3ed1c6f98d50023f4f18d3ed0b5000fb6751e7022350013c3ed9d049be50023f7e4fb3211a50023f4f1f93918d50023f3ecc81105a50023f4f0c81107250023f7e59d4f09850013c3ed9d6f80d50013c3ed8d6fa1850013c320ec6361850013c3edc0675be5
  | 5, 0, 9 => 0x1f9321963ed7650023f4f0c83918d5001f9674c83ed7450023f4f0fb111be50023f4f0fb635ae50023f4f0c8110ec50013c3218d3edcc50023f3ed8d2995d5001f94f0fb3219450013c3ed9d6fa4450023f3ed9d0d11c50013c3ed8d2fa545001f932121385cf50023f4f1823918d5000008fd3c3918d40023f674fb321685
  | 5, 0, 10 => 0x23f3b128675c35000fb3223f4e98d50023f3ed9d471e650013c8fcfb659be50023f674fb3212650023f4f0e5675be50013c320fb8ad8d5001f96753c3ecbf50023f3218d3ed6a50013c3ecc80658d50013c3ed8d70dc050023f4f0fb1103750023f4f0fb24dbe50023f3218d3697850023f674ec2dd285000fb6763f6f9365
  | 5, 0, 11 => 0x23f4f0e46758d50013c6763f6f8f650023f4f0fb0d0ae50023f6753c3ecb850023f4f19d1e22350023f3ed8d4f15250013c634123ec9f50023f674ec27d285001f96753c3207350019d4f0ec2de1850023f674e547a235000fb675be4701250013c674e46f9b850013c3ecc8875935001f93223f3d16150013c3ed8d049c35
  | 5, 0, 12 => 0x1f94f0fb3204250013c674fb6fa5850013c3ecc86363f50023f4f18d70ce550023f3ed9d6f94550023f7e59d3ec9550013c3ed9d6fa5a50023f4f223634e550023f4f1be3904050013c674fb3221a50013c8fcfb6f9d150013c3b19d70e1850023f4f0fb585be50023f675be3905a50023f7e59d4f0a250013c3ee3f6f99b5
  | 5, 0, 13 => 0x23f4f0c83f58d50013c3ec122b9be50023f674c83b92850023f3218d3ed215000fb3213c8c98d5000fb3218d4ba6150023f4f19d3922350023f4f0fb635aa50023f4f18d3ecd650023f3ed283218d50023f4f0fb6757b5001f93213c3d1965001f93219d3997350023f4f0c837dcd50019d4f0ec27e1850023f4f18d3edb15
  | 5, 0, 14 => 0x23f675be3ed2250023f4f0c83c18d50013c674e504a2350013c3ed8d3221850023f4f0fb0ddbe50013c3ed8d0488a50023f674ec2292850013c3ed9d6e1be50013c8fcfb3018d50013c3218d3edcf50013c674e57022350023f3218d3ed1f50023f3ed3c545be5001f9320fb5826150023f6752827cea5001f96753c3ec8c5
  | 5, 0, 15 => 0x23f3edbe4f19150023f4f0e5676155000fb3218d0485a50019d4f21827cea50013c3218d0487250023f3ecc84718d50023f4f0fb101be50023f3ed9d169be50023f4f19d1c9be50023f674c817cec50023f4f18d27d145000fb321286361850023f674ab3696e5001f96753c320f25000c86353c3ed7350023f4f0fb0d18d5
  | 5, 1, 0 => 0x19d4f0fb3202b50023f4f0b33858250023f674fb3206050013c7e59d391b850023f4f0ec675be50023f4f19d6f90050013c3218d3c65d5001f9674fb3213050023f4f0b3385c950023f4f0fb3204450023f6753c3ec8e50019d3ecc14ba2350019d4f0ec22a1850013c674fb391b850023f674fb5a5be50023f320ec101285
  | 5, 1, 1 => 0x13c3ed9d0d01250023f4f18d1c9c35000c86353c3ee5750013c320ec1021850023f4f0fb6f9c65001f94f0b3385cf50019d320ec16a1850023f7e59d320dc5000fb6751c6f9b850013c3ec12635be50013c320ec0498d50023f4f0fb6343250023f7e4b33852150023f674c81d52850023f4f0e16f9d250023f3ecc8111285
  | 5, 1, 2 => 0x23f4f0c8728e150013c3ed9d0d24450023f3edbe4704050023f7e53c3ec9150013c674c8391b850019d4f0c83ea1850023f675be4707250023f4f0ec2dd8d50013c675be3edd55001f93219d5966150023f7e59d3eca850023f3ed8d4f15450023f3ed6c675be50023f3ed8d169c350013c67582391b85000004f19d391b84
  | 5, 1, 3 => 0x19d4f0fb321ed50023f3ecc85058d50023f4f017674e550019d3ed5a29a2350023f4f18d3ec8050013c3ee3f655be50023f4f0ec635c350023f6753c320eb5000c86363f3ed7650023f6345a3ec9f5000fb8fd323218d50023f4f18d1c89f50019d4f0c81d61850013c3ecc8112185000fb675be4f1e550023f3ed333218d5
  | 5, 1, 4 => 0xfb6353c3215a50023f36978675be50023f4f0fb3204550023f4f19d391be50023f3ed8d3211e50013c3ecc80458d50023f4f0fb3215f50023f3ed9d6f85250013c3edbe6e0ae50023f674e44f11c50023f4f0fb2ad8750023f4f0ec27d8d50013c8fcfb675bb50023f4f1be3ed8f50023f4f0c863cec50023f320fb4a98d5
  | 5, 1, 5 => 0x23f4f18d3ecb350023f4f0e51022350023f674e516a2350023f4f0fb6f9aa50023f3ed9d0d14550013c3ed936fa6650023f3ed8d1688a50019d4f0c886cf150023f4f18d1c88a50013c3ecc866e1850023f3ec5a2b9be5000fb8fd3c3058d50019d4f0c88acec50019d4f0c8064ec50023f4f0e16c62350023f4f0722b9be5
  | 5, 1, 6 => 0x13c3ed8d321c050023f3ecc86452850023f4f09f634df5001f93ed9d3152e50013c3edb86f98d50023f674e46f91c50023f7e4fb3206550023f4f10a27d825001f94f0c03c59650023f4f0ec2298d50023f3218d1687250023f3ed9d6f86450023f4f0e52b98250023f4f18d27cea50023f4f223634e450023f3213c3b98d5
  | 5, 1, 7 => 0x23f4f19d1c9c45000fb321280498d50023f4f19d0d07250023f4f18d3ec9a50023f3ed186f9e250023f3ecc8459dd50023f3ed28675be50013c3ec123218d50023f3ec5a635be50023f674ec3212850023f4f18d3ece550023f320ec1698d50023f4f072635be50023f4f0fb675be50023f675be4f0e750013c3ed9d0d1b85
  | 5, 1, 8 => 0x19d3ed322fa2350013c3edcf675be50023f4f0c81d58d50013c3ed9d6f83550023f4f0e52b9b750013c3223f3e98d50023f3ed21675be50023f4f1f9634e550023f4f0fb0d0405000fb4b99d6fa6150023f3ed9d0d05a5
  | 6, 0, 0 => 0x7e59d3ee3f3213e60019d4f0c83b21858fd3c3ed8d320b76674fb8fd3c3062368fd9d4f0fb320a168fcfb7e59d6f91c68fd3c674fb7e50b67e59d3213c3d25d68fcc84f0fb5842868fd3c674fb3221668fd9d3ecc81560867e53c320403c65d64f0fb8fd9d64dbe64f0fb3223f6761d68fd3c3edc36dcae6674fb4f15a322236
  | 6, 0, 1 => 0x8fd9d4f0c805cec68fd3c3219d3ee0267e59d8fcfb4cc8a68fd9d320fb5b85a64f0c80a19d3ee5a68fd9d4f0fb074cd68fcfb3213c609de66753c320123aa2a68fd9d3213c5b87267e59d4f0c81d25d68fd9d3ed5d29a1267e4fb3219d4f24566753c3ecc88fe0e68fd3c3ecc87e58f68fd3c3ecda675be68fd3c3ecc8675a86
  | 6, 0, 2 => 0x6753c320fb7b25c68fd3c3ed8d3222367e53c3ecc864dc268fd9d4f07222a2367e59d3205a3ee5767e59d3ee3f4c88a67e59d320724f25767e59d4f0fb2fa5468fcc84f0fb5b84068fd9d4f0fb2762368fd3c7e58d3ec9f68fcfb6753c7688a60023f4f0fb635c358fcfb3218d4f11664f0fb8fcc86558268fd3c3ed9d0848a6
  | 6, 0, 3 => 0x23f3ed9d6f91c58fd3c3ed9d6f83468fd3c3ec4022a2368fd3c675823ed0b64f0fb3223f6366567e59d3ed73320a667e4c8674fb8fd3867e4c81013c3ee5768fd9d3ec5a22a2367e59d22a3f3ed7668fcfb4f15d675be68fd3c634fb3211468fd9d4f0fb3201c67e53c3ecc86764f68fdf9674fb2995d68fd3c3ed9d6ddbe6
  | 6, 0, 4 => 0x8fd3c3ec8a2b98266753c320fb8fdf168fdf93ed9d3214468fdf9674c83697866753c322183ecea67e59d3223f3ec4864f0fb3223f1020468fd3c3ecc860a1568fcfb3212888d8d68fd9d4f0fb2188a68fd3c7e59d320e468fd3c3ed8d321c367e59d4f0fb2ad7368fdf9674c811cda67e53c3ed9d3200e68fcfb675826f91c6
  | 6, 0, 5 => 0x8fd9d3ecc80512566753c3ecc87e62b64f0fb3219d6341268fcfb3219d0845a68fd9d4f09f3aa2366753c3edf93201968fcfb2995d6758266753c3ec8a8fe1f68fcc86753c7687268fd3c3219d0847268fcfb674c86f91c67e59d3223f4cc7264f0fb2f99d60a5468fd9d322234f0ee60023f4f18d3ec9f58fd3c674fb2ce236
  | 6, 0, 6 => 0x8fd3c67582320e467e4fb8fcc84c84067e59d320fb5d66168fd3c3ecc8675d368fcfb6f99d4f1e268fd9d168723222367e59d320728fd7668fcfb3213c7684067e4fb3213c675a468fd3c3ecc80844068fd9d3eca67e55867e4c88fcfb4cc4068fd3c3ecc86741667e53c674c8395c068fcfb3219d7685a67e59d8fcc84c8726
  | 6, 0, 7 => 0x8fd3c3218d3ee2a66753c8fcfb3221c68fd9d4f0fb0a08a68fdf94f0fb0dccf68fd9d4f0c82187268fd3c3ecc81022468fcfb1005a3222367e4c81023f3ed766674fb7e4c88fd3a67e59d3ecc88fd4f68fd9d4f2233b08a68fdf93219d3ed0268fd3c100723222368fd3c634fb3209f68fd3c675be3edcb64f0fb6763f6f9b86
  | 6, 0, 8 => 0x7e53c320fb6581268fcfb675be4f1e668fdf93ed9d4788a67e53c3219d3ece268fd3c1c8c82b98268fdf9674c81410467e53c3ecc864e6667e53c674c83941268fd3c3ecc82184068fd9d4f0c83aa0f64f0fb3218d8fe1868fdf93ecc84f17a68fd3c3218d3ee2c67e59d3ecc84f24e68fd9d3ecc82185a68fcc836978675826
  | 6, 0, 9 => 0x8fd9d3ec8a4963164f0fb1023f3221f64f0fb8fd9d3222267e53c3ecc8675af67e59d3ed3c5688a6674fb16a3f3221f68fd9d4f0fb3209968fd3c674fb7e4bd64f0fb3218d88e1868fd3c3ecc86344466753c1ca3f3221f64f0fb675c03222367e53c674fb8fcc468fcfb168c82b98268fcfb3218d4f23367e59d320fb5e2576
  | 6, 0, 10 => 0x4f0fb3218264e6668fd3c674fb3962363ecc86753c8fdf868fd9d322233b05a68fd9d4f0fb2ad6e68fd9d4f0c80a07268fd3c3218d3edcd68fcfb6753c7e55268fd9d4f0c81de2a68fd9d3ed6e320a668fcfb675be4f23167e59d320fb3d12e68fd3c3ece1675be66753c8fcfb301f168fd3c3ecae7e5be64f0fb6363f320be6
  | 6, 0, 11 => 0x8fd3c3edf96348a68fd9d4f0fb2290568fd9d4f0fb7e4d467e59d4f0c800cf168fd9d4f0fb26a2368fd3c3ed8d675c364f0c86363f3ecf167e59d321785ccda64f0c88fcfb675c868fdf9674c84787268fd3c3ecc8609aa68fd3c3ecc80a04068fd3c322233b04068fd3c3ed9d2b1be66753c3ec123222368fd9d3ecc80a05a6
  | 6, 0, 12 => 0x8fd3c674e57e62368fd3c3ec400de2368fd9d4f0c81ca0968fd3c3218d3edd264f0fb3219d7d41268fd3c3ecae609be60023f4f0fb2b9be57e59d4f0c85687267e59d3ee3f3205868fd3c3ec282b9c368fdf93ecc8478406674fb322234a01267e59d3ecc83052e68fd9d4f0fb2ae1368fdf94f0fb24dc368fdf93eca6675546
  | 6, 0, 13 => 0x8fcfb3219d4f02e68fdf93edc3478ae67e4fb4f0c85684068fdf94f19d3ec9066753c3223f88cfa68fd3c3ecc86760d67e4c84f0fb5841268fcfb675824f15263ecc88fd3c675d968fd3c3218d3ec7268fd9d3ed3c3221266753c3edf1320be68fd9d3213c3ee0667e59d3ecc84b95c68fd9d320724963167e59d3ecc85685a6
  | 6, 0, 14 => 0x7e4fb3219d45e6168fdf96753c3ecc868fd9d3ecc84a21268fd3c3ecae321be64f0fb321828fe3768fcfb3218d4f11868fd9d4f0c888c7568fdf9321613ecda68fd3c3ecc888c4468fdf93219d3ec5468fdf96753c2691468fd9d4f0fb2de2367e4fb3219d8fd4768fcfb320404963168fd3c3ed9d3221567e59d4f0c81c64b6
  | 6, 0, 15 => 0x8fd3c32028385d268fdf96745a1c88a68fd9d3ee234a0b764f0fb3201260a3968fd3c7e4c86347268fcfb4f0c86761064f0fb675be8fdec68fd3c3ec28675be68fd3c3ed9d22a0566753c320ec8fdec6674c84f0fb7e63468fd3c320ea675cb68fd9d4f0c83b02860023f4f0fb6348a56753c3ecc87b21f68fd3c6758d3ec9f6
  | 6, 1, 0 => 0x8fd3c3219d1c9a666753c3225d7c4f168fdf9674c81a54968fd3c3ed8d3208a68fdf9320da6756668fdf93ecc8461e268fdf93ec401688a68fdf94f0c81b1a768fd3c320fb675c968fdf94f0401c88a6674c87e4fb8fd3b68fcfb3219d455dc68fd9d3ecc87e52868fcfb3213c4a18d60023f4f19d3962358fcfb7e4c86345a6
  | 6, 1, 1 => 0x23f4f0c86347257e53c3ed9d7008a68fdf9674fb2cc5a64f23f3ed963222368fdf9320fb6752168fdf96753c3ec8268fd3c320fb3b18d68fd3c674e5322236674fb4f0c87e63268fdf94f19d2cc7266753c3ecc888e4067e59d3ecc84ba6168fd3c3ecc86758268fd3c3ed9d70e2368fd9d4f0fb320cd68fd3c3ecc8636396
  | 6, 1, 2 => 0x8fd3c3ecc86744668fcfb32118609e268fd3c3ecc81020567e53c320fb675cf68fd3c3ed9d320cb68fcfb3219d16a0568fd9d3ed3c2ea2368fcfb321286758268fd9d321785b8da68fd9d4f1f9320fd60023f3ecc86345a58fd3c3219d1ca0568fcfb88d28675c368fcc80a19d3ed6c68fdf94f0fb2cc4068fcc84f0fb5855e6
  | 6, 1, 3 => 0x8fcfb4f0c86758668fd9d4f08a3aa2a63ecc84b99d60a6166753c3ecc88626b64f0fb8fcc86758b68fd9d4f0fb2ac2868fd9d4f0fb27e2368fd3c3edf9635be66753c8fcfb3222068fdf9320401687268fd3c7e4c83b18d68fdf9320fb585e267e59d4f0fb8fcc068fcc8674fb485c968fcfb6753c455be67e59d3217836a576
  | 6, 1, 4 => 0x8fd3c674c87e4f068fd9d88d283ec9f68fdf93ecc80e94864f0c8674fb725cf68fd3c3ed9d2f22366753c3ecc87e61868fd9d3213c3ec4a67e59d3ee544c8be68fd9d4f0c8054ea68fcc83ed216758268fd3c3ecc86748368fcfb3213c1020368fd9d3ecc84961268fcc86753c3ed6366753c3ee23860b767e59d4f0fb0488a6
  | 6, 1, 5 => 0x7e53c3ecc87004068fd9d4f0fb3220f6674fb7e4c84a21867e59d3ecc80254064f0c83edcf6758267e4fb674c87005a68fd3c3219d3ec3168fcfb3218d4f12567e59d4f0fb2224d67e59d3ed5a320a667e53c320fb65a5a67e59d320fb4f17368fd3c3edf96743467e4fb4f0c8675e767e53c674c87007268fd3c3ed9d320926
  | 6, 1, 6 => 0x7e4fb6753c8fcc568fd3c3ed613222368fd3c3ecc80858268fd3c3ed826f98d60023f4f0fb635be54f0fb3223f88d9b68fcfb4f05a675be68fdf94f1d22cce160023f4f0c83b18d5674c88fcfb4cdf164f23f3ecc06758268fd9d3ecc84f14b68fd9d4f0fb05ccd67e4c8674fb485cf68fd3c3ecae675be68fdf96753c27d146
  | 6, 1, 7 => 0x6753c3ecc8049fc68fd9d4f1f93eca066753c3ecbe87e5467e59d4f0c80487264f0fb322186758267e59d3213c3ecdb67e53c674c88fcf764f0fb674c88fdf667e59d320fb4ce6168fcfb675be4f1dc64f0fb88e18675c368fdf9321213ece167e53c3edc3700ae68fcfb7e59d3211c64f0fb0488a6758268fd9d3ed3c322076
  | 6, 1, 8 => 0x6753c8fcfb3022068fd3c3ecc81182167e53c321cf3ece168fd9d4f0fb3201768fd3c3ed9d6348a68fd3c3ed8d321be67e53c3ecc80484063213c3ed736758268fd3c320403aa2a64f0c8674fb7e63c68fd3c3ed9d6083464f19d3ecc888e5a60023f4f0fb6743457e59d3223f3d17867e59d3ecc80485a68fd9d3205a3aa2a6
  | 6, 1, 9 => 0x8fd3c3218d3ecea68fd3c3ed9d3203468fd3c3ed9d320b068fd9d3ecc805d2868fd9d3ec282995d67e4c84f0fb8fd9966753c3223f3ec2667e4fb3213c6764967e53c3ec122b9c366753c3ec282fa5468fd3c3ecc8675b768fd3c674fb4322368fdf94f09f6750d68fd3c27d146758264f0fb3223f6742967e4c84f0fb675ea6
  | 6, 1, 10 => 0x8fcfb6753c321db68fd9d4f0c888c7068fd3c3219d379cb68fdf94f19d3948a63ecc80485a6758268fd3c3ecc804d8267e59d320da8fd7567e53c320fb64dd164f0c8048726758267e59d4f0c83c65d64f0fb6363f3225468fd9d4f0fb21a0b66753c88e183ec9f67e4c84f0fb6765563ecc86363f4f12e68fcfb675823211c6
  | 6, 1, 11 => 0x4f0c8674fb8fdf067e59d3ed5d568a666753c7e4c83b01268fd3c3ecc84298268fd3c3219d6347268fd9d320283697864f0c87e4fb8fd9c63ed9d6fa3f4f26167e4c88fd3c3ed6067e4fb3213c1014668fdf93ecc8199e268fd9d4f0fb2e62364f0fb320121018267e59d3eca68fd5b68fdf94f0c8385b167e53c8fcfb6588a6
  | 6, 1, 12 => 0x7e59d3213c3ee5767e4c83ed9d4625768fdf9674c81fd7867e4fb3219d0493f64f0c83c59d60a5d68fdf94f19d3ec8564f0c88fcfb6598167e53c32012385d268fd9d3ecc888c5668fd9d4f0c805cfd68fd3c3ecc86344068fd9d320fb4f16e68fd3c3218d3ecdf68fd3c3ed78675be68fcfb3219d6345a64f0fb049f9675be6
  | 6, 1, 13 => 0x7e53c3ed9d3224367e53c3223f6587268fd3c3ed9d3202264f0fb3219d8fe0468fd3c674fb2ce1667e4fb3223f6751967e59d3ed3c3200a67e4c83ed336766668fcfb4f0c8675e368fd9d4f11427e0f68fd9d4f0fb3221368fdf94f0c80e50164f0fb6763f6fa6768fd9d4f0fb22a2368fcfb6753c321e468fd3c3edf9321a06
  | 6, 1, 14 => 0x7e4c80499d3ed6c66753c7e4fb8fcc764f0fb3202864e6668fd9d4f0c81be0a68fcfb4f0a6675be68fd9d3ee234a08a67e59d3213c3ec4964f0fb0499d609be60013c3ec12675be58fdf94f0c83944066753c3ecc805e1866753c3ecc80964167e4c88fcfb6585a66753c3ecc80b26b67e59d3213c3ee4768fdf9674c83945a6
  | 6, 1, 15 => 0x8fcfb3213c675da68fd3c3ecc86742168fd3c3ed9d635be63213c3ed9d60a5767e59d320fb8fd3368fd3c320ec6758d68fdf94f0fb5848a64f0fb3219d0498368fdf94f1c3394ae68fcfb3219d169a367e59d3ecc80092e67e59d4f25d300f164f0fb8fd9d7d48a68fcfb3219d4f1fe64f0fb3223f6742768fdf94f09f6750c6
  | 6, 2, 0 => 0x8fd9d3ecc84a23168fd9d3ecc84f20c68fd3c3ec403222367e59d4f0c81c8d567e53c2299d3ee5a64f0fb3219d6026466753c3ecc88fdf268fd3c3ed9d3222468fd9d3ec5a3222367e59d3223f3ed7668fd9d3ecc888c5f68fd9d4f0723222367e59d4f0fb2ac1267e59d3ecc88fd3268fdf94f0fb2b9b164f0fb0499d321be6
  | 6, 2, 1 => 0x3223f3ed336758268fd3c3ecae70e2368fcfb322234f19164f0c88fd9d7d47268fd9d4f07235a2368fcc84f0fb7e59268fdf93219d3ec6267e59d3ed3c3204e67e59d4f0fb8fcc266753c320ea8fe2868fcfb321e27691868fd9d322234a07264f0fb6fa3f6766668fd9d4f0fb218c864f0fb8fd9d7062368fd3c3ec8a60a396
  | 6, 2, 2 => 0x8fd9d3ecc87e52a63ee3f321326758267e59d3ecc84f14e64f0fb3223f7d44064f0c88fd9d3edc768fdf93ed9d320636674c84f0fb5b97368fdf93213c5847268fd3c3edf93203d67e59d4f0fb22a4c68fd3c3ecc82b98268fcfb322234a04068fd9d3edf93214168fdf96749f4f10963ecc88fd9d7d45a68fcfb4f0c8675b26
  | 6, 2, 3 => 0x7e59d8fcfb3013366753c3ecc8001ec67e4c81699d3ee5a67e59d3223f3ec5b68fd3c3ed9d3201a67e53c320726765a68fd3c3ecc8675ac66753c3ecc88626c68fd3c3ed9d3220067e59d4f0fb018be63223f3ed766758266753c3ee238608a66753c3ee3f3221f68fd3c3ecc860a0568fdf9320fb5845a68fd3c3ecb7675be6
  | 6, 2, 4 => 0x8fd3c385d23222368fd9d320ea4f1706674c88fd3c3ed6d68fcfb3205a60a3968fd3c3ed14675be68fdf9674fb2294a67e53c3219d3ec0f64f0fb3218d8fc1266753c3ecc80a23f67e53c320403ee5a68fd3c3ee23675be68fd3c3207260a3968fd9d4f0ec322236674c87e4fb8fd7168fdf96753c3eca968fd3c3ec46320ae6
  | 6, 2, 5 => 0x8fdf94f19d320ff67e4fb3223f1012f68fd3c3ed9d0de2367e4c86753c8fd656674c84f0fb7e65667e4c8674fb8fd6b64f0c8674fb8fdf768fd9d3ecc84a02867e59d3ec122995d64f0fb322236341268fd9d320ec88d2867e59d4f23f3ecc968fdf9674fb13cd268fd3c3ed9d70dbe68fdf93ecc86751e66753c3edf9320116
  | 6, 2, 6 => 0x7e53c3ecc8675d764f0fb322238604068fd3c674fb321d468fd9d3ecc84963166753c3ec8a2181268fd3c27d9d3862368fdf9320fb4616c68fd9d4f0fb3220967e53c3ecc810e6667e59d3ecc84f15a6674fb322238605a68fd3c3ecc805da068fcfb32028461e268fd3c3ed9d320d068fdf93213c3eda266753c32223860726
  | 6, 2, 7 => 0x8fdf96753c3ecd166753c3ee3f320cc68fcfb675c347a2364f0fb3223f6358867e59d3ed32320be67e59d320fb4ba5766753c320fb7c41267e4fb6753c3215368fd3c3ecc81020168fcc8674fb4842867e4c83ed618fe6167e59d320123697868fd9d3ed6c3222367e59d3ed33320be6674fb320284ba6167e59d320fb5cd766
  | 6, 2, 8 => 0x8fd9d4f0c83ed0564f0fb322236763a64f0c8674fb73c2867e59d321333ecf166753c3ecc88621f68fd9d4f0c83b22a64f0c86363f3ee5d68fd3c3ed826fa3966753c3ecbe7e61968fd3c3ee23634b767e53c321d23865a68fd3c3ecc86361568fd3c3ec9f675be64f0fb3218d8fe6b68fcfb3211e6758268fd9d3ecc807d426
  | 6, 2, 9 => 0x8fd3c3edb7320ae68fdf9320fb5856c68fdf94f0fb1008a68fdf94f0c80bce168fd3c3ecc8085a166753c8fcfb3002868fdf9674fb1688a66753c320ec8fe1863ed3c3215a6758268fd9d4f0c83b22c68fcfb322236752c68fd9d4f0fb2ae2368fd3c3ecc87e58d68fdf96753c1c88a68fd3c675be3ee2a68fd3c3ed9d6fe236
  | 6, 2, 10 => 0x674c84f0fb5cc2867e53c3223f3ec4167e4c8674fb5b25a67e59d8fd3c3ecaa67e53c3219d3ee4268fdf94f0fb674b368fdf93ecc86752368fdf93ed61320a667e59d3225d4ccf16674c84f0fb8fdf466753c3ecc88602868fd3c320fb675a668fcfb7e4c84a18d66753c320ec88e1868fdf93ecc86754d66753c3ec120a08a6
  | 6, 2, 11 => 0x8fd3c3ec402298268fdf94f0fb0c8ae68fdf96753c3ec9468fcfb1688a6758268fd3c3ecc86760568fd9d4f02827d1467e59d320f15da5d68fd9d3ecc805d4168fd3c3ecc86098d60023f4f0fb3218d58fd3c1c88a6758268fd3c3ee23635c367e53c3ecc80319f68fdf94f0fb2ad6164f0fb8fcbe675be68fd9d4f0c87e4ee6
  | 6, 2, 12 => 0x7e59d320fb4ce5767e4c86753c8fcf868fcfb3219d4f02468fd9d4f0fb0a0a068fdf93ecc81005a66753c320120a07268fcfb3219d4f20368fd9d4f1f93b08a68fd3c322233ed8f64f23f3ecf1675be60023f3ecc84a18d58fd3c3ecc80f20568fdf94f0c81007268fd3c674fb2cdc968fcfb3218d4f1dd68fdf9674c8168726
  | 6, 2, 13 => 0x8fd3c3219d3ec2368fd3c3ec72675be68fdf93ec5a2b9c366753c3ecbe88e5464f0c88fcfb659f168fd3c88d8d3ec9f68fdf9674fb2cd2168fd3c6f99d3edd268fdf9674c81c8d368fdf94f0722b9c364f0fb320120a04064f0fb7e59d6f9b868fdf94f08a385d268fd3c3ecb36758266753c3ec8a7b26b6674fb320120a05a6
  | 6, 2, 14 => 0x6753c320283c65d68fcfb674c8479b768fdf93213c3ec3b68fd3c320401c9826674fb0493c3221268fcfb4f118675be67e53c674fb2cdcf64f0fb8fd9d3221e68fcfb6753c3221768fcc8168726758264f0fb7e4c86361867e53c320e18fdd067e4c83ed964f26168fdf93213c3ec4c67e53c3ecc8675c068fd9d3eca6576236
  | 6, 2, 15 => 0x6753c320727b26b68fd9d4f0c83aa2a68fcfb169f9675be64f0fb3218d8fd9368fd9d320ec4f12866753c3ecc8041fd68fd9d7e4c83b05a64f0fb675826f9b860013c3ed9d6f9b858fd9d369783222368fd3c1c9f9675be66753c3ec122de2368fdf92299d3ed6c68fdf9674fb134a664f0fb0499d3221568fcfb32040169826
  | 6, 3, 0 => 0x8fcc86353c3ecda64f0fb320407b26b66753c322233ee2b64f0fb321c06758266753c3ecc888c1968fd9d4f0fb3216f68fd3c3edf9675a968fdf93205a385d268fdf93219d3ed4368fd3c3ec407e5be64f0fb675c3702236674fb3205a7b26b68fd3c7e4c83b04068fd3c3ecc86363b64f0fb8fcc8675bc66753c3ecc8049f96
  | 6, 3, 1 => 0x8fd3c1c99d609be60023f4f072675be56753c3ec12320cd66753c3ee3f229ee6674fb3223f88d3a68fdf932178584da67e4fb32012461e26674c80a13c3ee5768fd3c3ecc805d8d64f0c8674fb7241268fd3c674fb321ca64f0fb674c86f9b86674fb7e4c84a01268fd3c3edbe6763960013c3ecc86361858fd3c3ec8a675be6
  | 6, 3, 2 => 0x7e59d3ecc84f17e68fcc8674fb5b16764f0fb64cc888e6667e59d3ecbe4f15b67e59d3ecc88fd3468fdf96753c19c9f67e4fb3219d4f14664f0fb320126758268fcfb1699d609be68fdf9320726756c60023f3ec5a675be58fcfb6353c3215d67e53c320f1675d064f0fb0499d70e2368fcfb32125675dc66753c7e4c88fcfa6
  | 6, 3, 3 => 0x8fcfb1699d321be67e59d3ecc88fd3168fdf96753c2ac7268fd3c3ecc86758d68fd3c1c99d321be68fdf94f19d3ecce68fdf9320403ed6c67e59d4f0fb01cca68fd9d4f1f93207568fd3c3ed9d609a967e59d3223f3ed0367e4c8674fb4841268fd3c3edf93204468fdf93ecc8461b468fd3c3ec40609be60023f4f0fb101be5
  | 6, 3, 4 => 0x8fd3c3ed9d70e1568fd3c3ed9d229a868fdf94f0fb2ac4067e59d4f0fb3001264f0fb3223f675fa68fd3c3ec40321be67e4fb674c88fd3764f0fb3219d1181264f0fb322667d59368fcc84f0fb6755e68fd3c3ecc82f18268fdf9674fb2ac5a64f0fb320121020567e53c320fb65a666674c88fcfb4cc286674fb8fd3c322216
  | 6, 3, 5 => 0x7e59d320fb4b97668fd9d4f0fb88ccd68fd3c3ee236348a67e53c320fb8fd9667e59d4f0fb2fa5068fdf94f0c8674e566753c3edf93224068fcfb3218d4f1e266753c3ee3f31a2360023f4f0fb3204458fcfb4f125675be6674c80a23f3ed7668fd9d320ec4f12568fcfb321286758d66753c048fb27e236674fb8fcc84c8286
  | 6, 3, 6 => 0x4f0fb674c86ddc064f0fb674c88fe1468fd9d320fb4957268fd3c3ec9f6761567e59d4f09f8fd1367e59d321733ecda68fcfb3213c675a368fdf9320e15b1d267e59d4f01227d1467e59d3223f3ec6a66753c048fb3220f64f0fb3218d8fe6c68fd9d3ec9f4f21266753c3223f3ee1b68fd3c3ecc824d8268fcfb675be4f11c6
  | 6, 3, 7 => 0x674fb8fdf93212768fcfb3218d4f23167e59d4f0722fa5468fd3c3ed9d6c62368fd3c3218d3ece164f0c88fcfb6598267e4fb3213c1024568fd9d4f0fb3222368fd3c320e56758266753c8fcfb7c48a68fd3c675c33962367e53c320fb64e5a68fd9d3ecc81863168fdf96748a3697867e59d3213c3ec0b68fdf93ecc80b5186
  | 6, 3, 8 => 0x8fcfb322236345a64f0fb675be8fe5467e53c3ec402fa5468fdf94f0fb211aa64f0fb6763f601be64f0fb3219d6361868fdf9674722995d63ee3f4f12e675be68fd3c322236347268fd9d7e5283ec9f68fd3c3ecea675be68fd3c320fb1020268fd9d4f0fb23e2367e59d3ec5a2fa5467e59d4f0fb320d566753c3ecc805c126
  | 6, 3, 9 => 0x674fb7e53c3215764f0fb7e4c88fd9b68fd3c3ed9d6aa2368fd9d4f08a2187266753c3ee3f3208768fcfb461e23222367e59d3223f3ed3d64f0fb3219d8fdf568fd9d4f0fb35a2368fd3c3edf96743868fcfb674c84782868fdf93ec402995d68fd9d3ed3c3201b68fdf9674fb2995068fd9d3ed283222364f0fb674c86dc126
  | 6, 3, 10 => 0x8fdf9320403697868fd3c3ec40675be6674c88fcfb7c45a68fd9d3ed213222367e59d3ecc815e4a6674fb322234f23266753c3223f7c47267e53c3ec8a64e666674fb4b8c888e6168fd3c3ec8a218406674fb4f0c85682868fdf93219d3ec4b67e59d3ee3f3205c67e53c8fcfb3019668fdf9320fb4f16168fd9d3ec8a2185a6
  | 6, 3, 11 => 0x6753c3ee3f3201864f19d3edcf3222367e4fb3219d169a468fd3c3ed9d6083868fdf94f0b3674e16674c84f0fb5b81268fdf9674fb25d5d68fd3c3ecc860a3968fd3c675be3ece464f0fb8fcc8675b668fd9d4f0c888cfd67e4c83ed73675e267e53c3219d3ee5a64f0c88fcfb7c44068fd9d4f0fb05cb767e59d4f0c8020fc6
  | 6, 3, 12 => 0x6753c7e6183ec9f64f0fb7e59d8fdb967e53c3ed96320be67e59d4f0c83ee4c64f0c88fcfb609d164f0fb3218d8fdec67e4fb3219d8fd2f68fd3c3ecc86342868fd3c3ee23635be68fd9d4f0281c88a68fd3c320ec88d8d68fdf96753c1a0d668fcc84f0fb5858266753c8fcfb3022364f0c8674fb7e65868fdf96753c201066
  | 6, 3, 13 => 0x7e4fb3205a64e6668fd3c7e59d6f8e468fd9d4f1f93207068fd3c3ecc811a3966753c3223f3edfb68fd3c3ed82229aa67e4fb3219d0491966753c3ee183222368fd3c3ed9d3203667e4c88fd9d3ed2067e53c3207264e6668fd3c3ed9d6de2368fd3c3ecc86744468fd3c3ec281008a66753c3ec1222a2368fd9d3ec281688a6
  | 6, 3, 14 => 0x8fd9d4f09f4522364f0c8675823ee586674fb3212888e1868fd3c674fb2cc2867e53c321963ecf168fd3c3ecc8674af68fdf94f0c81f1d268fd9d3ecc84a23368fd3c3ed9d3220166753c3ed733222366753c3ecc805e4068fd3c32223674f067e59d3ed3c3224868fd3c3ec17675c368fd3c3ed9d1183864f0c83ed9d60a5a6
  | 6, 3, 15 => 0x6753c048723222368fd9d320281687267e59d3ecc84c81267e59d3ecc817a6168fd9d4f0fb3217d63ecc86753c7681268fd3c3ec8a6761564f0fb6763f609b964f0fb3219d0841268fd9d3edf93205667e59d4f0fb2365467e59d320fb4cc1268fdf93ecc86751b68fdf9674c83ed4a68fd9d3ec8a4f21268fd3c674c8395b76
  | 6, 4, 0 => 0x4f0fb7e59d321b864f0fb048403222368fcfb320281005a67e4c86753c3ed6468fd9d4f0173ec9f68fd3c32028100726674fb0485a3222367e59d320123ed7667e4c84f0fb5857368fd3c675826f8e460023f4f19d6f8e457e59d4f0fb22a3f67e53c3225d658f168fd9d4f0fb7e4bb67e53c3219d3ec7b68fdf9674fb2054c6
  | 6, 4, 1 => 0x8fd9d1c93c3221264f0fb048c82b98268fdf93ec8a461e268fd3c674fb7248a68fd3c674c86f8e468fdf93ecc8145a564f0c88fcfb6758168fd9d3ed3c3209668fd9d3edf94a08a68fdf94f0fb674b567e59d4f23f3ec8966753c3ecc82181268fdf9320e14f16667e53c3ed9d3203368fd9d4f1f91c8d468fcfb4f0c8675b36
  | 6, 4, 2 => 0x8fcfb1699d3221568fd9d4f0722de2367e53c320fb3d59367e59d3ec8a4ba6168fd3c3ec8a6758268fdf9675782acda68fcfb1013c3221268fcfb4f0c85458266753c3ec123221f66753c3c4c888e5d68fd3c1c99d3221567e59d4f23f3ec8b68fd9d3ec5a3221268fd9d4f0fb228cd64f0fb675be8fe6464f0fb674c8700286
  | 6, 4, 3 => 0x8fcfb3218d4f05a66753c3ee3f321fc68fdf93219d3997867e4fb3223f1014764f0fb3219d7b26464f0fb67582321b868fd9d3edf93205f68fd3c674fb379be67e59d4f0c81ca3f68fd3c3ec403221568fd3c3ecc82b98d68fdf9674fb4848a68fd9d3ec5a2de2367e4fb674c8479c064f0fb8fc12675be68fcc8674fb7e52d6
  | 6, 4, 4 => 0x8fd3c3ec8a1020568fd9d7e4c84a07267e53c674fb73c8a67e59d321763ee5d68fd3c3edc32ba1566753c3ecc80482868fd3c3ecc80dd8266753c322233b01267e53c3ecc81023f68fd3c3ed9d0ca2367e53c3223f3ed9e68fcc8674fb4f16768fd9d3ecc84f17c67e59d3ecc816a3f68fd3c3ec402de2367e59d3223f3ec596
  | 6, 4, 5 => 0x8fd9d4f072320cd66753c3ecc888e5768fcc8674fb7245a68fd3c3ecc8675ad68fcfb7e4c84a04068fcc8674fb7e56967e4fb674c84781268fd3c3219d3edff68fdf932072461e268fdf9674fb320d368fdf94f0fb2b9c368fd3c3219d7247268fcfb4f0c87e59168fd3c3ed9d1188a68fd3c320fb609ce68fd9d4f0c8078fe6
  | 6, 4, 6 => 0x8fcfb3205a6758268fd3c3ec40320cd68fcfb6753c5522366753c3edf98608a68fcfb1699d70e2367e59d320724ba6168fd3c320726758268fd3c3ed9d2288368fd9d3ec5a320cd67e4c86753c3ee5b68fd3c675be3edd668fd3c320fb7244068fd9d4f0fb21a2368fd3c1c99d70e2368fd3c3ecc888da067e4c88fcfb4cd966
  | 6, 4, 7 => 0x8fd9d4f08a3ee0f64f19d6fa3f3ee5d68fd3c3ecc8609bf67e59d3ecc84ba5168fdf9320fb4844068fd9d4f2233b0b768fcc84f0fb5856e67e59d4f0fb5cc8a64f0fb675be8fe6b67e4fb320404ba6168fd3c3ecc86084068fd9d320fb3b12868fd9d3ed3c320a76674fb320124963168fd3c3ec4070e2368fdf93219d484726
  | 6, 4, 8 => 0x8fcfb3205a1020567e4c8674fb73c5a66753c3ecc87b26b68fd3c3219d1187267e4c88fd9d3ed7768fcc8675823ed6968fd3c3ecc86758568fd3c320721020564f0c8674fb969f068fd3c3ecae609c367e53c3219d73c7268fd3c3edf9675be68fd9d3ed3c2294b68fcc84f0fb675c566753c3223f3ec2a68fd9d4f0c87e4ec6
  | 6, 4, 9 => 0x674fb8fd323222368fd3c3ecc81004667e4fb3223f6753f67e53c3219d3d65d67e4fb8fd9d3211d6674fb4f0c88fe1167e59d8fcfb3005a67e53c320fb73c4068fd9d4f07227e2367e53c8fd9d3ecb263ecc86363f4f26168fcfb3219d1185a67e53c3ecc88fd9767e59d4f23f3007268fdf94f0c8385d266763f3ed33322236
  | 6, 4, 10 => 0x8fcc84f0fb675e96674fb7e4c88605a68fdf9320fb3991867e53c3ec121008a67e53c3219d3ec0466763f3ed763222366753c7e4c88607268fd3c100fb27e2367e59d3ec121688a67e53c3219d3ec3068fcc86353c3ed7867e53c8fcfb3004064f0fb7e4c86341267e59d4f0121c88a68fd9d168fb27e2368fd9d7e4c83b1286
  | 6, 4, 11 => 0x8fdf93219d3ed6c68fd3c674c83942868fd3c3ec9f2b98268fd3c3ed9d6dc8a67e59d320fb5cc5a68fd3c3ed9d609be60023f4f0fb675be58fd9d4f0fb2022368fd3c320ec6758264f0fb7e4c88604067e59d3213c5cc7268fd3c321d2724e168fd3c88cec675c368fd9d4f0fb05c8a68fdf93ed9d3205368fdf9320fb461c66
  | 6, 4, 12 => 0x23f674c83b12856753c320fb3b21868fdf94f04027d1468fd3c100fb3220f68fdf9321d2484e166753c3ec9f8fe1f68fd3c3ecc888c3d67e59d3213c3ec0568fd9d3ecc888d4168fdf96745a27d1468fd9d168fb3220f68fd3c320e1609d267e53c674fb2cc1264f0c88fcfb6582867e4c84f0fb5cc4068fd9d4f0723220f6
  | 6, 4, 13 => 0x8fd3c3ed9d119be68fcfb674c87e52c68fdf94f0c8674e868fdf9674fb4f0ab64f0fb674c87e63a68fd3c3ed9d321be67e53c3ecc80fa4668fd9d3ecc816a0764f0fb320126760568fcfb6353c320a668fdf9674c83951e60013c3ecc86341257e59d3213c3ec7e67e59d4f08a3c65d68fd9d322233ed2a64f0fb3223f675836
  | 6, 4, 14 => 0x8fd9d3ecc805c5a67e4fb320121005a68fdf94f0e5674ae67e53c3223f3ec3f68fdf94f19d3207867e4fb3212e6766a68fd9d4f0c805c7267e53c320121007268fdf93219d3ec6b68fd9d4f2233b09f67e53c3ecc88fdb067e53c321d273ce167e4c83ed766759367e53c3ecbe675c168fcc84f0fb609c667e59d32012168726
  | 6, 4, 15 => 0x8fd3c3edf9635c368fd9d3213c3ec2068fcfb6751e3222368fd3c3ecc86dc4067e59d2293c3ee5766753c3ecc888c1167e53c3ecc80059367e4fb3219d16a4968fdf93ecc84f1ab68fcfb674c86dc5a68fd3c3ecc805c4068fd3c674c86dc7266753c7e4c83b21868fd9d4f0fb5b88a68fcc83ed6c6758266753c3ecc88fdee6
  | 6, 5, 0 => 0x7e59d320fb5ce6167e59d3205a3c65d68fd9d4f09f7e50f67e59d320f14f17568fd3c3ecab6758268fd9d4f0c83b20f68fd9d321283ecea64f0fb3218d8fe6668fdf94f19d3206e68fdf94f19d4289f6
  | 7, 0, 0 => 0x7e59d3ee3f3213c4c9d9d4f0c88fcfb7e5f177e53c3219d3ee3f381e3f7e53c3ec9f674ae77e59d3ec124f0c8299d9d4f0c88fcfb975f177e59d3223f3ed3c4cddf94f0fb3223f1024678fd9d4f0fb7e4c8075e3f6753c3edf92288678fdf93213c3ed9d7ade3f6753c320fb7e60a78fd3c3ecc81019d609d9d4f0fb8fcc82fa1f76753c321f93ee3f89de3f4f0fb7e4c888d8d7
  | 7, 0, 1 => 0x8fdf94f0c8674721b1e3f7e59d3ecc81684f78fd9d3ecc8169f98c5e3f7e4c81699d3ece178fd9d320727e53c8c5c008fdf9674fb2995d60023f4f0fb32223635a3f674fb4f05a3222377e59d3223f3ed3c5d9e3f7e53c32072674e177e59d320fb9753c985e3f4f0fb674ae3222376753c3edf93223f2d9d9d4f0fb0a23f320be7001f96753c3ecbe951a3f7e53c320e1675d27
  | 7, 0, 2 => 0x19d4f0c88fcfb7c58008fdf9674c83697866753c3ec8a8fdf97b1e3f7e59d3eca63215d78fd9d4f0fb7e428229df96753c3ecc88fe4d76753c321f93ee3f3a5d9d4f0c80a23f3ecf177e59d4f0fb2f8c8951c008fd9d4f0fb2288668fdf93213c3ed9d719e3f3ecc8101f94f23177e59d3ecc82f93c4b9e3f7e4c86753c3ece678fdf96753c3ecc819de3f7e53c320403ece17
  | 7, 0, 3 => 0x8fd9d3213c3edf98d5d9d4f0fb049f9320b777e59d3ed3c3223f295d3c3ecc87e59d8fe6477e4fb3219d4f23f97dd3c3ecc88fd9d7e63877e59d3ecc88fc5a929e3f7e59d4f0fb2288078fd9d4f0fb3208a219e3f6753c320283ec7277e59d320fb3c53c4b9e3f4f0c80a19d3edd278fdf94f0c83ed9d69de3f7e4c83ed78675e277e53c3ecc80499d999df94f0fb674c88fdc07
  | 7, 0, 4 => 0x674fb3205a8fdf97b1d9d4f0fb049f93222378fd9d3ecc87e428169c007e53c3ecc864e6667e59d4f0c83ee3f1c5e3f7e4fb674c84f11e76753c320728fdf97b1e3f6753c321f90a0727674fb322238fd3c985c008fd9d4f0fb0a08a68fd3c3219d3edf9379df94f0fb674c870dc078fdf9674c84f0721a5df96753c3ecc804a3f78fcfb320286753c461e3f674fb4f0c87e5567
  | 7, 0, 5 => 0x8fd3c3ecc80a19d8e5e3f6753c3ec283208a78fdf93ecc84f040521df96753c8fcfb3211274f0fb3219d8fd82991df94f0fb8fcc86759574f0fb320408fdf97b1df96753c8fcc83ed1378fd3c3ecc87e428101d9d4f0fb3223f0a02577e53c3ecc88fc400f9e3f3ecc87e53c675de77e59d4f0123ecc8451e3f6753c3ecc87e60b77e53c3ecc88fd9d67de3f6753c3ed78322237
  | 7, 0, 6 => 0x6753c3ecc88fdf99ade3f7e4c84f0fb5e16178fdf9674fb27d3c299e3f7e59d3ed3c2294c70023f6753c320281c9a3f674fb321f94f06178fd9d3ed3c321f9849e3f7e4c8674fb3856c78fd9d4f0c87e4721bde3f4f0c8675823ecde78fd9d3ecc84f1f9821d3c3ecc88fc126758278fdf96753c3ec8a419e3f674fb321254f23177e53c3ec12674c870ddf94f0c83ee5d676667
  | 7, 0, 7 => 0x8fd3c3ecc888d9d635e3f7e4fb4f0c8675e877e59d4f0123ecc827de3f7e53c674fb748b378fdf9674fb4f05a229e3f6753c7e4c83ed1078fdf94f0fb2299d2b9e3f7e53c3ecc8100cf77e59d4f0c88fcfb975c008fd3c3ecc80a04068fd9d4f0fb2ddf988de3f674fb4f0a63222377e4fb3219d64d3c985c006753c3ec123222360023f674fb32028169a3f4f0fb674c87e6157
  | 7, 0, 8 => 0x8fd3c3ed9d70df988de3f674fb320284f12570023f6753c3ecb788d9f9674fb8fcc89513278fd9d4f0fb7e4c8335e3f7e59d3ecc84f08170023f4f0fb674c885593c3ecc8675828fe6b76753c3ecc87e63f905e3f4f0c8674fb7e5c970023f674fb4f0c8849a3f7e4fb3219d169a576753c320127e4fb8a9df94f0fb674c88fe5276753c3ee3f7e4c8319d3c3ecc88fdf96759a7
  | 7, 0, 9 => 0x4f0fb3223f676667d5d9d4f0fb321f90481078fdf93ecc81013c169c008fd9d3edf93212868fdf94f19d321c3395e3f6753c3ecb73222378fdf94f0fb100c82b9e3f7e4fb1699d320ae77e59d4f0fb048c82f9e3f7e59d3213c1687278fdf94f072674c82b9e3f4f0fb321f96758270023f7e59d4f0fb32193c3ecc888e3f6766677e59d4f0fb3201201dd3c3219d60a3f3ee5d7
  | 7, 0, 10 => 0x1f9674fb3212e9858008fd3c3ecc86758268fdf96753c27cfb451df96753c320123ecf177e53c3ecc88fd9d031e3f6753c3ec9f7e62370023f4f0fb675c388da3f6753c3edf93208f77e59d3ec8a8fd3c985c008fd9d4f0fb320cd68fdf94f0fb3219d6c5e3f4f0fb321f96744677e59d4f23f3ee5d301c008fdf93ecc8461e268fd3c3ecc87e440815c008fd3c3219d3edc96
  | 7, 0, 11 => 0x1f94f0c8674fb73d99d4f0fb0a23f3225478fd3c3ed9d70cc888ddf96753c320123ec727674fb320288fd3c4b9d9d4f0c83ecea8fdec78fd9d4f0c80a0fb3a9e3f7e53c3ecc8675aa77e59d3213c3ee3f365df94f0c80499d3edd278fdf96753c3ecc8359d9d4f0fb8fcc87e5ef78fd9d4f0fb450c888dc008fdf93219d3ed2167e53c3ecc864d9d999e3f7e59d2293c3ed787
  | 7, 0, 12 => 0x7e53c3219d3ee3f969df9674c81ca3f4f2617001f96753c3ec12229a3f4f0fb674c87e63b70023f6753c3ec9f88d9f94f0fb3223f6759377e4fb320126753c461df96753c320be3ee5d7001f96753c8fcfb3019f9674fb3223f4f14078fdf9674c84f072525e3f4f0fb3219d6084670023f4f0fb3219d119a3f6753c3ecc87e60f70023f4f0fb32040815a3f7e53c3219d3ec7c7
  | 7, 0, 13 => 0x8fd9d4f0fb27cc888dc007e59d3213c3ed7367e59d3ed3c3223f945df96753c320f13ee5d77e59d4f23f3ecc8301e3f7e59d3205a3ed7874f0fb3223f7e59d8ddd9d4f0c87e4fb8fe5c77e4fb320408fd3c985e3f4f0fb320286744078fdf9674c81c93c5e1c006753c3edf93221868fdf9674c84f0fb369e3f7e4c83ecda6751877e59d3ecc816a3f985e3f7e59d3ec8a4f0a67
  | 7, 0, 14 => 0x6753c3ecc88fe23861e3f6753c322233ee2c74f0fb321828fd9d64de3f7e59d3ed3c3215d78fdf96753c3ecc8421e3f4f0fb674c87e5b778fd9d4f0c888cfb8a9e3f674fb3213c0a14270023f7e59d4f09f45193c3ecc8049f96763970023f6753c3ecc883d9f96753c3ec123208a78fd3c321f93ed9d639e3f6753c3edf93201778fdf9320404f0fb5e1e3f7e59d3213c3ed047
  | 7, 0, 15 => 0x8fdf93ec404f0c8299c008fd9d4f0fb320176001f94f0fb320121019f94f0fb674c88fe6878fd9d4f0fb32028075df96753c3ec9f8fcbe78fdf9674fb168c8299e3f7e59d4f09f321147001f9674fb32012169a3f7e59d1c93c320a678fdf9674c83ec5a141df94f0fb22a3f676667001f96753c320121c9a3f3213c3ecda6758278fd9d3ecc888d3c8cde3f674fb321f94f01f7
  | 7, 1, 0 => 0x6753c8fcfb3c4c888de3f4f0c87e59d3edcb7001f96753c320f19759f9674c83ed788fe6178fdf93ecc86753c789e3f7e4fb32118675e278fd9d3edf94f0c8561e3f674c84f0fb7e56e78fcfb4f0c85759d609df94f0c83ece18fd9376753c321f93ee3f9b5c008fd3c3ed9d321b768fd3c3ecc8675f90f1e3f6753c3ec8a7e4b778fdf93ecc84f19d145d9d4f0fb8fcbe322237
  | 7, 1, 1 => 0x8fd9d3213c3edf9895e3f7e53c3ec8a675c377e59d3ecc88fd3c025df94f0fb320408fe6678fd3c674fb748c888ddf94f0fb3219d8fe4677e4fb3219d4f23f9a9d9d4f0fb7e4c88fe6c78fdf9674fb4f0c825de3f7e4fb4f0c8674a377e4fb3205a8fd9d999d9d3ecc8049f94f12578fdf96753c228fb451df96753c320fb048fc77e53c320728fd9d999e3f6753c3ec8a7e6237
  | 7, 1, 2 => 0x8fdf94f0fb674c80c9c007e59d3213c3ee5768fcfb6753c460c888de3f4f0c87e59d3ecef78fd3c3219d608fb72de3f4f0fb101f9320b77674fb3223f4f1f98c1df9674c88fcfb9753378fcfb321826753c789e3f4f0fb3219d1020578fd9d3ec5a7e4c82dde3f674c84f0fb7e4d870023f674c84f0fb5b9a3f6753c1c9f9320b777e53c3ecc82f99d64de3f6753c3ec72322237
  | 7, 1, 3 => 0x8fdf94f0c83ed9d1b1e3f6753c1c9f93222378fdf96753c3ed782add9d4f0fb3223f0482878fdf9674fb4f0c813de3f674fb321f94f23177e59d4f0c88fc7292ddf94f0c83ecf16759378fdf9674c8298fb5e1e3f674fb321f91685577e59d4f0fb8fcc8019c008fd9d4f0fb22a2368fcfb3219d4f1f9769e3f7e53c3219d3ece177e59d3ecc88fc5a15de3f4f0fb321f9674217
  | 7, 1, 4 => 0x8fdf96753c320721a1df9674fb320124f12e78fd9d4f0fb228c888de3f6753c3ecc87e48676753c320127e4fb3a9e3f7e53c1c99d321c378fdf94f0403ecc8451e3f4f0fb101f93222378fdf96753c228fb27de3f3ecc86753c7e62d78fd3c3ed9d321f92b1e3f7e59d168fb3211478fd9d3ecc888d3c4a1e3f7e4c84f0fb674d778fd9d3ec5a7e4c888de3f7e59d4f072321147
  | 7, 1, 5 => 0x8fd3c320fb3859d609e3f7e53c3219d3ec2f77e59d3ecc84f23f929e3f6753c321f93ec1e78fd3c3ecc82b9f9609df9674c83ecda8fd2e70023f4f0fb3219d085a3f7e53c320fb1010178fdf94f0fb100c870dc007e59d3223f3ed3368fd9d4f0c87e4fb055e3f7e4fb6753c3215477e59d4f0fb048c8951e3f7e4fb1699d321c378fd3c3ecc888d9d8e5e3f6753c229f93ee2a7
  | 7, 1, 6 => 0x7e59d4f0fb22a3f2f9d9d4f0fb321ec8fe6b77e53c3ecc80499d101d9d4f0fb320288fe6b70023f4f0fb100c888da3f4f0fb67582320ac78fd3c3ecc87e59d04dc008fd9d3ec5a322236001f9674c88fcfb5d999d4f0fb8fcc87e61f70023f6753c1c8c888d9f94f0c88fd9d3ecf57001f9674fb8fcc84c9a3f3ecc8675824f23170023f3ecc86753c769a3f6753c322233ecec7
  | 7, 1, 7 => 0x23f4f0fb320ae609a3f7e53c100fb3209f78fd9d4f0c81c9f98a9e3f3ecc86753c7e63e78fd9d4f1f93ecc843dd9d4f0fb3223f7e5ec78fd9d4f0fb320287e5e3f4f0fb321f9675a177e53c3ecc86763f0f9e3f6753c7e4c888cec78fdf94f0fb3219d429e3f7e59d168fb3209f76753c320288fcfb975c008fd9d4f0fb3208668fdf96753c1c8c827de3f7e59d320fb4f0697
  | 7, 1, 8 => 0x8fdf96753c3ec72229e3f674fb321257e63178fd9d3edf93213c565e3f6753c3ecc80a0cd78fd9d4f0c83edf91bde3f7e53c2299d3edd276753c3ecc88fc28905e3f674fb4f1253222378fdf96753c320fb201c006753c3ee3f3221f67e59d4f08a8fcfb3c5e3f4f0c8101f93ee2a77e59d3213c3ecda95dd9d4f0fb8fdf93221978fd9d3205a7e4fb8a9e3f7e4fb3219d4f1487
  | 7, 1, 9 => 0x7e59d4f0c88fcfb021c008fdf93ed9d3211e68fdf93ec8a6753c461d9d4f0fb3223f7e5fd78fdf93ecc84f0400e9e3f7e53c3ed9d2288477e53c3ec408fcc82f9df94f0c88fd9d3edd078fdf94f0fb674c833ddf93ecc88fd2e675e277e59d3ec5a8fcc82f9d3c3ecc8675828fdec78fd3c3ecc80a19d609c008fd9d4f0fb3202867e59d4f0728fcc82f9c008fd9d4f0c888cec6
  | 7, 1, 10 => 0x8fd3c3ec8a7e59d8e5e3f6753c3ecea3222377e53c3219d3ee3f9a5e3f7e4c81699d3edd278fd9d4f0c87e4fb1dde3f7e53c32072675d277e59d3223f4f0fb3d1e3f7e59d4f0c83ed0670023f674fb321258c59f94f0c81023f3ecf17001f9674fb4f0c8569a3f7e4fb3213c675a577e59d3205a8fcfb3c5e3f3ecc86753c7e51578fd9d4f0fb321f9439df96753c320728fcf17
  | 7, 1, 11 => 0x23f4f0fb7e4c86358008fdf96753c1c88a68fdf9674fb3205a4f1e3f7e4fb3205a6751877e59d3ee3f4f0c8305e3f3ecc8675824f11578fdf94f0fb674c82b9e3f7e4c81c99d4f11878fdf94f0c8100fb1c9d9d4f0fb88e3f3225478fd3c3ed9d320ae855df96753c3223f3ec7478fdf9674c8168fb1c9e3f7e53c320403edd27674fb8fd3c4b8c888de3f7e59d3ecc84f14c7
  | 7, 1, 12 => 0x8fd3c320727e59d8e5e3f3ecc86753c789da78fdf96753c1c8c8229df96753c3ecc88fe5e77e59d4f0fb2fa3f951e3f674c80a13c3ecda78fd9d4f0fb321f9275e3f4f0fb674403222376753c3ecc82f9f97b1c008fdf94f0fb1008a67e59d3ee3f3213c571e3f3ecc87e59d4f1dc74f0fb320288fd9d64de3f7e4fb320404f11870023f7e59d3ec5a229a3f4f0fb3219d7e6057
  | 7, 1, 13 => 0x23f4f0fb3219d815a3f7e59d3213c3ec7f77e59d4f0fb8fcc8235c000023f4f0fb3218d58fcfb3213c1699d609e3f4f0fb320407e63977e4fb3223f4f19d661e3f7e53c3ec403208a78fd3c3ecc82b99d609df94f0fb3223f6740177e59d4f0fb8fc8a221e3f3ecc8169f96763970023f7e53c674fb2cd9f94f0fb3219d0499f77e53c3ed9d3223f2b5e3f7e59d3ec5a3208a7
  | 7, 1, 14 => 0x8fdf9674c84f0fb11dd9d4f0fb320127e66b77e59d3ecc88fd3c179c008fdf93ecc81005a68fdf9674c83ed3c525e3f4f0c8674fb7e63d70023f7e53c320401c9a3f674fb3213c0a01f78fdf94f19d3ecc82cde3f7e53c3ecc8675d870023f7e59d3205a1c999d4f0c88fdf93ee2878fd9d3ec8a7e53c495e3f3ecc8675824f1dc78fd9d3ec284f0c8575e3f6753c320ea3ee2a7
  | 7, 1, 15 => 0x8fd9d320727e53c495e3f3ecc80a19d4f1e278fd9d321f93ed3c5c9df94f0fb8fcc8675c277e59d4f0fb8fcc8329e3f6753c321f93ecfe78fd9d321f94f0fb3b5c007e53c3ed9d321c068fdf9674c84f0fb5e1df9674fb4f0c85755a78fd9d4f0c83a9f98a9df96753c320123ee5d77e59d3ecc88fd3c985df93ecc8675188fe6178fd9d4f0c827df93a9df9674fb8fd3c3215b7
  | 7, 2, 0 => 0x7e59d4f0fb3223f941d3c3ecc8049f9675827001f96753c3ecc80499f96753c3ec8a8fe5470023f6753c320ea8a9a3f7e59d3213c3ec5077e59d3ec8a8fd3c4b9e3f6753c229f93ecea73ecc8675828fd3c985e3f3ecc8101f94f12577e53c3ecc864e3f999e3f7e4c8674fb4f16c78fd9d3ecc8169f9495e3f674fb4f0c829a1278fd9d321f94f0fb5c1e3f7e53c320fb100397
  | 7, 2, 1 => 0x7e53c3ecc867412031e3f7e59d4f0fb3209a78fd9d3ecc80a13c8c5d9d3ecc88fdf94f13978fdf9674fb3205a349e3f4f0c80a19d3ece178fdf94f0fb67440229e3f4f0fb3219d0a02176753c3ee3f048c888ddf9674c84f0fb8fe6378fdf94f19d320fb395e3f4f0fb7e4c86758d77e53c3ecc88fd9d10de3f7e59d3ed3c320a678fdf93ecc82999d461e3f3213c3ed78675827
  | 7, 2, 2 => 0x7e59d3213c3ed785cdc008fd3c3ecc86758d67e53c3ec408fcc8951df93ecc81023f4f12e77e53c3223f3ee5d659e3f4f0c8101f93ecea78fdf94f0fb320400dddf9674fb16a3f3225477e53c3ecc88fd9d999df9674fb3205a8fd2e77e59d4f0728fcc8951e3f674c8169f93ecea78fcfb4f0c82999d609df9674c81ca3f4f12e78fd9d4f0c81c9f93a9c004f0fb32012675826
  | 7, 2, 3 => 0x674fb321f94f23f9b9c008fdf94f19d320e566753c322238fcfb975df96753c320fb8fe4b74f0fb321828fd9d999df9674c80493c3ecda78fd9d3ecc84f1f9155d9d4f0fb322238fe6b78fdf93ecc867440169df9674fb3213c8fc5778fdf94f0c8674401c9df94f0fb320126759377e59d3ecc84f012501d9d4f0fb3223f7e40078fd9d4f0c83ec28079e3f6753c3edf9320b77
  | 7, 2, 4 => 0x7e59d3ec124f0c8575e3f674fb7e4c888d2878fdf96753c3ecc81a1e3f7e53c3219d3ed0178fdf9674fb3213c5fde3f7e53c3ed9d321c37674fb3223f7e53c8bde3f4f0fb320b76758278fd9d3ecc8299f9495d9d4f0fb320288fdec78fd3c3ecc867428685d9d4f0c88fcfb7e62978fdf96753c3ecc8451c007e53c3223f3ed9668fd9d4f0fb7e4c888de3f7e59d3eca64f15d7
  | 7, 2, 5 => 0x8fd3c3ed82674c870ddf94f0c8674fb8fdcf77e4fb3223f6753c4d5e3f7e53c674c83ed0d78fd3c3ecc84519d609e3f4f0fb675823222370023f6753c3ecc888da3f674fb7e53c320ba78fd9d320fb3a93c495e3f7e4c86753c3ed6677e59d4f0fb3223f279df96753c3ee3f22a4d78fdf9674c83693c5e1e3f6753c321f91ca0a74f0fb3223f675f97d5df9674fb3212e8fe617
  | 7, 2, 6 => 0x7e59d3ecc829a3f4b9d9d3ecc87e53c8fe6070023f7e4c84f0fb58599d4f0fb7e4c88fe1878fd9d4f0fb321f98b1df93ecc80499d4f1e278fd3c3edf9674c82f1e3f6753c321f93ee2a78fd9d3213c3ed785b9df96753c3ee3f0488a70013c3ecc88fd9d7d5a3f4f0fb321827e63977e59d3ecc88fd3c009c008fd9d3ecc888d2868fdf96753c3ecc827de3f7e59d4f0c83ecdd7
  | 7, 2, 7 => 0x6753c3223f7e4fb3e5e3f7e4fb3219d4f03a70023f4f0fb321828e59f96753c3ee3f320be78fd3c3ecc827d9d609df9674fb3213c048097001f94f0c8674fb96999d4f0fb7e4c888e1878fdf93ed3c3219d6d1df96753c3ee3f3200778fdf94f0c86747269de3f6753c3edf922a0b77e59d3213c3ee3f5cddf93ecc86753c8fddf78fd9d3ed3c321f98cdd9d3ecc87e53c8fe2e7
  | 7, 2, 8 => 0x7e59d4f0c88fc721c5d9d3ecc8049f94f23177e53c3ecc88fc12101df94f0c80499d3ece178fd3c3ecc888d9d8edd9d4f0fb22a3f7e66b77e59d3ecc88fc12169d3c3ee3f675933222378fd9d3ecc80a13c169e3f7e4fb674c84f15577e59d3ed3c3223f989df96753c3223f0487276753c3ecc88fdf9041e3f4f0fb0a19d320ae78fdf94f0fb674c824de3f4f0c8675823ee2a7
  | 7, 2, 9 => 0x8fd9d3ecc87e45a821e3f674fb4f15d3222377e59d4f0c83c63f975e3f7e59d3ecc84f09b74f0fb321f96763f9bde3f7e59d4f0c81c8fb78fd9d4f0fb3222305ddf94f0fb8fd9d320c378fdf94f0c8674fb749d3c3ee3f320be6758277e53c3223f3ed9d659e3f7e53c674fb3210c70019d4f0fb32223861a3f6753c3ecda3222377e59d4f08a8fcfb975df96753c3223f3ecf17
  | 7, 2, 10 => 0x7e59d3223f4f0fb5d5d3c3ecc81023f7e66b77e59d4f0c81ca3f975d9d3ecc816a3f7e66b78fd3c3ec8a7e59d609c008fdf96753c3ec8a68fd3c3ed9d321c36dde3f4f0c8674fb749c978fdf93ecc86753c0b5d9d4f0c81ca3f7e66b74f0c88fcfb3c59d609e3f6753c3ecc827e0f78fdf93ecc86753c461e3f7e53c3ecc86748478fdf9674fb4f08a205e3f6753c7e4fb320b97
  | 7, 2, 11 => 0x6753c3ecc8049f97b1df9674c84f0fb8fe5776753c3ecc8049f90a1e3f7e4fb321184f1e278fd9d321f93ed3c4a5e3f4f0c83ec726758278fcfb321f94f19d641d9d4f0fb321f98fc2578fdf93219d3edd2485e3f7e59d4f0c83ed097674fb320288fd3c985df94f0c81023f3ee5d78fd9d3edf93213c4a1e3f4f0c86099d3edd277e59d3205a8fcfb975e3f7e59d3ed3c3204d7
  | 7, 2, 12 => 0x8fd3c320727e59d609c008fdf96753c3207267e53c3223f3ed9d745e3f7e4c8674fb4f12170023f4f0fb2299d609a3f6753c7e4c83ecec78fdf93213c3ed9d585df94f0c8674fb749cf77e59d3ecc84b93c985e3f3ecc84f1186758278fcfb6753c788c888de3f6753c320fb0a0fe77e4fb3223f4f19d785e3f4f0fb321f96763978fdf96753c3ec8a321e3f674c80a13c3ed787
  | 7, 2, 13 => 0x23f7e53c3ecae70da3f7e4c83ece14f11878fd9d3ed3c321f9291e3f4f0fb321826763978fd9d3ec284f0c8299e3f4f0fb3208a6758270019d4f0fb320120a1a3f4f0fb320407e58270023f7e53c3ecc8101a3f7e53c3ed9d229aa77e4fb3223f6753c781d9d4f0fb3223f88e6c78fcfb3205a7e59d609c008fdf9674fb3205a66753c3ecc88fdf90b1e3f7e53c320e13edd27
  | 7, 2, 14 => 0x8fd9d3ecc87e53c495e3f7e59d4f0c81c8d677e59d4f0c88fcfb3f1c008fcfb3205a6758267e53c3ee3f674c8705e3f7e53c3219d3ec3978fdf96748a4f0fb369e3f674fb322234f23177e59d4f23f320fb3cdc008fd3c320726758268fd3c674fb384c888ddf96753c3ecc88fc8877e59d4f0c83ec12021d9d4f0fb321ec7e66b77e53c3ec8a8fd9d64dd9d4f0fb321f9049fd7
  | 7, 2, 15 => 0x7e4fb3205a8fd9d64ddf94f0fb0499d320ae77e53c320728fd9d64ddf93ecc86753c8fd1770023f7e53c320e17498006753c3ecc87b26b6674fb321f94f23f491e3f7e59d3ec8a4f15d78fd3c3edf9675826f9c008fd3c3edf9675be68fdf94f0fb3219d271d3c3ecc80a23f6766670023f6753c7e4c83b199d3ecc88fd3c7e5f378fdf94f0fb2b8c870dc008fd3c3ecc8101826
  | 7, 3, 0 => 0x8fd3c3ed9d6f963f7e59d3ecc84f10774f0fb321f96763f8d9e3f7e4fb3219d4f06678fdf9320404f0fb369e3f7e59d3ed3c320d278fdf9674c8168fb369e3f3ecc84f1256758277e53c3219d3ece1969e3f4f0fb7e59d321be78fdf9674c81c93c369e3f7e4fb4f0c86755177e53c3ecc81023f64de3f6753c3ec28320b777e4fb3213c4b99d999df9674fb320124f05a7
  | 7, 3, 1 => 0x8fd3c3219d3edf9899e3f4f0c87e4fb675ce78fdf93ec8a6753c789df96753c3ee3f3225478fd9d3ecc87e53c051e3f7e59d1c93c3215d74f0fb321f96763f601df9674fb3223f4f12e78fd9d4f0283ecc8451e3f6753c321f93ecea78fdf94f0fb674c80ddd9d4f0fb8fdec3222378fd9d4f0fb0a0c888dc008fdf93219d3ed6c68fdf9674c83ec5a411c008fd3c3ed9d609be6
  | 7, 3, 2 => 0x8fd3c320fb3a99d609e3f3ecc87e59d4f12b78fdf94f0fb32040675d9d4f0fb7e4c88fe5378fdf93ed9d321c3479df96753c3223f3ec0370023f7e59d4f0fb2ada3f4f0fb67582321be70023f4f0fb674c86f9a3f7e4fb1013c3215d78fd3c3ec28674c870ddf96753c3ecc88fd1178fdf94f0c827d9d385e3f7e59d3ecc84f15077e59d3ed3c3223f569e3f7e59d3ec5a3215d7
  | 7, 3, 3 => 0x8fdf93ecc81699d789e3f7e53c2299d3ece178fd9d4f0283ecc827de3f674fb321f94f14278fdf9320726753c789e3f7e53c3ecae675c378fd3c3ecc87e4400f1df9674c80493c3ed7878fdf96753c3ecc82add3c3ed9d60a3f3225478fdf93ed9d4f0c82d1e3f4f0fb7e4c8675bf74f0fb3219d8fd82601e3f7e4fb3219d1685173ecc88fd3c4b99d609df9674fb320124f2617
  | 7, 3, 4 => 0x8fd9d4f0c80a0fb8a9df9674c88fcfb3c57678fdf93ecc81013c789e3f7e59d320da3ed7878fd9d3ec8a7e53c8c5df96753c3ecc8048ca7
  | 8, 0, 0 => 0x8fdf94f0fb674c82b9c008fd9d4f0fb3202866753c3ecc88fdf97b1e3f6753c3ecc87e42878fd9d3ecc87e53c8c5e3f7e53c3219d3ece178fdf93ecc86753c789e3f7e59d3ed3c3215d78fdf9674c84f0fb369df94f0fb3223f6759370023f4f0fb3219d609a3f4f0fb321f96758270023f7e59d4f0fb3219f96753c3223f3ee5d76753c3ecc88fdf99addf96753c3ecc88fc127
  | 8, 0, 1 => 0x8fdf94f0c8674fb749df96753c3223f3ecf177e59d4f0fb8fcc82f9e3f6753c321f93ee2a78fdf96753c3ecc827dc008fd9d4f0fb3222368fdf94f0fb674c870de3f7e59d4f0fb3211478fd9d4f0fb7e4c888de3f6753c3edf9320b777e53c3ecc88fd9d999e3f7e59d3ed3c320a67001f96753c3ecc8049a3f7e59d3213c3ed7877e59d3ecc88fd3c985e3f7e59d3ecc84f05a7
  | 8, 0, 2 => 0x23f7e53c3ecc86744077e59d4f0fb8fcc8951df9674fb3223f4f12e78fd9d4f0c87e4fb3a9e3f674fb321f94f12570023f7e53c3ecc81018008fdf9674fb3205a60023f7e59d4f0c81c9a3f4f0fb321f96763978fdf96753c3ecc8229c008fdf96753c3ec8a68fdf93ecc86753c461e3f7e59d4f0c83ec727
  | 9, 0, 0 => 0x8fdf96753c3ecc86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  if i < 624 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_576 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 48 576 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 624 → wireDOK i = true := (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 (range_split wireD_ok_all_192 wireD_ok_all_256))) (range_split (range_split wireD_ok_all_320 wireD_ok_all_384) (range_split wireD_ok_all_448 (range_split wireD_ok_all_512 wireD_ok_all_576))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 624 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 624 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_384 : ∀ i, 384 ≤ i → i < 395 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 384 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 395 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1290 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1280 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 1290 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280)))))))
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
theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_832 : ∀ i, 832 ≤ i → i < 838 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 832 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 838 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_32 : ∀ i, 32 ≤ i → i < 45 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 32 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 45 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (35, 3), (7, 5), (69, 5), (7, 6), (11, 9), (11, 10), (26, 10), (15, 13), (45, 13), (77, 13), (15, 14), (30, 14), (26, 18), (23, 19), (27, 19), (51, 19), (23, 21), (85, 21), (23, 22), (30, 22), (26, 24), (27, 25), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (35, 33), (35, 34), (39, 37), (45, 37), (101, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (117, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (69, 65), (71, 67), (75, 67), (99, 67), (69, 68), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (92, 76), (79, 78), (94, 78), (85, 81), (90, 82), (87, 83), (91, 83), (115, 83), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [7, 11, 35, 7, 69, 7, 11, 11, 26, 15, 45, 77, 15, 30, 26, 23, 27, 51, 23, 85, 23, 30, 26, 27, 30, 60, 92, 31, 61, 93, 35, 35, 39, 45, 101, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 117, 55, 62, 58, 60, 59, 61, 69, 71, 75, 99, 69, 71, 75, 77, 75, 90, 77, 92, 79, 94, 85, 90, 87, 91, 115, 85, 92, 87, 94, 90, 92, 91, 93, 99, 101, 99, 101, 103, 107, 109, 107, 122, 109, 124, 111, 126, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 3, 3, 5, 5, 6, 9, 10, 10, 13, 13, 13, 14, 14, 18, 19, 19, 19, 21, 21, 22, 22, 24, 25, 28, 28, 28, 29, 29, 29, 33, 34, 37, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 53, 54, 54, 56, 56, 57, 57, 65, 67, 67, 67, 68, 70, 73, 73, 74, 74, 76, 76, 78, 78, 81, 82, 83, 83, 83, 84, 84, 86, 86, 88, 88, 89, 89, 97, 97, 98, 100, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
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
  | 0, 0 => 0x7ffffffffffff810001090202043fffffe0100023ffffffa4040809fff500fffd401fffa803fffe100fa8ff07d2bfc4f967f91ff0bfe1579796abcbe59d7e3cbcfcf2f8e573736ab9ecdb972f9b393efe7df8aeaffc5eabff8f357ff89f9eff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffffffff800000000000003fffffe0000003ffffff80000001ffe000fff8001fff0003fffc000f00ff07803fc0f007f81fe01fe007878603c1e1807e3c3cfcf0f8e033332819eccb830d9910067e34f806063c0e819f871037788f8e5f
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
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 109 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 109 (i % 32)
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
  | 7 => 11
  | 8 => 60
  | 9 => 60
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0xdefd82c1d9f421b4d5d94cefd00d1ce8afd4c60591572fbc4ec8fed546a2c83d397a255d11aa3835083e9657
  | 8, 0 => 0xfa3c7ba9f7554521f0b6ef5decfc567de7504907e3f42963defd82c1d9f421b4d9bead33d7c7d879d5d94cefd5766fbcd32eff1bd121be80d05f9618d00d1ce8cf11871eca45e220c49b8b14c0c81df8be074495bc8c56edbaff3c3bb6d72508afd4c605ad21c9d7ac93d171a8539c17a30598419702ad6d95d3cb0f91572fbc7f66e1277b8b841f77d3b6347082cca76d1fff4e5c62630a5b7ab6dc597c434d4ec8fed546a2c83d4692599344ee938d3f473da13e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1756166a1241de1911aa3835083e96570715c4320403650b
  | 9, 0 => 0xfa3c7ba9f7554521f0b6ef5decfc567de7504907e3f42963defd82c1d9f421b4d9bead33d7c7d879d5d94cefd5766fbcd32eff1bd121be80d05f9618d00d1ce8cf11871eca45e220c49b8b14c0c81df8be074495bc8c56edbaff3c3bb6d72508afd4c605ad21c9d7ac93d171a8539c17a30598419702ad6d95d3cb0f91572fbc7f66e1277b8b841f77d3b6347082cca76d1fff4e5c62630a5b7ab6dc597c434d4ec8fed546a2c83d4692599344ee938d3f473da13e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1756166a1241de1911aa3835083e96570715c4320403650b
  | _, _ => 0
def CV0 : Nat → Nat → Nat
  | 7, 0 => 0x2000000000000100000000121050000000000000000000000210500000000000010000000000003000000000e105000000000000500000000161050000000000004
  | 8, 0 => 0x1001050000000000001000000010d1050000000145105000000001210500000000000030000000141105000000000000500000000c1105000000000000500000000801050000000000003000000000a105000000000e1050000000000005000000001610500000000000050000000140105000000000000500000000000010000000000005000000010c105000000014d105000000000e10500000000000030000000101105000000010810500000001481050000000016105000000000000500000000000050000000002105
  | 8, 1 => 0x1000000015010500000000000050000000000005000000014c10500000000c0105000000014810500000000061050000000000005000000000000300000000121050000000105105000000000000100000000c81050000000000003000000000000000000000000030000000000005000000014510500000001511050000000000001000000000000100000000c510500000000000030000000002105000000000000500000000411050000000000001
  | 9, 0 => 0x60000000006107000000014d1070000000000007000000000000600000001491070000000000007000000000000500000000c1107000000000000500000000801070000000085107000000000a107000000000e107000000000000500000000000070000000000005000000000000700000000000050000000000005000000000000500000000000060000000000007000000000e10700000000000070000000141107000000000000600000000000070000000000007000000000000500000000000050000000002107
  | 9, 1 => 0x6000000000000600000000000050000000000005000000000000700000000c0107000000000000700000000061070000000000005000000000a10700000000161070000000145107000000004010700000000c81070000000081107000000000000000000000c9107000000000000500000000000070000000000007000000000000700000000c410700000000c510700000000000050000000002107000000000000500000000411070000000084107
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_f0v1 roots_f0v1 8 s ws hint
  | 1 => checkCutEntry dom_f1v0 roots_f1v0 7 s ws hint
  | 2 => checkCutEntry dom_f2v0 roots_f2v0 6 s ws hint
  | 3 => checkCutEntry dom_f2v1 roots_f2v1 7 s ws hint
  | 4 => checkCutEntry dom_f3v0 roots_f3v0 6 s ws hint
  | 5 => checkCutEntry dom_f4v0 roots_f4v0 9 s ws hint
  | 6 => checkCutEntry dom_f5v0 roots_f5v0 8 s ws hint
  | 7 => checkCutEntry dom_f6v0 roots_f6v0 10 s ws hint
  | _ => false
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f0v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f1v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f2v1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f3v0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_f4v0 _ hc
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
def symsG : List (List (Nat × Nat)) := []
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277576649639619714523800237951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (4441185277576649639619714523800237951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277576649639619714523800237951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (4441185277576649639619714523800237951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_96683__k11

theorem PEqualNP.Outside.V_meta_96683__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277576649639619714523800237951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185277576649639619714523800237951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96683__k11.upper, PEqualNP.Outside.V_meta_96683__k11.lower⟩
