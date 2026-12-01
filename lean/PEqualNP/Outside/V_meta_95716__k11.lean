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

namespace PEqualNP.Outside.V_meta_95716__k11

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
def goal_63 : Nat := 0x1115113715151537111515371515153f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(9, 1), (17, 1), (6, 2), (7, 3), (11, 3), (19, 3), (35, 3), (67, 3), (6, 4), (7, 5), (13, 5), (21, 5), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (17, 16), (19, 18), (22, 18), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (35, 33), (41, 33), (49, 33), (35, 34), (38, 34), (38, 36), (39, 37), (45, 37), (53, 37), (41, 40), (43, 42), (46, 42), (58, 42), (106, 42), (45, 44), (46, 44), (49, 48), (51, 50), (54, 50), (58, 50), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (67, 65), (73, 65), (81, 65), (67, 66), (70, 66), (70, 68), (71, 69), (77, 69), (85, 69), (73, 72), (75, 74), (78, 74), (106, 74), (77, 76), (78, 76), (81, 80), (83, 82), (86, 82), (85, 84), (86, 84), (89, 88), (91, 90), (94, 90), (122, 90), (93, 92), (94, 92), (99, 97), (105, 97), (113, 97), (99, 98), (102, 98), (106, 98), (102, 100), (103, 101), (109, 101), (117, 101), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (115, 114), (118, 114), (122, 114), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [9, 17, 6, 7, 11, 19, 35, 67, 6, 7, 13, 21, 9, 11, 14, 13, 14, 17, 19, 22, 21, 22, 25, 27, 30, 58, 29, 30, 35, 41, 49, 35, 38, 38, 39, 45, 53, 41, 43, 46, 58, 106, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62, 67, 73, 81, 67, 70, 70, 71, 77, 85, 73, 75, 78, 106, 77, 78, 81, 83, 86, 85, 86, 89, 91, 94, 122, 93, 94, 99, 105, 113, 99, 102, 106, 102, 103, 109, 117, 105, 106, 109, 110, 113, 115, 118, 122, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 1, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 8, 10, 10, 12, 12, 16, 18, 18, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 42, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60, 65, 65, 65, 66, 66, 68, 69, 69, 69, 72, 74, 74, 74, 76, 76, 80, 82, 82, 84, 84, 88, 90, 90, 90, 92, 92, 97, 97, 97, 98, 98, 98, 100, 101, 101, 101, 104, 104, 108, 108, 112, 114, 114, 114, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 32
  | 6 => 497
  | 7 => 3047
  | 8 => 1561
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xfb9047e9a5b82fc20553a8fd
  | 5, 0, 0 => 0xfe4fe7d7fd0ede0afbe2b44df9d16ed0ee8d1af1eb69e249e3520c2cded39325ddef70e7dd9b360bd06c069ec96e4e8bc2f1953cbd5609e6adef08cea42ba7baa089576d98ab6d7d92f12d23909f71087dc7cbf5765f899475a1955d73b1a5455000f9564e538f934d9f48424ae0ec9649b4e51133734e321b2af7af05a61561
  | 6, 0, 0 => 0x244336e323cedca523685fe4232bd05222df7adb2171e0fe21483d082028621e200de7d21ffba43c1fbfac3d1ef45f9b1d3febac1d1673ab1c4d05161bf3130d1b7d64131b7d488a1b3a204a1b308b0f1aed27391a9eeba419975fee197529d1191c19c71817b605175cfc2816b6996e15d55ee315d27730150249da14f8183114ddd54b14a2754a130a5477117129561133cc3f111c73bd10a7124d0ff5c7c40f9c02490db619ad0db10d040d4995a20c1369380bd094d80bc6806b0b0f4b460aed16d30ae59cae0a58643b087fd8e90803ed60077766de0654b48705a84f39058fe315053e337501d31eca01af02f0015154d40116bcc4010324240102a670
  | 6, 0, 1 => 0x47b08a3b477667e845ea5c28457088ed456da3c1454a30e7450e41294458ff1743f88443439b0ae04203af884146cd4e3f5843d73effb0b93ee8f8383ec178c43e9950ac3d23ecd43d117e3d3cf599753c0f02943909be7d382d88fd37c006de3799570937816df8371c1e3334f1e4533473057c34571a3e3417335d33c5ba9633130a2832b09b80327bfa8631b475192ffc79392e2b5b2c2e29d8512e16909d2dfcb4592d41faa92d28326a2baaed642b7e00322a4ec1f129d4b43b29baa5562998179629930aed28cd859b27a87e542712972d27072d5a26e4f0fa2640630225f05a0525c7edae25bf9b5725a47e28255ec6a924da176b24ad42f22463da15
  | 6, 0, 2 => 0x6aae9c8a698083b5697408f2690c88dc6903a70868e0d47367748a8e66ee4a8b6693c7c56619eaf865ce1ab1658ddbf164c5ffae63f8050462bacc7e62b86abd626f6e2861d3f152613b79e260eaa2a660b556f7605a54565ed1ce125ec129355e6ee1925e559f905e4cf8e65d5347675d299da35d20a51d5d0fa2e65c5291d75bde93935ba2b4f55b03a3725a4be7ae5945481557f89f4d5775c2be5761b4cb56e8cead5654b84555e2e2d9559d5be153e1849d53b77345530d71a552dfe2f4519103be504254534f9c9e804e9a35474e25e3734df1b4a64daa27464d24b3264bfdbb5f4bc141784b913cad4a7275fb4a0751754964cebe490767dd48604696
  | 6, 0, 3 => 0x8949bf3688006e8a87e3ff9f87d82ca087b232f5877d051f874d896c8727dfa9872389a88655f170863695dc85b701a585824e8b83525dcb82f6f30d82c3f2df81d764e481ad8ab88197eb5a815d4a9e80241b32800020f57f93eb7b7f45afe67edc1e487e0af2c47dd808da7dd632747dab74f67d654c807d0995157c8d7df87c7e25b67c3c523f7c2a9f177b00c1407aa3271e7a4f40c379a7270678b7fc1a78a228927827794e780739dd770ceb50763f13567632891e744be89f740dc6ea73f89f2b73dcff0973413be0734059e4728e78ae714220f67112d1b470bb82fe7082a2de6ec1e0dd6e8695426e11ef236d7347f76c7f29746c0aaf526b488e40
  | 6, 0, 4 => 0xa341c133a264b30ba240d929a20e46c8a1dcc7dca16cbe8fa13ecc2ea0e1dff3a0dbc3d1a0daf1a5a0a7ae08a05bf8c6a048c50d9ffa89789ffa73709ff6df409f9345d09f0dc1219e657c219d4e948e9ccc51009c35ead29bcd12ac9bbabfa79afdfca09a33169a997ff8899908ce6f98e13c8c9887030c97eeddb597d0a8a897bd3abe978840e69737f2ac97287ac296f6645f96c8ad8f96494f5c94c667c794111e3093f2c81c9388a9f492ad55c091dc6f589104778a90f3a75290f1dd6c90ec139a90eb0abf90acb406901480168fab91608f2496c38f2257cd8f0777758d5e54908d378f088cbc8e5b8c6e52c68b51ba638b4f7f698b4b8a7f8a117fbd
  | 6, 0, 5 => 0xc50df1aec3c65780c2f62a2ac2f1953cc29d7db9c24c026ac23f947ac1386fd0c06619cebf3474c3bea5571ebe76808cbe3f352fbd823a39bd2f2d66bc36b497bba8bfa0bb59d471baad098eba89a71bb9e62bf8b979197fb941b37cb7a0512bb733c67db6e34b85b5e4d2f7b5aad23eb55137a0b526deb7b4c48a6db4c33a75b44894d7b41348bbb14dddacb14b81afb1472b07b0a865b0b062b79cafa446d0af5a8d98ae85973cae4e91cdae428fddae417532ad849ba6ad84344eaccd08a8acc50e60abdc8284ab94ab8eaa8a513faa7e0994a9c1935ba790eeb2a7886b5da7788c8fa6d4fac1a69c1aa1a65badeea627448aa528a0b7a47e141ea3d9a0a3
  | 6, 0, 6 => 0xe16ec168e1696247e1002418df9b9a30df2dd7bbde41dd4bddef70e7ddb5b194dda54453dc96a75fdc134f31dc0eae03db3e80addac7c15fda90a84ada89bd76da0c8e3ad9be52a5d8a4336cd897327dd8924e00d86e065fd86c5db6d7fab6fdd7f63f9fd75d4313d6ec6457d64d6f33d64029e1d63a8480d6105703d5bc3451d58f7afcd57fd014d51a52d7d4cc24ebd476f52ad2dc12ebd29e2cd6d27dfc86d272b533d2677d13d1be692fd1477778d1439c05d0ecb34bd0c19778d08e73c6d04c8e5dcfbb0488cf5d3e3ccee5f783cdf78e82cd73079ecd4f14c4cc0d4e80cb03fbebca723902c9275221c8827751c7b249fbc6edf710c69cb724c6916ef2
  | 6, 0, 7 => 0xff9b2d4cff8385aeff40c9e4fea2543bfe155bcbfb36e60afb1adfedfb1923bcfad49b85fac5e405fa23db34f9fa3c86f9b1b8caf7455e0ff708a233f635f094f5e2b287f5a5236cf539102ff41fdebef3fbe24ef3ba15abf2c4f9dff2ba35aff104559df0027ab3efb59cedef5abe9beedf8755ee79723aed91a323ed0611b5ec4177b0ebc50fddebbc4eadeb6aaf63eae979c5ea3901bdea23238ce6e3b39ee6bcccc3e6135b3ce5ab8c0de524f8aae520a887e2a56773e27cf6b6e23dd95ee228f59e
  | 7, 0, 0 => 0x4da8e4b04d7499804c608fa04bea6d104b08ed704a11475048a51090483b21404798b40044abe38043d9df00437f9020429d91e04248eaf0422fe4f042227a4040c085f03dbae6503a9f98b03a1bcb8039f0343038eadcd03694cd9035ee79203562d3b034af3ac03235458030a5f8203021c5c02ff5f0a02e7477f02dea85902bae0aa02a52add029822c9027c1df1026560210264d59c02553f4b02446d4b022ee2260223e087021d83c8020ef4f101fd044201db503201d614d101b12b1a0178fef60172f72f016929280148ef3701164d2900ff02cd00d75d2200ce04c900bb65c600b8a29700a3aaee00982446005810ba00290c5500171ba60011228f
  | 7, 0, 1 => 0xb1406f40add794c0ac810a00abf19340a94b4570a8b96b90a61bdc50a5b91ee0a37b6700a1e9d830a09dd9f09db6f3a09c8032509bf86ea09b9f171097b59680949283b090f0c470907ff7208f9e94408f3297308de4fc308d1a6b608c1c97808bc0f6208b5eb5308782df60871895e087074e508584857085659c408554d35083bd65f0822df3f080c23670800dc3807ffebb707db0e1e07d0ceec07bdd1b207b3dc0207a4541a07a3447707788284073859f207145fb506c2a48706b946fe06b3317406a1ce7f069c98cd068660bd0643cb7c0640bd290623868c0620d6d60600d97f05f5258205d5528a058fe315057f746b055a3e32050569cb04f1462f
  | 7, 0, 2 => 0x1070c643106f794a1065381e1055bc941054e7bf104feab0104dc549103259ff102e546b102ae224100fea5f100c19820fae9f000f9c02490f6d102b0f58d00c0f2f27960f1a7b170ecf6aa00ecac6050eb3c9790e96703d0e8856430e7c928a0e788f070e75d7760e66f3c10e5f1baf0e3c1e690e3136c70e23302a0e1fc0ee0df9407c0dedcfb60de1c6c20dda19b20db619ad0d9cf3470d648a880d50e9920d3be02d0cfad0030cef17ff0ce818ec0ce4dd690cd0c0180cbc09e70cb087a10c9866010c4f70a90c1ac07c0c18eccf0c00b8e80c001aae0bccfcba0bc6806b0ba59b0a0b8fc6c80b8e6f320b8890790b851e2a0b562c4f0b53ca8e0b389ae4
  | 7, 0, 3 => 0x1645e8531632a5c91624e394161bb6351612e01d15d2773015abf60915884a9c157ee7f31551829a154a8495153e12e5152a7d2d15202628150535a8150249da14d1642f14c59d95149fde151493dc47146b0d9f1467b1221451c67913eef81313eb476713e1e9de13de8f9b13d24e6813c91bf413bbc91f13a520d9139d269113997cb1137e60fa1378e2cc137801da1349fc5b133a3d8c1327f19d12d9b60812aac7a8129828501281c886127d44361277ffe31263be291262e62612461ab11218429b11ef588711e2834011dc432211bd32ab11ba930011aa3835118638a31162755411481b7a112ff06c112d944e11082bcc10db53e810a65532108e649b
  | 7, 0, 4 => 0x1b4f7de21b3a204a1b39061e1b2f961d1b1ce7181b1ae9c81b141c921b1232001b0f14c61af9502e1aeb60ec1aeb1f9f1aa524161a951d821a82d5bd1a7376031a67d1b41a63e4ca1a3f1e651a35f9cf1a158f1f19e48a4419c34d2a19b4e20e19a27f9419792f5f195c98b719558eec1951c7b1192b97a81928bd8e190cc04618d6b49518b1f95f189e057c18729ade18704b8418695e2518691344186503df18594a2d182e091c182d61a31820973218061c2c17ff497f17dce305179e1dda179346c317807de1176cee8b17530f09174f8de2171fdddd1710de041702d01616eb1e4416deaff616b3089b167b9b211679856f166b28a316595bce1658a13e
  | 7, 0, 5 => 0x21cb5d40217a69592155f8472152e305214ef42620f38eb820eef8b820b6562720a43e9320a299ae207763d5206a00442040bce31ff9d0c41fc926271f6d543c1f54c2731f47e64d1f40e57b1f382b241f209f391f188af01eec802d1ed5a24d1eca03221ec6b9e71ec67ca71ec0a6421eb8297b1ea136641e9fd30c1e355e391e0d37c61e060c331df661851dee09121de50cf31dbdcb151d7d8a9f1d5afcdf1d491c551cfdaec81ccfc0031cbceb281c88be131c7962841c73c29a1c4d79041c294fd11c0820761c079e571bfb77bb1bec3df41be5931f1bdaa6871bcfb4ee1bb083271b9b52a61b89f0891b80a8e21b7cb6ec1b784a611b72fc101b6a1d3e
  | 7, 0, 6 => 0x26b14ecc2676b24026609f482658d1762655aa1926379d142617e41026139b7825c35b5e25bbce6025a3c137257d6f4f255d5751254e307a253d97772538b6be24fa61b624f76e7f24ea6de424deb22a24dd2d9d24d2579724b0cc5824ad42f2249add73248b637e248a2bf2246631b52456907a2451dff42446adaa23e2da2123d52dcc239c21112390ce08238e1a01238652032362efe9234db5ac233ec6da2334dcc22330724c2323c1dc231fe435230eccc82304854822e1516c22df7adb22d1c65422cd9fc922c54529229d05512281a690227bee6d226575d7225fe7fe225453ae22385d9022123b602202d4bf21f4136921f12f1c21ee407521e8687d
  | 7, 0, 7 => 0x2b4cbcea2b4c539c2b3dfa8f2b2313262b10ee832af341802abe128e2aa157d82a9c716a2a354d492a1b9b962a191d7f2a14770d2a12e38129db3e6529ba522629b6cf5f29a659e729a09ff1299dcf0229631dd5293cea4f2924a77629241a9b29209f16290b0b882909fa5228eaf00928e75be628cddb8a28a3db6228a19800289df1f12897376828821832287465dd284ac86f284869cf283e5e33283b9f0e283b6f11282f4b4c28292a5928220ab227faeab827f698c627f0029127e10fb727cfb1eb27c47c6227c17c102798a336278bebad278368142780f98c27777e19277183e727671c13273e31ff273dc4e4273a183a27264064271e19b426fcf5f5
  | 7, 0, 8 => 0x306da3c3304d92c6304a467e3048e9403027475a2fe8e93d2fd0f5fc2fbe785b2fbbba552fb590292fa4c0852fa45f8e2f7999e12f6fe77f2f4d09482f2598632efe702e2edf43932ed585602ed4d6952ec18fe32e7e0f592e7cb4e02e789a8b2e70e9cc2e6b6c772e6695bd2e509c512e3b2d402e35a7ee2e18f6dd2e13a3e12e10aa512decf1ab2dc60f412dc45c2b2d8c361e2d8304bb2d740d722d6987232d4d81062cdc44642c95642e2c7d948b2c7baf6f2c4bb6292c3cdf772c2fc3322c24388a2c1ed7812c0d1a262c07e62a2c02e5072be609df2be31b532bdee8972bc807452b9252de2b8df0692b86888d2b82072d2b6a38e62b60e6092b5ec51c
  | 7, 0, 9 => 0x357b396c357886873557ee2c35511b7f354ee552354e362c3541eddc353477b03532c3e63517c9ab350ec7763509b2973509689734ea8c0e34e1876d34c571e034a838a7349661a2348bf70f346f44933431a1eb33fbcaaf33e1476833d94d2033b4aaef336d8835336012ee3359eeea333bd3413337461c33350cf2331944f333163de032fde63632a51d31329ceceb3297fdc8329789a5328bb149325b83e13253f793323baf54322b7f163227e63c32173ac5320de2ab3206e17d31dbdac431b8847031a73de331931242318a271b316f0a5f314a51333129cc2031274da53122029430f8967d30ed163930c8821530a193de309bce5b309422b1308bd4c5
  | 7, 0, 10 => 0x3b57d3393b36c05c3b3363883af06d1f3abfbfe83aac010b3a86cea23a789ef73a67424c3a51b5ae3a389a823a1c5fb03a046ddb39d6a77939c961bf39c6448539b42b1c39b07ec239a88b003981203d397c88c4397a255d39796a6b3975c4bf3971d86e396ea47f394907bf3930890a392c7887390e16ed390a8cbf38d43e6d38b6c98d3890efcb387ce8273879aba738772ef038717c47384aa19b3846cf6a383a6e4b381be4603815426837e9c12337d45eea37d08e5637cb31de37ca962637bd6dbf37bca470377e339536c0d10c369239bf366ecc5836640aae364fa253364b3af73636e0e9361da90435e8e87135d7409135b3396635a12bbc357ea767
  | 7, 0, 11 => 0x409871c9408602324077dff94043a54f4033236c40279fdf4012fe9f3fd2b4053fc0a0a83f91c4303f8426c13f81de283f6d4c923f640d603f4d8cae3f4674183f4372c13f3e48433f0adbc33eee70733eca76363e6fe57b3e63a4793e53fbff3e44e54c3e4151623e11664c3e0f3f3c3df6b6583deccb693de609493dca36be3dc47c883dc364113d975d893d72e95e3d5fc67c3d51d5e23d474d4c3d39c8333d3905dd3d2464c73d1842123cf911b73cf87a1e3cf599753cee61a53ca85d323c988a5f3c6848473c5961be3c4bfe2d3c379e4a3c2fa1c13c2dc5153c2672603c14c9fb3c11060e3becc3bf3bc0fe0c3ba970043b98dd673b6f4d5c3b6e3cfd
  | 7, 0, 12 => 0x4728562146d28e7846a4a99346a2c83d46828c6d467af72346637022463bdb93462b6243460eca2e45f234ea45e77df745b995de45b004e345adc4fb45991ff64588220445635d794552d59c4541d4914540e4ed4519f57c44f398fc44bec0f744ac8b86448ccfe244313a58442bfea1442a67b843d896af43bc7b1843b1afd4435f83c9434af357434602004340b16343147f2c43083e4d42f2518f42ecd44042e05da142938fcd42704e9a42605b82425d1a90423b6a8442199afd42157f0741ffd4af41fdd77b41e6a86c41d0db8741b499ef419fd990419ec119417dcf9b4162a2984156bfa2413f398c4110d54c40fa750540f7ff9240ae12744098d545
  | 7, 0, 13 => 0x4c9df2654c98fab14c7b392a4c7500744c5346dd4c517ea44c4fa1ac4c40ca724c2c44674c22306e4c0468474bffb3bb4bdcfabb4bc0b9234b901ecd4b6b49634b20fbd94b1eeec94b0012dc4af5363c4ac762924aa260a64a8351284a66bf8a4a63ec7c4a24149a4a19d4aa4a055f2549f7121f49de4e8e49da2bff49ccbfdc49c9f43749a561c24996596d498eb177496767374960412a4916d28849025d7748e424de48e001f148d64f0f48aaa966489fdc224895e9494895d3414891b729486281cb485f92744846d9994846a5324838842b48148e4e48075ba94806367347e6d74047d655f2478f44bb478e9ee34784152f477f0892477a588e4758ab6d
  | 7, 0, 14 => 0x520ea6b051f02acf51e2d0a951dd3fbb51da50e8518677c2517b613b51566d70513df4d4513319685130e33b512b1f205114c1cf5105e328510197b650ff201050e1a7a850aee77150960def5094c0b750785f8b506ea4e0506534ae5064f17e503b454d503396d8502e105c500e4b5b4fdfc54f4fdcc4ed4fbc32ad4fb560004fa763324f7d51164f2a7bb84f1ff44f4f09590a4eef99a44eead4ca4ec8fed54eb8b1a24e7e7ba24e28c11d4e226a374e1dad3d4e0d9cd84e0235d04dff71a24df938ae4dedd1b24dd22a1d4dd1ccb64dbbcbcf4daea5124da5adb24d94e4f44d73fe6a4d6481974d476acc4d3313aa4ceb736d4cd1fec24cb93f354caa7ffe
  | 7, 0, 15 => 0x57a387ae5792497857708e435763d8fe57514b455721f71d56f41a5e569d59af569607ef568db51e568da52856822616565bcc3d5653e868564262d45632d6cc5623d63355f1c87c55efc84555d4dbaa55960ad5556800b1555e36d4555c2346555970bc5540d0a155159a01550e767054f96c5854d680a254c0e5e754ac318c548e3394545ee6105451101e544c3b5d5443426254300b5f542b6dda54161369540e74bb540993b053fa9a1453dd334953d6136b53c09e5853a7b4ff539cbf28539479a15393cb5b5390bd08537614a653635fed535d2f75534db48e5333a63952dfe2f452db737152a8ef30528c00595242c7945234d532523160d7521a4667
  | 7, 1, 0 => 0x5c92dea85c90105d5c4741eb5c263d2c5c1e66735c1377aa5bf521595be37c1e5bc7f8655bb638fb5bb5ea3c5b7c56f45b5da5b45b27572e5b09f0985af7f6ef5aedfdbf5ae62b085ad3fa7f5ac1380d5ab236f15aaadeab5a9767ed5a7ac4145a5d524e5a4ae3b75a4adc1e5a35536b5a2efeef5a2196545a208c0359f3643559f2041059f051ab59e8222559c851e159b7486059b7271a5989704a5977250c596828ee5954e747593993dc59294b3558fca30958e3de7858ae15b458abdccd5894db785879597b586406d3585ffc1f584a4dca582c6d26582b1fd35826827a580fc2fe580b686757e3562d57dc6dce57d8ed0a57d2635857bac44657ab91cd
  | 7, 1, 1 => 0x61ace8d5619dab9f617b1ddf613b4746613950fe6134d3856131e9bd6122e2d6611767896116073b60fbf36560e6a3c260db5cdc60c3459d60b087f560a44429609cc5576085fdaf605a5456604e8c9d6041696f601c8b075ff0ac115fd416c25fa619125f73698e5f3f58665f1bcb2e5f113be45f0e538b5eff33d75efe6fb05ef59d765ee7de395ece7dbe5ec129355e828ba05e75280f5e70babd5e521ea55e421b305e3e8d0e5e21f0ca5df3249e5dc8a6555dbd18f05da990395da72db95d827fc15d8020be5d79610b5d731f185d7151725d63e82d5d5fea3e5d5468a15ce3f4a85cd955bf5cd52aed5cc7bdc55cc500575cbd100a5cb462335c981f8d
  | 7, 1, 2 => 0x66be5d9b66b8dc6a66b2132a669a635e6678bd6d6673457d666b59dc6653919a6632d3fc6631d3f166319de8661f96de6617e87c660e61756604dd146601c09165f4d80865dad9b665d9100865c3c4bf655d24d365561c0b654965206531682f64d3b1e764cc2a8e64cb5cba64bcee6a64993289646ffe50646d608f6467f4166442c4df6439ae42642ca8e064245b6963ff8ee963f2f5f863d6995563ca22da63b2f3576397ceb263709ccc6361067b6348695f633aa9566327c061632506ec630b67de62e170cc62bd2c496284c626627a7d0c62706c3e625de8a862508517624c85306249b47e621b5bb161f2f81e61f2b31961d4d46c61c926bd61b7ba84
  | 7, 1, 3 => 0x6b3256186b2553146b2386bd6b0617f66b028b8d6af77fb26af0a5d06ad1978d6acfd0996acd8a7e6aaf118a6aaafcbe6aa5a3da6a88bc566a8668126a4d0b266a2f60556a2eeea26a1c7cc16a01f89f69fb0b0469e1959769dd1d9969c0e69169b636be6996e9bd698d2ef8698afd9e6974026e69572ffc693d9e216930e8e0691792bd6914fa5e690cc53768a5290c6897e957688300286847cd21683581a3682ffe44682e4e8f68257c55681e21e7680f624a680ecde868042e5767f78d0767e8e4c567d881af67ccc0d367abdb75679dbe316770076167543c9d67541f25674f5d9a6740b6ef6731aa21672744a06700ecb266f55a3266dfc9fa66c163ce
  | 7, 1, 4 => 0x712831c9711fb52c70ecf81270ebe92e70a4e17970781d957064942c70506341704da9cc704a6e3c7046d71f702bf293700d6bc36f8fec576f75c9446f72baf16f54026e6f3e40546f27e5f56f26525b6f09379a6f0600926eef8ff96ed849c26ed467286ed3a9e06eca69386ec1e0dd6e8200936e6dd8316e64195e6e556e496e5317276e49c3676e346bde6e340d9f6e24e2d96e0abd5d6df7f25e6df0a4996dc222126dbc4ed16db6b2af6d7f92616d6a0c4f6d2799fc6ca81eab6c90e55a6c8937246c7296146c67fb466c56c3c16c38f6ac6c0ee4af6bdb18136ba0c4256b975de96b9189fb6b8f63a16b80ec496b804dd76b559e8a6b5407d06b3b6e90
  | 7, 1, 5 => 0x771948b9770db95876c9dbad76bd459076b6c29a76880ff2767ce67576741a7a766efd5b764ba0167620fb597610fcd875ee025f75e6681675c43fe075a1b9de757070017562a5da75202fe774da3aa074af2838748e31de7480fa75747f68f174729c51744604bc74223427741b8ce1740f8dc7740e17d373f765e873edb4cb73e7007b73c3063e73ba8080738d8fb6735a0d1d734059e4733df1b8733debb1732e85e8730bce3f72e3ac2672dd9dfc72cffff472ba36dd72af06e872a1896d727eee237230cb5172259222721aed1c7207cc2f7205590d71e9c1d271e7637771e6260071d9675371ccf4dd719d8036717ae439717679d3716b020b71683f6c
  | 7, 1, 6 => 0x7cf45f6d7ced7e477ced4e2e7c3da4af7c3c05607c346d1b7c1c8e177c18626f7c0d37137be93cd67bd80c767bc8392b7bc7ed787bb6959c7b91d1677b7e11297b7971c57b60aa307b5275177b503eea7b341d7e7b2b39137b21564f7b10210e7b0ecc6e7b0109d87af5aba77aeac4f27aab60997aa63aa17a9c27587a97bb3a7a636cfa7a59c90079f979ac79ec571379e6b5d179d60684797f66a1797a75277958fe64794e686179428c387941e8277939eddf7930dee47929d39778dbe1f878cb019478c9670578bd0457789f0df37879e5b2787699d9783d08ec7818945d77f7df0877a8652b7796e1dd778c1fd577854d2877762b83774223ab77356a25
  | 7, 1, 7 => 0x825abb568259b27682512bea824cd6c0822f1ead822d953b8227cbf88223e3bc81ea57be81c6171f81bb390d81aac99c81a59d3981983f09817a09bf8170a6f481653781814b4a818143f48a813819f4811b88ef811657ab80f4d52a80ef9d9d80ca18b280a71b34809618728088283a80632277801a3af27ff8a2e47ff7eb1f7ff431f87ff1d0377fc57c687fb538d07fb3240e7faca0867f7b7ef57f596e317f306f0f7f2dd21f7f1264b27ed4c8bb7ed0e7037eb93a3f7e7e41bf7e7888a67e637d9a7dfbf72e7dbb53f37db5587c7da44d597d96a6997d8da7057d84bfa27d6fac5f7d55d22f7d50aa0a7d4e53137d4c97e17d46667f7d1d452f7d13e7a6
  | 7, 1, 8 => 0x87828fbe877fa4c9877ba6ae8776063a87728f0287395a6f872769c087221c8c87007a4f86fced0086c60da986bbf03586af8867869fda4b868088e9867d3b90865ffa43863dc0aa86243e4c8620cb6185d4d22885d4baef85c0393c85b84c5185af551a8599c6ae8573016e856be43f855bc43385513b2b8537584784fe9ba284ba38c284adf0088412bfe484104c788407696583e0c1a883dd47ba83d9e07e83d846ef83cd2d3f83a447c1838b85d58388a5ec837442f6835dfd6783516fab834c0cb8834be6dd83251d4783188333831694b08310fb8a8306c38582fb3d1082f7fe4882f292db82d8bcde82d5863982ca5cbe82a7ee0b8294974782675515
  | 7, 1, 9 => 0x8c28512e8be0fa828bde31d98bdd96f28bc48ae68bc2e3208b9b95678b9a798e8b7cde408b7cb59f8b61d17b8b542f348b4dec0a8b49c45e8b423e858b26bba78b22dd838b203e3d8b1b4f148b1a369d8b1856878b1698f38b13ad458b0f15ca8af093568ae6b0118ae1490c8ad4a1ee8ac2e93d8aac67218a8d454e8a7a600a8a796bfc8a6ed0cf8a4acb9b8a326a3f8a2d58398a25138c8a04c21889f3629289e88a3e89cfafe089bf1ad3899471d0897523b6895d0b23894099fb893c8e438932fcf8892a169488e3c9f688caf2da88ab941688a5f11c88894d10884a9b808849f92f880f13b0880239ea88012e4787e8020487d4037987bd15fc87b6b626
  | 7, 1, 10 => 0x921c19f39205848d91d13af191a6682c919ef326912e3bc09124387b9120486190f68fd490ef640590eb0abf90b2fdc490af83a890ace29c9092bd87907d120790702fc7905fd7919022c1909019ce7b900ed9588ffa3a118ff86bb78fe578b38fd0c0238fad1a6f8f9c33908f8ff7f58f68c0cf8f4cb0f08f4853248f482e6c8f20db668f1260878f0499ce8eff9d8a8ef3f2e28eeee9378ee2a7048ec0e1e98e66502c8e40a2b08e110bb68e08b5418dfea1f68df381988dea15378dd291a98dc9efa08dbb80708db77c368db00d5b8d8ff87b8d80622a8d7d54958d5a6fc98d5a05058d42ddd28d2994e58d10a0878d05739c8cd426a08ca421d58c7e5922
  | 7, 1, 11 => 0x9742a8199720fff19719f41696e7e98296e3a85396b4f35196b26a0a96b04109968b3273967a5559966f2e9e965bfda6961ffb6995f6aeae95f4d00195ebd91395e895f095c9d07f95b6b998957a502e956a665d9569146a95409f57953c9863950a7f229503735d94ff843f94f469c594ca586d94c667c7949ea91a94638a949449553794359820941c6af5941badad9402ca0593fa55be93f52b8393f2c81c93d5878393c0d5bb93c0cf5b939eafae93952615938b7193938859139384d99693674b119362d68f935f50c99353f86f93064e7192d3808792c6ca2692a7150692a5728f929f489c929e8a4792561863924ec05b924072a592294844921d8d4e
  | 7, 1, 12 => 0x9d294bad9d28bd189d0c328c9cdadb919ccd50f59cb988b29c8efec09c7f15609c5f81b99c5d4da89c4be7d49c35276e9c28406a9c1583c29beb7a099bd013bf9bbc7b099ba824c49b94edb99b7950319b7743679b5d7cde9b37182b9afea4f19aebac2b9ac837d59ac302419aad8b249a8d33779a4cce039a4a8ba699f0742d99e92912999dbf8e999c1729999524f3999216a0995b3ad398e13c8c98d65d5698b401b498abe15c98abc80b989dda849885ef7e9861f30e984a1343983a26ba98312fa098100048980fa72297e9d75297dccc8397dbaa8097c039fe97b2388e97b139b6977f8946977ae7269771536b9762fba097618f9e975b1fc3974efd06
  | 7, 1, 13 => 0xa2be69a2a26286d2a25e075ba24d189ba230c005a22f3440a228ea47a2167598a2063c35a1f1870ca1eb06a7a1d23178a1cd22faa1b871bba1b6303aa1a7e2aaa16491e4a1570f3ba14de228a13113e1a125dd39a111bc98a0e6ad51a0d5a77fa0ce66eca0c962c6a0c53d35a091d7a6a08fedf1a0680b04a03916a9a0305887a00d58569fdc00389fd5c4889fc7eb7c9f80f0ad9f50f26a9f46302e9f3d11889f2a81a59f1690589f0e80059ef8bf359eee88b89edb3cb59ed150d49eb7476c9eaac84e9ea394dd9e89ebf49e65606b9e3bb05f9e01237e9df466679de0a2089dd989f39dbea4bf9d9f44f09d9bbbfa9d8b33fc9d7934169d6576ff9d4a8031
  | 7, 1, 14 => 0xa7488dc1a73ca0dea7334355a7005c37a6f27b9aa6dbaf5da6a4e726a684b53ca678567aa6762d4ea63d63dfa639765aa6345f9ea6344827a627f641a6062741a5ffd9e8a5f717d9a5f4f56ca5f40c90a5dc891ea5ca8827a5ae08dfa5952478a5872204a5794bd3a55c7e24a540b1fea53f9987a539d404a5378889a502219da4eb986fa4ddb07da4c5c7dfa486eee6a483e538a47cb907a46b4af9a4622fbda44e7702a4094987a4013e0ca3f0ca01a3e47dbda3d245dba3a300c5a3a06406a39262b3a36d1508a3666839a36143d6a3507891a33edd5ca32b9489a31d72e1a3186e90a3142697a2f7a534a2e3e412a2e1443ba2d0f700a2c7655ea2bf6316
  | 7, 1, 15 => 0xac2eeee8ac278da7ac027770abe97155abd95e2cabcbfa9babc35a1baba83417ab8f1858ab8d22a5ab8c9ed1ab857a36ab311748ab02d94faae697b7aab3e80caa9412ddaa86ee1aaa732311aa65ac77aa49012eaa460412aa3504a4aa2bfd79aa21b9bbaa1a23d2aa168c30aa14d362aa0330bba9f5f3d5a9ecfe1fa9e63fdea9e4fc90a9d40ab0a9b44cefa9ac4145a9a7b840a9800632a9637789a962bb60a9567227a9524f62a9194388a9141ce9a8f29e70a8e644d3a8dbc7b9a8cbf05aa8b62489a8ae2a41a8941085a8918fdda8861fbea868873ea85f9e8fa85f4240a84a87a9a81ee57fa81958cfa7ee2214a7d62e04a7b23999a7b119c9a7853fd3
  | 7, 2, 0 => 0xb199976bb193fc5ab18a2d4fb1491983b13a5381b10d209db10c7b6bb0df69a6b0cee416b0b0ee0bb0ac5656b08ac968b06ebf74b01c1198b012c6afaffc649caff999e0afd675eaafd4c605afceaadeafb9080fafb3da4bafa40a35af94e2e9af755c06af24d44baef01458aeeff199aed803a0aec54048ae7ff22eae7f3a37ae6b7569ae676768ae549521ae54811aae4e8019ae2fa827ae2513dcae22199fae10a7b4adf4efe2adede015ade3a0e7adc19ce6adac1c96ad9eeff0ad883979ad795f13ad72876dad2bb15bad299215acda3769acd59103acaa56b8ac9fe067ac918191ac81e28cac80154aac5f76abac5b7368ac5abe8aac45bbf2ac357f72
  | 7, 2, 1 => 0xb6e9fdffb6e6f6f3b6a9a993b6a4ad80b68bc93fb674b6b1b6553f85b6425ff9b6345840b6278cd1b61416adb5f33314b5c02e22b5bbaedfb598ee1fb58ea87ab5724d78b55ecdc7b55414a3b54852c9b53f99ecb53c4b62b51c4c7db4d7a570b4cbc2d0b4c9ccd7b4c48a6db481de0fb4801c1ab479ec67b4708441b46bf4a9b4522346b451af3cb43b26bab42fc9d9b4021309b3eefda5b3e3850fb3cdeab0b3bd2a5db3aa6426b3a71e2fb3809dbdb34de3c2b33d1dacb3203c1db2fbf1ffb2ea33ffb2d5d390b2c6378fb29959a9b2923ef2b26c3aaab26954deb2683c67b21c2a6db209f8f1b1e786bbb1dc71abb1d821a4b1cdeed8b1bed1a2b1a04a10
  | 7, 2, 2 => 0xbbd228e7bbcf9e1abbcd4594bbcc4345bbc8d665bbbdfe21bbb168a1bbac40d5bb777ac7bb3e0978bb29110bbb193fd1bb02413fbaff8738bafda935baba0c2ebab0dc59ba8f8b76ba8e72ffba75c51dba54543bba45f345ba41945bba3b6dbeb9eb02b6b9e5352eb9e009b0b9d17b35b9be5685b9b7fb25b9a0a2a8b9909101b97701cbb9765554b94774e8b94050e7b9335735b9299681b90b4996b8ee3075b8e8d027b8d0d6f7b8bc00d0b8b81ce6b8af4edeb88c89deb88552abb826b556b81fd078b809546eb807217bb7f9ff49b7e3273eb7e12e4fb7df8ee2b7d5412eb7cab796b7c43e3bb7bf1301b7925925b78632e1b751f87eb7319576b6fe612b
  | 7, 2, 3 => 0xc186fe17c185ff9ec16203c8c141856cc13be1acc137005ac121bc7bc113061dc0ed68a9c0e9bfc9c0d35866c0b315d6c0b0dfa9c0a9409dc070c1cdc0280934bff85bf9bfed3eebbfdce87bbfd5d804bf9e1885bf8760c4bf86e127bf7b3213bf767702bf631195bf600b68bf0ae5f2bee5ea13bee3f5f8bee041a8bedae440becbf260bec8ecf0be8e2de0be7831a8be65828dbe351e4bbdf938a0bdb4df12bda06320bd9da9abbd9015cabd86a6c0bd822a87bd79351cbd44b478bd3dd51bbd33eef2bd33d8eabd2a1fe7bd060fe3bd019e76bcfdacd9bcdf271fbcda6c4abcbacba5bc757412bc745b9bbc3b3e78bc237d10bc16c0efbc1551c9bbedcf1c
  | 7, 2, 4 => 0xc6859db4c668ec03c61966e4c6189923c61595b7c602df0ac5fec116c5f47319c5f15d85c5f046cec5d7f1bec59a9c63c5975bc0c56aeb10c5457572c5405490c52a5dfdc527b449c4fd1983c4dc1fb4c4c81f5ac4c3b881c4bc817bc4b3f322c4a64fb0c49e31eec48e72dec486fa75c47c7a75c46c8716c45a3856c4516063c43abf3cc43a7b5ac42f6617c418c3e4c3dee27ec39f9fbfc3907a8dc33e64bcc33285b2c331cf54c32aaa08c3221b0ec317c60fc3015a14c2fe6eecc2f85506c2f5b905c2f07fe3c2dcf62bc2d712f1c2c06fe0c2bab5cac29200dec289b8d3c27a8ad3c2702fc6c23efe47c220ffccc2041374c2035066c1f69df2c1f47203
  | 7, 2, 5 => 0xcc100ccbcbfacf9ccbf42479cbcf0f11cbbefa55cb817a27cb6d3dd7cb3edc50cb3c105dcb1bc852cb06d234cadbec3ccad3e2f6cac084b7cab55fd1caaf49a0caa9af3dca496551ca269f5fca030f2ac9d9a087c9cd1c8dc9a9074ec98df595c97360a3c96d80c8c9646929c95c79f6c9255e68c917ee48c8f5e874c8d50c24c8d4e3b5c8cf7735c8ce1108c8a947a3c8a12bdac87b38f2c8773abec85b0c0ec84dbb54c83d7151c83ac4d1c8141a4fc80ac31fc80903d1c7f83520c7f3b209c78fbf6cc786218cc779c116c75cd1dbc750d3acc74fe710c73f9f74c73767e6c708dbc8c6ef2388c6ea7dbec6d2dadbc6d147b3c6cf6680c69ef834c695e5f5
  | 7, 2, 6 => 0xd24548b8d220a671d21eab98d2173b81d20e7fcad204f1ccd204c294d200f194d1fdefe7d1c31b18d181fa51d17a0343d162fed2d14b3b74d140cbb0d12ef8f1d11c1f0cd11b9035d1076039d0eb1ea1d0c442d5d0b4cff3d0a2df44d04c2123d028bcbdd01a5c9dd011c7c2cfe9e3d6cfe410f2cfce0279cfa97c9dcf64cf57cf392c9ecef7255acec52ecccea74ab4ce8aa6a8ce66578ace49fae6ce20b616cdfe2856cdd9b1c1cdb67441cda728a7cd97733dcd7df607cd73c13bcd61fa7ccd5f85cacd570f2ccd48a2c3cd2c0331cd0fc199cd00bb70ccec33e1ccb81518ccad9da5cca96e10cc81e281cc806eeecc626491cc26b647cc2597e4cc207513
  | 7, 2, 7 => 0xd8a6cc27d853fa37d804b29bd80346c4d7e66f08d7dcf9d1d7ca5fe9d7c30c95d79e9806d76f47bed7513cd7d6f3f261d6d704b4d6cd43bad6b12961d6b0dd40d680e920d6710163d656df9bd64fdf56d6433142d5fa9499d5f50104d5ea7916d5d94cefd5c3923bd5bc0c56d5ae7407d599f90ed5975e23d53ef04cd531a6b1d5251be1d5240358d52234fed51737c8d513387dd505f366d4ea0754d4c9618ed497d081d4721c6bd42c9a71d4287e81d40f2e5ed40ca3bdd401ce61d3faf100d3fa19cbd3bf12d5d3b018f5d3725ccbd333f667d32763f6d31a0065d313935fd30207a8d2f0993ad2e102e9d2d9043ed2d58038d2d1607ed2baa5c4d2916bec
  | 7, 2, 8 => 0xdd909d5fdd70a107dd58d719dd57dd49dd3c4b3fdd3bac90dd33832add261f99dd1b4daedd18fe43dd172b87dd0ba700dcfde665dcfbf7e6dcf50406dce529c4dcdff7d4dcbe0673dca9da2ddc611a67dc47e866dc10e1c8dbf56012dbec75d8dbc9cc8adb862277db7df3c4db709ecadb4d9a8edb4c1e14db4036fddb3e5ea9db2400d0db175a57db125f37daf869f0dad878c0daba2127dab0fc18daa698e7da9624b7da92ddb1da7fb20cda7dd4f7da6a0e1fda5a2f91da32b05bda1dbee3da0c8e3ad9f421b4d9d64085d9be52a5d9abd906d9a4cee8d9a039dbd9826109d97fa794d94ae4b8d909ccbcd90078e9d8fef924d8e79d35d8dadd0dd8beca1a
  | 7, 2, 9 => 0xe31ea088e31da3e4e30d8c24e2fb338de2fa469fe2f3bc69e2d93323e2ceaa8de2b16469e2a54567e288b25be27d9ce7e26d5788e25332aae247baa0e23fd26ae1fb64cde1eea8f9e1ca715ee1c2850be1bbc094e1b52256e1af69a2e1711e89e16514d5e15ef0b5e14405cce136a69de134d3cde12e0f7ae10e7f8be10dd3cde0fffe89e0f6aa9de0f504d8e0be1d9de0bbb918e0876558e07f3f37e06acfdce05b66afe03c363fe02f8fa4e018ee85dfa9a2e6dfa52992df8e3c2cdf4bfbd2df313f12df23489bdef2b75fded438abdec8b843deb55b4cdeb3d5c8dea26dc9de522dafde41dd4bde0e296eddf94e0ddde72803dde50381ddbe539eddbd993b
  | 7, 2, 10 => 0xe844627ae83562cfe81f0a61e80455fae8011ba0e7fee573e7f12ea5e7ec550ae7e78490e7e2c407e7bec797e7999675e7868939e77100dde76e9f54e753cb44e74661c3e73d93e1e7393807e6fc3363e6fa6f43e6d83926e6c37bcbe6895185e669c048e65dc718e63b85dfe6356fb5e6230edde5e5bea8e5dd59d0e5acde0ee5a9a3ace596395ee590f946e5852f1de57ae65be552f802e53f75bae520a887e50beab8e5048924e4ebaf75e4c73ae6e4b2b81be4b00ef1e4a814a9e497ca7fe48bd140e46a7e94e45e9d60e45d36dbe43d64b1e42fbba9e41cc2bae417c3e7e3f80066e3e25fb9e3c6012ae3bffe57e3788236e366d097e3659629e35fd385
  | 7, 2, 11 => 0xed11e60ded0665d3ecf5b06deced717eece008aeecdac7b7ecaa5c46eca640beec9a6cdfec96300dec93e414ec728f33ec4a2954ec353305ec2a257eec092e74ebfc5a86ebf64f04ebdc78a8ebad3b8deb6c0ff4eb5f1fbeeb49fc5ceb43da7ceb3a2eaeeb2ce848eb207d37eada32ddead41176eaa152bdea9c19cfea99d899ea92c919ea82443fea669b33ea615365ea51491dea485573ea25edc2e9df6033e9d5c241e9d3b481e9d2774ae9a6ca7ce99245dbe98171f7e9784049e97769e4e9544612e939b3e0e9398788e92aa0ace90acfd1e8fd46ffe8e057dfe8bf0fd7e8aba51fe88b6bf9e8898e5fe885a2e9e884fa97e8626cd7e85955b3e84a442b
  | 7, 2, 12 => 0xf1bb4ad8f1a98daff15c2cc9f15280f7f124c95af10ac1f5f1060141f0e9d6f3f0c1666df0b66818f0b541a4f08e96acf08b3a37f08847b2f076121ff06d72c0f06d04a0f063cc1ff0541a54f04dec3bf03f9a09f0275238f0251c0beff74d6defe4fe2fefc61fceefbcc926ef9bb96def88858cef7e6f60ef6c985bef64d121ef6399abef5d1db3ef4ae40def2e8fdfeef7cea9eeeec478eeddc536eeb3fa34ee6d6235ee53e01bee41f83bee408e5eee286001ee1f4d7dee1f26a0ee0be8beedfff7daede6c07dede40f87eddfedd0eddcc404edd7f388edc7d940ed84a16aed7deef9ed6fc009ed4b5495ed47f41aed343de9ed17eb5bed172d06ed15fc24
  | 7, 2, 13 => 0xf745f3b4f745529af741a460f73d126af709ac4ef703fbcef6fcc716f6f7b81ff688f4f7f6885d67f6750c06f6641cc8f6458415f63644b2f634cef1f62f84d5f6164eacf6033d2af5df8fa6f5d61f9df5d097f7f5c6ac14f577796ff55d2049f5549cc4f54df283f53cbd41f539077cf52c2937f5262de3f51fd383f4f24efef4d161bdf4c9aadff496a88df468c100f455dab2f4505c16f449e93bf419bae0f402af40f3c6d6aaf39048e6f3798cfff3740b93f369f592f3531ee0f333686af30dd5ccf3004607f2fb88fdf2cabcf0f2816ee2f277ccdef25ccd00f257c566f23af1a4f231de49f227979af20b04a7f20989d1f1eee33bf1dab7c4f1c85228
  | 7, 2, 14 => 0xfc645ee5fc54c7a3fc176758fbb4c94ffba8d176fb9e7ff8fb84492dfb60275ffb5ce38efb566975fb3ddff4fb336b3afb305864fb304eebfb1921d9fb18f2ddfb13917bfb07e3f4fae93661fad8ed1afad49b85facd85a1faca0df8faa03aabfa6d1faefa5b058afa45d144fa3e9f04fa312371fa2f08b3fa2c638ffa1b14cdfa08ab8efa036ca1f9f0573df9f02757f9eef410f9c12ba4f9aec97af9a47c60f9a3b5aef9569f1ff9387d51f9181a49f8ebdbb4f8e79d05f8c5eb07f8c533f9f8c1f5bdf89033d4f877e627f877ad09f8492017f82b6cb1f81d8405f802d5bdf7fc1e88f7f2dfb1f7f0e50ef7c9f59df7c322f0f79603f1f761ae29f75ff1ad
  | 7, 2, 15 => 0xffb954bdffb83c46ffb65c30ff913dffff842e7eff693f56ff59603fff53cf48fee1f32ffed2308ffed0fd59fea2c7c1fe890359fe74753bfe64267bfe5d207cfe345879fe212a10fdf6a742fdeb6414fdd0a6e2fdceeeeafdc6262cfdaddfbbfd91678bfd7dcc0ffd6a31c9fd611a00fd5750eefd535216fd4999bffd32ef0efd1ca332fd149222fcfd19affcf0f7f7fcbcdf25fca71240fca09101
  | 8, 0, 0 => 0xb588c1a0ac8db7e0a9ce4ac0a94b4570a0bf20509c6793a09b95c6c09a3ae72096ffb3d0943fbe00930bc270911ff3a08de5466085109eb0811858f0800dc3807d5c2b707b677c307a4541a075c2f200715c43206ed7e7606c9779006bad77106820fe70658c3d90635c33f0620d6d60561f028054da4640528621e0517e1d804deb48f04854f5604514a0d040f32a304089e2d0403650b03d09c0d035ee792034e78e80335b08b033246f00322261e02eb63fe02eafacf02dea85902dc1db702dbca0502d61c5902b7f01402aea2cb02a6b2df028db085026d05ea023b976d021acad801e9c04b01aab2e20178fef60168904c0102141d010095d3002aaa10
  | 8, 0, 1 => 0x1624e394161e799215fd9d4c15d901ff15d30044156b7399152d660a151583ee1512e0b614ba1d86145b1eb61454950b14527a061442d34b1437ccfe1419104113eef81313a9746713a0d198138b3b28138197871337430a1327f19d1308435312a926da12a75c8f12942510128c63781259c16a12461aeb1241de1911aa3835113a26e61118420910f80bf110ddd0741074f56f10473bb81041ce5e10150ca10fe6fd090f3a1b830f2ce64b0f12632b0ee8ab340e6d54710e6abde30e2ab6fd0e26378b0e15cce70df9407c0df5bf9b0defaaa20dc6d3e20d4184630d1caee90d157c100c98ed460c76df7b0c2c66f30c2c436e0c18eccf0ba6c7af0b851e2a
  | 8, 0, 2 => 0x20bd085a208f94b4207763d5206a0044205c46b320132d7f2001aeb21fdf82851fda8b651fcfff6f1fc764931fc006cb1f54c2731ee029911eca03221e6933a71e5267d31dc932111d96a62d1d84fac61d5b13751d1a782a1cbc9ba11ca9a8741c7c0f251c2ed5a11c1ed3891bdaa6871ba532061b77c9541a96b1321a884bb01a2a50a019ff83a319aff6c819ae5d4c19a4387a196775a7193058b3191e825f1914432d18cbd48c1836d6311803737217ff497f17d51b6317c9d4fe1779e6df175cf48f1756166a17530f0917444dc0173899c31723181816fa5eb716f7e39616d0c7c716b63e901691b9d7167c22661660efb01650ed951645e853163862a2
  | 8, 0, 3 => 0x2a4b418a2a102c272a0824ed29f582fb29dc1ea329c898142943626d2936cdda2901db47286e4080285348c6284869cf2800646c27f698c627f6360727f6251c27eeb6ac27cfb1eb27bf0f6227ad0268276fb2fb275b3af82726406426e0c83a26ddaade26dcfbae26b18b55268ec42c268a3f53266450a326379d14260b0c3025daae362581b7d7255b70d225209cf524ee3e6824dcf0f224c108ce24bc570d24bb8174248e050d241b499023ea16ad23b82a8f2387492623725099234f163d2332ccc822f7c21b229c3a762281a6902264a7c4224d1ba921ff512e21da44e021c2667c21b2ed8b218ac360215a702d2135c5662112e16020f043e820e04d48
  | 8, 0, 4 => 0x33b2c1b0333814533336192732fdb01532a9eced329d7430326e0f353264b2b6323baf543228d78d32173ac53216e14831a17bd4319e1f5f30c88215306da3c3305b635a304a467e300e1d212ff4185e2fa162ab2f7cd0692f16a1f32f013f562ef978772ee2db502edfcd5f2ed834342ecc7c382ec217282ec17cb72ea8a5392e9eab3b2e9ca0882e897d552e823b4c2e7e0f592e6792982e63d5782e58124f2e3b84402e23dc022d990db82d8c361e2d51a29f2d3eebfc2d2162292cdaf73b2cc5843f2cba46602c7ef51c2c7d948b2c24388a2be746ae2b9b85722b75fe822b6e7f0e2b5903602b077e482af2455b2ada5f492ad939f02a8a4f0c2a83b655
  | 8, 0, 5 => 0x3d474d4c3d4505433d1b49733d11d8cb3d03d7dd3cb6ae303c8a0aae3c2dc5153c23007c3bbeb4ae3ba7d3433b6f4d5c3b5b28503b58b66c3b36c05c3b1b04113a43c7063a3d17e039e74fa339a63f4c398d5dc5397a255d393bc9f4393aaea73936bb86392c788738c99b5438c11ae538b6ac543883c42e387ce827386cd6583847a374380fac3e3807112237f5cbc8379a84e03787f12e3784732137609ddc36ff42a136b848f536ac83c136822ab33661bad836175ec2358636633560d25835606cec35511b7f354ee552354c52653532c3e63519f87c3519541b350ec77634c6292334990fd0349661a2348fd589348e95213474ea183437cdec33f51d47
  | 8, 0, 6 => 0x46a2c83d469c834f46925993466c4cf546613692463c678a45e9e9de45dccc4d45d7988145c2cc4b45991ff64552d59c4540e4ed4520ebfd4519f57c44eefae844ee938d44e3d93044982e39443546af44221c4044014fab43b8e5d242ffad2042d686834252fb2d42391f5f420e8cd641e6a86c41d03bff41bf669b413d9bd44131cd79411eaa1c40f68bc940ae127440653eee40649726406475ac4050d222403dd541400b2bce3f9a28783f5d48273f4c0e493f473da13f4306ce3f282ecd3ef827de3e936cda3e90b1373e7f8e113e7f8c7d3e7e385f3e5da76b3e11664c3e0e62413ddc8ade3dd90faf3d9a4e6c3d72e95e3d67accb3d627ab43d569eb9
  | 8, 0, 7 => 0x520c64d851da50e851d8e42651b744f2518c4d5351849b63515b7a8050e66f3450aee77150aa01c8504f8215504d05e4504c646e4ffd856b4ff91ba44fb560004fb251044f7ce81c4f3491e24ed92e994eca08084ec8fed54eb7cd2b4e7e1cef4e1706314e0a7b6e4ddaf9584dc6c7414d801d484d171dca4cc8f7374cb6355f4c2a184f4c22306e4be28b314b1eeec94ac750c94aa3749f4a863bd74a5e18d94a1f2c404a1bf4394a04bea349f7121f49b2ad8e498a43ab497de28c497d5d98497cb53249693eec49676737490ead1848fc4905488cf5824883cb304860f30547fd523947ee514447b12b9a478e9ee3477f08924758ab6d474754fb4701a653
  | 8, 0, 8 => 0x5cbd100a5c83b8d75c64701a5c62630a5c5e82495bc1906f5b7ab6dc5b38b1d45b293b8a5b039c385aa870b95a7381755a72af205a40a70d5a3b9e4f5a2efeef59aacdff597c434d597bf86c596058fb595374a55949aab4593c9b3d58b2688358a1d8fd586406d35859299d584337b157ab91cd57761d4c57635268573ab45556d5e5b556477c6755d0442355b5986255a7dc77559648d2557f489255613e35555c23465467422554609cf0542862ec54148252540a1af553f1aa2753e6db4c53beccc253bbbf2d53ae5b9c5393cb5b5390bd08535e873a5332842b532ddfd552dfe2f452a92718528fea64524ad7fd52442825521b2eb2520ea6b0520e5e7a
  | 8, 0, 9 => 0x688bed2e682e4e8f68109c106805c5e067f8009067dabcfa676a082a675690a36752edc8672df7586678bd6d664f7b3965ded17865c67a11659eaf626586b6a365800aac65561c0b6520a78a65146ca1650fbb6c650c70aa6507b9206469c1726455e440644a5e96642b574f63f0206f638ea1d66334808f632cdfd46329d2d06284c6266274577c6213b42e620eef2061c3525a61bc410c61ad64b061ab997c613b47466131e9bd611de97560d86a1360d091766086997c6012f0585fd1c9f85fc1b7965f6893e25f5111195f43d1925f3f58665ea9d6ca5e90f9725e74fd125e4ae21a5de1ee425ddbcefa5dd4df475d8fa7415d5fea3e5d5770025cff19a9
  | 8, 0, 10 => 0x72b2435e7290327972804eb4725ba5407215bdff71c8590971ad5bc17164b0b8712ee14f70ecdcf270b744b6708ba8a47082cca770472b486fcd3f616fa9472a6f858f716f6f348e6f5623ba6f3e40546f3c570e6eca69386eba773a6eb3a8b46eaed2e46ea3d7556e9b13026e8fd2ea6e6e5f766e6579ef6dfeae696db8f7026daf3c5c6d30e6326d1fff4e6c90e55a6c70d3df6c67fb466c578c9c6c4e04186bfdc3fe6bdb18136bb0ff3d6afb50c16aed829d6acd8a7e6ac494926ab3c6966aaafcbe6aa09a556a8a1ce76a68efca6a5034856a4519606a3c525c6a22e85569f189f569dde92c69b9842769872529694ff0c668f2c18f689576d7689340aa
  | 8, 0, 11 => 0x7c4c8e167c498c377c3e0de67c1d0ec77c18e9b47c0b994a7b9e54b17b8b841f7b72d4967b68e6a77b60aa307b405cb07afdccfd7ad2fa3b7ac363ea7aa942027a9d06c57a4e2f5b79f6311179a7f0d5796c4c647963de37794876427916198278ef4fb678dd7b4e78b65c5c789730f4785e50d4784460f37840ee6777f3ebc277d3b63477bb5b90779f78f777854d2877628da6775cb4c5774b8b3576a91bc176741a7a765cbcf276406ec37637024876331b50761ad40975eff8c975e6f35975d572f475d0367e759509b1755e4136751a0d96750cb53a74fd02477498e45f748e31de73999f3e7393445d7385e1e17384a432737be3b073781e1972b7e39e
  | 8, 0, 12 => 0x8534252d851eac40851c18d984f11ab384cd344b84adf008849d815e84920acf846d1c44844f428083d1bea1836906638341a3de831694b0830f96398306542582f9bb5882cf51f182b9ee1482b73f7882acae5f82a7ee0b827f7b768259b27682279613821e90a481e855ba81c1873f81bad524818177b2815a10048157aa69813fe9e5812dc27480787b698077360a803be6737ff4d7ec7f7b7ef57f71c1cd7f66e1277f6632907f4e319e7f460a747f4176567f167e787ed558357eb197907e634a217e1105d67dc862457dbb6c6a7d9d55fb7d919a2f7d84f1d57d843d4d7d52656c7d4f35ba7d3f3b3f7d3b6d777cf5e2417cf45f6d7cabc28f7c9bd902
  | 8, 0, 13 => 0x8f1fb07a8f0499ce8ecfb2228eb720d78e19ea6b8e0535d48dddddd58dd2ce8e8d1bb56d8d10a0878cd7a6488cd426a08ccedadb8cc2f4f68ca421d58ca3ec308c93b32b8c6ead548c6889448c64ca908c57ad0f8c4827bd8bf7f5398bda69128bcda6738ba8622b8b8c8bc78b84a8218b4666368b35ccd18b1a369d8aefed258ac2e93d8a9c72a58a7f8ede8a77d89a89e88a3e89e7bdd7897b86a4893d667c892666e88901fd3788894d108878de668849eb1188266fdd8770f2058743458e870b56278702017586d51860869bb7eb868088e9865b96c0864ff23586243e4c8618eb288600206885e721cd85deff3c859e7600856be43f8553020885489739
  | 8, 0, 14 => 0x9a6d8ad59a273e379a00492899d608cd99d5b96299bd18c59985dea79940737d98fa2a6798ebd23298e1998a98a979c09803a61a97ff647697a1696a97876b18976d82089719f4169702ad6d96f2c95b96eb215296b0410996a42984967acc889647ffb0963e4c9e95d3cb0f950d868394f14af794e1456594d2006794ca586d9494e3ec9483f7ce9476451593fa54f093f2c81c93b5b41d935998129327de5c92e5325792acb0b39283b3be9277be899237a047923333f092328f11921cd1c891aec62490f0a43990af83a890631af9904ca6759001bf3990016b628ff94e328feb1e708fd220b48fcb96ca8fc82acd8fbbf3538fad1a6f8f655f628f20db66
  | 8, 0, 15 => 0xa841bf25a7d28d36a7b119c1a797c631a6ffec33a6d72df7a6a4e726a52c1430a40c685ca3f1eaf8a366ef7ea3656dc9a363f292a3059841a2d8cdcda2b810c1a2b073bfa29a6939a27778a2a263bca2a234e0a6a2267fc0a20ec490a1e3dccfa1b09ccfa18c4428a17c1074a16f9aa8a150b728a0e658b4a0bad863a0b048b8a0854c57a051e8ad9fdc00389fc3d8ea9fac569e9f7d9ce59f679da79f36f5d99f23bd389f1f736b9efafedb9eca601c9eb3c21b9eabe2049e96d8a89e48e7dd9dbea4bf9da3d8709d98e93d9d94e82b9d6576ff9d613baf9d0c328c9cdca2629ccd50f59c5609e59b9d66f89b9569879b62d7d69b62c8209b48df109afea4f1
  | 8, 1, 0 => 0xb3285238b32158e6b2e4ab56b2b31539b2a1668cb269517ab266b1ccb234b99cb22b7bdab21c2a6db1cf5d5cb1b5c8f8b1b491c9b18e7070b131e852b11938c9b0f5726ab0e5306fb0ce8b8fb0c3434eb0bf5b51b0518e1db038bac5b0251a08afd4c605af934f46af611268af558f78af24d44baf1a24e6af068421ae8df472ae8d46c6ae676768adc4f3d1ada74629ad8cfd08ad730eb2ad21c9d7acec7bcaacbe482dac9d2173ac93d171ac6c3c91ac5b7368ab90793aab8d2616ab2b2719aab3e80caa86ee1aaa3e35e8aa366535aa054542a9f5f3d5a9e5852ba9b875d2a98ac24ca9637789a957277fa915f7e3a903ae3fa8fb831da8abc220a8539c17
  | 8, 1, 1 => 0xbdcf4275bda06320bd9da9abbd7c8c4bbd7208f2bd2ce596bd0019b6bcfeadbabcdd73abbccf6ee5bcc7e076bca6a03dbc8c56edbc482150bc34b42ebc0d505fbbce2428bb98fe18bb907fc8bb6bac35bb576de2bb2870d1bb1f1ce4baff3c3bbade27cebaba0c2eba4f3b00ba283692b9c81901b9c75bb9b9c5c453b9ba3b07b9b7fb25b95d1008b9102685b81fd078b80dcc42b7e0ef73b7c93b5ab7983f19b777bc68b751f87eb7319576b6efa099b6d72508b6b3652cb684263fb6093c20b5f46b9eb5ec4963b5deddffb5d2263fb5c71c57b55ecdc7b551f4f9b512b262b4b08949b42fc9d9b4116476b4021309b3fd06b7b372a881b365e494b35c780e
  | 8, 1, 2 => 0xc875cf5ac83ac4d1c7f1dfa1c7e10007c7d3f799c741b3c4c72fb739c6d16af3c6cf6680c6c97de9c6bab0c3c67fbfa3c62c1a92c62a1927c62616c4c61966e4c5e1a83fc5a244b0c59a62d5c5683abfc4fc7cbdc4f1de3ac4dc1fb4c49b8b14c491e20cc45c0bb1c45a3856c449c9acc4359a00c414ef5dc3d1e387c371a695c30c6accc2e9eb85c2c53a79c2c06fe0c2a720c7c28ceee7c2702fc6c26536bec1ebfaebc1dddd38c18cddb7c14cbec9c137005ac1160341c113061dc10c42f0c0f598e4c0f54532c0c81df8c0bf8460bfb58ea2bf740f69bf592d01bee7962abee26431bed99bc4becde274be98137ebe7831a8be319d8abe074495bdd50fcc
  | 8, 1, 3 => 0xd2e6fce0d2b922f1d2a6088ad27764b4d26f5887d259047ad22c4d23d206525dd204c294d1fdefe7d1f453ead16b7d75d121be80d1030017d0f9110ed0f3ec53d0c442d5d0a0d847d08ece54d0732ae6d05f9618d05cf0edd05cdb88d0508de4d03e5bbbd01a5c9dd011ac4dcfac81c3cf11871ecefdfd6ece97f99ace66578ace430049ce229b60ce18cf20cdf635b5cd48a2c3cd1814d2cd0fb786cd0609a4cca96e10cc870785cc806eeecc626491cc4690ddcc17b2becc0f3ac8cc026795cb85089ccb7950a0cb6d2625caeb435acaa937f8ca45e220ca06168bc9ff203cc9f2ab8ec93f87d0c922bd84c903c7c0c8ce1108c8cacb4ac8c9a722c87b38f2
  | 8, 1, 4 => 0xde9c5baede8e6148de206a28ddf84364dd97097fdd3a4f2ddd1201cedcdff7d4dcaa1be1dca7d2e1dc9c5811dc92a4ffdc10e1c8dbd5e769dbd524a7dbb75705dba4cefddb666b30db26e1ccdac44a84dab0648dda92ddb1da19d323d9fbae88d9fb37fbd9f421b4d9e9427ed9bead33d9a7aceed93226f5d9091fedd8e93240d86e54d6d7c7d879d7ba4fe2d74533b6d733b366d7257ca0d6e13a24d6c6766bd6848e5ad6682ab0d61a6d80d5d94cefd599f90ed57d158dd5766fbcd5480973d5252884d5240358d5210a12d50dd538d4721c6bd41235bfd3fe2a0bd3f49867d3def2dad3d5f83fd3b42067d38dc7e9d34db8ebd32eff1bd3205b90d2f5ebc3
  | 8, 1, 5 => 0xead76f67eabfac5feaad708eea9ef93cea75f0ceea60be1dea3a20eaea397de7e9da2266e98f79afe9784049e93b1471e906f1d9e820ce44e8029714e7c45d61e7ae64b0e787107ee7742531e7552bd5e7504907e7466e61e6dcb133e68d5101e65ec3e2e63b85dfe627e009e60790bfe5bb594de590f946e5700eb2e56085c5e4eca3c1e4ec1d14e4de3da4e4ce9ae2e466dd6ce44e1f80e421a4b2e4180e78e3f42963e3dca68ce3cc779ee35caca2e2ef0a0ce2ba0cbfe2a7803ae2846ce9e25189f6e23ab21fe1eea8f9e110c00ce0f45e4ce0e1438be0e013ade0c46f44e0918de7e07d88fde07449e4dfae7bb6df48d5a3df1d2602def9e882dedeafb7
  | 8, 1, 6 => 0xf505fe05f4e24cd3f4d6ba27f4cbcb93f4505c16f3a9d662f39b169cf323236ff2e5e2f7f29b8a09f2952b09f2856649f1f73dc2f1bb4ad8f1586da5f1510f57f140b158f10c9ccaf0e63fa5f0e20503f0b6ef5df0b66818f06d72c0f066bcdcf017acecf00b1529efef8ad4ef9d5071ef886493ef66ae51ef588117ef2d43f7ef10fd04ef084eaaeeaa3e3bee9c4b5aee7a5644ee5a3eb4ee54f5afee3a3cc0ee365893ee256642ee0eded3ee08b68dede47b51eddfedd0edd7f388ed255372ed17eb5bed1325c0ed03bc69ecfc567decdb0ef7ecb8c3ecec96300dec745618ec419401ec3d5de6ec2a257eec19b6d4ebf2c7f9eb2cf1a2eb042c7feaf38507
  | 8, 1, 7 => 0xfce5c10efcd87ea0fc1e5062fc1dc585fc126c60fc035cf6fbe4c6fefbbf944afb9e7ff8fb516f64fb4cd08cfb3ddff4fb3ba2c5fb36feecfb21d17afad3862cfa977eb8fa55d905fa3c7ba9fa23cc20fa1d745afa13c1d8f9c1bb4df9abd3e7f9794b56f969a393f966e7f0f95dc23cf942f438f94259b4f926f6a7f90a6406f8f43224f8e387c9f8bda9dbf881f9a5f8680b64f8569dd9f83de384f814d5c1f7f73a54f7d17324f7c322f0f79e93aef79603f1f7554521f745f3b4f6f7b81ff6e6f189f6c83320f6c728f1f67790d7f6641cc8f63644b2f62eed25f624c921f61a1b6af5e68b79f5d61f9df5a0ab1cf58b264df539ae45f5262de3f51c1743
  | 8, 1, 8 => 0xffedc968ffe13ef7ffd6274cffcc1d6bffc4ca46ffb954bdffb83c46ff83e03cff63111eff39dd78ff03a08efed345c3fe7e1253fe72dbc0fe68c8affe65f6befe5d207cfde5e553fdbc9e2dfd8d6799fd8d0b82fd5c81fbfd4999bffd1e5140fd093152
  | 9, 0, 0 => 0xfa3c7ba9f7554521f745f3b4f0b6ef5decfc567de7504907e3f42963d9f421b4d9bead33d7c7d879d5d94cefd5766fbcd32eff1bd1fdefe7d121be80d05f9618cf11871eca45e220c49b8b14c0c81df8be074495bc8c56edbaff3c3bb9b7fb25b6d72508afd4c605ad21c9d7ac93d171a8539c17a30598419702ad6d95d3cb0f93f2c81c8ac2e93d7f66e1277b8b841f77d3b6347082cca76d1fff4e5c62630a5b7ab6dc597c434d50aee7714ec8fed546a2c83d4692599344ee938d3f473da13e90b1373d67accb3b58b66c397a255d380fac3e319e1f5f2c7ef51c2a8a4f0c23b82a8f1f54c2731756166a1241de1911aa38350715c4320403650b
  | 10, 0, 0 => 0x93f2c81c
  | _, _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffaaaaaaaa0000000000000000ffffffff000000000000000000000000ffffccccffffcccc0000000000000000ffff0000ffff00000000000000000000ffccffccffccffcc0000000000000000ffaaffaaffaaffaa0000000000000000ff00ff00ff00ff000000000000000000fcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f00000000000000000eeeeeeeeeeeeeeee0000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa00000000000000005f5f5f5f5f5f5f5f000000000000000055ff55ff55ff55ff00000000000000005555ffff5555ffff000000000000000055555555ffffffff0000000000000000555555555555555500000000000000003f3f3f3f3f3f3f3f00000000000000003333ffff3333ffff0000000000000000333333333333333300000000000000000fff0fff0fff0fff00000000000000000f0fffff0f0fffff00000000000000000f0f0f0fffffffff00000000000000000f0f0f0f0f0f0f0f00000000000000000c0c0c0c0c0c0c0c000000000000000000ffffff00ffffff000000000000000000ff00ff00ff00ff00000000000000000000ffffffffffff00000000000000000000ffff0000ffff00000000000000000000cccc0000cccc000000000000000000000f0f00000f0f000000000000000000000000ffffffff
  | 0, 1 => 0xffffffff33333333ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000cccccccc00000000ffffffff000000000000000000000000ffffcccc00000000ffffcccc00000000ffff000000000000ffff000000000000ffccffcc00000000ffccffcc00000000ffaaffaa00000000ffaaffaa00000000ff00ff0000000000ff00ff0000000000fcfcfcfc00000000fcfcfcfc00000000f0f0f0f000000000f0f0f0f000000000eeeeeeee00000000eeeeeeee00000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa000000005f5f5f5f000000005f5f5f5f0000000055ff55ff0000000055ff55ff000000005555ffff000000005555ffff0000000055555555ffffffffffffffff000000005555555500000000ffffffff00000000555555550000000055555555000000003f3f3f3f000000003f3f3f3f0000000033333333ffffffffffffffff00000000333333330000000033333333000000000fff0fff000000000fff0fff000000000f0fffff000000000f0fffff000000000f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000c0c0c0c000000000c0c0c0c0000000000ff00ff0000000000ff00ff000000000000ffff000000000000ffff0000000000000000ffffffffffffffff0000000000000000ffffffffcccccccc
  | 0, 2 => 0xffffffff00000000ffffffff00000000ffff5555ffff0000ffff5555ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000f0f00000f0f00000ffff0000ffff00000000000000000000ffff0000aaaa0000ffff0000aaaa0000ffff000000000000ffff000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000aaaa0000aaaa0000aaaa0000aaaa000055ff000055ff000055ff000055ff0000555500005555000055550000555500003f3f00003f3f00003f3f00003f3f00003333ffffffff00003333ffffffff0000333300003333ffffffffffffffff00003333000033330000ffff0000ffff000033330000333300003f3f00003f3f0000333300003333000033330000333300000fff00000fff00000fff00000fff00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000000000000000000000ff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff00000033000000330000ffff0000ffff00000000ffffffffffffffffffffffff00000000ffffffffffffffff00000000
  | 0, 3 => 0x303030303030303030303030303030300ffffff00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000ffff0000ffff0000ffff0000ffff0000ff00ffffffffff00ff00ffffffffff00ff00ffff00ff0000ff00ffff00ff0000ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff0000000000ff000000ff0000ffff0000ffff000000ff000000ff000000ff000000ff000000f000f000f000f000f000f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa0055ffff0055ffff0055ffff0055ffff005500ff005500ff005500ff005500ff00550055ffffffff00550055ffffffff0055005500550055ffffffffffffffff00550055005500550055005500550055003f003f003f003f003f003f003f003f00330033ffffffff00330033ffffffff0033003300330033ffffffffffffffff00330033003300330033003300330033000f00ff000f00ff000f00ff000f00ff000f000f000f000f000f000f000f000f0000ffffffffffff0000ffffffffffff0000ffffffffffff0000000000000000
  | 0, 4 => 0xf0f0f0fffffffff00000000000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f00000000ffffffff000000000f0f0f0f000000000f0f0f0f000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f00000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f00ff000f00ff000f00ff000f00ff000f000f000f000f000f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a050f050f050f050f050f050f050f050f05050f0f05050f0f05050f0f05050f0f050505050f0f0f0f050505050f0f0f0f05050505050505050f0f0f0f0f0f0f0f0505050505050505050505050505050503030303ffffffff03030303ffffffff030303030f0f0f0f030303030f0f0f0f0303030303030303ffffffffffffffff03030303030303030f0f0f0f0f0f0f0f
  | 0, 5 => 0x33333333333333333f3f3f3f3f3f3f3f33333333333333333333ffff3333ffff3333333333333333333333333333333333333333333333330000000000000000333333330000000033333333000000003333000033330000ffff0000ffff00003333000033330000333300003333000033003300330033003300330033003300303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1515151515151515151515151515151511ff11ff11ff11ff11ff11ff11ff11ff113311331133113311331133113311331111ffff1111ffff1111ffff1111ffff1111333311113333111133331111333311111111ffffffff11111111ffffffff1111111111111111ffffffffffffffff111111111111111111111111111111110fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00000000000000000fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000ff00ff00ff00ff00ff00ff00ff00ff00f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff00000000000000000f0fffff000000000f0fffff000000000f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff
  | 0, 6 => 0x5555555555555555aaaaaaaaaaaaaaaa55555555555555555555555555555555555555555555555500000000000000005555555500000000ffffffff0000000055555555000000005555555500000000555500005555000055550000555500005500ff005500ff005500ff005500ff005500550055005500550055005500550050f050f050f050f050f050f050f050f05050f0f05050f0f05050f0f05050f0f050505050f0f0f0f050505050f0f0f0f05050505050505050f0f0f0f0f0f0f0f05050505050505050505050505050505044cc44cc44cc44cc44cc44cc44cc44cc4444cccc4444cccc4444cccc4444cccc444444444444444444444444444444443f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00000000000000003f3f3f3f000000003f3f3f3f000000003f3f00003f3f00003f3f00003f3f00003f003f003f003f003f003f003f003f003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33ff33ff33ff33ff33ff33ff33ff33ff33cc33cc33cc33cc33cc33cc33cc33cc3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff00000000000000003333cccc3333cccc3333cccc3333cccc33333333ffffffff33333333ffffffff33333333cccccccc33333333cccccccc333333333f3f3f3f333333333f3f3f3f3333333333333333ffffffffffffffff3333333333333333cccccccccccccccc
  | 0, 7 => 0xa0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a000a000a000a000a000a000a000a0009999999999999999999999999999999988888888888888888888888888888888888888888888888800000000000000008888888800000000888888880000000088880000888800008888000088880000880088008800880088008800880088008080808080808080808080808080808077777777777777777777777777777777666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000000000005f5f5f5f000000005f5f5f5f000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff000000000000000055ff55ff0000000055ff55ff0000000055ff000055ff000055ff000055ff000055aa55aa55aa55aa55aa55aa55aa55aa5555ffff5555ffff5555ffff5555ffff5555ffff5555ffff00000000000000005555ffff000000005555ffff000000005555aaaa5555aaaa5555aaaa5555aaaa55555555ffffffff55555555ffffffff55555555ffffffff000000000000000055555555aaaaaaaa55555555aaaaaaaa5555555555555555ffffffffffffffff
  | 0, 8 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa00000000ffffffffffffffffaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa000000000000000000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa0000aaaa0000aaaa5555aaaa5555aaaa5555aaaa5555aaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaa0000ffffffffffffffffaaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa88aa88aa88aa88aa55aa55aa55aa55aa55aa55aa55aa55aa00ffffaa00ffffaa00ffffaa00ffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00aa00aa00ffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a0a0a0ffffffffa0a0a0a0ffffffff
  | 0, 9 => 0xc0c0c0c0c0c0c0c00000000000000000c0c0c0c000000000c0c0c0c000000000c0c00000c0c00000c0c00000c0c00000c000c000c000c000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3333bbbb3333bbbb3333bbbb3333bb33bb33bb33bb33bb33bb33bb33bb33afafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaf0000000000000000afafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf00000000afafafaf00000000afaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0000afaf0000afaf0000afaf0000af0faf0faf0faf0faf0faf0faf0faf0faf00af00af00af00af00af00af00af00aaffaaffaaffaaffaaffaaffaaffaaffaaff00ffaaff00ffaaff00ffaaff00ffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000000000000000aaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 0, 10 => 0xcccc0000cccc0000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000cccc00000000000000000000cccc000000000000cccc000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc880000000000000000cc88cc8800000000cc88cc8800000000cc33cc33cc33cc33cc33cc33cc33cc33cc00ff00cc00ff00cc00ff00cc00ff00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc000000000000000000cc00cc0000000000cc00cc0000000000cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 11 => 0xccccccccccccccccc0c00000c0c00000ccccccccccccccccc000c000c000c000cccccccccccccccc8888888888888888cccccccccccccccc8888888800000000cccccccccccccccc8888000088880000cccccccccccccccc8800880088008800cccccccccccccccc8080808080808080cccccccccccccccc3333333333333333cccccccccccccccc0000000000000000cccccccccccc0000cccccccccccc0000cccccccccc00cc00cccccccccc00cc00ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000ccccccccc0c00000ccccccccc0c00000ccccccccc000c000ccccccccc000c000cccccccc88888888cccccccc88888888cccccccc88888888cccccccc00000000cccccccc888888880000000000000000cccccccc88880000cccccccc88880000cccccccc88008800cccccccc88008800cccccccc80808080cccccccc80808080cccccccc33333333cccccccc33333333cccccccc00000000ffffffff00000000cccccccc00000000cccccccc00000000cccccccc000000000000000000000000cccccc00cccccc00cccccc00cccccc00ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc3333cccc3333cccc3333cccc3333cccc0000cccc0000ffffffffffffffff
  | 0, 12 => 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0dddddddddddddddddddddddddddddddddddddddddddddddd0000000000000000dddddddd00000000dddddddd00000000d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0000000000000000cfcfcfcf00000000cfcfcfcf00000000ccffccffccffccffccffccffccffccffccffccffccffccff0000000000000000ccffccff00000000ccffccff00000000ccff0000ccff0000ccff0000ccff0000ccccffffccccffffccccffffccccffffccccffffccccffff0000ffff0000ffffccccffffccccffff0000000000000000ccccffff00000000ccccffff00000000ccccccccffffffffccccccccffffffffccccccccffffffff0000000000000000ccccccccccccccccffffffffffffffffccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0c0c0c0cccccccccccccccccccccccc00000000ccccccccccccccccccccc0c0ccccc0c0cccccccccccccccccccc0000cccc0000cccccccccccccccccccc000000000000cccccccccccccccccc00cc00cc00cc00cccccccccccccccccc000000cc000000ccccccccccccccccc0c0c0c0c0c0c0c0ccccccccccccccccc0c0c0c000000000
  | 0, 13 => 0xeecceecceecceecceecceecceecceecceecceecceecceecccccccccccccccccceecceecceecceeccaa00aa00aa00aa00eecceecceecceecc0000000000000000eecceecccccccccceecceecccccccccceecceeccaa00aa00eecceeccaa00aa00eecceecc00000000eecceecc00000000eecccccceecccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000000000000000eeaaeeaa00000000eeaaeeaa00000000eeaa0000eeaa0000eeaa0000eeaa0000ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00aa00aa00ee00ee00aa00aa00ececececececececececececececececececececececececa0a0a0a0a0a0a0a0ecececececececec0000000000000000ececececa0a0a0a0ececececa0a0a0a0ecececec00000000ecececec00000000ececccccececccccececccccececcccceccceccceccceccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaeaeac0c0eaeac0c0eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0
  | 0, 14 => 0xf000f000f000f000fffffffffffffffff000f000f000f000f000f000f000f000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f0000000f0000000f0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000eeee0000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0eeeeeeeecccccccceeeeeeeecccccccceeeeeeeeccccccccaaaaaaaa00000000eeeeeeeecccccccc0000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeaaaaaaaa0000000000000000eeeeeeee00000000eeeeeeee00000000eeeeeeee00000000cccccccc00000000eeeeeecceeeeeecceeeeeecceeeeeecceeeecccceeeecccceeeecccceeeecccceeeecccceeeecccceeee0000eeee0000eeeecccceeeecccccccccccccccccccceeeecccceeeeccccaaaa0000aaaa0000eeeecccceeeecccc0000000000000000eeeecccccccccccceeeecccccccccccceeeeccccaaaa0000eeeeccccaaaa0000eeeecccc00000000eeeecccc00000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee0000eeee0000eeee0000eeee0000eeee0000aaaa0000eeee0000aaaa0000
  | 0, 15 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000fffffffffffffffff0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0f000f0f0f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000fffffffff0f00000fffffffff0f00000f0f00000fffffffffffffffff0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff00ff00ff00ff00ff000fffff000fffff000fffff000fffff000f000fffffffff000f000ffffffff
  | 1, 0 => 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0fff0fff0fff0fff0fff0fff0fff0fff0ff00fff0ff00fff0ff00fff0ff00fff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff0000000000000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 1, 1 => 0xfafafafafafaf0f0fafafafafafaf0f0fafafafafaf0faf0fafafafafaf0faf0fafafafaf0f0f0f0fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaafafafafa00000000fafafafa00000000fafafaf0fafafaf0fafafaf0fafafaf0fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaafafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0faf0faf0f0f0f0f0faf0faf0f0f0f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0f0faaafaaafaaafaaafaaafaaafaaafaaafa00fa00fa00fa00fa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f3f3f3f3fffffffff3f3f3f3fffffffff3f3f3f3f3f3f3f3fffffffffffffffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
  | 1, 2 => 0xfcfcfcfcfcfcfcfcfcfc0000fcfc0000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0cccccccc00000000fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcccccccccf0f0f0f000000000fcfcfcfccccccccc0000000000000000fcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000cccccccc00000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccfcfcccccf0f00000f0f00000fcfcccccfcfccccc0000000000000000fcfcccccf0f00000fcfcccccf0f00000fcfccccc00000000fcfccccc00000000fcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccf000f000f000f000fcccfcccfcccfccc0000000000000000fcccfcccf000f000fcccfcccf000f000fcccfccc00000000fcccfccc00000000fc00fc00fc00fc00fc00fc00fc00fc00fafafafafafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0fafafafafafafafafafaf0f0fafaf0f0fafafafafafafafafaf0faf0faf0faf0fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafafafafafafafafa0000000000000000
  | 1, 3 => 0xff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff000000ff00ff00ff000000ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00f000f000ff00ff00f000f000ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff000000ff00ff00ff000000ff00ff00ff0000000000ffffffff00000000ff00ff0000000000ff00ff0000000000ff00ff00000000000000000000000000ff00f000ff00f000ff00f000ff00f000ff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ff00ee00ff00aa00ff00aa00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff000000ff000000ff00aa00ff00aa00ff00aa00ff00aa00ff0000ffff0000ffff0000ffff0000ffff000000ff000000ffffffffffffffffff000000ff000000ff000000ff000000ff000000ff0000000000000000000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefefefefefefefefef0f0f0f0f0f0f0f0fefefefefefefefe0000000000000000fefefefef0f0f0f0fefefefef0f0f0f0fefefefe00000000fefefefe00000000fefe0000fefe0000fefe0000fefe0000fe00fe00fe00fe00fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0
  | 1, 4 => 0xff88ff88ff00ff00ff88ff88ff00ff00ff88ff8800000000ff88ff8800000000ff88ff00ff88ff00ff88ff00ff88ff00ff80ff80ff80ff80ff80ff80ff80ff80ff55ff55ff55ff55ff55ff55ff55ff55ff50ff50ff50ff50ff50ff50ff50ff50ff33ff33ff33ff33ff33ff33ff33ff33ff33ff00ff33ff00ff33ff00ff33ff00ff11ff11ff11ff11ff11ff11ff11ff11ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0000000000000000ff0fff0f00000000ff0fff0f00000000ff00ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ffff0000000000000000ff00ffff00000000ff00ffff00000000ff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff0000000000000000ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00aa00ff00aa00ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00ee00ee00ee00ee00ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff000000000000000000
  | 1, 5 => 0xffccccccffccccccff000000ff000000ffccccccffcccccc0000000000000000ffcccccc00000000ffcccccc00000000ffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffc0ffc0ff00ff00ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa0000ffaa0000ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaa0000000000000000ffaaffaa00000000ffaaffaa00000000ffaaff88ffaaff88ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ffaaff00ff00ff00ffaaff00ff00ff00ffaacc88ffaacc88ffaa0000ffaa0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaa0000ffaa0000ffaa0000ffaa0000ffaa0000aaaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff00ff00ff88ff88ff88ff880000000000000000
  | 1, 6 => 0xfff0fff0fff0fff00000000000000000fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff000000000fff0fff000000000fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ffc0fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff00ff00fff0ff00ff00ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffee0000000000000000ffeeffee00000000ffeeffee00000000ffeeccccffeeccccffaa0000ffaa0000ffee0000ffee0000ffee0000ffee0000ffccffccffccffccffccffccffccffccffccffccffccffccffcc0000ffcc0000ffccffccffccffccff00ff00ff00ff00ffccffccffccffccf0c0f0c0f0c0f0c0ffccffccffccffccccccccccccccccccffccffccffccffcc0000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccf0c0f0c0ffccffccf0c0f0c0ffccffccccccccccffccffccccccccccffccffcccccccccc0000000000000000ffccffcc00000000ffccffcc00000000ffccffcc00000000cccccccc00000000ffccff00ffccff00ffccff00ffccff00ffccccccffccccccffccccccffcccccc
  | 1, 7 => 0xffff0000ffff0000cccc0000cccc0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff00000000ffff0000ffffffff0000ffff00000000000000000000ffff0000ffaa0000ffff0000ffaa0000ffff0000ff000000ffff0000ff000000ffff0000fafa0000ffff0000fafa0000ffff0000f0f00000ffff0000f0f00000ffff0000eeee0000ffff0000eeee0000ffff0000cccc0000ffff0000cccc0000ffff0000aaaa0000ffff0000aaaa0000ffff000000ff0000ffff000000ff0000ffff00000000ffffffff00000000ffffffff000000000000ffffffffffffffffffff000000000000ffff000000000000ffff0000000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcf0f0f0f0f0f0f0f0fffcfffcfffcfffc0000000000000000fffcfffcf0f0f0f0fffcfffcf0f0f0f0fffcfffc00000000fffcfffc00000000fffafffafffafffafffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0fffafffafffafffa0000000000000000fffafffafafafafaf0f0f0f0f0f0f0f0fffafffaf0f0f0f0fffafffaf0f0f0f0fffafffa00000000fffafffa00000000fffaff00fffaff00fffaff00fffaff00fffa0000fffa0000fffa0000fffa0000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 1, 8 => 0xffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffff8888ffff0000ffff8888ffff0000ffff8800ffff8800ffff8800ffff8800ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555ffff5555ffff5555ffff0000ffff0000ffff5050ffff5050ffff5050ffff5050ffff3333ffff3333ffffffffffffffffffff3333ffff3333ffff3333ffff3333ffff3300ffff3300ffff3300ffff3300ffff1111ffff1111ffff1111ffff1111ffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0f0fffff0f0f0000000000000000ffff0f0f00000000ffff0f0f00000000ffff0c0cffff0c0cffff0000ffff0000ffff00ffffff00ffffff00ffffff00ffffff0055ffff0055ffff0055ffff0055ffff0000ffffffffffff0000ffffffffffff0000ffffff00ffff0000ffffff00ffff0000ffff5555ffff0000ffff5555ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffccccffffccccffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000ffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ff000000ff000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000eeee0000eeee0000
  | 1, 9 => 0xffffccccffffcccc0000000000000000ffffccccffff8888ffff0000ffff0000ffffccccffff0000ffffccccffff0000ffffccccffff0000ffff0000ffff0000ffffccccf0f0c0c0ffffccccf0f0c0c0ffffcccceeeeccccffff0000aaaa0000ffffccccccccccccffffccccccccccccffffccccccccccccffff000000000000ffffcccccccccccc0000000000000000ffffccccaaaa8888ffff0000aaaa0000ffffcccc00000000ffffcccc00000000ffffcccc00000000ffff000000000000ffffcccc00000000cccccccc00000000ffffcc88ffffcc88ffff0000ffff0000ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffff0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffff0000ffff0000ffffc0c0ffff0000ffffc0c0ffff0000ffffc000ffffc000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffff0000ffffaa00ffff0000ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa000ffffa000ffffa000ffffa000
  | 1, 10 => 0xfffffa00fffffa00fffffa00fffffa00fffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f000000000fffff0f000000000fffff0c0fffff0c0fffff0c0fffff0c0fffff000fffff000fffff000fffff000fffff000fffff000ffff0000ffff0000fffff000ffff0000fffff000ffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffaaaaffffaaaaffffeeeeffffeeeeffff0000ffff0000ffffeeeeffffeeee0000000000000000ffffeeee00000000ffffeeee00000000ffffeeee00000000ffffaaaa00000000ffffeeccffffeeccffffaa00ffffaa00ffffeeccffffeeccffff0000ffff0000ffffddddffffddddffff0000ffff0000ffffccccffffccccffffccccffffccccffffccccffffccccffffc0c0ffffc0c0ffffccccffffccccffffc0c0ffff0000ffffccccffffccccffffc000ffffc000ffffccccffffccccffff8888ffff0000ffffccccffffccccffff8800ffff8800ffffccccffffccccffff8080ffff8080ffffccccffffccccffff0000ffff0000ffffccccffffccccf0f0c0c0f0f0c0c0ffffccccffffcccccccccccccccccccc
  | 1, 11 => 0xffffffccffffffccffffffccffffffccffffffccffffffccffffff00ffffff00ffffffccffffffccfffff0c0fffff0c0ffffffccffffffccffff0000ffff0000ffffffccffffffcc0000000000000000ffffffccffffccccffff0000ffff0000ffffffcc00000000ffffffcc00000000ffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffaaffffffaa0000000000000000ffffffaa00000000ffffffaa00000000ffffff88ffffff88ffff0000ffff0000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00fffff000fffff000ffffff00ffffff00ffffaa00ffffaa00ffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffff00ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000ffffff00ff00ff00ffffff00ff00ff00ffffff0000000000ffffff0000000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffff0f0fffff0f0fffffcfcfffffcfcffff0000ffff0000fffffcfcfffffcfcf0f0f0f0f0f0f0f0fffffcfcfffffcfc0000000000000000fffffcfcf0f0f0f0fffffcfcf0f0f0f0fffffcfc00000000fffffcfc00000000fffffcccfffffcccfffff000fffff000fffffcccfffffcccffff0000ffff0000fffffafafffffafafffffafafffffafa
  | 1, 12 => 0xffffffff0f0f0f0f0000000000000000ffffffff03030303ffffffff03030303ffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00000000ffffffff00ff00ff0000000000000000ffffffff00ff0000ffffffff00ff0000ffffffff00f000f0ffffffff00f000f0ffffffff00550055ffffffff00550055ffffffff00330033ffffffff00330033ffffffff0000ffffffffffff0000ffffffffffff0000ffff0000000000000000ffffffff0000f0f0ffffffff0000f0f0ffffffff00003333ffffffff00003333ffffffff00000000ffffffffffffffffffffffff00000000fffffffff0f0f0f0ffffffff00000000ffffffff33333333ffffffff00000000ffffffff00000000ffffffff00000000ffffcccc00000000ffffffff00000000ffffaaaa00000000ffffffff00000000ffff000000000000ffffffff00000000ffccffcc00000000ffffffff00000000ffaaffaa00000000ffffffff00000000ff00ff0000000000ffffffff00000000fcfcfcfc00000000ffffffff00000000f0f0f0f000000000ffffffff00000000eeeeeeee00000000ffffffff00000000cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffff000000000f0f0f0f00000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000fffffff0fffffff0fffffff0fffffff0
  | 1, 13 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffaaaaaa00ffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffff00000000ffffffffaaa0aaa0ffffffffaaa0aaa0ffffffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00ffffffff00000000ffffffffaa000000ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff00000000ffffffffa0a00000ffffffffa0a00000ffffffffa000a000ffffffffa000a000ffffffff88888888ffffffff88888888ffffffff88888888ffffffff00000000ffffffff888888880000000000000000ffffffff88880000ffffffff88880000ffffffff88008800ffffffff88008800ffffffff80808080ffffffff80808080ffffffff55555555ffffffff55555555ffffffff50505050ffffffff50505050ffffffff33333333ffffffff33333333ffffffff33333333ffffffff00000000ffffffff33330000ffffffff33330000ffffffff33003300ffffffff33003300ffffffff30303030ffffffff30303030ffffffff22222222ffffffff22222222ffffffff11111111ffffffff11111111ffffffff0f0f0f0fffffffff0f0f0f0f
  | 1, 14 => 0xfffffffff0f0f000fffffffff0f0f000fffffffff0f0c0c0fffffffff0f0c0c0fffffffff0f0c0c0fffffffff0f00000fffffffff0f0a0a0fffffffff0f0a0a0fffffffff0f00000fffffffff0f00000fffffffff0f00000ffffffff00000000fffffffff0c0f0c0fffffffff0c0f0c0fffffffff0a0f0a0fffffffff0a0f0a0fffffffff000f000fffffffff000f000fffffffff000f000ffffffff00000000fffffffff0000000fffffffff0000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeee0000000000000000ffffffffe0e0e0e0ffffffffe0e0e0e0ffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000ffffffffccccccccffff0000cccc0000ffffffffccccccccf0f0f0f0c0c0c0c0ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcccc0000ffffffffcccc0000ffffffffcc00cc00ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff00000000ffffffffc0c00000ffffffffc0c00000ffffffffc000c000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaa0000ffffffffaaaaaaaaffffffffaa00aa00ffffffffaaaaaaaaffffffffa0a0a0a0ffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffff0000aaaa0000
  | 1, 15 => 0xffffffffffccffccffffffffffccffccffffffffffccffcc0000000000000000ffffffffffaaffaaffffffffffaaffaaffffffffffaaffaa0000000000000000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffff000000ffffffffff000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfcf0f0f0f0f0f0f0f0fffffffffcfcfcfc0000000000000000fffffffffafafafafffffffffafafafafffffffffafafafafffffffff0f0f0f0fffffffffafafafaffffffff00000000fffffffffafafafaf0f0f0f0f0f0f0f0fffffffffafafafa0000000000000000fffffffffafaf0f0fffffffffafaf0f0fffffffffafa0000fffffffffafa0000fffffffffaf0faf0fffffffffaf0faf0fffffffffa00fa00fffffffffa00fa00fffffffff3f3f3f3fffffffff3f3f3f3fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f00000fffffffff0f0f0f0fffffffff000f000fffffffff0f0f0f0ffffffffc0c0c0c0fffffffff0f0f0f0ffffffffa0a0a0a0fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fcfcfcfcf0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0fffffffff0f0f0f00000000000000000
  | 2, 0 => 0xffffffffffffffff0f0f00000f0f0000ffffffffffffffff0303030303030303ffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00000000ffffffffffffffff00ff000000ff0000ffffffffffffffff00f000f000f000f0ffffffffffffffff0055005500550055ffffffffffffffff0033003300330033ffffffffffffffff0000ffff0000ffffffffffffffffffff0000f0f00000f0f0ffffffffffffffff0000333300003333ffffffffffffffff00000000ffffffffffffffffffffffff00000000ffff0000ffffffffffffffff00000000ff00ff00ffffffffffffffff00000000f0f0f0f0ffffffffffffffff0000000055555555ffffffffffffffff0000000033333333ffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00fffffffffffff0f0fffffffffffff0f0ffffffffffffccccffffffffffffccccffffffffffffccccffffffffffff0000ffffffffffffccccffff0000ffff0000ffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffff0000ffff0000ffffffffffffaaaa0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffff00000000000000000000fffffffffff0fff0fffffffffff0fff0
  | 2, 1 => 0xffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaaa0a0a0a0ffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaaaa00aaaaaa00ffffffffffffffffaaaaa0a0aaaaa0a0ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa000000000000ffffffffffffffffaaa0aaa0aaa0aaa0ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaa00aa0000000000ffffffffffffffffaa000000aa000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a000000000ffffffffffffffffa0a00000a0a00000ffffffffffffffffa000a000a000a000ffffffffffffffff8888888888888888ffffffffffffffff8888888800000000ffffffffffffffff8888000088880000ffffffffffffffff8800880088008800ffffffffffffffff8080808080808080ffffffffffffffff5555555555555555ffffffffffffffff5555000055550000ffffffffffffffff5050505050505050ffffffffffffffff3333333333333333ffffffffffffffff3333333300000000ffffffffffffffff3333000033330000ffffffffffffffff3300330033003300ffffffffffffffff3030303030303030ffffffffffffffff2222222222222222ffffffffffffffff1111111111111111ffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 2 => 0xfffffffffffffffff3f3f3f3f3f3f3f3fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f00000fffffffffffffffff0f0f0f0f000f000fffffffffffffffff0f0f0f0c0c0c0c0fffffffffffffffff0f0f0f0a0a0a0a0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f0f000f0f0f000fffffffffffffffff0f0c0c0f0f0c0c0fffffffffffffffff0f0a0a0f0f0a0a0fffffffffffffffff0f00000f0f00000fffffffffffffffff0f0000000000000fffffffffffffffff0c0f0c0f0c0f0c0fffffffffffffffff0a0f0a0f0a0f0a0fffffffffffffffff000f000f000f000fffffffffffffffff000f00000000000fffffffffffffffff0000000f0000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffeeee0000eeee0000ffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffccccc0c0ccccc0c0ffffffffffffffffcccc0000cccc0000ffffffffffffffffcccc000000000000ffffffffffffffffcc00cc00cc00cc00ffffffffffffffffcc000000cc000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc0c0c0c000000000ffffffffffffffffc0c00000c0c00000ffffffffffffffffc000c000c000c000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 3 => 0xffffffffffffffffffffaa00ffffaa00ffffffffffffffffffffa0a0ffffa0a0ffffffffffffffffffff3333ffff3333ffffffffffffffffffff0000ffff0000ffffffffffffffffffff0000ff000000ffffffffffffffffffff0000f0f00000ffffffffffffffffffff0000cccc0000ffffffffffffffffffff0000aaaa0000ffffffffffffffffffff000000000000fffffffffffffffffff0fff0fff0fff0fffffffffffffffffff0f0f0fff0f0f0fffffffffffffffffff00000fff00000ffffffffffffffffffccffccffccffccffffffffffffffffffcc0000ffcc0000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffaa0000ffaa0000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffff00f000ff00f000ffffffffffffffffff00aa00ff00aa00ffffffffffffffffff000000ff000000ffffffffffffffffff00000000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffcfcf0f0fcfcf0f0fffffffffffffffffcfc0000fcfc0000fffffffffffffffffafafafafafafafafffffffffffffffffafafafaf0f0f0f0fffffffffffffffffafafafa00000000fffffffffffffffffafaf0f0fafaf0f0fffffffffffffffffafa0000fafa0000fffffffffffffffffaf0faf0faf0faf0fffffffffffffffffa00fa00fa00fa00
  | 2, 4 => 0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffccccccccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffffffffffffffffffff00ffffff00fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0ffff0000fffffffffffffffffffff0f0f0f0f0f0fffffffffffffffffffff0f000000000fffffffffffffffffffff000fffff000ffffffffffffffffffffccccffffccccffffffffffffffffffffc0c0ffffc0c0ffffffffffffffffffffaaaaffffaaaaffffffffffffffffffffaaaaffff0000ffffffffffffffffffffaaaa00000000
  | _, _ => 0
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffdfff6d6be7b0000000000003ffdfff20000400000000000003ff9d7dfff6b7e0000000000003ff1104ffe08220000000000003eedefbfedf77d0000000000003dbdfcffd7fe7b0000000000003c8de82fc1f4110000000000003beddf9fbdef7c000000000000334c9f0d39cf0c0000000000003ffdffffffff7f0000000000002ae9c79bad637c00000000000015347cf4d6be7b0000000000002ef9e3fbef71770000000000002bf997db3f4b6e0000000000002acdefbb29f75d0000000000002ac9830fffff3f0000000000002ac9830b2941040000000000001db578f6d6bc73000000000000151cfff453ff5f00000000000015143864529c030000000000000ff177f2fe3b7f0000000000000cbdeff2c7f77f0000000000000cb160ffffff7f0000000000000cb160f2c6307300000000000008a14092842070000000000000037cfff03fff7f000000000000037017d03e0b6e000000000000000cefbdffff7f000000000000000cefb001f75d0000000000000008c79001635c000000000000000060b00030510000000000000000000dffff3f
  | 0, 1 => 0xdffbffd514386dffffbf000000dffbffc000000dffffbf000000dffbffc0000009ad63bc000000dffbffc0000000000080000000dff35f4000000dff6bbe000000dfe0410000000dfe0822000000dedbbec000000dedf7bd000000dd7bf3c000000dd7febb000000dc1ba08000000dc1f411000000dbdb7e4000000dbdefbc000000d39a7c0000000d39cf0c000000dffbffc000000dffffbf0000009ad31e40000009ad63bc0000004d69f3c0000004d6bebb0000009ef38fc0000009ef71b700000093f25f400000093f4bae000000929bbec000000929f79d00000092920c3ffdffffffff7f00000092920c0000000dffff3f00000092920c000000092941040000004d69e3c0000004d6bcb30000004528e1bffdffffffff7f0000004528e180000004529c030000000fe1dfc0000000fe3bbf0000000c7bbfc0000000c7f7bf0000000c6183c000000dffffbf0000000c6183c0000000c630b3000000084102400000008420b000000003e05f400000003e0bae000000001bbec000000001f79d0000000000003ffdffffffff7f0000000000003ffdfffbad637c
  | 0, 2 => 0x3dfbdfe441000eefbdfe0862003dfb929fbec00eefb929f7dd003dfb001fbeffffffffffffff003dfb001fbefff3104ffe08a2003dfb001fbec00eefb001f7dd003dfb001fbec00e8f0001c78c003dfb001fbec0020000000080003dfb000db2c00eefb000b6d9003dfb000400000eefb0000040003dab001fb2c00eecb001f6d9003d22001fa0800ee82001f4110031d0001a3c000c8f0001c70c003dfb001fbec00eefb001f7dd0028f900171e400ac7900163dc0028f900171e4002000000008000158b0009b2c0046cb000b6d90028f900161e400a87900143cc00287000160c000a8300014104001d2b000da2c00668b000b4d1001502dffbffc004282dffffbf0015020008a0bffdffffffff7f0015020008a0800cefb001f75d0015020008a0800468b000b4510015020008a080042820009401000cfb00059ec00267b00033dd000c2b000582c00260b00030d1000c2b000582c00200000000800000d900001e400cefb001f7dd0000d900001e400007900003cc000000000000000cefb001f75d000000dffbfffffdffffffffff000000dffbfffffdfff20000c0
  | 0, 3 => 0x104406042081841020604210030dffff03ffffc37efff03fffff0dffff03ffffc00200000000800dff2603ffe1837ef8603ffc330dc2dddffbffc37017ddffffff0dc2dddc1ba0837017ddc1f4510dc2dd93f25f437017d93f4bee0dc2dd03e05f7ffdffffffffff0dc2dd03e05f7c8de82fc1f4910dc2dd03e05f437017d03e0bee0dc2dd03e05f400000000000800dc2dd016053437017d0160aea0dc2dd000000037017d00000400dc20403e0413ff1104ffe08220dc20403e041037010403e08220d02d003805c03401700380b0c0dc2dd03e05f437017d03e0bee0980d902c01e426007902c03ec04c28d016053413014d0160aea093dfb029fbec24eefb029f7dd0900d902801e424007902803cc090050dffbffc240030dffffbf09005002800c3ffdffffffff7f09005002800c0240030028010404c20d016043413010d01608e2044204dffbffc110104dffffbf0442040120413ffdffffffff7f0442040120410110104012080200c0dd00601f403007d00603ee00c00d006003403000d00600e2003dfbdfffffc00eefbdffffff003dfbdfffffc0020000000080
  | 0, 4 => 0x32cc2fffffffc002000000008032cc2ff39e7c0cb360ff39cf4c32cc2f6d6de3ccb360f6d6bcf332cc2f2c6583ffffffffffffff32cc2f2c6583f34e9f0d39cf8c32cc2f2c6583ddb778f6d6bcf332cc2f2c6583ccb360f2c630f332cc2f2c6583ccb30042c600a232cc2f2c6583c8a340928420f032cc2f2c6583c002000000008032cc2f2845024cb360f28420f032cc2f2004003ffffff200004032cc2f2004000cb360f200004032c82d2c65034cb340d2c620f232c0042c60010cb10042c60022328c2b2c4582cca360b2c430f1323d222c1fa08c8fe822c1f411320c222c05808c836022c0301132cc2f2c6583ccb360f2c630f322882928450248a340928420f02288292845024002000000008022882920040008a3409200004010c40f0c6183c43060f0c630f322c82d20640348b300d20600e2220c2b200582c88360b20030d12208202c6583c8830002c630b32208202004000cb360f2c6307322082020040008830002000000104406dffbffc410206dffffbf1044060c6183c4102060c630b3104406042081bffdffffffff7f1044060420818cb160f2c63073
  | 0, 5 => 0x5457064528e19db578f6d6bc735457064528e1951cfff453ff5f5457064528e195143864529c035457064528e180000000000000545706000000151438600000005442044520413ff1104ffe0822544204452041151010445208025015024408a09404282440940144130041086011041804108c0054d70f4d69e3d53478f4d6bcf35457064528e195143864529c0332cc2f2c6583ccb360f2c630f3220820200400088300020000000dc2dd03e05f437017d03e0bee04420401204101101040120802003dfb001fbec00eefb001f7dd0015020008a080042820009401000000dffbffc000000dffffbf0000000000003ffdffffffff7f000000000000000000000000003fceff2fe5dfcff377f2fe3bff3fceff2fe5dfc00200000000803fceff2004000ff377f20000403fc2042fe0410ff11042fe08223f0ef22f85dc8fc37722f83b1d36ce2f2d65c3cdb370f2d638f332fdff2c7fbfccbfeff2c7f7ff32fdff2c7fbfc002000000008032fdff2004000cbfeff200004032f1d42c7a3d0cbd8f42c7c72e32dd2f2c6da3ccb768f2c6b4f332cc2fffffffccb360ffffffff
  | 0, 6 => 0xab2870b2960c15367cf4d6be7bab2870b2960c2acb830b294104ab2870b2960c00020000000000ab28702004003ffffff2000040ab28702004002acb8302000000ab0000b280002ac1000b280000a23d22b01fa0a88fe82b01f411a22820b01600288b800b0140008d22d093925c23489709394b0c8931d0929a3c224c8f0929c70c892050d39a7c2248830d39cf0c89205092920c334c9f0d39cf0c89205092920c22488309294104aba8f9b2d61e6aeb879b2d43ecab28f9b2971e6acbc79b2963dcab2870b2960c2acb830b29410476df2f6d6de3ddb778f6d6bcf376df2f6d6de3c002000000008076df2f2004001db778f200004076c2046d60411db11046d60822721d226c0da09c876826c0b411669b29694d6259a7589694acf05dd7df47e8ffd7743ff47e9fef5995db46c8bed6642fb46c97ed547fff453fffd51efff453ffdf547fff453fffc0020000000080546afd45375f551ad7d4536bde545706dffbffd514386dffffbf5457069ad31e55143869ad63bc5457064d69e3d5143864d6bcb35457064528e1bffdffffffff7f5457064528e1aae9c79bad637c
  | 0, 7 => 0x4413804108703ffdffffffff7f44138041087011041c04108e084413804108700000000000000044138000000011041c000000004402004100401100100410080040110040082010040804008400008089084112402044908422f8008089084112402044908422f80080890841124000000000008000808900000000204490000040008000084000002000008400200000000801000000400080201000008000001000000400000208ff7f76f7beedbfdfbb6f7bdd07ff7f76f7beedbfdfbb6f7bdd07bbec7fbef78feefbe3fbef71f7bbec7fbef78fc0020000000080bbec7f2004002efbe3f200004099e45f9ef38fe678e3f9ef71f7afeafdb3f65f6bfb97db3f4beeafeafdb3f65f40020000000080afeafd2004002bfb97d2000040afc204b3e0412bf1104b3e0822a6eaadb1765369bb94db174aeaab3dfbb29fbeeacfefbb29f7ddab3dfbb29fbec0020000000080ab3dfb2004002acfefb2000040ab158bb289b2eac56cbb28b6d9ab2870ffffffeacb830fffffbfab2870ffffffc0020000000080ab28706d6df3eacb8306d6bebbab2870b2960c3fffffffffff7f
  | 0, 8 => 0x54d78f4c09a095347cf4c0b45154d78f41087015347cf4108e4854d78f08411255347cf08422f854d78f92920c15347cf929414454d78f0000003ffdffffffff7f54d78f00000015347cf000004054d78f0000000000000000000054d78f4d69f3d5347cf4d6befb54d7064d69e195347864d6bc3354d3844d687115341c44d68e2a54c28d4d6153553054d4d62afa54c28d4d615355301044d608a254ea744d764d153a9344d7492654c204dffbffd530104dffffbf54c2044d60413ffdffffffff7f54c2044d60413ff1104ffe082254c2044d604115301044d6082254c2044d60410000000000000054c204000000153010400000005417824d09f095047c24d0be1950958b4c49b2d4246cb4c4b6f95915524e89ac96446b24e8b515503dfb4c1fbed40eefb4c1f7dd501502dffbffd404682dffffbf5015024c09a0bffdffffffff7f5015024c09a094046824c0b4115015024c09a080000000000000501502000000140468200000005000004c000014000004c0000044938949497251245c9494aef8661ba0610c7019871c06108e08441380dffbffd1041c0dffffbf
  | 0, 9 => 0x8920d092921c000000000000008920d000000022488700000000890000928000224000092800008020009012002008800901400054d78f4d69f3d5347cf4d6befb54d7064d68e195343864d69c235457064d29e195147864d2bc1376dfaf6d6df3ddb77cf6d6befb76dfaf6d6df3ccb360f2c630f376dfaf6d6df3c002000000008076dfaf2c6583ddb77cf2c630f376dfaf2004001db77cf200004076ce2f6d65c3ddb370f6d638f376c2046d60411db11046d6082272dd2f6c6da3dcb768f6c6b4f3721d226c0da09c876826c0b4115dd7df4fe9ffd7747ff4febfff5dc2dd4fe05f577017d4fe0bee54ffff4d7fffd53efff4d7ffff54ffff4d7fffc002000000008054d78fdffbffd5347cfdffffff54d78fdffbffc000000dffffbf54d78f4d69f3fffdffffffffff54d78f4d69f3d5347cf4d6befb54d78f4d69f3d5347cf00000c054d78f4d69f3d5301044d608a254d78f4d69f3d4046824c0b49154d78f4d69f3d1041c04108e8854d78f4d69f3c02044908422f854d78f4d69f3eac9830b29418454d78f4d69f3c000000000008054d78f4d604115347cf4d60862
  | 0, 10 => 0xab8000bac0002ae9c79bad637cab8000bac0002ae1000bac0020ab8000bac00000000000000000ab80002000002ae10002000000aba8f9bad71e6aebc79bad63fcab28f0ba971c2acbc70ba9631ca2a8a9b8571268abc49b8562f8a2a8a9b8571240020000000080a2a8a920040028abc492000040a66a24b93741299bd04b936812a23d22b81fa0a88fe82b81f411a22820b81700288bc00b816010a22820b8170000020000000000a22820200400288bc002000000a20000b800002881000b80000089a0d99ad31e6268c799ad63fc89a0d99ad31e6248870929438c89a0d992921c2268c79929434c89a0d09ad21c22688709ad432c8920d09a931c2248c709a9631c9964d696b29da658a7696b530f8de2dd93f25f637897d93f4bee8d22d093925c23489709394b0c893dfb929fbee24eefb929f7dd8931d0929a3c224c8f0929c70c8920d0dffbffe248870dffffbf8920d0d39a7c2248870d39cf0c8920d09ad31e62488709ad63bc8920d092921c3ffdffffffff7f8920d092921c334c9f0d39cf0c8920d092921c2ae9c79bad637c8920d092921c2248870929430c
  | 0, 11 => 0xaba8f9bad71e62420009280080aba8f9bad71e600a8009014080aba8f9bad71e402244908422f8aba8f9bad71e402244900000c0aba8f9bad71e402200008400a0aba8f9bad71e40024000802090aba8f9bad71e40020400000288aba8f9bad71e55163864529c83aba8f9bad71e40020000000080aba8f9bac4002aebc79bac0060aba8f9b817002aebc79b816050aba8f9bad71e6aebc79bad63fcaba8f9bad71e6aebc79b2943ccaba8f9b2961c2aebc79b29434caba8f9b2961c2aebc792000040aba8f9b284002aebc79b280040aba8f9b016002aebc79b014040aba8f92845126aebc7928422f8aba8f92845126aebc7920000c0aba8f928451240020000000080aba8f92844002aebc792840060aba8f92805002aebc792802050aba8f92004102aebc792000248aba8f9652ce1aaebc796529c43aba8f92004003ffffff2000040aba8f92004002aebc792000040aba8f920040000020000000000aba820bad7002aebc00bad6030aba0d0bad21c2ae9870bad432cab8089bac1126ae1449bac22f8ab9502bac8a0aae5282bac9421ab8000bac0003ffdffffffff7f
  | 0, 12 => 0xcd33d092921c334c9f0929430ccd22d0d3925c3348970d394b0cc931d0d29a3c324c8f0d29c70caba8f9bad71e6aebc79bad63fcaba8f9bad71e40020000000080aba8f92004002aebc792000040ab28f0b2961c2acb870b29430c8920d092921c2248870929430cbbecffbef79feefbe7fbef73ffbbecffbef79fc0020000000080bbecff2004002efbe7f2000040afeafdbbf75f6bfbd7dbbf6bfeafeafdbbf75f40020000000080afeafd2004002bfbd7d2000040afc204bbe0412bf1104bbe0822abbdfbbadfbeeaefefbbadf7fdabbdfbbadfbec00eefb001f7ddabbdfbbadfbec0020000000080abbdfb2004002aefefb2000040aba8f9ffffffeaebc79fffffffaba8f9ffffffc0020000000080aba8f9bad71e7fffffffffffffaba8f9bad71e6aebc79bad63fcaba8f9bad71e6aebc79b2943ccaba8f9bad71e6aebc7920000c0aba8f9bad71e6aeb870bad43acaba8f9bad71e6ae3000bac00a0aba8f9bad71e6ae30002000080aba8f9bad71e688bc00b816090aba8f9bad71e6883000b800080aba8f9bad71e624a870929438caba8f9bad71e624a8700000080
  | 0, 13 => 0xfbbdfbfedfbefeefefbfedf7fdfbbdfbfedfbeeaebc79bad63fcfbbdfbfedfbed4066824c0b491fbbdfbfedfbec0020000000080fbbdfbbad71e7eefefbbad63fcfbbdfb6c0da0beefefb6c0b451fbbdfb2004003eefefb2000040fba8f9fed71e7eebc79fed63fcf6ffaffd7ff3fdbffcffd7fefbf6ffaffd7ff3c0020000000080f6ffaf2004003dbffcf2000040f6c204fd60413db1104fd60822f23d22fc1fa0bc8fe82fc1f411f23d226c0da0bc8fe826c0b411efbbf9fbdf7e7befdf9fbdeffcefbbf9fbdf7e51061c04108e88efbbf9fbdf7e40020000000080efbbf9610c703befdf96108e48efbbf92004003befdf92000040efaaf9fbd75e7bebd79fbd6bfcebb9f9fadf3e7aefcf9fade7fcddf7dfdffbfff77cfffdffffffddf7dfdffbffe248870929438cddf7dfdffbffd5347cf4d6befbddf7df92921c377cfff929434cddf7df4d69f3f77cfff4d6befbdde2d4dff25d3778974dff4b2eddd78fdfe9f3f7747cfdfebefbd935d2de9bbcb64cef2de9f71dd4f78fdd7bf3f53cfcfdd7fefbcd33d0d39a7c334c9f0d39cf0ccd33d0d39a7c2248870929430c
  | 0, 14 => 0xc03100d01a203ffdffffffff7fc03100d01a20300c880d01c400c03100d01a2000000000000000c03100000000300c8800000000c00000d000003000000d000000fffffffffffffffffffffffffffffffffffffffff3104ffe08a2fffffffffffff34e9f0d39cf8cffffffffffffeaebc79bad63fcffffffffffffd5367cf4d6befbffffffffffffc0020000000080fffffff39e7c3fffffff39cf4cffffffbad71e7ffffffbad63fcffffffbad71e55367cf00000c0ffffffbad71e40020000000080ffffff6d6df3fffffff6d6befbffffff6d6df3eaebc7920000c0ffffff6d6df3c0020000000080ffffff2004003ffffff2000040ffffff2004002aebc792000040ffffffffffffffffffffffffffffeafdfff75f7ffbd7dfff6bfeffeafdfff75f7ff3104ffe08a2ffeafdfff75f6aebc79bad63fcffeafdfff75f55321044d608a2ffeafdfff75f40020000000080ffeafdbad71e7ffbd7dbad63fcffeafd6d64413ffbd7d6d60862ffeafd2004003ffbd7d2000040ffd78fffe9f3fff57cfffebefbffc204ffe0413ff1104ffe0822ffc2046d60413ff11046d60822
  | 0, 15 => 0xcd33d0d01a20334c9f0d01c400cd33d0d39a7c334c9f0d39cf0ccd33d092921c334c9f0929430ccd33d092921c2248870929430ccd33d0410870334c9f04108e08cd33d00c6183f34c9f00c630b3cd33d00000003ffdffffffff7fcd33d0000000334c9f00000000cd33d000000000000000000000cd33d0d39a7c334c9f0d39cf0ccd3300d39a60334c980d39cc00cd33d0d39a7c334c9f0d39cf0ccd22d0d3925c3348970d394b0ccd22d0d3925c3340100d380800cd22d0d3925c2248870929430ccd22d092921c3348970929430ccd1380d3887033441c0d388e08cd0e2bd385c2f34270bd3838d1cd0200dffbfff340100dffffbfcd0200d380403ffdffffffff7fcd0200d380403340100d380800cd0200d3804000000000000000cd020000000033401000000000cd33d0d39a7c334c9f0d39cf0cc931d0d29a3c324c8f0d29c70cc931d0d29a3c2248870929430cc931d092921c324c8f0929430cc920d0d2921c3248870d29430cc43380d11a70310c9c0d11ce08c0f10dd07a23703c88dd07c4e2c03dfbd01fbef00eefbd01f7ddc03100dffbfff00c880dffffbf
  | 1, 0 => 0xdd77d6d7bafdb75cbf6d7bdf0fcd33d0d39a7c334c9f0d39cf0ccdf3ddd3fa7f737c9fdd3fcfeecdc2ddd3e05f737017dd3e0beecd73d4d3ba7d335c9f4d3bcf0ecd3ffbd39ffef34effbd39ffddcd3ffbd39ffef34e9f0d39cf8ccd3ffbd39ffec0020000000080cd37d2d39afcb34cbf2d39df0dcd33d0dffbfff34c9f0dffffbfcd33d0dffbffc000000dffffbfcd33d0dbdb7e734c9f0dbdefbccd33d0d7bafdb34c9f0d7bdf0fcd33d0d39a7c3ffdffffffff7fcd33d0d39a7c3beddf9fbdef7ccd33d0d39a7c375cbf6d7bdf0fcd33d0d39a7c334cffbd39ff5dcd33d0d39a7c334c9f0d39cf0ccd33d0d39a7c334c9f0929430ccd33d0d39a7c334c9f00000000cd33d0d39a7c3348970d394b0ccd33d0d39a7c3340100d380800cd33d0d39a7c324c8f0d29c70ccd33d0d39a7c300c880d01c400cd33d0d39a7c334c9f0d39cf0ccd33d0d39a7c2248870929430ccd33d0d39a7c11041c04108e08cd33d0d39a7c0cb160f2c63073cd33d0d39a7c00000000000000cd33d0d3925c334c9f0d394b0ccd33d0d38040334c9f0d380800cd33d0d29a3c334c9f0d29c70c
  | 1, 1 => 0xddf7dfdffa7d377cfffdffcf6eddf7dfdf9bfcb77cfffdf9ff5dddf7dfd39a7c377cfffd39cf4cddf7dfd39a7c334c9f0d39cf0cddf7df4d69f3f77cfff4d6befbddf7df000000377cfff0000040ddf7d6dffbfdb77cff6dffff3fddf3dddffb7f777c9f4dffcfaeddf3d4dffa7d377c9f4dffcf2eddf3d4dffa7d334c9f0d39cf0cddf3d4d39a7c377c9f4d39cf0cddd78fdfe9f3f7747cfdfebefbddc204dfe0413770104dfe0822dd37d2df9bfcb74cff2df9ff1ddd37d2df9bfcb34c9f0d39cf0cdd37d2d39a7c374cff2d39cf0cdd33d0df9a7c374c9f0df9cf0cd4f78fdd7bf3f53cfcfdd7fefbd03502dc1ba0b40ce82dc1f411cdb3d9dbdb7e736cdf9dbdeffccdb3d9dbdb7e734c9f0d39cf8ccdb3d9d39a7c336cdf9d39cf4ccdb3d0dbda7c336c9f0dbdcf2ccd33d0db9b7c334cdf0db9ef1cef3bf0f39e7c3bcf9f0f39cf0cdd77d6dffbfff75cbf6dffffbfdd77d6d7bafdbffdffffffff7fdd77d6d7bafdb75cbf6d7bdf0fdd77d6d7bafdb34c9f0d39cf0cdd77d6d39a7c375cbf6d39cf0cdd73d4d7ba7d375c9f4d7bcf0edd37d2d79afcb74cbf2d79df0d
  | 1, 2 => 0xefbbf9fbdf7e7be3100fbc08a0efbbf9fbdf7e734e9f0d39cf8cefbbf9fbdf7e6aebc79bad63fcefbbf9fbdf7e40020000000080efbbf9f39e7c3befdf9f39cf4cefbbf9f39e7c2aebc792000040efbbf9bad71e7befdf9bad63fcefbbf9bad71e734e9f00000080efbbf9bad71e40020000000080efbbf92004003befdf92000040efbbf92004002aebc792000040efb3d0fbda7c3bed9f0fbdcf2cefaaf9fbd75e7bebd79fbd6bfcefaaf9fbd75e7342100d380880efaaf9fbd75e40020000000080efaaf9f384403bebd79f380840efaaf92004003bebd792000040ef8200fbc0403be1100fbc0820ef3bf0fb9f7c3bcfdf0fb9ef1cebb9f9fadf3e7aefcf9fade7fcebb9f9fadf3e700e880d01c480ebb9f9fadf3e40020000000080ebb9f9f01e203aefcf9f01c440ebb9f92004003aefcf92000040e23920f81f20388fc80f81e410ddf7dfdffbfff77cfffdffffffddf7dfdffbfff77cfffd39cfccddf7dfdffbfff77c9f4dffcfaeddf7dfdffbfff74cff2df9ff9dddf7dfdffbfff34c9f0d39cf8cddf7dfdffbffd5347cf4d6befbddf7dfdffbffc0000000000080
  | 1, 3 => 0xf23d22fc0da0bc8fe82fc0b411f23d22fc04003c8fe82fc00000f23d22fc1fa0bc8fe82fc1f411f23d22f01e203c8fe82f01c400f23d22fc1fa0bc8fe82fc1f411f23d22b817003c8fe82b816010f23d226c0da0bc8fe826c0b411f23d2223e45f7c8fe8223e0baef23d22201fa0bc8fe82201f411f23d222004003ffffff2000040f23d222004003c8fe822000000f23d2220040000020000000000f23100fc1a203c8d880fc1c400f23d22fc1fa0bc8fe82fc1f411f23d22fc1fa0bc87682fc0b411f22820fc17003c8bc00fc16010f22820fc17003c83000fc00000f21502fc09a0bc85682fc0b411f200d9fc001e7c81079fc003ccf20000fc00003ffdffffffff7ff20000fc00003c81000fc00000f20000fc000000000000000000f200002000003c810002000000fffffffffffffffffffffffffffffffffffffff34e9f0d39cf8cffffffffffffc0020000000080fffffff39e7c3fffffff39cf4cffffff2004003ffffff2000040ffc204ffe0413ff1104ffe0822f23d22fc1fa0bc8fe82fc1f411efbbf9fbdf7e7befdf9fbdeffcefbbf9fbdf7e7bef9f0fbdcfac
  | 1, 4 => 0xf2bdabfc1fa0bcafecbfc1f451f2bdab2004003cafecb2000040f2bd22fc5fa0bcafe82fc5f431f23da2fc1fb0bc8fec2fc1f619fb3d72fe9facbecfeb2fe9f515fb3d72fe9facbecfeb2fe9f515f67f26fd3fe1bd9ff86fd3fc13f67f26fd3fe1bd9ff86fd3fc13f23d22fc1fa0bc8fe82fc1f411f2fd2ffc7fa3fcbfe8ffc7f4f3f2fd2ffc7fa3c0020000000080f2fd2f2004003cbfe8f2000040f23dfbfc1fbefc8fefbfc1f7ddf23dfbfc1fbec00eefb001f7ddf23dfbfc1fbec0020000000080f23dfb2004003c8fefb2000040f23d22fffffffc8fe82fffffbff23d22ffffffc0020000000080f23d22ffffe1bc8fe82ffffc33f23d22fe9facbc8fe82fe9f515f23d22fc1fa0bfffffffffff7ff23d22fc1fa0bc8fe82fc1f411f23d22fc1fa0bc8fe826c0b411f23d22fc1fa0bc8fe822000000f23d22fc1fa0bc87682fc0b411f23d22fc1fa0bc83000fc00000f23d22fc1fa0b00e880d01c400f23d22fc1fa0bc8fe82fc1f411f23d22fc1fa0a88bc00b816010f23d22fc1fa094066824c0b411f23d22fc1fa0837217d03e0b6ef23d22fc1fa080020000000000
  | 1, 5 => 0xfba8f9fed71e7c83000fc00080fba8f9fed71e40020000000080fba8f92004003eebc792000040fb8000fec0003ee1000fec0020fb3df2fe9fbcbecfef2fe9f71dfb3df2fe9fbcbc8fe82fc1f411fb3df2fc1fa0becfef2fc1f411fb3d22fe9fa0becfe82fe9f411f6ffaffd7ff3fdbffcffd7fefbf6ffaffd7ff3fdb3104fd608a2f6ffaffd7ff3fc8fe82fc1f491f6ffaffd7ff3f10e9c0d11ce88f6ffaffd7ff3d5367cf4d6befbf6ffaffd7ff3c0020000000080f6ffaffc1fa0bdbffcffc1f451f6ffaff11e703dbffcff11ce48f6ffaf6d6df3fdbffcf6d6befbf6ffaf6d6df3c0020000000080f6ffaf2004003dbffcf2000040f6ffaffd7ff3fdbff86fd7fcb3f6ff26fd7fe1bdbff86fd7fc33f6ff26fd7fe1bc8fe82fc1f411f6ff26fc1fa0bdbff86fc1f411f6eaadfd77537db3104fd608a2f6d78ffd69f3fdb57cffd6befbf6c204fd60413db1104fd60822f6c2046d60413db11046d60822f63fa2fd1ff0bd8ffc2fd1fe19f63f22fd1fe0bd8ff82fd1fc11f2bdabfc5fb2fcafecbfc5f6f9f2bdabfc5fb2fc8fe82fc1f491f2bdabfc5fb2c0020000000080
  | 1, 6 => 0xff3ff2ff9ffc80020000000000ff3ff2fc1fa0bfcfff2fc1f411ff3ff2f39e7c3fcfff2f39cf0cff3ff2f39e7c334e9f0d39cf0cff3ff22004003fcfff22000000ff3ff2ff9ffcbfcfff2ff9ff1dff3ff2ff9ffcbfcff82ff9fc11ff3f22ff9fe0bfcff82ff9fc11ff3f22ff9fe0bc8fe82fc1f411ff3f22fc1fa0bfcff82fc1f411ff33d0ff9a7c3fcd9f0ff9cf0cff33d0f39a7c3fcd9f0f39cf0cff0200ff80403fc1100ff80800ffffffffffffffffffffffffffffffffffffffc0020000000080ffffff2004003ffffff2000040ffeafdfff75f7db3104fd608a2ffc204ffe0413ff1104ffe0822fbbdfbfedfbefeefefbfedf7fdfbbdfbfedfbefee3000fec00a0fbbdfbfedfbefc8fe82fc1f491fbbdfbfedfbef24e8f0d29c78cfbbdfbfedfbeeaebc79bad63fcfbbdfbfedfbec0020000000080fbbdfbfc1fa0beefefbfc1f451fbbdfbf29e3c3eefefbf29c74cfbbdfbbad71e7eefefbbad63fcfbbdfbbad71e40020000000080fbbdfb2004003eefefb2000040fbbdfb2004002aebc792000040fbbd22fedfa0beefe82fedf431fba8f9fed71e7eebc79fed63fc
  | 1, 7 => 0xffc204ffe0412ae1000bac0020ffc204ffe04115301044d60822ffc204ffe041000cefb001f75dffc204ffe04100000000000000ffc204fd60413ff1104fd60822ffc204fc00003ff1104fc00000ffc204ffe0413ff1104ffe0822ffc204f380403ff1104f380800ffc204ffe0413ff1104ffe0822ffc204bac0003ff1104bac0020ffc2046d60413ff11046d60822ffc20423e0413ff110423e0822ffc204201bbefff1104201f79dffc2042000003ffdffffffff7fffc2042000003ff11042000000ffc20420000000000000000000ffbffbffdffeffefffbffdfffdffbffbffdffef34e9f0d39cf8cffbffbffdffec0020000000080ffbffbf39e7c3fefffbf39cf4cffbffb2004003fefffb2000040fffffffffffffffffffffffffffffffffffffff34e9f0d39cf8cffffffffffffc0020000000080fffffffffffff34e9f0d39cf8cfffffff39e7c3fffffff39cf4cffffff2004003ffffff2000040ffff26ffffe1bffff86ffffc33ffc204ffe0413ff1104ffe0822ff3ff2ff9ffcbfcfff2ff9ff1dff3ff2ff9ffcbc8fe82fc1f411ff3ff2ff9ffcb34e9f0d39cf0c
  | 1, 8 => 0xffc28dffe1537ff154dffe2afaffc28dffe1537ff1104ffe08a2ffc28dffe0413ff154dffe0862ffc204ffe1413ff1504ffe2832ffc284ffe0513ff1144ffe0a2affea74fff64d3ffb934fff4926ffea74fff64d3ff3104ffe0822ffe254fff24d3ff9934fff4926ffd706ffe8e1bffdffffffff7fffd706ffe8e1bff5386ffe9c23ffd706ffe8e1bff5386ffe9c23ffc204ffe0413ff1104ffe0822ffce2fffe5c3fff370fffe38f3ffce2fffe5c3fff3104ffe08a2ffce2fffe5c3c0020000000080ffce2f2004003ff370f2000040ffca2dffe5437ff3104ffe08a2ffc2ddffe05f7ff117dffe0beeffc254ffe04d3ff1134ffe0926ffc204fffbfffff1104fffffbfffc204fffbe1bff1104ffffc33ffc204fff24d3ff1104fff4926ffc204ffe0413ffdffffffff7fffc204ffe0413ff9d7dfff6b7effc204ffe0413ff170fffe3873ffc204ffe0413ff1104ffe0822ffc204ffe0413ff11046d60822ffc204ffe0413ff11042000000ffc204ffe0413db1104fd60822ffc204ffe0413c81000fc00000ffc204ffe0413340100d380800ffc204ffe0413ff1104ffe0822
  | 1, 9 => 0xffeafdfff75f40020000000080ffeafdffe5537ff3104ffe08a2ffeafdffe4413ffbd7dffe0862ffeafdffe4413ff3104ffe0822ffeafdf3965c3ffbd7df394b4cffeafdfff75f7ff31046d608a2ffeafdbad71e7ffbd7dbad63fcffeafdbad71e7ff31042000080ffeafdbad71e40020000000080ffeafd6d65537ff31046d608a2ffeafd2004003ffbd7d2000040ffeafd2004003ff31042000000ffeafd2004002aebc792000040ffeaadfff7537ff3104ffe08a2ffea24fff7413ffbd04fff6832ffea24fff7413ff3104ffe0822ffe2d4fff25d3ff9974fff4b2effe2d4fff25d3ff1104ffe0822ffe2d4ffe0413ff9974ffe0822ffe204fff2413ff9904fff4822ffd78fffe9f3fff57cfffebefbffd78fffe9f3fff1104ffe08a2ffd78fffe9f3d5347cf4d6befbffd78fffe9f3c0000000000080ffd78fffe0413ff57cfffe0862ffd78f6d69f3fff57cf6d6befbffd78f2000003ff57cf2000040ffd706ffe9e1bff5786ffebc33ffd706ffe9e1bff1104ffe0822ffd706ffe0413ff5786ffe0822ffd384ffe8713ff51c4ffe8e2affd304ffe8613ff5184ffe8c22
  | 1, 10 => 0xfff706fffbe1bffdf86ffffc33fff3d4fffa7d3ffdffffffff7ffff3d4fffa7d3ffd9f4fffcf2efff3d4fffa7d3ff1104ffe0822fff3d4fffa7d334c9f0d39cf0cfff3d4fffa7d00000000000000fff3d4ffe0413ffd9f4ffe0822fff3d4f39a7c3ffd9f4f39cf0cfff3d42000003ffd9f42000000fff3d4fffa7d3ffd9f4fffcf2efff304fffa613ffd984fffcc22fff304fffa613ff1104ffe0822fff304ffe0413ffd984ffe0822fffffffffffffffffffffffffffffffffffffffff77cfffebefbfffffffffffffff3104ffe08a2ffffffffffffc0020000000080ffffff2004003ffffff2000040ffffff2004003ff77cf2000040fffffffffffffff7786ffebcb3fffffffffffffff3104ffe08a2ffeafdfff75f7ff3104ffe08a2ffeafdfff75f7ffbd7dfff6bfeffeafdfff75f7ffb974fff4baeffeafdfff75f7ffb974ffe08a2ffeafdfff75f7ffb904fff48a2ffeafdfff75f7ff354dffe08e2ffeafdfff75f7ff3504ffe28b2ffeafdfff75f7ff3144ffe0aaaffeafdfff75f7ff3104ffe08a2ffeafdfff75f734a970d394b8cffeafdfff75f6aebc79bad63fc
  | 1, 11 => 0xfffffffffffffffffffffffffffffffffffffffffff86ffffcb3ffffffffffffffff9f4fffcfaefffffffffffffff3104ffe08a2ffffffffffffc0020000000080fffffffff75f7ff3104ffe08a2ffffff2004003ffffff2000040ffffaffffff3fffffcfffffefbffffaffffff3fff3104ffe08a2ffffaffffff3c0020000000080ffffaf2004003ffffcf2000040ffffaffffff3fff3104ffe08a2ffff26ffffe1bffff86ffffc33ffff26ffffe1bfff984fffcc22ffff26ffffe1bff7786ffebc33ffff26ffffe1bff3104ffe0822ffff26ffffe1bc8fe82fc1f411ffff26ffffe180020000000000ffff26ffe4413ffff86ffe0822ffff26ffe4413ff3104ffe0822ffff26fc1fa0bffff86fc1f411ffff262004003ffff862000000fffbfdffff7f7fffdfdfffeffefffbfdffff7f7fff9f4fffcfaefffbfdffff7f7ff3104ffe08a2fffbfdffff7f734e9f0d39cf8cfffbfdffff7f40020000000080fffbfdf39e7c3fffdfdf39cf4cfffbfd2004003fffdfd2000040fffbfdffff7f7fff984fffcca2fffbfdffff7f7ff3104ffe08a2fff7dffffbfffffdffffffffff
  | 1, 12 => 0xffffff2c6583c0020000000080ffffff242481bffffff2421043ffffff23e45f7ffffff23e0beeffffff23e45f7ffffff20000c0ffffff23e45f40020000000080ffffff23e4413ffffff23e0862ffffff23845c3ffffff2380b4cffffff22840c3ffffff2280144ffffff2124413ffffff2120842ffffff201fbefffffff201f7ddffffff201fbec0020000000080ffffff201e3c3ffffff201c74cffffff200ca0bffffff2009441ffffff2004003fffffffffff7fffffff2004003fffffff39cf4cffffff2004003ffffff6529c43ffffff2004003ffffff2000040ffffff2004003ffbd7d2000040ffffff2004003ff77cf2000040ffffff2004003ff31042000000ffffff2004003eefefb2000040ffffff2004003dbffcf2000040ffffff2004003c8fe822000000ffffff2004003befdf92000040ffffff200400334e9f00000000ffffff2004003ffffff2000040ffffff2004002aebc792000040ffffff20040015367cf0000040ffffff2004000cb360f2000040ffffff2004000002000dffff3fffffff20040000020000000000fffff6fffffdbfffff6fffff3f
  | 1, 13 => 0xffffff6d6df3f34e9f04108e88ffffff6d6df3d5367cf4d6befbffffff6d6df3c0020000000080ffffff6d6de1bffffff6d6bc73ffffff6d6c713ffffff6d68e6affffff6d65537ffffff6d608e2ffffff6d64413ffffff6d60862ffffff6d64413ffffff2000040ffffff6d0df0bffffff6d0be59ffffff6c0da0bffffff6c0b451ffffff6c0da0bffffff2000040ffffff6c04003ffffff6c00040ffffff610c703ffffff6108e48ffffff610c703ffffff2000040ffffff6104403ffffff6100840ffffff600c203ffffff6008440ffffff2845127ffffff28422f8ffffff2845127ffffff20000c0ffffff28451240020000000080ffffff2844003ffffff2840060ffffff2805003ffffff2802050ffffff2004103ffffff2000248ffffffb2960c3ffffffb294144ffffffb2960c3ffffffb294144ffffff652ce1bffffff6529c43ffffff652ce1bffffff2000040ffffff6524413ffffff6520842ffffff640ca0bffffff6409441ffffff610c603ffffff6108c40ffffff652ce1bffffff6529c43ffffff2004003ffffff2000040ffffff2c6583fffffff2c630f3
  | 1, 14 => 0xfffffff39e603fffffff39cc40fffffff3965c3fffffff394b4cfffffff3965c3fffffff380840fffffff38c703fffffff388e48fffffff384403fffffff380840fffffff384403ffffff2000040fffffff29e3c3fffffff29c74cfffffff11e703fffffff11ce48fffffff01e203fffffff01c440fffffff01e203ffffff2000040fffffff004003fffffff000040ffffffffffffffffffffffffffffffffffffffc0020000000080fffffff39e7c3fffffff39cf4cffffffbad71e7ffffffbad63fcffffffbad71e7ffffff20000c0ffffffbad71e7ff3104bac00a0ffffffbad71e734e9f0929438cffffffbad71e6aebc79bad63fcffffffbad71e40020000000080ffffffbac4003ffffffbac0060ffffffb817003ffffffb816050ffffffb2961c3ffffffb29434cffffffb2961c3ffffff2000040ffffffb284003ffffffb280040ffffffb016003ffffffb014040ffffff6d6df3fffffff6d6befbffffff6d6df3fffffff6d608e2ffffff6d6df3fffffff6c0b4d1ffffff6d6df3fffffff6108ec8ffffff6d6df3fffffff20000c0ffffff6d6df3fff31046d608a2
  | 1, 15 => 0xfffffffedfbeffffffffedf7fdfffffffedfbec0020000000080fffffffd7ff3ffffffffd7fefbfffffffd7ff3c0020000000080fffffffc1fa0bfffffffc1f451fffffffc1fa0bffffff2000040fffffffc1fa0bc8fe82fc1f411fffffffc1fa080020000000000fffffffc04003fffffffc00040fffffffbdf7e7fffffffbdeffcfffffffbdf7e734e9f0d39cf8cfffffffbdf7e40020000000080ffffffffffffffffffffffffffffffffffffffffffffff39cfccfffffffffffffffffff20000c0fffffffffffff34e9f0d39cf8cffffffffffffc0020000000080fffffffffe7d3fffffffffcf6effffffffe4413ffffffffe0862ffffffff9ffcbffffffff9ff5dfffffffc1fa0bfffffffc1f451fffffff7befdbfffffff7bdf4ffffffff39e7c3fffffff39cf4cfffffff39e7c3fffffff380840fffffff39e7c3fffffff01c440fffffff39e7c3ffffffb29434cfffffff39e7c3ffffff6108e48fffffff39e7c3ffffff2000040fffffff39e7c3befdf9f39cf4cfffffff39e7c334e9f0d39cf0cfffffff39e7c2aebc79b29434cfffffff39e7c00020000000000
  | 2, 0 => 0xffffffffffffccb30042c600a2ffffffffffffc4122060421083ffffffffffffc37217d03e0beeffffffffffffc37217d00000c0ffffffffffffc37210403e08a2ffffffffffffc3421700380b8cffffffffffffc2420300280184ffffffffffffc1121040120882ffffffffffffc00eefb001f7ddffffffffffffc00e8f0001c78cffffffffffffc0062820009481ffffffffffffc002000dffffbfffffffffffffc002000dfe08a2ffffffffffffc002000dc1f491ffffffffffffc002000d39cf8cffffffffffffc0020009294184ffffffffffffc0020004529c83ffffffffffffc0020000000080ffffffffffe1bffffffffffc73fffffffffe7d3fffffffffcf6efffffffff75f7fffffffff6bfefffffffff75f7ffffffffe08e2fffffffff75f7ff3104ffe08a2fffffffff75f40020000000080ffffffffedf3fffffffffebefbffffffffedf3fff3104ffe08a2ffffffffedf3c0020000000080ffffffffe4413ffffffffe0862ffffffffe4413ffffff2000040ffffffffe4413ff3104ffe0822ffffffffe44100020000000000ffffffff9ffcbffffffff9ff5d
  | 2, 1 => 0xffffffffffffd5367cf4d608e2ffffffffffffd5367cf4c0b4d1ffffffffffffd5367cf4108ec8ffffffffffffd5367cf00000c0ffffffffffffd5367864d6bcb3ffffffffffffd5361c44d68eaaffffffffffffd5321044d608a2ffffffffffffd5321040000080ffffffffffffd5067c24d0be99ffffffffffffd4066824c0b491ffffffffffffd4066820000080ffffffffffffd4020004c00080ffffffffffffd1061c04108e88ffffffffffffd1061c00000080ffffffffffffd1021004100880ffffffffffffd0060804008480ffffffffffffc02244908422f8ffffffffffffc02244900000c0ffffffffffffc02200008400a0ffffffffffffc0024000802090ffffffffffffc0020400000288ffffffffffffeacb830b294184ffffffffffffeac3000b280080ffffffffffffe24a8309294184ffffffffffffd5163864529c83ffffffffffffd5163860000080ffffffffffffd5121044520882ffffffffffffd4062824409481ffffffffffffd1061804108c80ffffffffffffd5163864529c83ffffffffffffc0020000000080ffffffffffffccb360f2c630f3
  | 2, 2 => 0xfffffffffffff75ebf6d7bdf8ffffffffffffff34e9f0d39cf8cfffffffffffff34e9f0d380880fffffffffffff34e9f0d01c480fffffffffffff34e9f0929438cfffffffffffff34e9f04108e88fffffffffffff34e9f00000080fffffffffffff34e980d39cc80fffffffffffff34a970d394b8cfffffffffffff3461c0d388e88fffffffffffff342100d380880fffffffffffff3421000000080fffffffffffff24e8f0d29c78cfffffffffffff10e9c0d11ce88fffffffffffff00e880d01c480fffffffffffff00e8800000080fffffffffffff002000d000080fffffffffffffffffffffffffffffffffffffffff3104ffe08a2fffffffffffff34e9f0d39cf8cffffffffffffeaebc79bad63fcffffffffffffeaebc7920000c0ffffffffffffeaeb870bad43acffffffffffffeae3000bac00a0ffffffffffffeae30002000080ffffffffffffe88bc00b816090ffffffffffffe883000b800080ffffffffffffe24a870929438cffffffffffffe24a8700000080ffffffffffffe2420009280080ffffffffffffe00a8009014080ffffffffffffd5367cf4d6befb
  | 2, 3 => 0xfffffffffffffff7786ffebcb3fffffffffffffff71c4ffe8eaafffffffffffffff7386ffe9ca3fffffffffffffff3104ffe08a2fffffffffffffff3104fc00080fffffffffffffff3104f380880fffffffffffffff3104bac00a0fffffffffffffff31046d608a2fffffffffffffff31042000080ffffffffffffffcfff2ff9ff9dffffffffffffffcf9f0ff9cf8cffffffffffffffc3100ff80880fffffffffffffeefefbfedf7fdfffffffffffffee3000fec00a0fffffffffffffdbffcffd7fefbfffffffffffffdb3104fd608a2fffffffffffffc8fe82fc1f491fffffffffffffc8fe822000080fffffffffffffc8f880fc1c480fffffffffffffc87682fc0b491fffffffffffffc83000fc00080fffffffffffffc830002000080fffffffffffffbefdf9fbdeffcfffffffffffffbef9f0fbdcfacfffffffffffffbe3100fbc08a0fffffffffffff77efffdfffffffffffffffffff77efffd39cfccfffffffffffff77efff00000c0fffffffffffff77e9f4dffcfaefffffffffffff772104dfe08a2fffffffffffff74eff2df9ff9dfffffffffffff40ee82dc1f491
  | 2, 4 => 0xfffffffffffffffffffffe08e2ffffffffffffffffffffc1f4d1ffffffffffffffffffff39cfccfffffffffffffffffffbad63fcfffffffffffffffffff6d6befbfffffffffffffffffff20000c0fffffffffffffffff86ffffcb3ffffffffffffffff9f4fffcfaeffffffffffffffff9f4ffe08a2ffffffffffffffff9f4f39cf8cffffffffffffffff9f42000080ffffffffffffffff984fffcca2fffffffffffffffbd7dfff6bfefffffffffffffffb974fff4baefffffffffffffff77cfffebefbfffffffffffffff77cfffe08e2fffffffffffffff77cf20000c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff0000efb0000000000003ffffff00000000000000000003ff3c18ffe60fc0000000000003ff0000ffe00000000000000003cefe18fcdf0fc0000000000003c0ffc7fc1fefb0000000000003c0fe00fc1f00000000000000033efdf8fbdeffc000000000000330c1e0c318f0000000000000000e3ddf38c6eff00000000000000e3c1838c60fc00000000000000001c70000efb0000000000003fffe3fffff1ff0000000000003fffffffffffff0000000000003fffffffffffff0000000000003fffe38fffffff0000000000003fffe38ffff1040000000000003fffffffffffff0000000000003f1ffffc73ffff0000000000003f1c3e7c739f030000000000000ff3fff3fe7fff0000000000000cfffff3cfffff0000000000000cf3e1ffffffff0000000000000cf3e1f3ce70ff00000000000000e3c1838c60fc00000000000003fffff03fffff00000000000003f01ff03e0fff000000000000000fffffffffff000000000000000ffff001ffff0000000000000003c1800060fc0000000000000003e1f00070ff0000000000000000000fffffff
  | 0, 1 => 0xffffffff1c3e7fffffff000000ffffffc000000fffffff000000ffffffc00000038c60fc000000ffffffc0000000000000000000ffe7060000000ffe60fc000000ffe0000000000ffe0000000000fcdf860000000fcdf0fc000000fc1ff1c000000fc1fefb000000fc1f800000000fc1f000000000fbdf7e0000000fbdeffc000000c318780000000c318f0000000038c777c00000038c6eff00000038c706000000038c60fc000000000071c0000000000efb000000ffff8fc000000ffff1ff000000ffffffc000000fffffff000000ffffffc000000fffffff000000ffff8e3fffffffffffff000000ffff8e0000000fffffff000000ffff8e0000000ffff104000000ffffffc000000fffffff000000c738f9ffffffffffffff000000c738f9c000000c739f030000003fe7ffc0000003fe7fff0000003cffffc0000003cfffff0000003ce787c000000fffffff0000003ce787c0000003ce70ff00000038c706000000038c60fc00000003e07fc00000003e0fff000000001fffc000000001ffff0000000000003fffffffffffff0000000000003ffffff38c60fc
  | 0, 2 => 0x3fffffe000000ffffffe0000003fffffffffc00fffffffffff003fff001fffffffffffffffff003fff001ffffff0000ffe0000003fff001fffc00ffff001ffff003fff001fffc00c1e00018f00003fff001fffc0000000000000003fff000071c00ffff0000efb003fff000000000ffff0000000003f87001ff1c00ffc7001fefb003c00001f80000fe00001f0000033c0001878000c1e00018f000003bf000777c003ddf0006eff0000380007060003c1800060fc00003800070600000000000000000387000071c0001c70000efb003fff001fffc00ffff001ffff003c78001f8e000fe38001f104003fff001fffc00ffff001ffff003fc7ffffffc00c3e7fffffff003fc70018f9ffffffffffffff003fc70018f9c00ffff001ffff003fc70018f9c00ffff001ffff003fc70018f9c00c3e70019f03000fff0007ffc003fff0007fff000c3f000787c003e1f00070ff000c3f000787c00000000000000003ff00007fc00ffff001ffff0003ff00007fc0001ff0000fff0003c7000079c00ffff001ffff000000ffffffffffffffffffff000000fffffffffffff0000000
  | 0, 3 => 0x304c07042081cc1020704210030fffff03ffffc3fffff03fffff0fffff03ffffc00000000000000ffc0003ff8003ffe0003ff0000fc3ffffffffc3f01fffffffff0fc3fffc1f8003f01fffc1f0000fc3ffffffffc3f01fffffffff0fc3ff03e07fffffffffffffff0fc3ff03e07ffc0fe00fc1f0000fc3ff03e07fc3f01ff03e0fff0fc3ff03e07fc00000000000000fc3ff000071c3f01ff0000efb0fc3ff00000003f01ff00000000fc00003e0003ff0000ffe00000fc00003e00003f000003e00000c03c003007803001e00300f000383bf00c077c0e01df00c0eff03803800c00600e001800c00fc000387000071c0001c70000efb0fffff03ffffc3fffff03fffff0fc3ff03e07fc3f01ff03e0fff0fc078ffffffc3f0038fffffff0fc07803e00e3fffffffffffff0fc07803e00e03f003803e01040fc3ff03e07fc3f01ff03e0fff0c43c7ffffffc3101e7fffffff0c43c7032079ffffffffffffff0c43c7032079c3101e70320f0303c3ff00e07fc0f01ff00e0fff03c03f00e007c0f001f00e00ff003fffffffffc00fffffffffff003fffffffffc0000000000000
  | 0, 4 => 0x33cc3fffffffc000000000000033cc3fc318780cf3e1fc318f0033cc3fffffffccf3e1ffffffff33cc3f3ce787ffffffffffffff33cc3f3ce787f30c1e0c318f0033cc3f3ce787ffffffffffffff33cc3f3ce787ccf3e1f3ce70ff33cc3f3ce787ccf00003ce000033cc3f3ce787c0e3c1838c60fc33cc3f3ce787c000000000000033cc3f38c7060cf3e1f38c60fc33cc3f0000003ffffff000000033cc3f0000000cf3e1f000000033c0383ce7060cf3c183ce60fc33c0003ce0000cf00003ce0000338c383cc7860ce3e183cc70fc303c003c1f800c0fe003c1f000300c003c07800c03e003c0700003803f38c707c0e3c1f38c60ff03803838c70600e3c1838c60fc03803838c7060000000000000003803800000000e3c180000000000007000001c00000700000fb33cc3f3ce787ccf3e1f3ce70ff33cc3f3ce787ccf3e1f3ce70ff33cc383ce787ccf3e183ce70ff33cc383ce7860cf3e1f3ce70ff33cc383ce7860cf3e183ce7004304c07ffffffcc10207fffffff304c073ce787cc102073ce70ff304c07042081ffffffffffffff304c07042081ccf3e1f3ce70ff
  | 0, 5 => 0xfc7fc7c738f9fffffffffffffffc7fc7c738f9ff1ffffc73fffffc7fc7c738f9ff1c3e7c739f03fc7fc7c738f9c0000000000000fc7fc70000003f1c3e70000000fc4000c720003ff0000ffe0000fc4000c720003f10000c720000f03c00c418803c0c200c419000cc33c0c31878330c1e0c318f00000387000071c0001c70000efb000387000071c0001c70000e03fffc7fffff8fffffe3fffff1fffffc78ffff8e3fffe38ffff104ffffffc7f8fffffc3ffc7f9ffffc7fc7c738f9ff1c3e7c739f03fc7fffc73fffff1ffffc73fffffc7fc7c738f9ff1c3e7c739f03fc7c40ffffffff1c220ffffffffc7c40c738883ffffffffffffffc7c40c738883f1c220c7391003fcfff3fe7ffcff3fff3fe7fff3fcfff3fe7ffc00000000000003fcfff0000000ff3fff00000003fc0003fe0000ff00003fe00003c0fc03f07f80f03fe03f07f003fcfff3fe7ffcff3fff3fe7fff33ffff3cffffccfffff3cfffff33ffff3cffffc000000000000033ffff0000000cfffff000000033f3c03cf8780cfc1e03cf8f0033ffff3cffffccfffff3cfffff33cc3fffffffccf3e1ffffffff
  | 0, 6 => 0xfffc78ffff8e00001c70000efbfffc78ffff8e3fffe38ffff104fffc78ffff8e00000000000000fffc780000003ffffff0000000fffc780000003fffe380000000ffc000ffe0003ff0000ffe0000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc3040c31878330c020c318f00cc3040c31808330c1e0c318f00cc3040c31808330c020c31810003803838c70600e3c1838c60fc03803838c70600e3c1838c60fc03803838c70600e3c1838c6004ffffffffffffffffffffffffffffffffffffffc0000000000000ffffff0000003ffffff0000000ffc000ffe0003ff0000ffe0000f03c00fc1f803c0fe00fc1f000cfb3f8fbdf7e33efdf8fbdeffcffffffc7f8fffffc3ffc7f9ffff3bc38c4d8863cec218c4d90fcfc7fffc73fffff1ffffc73fffffc7fffc73fffc0000000000000fc4038c727063f13c18c7260fcfc7fc7ffffffff1c3e7ffffffffc7fc738c7063f1c3e738c60fcfc7fc7ffffffff1c3e7ffffffffc7fc7c738f9fffffffffffffffc7fc7c738f9c0e3c1838c60fc
  | 0, 7 => 0x3800000703fffffffffffff00038000007000001c00000e000003800000700000000000000000038000000000001c000000000000000000000000000000000000000000000000000000000000fc7c40c738883f1c220c7391f8000000000000000000000000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff070383bf38c777c0e3ddf38c6e07fffc7fffff8fffffe3fffff1fffffc7fffff8fc0000000000000fffc7f0000003fffe3f0000000cc3047c31809f30c027c3181fbffffffffffffffffffffffffffffffffffffffc0000000000000ffffff0000003ffffff0000000ffc000ffe0003ff0000ffe0000f03f87fc1ff1fc0ffc7fc1fefbffffffffffffffffffffffffffffffffffffffc0000000000000ffffff0000003ffffff0000000ffc387ffe071fff01c7ffe0efbfffc78ffffffffffe38ffffffffffc78ffffffc0000000000000fffc78000071ffffe380000efbfffc78ffff8e3fffffffffffff
  | 0, 8 => 0x38700000000001c7000000000038700007000001c70000e0000038700000000001c700000f8000387ffff8e00001c7ffff1040003870000003fffffffffffff00038700000000001c7000000000038700000000000000000000000000000000000000000000f80000000000000000000000000000038000007000001c00000e00000000000000000000000000f800000000000000000000000000003c78001f8e000fe38001f104000000ffffffc000000fffffff0000000000003fffffffffffff0000000000003ff0000ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000007000001c00000e00000000000000000000000000f80fc07803e00e03f003803e0104003fff001fffc00ffff001ffff000000ffffffc000000fffffff0000000000003fffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000007000001c00000ef833cfb83ce7f60cf3fd83ce7e04000380ffffffc0001c0fffffff
  | 0, 9 => 0xfc7fc7c738f9ff1c3e7c739ffbfc7fc7c738f9ff1c3e7c739f03fc7fc7c738f9ff1c3e7c739f0333cfbf3ce7f7ccf3fdf3ce7eff33cfbf3ce7f7ccf3e1f3ce70ff33cfbf3ce7f7c000000000000033cfbf3ce787ccf3fdf3ce70ff33cfbf0000000cf3fdf000000033cc3f3ce787ccf3e1f3ce70ff33c0003ce0000cf00003ce000033cc3f3ce787ccf3e1f3ce70ff300c003c07800c03e003c070000fc3ff03e07fc3f01ff03e0fff0fc3ff03e07fc3f01ff03e0fff003fff001fffc00ffff001ffff003fff001fffc0000000000000000387ffffffc0001c7fffffff000387ffffffc000000fffffff000387000071ffffffffffffff000387000071c0001c70000efb000387000071c0001c70000000000387000071c0000000000000000387000071c0000000000000000387000071c0001c00000e00000387000071c00000000000f8000387000071ffffe38ffff104000387000071c000000000000000038700000000001c70000000
  | 0, 10 => 0x3800038c00000e3c1838c60fc03800038c00000e000038c000003800038c0000000000000000003800000000000e000000000000000003807000003c0038060f80000003807000003c0038060000000003807000003c0038060f8000000380700000000000000000000000000000003c0000000000c43c73b2779c313de73b26f03003c00381f80000fe00381f0000000003807000003c003806000000000380700000000000000000000000000000003c00000000000000038000000000003800000000000000000000000000000f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304c07042081cc1020704210030fc3ff03e07fc3f01ff03e0fff0c03c003007803001e00300f00003fff001fffc00ffff001ffff0033c0001878000c1e00018f00000000ffffffc000000fffffff000000c318780000000c318f0000000038c706000000038c60fc0000000000003fffffffffffff000000000000330c1e0c318f0000000000000000e3c1838c60fc00000000000000000000000000
  | 0, 11 => 0x3803838c7060000000000000003803838c7060000000000000003803838c706000000000000f803803838c7060000000000000003803838c7060000000000000003803838c7060000000000000003803838c7060000000000000003803838c7063f1c3e7c739f0303803838c7060000000000000003803838c00000e3c1838c000003803838070000e3c18380600003803800000000e3c1800000f803803800000000e3c18000000003803800000000e3c18000000003803800000000e3c18000000003803800000000e3c18000000003803800000000e3c18000000003803800000000e3c1800000f803803800000000e3c1800000000380380000000000000000000003803800000000e3c18000000003803800000000e3c18000000003803800000000e3c180000000038038c738f9c0e3c18c739f030380380000003ffffff000000003803800000000e3c1800000000380380000000000000000000003800038c70000e3c0038c600003800038c00000e000038c000003800038c00000e000038c00f803bfc738d8f9c0ec3e738d9f0303800038c0003fffffffffffff
  | 0, 12 => 0x38000000000001c000000000000000000000000000000000000000000000000000000000000fffc78ffff8e3fffe38ffff1fcfffc78ffff8e00000000000000fffc780000003fffe380000000fffc78ffff8e3fffe38ffff104cc3040c31808330c020c31810033cc3f3ce787ccf3e1f3ce70ff33cc3f3ce787c000000000000033cc3f0000000cf3e1f00000000fc3ff3be77fc3f3dff3be6fff0fc3ff3be77fc00000000000000fc3ff00000003f3dff00000000fc0003be00003f00003be000003bfff38dfffc0effff38dffff03bfff38dfffc00ffff001ffff03bfff38dfffc000000000000003bfff00000000effff0000000038038ffffffc0e3c18fffffff038038ffffffc000000000000003803838c7063fffffffffffff03803838c70600e3c1838c60fc03803838c70600e3c18000000003803838c70600e3c18000000003803838c70600e000038c000003803838c70600e000038c000003803838c70600e0000000000003803838c7060003c00380600003803838c7060000000380000003803838c7060000000000000003803838c70600000000000000
  | 0, 13 => 0x3803838c70600e3c1838c60fc03803838c70600e3c1838c60fc03803838c7060000000000000003803838c7060000000000000003803838c70600e3c1838c60fc03803800000000e3c18000000003803800000000e3c18000000003803838c70600e3c1838c60fc000387380771c003dc73806efb000387380771c00000000000000003870000000003dc70000000000000380000000000038000000000003807000003c0038060000000000000000003c0000000000383b838c77600e3dd838c6efc0383b838c77600001c00000e000383b838c776000000000000000383b800007000e3dd80000e000383b800000000e3dd8000000003803838c70600e3c1838c60fc03803838c70600e3c1838c60fc000387000071c0001c70000efb000387000071c0000000000000000387000071c0001c70000efb00038700000000001c70000000000387000071c0001c70000efb00000000000000000000000000000387000071c0001c70000efb00000000000000000000000000000387000071c0001c70000efb00038000007000001c00000e0000038000007000000000000000
  | 0, 14 => 0xc03000c018003fffffffffffffc03000c01800300c000c018000c03000c0180000000000000000c03000000000300c0000000000c00000c000003000000c0000000383bf38c777c0e3ddf38c6eff0383bf38c777c0e000038c00000383bf38c777c0001c00000e000383bf38c777c0e3c1838c60fc0383bf38c777c0001c70000efb0383bf38c777c00000000000000383bf00007000e3ddf0000e000383bf38c70600e3ddf38c60fc0383bf38c70600001c700000000383bf38c706000000000000000383bf000071c0e3ddf0000efb0383bf000071c0e3c1800000000383bf000071c00000000000000383bf00000000e3ddf00000000383bf00000000e3c18000000003803838c70600e3c1838c60fc03803838c70600e3c1838c60fc03803838c70600e000038c000003803838c70600e3c1838c60fc03803838c7060000000000000003803838c7060000000000000003803838c70600e3c1838c60fc03803800000000e3c18000000003803800000000e3c18000000003838738c071c0e01c738c0efb03800038c00000e000038c000003800000000000e00000000000
  | 0, 15 => 0xcc33c0c01800330c1e0c018000cc33c0000070330c1e00000e00cc33c0000000330c1e00000000cc33c000000000000000000000cc33c0000070330c1e00000e00cc33c03ce787f30c1e03ce70ffcc33c00000003fffffffffffffcc33c0000000330c1e00000000cc33c000000000000000000000cc3000c31800330c000c318000cc3000c31800330c000c318000cc0380c3007033001c0c300e00cc0000c300003300000c300000cc0000c300003300000c300000cc0000c3000000000000000000cc000000000033000000000000cc0380c3007033001c0c300e00cc0c3fc30787f303e1fc3070ffcc0000fffffff300000fffffffcc0000c300003fffffffffffffcc0000c300003300000c300000cc0000c3000000000000000000cc000000000033000000000000c03380c01870300c1c0c018e00c03000c01800300c000c018000c03000c0180000000000000000c03000000000300c0000000000c00000c000003000000c000000c03380c01870300c1c0c018e00c3f03fc0f807f0fc01fc0f80ffc03fffc01ffff00ffffc01ffffc03000fffffff00c000fffffff
  | 1, 0 => 0xcc33c7c31879f30c1e7c318f03fc7fc0c738f83f1c3e0c739f00cff3ffc3f87ff3fc1ffc3f8fffcfc3ffc3e07ff3f01ffc3e0fffcc73c7c33879f31c1e7c338f03cc3fffc31ffff30ffffc31ffffcc3fffc31ffff30c1e0c318f00cc3fffc31fffc0000000000000cc3fc7c318f9f30c3e7c319f03cc33c0fffffff30c1e0fffffffcc33c0ffffffc000000fffffffcc33c0fbdf7e330c1e0fbdeffccc33c0c738f9f30c1e0c739f03cc33c0c318783fffffffffffffcc33c0c3187833efdf8fbdeffccc33c0c318783f1c3e7c739f03cc33c0c31878330ffffc31ffffcc33c0c31878330c1e0c318f00cc33c0c31878330c1e00000000cc33c0c31878330c1e00000000cc33c0c318783300000c300000cc33c0c318783300000c300000cc33c0c31878300c000c018000cc33c0c31878300c000c018000cc33c0c3187800001c00000e00cc33c0c3187800000000000000cc33c0c3187800001c00000e00cc33c0c318780cf3e1f3ce70ffcc33c0c3187800000000000000cc33c0c30000330c1e0c300000cc33c0c30000330c1e0c300000cc33c0c01800330c1e0c018000
  | 1, 1 => 0xcc33c7c31878330c1e7c318f00cc33c7c31878330c1e7c318f00cc33c7c31878330c1e7c318f00cc33c7c31878330c1e0c318f00cc33c7000071f30c1e70000efbcc33c7000000330c1e70000000cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc0387c30071f3001c7c300efbcc0000c300003300000c300000cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00c03387c01871f00c1c7c018efbc03000c01800300c000c018000cc33c0c31878330c1e0c318ff8cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00cc33c0c31878330c1e0c318f00fffff8fffffe3fffff8fffff04fc7fc7ffffffff1c3e7ffffffffc7fc7c738f9fffffffffffffffc7fc7c738f9ff1c3e7c739f03fc7fc7c738f9f30c1e0c318f00fc7fc7c318783f1c3e7c318f00fc73c0c738783f1c1e0c738f00fc3fc0c718f83f0c3e0c719f00
  | 1, 2 => 0xcfb3f8fbdf7e33e0000fbc0000cfb3f8fbdf7e330c1e0c318f00cfb3f8fbdf7e00e3c1838c60fccfb3f8fbdf7e00000000000000cfb3f8c3187833efdf8c318f00cfb3f8c3187800e3c180000000cfb3f838c70633efdf838c60fccfb3f838c706330c1e00000000cfb3f838c70600000000000000cfb3f800000033efdf80000000cfb3f800000000e3c180000000cfb3c0fbd87833ec1e0fbd8f00cf8038fbc70633e3c18fbc60fccf8038fbc7063300000c300000cf8038fbc70600000000000000cf8038c3000033e3c18c300000cf803800000033e3c180000000cf8000fbc00033e0000fbc0000cc33c0fb1f78330fde0fb1ef00c3b038f8df0630efc18f8de0fcc3b038f8df06300c000c018000c3b038f8df0600000000000000c3b038c0180030efc18c018000c3b03800000030efc180000000c03000f81f00300fc00f81e000cc33c7c31879f30c1e7c318ffbcc33c7c31879f30c1e7c318f00cc33c7c31879f30c1e0c318f00cc33c7c31879f30c1e0c318f00cc33c7c31879f30c1e0c318f00cc33c7c31879c0001c70000efbcc33c7c31879c0000000000000
  | 1, 3 => 0xf03c00fc00003c0fe00fc00000f03c00fc00003c0fe00fc00000f03c00c018003c0fe00c018000f03c00c018003c0fe00c018000f03c003807003c0fe003806000f03c003807003c0fe003806000f03c000000003c0fe000000000f03c0003e07ffc0fe0003e0ffff03c00001f803c0fe00001f000f03c000000003ffffff0000000f03c000000003c0fe000000000f03c0000000000000000000000f03000fc18003c0c000fc18000f00000fc07003c03c00fc06000f00000fc07003c00000fc00000f00000fc07003c03c00fc06000f00000fc07003c00000fc00000f00000fc00003c00000fc00000f003fffc007ffc001fffc00ffff00000fc00003ffffffffffffff00000fc00003c00000fc00000f00000fc000000000000000000f000000000003c000000000000cfb3fffbdf7ff3efdfffbdefffcfb3fffbdf7ff30c1e0c318f00cfb3fffbdf7fc0000000000000cfb3ffc3187833efdffc318f00cfb3ff00000033efdff0000000cf8000fbc00033e0000fbc0000c03000f81f00300fc00f81e000cfb3f8fbdf7e33efdf8fbdeffccfb3f8fbdf7e33ec1e0fbd8f00
  | 1, 4 => 0xf03c00fc1f803c0fe00fc1f000f03c000000003c0fe000000000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000fffc78ffff8e3fffe38ffff104fc3c40ff1f883f0fe20ff1f100fc7fc7ff3ff9ff1ffe7ff3ff03fc7c00ff3f803f1fe00ff3f000fc7c40ff3f883f1fe20ff3f100f3fc3ffcff87fcffe1ffcff0fff3fc3ffcff87c0000000000000f3fc3f0000003cffe1f0000000f03ffffc1ffffc0fffffc1fffff03ffffc1fffc00ffff001fffff03ffffc1fffc0000000000000f03fff0000003c0ffff0000000f03c00fffffffc0fe00ffffffff03c00ffffffc0000000000000f03c00ffff803c0fe00ffff000f03c00ffff8e3c0fe00ffff104f03c00fc1f803ffffffffffffff03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe000000000f03c00fc1f803c0fe000000000f03c00fc1f803c00000fc00000f03c00fc1f803c00000fc00000f03c00fc1f80300c000c018000f03c00fc1f800003c003806000f03c00fc1f800003c003806000f03c00fc1f8000000000000000f03c00fc1f8003f01ff03e0ffff03c00fc1f8000000000000000
  | 1, 5 => 0xf38038fcc7063c00000fc00000f38038fcc70600000000000000f380380000003ce3c180000000f38000fcc0003ce0000fcc0000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000f03f87fc1ff1fc0ffc7fc1fefbf03f87fc1ff1fc00000fc00000f03f87fc1ff1fc0fe00fc1f000f03f87fc1ff1f00c1c0c018e00f03f87fc1ff1c0001c70000efbf03f87fc1ff1c0000000000000f03f87fc1f803c0ffc7fc1f000f03f87c018703c0ffc7c018e00f03f87000071fc0ffc70000efbf03f87000071c0000000000000f03f870000003c0ffc70000000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f000f00000fc07003c00000fc00000f00387fc0071fc001c7fc00efbf00000fc00003c00000fc00000f000000000003c000000000000f03f80fc1ff03c0ffc0fc1fe00f03c00fc1f803c0fe00fc1f000f03c00fc1f803c0fe00fc1f0f8f03c00fc1f803c0fe00fc1f000f03c00fc1f8000000000000000
  | 1, 6 => 0xfc3fc0ff1ff800000000000000fc3fc0fc1f803f0ffe0fc1f000fc3fc0c318783f0ffe0c318f00fc3fc0c31878330c1e0c318f00fc3fc00000003f0ffe00000000fc3c00ff1f803f0fe00ff1f000fc3c00ff1f803f0fe00ff1f000fc3c00ff1f803f0fe00ff1f000fc3c00ff1f803c0fe00fc1f000fc3c00fc1f803f0fe00fc1f000fc33c0ff18783f0c1e0ff18f00fc33c0c318783f0c1e0c318f00fc0000ff00003f00000ff00000f3bfbffcdff7fceffdffcdfefff3bfbffcdff7c0000000000000f3bfbf0000003ceffdf0000000f38038fcc7063c00000fc00000f38000fcc0003ce0000fcc0000f3bc38fcdf863cefe18fcdf0fcf3bc38fcdf863ce0000fcc0000f3bc38fcdf863c0fe00fc1f000f3bc38fcdf86300c000c018000f3bc38fcdf8600e3c1838c60fcf3bc38fcdf8600000000000000f3bc38fc1f803cefe18fc1f000f3bc38c018003cefe18c018000f3bc3838c7063cefe1838c60fcf3bc3838c70600000000000000f3bc380000003cefe180000000f3bc3800000000e3c180000000f3bc00fcdf803cefe00fcdf000f38038fcc7063ce3c18fcc60fc
  | 1, 7 => 0xffc000ffe00000e000038c0000ffc000ffe00000000000000000ffc000ffe000000ffff001ffffffc000ffe00000000000000000ffc000fc00003ff0000fc00000ffc000fc00003ff0000fc00000ffc000c300003ff0000c300000ffc000c300003ff0000c300000ffc00038c0003ff000038c0000ffc00038c0003ff000038c0000ffc0000000003ff00000000000ffc00003e0003ff000003e0000ffc000001ffffff0000001ffffffc0000000003fffffffffffffffc0000000003ff00000000000ffc00000000000000000000000ffbff8ffdffe3fefff8ffdfffcffbff8ffdffe330c1e0c318f00ffbff8ffdffe00000000000000ffbff8c318783fefff8c318f00ffbff80000003fefff80000000fc3fc7ff1ff9ff0ffe7ff1fffbfc3fc7ff1ff9f30c1e0c318f00fc3fc7ff1ff9c0000000000000fc3fc7c31879f30c1e0c318f00fc3fc7c318783f0ffe7c318f00fc3fc70000003f0ffe70000000fc3c00ff1f803f0fe00ff1f000fc0000ff00003f00000ff00000fc3fc0ff1ff83f0ffe0ff1ff00fc3fc0ff1ff83c0fe00fc1f000fc3fc0ff1ff8330c1e0c318f00
  | 1, 8 => 0xffc000ffe0003ff0000ffe00f8ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000fffc78ffff8e3fffe38ffff104fffc78ffff8e3ff0000ffe0000fff040fff8083ffc020fff8100ffffc7fff8f9ffffffffffffffffffc7fff8f9fffc3e7fff9f03fffc00fff8803ffc200fff9000fffc40fff8883ffc220fff9100ffcc3fffe787fff3e1fffe70ffffcc3fffe787fff0000ffe0000ffcc3fffe787c0000000000000ffcc3f0000003ff3e1f0000000ffc038ffe7063ff0000ffe0000ffc3ffffe07ffff01ffffe0fffffc078ffe00e3ff0038ffe0104ffc000fffffffff0000fffffffffc000ffff803ff0000ffff000ffc000ffff8e3ff0000ffff104ffc000ffe0003fffffffffffffffc000ffe0003ff3c18ffe60fcffc000ffe0003ff3e1fffe70ffffc000ffe0003ff0000ffe0000ffc000ffe0003ff00000000000ffc000ffe0003ff00000000000ffc000ffe0003c00000fc00000ffc000ffe0003c00000fc00000ffc000ffe0003300000c300000ffc000ffe00000e000038c0000
  | 1, 9 => 0xffc038ffe70600000000000000ffc038ffe0003ff0000ffe0000ffc038ffe0003ff3c18ffe0000ffc038ffe0003ff0000ffe0000ffc038c300003ff3c18c300000ffc03838c7063ff00000000000ffc03838c7063ff3c1838c60fcffc03838c7063ff00000000000ffc03838c70600000000000000ffc0380000003ff00000000000ffc0380000003ff3c180000000ffc0380000003ff00000000000ffc03800000000e3c180000000ffc000ffe7003ff0000ffe0000ffc000ffe7003ff3c00ffe6000ffc000ffe7003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc387ffe071fff01c7ffe0efbffc387ffe071fff0000ffe0000ffc387ffe071c0001c70000efbffc387ffe071c0000000000000ffc387ffe0003ff01c7ffe0000ffc387000071fff01c70000efbffc3870000003ff01c70000000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc000ffe0003ff0000ffe0000ffc380ffe0703ff01c0ffe0e00ffc000ffe0003ff0000ffe0000
  | 1, 10 => 0xfff000fff8003ffc000fff8000fff3c0fff8783ffffffffffffffff3c0fff8783ffc1e0fff8f00fff3c0fff8783ff0000ffe0000fff3c0fff878330c1e0c318f00fff3c0fff87800000000000000fff3c0ffe0003ffc1e0ffe0000fff3c0c318783ffc1e0c318f00fff3c00000003ffc1e00000000fff000fff8003ffc000fff8000fff000fff8003ffc000fff8000fff000fff8003ff0000ffe0000fff000ffe0003ffc000ffe0000ffc3bfffe777fff3ddfffe6effffc3bfffe777fff01c7ffe0efbffc3bfffe777fff0000ffe0000ffc3bfffe777c0000000000000ffc3bf0000003ff3ddf0000000ffc3bf0000003ff01c70000000ffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000fffc78ffff8e3ff0000ffe0000ffc038ffe7063ff3c18ffe60fcffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000ffc038ffe7063ff0000ffe0000ffc038ffe7063300000c300000ffc038ffe70600e3c1838c60fc
  | 1, 11 => 0xfffc38ffff863fffe18ffff0fcfffc38ffff863fffe00ffff000fffc38ffff863ffc000fff8000fffc38ffff863ff0000ffe0000fffc38ffff8600000000000000fffc38ffe7063ff0000ffe0000fffc380000003fffe180000000ffff87fffff1fffffc7ffffefbffff87fffff1fff0000ffe0000ffff87fffff1c0000000000000ffff870000003ffffc70000000fffc00ffff803ff0000ffe0000fffc00ffff803fffe00ffff000fffc00ffff803ffc000fff8000fffc00ffff803ff0000ffe0000fffc00ffff803ff0000ffe0000fffc00ffff803c0fe00fc1f000fffc00ffff8000000000000000fffc00ffe0003fffe00ffe0000fffc00ffe0003ff0000ffe0000fffc00fc1f803fffe00fc1f000fffc000000003fffe000000000fff3f8ffff7e3fffdf8fffeffcfff3f8ffff7e3ffc1e0fff8f00fff3f8ffff7e3ff0000ffe0000fff3f8ffff7e330c1e0c318f00fff3f8ffff7e00000000000000fff3f8c318783fffdf8c318f00fff3f80000003fffdf80000000fff038ffff063ffc000fff8000fff038ffff063ff0000ffe0000fff3c7fff879fffc1e7fff8ffb
  | 1, 12 => 0xffffff3ce787c0000000000000ffffff042081fffffff0421003ffffff03e07ffffffff03e0fffffffff03e07ffffffff0000000ffffff03e07fc0000000000000ffffff03e0003ffffff03e0000ffffff0300783ffffff0300f00ffffff03e00e3ffffff03e0104ffffff032079fffffff0320f03ffffff001ffffffffff001ffffffffff001fffc0000000000000ffffff0018783ffffff0018f00ffffff0018f9fffffff0019f03ffffff0000003fffffffffffffffffff0000003ffffffc318f00ffffff0000003ffffffc739f03ffffff0000003ffffff0000000ffffff0000003ff3c180000000ffffff0000003ff01c70000000ffffff0000003ff00000000000ffffff0000003cefe180000000ffffff0000003c0ffc70000000ffffff0000003c0fe000000000ffffff00000033efdf80000000ffffff000000330c1e00000000ffffff00000000e3ddf0000000ffffff00000000e3c180000000ffffff00000000001c70000000ffffff0000000cf3e1f0000000ffffff0000000000000fffffffffffff00000000000000000000ffffc0fffff83ffffe0fffff00
  | 1, 13 => 0xffffff000071f30c1e00000e00ffffff000071c0001c70000efbffffff000071c0000000000000ffffff0000003ffffff0000000ffffff0000703ffffff0000e00ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000703ffffff0000e00ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000703ffffff0000e00ffffff0000703ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff00000f8ffffff0000003ffffff0000000ffffff00000000000000000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffffffff8e3ffffffffff104ffffffc318083ffffffc318100ffffffc738f9fffffffc739f03ffffffc738f9fffffff0000000ffffffc720003ffffffc720000ffffffc418803ffffffc419000ffffffc318783ffffffc318f00ffffff000071fffffff0000e03ffffffc738883ffffffc739100ffffff3ce787fffffff3ce70ff
  | 1, 14 => 0xffffffc318003ffffffc318000ffffffc300003ffffffc300000ffffffc300003ffffffc300000ffffffc300703ffffffc300e00ffffffc300003ffffffc300000ffffffc300003ffffff0000000ffffffc018003ffffffc018000ffffffc018703ffffffc018e00ffffffc018003ffffffc018000ffffffc018003ffffff0000000ffffffc000003ffffffc000000ffffff38c777fffffff38c6effffffff38c777c0000000000000ffffff0000703ffffff0000e00ffffff38c7063ffffff38c60fcffffff38c7063ffffff0000000ffffff38c7063ff000038c0000ffffff38c706330c1e00000000ffffff38c70600e3c1838c60fcffffff38c70600000000000000ffffff38c0003ffffff38c0000ffffff3807003ffffff3806000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff0000003ffffff0000000ffffff000071fffffff0000efbffffff000071fffffff0000000ffffff000071fffffff0000000ffffff000071fffffff0000e00ffffff000071fffffff0000000ffffff000071fff00000000000
  | 1, 15 => 0xfffffffcdf863fffffffcdf0fcfffffffcdf8600000000000000fffffffc1ff1ffffffffc1fefbfffffffc1ff1c0000000000000fffffffc1f803fffffffc1f000fffffffc1f803ffffff0000000fffffffc1f803c0fe00fc1f000fffffffc1f8000000000000000fffffffc00003fffffffc00000fffffffbdf7e3fffffffbdeffcfffffffbdf7e330c1e0c318f00fffffffbdf7e00000000000000ffffffc31879fffffffc318ffbffffffc31879fffffffc318f00ffffffc31879fffffff0000000ffffffc31879f30c1e0c318f00ffffffc31879c0000000000000ffffffc318783ffffffc318f00ffffffc300003ffffffc300000ffffffc318783ffffffc318f00ffffffc018003ffffffc018000ffffffc738f9fffffffc739f03ffffffc318783ffffffc318f00ffffffc318783ffffffc300000ffffffc318783ffffffc018000ffffffc318783ffffff0000000ffffffc318783ffffff0000e00ffffffc318783ffffff0000000ffffffc3187833efdf8c318f00ffffffc31878330c1e0c318f00ffffffc3187800e3c180000000ffffffc3187800000000000000
  | 2, 0 => 0xffffffffffffccf00003ce0000ffffffffffffcc102070421003ffffffffffffc3f01ff03e0fffffffffffffffc3f01ff0000000ffffffffffffc3f000003e0000ffffffffffffc3001e00300f00ffffffffffffc3f003803e0104ffffffffffffc3101e70320f03ffffffffffffc00ffff001ffffffffffffffffc00c1e00018f00ffffffffffffc00c3e70019f03ffffffffffffc000000fffffffffffffffffffc000000ffe0000ffffffffffffc000000fc1f000ffffffffffffc000000c318f00ffffffffffffc000000ffff104ffffffffffffc000000c739f03ffffffffffffc0000000000000ffffffffff803ffffffffff000fffffffff8783fffffffff8f00ffffffffe7063ffffffffe60fcffffffffe7063ffffffffe0000ffffffffe7063ff0000ffe0000ffffffffe70600000000000000ffffffffe071fffffffffe0efbffffffffe071fff0000ffe0000ffffffffe071c0000000000000ffffffffe0003ffffffffe0000ffffffffe0003ffffff0000000ffffffffe0003ff0000ffe0000ffffffffe00000000000000000ffffffff1ff83ffffffff1ff00
  | 2, 1 => 0xffffffffffffc0001c70000000ffffffffffffc0001c70000000ffffffffffffc0001c70000e00ffffffffffffc0001c70000000ffffffffffffc0000000000000ffffffffffffc0001c00000e00ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0001c00000e00ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0001c00000e00ffffffffffffc0001c00000000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc00000000000f8ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffffffe38ffff104fffffffffffffff0000ffe0000fffffffffffff30c020c318100ffffffffffffff1c3e7c739f03ffffffffffffff1c3e70000000ffffffffffffff10000c720000fffffffffffffc0c200c419000fffffffffffff30c1e0c318f00ffffffffffffc0001c70000e03ffffffffffffff1c220c739100ffffffffffffccf3e1f3ce70ff
  | 2, 2 => 0xffffffffffffff1c3e7c739f03fffffffffffff30c1e0c318f00fffffffffffff30c1e0c300000fffffffffffff30c1e0c018000fffffffffffff30c1e00000000fffffffffffff30c1e00000e00fffffffffffff30c1e00000000fffffffffffff30c000c318000fffffffffffff300000c300000fffffffffffff3001c0c300e00fffffffffffff300000c300000fffffffffffff3000000000000fffffffffffff00c000c018000fffffffffffff00c1c0c018e00fffffffffffff00c000c018000fffffffffffff00c0000000000fffffffffffff000000c000000ffffffffffffc0e3ddf38c6effffffffffffffc0e000038c0000ffffffffffffc0001c00000e00ffffffffffffc0e3c1838c60fcffffffffffffc0e3c180000000ffffffffffffc0e000038c0000ffffffffffffc0e000038c0000ffffffffffffc0e00000000000ffffffffffffc003c003806000ffffffffffffc0000003800000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0000000000000ffffffffffffc0001c70000efb
  | 2, 3 => 0xfffffffffffffff0000ffe0000fffffffffffffff01c0ffe0e00fffffffffffffffc3e7fff9f03fffffffffffffff0000ffe0000fffffffffffffff0000fc00000fffffffffffffff0000c300000fffffffffffffff000038c0000fffffffffffffff00000000000fffffffffffffff00000000000ffffffffffffff0ffe0ff1ff00ffffffffffffff0c1e0ff18f00ffffffffffffff00000ff00000fffffffffffffcefe18fcdf0fcfffffffffffffce0000fcc0000fffffffffffffc0ffc7fc1fefbfffffffffffffc00000fc00000fffffffffffffc0fe00fc1f000fffffffffffffc0fe000000000fffffffffffffc0c000fc18000fffffffffffffc00000fc00000fffffffffffffc00000fc00000fffffffffffffc000000000000fffffffffffff3efdf8fbdeffcfffffffffffff3ec1e0fbd8f00fffffffffffff3e0000fbc0000fffffffffffff30c1e7c318ffbfffffffffffff30c1e7c318f00fffffffffffff30c1e70000000fffffffffffff30c1e0c318f00fffffffffffff300000c300000fffffffffffff30c1e0c318f00fffffffffffff00c000c018000
  | 2, 4 => 0xfffffffffffffffffffffe0000ffffffffffffffffffffc1f000fffffffffffffffffffc318f00fffffffffffffffffff38c60fcfffffffffffffffffff0000efbfffffffffffffffffff0000000ffffffffffffffffe00ffff000fffffffffffffffc1e0fff8f00fffffffffffffffc1e0ffe0000fffffffffffffffc1e0c318f00fffffffffffffffc1e00000000fffffffffffffffc000fff8000fffffffffffffff3c18ffe60fcfffffffffffffff0000ffe0000fffffffffffffff01c7ffe0efbfffffffffffffff01c7ffe0000fffffffffffffff01c70000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2cc6a95db4245145c8d53424514598d53484
  | 5, 0, 0 => 0x5144a0fe966684aa28c49aa684f2554512841c5c9a429280ec500b334255144a0b9099684aa28b912848cd0949420e2e41d9a12a8a3126a9a13e955144a12b140684aa28941402e4d0954512819e599a12a8a250310a03425514598a01aa684ac18b3177354aed5451662ee6a997ab8f514624d53485
  | 5, 0, 1 => 0x250a28a01666f8aa289420e184d095c7989354aeda12a8a1bc500b3342560ca28b3181354aa289404a28059949420e2e4a29be2a8a41c5c86f34255144a0a0166684ac19451722ee6a954512841c5c8252a8a2505012db4255144a107172684aa28941723f0d095451282cc501a429282cc5015db425
  | 6, 0, 0 => 0x10398328a41c6248e300071e838c4985250aad80038f514625071a8684c001c7a8a2507291bc7c6000a28941402cc5dda1300081cc19451890566a980038f514624d5306906c0020738f514624941ee6000e3d071283121d9a1300071ea290718925017180038f2506254520e6c4c0020738f5147291bb2b6000c19451282805dd2db00060ca28941812cc80d80040e60ca29071891c2c001c7a8a41c378e547c6
  | 6, 0, 1 => 0x10398328a04a624d5300071ec19451893550ad80038f41c4a0c484a0ecc001c7a0e2506143b3496000a28941402cd039a1300041c624942ad6e71f180040e71ea28c4928144c001c7a8a41c4a0c28486000a2907128312599a1300071ea2894189132d0980038f51483894189694c0014520e312e3c9433660010398328a41c4a0b4300081ce3d4518909a6a98003065144a107166302c001c7a8a2502f5123426
  | 6, 0, 2 => 0xe3d451892ee6a997b000514838941852ccd2580038f41c624942ab8f8c001c7a8a250624250996000e3d8328a3122ce2f300081cc1945189166f2580038f5144a0c2899692c0014512860c615071726000e3c9420e312aeda1300060ca28c49aa7d317980038f60ca28c49aa866c0018328a41c5c86f1776000e3d0728a25062599300060ca28941402cc5dd80038f60ca28c49aa888c00145128280599833426
  | 6, 0, 3 => 0xe3d4512817a501a1300060ca289420e7e85c98003065144a10317770ac00145128394839f4c7c6000e3d4512841c625a4300071e8383b0de312d0980028a41c4a0e53b98f8c0014512807c500c4b426000e3d8328a17a6aa2f300071e838942cd2a8df180040e60ca285e9aa792c00207306514624d525b6001039c7a8a41c4a062b0005148389404a31259980028a250500c4b427d2c0018328a07c624d545e6
  | 6, 0, 4 => 0xe3d450991bc625a1300071ea29071891bcd2980040e60ca28c49d0454c0018328a41c6046f1666000e3d451892508ada130005148381f1283951f180038f41c4a145189084c001c7a0e5144a0c4acf6000e3d071283121d9be300071ec194520e25030180038f60ca28c49a88bcc0020738f60ca29070f16001039c7b0651462480b00081ce3d4518934acad80040e71ea28c49aa65ec00207189250b61aebdb6
  | 6, 0, 5 => 0xe3d4520e250765a4b00081cc19451503b4fa5800306514084c49aa7d2c0018328a1bc500b317760008389428a312599be30005144a0c4a0e684f6d80038f5144a0e519e8f8c001c79285146244cb7c6000c18c4928514b7245b00071ea289420e31212580040e71ea28d526165ec001c7a8a250624d2c7c6000a29070de2cc625a1300071ea289420e312c3d80038f514838941d7684c0014520e250625a13c16
  | 6, 0, 6 => 0xe3cc492846eaae3e300081cc1945189354f49800306514624d53c98bcc0020738f60c624d52bb6000e3d4520e25072a26b0005144a1c7a0e312d1d80038f514838941ca392c0020738f60c624d529c6001038c49285c4d55ebb00081cc19071892509e180038f41c6246f2ab8f8c0018328a250838611776000a289430630a500b33000514838c4b42250ee98003065150389416d280c001c7b063125dcd52bb6
  | 6, 0, 7 => 0x1039c7b065148387cb00041c4a01f076312d0980040e71ea29071891c8c0020738f60c6a930abb60008389428a586625a1300071e838941895311f180038f51483894189686c00145189250919a13e96000e3d8328a3126a92f30002501d8c4b4241cfa580038f41c418c4ab7684c00145128312d08a03c960010398328a31275123300060c625451285d2fa580038f60ca28c49b048cc001c7a8a41c6246f3486
  | 6, 0, 8 => 0xe3d45189354c1a44b00060ca28941502cd17980028a2500f84c989684c0010728a250625a13b66000e3d071895144a154300071ea28940cf312d0980038f41c625a11284e2c0020738f60ca28940ca6000e3d0728a2506fda130005144a04c989684fa580038f41c4a03b0bd684c001c7a8a3126a997c7c6000e3d451892806a9a1300081ce3d4520e25058580038f41c6248bab78f8c00207189250b89aabe96
  | 6, 0, 9 => 0x1039c7b063126895db00060ca28941fd2ccf3180038f60ca285e9aa888c0020728a0b6624d53e96000624942ab41cfa63e300071ec19451503b5179800306514084c49aa792c00107189250aaddcc7c6000c194503e3126aa22300081ce3d071892509b580038f60ca28c48b3888c0014520e2502f4b33426000e3d07189250a85a1300071ea289409917ad09800306514624d53e9888c001c7a8a41c4a0c4b426
  | 6, 0, 10 => 0x10398320e3124a03d300081cc194518925027980038f41c2f4942ab8f8c00145128312d21073e96000e3d8328a3126a222300071ea290712831212980040e60ca28c49d047ac001c7a8a41c4a0c2b496000c18c4b8f5144a173b00071ec19451892508118003065144a1073e12eec002073065145c8941506000c19451282e48392e300041c6241f1285571f180038f41c6249406b8f8c001c7928312779713426
  | 6, 0, 11 => 0x1039c7a8a17a6a997b00071e83945128312d3180020e2506253ab427f6c0018328a250839c41816000e3c9418941cae9a1300071ea289420e17ad2180040e60c1d8c49aa7d2c0014512841c500b334260010394503e3126a997b00081ce3d8328a3123b580020e250a28c4ac36f8c0020738f51462459b2f6000a289420e3120f9a4300081ce3d8328a25052d80038f3126a95db068f8c0020728a3126a997be96
  | 6, 0, 12 => 0xe3d451896844a11c3000514838941896690298003065144a1071887c0c001c7a0e2506254537c6000c1894189576fa62f300041c4a1c7a8a312de98003065144a0c3940702c001c7a8a41c4a0e54486000e3d4512828072a3e300071ea29071891bcd0980028a41c625a112869ac0014520e250625a13a76000e3d8328a41c6249130005144a1c7a0e2e4d0980040e60ca28c49a67d2c001c7a0e2506ccc4b426
  | 6, 0, 13 => 0xe3d8320e3124a140b00071ea29071890943798003065144a0c0a0e2e4c002073063126a95dbe96000e3d4520e30a379a4b00071ec19071892501dd80038f5143f8c4a46684c0018328a250838c08c460010394520e3124a02fb00060ca289425c280599800306514624d53c9888c0014512813224cc4b426000e3d451283128dda1300081cc19451282e489180038f5144a103189684c001c7a0e3124a15547c6
  | 6, 0, 14 => 0x10398328a3124a0fd30005144a107256312d09800306514598bb940354c0010728a250ab4c4b4260004a0c4a8a41cd09ebb0005144a107172312d0980038f51416cc49aa8bcc0020728a0b6624d53c960010398303e3126a95db00060ca289420e2e4f318003065144a0c0a0e4acc0020738f60c62459abb6000e3d07128394aae3e300051483894189684ecd80038f250625a120e5b2c0014520e250310c4b426
  | 6, 0, 15 => 0xe3d4520e2502be3e300071ea28c49aa65f1798003065144a12b1402eec001c7b06514624d4c40600103945189354cbde4b0005144a0a038f2ccd0980040e71ec18c4867354c0014520e250e14c4b426001038c49285b0d75f4b00081ce3d4520e31244d8003065144a0a01722eec001c7b06514838941786000c194512819e598bbb00060ca289420e302e1580040e71ec185e9aa576c0018328a250310a01776
  | 6, 1, 0 => 0xe3c9428a312839beb0005144a0c4b4241cfa5800306514838c4928704c001831895144a17345e6000e3d8328a3126a12f3000514838941ca3871f180038f41ca28c48de6f8c0014520e250625a13b96000c194512870a500bbb00081cc18c4a792508f580038f60c1d8c49aa8bcc002073060ec624d53c96000e3d071283129bdbf30005144a0c49f8684fa580038f41c4a05ea988f8c001c7a0e5144a0dfb4b6
  | 6, 1, 1 => 0xc194512841cf38b3300060c4a0c4abb79317980040e60ca2894172118c0018328a250598c09406000e3d8328a010624d5300060ca28c496635517980028a250838b930667ec0014520e2506241f3426000a29071282ccd09e8b40e71ec194520e3124a1c0040e71ec1907128190c001c7a8a41c4a0e447c6000c194520e3124a020300081cc194518934cf2580038f41ca2894189696c001c79280ec500c4b426
  | 6, 1, 2 => 0x1039c7b0641c624853000514839c7928312cf980028a2506242520e7d2c00207306514624d72466000a2894185692839f4b0005144a1071726931f180028a71e4a0c4a3d684c001c7a0e3124a155c706000a28941402cc625a1300071ea28941ca41d22580038f5148387c1da684c0018328a250f30a01666000e3d4520e2502f5a1300071e4a14520e312d85800306515038942422e6c001c7a0e0ec4a0e547c6
  | 6, 1, 3 => 0xe3d4512841c619a4b00071ea2810989354cbd80028a41c4a0c484a07cc001c7989250909453706000a29071282cc72a3e30005144a0c4b4241cf7580040e60ca28c49aa766c0020738f60c624940a76000a289438f3fa625a1300081cc19451722508b180028a41c4a0c283e692c0014512841c5c82d9776000e3d83189354aee2f300081cc18c49aa576f2580038f60ca28c480e354c001c7a8a1324a0e547c6
  | 6, 1, 4 => 0x839c79284f2625a1300060ca28942062cc5dd800306514624bb9aa7d2c0014512841cfa4b93426000e3d8328a41c6246fb00071e83945128312d1180038f41c6249428a6e8c001c7a0e3124a15ab706000e3d0728a3124623e300071e8389418955712180038f250624a02ab8f8c001c7a8a41c4a0250bd6000e3d4520e312451a8b00071e4a0c4a0e5b0d0980038f250624a02bb684c00207306514624b91aa6
  | 6, 1, 5 => 0xe3d45189354cbe41b0005148389434217ae9d80028a250838c085b2ccc0009428a312df1073e96000a289430667e500b330005148381f0de312d0980040e3124a16ab737d2c001c7b06514624ec2466000e3c9428a3ce625a1300060ca2a0712829e59980038f60ca28c49d6484c0018328a2e45dc942466000e3d45128312501a4300060c4a1071720ec5dd8003062506255dbe9888c001450de312d09073e96
  | 6, 1, 6 => 0xe3d0728a25072e3e30005144a02d9402cc5dd80038f60c084c49aa576c001c7a8a0b6624d54446000838c4928556e3e3bb00060ca289420e2e430580038f41c4a1450bd6f8c0018312841c5c9452c86000a28941402ccd263e300071ea28941896907cd80028a250838c4b42792c0018328a2505c84c9776000e3d4520e6844a0e5300041c4a14518907cdf180040e60ca28c49aa7d2c001c7a8a41c2f46f3426
  | 6, 1, 7 => 0xe3d45128312891a130005144a0b3177280cbd80038f514624d532f888c0000028a250838b93425000c194512841c621c3b00041c4a03b166312d098003065144a1070bf2ccc001c7b065144a0c0a246000e3c94076132625a1300060ca28c096625091980038f514838c49aa684c0018312841c6043b1666000e3d07189250aae35b00071ea2894189118c3d80040e2506255db2f7d2c0014512841c24cc4b426
  | 6, 1, 8 => 0xe3cc492855683a44b00071e4a1451893cedf180038f41c624942b66e6c001c7a8a41c624942fd6000a289420e2cc605a4300081ce3d831bf464add80038f250a290718968cc001c7b065146249409b60010398328a41c4a061b0005144a04c966312d0980038f51483801928394c001831280ec500b31776000e3d830763126aa2230005144a0c4a0e684f918003065144a0c08992ccc0014520e250cd4c4b426
  | 6, 1, 9 => 0xe3c9420e3121d9a4300081ce3d45189348cbd80038f5148388a9da8f8c001c7a8a41c614941ca6000c1945128182500b3300051483894033312d09800306250a29641402ccc00183128312aede4c446000a290712830ad259ab00081ce3d071892501f1800306514624b31aa888c00207306514624d3bc56000c19451282e48392f300081ca2907189250bcd80030641c6253c928878c0018328a3125dcd53c96
  | 6, 1, 10 => 0xe3d8328a3126aa2f300081cc1945189354f2580028a41ce3c94189674c001c7b06514624d544c6000a29071283127123e300081cc19451282a096d8003065144a0fe9662eec001c7a8a41c4a05f3496000838941892ccaae3e300081ce3c3b189354cbd80028a2502f5a120e7d2c001c7a8a3124a1233486000e3d45128342625a1300081cc194518934c96d80038f312264942ab8f8c001c7a8a41c624941c96
  | 6, 1, 11 => 0xa289418941c859a1300081ca28c4966354cbd80040e71ec19071891d0c0014512841c624b33486000a2907189250d09d7300071ea2894189280d098000005144a0a0166684a001c7a8a2506244cb486000a289418941cd09e43000514839c7928312d1580020e3124a145370782c001831282cc5dca02bb6000e3d83189354aee2230005148389403e17ad0980040e71ec18c49a356ec00145189354fa58347c6
  | 6, 1, 12 => 0xe3d071896844a156300071ea289404a31250180038f41c4a0c4aab684c0020738f3126a95db2f6000c19451284ac5012e300071ea2894185280d2580038f5144a0f9989684c001c7a8a25050130b426000e3d45128118625a1300071ec19451893ac8ad80038f5144a0c489961ec001c7a8a41c4a0e547c6001038c492871eb51b9b00081ce3c2d989354aed80038f60ca2894181118c00207128312aed97bc96
  | 6, 1, 13 => 0x10398328a3122cdf4b00060ca28941722ee7e180038f5144a0c4a32684c0014520e234625a13c56001039c7b0641c4a0ab300071ea28941856927cd80040e71ec18c49283c4c0014512841c094c4b4260010398328a3126a9d5300071ea2894189484d0980028a41c4a0e6989684c001c7b06514624c09aa6000c194512841c621c0b0005144a18320e30c59980028a250838b9177684c0018328a250500b325e6
  | 6, 1, 14 => 0xa28c49aa792c1a3e300071e838c4803250aad80038f250a28c49406f8c001c798941c4a17247c6001039c7a8a3126a98db0005144a0c4a0e4b6d098003065150389420e2e6c0018328a250838b917760010398328a17a6a9f4b00071ea286f140312d0980028a250838b9306684c00207306312598d52bb6000c19451283028392db00081c838c4aad250c9180028a250838b940e684c001c7a8a250624f93686
  | 6, 1, 15 => 0x1c7a0e25055166b426
  | 7, 0, 0 => 0x81ce3d831892501d84cbc0e71ec186f189280aeddc7b065144a0c4981406ea29071283125999ec7c771e838c4928514aae3e3c0e5148389430617ae95dc7b0641c624940788deee3d8320e312084832b7781ce3d8328a17a3f9233b8f60c624941de5c5179e0738f60ca2894189298ee3d4520e250624bb98f771ea29070f83b4c1a3e3b8f5144a04cb06313121e0738f514624941c1132ec1945128042624a03c97
  | 7, 0, 1 => 0x5148389440e60c62599ba8a312e3c9423d60d1f1dc7a8a3124a18320a912ee3d4520e3124a02cc17760c624940210ec839f4bb8f60c4a145189590265d8328a250264b31892eeee3d0718925016d4546b760ca28c4928132e0645bb8f60c4a0c4a8a41c92de0738f3123798320e5b0ea290712860c624b3448781ca2907128382624b33c0e514838c4b062500bdd45128280624b33068f8ec19451283130390725a7
  | 7, 0, 2 => 0x5148389438f60c6259bbb8f51483894021312d09e0738f3124a1072e2648f0398328a41c4a05e8c4771ec194512817a502223c0e514838c4966250701e07306514625071281dcf0398320e2501d8c4966771ec194518925034e2f3b8f514838c492881cc79d8328a312084942467d2f039c7b06514624a00b6771ec194518941c4a077bb8f514838c49280bb1f1e0728a25016cc49407d2f0394520e3124a178c047
  | 7, 0, 3 => 0x60c6254512841cfa61b3a8a41c6258312871f0e1dc7a8a41c4a0c4b068faee3d07189250c182c876771ec18c49285c477a28bc0e3124a14520e71ed4ddc7b0641c4a0c48150ecf0398328a250e3cc4895781cc19450bd41c4a1d9bb0641c4a1452c8312599dc7b065144a0c48c1132ec190712851462561821760ca28c4c0e250909f93b065146249420e7d3165e0730641ca28941892aeec194520e3124a0003817
  | 7, 0, 4 => 0x60ca289409912c624b33b06514838c492878b0f1e0738f41c4a0c4a8a62ae6249428a6e6839f4c7c781ce3cc49280ec7adaebb0641c6249402107c1d9d8328a41c4a0609892ccf039c7b065144a0c4a24771ea2907128312d023e3b8f514624940995f91f1e0720e3124a145306734e001c7a0e2501d8c4b42671ea290712821e625a13b8f5146246f30641d155e0728a3124a1832017d2f039c7b0641ca28859da7
  | 7, 0, 5 => 0x71ea29071896844a1a8bc0e71e4a107189576cbde0738f41c6242d8761bcec1945189251039073e4760ca28c492807c83a2cba8a41c4a0c49665f91f1dc7a0e3124a14536f8f8ee3d4512860c6260720b75144a1c79893fac1a3e3c0e5148389418960ccd5d8328a31303894242782f0394518960c4a1c7a35781cc18940bd514839ebbc0e60ca289420e2e42f5e0728a2500f82d989280ee3d451280b66250725e7
  | 7, 0, 6 => 0x81cc189428a312839763c0e60c62507128514b95e07306514838c4928744ee3d8328a41c6252e0de781cc19451892506a9f4bc0e60ca289416617a891dc7b06514084c4940354f0398328a2508392b0bd771ea290712817a2e63e3b0641c6241f28a2510d9dc7b065146246f2038bcf0398320e5144a1568bd751483894306313039c73b06514625c7a0e2510f5dc7a8a250500c4977684ee3d8328a313178922467
  | 7, 0, 7 => 0x41c6249407671ec1a3bbc0e71ea289405b17a501dc7b0641c0854512837eec194520e2500ccc4977771ec1945189250839093b0651462494021132fa5d071892500f9453738f8ee3d8320e2500843b0bd781cc189428a41c625243c0e71e838c4a8a2503a5dc7a8a250c19071894a2f039c7a0e3124a03f373771ea290712881c624c7bc0e5146249430641c09de0730641c625c7a791bcf039c7b063124a10729a7
  | 7, 0, 8 => 0x81ce3d4520e1bc579a4bc0e71ec19451893ce379d8328a2502f5c7a0e8b2ee3d8328a250838c4981771e6249420e5b0c1a3e3b8f5148389405b17b09ddc7a8a250625a120e3e4e0018328a250838c0966660ca290712881c624b3bc0e71e624943063eab89dc7b065144a0c4a0e422f0398320e312a2894108781cc1945128132624b33b8f250624a02bb60d1f1e0728a250624a032f7d2ee3d07128312551b9c7c7
  | 7, 0, 9 => 0x60ca2907128312e3de63b8f60c838c4ab7564419d4520e250e3cc4b068f2ec18c49284eafed0745e7000e3d45128132625a1340e71ec18c492848caedd8320e3120854512876cee3d8328a3126aa0745e781cc1945189250839d53b8f5148398312831271de07306514838940292ccf039c792841c625832b8771ea28c492860c1644cbb8f60c8385ea8a2510d9dc7b065144a0c48cf042ee3d8328a2506240a8997
  | 7, 0, 10 => 0x81ca289403e31250197bb8f60ca28c4928109179d8328a2502f4bba0e7d2ea290712860c164c4966771ea28c492860c8390c3b0651483894015312599dc7989250c194520e8b0ee3d0712817aa29b9c7c781ce3d831063125015bbc0e60ca29071892500d1d8328a3124a01083e132f039c7b06250624ef2bb760ca290712881ce145ebb065146249438f41c7e5dc7b065144a0d09892eeee3d4520e250c18c498e7
  | 7, 0, 11 => 0x514838c492871ec18023a0e3124a1c7a8a6db1f1dc7a0e3124a1403708deee3d8328a250838c4c1e7514838c485b81c4a1e0bc0e5144a0c49663d6d75e0730651483894189334f039c7a8a31216c4c8de781ce3d071892501c5873b8f51483894003312d25e073062501d8c49407d2f0394520e3124a0112f1771ec18c492836683a2f380051483894166312d099c7a0e3124a03b3068d6f039c798941c4a1832e47
  | 7, 0, 12 => 0x81ca290705b1bc624b33b8f41c6249405b0ed1f1e07306250a2961989280ee3d8328a2506249fc5e781ca28943063128399dbb8f312a289432441d179d8328a41c6249402171eee3d45128281038c4b42771e838c49280b6a0237bb065144a10745e312e21e0738f60ca28c48de330f039c7b0641c62434106781cc194520e1bc2f5d3ba8a41c4a18318971f11ddc7a8a41c6249430689aec1907189250a29c7b9b7
  | 7, 0, 13 => 0x71ea2907189250bfa3e3a0e3124a1c7a8a81cdb1dc7a0e3124a1453028f8ee3d4520e31216c2c8de781ce3d4512817a50197ba8a3124a04cb8f60d1dddc7b065146246f20e8bcf0398328a1bc838c4bc9760ca290712807c2f4bbbb8f60c4a14518941cb29dc7b065144a01089917aec1945189250755073e9760ca289418974e83a2f3c0e60ca28940bd3f0fa5e073065144a0c4a0e44cf039c7a8a41c379831ca7
  | 7, 0, 14 => 0x71e838c4a8a250a9810bc0e5146249405b41cf6ddc7b06514624942464bcee3d8328a25060507261771ec194512841c60634bb065148389402117a599dc7a8a3124a02da0e912f0398328a41c4a0c4833781cc189403e0ec624a03b8f60c4a03b18941c979d83189250a290740e7acf039c7a8a250624f9b5d760ca28c4b8f2508f632bc0e514838941890b6635d451891bc839f4b068f8e838c4b8f2509e58347c7
  | 7, 0, 15 => 0x71ea2907189250c1984bb8f250a28c49e760d1f1dc7b065144a0a01892eef0394520e17ac18943b9771ec1907128312a0165b80060ca28941402cc5dda0738f5144a0c49eb65eec1945128312838bbbc8781cc189438f514624f2bc0e60c4a0c4a8a41c925dc7a8a250500c4b06684f039c7a8a3124a183229781cc18c492841c1d9ccba8a41c4a0c496660d1dde0738f60c4a04c989576e001c7b06514624d54446
  | 7, 1, 0 => 0x71e6249409960ca2a35ba8a41c6241f0de60d1f1e0738f41c4a0c4876322f039c7b065144a0c49a1760ca2907189250e3de9bb8f60c6246f28a41d145d8328a41c624bb92875cf039c7b065146249421e781cc189420e3125995dbb8f5144a0c4c0e280cb9dc7b065144a0c4c0e446ee3d4520e250579a4c7c7514838c4b8f250bd63c3b8f60c4a107189515105e0738f60c838941b359aec194520e3124a0ea83e7
  | 7, 1, 1 => 0x81ce3d8320e250190aa3b8f60ca289418940d179e073065143e0ed20e7d2f039c7b065144a0a01bf781ce3d451892508398dbb8f5144a1071894c2d09dc7a8a41c4a0c4b3f684ee3d4520e25072a0747c781ce3cc4928556839aebb065144a20720e312955dc7b065146249445e424f0398328a250625073a3781ce3d831280ec2f4a03c0e60ca28940bd41cfa5dc7b065144a107189286f039071892509d58340d7
  | 7, 1, 2 => 0x71ea29071281fc625a13c0e71ea28c4928122c4ddc7b065148386f177896f0398328a250501c7a59771ea28c49280b62663e3b8f60ca2894189132659e0738f514c18941ca46ef0398320e3124a1c7a9f760ca2907189242e3ddf3a0e250624b33065151ade0728a3124a18320e728ee3d4520e31200c9410f760ca28941892ee8390b3c0e60ca28c4a0e126379dc7b0641c4a03b0bd84eee3d451892508398335e7
  | 7, 1, 3 => 0x71ea2907128312bf1a1380071e838c49285571f198328a313039c792848af0398320e312a288fbc5771ec18c4928042779713c0e60ca28c4a0e23cfcde0738f60c838c492852eee3d8328a41c768ea8f8781cc1945128312501db3b0641c6249428a4eb0f1d4520e2502f5d3b068f8f0398328a312fa49423d771ea28c4b062508de2f3b065144a10718971f10ddc7b065144a04b189280ee3d8328a41c4a0ea8bd7
  | 7, 1, 4 => 0x71ea2907128394c1a3e3b8f60ca2894099312979e0720e312a2894306768ea29071280b6624b347c771ec18c49285142654abb065144a1071894ac971e073065148389403e17aee3d4520e250614c4b49781ce3d8320e250a28adbb8f5148385e8de60d1f1e0738f514c189418929aee3d4518925083983311760ca28c492841ce1e45bc0e71ec18c4928156b89d8328a3124a04c8938bcec194520e312f04944407
  | 7, 1, 5 => 0x71ec19451891fc91a2f3c0e71ec194512817a87ddc7b065144a0461892eeec19451282cc6250725e781cc18c492851483854bb8f3124a1072e26e71f1d8320e3121da07128782f039c7b063121d84c8de741c62494306514e3e353b8f5148389430630b12de0738f514838c49280a6ea289420e312f258347c781ca290718960c481e2bc0e60ca290703e1f0769e0738f51483983128274ee3d4520e3124a001b097
  | 7, 1, 6 => 0x81ce3d8328a250624a03c0e514838c4b06250449e0730641c1d86f1892ccee3d8328a31237869c5e781ce3d8328a3122107f3a8a41ce3c942f53125ddd8328a3124a1c7a0c8bcf0398318925083945294771ec1907189250a29593b8f5144a1831f33125dde073065146241f12847af0394520e31237978c04760ca289420e313039e43c0e71ec1907189514689dc7b065144a0a01774c2f039c798941c4a1832a37
  | 7, 1, 7 => 0x60ca28c492876683a2f3b8f3124a03b30641d225dc7b06514624942058bcf0398328a250625123a7771ec19451281322f613bb065144a0c48c441d179e073065144a0c488c114f0394520e312e3c9405e760ca290718925010645bb065144a0c4bc9281111dc7b065148389418984eec194520e312e3c9443c760ca2907189251039d73c0e60ca28941893fafa5dc7b065144a225a062eeee3d8320e312a28940eb7
  | 7, 1, 8 => 0x81ce3d83189354a295dbb065146260720e250f09e073065146249423a7d2ee3d4520e250c18c48be781cc19451892508390b3c0e71ea28942a6312501dc7b065144a107189116f03907189250ab583373771ec19451283122304b3b8f5146249424660d225e073065144a05e9402ccf039c7b065146246f224781cc19451283124f92dbb8f41c6254512854cac9e071892501d98320e7b6ec194518941c4a1c7c327
  | 7, 1, 9 => 0x81cc19451283127f41f3c0e60c4a0c4940576fa5dc7b06514838c492815aee3d4512841c62583483781ca2907306312cd46f3c0e60ca28c4a0e250401dc7a0e60c4a0c4977556f03983128312a28a03c6760ca29071282cc2f613bc0e5144a18318941cd91d8328a41c624943bd916f0398328a250f44fe96675146249420e126c1a3e3c0e71e624940994d6dcde073065142f5c792847ae001c7a8a250838c4b486
  | 7, 1, 10 => 0x71ea290718930a4a087bc0e60ca290711a312741e0720e250624b326b6e6ee3cc492860c8394546d7514838c4b06251039c6ba8a41c6249438f60d04de073065144a107189056e0020738f514624d532f671ec18c492851483805bb065144a10740e312f85d83189250a29eba0e8bcec19451283125c90745e781ce3d8318920c8c95bbc0e60ca289420e312519e07189250c196c20e7d2ec19451891bd039073e47
  | 7, 1, 11 => 0x71ec18c4928132a0237bb8f60ca28c48de41c849dc7b06514484c4940880ee3d8328a312838940ff781ce3d8328a41c2b07c3b8f5148389418960ccfde0728a250e3d831893e0ec19451283129590745e760c6254512855a83a2f3b8f41c624940760e31f1d8328a31226607128782ee3d4520e3126a98347c781ce3d8318941c3794d3b8f514838879892eecaddc7b0651462494017424ee3d4512841c625834677
  | 7, 1, 12 => 0x81ce3d8328a25050130bb06514838c492803ce49e0738f5144a0c4940198ee3d8328a250624bba42771ec194512831280e223a8a3124a18320e7d3155d8328a3128389438f8c8f0398312807c624a02bb771ec194518941c4a09b3c0e60ca284c8de312599dc79892501d84cb068f8ec194520e250734c4977781cc194520e3124a1d0bc0e71ec1945128312231dc7a0e3130389428a6e2ee3d4518941c4a1834317
  | 7, 1, 13 => 0x81ce3d071890b64195bbb0641c4a0c49665011bdd83189250a29073d78a2ee3d8320e5144a0c497a760ca290718971e4a00fbc0e514838c492871ebd5d8320e3124a010a757f6ee3d45189250c1907001781ce3d8328a3124a046bb8f5144a02d989281179d4520e250625c7b06670f038c492807cc19072d8771ec194520e3126046f3c0e71ea289418960c7cde073065144a1c79fd17af039451280b6624a03c97
  | 7, 1, 14 => 0x81cc194520e250624d6bc0e71ea28c492814ad75dc7a8a3124a04cb06912f039071895144a1c7afb771ec1945189354502223b8f514838c4928042441e0730641c4a1451890cce838940763125998347c771ea2894306006624a03b06514838c4b8f250389e0738f5144a10718909af0398320e2506253aac7760ca289420e04a624bbbb06514838c492871eeb5d4520e3124a178c048f8ee3d07128312d094537e7
  | 7, 1, 15 => 0x81cc1945128312541f4bb06514838c4b8f25046dd8328a71e4a1de989280ec1945128312971073e9781cc189420e2e4a2966bc0e5146242d92848cfa5e07306514838c482c234ec194518925080df4c5e781ce3d8328a3122249c3c0e3124a02d87641cfa5e07306514838940c4066ec194520e2510385eba6781ca28c4928132c19edbb8f60c838c4928366085d8328a41ce3cc4bcc1bcf0394512841c625833c77
  | 7, 2, 0 => 0x71ea2907128312d263e3b8f41c62410a8a250c91dc7a0e312a28942b7684f039071285146256185b771ec19451283125dd193b8f5144a0c4a2460d1f1e073063124a13ca0e7d2ec194520e234624bbbc5781c838c4928556e3d78bc0e71ec18940bd280aedd8328a250625c2a0e8bcea28941892ccc1907489781ca28c4a0e250e3d7cbb8f60ca2a071283126a5e0728a312c189420e7b8ea28c492807cc19074557
  | 7, 2, 1 => 0x81c838c492807c16c3b3c0e60ca28c4928354f25d45189250839f23068f8f0398328a41c6241912b771ec194520e3120846f3b8f5144a18347c31282de0738f51462507128264ea2907128312cd58347c771ec194512831233e223b0651483894021312e9de0730641c6255692820cf039c7a0e312c18942ab781cc1945189250094fc3a8a3124a1073e960d1e9e0738f2502f58320e5b0f0398328a41c6246f19a7
  | 7, 2, 2 => 0x60ca289420e3129701f3c0e5146249435d3d6f6de0738f51462583128266ea290718971e4a1833c0781ca289415e692839f4bc0e71ea290718921ecadd8328a3124a01f2038bcf03983128514624f3be9781cc1907128514625cbbb8f514624941eb6bb225e0730641c4a0c4876324f039c7b065144a0dfa32771ec19451892506aa2f3a8a41c4a18347c312e39d8328a250838b940e2eeea28c492871ec19074877
  | 7, 2, 3 => 0x81cc194520e250624e6bc0e5144a0c4b2f280f25dc7a8a41c4a02d9892eef039c7b0641c4a05c299781cc194512817a891f53c0e71ec189418928019de07306514838c48331bcf0398320e3124a13c83e781ce3d83189250684d9bb06514624941f87d3179e0738f41c624942a6556ee3d071280ec624bbb42771ea28940bd60c83a2abb8f5148389405b312d09dc7a0e250624bba8a6e0ee3d4520e3124a001afc7
  | 7, 2, 4 => 0x71ec19071895144a034bc0e71ea2907128382d25dc7a0e250a28c4b318f8ee3d8320e312a2894107781cc19451283120f8a2ba8a250264c496660d1f1dc7a8a3124a18320e82cec194512881ce3cc49fc771ea289420e312c19b3bb8f41c624943734d71ade07306312a289423276cee3d8328a31303894242781ce3d4505b312500d53b8f5144a0c494065f179dc7b06514838940bd844f0398312841c625c7ab97
  | 7, 2, 5 => 0x71ec194512831281810bb065144a0c497741c96dd8328a41c4a225b852eef0394520e2500f8af349781ce3d0705b5144a0dfbb8f60ca28940bd407179e0728a41cc18941ca772f0394518925016c4cbe9781cc189428a31279c1f3b8f60ca289420e313111e0738f41c4a02d87617aee3d4520e31237983309781cc194518925083812ba0e3124a14537071f22ddc7b06514378a01892eeee3d8328a3124a10742b7
  | 7, 2, 6 => 0x71ea28c492841c2582dbb8f60ca28c4a0e2510cde0738f5144a0c48cf0b6f03945306250729073e97514838c4b8f250bd5deba8a41c625c792860d205e073065142f46f20e7d2f0398320e71e4a13c8bd771ec19451892509022f3a8a312c18943b941d179d8328a3124a1073e2916ee3d4520e2506242d851781cc190712859ab0caa3c0e41c6254512871ec89e0738f60ca28c49a11bcee3d8328a2508392e0bd7
  | 7, 2, 7 => 0x60c838c4a8a251039dabb8f60c4a0c4c0e280ae9dc7b062501d8c49408bcec1945189250fa50745e771ea290718925043e3e3c0e71e838c4a8a2501b1d8328a3128389440e764f039071890b6a28943b6781ce3d831895144a1193b065146260712841cf95e07306514838c491a78af039831280ec624a03c9771ea28c482160c4a11bbc0e514838c49280aee59dc79283125dd4520e6aaee3d4512860c614c49407
  | 7, 2, 8 => 0x81ce3d83128366624a03c0e60ca290703e17a379dc7b0641c4a0aa17759aee3d4520e312d0894440781cc19451283127e12dbc0e71ec189428a3ce2f5dc7b065144a0a040e4baf039c7a0e3124a1452ce781ce3d4520e3124a0583c0e5146249403e0b6265dc7a0e312c1945128876f039831283125013abfb760ca28c492813224c10bb8f60ca29071891bb0a9d4518925016c2ca0e7d2f039c7a8a250c18c4a177
  | 7, 2, 9 => 0x71ea289420e3125dd97bc0e60ca289420e312091dc7a0e3124a20728a6e0f039451892508397c40c760ca28941667a283a2f3b8f60ca28c48211fc919e0728a41c0f983128394ee3d4520e3124a23e309771ea28c4a0e2508ce3e3c0e60c6243b12848cfa5d8328a41c6249438f85cf0398320e312e3c94074771ec194518924290a203c0e71ec19071891b0a6ddc7b063124a14520e154ee3d45128132624bbb427
  | 7, 2, 10 => 0x51483894189066c1a3e3a8a41c4a0b31892eed09dc7a8a41c4a183189096ee3d8328a250838c48817514838c49280b61641f3b8f514838c49280b7039e073063124a1451ff7d2ee3d0712860ca28c4abe760c8389428a312e3dff3c0e60c838c49280469d5d83189250a29073e98a2f0398320e25062561876760ca28c492807c83a2f3c0e71ea28c49aa280cbde0728a250838c4b8f65aee3d071280ed038c4b427
  | 7, 2, 11 => 0x60ca290712831231010bc0e71ec19450de312501e0738f514838c4928628ee3d8312841c625452ed771ec1907128514624c9bb8f60c838c4a8a564379e073065144a0c494074eea2894189684e3d073e9760c6249438f514b762f3c0e71ea289405b1322f5dc7a0e312a28943068e0ec190712851462561ac8781ce3d45128280c1929bb8f41c6249440e5141c9e0738f5144a0c4940648ee3d8328a41c4a05e4277
  | 7, 2, 12 => 0x71e83894076312c19a13b065144a0bba0e7d312ddc7b06514838c48de84eec194520e312379c7c3c781ca29071280b62f4b33b0651462410a0e250ecde073065144a0c4a0e4b6ee3d8328a2506250745f771ec194512831283912bb8f514838941c13125dde0738f51462583140348ee3cc492860c8396c455760ca2907128312e9e13bb8f51483894189182d09dc7a8a41c62583128872f039c7b065144a0c49a37
  | 7, 2, 13 => 0x5144a05ea0e7d2c1a3e3c0e60ca28c49aa41cfa5dc7a8a41c4a02d85917aee3d8320e2501d8c4977771e838c4a8a250a9a383b8f41c62494306514a45dc7b065144a05ea0e8bcec190718971ea28942ae760ca28c492841ce1e473b063124a01f28a41d145dc7a8a3124a0d0b068f8f0398328a2502f5073c9781ce3d4512831233d97b80081ce3d83189354aeda0738f514c189418934af039c7a0e2506242d9557
  | 7, 2, 14 => 0x81c838c4b06250e3d54bc0e60ca29c792831269dd8328a251039071812ccec18c4928042a29073d7760ca289420e3125c810bc0e71ea28c4b06250359e073065146246f20e42cea290712871e0f8c4b42771ec190712851462432bc0e71ec19450fe3126a9e0738f3124a14520e6aaf0398328a41c4a0c49ae781ca2907306250624e1bc0e71ec18c489920cadddc7b065143e0ed20e8bcf039c7b060ec624a01aa7
  | 7, 2, 15 => 0x81cc194538f250624a73b8f514838c485b243101d8328a250838c4a56042ec194520e2500f8bbc4b760ca28c4b8f2508f62f3b0641c6254512855a085dc7b06514838c48f73acf0398320e20c624b32b7781ce3d8320e0ec4a0dfbb8f60ca2894008312501e073063124a03b0997d2ee3d83189250a290741a781ce3d45306250728cf3b065144a0a01892cd179d4520e3124a1c7b060c0f039c7928514625831f67
  | 7, 3, 0 => 0x81ce3d83128312a29103b8f60c4a14518981c825e0738f5144a10718965eee3d831892508384b076781ce3d8312831233c3b3a8a41c4a01f0bd60d1f1e073065140f907189354ec194520e25059a073cd781cc18c4a8a41c4a1dbbc0e60c4a145189586265dc7b062502f54520e8a2ee3d83128514838c497e771ea289409981c625a13b06514838c4bc577a469e0738f60c8389415459af039c7b06514838c48b37
  | 7, 3, 1 => 0x81cc18c492807c1d84cbc0e60ca289420e1262f5dc7a8a41c624940030b6f0398328a41c5c8940f8771ec18c492841ca163b3c0e71ec1945189118379dc7b065144a0bb8bd448f039c798925016cef2e275148389416681c625a13b8f5144a01085b312501d4520e31303983128788f0398328a312e3ca01a6781cc19071890ec4a1db3b8f60ca28c4a0e2ee6a1dc7a8a41cc18c4b3f1bcf0398328a41c4a0623d17
  | 7, 3, 2 => 0x81cc194512841c5c9e8ba8a41c625c792877a16ddc7a8a41c4a183189890ec194512871e624fec5e781ce3d4520e250624e0bb8f5144a0c494060d1f1e073065144a0c49fd792ee3d4512813262583342760ca290718971e4a0173a8a41c4a1c798967b1f1dc7a0e3124a18328a4d8f0398328a250625123e9781ca290718971ebd46f3c0e71ea29831893e6379e073065144a0c48cf19af039c7b06514378a02617
  | 7, 3, 3 => 0x81ce3c9428a312839ab3c0e514839c7989250701d4520e250598c4b06684ee3d8320e3124a03b40e771ec194518981c4a09bbb06514838c492877d22dd8328a312839f492887aec1907189250a2a0739c781cc19071892509e5fdbc0e60c4a0a0166514b35d8328a41c4a0c4b85042ea28c492871ec190745d781ce3d8328a17a838d53c0e71ec18941893ceb89dc7b0641c6249428a540ee3d8328a250264c49777
  | 7, 3, 4 => 0x81ca2907189250c19d63c0e71e838c48de60caadd451892508390b3068f8ee3d8328a3126aa07444771ea2907128312cfe3e3b8f5148389418960cc21e073065144a01f189448ee3d4520e1bc625a4c7c781ce3d830995144a0dfbc0e60ca28c49662806a9d8328a41ce3c941892d8ee3d8320e250625452c8781ce3cc49285c4779aabb06514838941663125dde0738f60c4a03b09917aec194520e3124a1c0c8b7
  | 7, 3, 5 => 0x81ce3d07189250a983b3b8f60ca289440e312509e0720e3124a1c7a8a616ee3cc492860cb610745e771ec194520e25062460bc0e60c8389407617a599d8328a250500b340e2eef0398328a250310c4940771ec1894189280aee2f3c0e514838940bd5e3011e0730641c624941b339af0398328a250838c48cd760ca28c4928424839f4bc0e60c4a0c4abb280f25dc7b065144a0c494001cf0398328a2506244c88a7
  | 7, 3, 6 => 0x71e838c492851410e3e3b8f514838c49285f91f1dc7a8a250084c494065eee3d8328a25062507423771ea290712860c2f63eba8a41c6258347c250e35e073063122654512876cea28c492881cc19073e8771ea28941892ee7adaebb065144a0c498141cfa5d8328a3124a0109f87d2f0398320e5144a0c496a771ec19451892502584cbc0e60ca28c49da48cfa5e073065144a0c4940766f0398320e5144a0b31bf7
  | 7, 3, 7 => 0x81ce3d071285142f58abc0e60c4a0c4940514f5dd8328a3124a01f20e424f0398328a250624a0172771ec190728a3124a0db3c0e60c8394512837e6e5e07306514838c49cd1bcee3d83128514624f3c53771ea290705b1bc624bbbc0e71ec194512817a891d8328a250625e620e7d2ea2907189250e3c2db95760ca289420e12c624b33c0e60ca28940cf312599e073065144a0b320e4b2ee3d8328a41c626071a87
  | 7, 3, 8 => 0x81cc194518941c0946f3c0e60c838c49284eaed9e073065144a156989280ea2907189042c18943b9771ea28941893e6c1a3e3b8f60c838c4876243101e0728a41c4a18333517aee3d451282809858347c771ec18c4a8a25083a30bc0e60c4a1451893cef65d8320e312a28942ad564ee3d8320e312485452b3771ea2894189118c1a3e3b8f60ca289418927f111dc7a0e3124a145306836ee3d8328a31237a072427
  | 7, 3, 9 => 0x81ce3cc4a8a2508c9923b8f3124a02d87641d179d8328a41c4a1e8bcc2ccf0398328a31283894031781cc194520e2502f5d13c0e60ca28c492841cea1dc7a8a41c4a0c49850b6ee3d8328a3124a04cc0e771e8389418951454da13b8f41c624942ab81d1f1e0728a41c4a183189098f0398328a250958c4940771ec19450de41c626223a8a41c625c79285eb1f1d8328a2502f60720e7c8ec194512841c624c083e7
  | 7, 3, 10 => 0x71ec18c4928484a29403c0e60ca2907128312599dc7b065144a05ea0e424ee3d8328a250624a845e771ec19451891bc83a19bb8f41c624943060061d9dc7b0641ca28941892b0ee3d8328a3124a1071d8771ea28c485b25091a2f3b8f5148389430630b211d8320e3124a145274916f0390718925016d3abfb760ca2907128312f301f3c0e71e6258312846eaaddc7b062500843b189280ec1945189250085073e97
  | 7, 3, 11 => 0x71ea2907189250165833c0e71e6254512854c265e0738f41c624941b30b6f039c7a8a31243d1bb2b771ec194520e2506240abc0e60ca289409917a599d8328a250624a038f8b2f039c7b063126a8a02bb771ec18c4a0e250a2a183b065146246f3e941d179dc7a8a41c6246f10f8f8ec18c4b8f2509e50745e781ce3d831891bca29193b8f5148389417760cd01e0720e3124a18328a520ee3d8312841c624bbabb7
  | 7, 3, 12 => 0x71ec194520e250624bcbc0e71ea28c49283d6d75d8328a41c6249402107cf039c7a8a250624a0148771ea289418941c979a13c0e60c838c4a79250469e0728a41cc18941892d6f0398320e5144a0c49b97000e3d4520e250625a13306514838940212ccf45dc7a8a3124a10730660eec190718971e4a1de876771e838c4928556c1a3e3c0e71ec1945189280665dc7b065144a0c494086cee3d8328a250838c08bd7
  | 7, 3, 13 => 0x81ce3d0728a3124a0da3b8f41c6246f40e514dc1d45189250c1984a0e7d2ec194520e312e3c94410771ea290718921ecae3e3b065144a0a01892eefa5dc7a8a41c62494306852ee3d07128312a29b9c48781ce3d8312831233c65bb8f5144a0af34941d179d8328a41c4a1c7bcc17aee3c94189280a29b9c7c781c8394512854c624b33b8f60c4a1451893cf179dc7b065144a0c4a06888ec194512881ce14c49407
  | 7, 3, 14 => 0x71ea289440e41c625a43c0e71e838c490f514a9ddc7a8a41c4a05e989684ee3d8328a31226490c407514838c4b8f60c4a21fbc0e514838c4966250c75e07306514624941a17d2f039c7a8a41c6242d8de781ce3d4518960c459233c0e71ec189418919eaede07306514838c48e378aec194518907c3790745e781ce3d831892508394e3b8f5146249430641c029d07128312d09c7a8a7f6f0394520e25016cc4ba77
  | 7, 3, 15 => 0x71ea28c49280b62662f3c0e71e6258328a2508e5e0738f41c624942a76e6ec194520e250e3cc4820771ea29071891bcc1a1cbc0e60c838c49280e6e75e0738f3124a14520e150f0398328a2509852b140781ce3c943063128396d3b8f5146249424260d1f1e0738f41c4a0c4b06530ee3d8328a25062501a5e771ec1907189250a015abc0e60c838c49280f6fede0720e3124a1c78765e8ea29071892507358347c7
  | 7, 4, 0 => 0x71ea28c492860c00c4cbb065144a05eba741d179d4520e3124a1c7b068eef0398328a41c4a0b33a7771ec194520e0423e0ed3a8a41c6249403e60cc25e0738f5144a0c493d65ef03907189250c19c7a77781cc19450de3128392dbb065144a01f1403125dddc7989250a29073068e8ea28c492841c0958347c771ea2907189250759a13b8f60ca28c4928342755d8328a41c484c4966880ee3d8328a41c4a0108bd7
  | 7, 4, 1 => 0x81cc1945189250839323c0e60ca29071280662f5dc7a8a250838c4b06690ec1945128042500c4966771ea298312839483a2f3b8f5146249420e01016dd451280b6624b320e8bcec194520e312e3c93c40771ec190718925006545bb8f60c8383b0de3125dde07306514624941a107cee3d8328a17a3790745e781ce3d8312841c62465bb8f3124a14520e6ab215dc7a8a3124a087a378f8ec1945189250e3d0709f7
  | 7, 4, 2 => 0x71ec18c4a8a2508395a3b8f5144a20718940c16dd4520e312469e2b068f8ec194518925103907215760ca28c4b8f250ef44cbc0e60c838c492871e9edd8328a312085c792847aea290712860c00cc4966781cc1945189250839e93b065144a0c4bc941d179e0738f41c6258311756eea2907128313038b333c781ce3d8312841c6255dbc0e60c4a0c49663bcb89dc7a0e250a28c4ac86f8f039c79891bca29073557
  | 7, 4, 3 => 0x81ce3d07189250c19393c0e71ec19070de2a8b35dc7a8a41c4a05eb06612ee3d8328a2502f4a017775146249438f41cc1a443b8f41c4a18318930a1d9d8328a250e3cc49fd798f0398328a3124a049be9781cc19071895144a01c3b8f5148389418960cc5de0738f514624d530665ef03945306250624a03b9771ec194518948c3fa19bc0e71ec189420e312529e0738f5146249420e4c6ee3cc4a8a2508c98347c7
  | 7, 4, 4 => 0x71ea290712860c624633c0e71e838941892a2dcde0720e3124a13cb06808f039c7b065144a0a0224781ca28943063127cdef3b8f60c6243b12848d179e073065144a0c49407d2f039c7b065144a0d08bd771ea2894189280cbe41bc0e71ea28c485b2508ddd831895144a15920e7d2f039c7b063124a04c930781c838c4a8a250c19babb8f41c624943065151addc7b065144a2070bd446ec194520e250ef4c49667
  | 7, 4, 5 => 0x71ec19451892ee4a115bb8f5144a2073063127c5dc7a8a312c1894237872e001c7a8a41c4a0c2b49660ca289418941cfa613bb065146249420e7d30f1d8328a41c62494384916f0398328a3126a9c7be9771e838c49288f8a29b83c0e60ca28940f8280599e073065144a1070bd746f039c7b06514768d08f8781ce3d450de41c62597bc0e71e838c49280aaa4de0738f41c624941b3382f039451892502644985b7
  | 7, 4, 6 => 0x60ca28c492812683a2f3c0e60ca28941402ccf45c0038f51483894189094d0394512860c838c4970781ce3d451890b63f9233c0e71ec18c4a8a2504c5dc7b0641c6249440e508ee3d8328a250754c4940760ca289438f3127f410bb8f5146250712860d1f9dc7a8a41c6249405b8f8ec194518941c4a1d9c33781cc19071892509d558bb8f60ca289420e312659e0738f3128389428a640ee3d071283125dd35b737
  | 7, 4, 7 => 0x81ce3d8328a3124a05a3b06514838941892eef05dc7b065142646f1892eef0398328a2500f8c4940771ec194520e31203c90bb8f5148386f306313121dc7b065144a0c4a0e4bcf039c7a8a41c624e08de781ce3d071890ec4a1923b8f60c6249420e514a55dc7a8a1bc624a03068f8ec1945189250909c7b81760c838c4a8a250e3dfe3c0e3124a18328a41cf7dd8320e312a28942b207cec194518925080df245e7
  | 7, 4, 8 => 0x71ec194518935483a2f3c0e41c6258312871e9fde07306514838c49aa792f039c7b0641c6243b0de781cc18c4928514839ccbc0e71e838c492860ca75d8328a41c4a01f18984eec194520e3120f89443c760ca290718981c4a06e3c0e60c838c4b8f250a31d8328a250e3cc4c0e41aea289418941c96d8347c7514839c7928234625a13c0e60c83894076312e9ddc7a0e312a28943066eeee3d8328a41c4a0bb9d77
  | 7, 4, 9 => 0x5144a18318967e839f4bb8f5144a18318930a265d8328a3124a207099706f0394520e312e3c94058781ca28c485b41c4a1d9bb8f3124a010b0641cb61dc7989250a29073558f8ee3d4520e312c1893440760ca2907128312e3e133c0e60ca28c49662508a9dc7b0641ca28c4ac81bcec194520e1bc598c4977771ec18940213125015dbb06514838c48de70322de0728a41c4a0c48c40b6ee3d451280b6624a04447
  | 7, 4, 10 => 0x81ce3d8328a1f0500ed3c0e60ca28941404c2fa5dc7b065146244c8961bcec194520e81c4a0c496d781cc18c49281329d5fdbc0e71ec19451282802f5dc7b06514838c48c11bcf0398328a250624463e9771e8389428a312c1a22bb8f60c62494076133179dc7b0641ca28942b217af039c7a0e250a28c4991771e6249428a41d039aa3c0e514838c49285eaee5e073065146249423b7d2f0394520e250d259a95e7
  | 7, 4, 11 => 0x81c6249405b514839ebba8a41c6249430607d04dd831280ec624b320e8bcf0394512841c624b905b771ec194520e2502f613bb8f41c4a0aa2cd60d1f1d8328a41c2f5c7928878f03945189250bd5073e9760c838c492871ea2a093a8a3124a178c0441d179e0730641c625c79280f2ea290712860c614c4966781cc19071285146241cba8a250624bbb0641cf6ddc7b06514625071248ccf0394512860c624f9be97
  | 7, 4, 12 => 0x60ca289438f41d038c43a8a41c6249430671922de0738f514838c484e21eee3d4512841c62597c7c771ec19451890104a1233b06514624b312848d179e073065144a1120bd74eec194518981c4a1073f2760ca28c4b8f250839f83b8f5144a107140312d09e0738f60c624941b3132e838c492871ea29b9c77771ea29071891bcbf23e3b8f41c62494306514019dc7b063124a1070080ecf039c7a8a41c4a0af1ca7
  | 7, 4, 13 => 0x81cc1907128366624b33b065146249438141d239e073065144a0c488c07cf0390718960c4a155bb9781ce3d071895564a195bc0e60ca28940bd41c859e0728a250838c4a560b6ea290718960d1f0943c4771ea290718960c4a008bc0e71e838c49284d6dcddc7b065146249440e456ea290712860c6259f83e771ec18c4a8a2508ca1b3b8f60c4a20718940c1d9e0738f60ca286f0bd448f039071895144a15685b7
  | 7, 4, 14 => 0x5144a0c4b4941cfa63e3c0e514838c49285ea0f9dc7b065146249409c8bcf039c79890ecc1894237781cc1945128132625d3bb8f41c624940210b61d9e0728a250c18c49f307cec194518971e4a1073bf781cc194512807c50130bb8f60ca29071283126bde0728a312839f49285f2f0398328a250838b93f6771ec19451283128922f3b06514625c792847b0f1e0738f31226545128648ee3d8328a3124a0d54447
  | 7, 4, 15 => 0x71ec189428a41c625253a8a41c62494306719241e0720e5144a0c4966648ee3d4520e3124a0e0c7c781ca2894306312e3d013a8a250c18c4b3541d179dc7a8a41cc189418938cf0398328a3128386f3a8781cc18c492813224c3b3b06514838c4c0e250f05e0738f5144a0c485b28ef039c7b065146244c8de781ca290718965643ddcbc0e312c18942ab41cfa5d8328a3128389438f7deee3d4512860c838c497f7
  | 7, 5, 0 => 0x81ca28c490f656839f4bb8f5144a10718960cd95dc7a0e3124a03b3068f8ee3d071890b6a2894436771ea290712860ccfc5eba8a41c4a0c4b4271f011dc7b0641c624942808deea28c49280b6e3d07459760ca28c48211bc839f4bb8f5144a0c4b2f281111d8320e312e3c94279042ee3d4520e3124a0ed342771e838c4928514dce35bc0e3124a14520e6aaf5dd8328a3124a1f220e8bcf039c7b065148386819c7
  | 7, 5, 1 => 0x81ce3d0718960c4a035bc0e514839c79285ea2f5e0728a41c4a18318931aee3d4520e312d0894114771ec189428a31279c10ba8a41c4a01f1896931f1e0738f5144a1831f317aee3d4520e312c182c8de75148389440e312e142dbb8f60ca290718902a379dc7b065148389400c2eeee3d4518925016d07219781ce3d831890ec3f9233c0e71ec19451281182f5e0720e3124a1c7a75648f0398328a41c378c49667
  | 7, 5, 2 => 0x71ea28c492841cc0644bc0e5146249430641cf6ddc7a8a3124a04cb06624ee3d8328a3127692345e771ec194512831233c673b8f60ca28c4928010265e0728a312c189420e7dcec1945128132624b345e781cc19451892508b1f4bb0651462607128484fa5dc7a8a3124a18320e912e001c7a8a41c378c4b42660ca290738f250624be3b8f514838940212bcd25e0720e3120f983128556ea289405b3125dd073e97
  | 7, 5, 3 => 0x81cc18c487641c4a1d9bb0641c6249427981d22dd8328a41c624941cd3aaec194512841c020c4966771ea29071283126423e3b8f60c838c4a8a251065e0728a41c6241f10f656f0398320e25062462076771ec1894076312502223c0e71ea28c492808c7add8328a250625073e9888ea28c492860d1f1073e8771ea290718960c37a14bb06514838c492881ce19e0738f5146246f1eb6baec194520e3120841f0de7
  | 7, 5, 4 => 0x81ce3d070bd60c4a155ba8a41c4a01f05b3125dddc7a8a41c4a05eb498f8ec194512881c818c4966771ea28c492804216c4cbb065146249440e41ce45e0728a3124a02d9f87d2ee3d4512817a8918347c781cc1945189250919d9bb06514838c4921783101e07306514838940bb74ef039c7928312501832d8781cc19451892502649a3a8a41c6249410f7731f1e0738f514838940c7692ec190718981ca28943c37
  | 7, 5, 5 => 0x81cc18c49280ec839ebbc0e60c4a1071892e41d9e073065146250716634cee3d8328a41c0845e8de75146249410f41cfa63e380071e8389428a312df1a073065148389438f2e8f039831895144a1193e9771ea28c492841c16c2d3b8f41c6249428a0e31f1d8328a41c624b312839cec194520e2500845eba7760ca290712871e624153c0e71ec194518919e2d9d8328a3120fa07128484ec1945189250839f4c337
  | 7, 5, 6 => 0x81cc189420e3129583b3c0e60c6249420e4f8fede0730641c624942ad0ecee3d4512831250183455760ca289402141c625e4bb8f5146249409960d1f1e07306514624b912848cf039c7a8a41c2f487b2b771ec194520e250054c53a8a41c6246f38f60d1ddd8328a2500f907189888ee3d4520e042c18941ca771ea29071892501663e3c0e514c18941892cc8dddc7b065144a10718919cea290712804216cc49667
  | 7, 5, 7 => 0x81cc18c483e5144a1193c0e60ca29071da39a3e1dc7b065142f607128484f039c7b0641c4a064acd760ca2907189250ef5e0b9892510394537041cfa5d8328a3120f907128866ea29071283125998347c781cc194520e2507345ebb8f5148389405b17a5ddd45189250c190740e7b4f039c7b061bc838c4abb781cc194520e250540b33c0e71ea290710f312709dc7a8a250625a120e6baf0394520e31216c943b97
  | 7, 5, 8 => 0x60c838c49285140853b3b063124a03b38f41d165e0738f60c83945128162ee3d071891bcc194546b771ec19451284b8624a03c0e60ca2894189188265dc7b065144a05ea0e888f0398328a250838128bd781cc1945128312839f53c0e71ec194520e3122d9d4520e312c18943b9872f039c79280b61d8c4940781ca28c49280b6839f4bc0e60ca287f1892cc919d8328a25062419a0e8bcea290718907c4a087c7c7
  | 7, 5, 9 => 0x41c6249403e81ca29b83b065144a0c4966281111dc7a8a41c624941d50b6ee3d0712851462566b42771ec19071063125dd5bbc0e60ca28c4b8f23c919dc7b0641c6243b12886cea28c4b06250839f4c39771ea28c49283d6d763e3c0e60ca28c4899250ecdd8328a41c4a1c7989316f0398328a1bc624a03e9781cc19c79284f2624a03b8f60ca28c4928343131d8328a250624bb940792f039c7a8a3124a0d532f7
  | 7, 5, 10 => 0x71e8389428a2a8625a13c0e514838c492807c16dd8328a2502f5f4a0e8bcee3d4520e17a4a087c7c781ce3d830bd5144a1193b8f41c624940766e71f1dc7a8a41c6242d8de8f8f0398328a41c2f48d3c5781ca28c4a0e250c19d8bb065146249420e126085d8328a41c4a0c4965916ec190712881c625c2876781ca29071280b6599e8bb8f60ca28c4928343179dc7a0e3124a20728a088ee3d8328a17a838944337
  | 7, 5, 11 => 0x71ea29071283125dda13c0e5146249430641c28dd83189251039452e07d2ee3d8320e25062545424760ca28c4977250919f4bc0e71ec190710637eadde07189250a29aaa0e7d2f039c7a8a250500af349781cc18c4928132a29ebbc0e60ca28941892e4265dc7a8a25062583140884ee3d8328a2506249fa5e771ea290712860c624b03c0e60c8389428a312649d8328a41c4a0bbb8f79aec18940763125dd073e97
  | 7, 5, 12 => 0x81cc18c4b8f5144a11f3c0e60ca28c491a47af15dc79892510390728a6e4ee3d4520e3124a1831d9781ce3d8328a41c540ed3c0e60ca28941894ac265dc798925083945373912ee3d8328a41c4a060815771ec194502141c624d53a8a41c6241f3062510e5d8320e250a29619892eef03907189250e3d34b73760ca289440e312839f1bc0e60c6254512855a265e073065140f86f189280ee3d8328a1bc6250725e7
  | 7, 5, 13 => 0x71e4a107189576c1a3e3c0e5144a0c4b2f41cfa5e0738f51483894052320ea2907128312d09c7c8b771ec194512841c60625bb8f60c6249420e50b1bde0738f5148389405b17aec190712807c1d8c4977771ec18c49280421d84cbb065144a01f0bd41d179e073063124a03b1f87d2ec194518925103907026781cc190718956e419db3c0e60c4a0aa2cd41cfa5dc7a0e2502f60728a6e0f039c7b065144a0461407
  | 7, 5, 14 => 0x81ce3c94189514501963c0e41c6249438f60ca35e0738f60c6249407043af039c7b065142f46f140781cc1945189250fa50b3b0641c4a010876312599dc7b065144a130a5c280ec1945189250265c7c59781ce3d8328a3123c1233c0e71ec19071890da4bdd4520e3124a010af1808f0398328a2505005eba7781ce3d8328a250230cbbc0e71ea290705b1f0769e0738f2501d8c494065ef038c492807ca29073557
  | 7, 5, 15 => 0x71ec194520e1bc2f613bc0e60ca2894189280f25e07306250a28c4a0e58cee3d45128312838bbb2e781cc194512817a8392dbc0e41c625c79284f2bd5dc7b065144a1070bd8beea290718971e4a183478771ec19451892ee500d53c0e71ea2983128280729e073065144a1c7989426ec194520e250e9c5ec27771ec18c48995144a21b3c0e5144a02d940312599dc7a8a41c624940f7684ee3d4520e17ac18944397
  | 7, 6, 0 => 0x81ca28c4928382839f4bc0e60ca28c49aa71ef25d45128312501f4b068f8f039c7b06514624d09aa781ce3d8320e3124195bbb065144a20718970a265e0738f5144a183189124ee3d4520e250d259f95e771ea289405b0b2624a03b8f60ca29071890284a5e0738f60c4a0c4876292ec194512831259907459781c838c487660c4a1dcbb8f60ca2894189281179e0730641c4a01f15459af039451890b6e3c9423d7
  | 7, 6, 1 => 0x81ce3d451286927ccaf3c0e60c6249407641cfa5e0738f2502f54520e6aaf039c7a0e31237935b73771ec18c4a8a41c4a21bbb8f60c839451282ee6fde0738f41c62545128212ee3d83128312aeca0444771ec1945128042625123c0e5144a01f20e312cbdd8328a250264c49777d2ec190728a250624b3436771ea290712868462625bb8f60c8389407617a5ddd4512860c625073e9890ee3cc4928132a29b9c7c7
  | 7, 6, 2 => 0x81c6249428a41cc19eabc0e71e838c4ab754c419dc7a8a41c4a207189684ec194518941d178943c2760ca28c492842c83a2f3b8f60ca28940cf3125dddc7a8a41c624941c13aaec1945189250085073e4771e8389428a312dfe3e3b06250a28c4ac841cfa5e0738f514838c485025af0398328a3124a1233e9751483894306312cd410bb8f41c6258312881caa9d07128312599453738f8ee3d8320e5144a0c49bd7
  | 7, 6, 3 => 0x71ec194518941c4a009bb065144a01f0993125dde07189250c19452d57d2f0394512871e624fe85b760ca2894189182839f4ba8a41c4a01f306313121e0728a41c624941c107cee3d8320e3124a0ea87675144a01f189280c1a3e3b8f51462494306132261dc7b065146249420e4cce838c492871e9d5b9c7c760ca29071891bd039e0bb8f60c4a0c4940515145e0730641c4a0c4a8a586ec190728a250624bbbb67
  | 7, 6, 4 => 0x5148389418971ebc5a13a8a3124a17e20e7d31f1dc7a8a41c6249431a8f8f0398320e5144a0dfbb6781cc1945128126624a03c0e60ca289418971e889e0730641c6249403e0ecee3d8328a250838c4941771e838c48761bcc1a3e3c0e71ea28c4b0625021dd8328a3124a04c8967d2f039c7b06250a285ea20781ce3d4512817a83997bc0e60c838940762ccf45dc7b0641c6246f2808deee3d4520e250769a4c7c7
  | 7, 6, 5 => 0x71ec19451283122322f3b8f514838941892ee129e07306312a28942327d8f039c7989250c1907063781cc194512817a891f4bc0e514838c49280c3011e0728a250624b314065eee3d831895144a1072e9771ea2907128312c19a13b8f51462607306250911dc7b065144a0a0177896ee3d4520e250625a104a760c8389428a312b201f3b065148389418904259de0738f60ca28941bf33aec1945128042264c49667
  | 7, 6, 6 => 0x71ec19451282809862f3c0e5146246f30641cf6ddc7a8a2502f4a03068f8f039c7b06514624a01aa781ce3c9405b3125015dbb8f60ca29071891c1101dc7a8a3124a18320a8bcf0394520e3124a01d30c781ca28c489960c4a1dcbb0641c6249428a500f05d4520e3124a1c7b065e4f0398328a250984a03c9771ec194520e250624bbbb8f5146246f30641d225dc7a8a41c62583126904ec1907189250e3c3b41c7
  | 7, 6, 7 => 0x81ca28c4a0e250c19f6bc0e71ea29071da3823e1d8328a41c4a0c4b817a0ec19451892502644b03e771ec19071892ee4a150bc0e71e6249405b41cb61d4518971e4a17aa0e8bcee3d8328a2502645e977781c838c49285140f985bb8f5144a10718981ccb9e07306514838c48f63a0ee3d4520e2502f583448760ca29071283123041f3b8f5144a1831893e7179e0738f514838941c117af0398328a3124a09c3e97
  | 7, 6, 8 => 0x71ec194540e250624d03c0e60ca289420e312229e0728a250838c4b066c6ea290712860c625c7c08771ec1907128514b205ebb06514838940bd2cc5dddc7b065148389417784eee3d4512860c624f9c57760ca290712817ae0645bc0e71ec19070761f0769d4520e312e3c9430680cf039c7b0641ca28941bf7514838c492807cbf23e3c0e60ca28c4928132fa5e0738f60c8389407617af0398328a3124a1072657
  | 7, 6, 9 => 0x71ec1945189250259073b06514838c4c0e24ef15e0738f60ca289418919eee3d4518925016d07455781cc190718978a9e48d3c0e71e83983128394aaddc7b065144a0c4a0e100f039831280ec500c4966760ca2907128312e06253c0e5144a0c49405e3011d4520e250e3d83189308f0398328a2500f85ea24771e4a0c4a8a41cb89a13b8f41c6249426b6e71f1dc7a0e5144a1531892eeee3d4520e250c18c48517
  | 7, 6, 10 => 0x71ea28c48991bcc1a3e3c0e60ca289420e312e79e0738f60ca289418933aea28c492860c165073e9771e4a0c4a8a41c779a13c0e60ca28940992ccf45dc7b065144a04c89617aec1945128312055073e9771e6258312855683a2f3c0e60c838c4a8a250ed9dc7b0641c6249407583af039831890ece3c9423d771ec194520e2502f460bb8f5146250712848cd09dc7b06514624941d5132ea28c492860c839c7c547
  | 7, 6, 11 => 0x71ea29071281f0625a13b8f5148389440e30ad25dc7a8a31243d95a0e8bcec194520e25062419821781ca28c49283d6d75f4bb06514838941d5312599e0738f60c624941aa576ee3d4520e2502f57e47c771ec194512841c2f611bc0e71ea290710f394cadc0028a250625a120e7d2ce3d4520e250624608ba781cc19451892500f84cbb8f514838c492860d0b5d4520e3124a1e0b068f8f0398328a250624460937
  | 7, 6, 12 => 0x81ca28c485b1bc839f4bb065144a0c494081cf91e0720e312e3c942790b6f039c798925083971355781ca289430666a624a03c0e71ec19071280dc651d4520e312e3c9440e60aee3d8318981ca2894243771ec194512831289213bb8f5144a1071894b816ddc7a8a41c6249405b258ea29070de3125998347c781ca28c4b062508ddf73b8f60c4a20728a312799e0738f60c8389428a356ee3d4518925016d01c5e7
  | 7, 6, 13 => 0x5148389418971e5dd9e3b8f60c4a0c49773bcb89dc7b065146249422c8bcee3d8328a31317894242771ea2907189251039803c0e514838941892b8cf5d4520e3124a18305907cf039c7b06514838c4928760ca28c492871e83a08bb065148389418902a0f9d8328a3124a0e6a0e8bcee3d4520e251038c484a781ce3d8328a2806a930bb8f5146258312841d159d8328a251039071892e2f039c7928312aeca032f7
  | 7, 6, 14 => 0x81ca28c492860c265883b8f5148389418560cd25d8328a2500845ea0e7d2f039451892500f8f5b5d760ca28c492804a83a2f3c0e71ec19450991f0769d8328a250838c4bc9888ee3d071895144a183376771ec194518925068410ba8a3124a1073db60d1f1dc7a8a41cc18941892f6ee3d8320e3124a2072a1781ce3d8328a2502645eb8005148389403e312d09a07306250e3cc49fd0ecea2907128684e3cc4bd17
  | 7, 6, 15 => 0x81ca290718907c16c6f3c0e71e83894306312555e0738f41c6249428a54cea290718960c4a1c7c05781ca28c492841cbe2023b8f5144a107099312d09d8320e25103945189584f0398328a41c4a0b30bd781ce3d83189250839313b8f51483894306312009d45189250c19073e98eeee3d45128312c1907252781cc194520e31236dd4bb8f60ca2894189280849e0738f250a28c49e70b6f039c7b06312a28862467
  | 7, 7, 0 => 0x81ce3d07189250a298e3b8f514838943060b22f5d8328a250e3cc4a0e79cf0394520e3124a17ac04781cc189420e312a29e33b8f60ca290712802a2f5dc7a8a41c4a0879ca8f8ee3d071895144a207323781ca29071282ccc199cbc0e71ec194512819e985dc7b065144a0c4940302f039c7a8a250624678cc771ea2907128312c18253b065144a1c7a0e312601dc7b065146249420e850f0398328a41c3e0b31da7
  | 7, 7, 1 => 0x51483894306312cd59fbc0e71ea28c49aa60cd75e073065144a0c496647af039c7a8a2502f4f5b5d760ca29071280420f85ebb065144a1c7bcc312501c0038f514838940bd684ce3d4520e1bc624bbb42781ce3d45128312c1910bc0e514838c492871ec75dc7a0e250625a128a6e6f0398328a312500943aa771ec18c4a8a2508ca2f3b065146248d3c541d179e0738f25062583140570f03983128312aed073e97
  | 7, 7, 2 => 0x81c838c4b065144a1de3c0e5144a1831893e6cd5dc7a8a41c4a0c4985684ee3d45189250c190720f781ce3cc492841c9cdb9bc0e71ea290705b17a379d8320e312e3d4512887cee3d8328a41c62490c40760ca2907189250e05e0b989250c194520e7d31addc7a0e250625452cb684f0394520e25016c5eba7781ce3d4520e60c4a057bb8f41c4a14518959adf1d4520e3124a01f3068eeec194512871e6250745b7
  | 7, 7, 3 => 0x81ce3d451892508398c3c0e71ec18942cd3ce551dc7b065144a010989280f039c7a0e250624af2ab771ea28c49280b683a2f3b8f60ca28c492812d179e0738f41c4a1830bd530f039451280b6838c4bc9781ce3d4512841c624663c0e60c838c4a8a2501a9dc7b0641c62494005500ec1945189250e3c4cb9f771e6249407660c83a2abc0e60c4a01f20e312aede0738f5148382d928394ee3cc4928514dc10745e7
  | 7, 7, 4 => 0x81cc19451283fa624b33a0e3124a01f3065151addc7b06514378c49408bcea290712817ae3d83477781cc19450de312501e4bb8f60ca2907189355111dc7b0641c4a145189830ee3d4520e60c4a0e5439781cc190718925047d3abb8f514838c492860c00de0730641c6249428a756f039c7a8a250c18c48a1781ce3d0718956e419923a8a41c4a1c798981ccf1e0738f60c624941de5c4ea28c49280b6839f4c7c7
  | 7, 7, 5 => 0x81ce3d8328a41c3c8ed3b06514838c492871eef5d4520e250625a4b358f8ee3d8312841c6252e076760ca28941894b683a2f3c0e60ca2894033312501dc7b063124a03b2038bcec1945128312979073e9781ce3d8320e3124a0593c0e60ca28c4b8f250355d8320e3124a1c7a8a51cec194520e250e3cc4c0f781ce3d8320e3123b15bbc0e71e62507128514b8dd8328a250838a01662eeee3d07189251039433737
  | 7, 7, 6 => 0x71e6249428a6aa83a2f3b0641c4a0c49774eafede073065146246f2467d2f039c7b065148385a93b7514838c492807c16e3e3c0e71e6249409960cb61dc7b0625062507177574ec18c492871ea290745c781cc1945189250e3cff3c0e71e838c49284d6aaddc798925016d4520e8a2f0398328a250838c4836781cc18c48761bc839f4bc0e5148398312839470dd8328a3124a010a0e42cf039c7b062502f5072bb7
  | 7, 7, 7 => 0x71e838940bd60ca2a35bc0e60c83945189586379d8328a25083a2f1812ccf03983128312598a02bb771ec194518941c492203b8f514838941893951f1e0738f3124a1451f56baee3d4520e250d24af448771ea29070de81c625a13c0e71ec18c4a0e2504c1e0738f514838940482bcee3d8328a2505dd0725d771ec189418951450220bc0e71e838c492856ec91e073063128389428a7d6ee3d45128312501833097
  | 7, 7, 8 => 0x81c838c4928514e3d7a3a8a41c6249438f6091f1e0738f41c4a03b15e692f0398328a2502f4a03e9781ce3d4520e3123698d3b8f60ca289418928050ddc7b0641c4a0d99892eef039c7b06250624f3876760ca289403e3128392f3c0e71e838c4a8a22ecade071283125998320e5b0ee3d07189250dc14546f771e8394512820c625a13c0e5146249420e12616de073065144a0c489932aec194520e250624c3b817
  | 7, 7, 9 => 0x81ca289420e312cbde4bb8f60ca2894189118085dc7a8a41c6246f31a8f8f039c7b06250838c4867760ca289420e7d22f613bb8f60ca289440e312269e0730641c6241f0761bcec194512871e838b9177771ea28c4928132c1a2abb8f60c4a1451893ceb21dc7b0625055166a0e8bcee3d4520e60c4a2071c8771ea29071280b65de25bc0e71ea28c4940250c6de0738f250a28c49e76acf03907128514625833797
  | 7, 7, 10 => 0x514838c4b8f250bd410bb065144a0c4b8f28110dd8328a41c4a0c497774eec194512841d039f4988781ce3cc49283d6b61aebb8f5148386f18960cd09dc7a8a250c18c49f3042f0398328a41c4a01998c771ec194512804250130bc0e71ec19071283666fddc7989250a29073558a2ee3d4520e25016c5ec7c781ce3d4505b41c624d53b8f5144a0c4b2f41d179dc7a0e5144a0c4977648ee3d8328a313038922467
  | 7, 7, 11 => 0x71ec194518925025a103c0e60ca289403e17a501dc7b065144a05ea0e4bcf039c798925016c3b099771ec19071282eea2964bc0e60ca28c492871e8a9dc7b065148386f1892eeee3d071285146260737c7514838c492860ce3dcabb8f41c6254512860cad9dc7a0e25062545280684f038c49284d6dcd073e975144a0c496660c83a2abb8f514838c49280a11f1d8328a41d0389418939eee3d4520e3124a18334f7
  | 7, 7, 12 => 0x81cc1945189132379f4bc0e60c625c79284f2265dc7a8a3124a0e0a0e8bcec194518941cfa4943ef781ce3d8320e0ec2f46f3b8f5146249430641c115dc7a0e250a28c4b066f6ec194520e2500f85ec27771ec18c49285148222f3a8a250624a03c960d1f1d8320e3124a14503e824ee3d8328a2506252e099781cc19071280ec2f5d3bc0e71ea2907128382729e07306514625c792826af039c7a0e5144a0dfb247
  | 7, 7, 13 => 0x71e838c4a8a25045e3e3b065144a10725c312599d8328a41c4a1c78bd84cf0398328a41c4a0c4969781cc189407641c625e4bb8f60ca28c492801080ddc7a8a41c4a18318930aec194520e3130389412a760ca28c492841d039c1bb065144a0c4966407179dc7a8a3124a1ae9eb8aaf039c7a0e0ecc18941ca781ce3d8320e1bca28dfbc0e41c4a02d876312599dc7a0e3124195bb068f8f039c7a0e312a28940567
  | 7, 7, 14 => 0x81cc19071284f2624b33c0e60c838c49284eafedcc49280ec839f4b068f8f0398328a3124a1233c9771e8389428a312c19be3b8f41c6249405b0b21d9dc7a0e31208583128556ee3d8328a250ac8c4940781c838c4a8a250c91db3b065144a0c4c0e280f21dc7b06250838c4c0e574f039071892500f935b73781ce3d83189514500d13b8f60c6249407641d179e073065144a1c798913aec18c4928500839f4c6f7
  | 7, 7, 15 => 0x71ec194512840c624bbbb0641c6254512871f0d5dc7989250a290730689eee3d4520e2511f0c4b42771ec194512831250213bb06514e3c941892810f1dc7b065146260712810af039c7a8a25016cc4a24781cc19071891bca29db3c0e514838941895e2cf5e0738f5144a04c95e692ee3d4520e313038941107514624942467d2c1a3e3b8f60ca28c4a0e12c379e0738f60ca28c48cf1bcee3d8328a3124a12345e7
  | 7, 8, 0 => 0x81ca289420e2e4c19a4bc0e5148389415e2ccd25e0728a41c4a0c4b350b6f0398312851479cc496675148389418971ed0a053a8a3124a18320e7d3225e07306250a29071892def0398328a3128388f3c5781cc194518907c2646f3b8f41c62494003514dcde0730641c4a0c4a8a748f0398328a25062507082781ce3d8320e250624d9bc0e71ea28c4928466d75d0712851462561b068f8ee3d4520e31208487b2b7
  | 7, 8, 1 => 0x81ce3d4520e31239d95bc0e71e838c4a8a250c91d8328a41c4a207189720ee3d8328a2506251245f741c6249403e0ecc1a3e3c0e71e838940bd4d6dcdd8328a41c624941cd042ee3d45306250624bba37771ec194518981c4a06a3b065144a10718981ce21dc7b063124a03b20e8a2f0398328a250624a0216760c838c492807ca0237bc0e71ea2907189354cbddc7a0e3124a1452938f8ea28c49280b7039073e47
  | 7, 8, 2 => 0x81cc18c492841c24c3b3b8f41c62494121514dc1dc7b06514838c48de81cec19451892508381282175146249430641ce3e433c0e60ca2894189280519dc7a8a250625071eb684ee3d4518960d1f094244771ec194512817a8922f3c0e60ca2907128312e9ddc7a8a25062583140906ec194512813224cc4977771ec194540e250624a7bb8f3124a14520e60d215dc7b0651462410928484ee3d4520e250c18c480d7
  | 7, 8, 3 => 0x71ea289430667e624a03c0e60c838c4ab755a419dc7b065143f8c497748cf0398328a41cfa494174781ce3d4509960c4a0e53b8f60c838940762ef12de0728a25016c4c9892ccee3d451892806a98347c760ca29070bd81c4a1e0ba8a3124a01f30641d225e0738f60ca284c8bd1bcf039c7a8a41c625831a4771ec19451892504e22f3b8f5146249405b41c849e073065144a0c4940056f0398328a2502645eba77
  | 7, 8, 4 => 0x71ec18c48215144a1193b8f41ca28941bf60d1f1d8328a41c6241091a78aea28c4928132fa58347c781cc194520e17a378b33b8f5146249405b0b2265dc7a0e2501d85eb068f8f039c7b060ec838c49aa771ec19451892502662f3b8f60ca289440e31225de0730641c4a0c495258eee3d8320e2502f54046f781ce3d83189354a29713c0e60ca2894099312f25d4520e312c189440e770ee3d4512841c624c085b7
  | 7, 8, 5 => 0x5148389405b0b2624b33b8f5146249420e60cc49dc7a8a3124a10705b430ee3d8328a3124a107008760ca28941892cc83a2f3b8f5148389418960d095e0738f312a289430645ef0398328a3124a0d09cd760ca289420e312e3dfa3c0e514e3c942f5312501dc7a8a41c4a0c485b31cea290712871e625e605b760ca28c49281262644b3b8f60ca28c4a0e1bd0a1e0728a41cc1894166394f039c7a0e312a29530de7
  | 7, 8, 6 => 0x41c6254512876cc1a3e3b8f60ca289418981c819d8328a250838c0b8f2ccec194520e250624bbbb3781ca28940bd60c839edbb8f514838c49281cf1f1e0728a2506258314078ef0398328a71e4a0c499f771ea28940bd60c83a44bb8f5144a0c48cf60d1f1c0040e60ca28c49aa7d2d039c7b063124a1451e8781ce3d4520e2502e58b3b8f5146249430613307dd8328a41c4a0621892eef039c7a8a250624a004d7
  | 7, 8, 7 => 0x81ce3d8320e5144a0693b8f514624941eb6bb179e0738f60c4a0c49e7576f0398328a31283894134781ce3d8320e5144a09cba8a3124a01f09960d1f1dc7a8a312c1907128874ea2907128312d09c7b81771e838c4928042a29b83b06514839c7989250739dc7b063124a04ca8a8a2ee3d8320e312adc83436781cc18c4a8a250839733c0e60c6250712871e9f5dc7b065144a0c488c116f039071892501d978c047
  | 7, 8, 8 => 0x81cc194518925024c4cba0e3124a1c7a8a60d1edd831283125dd4520e7aeec18941892cca2907451760ca289420e2e4624bbbc0e60ca28c4be923c919e0738f60c4a0c4940556f0398320e312598941b2771ea29071288f8615a4bc0e60ca289418927cfa5dc7a8a41c4a0c4b49890ee3d8320e3124a14542c771ea2894140312d263e3c0e71ea28c4b062508dddc7a8a41c624940210b6f0398328a41c625c79a67
  | 7, 8, 9 => 0x71ea289420e8bc625a43c0e5148389418906616de0738f60c6246f1de5c4ec190728a250ab4c4977771ec19451281325de25ba8a41c4a1c7966312d09e0738f514625070de630ee3d8328a042378c4940781ce3d071892509b9b9bc0e71ec1894076312891e0738f41ca28c4b06230f0394520e312c18940e5771ea28c485b1bc83a2f3b063124a14520e71f141e0720e3124a183076734ee3d07128312615453737
  | 7, 8, 10 => 0x60c6249407681c839f23b8f5144a04c8bd60d1f1e0738f60ca284c989354f0390712860ca28c4abd781c83894306312cd43b3c0e71e838c4a8a25013ddc7a8a3124a1073018f8ee3d4512860c624f9b3f781cc1945189250281f4bb065144a01098941c96de0738f51443cc4940656ee3d07128312a28bbb30781c62494306514e3d6a3b8f514838c492860d1f1dc7a8a41c625830031bcec194512841c958c49777
  | 7, 8, 11 => 0x71ea2894306312839b33c0e60ca28941cd312501dc7a8a41c6249405b612ee3d07189250addb9c7c771e62494021514839aabb06514838c4b8f77a379dc7a0e250a28c4b06598ee3d451280b6500c4977781cc19451283125c8fc3b06514838c4928079051d8328a41c4a0c483e316ec194520e250598bbc4b781cc19071895144a1cc3a8a250624bbb4241cfa5e0728a41c4a0c4b0674af039c7b065146247f2467
  | 7, 8, 12 => 0x81cc189420e312aede4bb8f60ca289420e312039e07306514838940332ccec194520e312e3c94010771ec194520e25030625bc0e71ec19451282b2501dc7a0e312a28942a68f8f039c7a8a3124a0d085b781ca2907189250c19a73a8a41c4a05e96660d1f1e07306514838c4966354f039c7a0e312c18940d9781cc18c4928514838143b8f60ca2907121312759dc7a0e312c189428a8d8f03983128312e3ca02b97
  | 7, 8, 13 => 0x81ce3d831892502394b3b8f60c4a1071893021d9dc7b0641c4a0c4953596f0398328a312838943b3771ec190712804255166bc0e60c4a03b099312599e073065144a1070bd7d4f0394518925026578c04781cc194520e250624623b8f60ca2894189281111e0728a41cc189438f38af039451280b62f5073e9771ec189418957683a2f3c0e60ca2894025312501dc7b063124a03b20e424ee3d8328a3125009442b7
  | 7, 8, 14 => 0x71ec194512831250219bb8f60c8394512837f0d9e0738f3124a18320e438ec19071285146260738b771ea289402141c62597bc0e60ca29071892502b9dc7b06514624c092848cec194520e250624b2bd0760c8389438f514625623a8a41c4a1c798960cf3dd8328a250501c79662eeec194520e250e14c4977771ea28c4b062510391b3c0e5146249420e0b6e51dc7b06514838940152eeea290712807c624bbb427
  | 7, 8, 15 => 0x81c6249430641cb61edbb06514838c4bc52350f1e0728a41c4a01f05b17af039831895144a1c7a30781ce3d0718960c4a0973c0e60c6249428a41cf5de073063124195ba0e7d2f0398328a250838c4972771ec18c4a8a25103918bb8f5148389410f313121e0730641ca28c492836aec1945128312501f4c5e771ea289410f3125023e3b0641c4a1c79897981d9e07306514468c494078aee3d45128312d24f9c7c7
  | 7, 9, 0 => 0x71ea290712817a5dda13b8f514838940de312d09e073065144a0c4966448ec1945189250266073e4781cc19451283128392b3b8f514838941891731f1dc7b065144a10718917eec19071895144a1db436781ca2894306312cd44cbc0e60c838c4928514ab5dc7b0641c4a1450bd848ee3d4520e3124a183350760ca28c492871e83804bb06514838941892cb129d4520e250e3cc4b06812ee3d4520e3124a0e0c4d7
  | 7, 9, 1 => 0x51483894189684e3de83c0e71ec18c49280c4779d4512881c625a120e7d2ee3d451283125dca032f771e4a0c494081ca29b83b8f3124a18328a41d1d5d8328a41c4a20718907aec1907189250e3c3b39b760ca28941892ee7e1f4bc0e41c6249430607ca35dc7989250779713068f8f0398328a3124a0fdbe9781cc194518947a4a1e2bb8f41c4a14518981ccc1e0720e312e3d4512854aee3d4520e3124a0e08217
  | 7, 9, 2 => 0x71ea28c4b0625083a31bc0e71ea289430631251de0730641c6241f10656ef039c7a8a25016cc4940771e838c4a8a250c1a1a3a8a3124a18320e7b7155e0730641c6248d28a55ef0398328a250838c4944771e83894189684a2937bb8f60c4a14518941cbb9d8328a2500f8c49408bcf039c7b06250838ad2cd771e838c49288f8a19b9bc0e5144a0c4b8f280cb5dc7b0641c624940210ecee3d071895144a15905b7
  | 7, 9, 3 => 0x81cc19451892500d50b3c0e60c838c48de4eafedd8328a3124a1c7a0e8b2ee3d8328a250984a0444771ea2894306312839303b8f514838c4928656d09dc7a8a41c4a02d98984ef039c7b0641c624d52bb7514838c485b71e4a21e3b06514625c792841d169dc7b063121d86f20e8bcec194520e71e4a0c49d2781c838c4a8a250a9956bb8f60ca28c4928132849dc7a8a41cc18c49851bcee3d8328a250838c48187
  | 7, 9, 4 => 0x81cc19451282806252dbb8f41c6258312881ca1de0738f3128389428a6beee3d8328a25062410942760ca28941892cc839093a8a41c624944045e31ddd8328a251038c4a0e7ccf039c7989250a2907047781ce3d0718921eaad95bb8f60ca2894189302265d4520e60c4a0c4977772f039c7b06514838c4999771ea29831283125021cbb8f60c838c4a8a2510d9e0730641c4a0c48330ecee3d8328a3123792345e7
  | 7, 9, 5 => 0x71ec1894076280624bbbb065144a1c7989798265d8328a250624bba0e7d2ee3d8328a2502f4a045e781ce3d45189250684e0bb8f41c6249428a6e71f1e0728a250500b3306692f0398328a2502f4a03c9781cc19071892500dd47bc0e71ec1907189366379d8328a41c4a0c4c0e70af039c7a8a250838c494875148389403e81c625a13c0e5146249405b41c859dc7a8a3124a18320e432ea289418960cd09073e97
  | 7, 9, 6 => 0x81cc18c49285c4779ebbc0e71e838c48de514c91dc7a8a41c62583128222f039c7b063124a0d0876771ec19451280422f5123b8f41c624943065141f5dc7a0e312a289440e606f0398328a2505c907261781ce3c94189280a29aabc0e5144a18318941cf79e0728a41c625e2af5234f0398320e312419c7aaf781cc19451892806a9f4bc0e71ec19070bd20cadddc7a0e3124a03b306612ec194512841c604c49667
  | 7, 9, 7 => 0x81ce3d8312828055166bc0e71ec19451892802cdd8328a41c4a0b31777a2ea290712807c62583342771ea2907128312cfc2dbb8f3124a135b7341d179e073065142f4942467d2ec1945128312e3d07258760ca289420e8bce3cc43c0e60ca28941bf41cfa5e07306514838c48de74eec194518971e4a107465771ea28c492860c838f63c0e60c6254512841cac1d8328a41c4a1e61892ccf039831280ec2f5073e97
  | 7, 9, 8 => 0x60ca290712881c6241fbc0e71ea289405b280985e0738f5144a0c494065eec1945189250259073e9781cc194512831233df4bc0e60ca281f1892806a9e0738f41cc1945128396ee3d8328a250838c4807781ce3d451283122302dbb065148389403e3125dde0730641c4a1452c317aee3d8328a3124a010899781cc19451892507e1f4bb8f5146249420e60c261dc7a8a41c4a05ec0e684ec1945189250839f048b7
  | 7, 9, 9 => 0x81ce3d83128514624483c0e60c8381f28a2506fde073065144a0c4833132f0398328a250e3c5ea22781cc190712807c1d85ebb0651483894021312599dc7a8a250838c4981690ec1945189250f050745e771ec194518913237a2f3b8f41c6249410f5571f1dc7a8a41c624941158f8ee3d45189250c190705a75148389418960c59a23bc0e71ea28941893e616ddc7b065146249420e4ceee3d4520e60c4a0e51c67
  | 7, 9, 10 => 0x71ea28c4928132c1984bc0e71ec19450bd2806a9d8328a3124a10709607cf0398328a2506246783e771ec194520e2505dc5ebb8f5144a0a0306313121e0738f5144a0e0989280e838c49284eafed8347c781ce3d83128514624a4bc0e514838c4b06250ee5dc7b06514625070081bcee3d4520e2502f583342760ca286f1892cc83a2f3c0e71ec19071282a86fde0738f60c6249428a450f0394520e3124a178bb97
  | 7, 9, 11 => 0x60ca289438f41c6252bbb8f41c624941b360d1f1dc7b0641c6249428a5a2f039c7989250b610735d771ea29071283125dc5d3c0e71e838c485b250aade0738f60c4a03b189280ec194520e71e4a0c49d1781cc1945189250839f4bb8f60ca289440e312841dc7a8a250838c4b2f906ee3d8320e3124a159076771ec194520e1f05dced3b8f514624940213d6d75dc7b06515038c4a061bcee3d4512831283901b427
  | 7, 9, 12 => 0x71e838c4b06250aae1cbc0e5144a0c4b0641c941d8328a71e4a0c497747aee3d4512860c62507468781ce3d451891bcc191bbb8f60c8389407631309dd8320e3121d9c7928878ee3d4520e3120842d8de7514838941892ccc1984bb8f60c4a1452c8312501d8328a250500b31892eeec194520e81c4a0c49cc781cc19451281322f5f4bb8f60c6254512841d149d8328a250624a0381916ea28c492860cf6d0745e7
  | 7, 9, 13 => 0x81c6254512854c839f4bc0e60ca29071282ccf45dc7b065144a10709617aee3d8328a3124a004212771ec190728a2506fcde3c0e71ec194512817a33dd4520e250625d3b068f8ee3d8328a250304c4940771ea290718960c4a0733b8f60ca2907128312755dc7a0e312a28943248f8f039c7b062506249e2bb781cc1945128342624b33c0e60ca2894189280335e073065146244c8931bcea290718925043dc7c777
  | 7, 9, 14 => 0x71ea2894189280bf23e3c0e60c838c4966250a7ddc7a8a3124a183099622ee3d451890b70389424275144a0c4b8f41c7e1a13b8f514838c4b2b21f0e5e0728a41c624941cd0b6f039c7a8a250624f9b2f760ca29071892500fa073c0e71ea2894261280cbdd8328a3124a10703e822f0398320e17aa28943b6771ea29071891bcc1a3e3c0e71ec19071892501bdd4520e312c189438f900f039831892501d9072167
  | 7, 9, 15 => 0x71ec19451284482f613bb8f41c6249410f5151ade0738f60ca28c492843ef0398318941c4a1453b0771ec189402141c6255dbb8f41c4a0c4b06514afdd8320e3124a14538f838ee3d451280b6838c4c44781ca28c492841c0942dbc0e60c6249423d5149d5d8328a25062507166886f0394512860c838c4a4f771ea290718925007184bb8f60ca28c4c0e2806a1dc7a8a3124a10705b82cf0398328a2500f84c8bd7
  | 7, 10, 0 => 0xe3d8328a3126aa2f338f60ca290712817b039e0738f60c4a0c488c0ece00207306514624d53c9681cc18c49285142654a3c0e514838943063120eddc7b06312a28942b2132f0398328a41c624620de771ec19450de312502223c0e60c8394512871e6edd8328a312485073e9880f039071895144a15303e771e838c492881ca29493b8f41c4a18318967e1d9e0738f60c4a14518914cec194512871e7f4c49777
  | 7, 10, 1 => 0x71ea289418940cc1a3e3b065144a010989280fa5e0728a3124a107306620f0390718971e4a17a87675146249405b7d283a2f3c0e71e6242da8a2508c9dc7b063128389428a8c0f039c792860c624f9876781ca29071890b6469e2bc0e71ec194520e1f0769e0738f60c4a03b1404c2f039c7b0651462469a27781ca290718971e4a1853c0e60ca28c48de41cecdd8328a3128389440e7e2ee3d451890b6838944337
  | 7, 10, 2 => 0x81cc194518971e4a11ebc0e60ca289418927cf25dc7b0641c62545125880ee3d831283125dca02bb760ca28c4b8f2510391e3c0e60ca2894140312599dc7b0641ca2894189378f039c7a8a250838b1b49751462494306006839f4bb0641ca28942b2312599dc7a8a41c6249440e632f03983189250779713e9771ec194512813262613bc0e5146249430641c7b5d8328a312265c7928878ee3d4520e251038c48ba7
  | 7, 10, 3 => 0x71e8389428a312c1a393b8f5144a183059312501dc7a8a41c4a0c48488f8f0398328a3124a04ca16771ec194512802a624a03b8f60ca289418913222dd8328a41c4a0c496684eec194520e250624b343c781ce3d0728a250a985ebc0e60c6246f28a41cf5ddc7a8a3124a11bb068f8ee3c941892eec19072d8771ea289430641c62624bc0e71ea2983128312679e07306514838c49721bcec194520e3120f890c407
  | 7, 10, 4 => 0x81ce3d83128280a29263b8f41c6249428a6dd1f1d8328a2500841f189280ee3d071280ec625a4c7c781cc18c492841c9f2003c0e71ea289430617a885d451892500f82da0e8bcf0398328a41c6252b0de781cc1907189514ab46f380071ea2894140312d09a07306514624940d37d2ec18c492871ea2a072dc760ca28c492877a839f4ba8a3124a04c89360d1f1d831892510394520e7cef0398328a3124a0d0bd27
  | 7, 10, 5 => 0x71ec194520e17a486203b8f514838c485b2510e5d8320e3124a14503e51cf039c7a8a0b6378c4940771e838c4a8a250c1a3fbc0e60c6249428a41c781dc7a8a3123f9233068f8f0394520e250c18c4b93781ce3d831892804a14e3b8f60c838c48210ec379dc7a8a250838c4b2f888f0398328a3124a1071d4771ec194520e250624d83a8a41c624943060060f9e07306250a28c4b8f400f039831892500f8ef2e27
  | 7, 10, 6 => 0x60ca28c48de71e83a2cbc0e60ca289418971e7f5dc7b06514838c492802cec194520e3124a1de83e781ca2907189250704e6bc0e5144a02d98941c96ddc7b0651483894189336f039c7b063124a116ae2771ec19451894844a2203b065146249420e71ee7ddc7a0e312a289432486cee3d45128312d2507489781cc19451892500950b3c0e71e838c487621ecaddc798925083a2f28a6e4ee3d4512860c6259f8997
  | 7, 10, 7 => 0x81ca28c4b8f250bd44cbc0e60c838c492839a1d9dc7b065144a0108bd280f03983128514624f3ac3771e8389405b0ec624bbba8a41c4a18333f312599dc7a0e3124a14505b522ee3d451280b62f50745e771ec19071891bca2a1b3a8a41c625a138f250f15e0730641c62545128060f039c7b0641c418c49b7760ca289420e7d25c8bbbc0e71ec18941bf41cb89dc7b065146249409926cf039c7a8a2507290735d7
  | 7, 10, 8 => 0x81cc194512828059930bc0e71ec18c4a8a25035de0738f60c4a0c4940196ee3d071891bca29b9c7c751462507128766c1a3e3c0e60ca289420e31220dd8328a41d038c4b851bcec194520e250626073a6771ec19451892509062f3c0e60ca289408c312599d45128312501c7b068eeee3d4520e250c18018bd771ec18c487681c4a1213c0e71ec18940bd3bcb89d4520e250624623068f8f039c7a8a3124a1831f47
  | 7, 10, 9 => 0x71ec194518925091a223b8f60c8394512881c6f9e0738f60c4a0c4940576f0398328a31209494246781ce3d8328a2502dd123b8f5148389430631257de07306514625230fe766e001c7a8a41c4a0e547c681c6249430641ce3d6b3c0e514838942f5312599dc7b062501d907189888f0398318925083812876781ca28943063e6624b33b06514378c497741cfa5d8320e71e4a13c9892eeee3d8320e312a289401a7
  | 7, 10, 10 => 0x71ec18c487641c4a219bb8f60c4a1451e73125dde073065144a0c4a0e428e6249428a41cf5d8347c771ea2894099312d263e3a8a250838c497260d1f1e0730641c6249428a53cf039c7b06250624a014a771ec18c490656e83a2f3c0e71ea290730622a769e0738f3124a18320e5b0f039c7a0e25016caa2cd771ea290712860c6260abb8f41c624940214d6dcdd8328a41ce3c943bd17aec1945128312501e4c5e7
  | 7, 10, 11 => 0x81cc19451891bc7e1f4ba0e312a28942ad60d1f1dc79283125018328a8d6ee3d8328a3124a123433760c624940767d283a2f3b8f41c6243b12821f1f1e073065144a10718932aec194512871e624fec5b771e6249430641d0396bbc0e71ec18c48762508c9e0730641c6243b11a78af0398320e312a28940ea771ea29071282bc5dda4bb063124a1452e27d3179d4512860c624c2a0e7d2f039c7989132c18942ab7
  | 7, 10, 12 => 0x81ce3d4518913243d95bc0e41cc18941892ccaadd8320e312a289440e714f039c7a8a1bc624a032f781cc18c4a8a250839f63b8f514838941892bad09d4520e250598c4b498f8ec1945189250919f4c5e760ca289440e312819f33b065148381f0de3125dddc7a8a312c18942378c6ea289420e3129598347c760ca29071890424a1e0bb8f60ca28c4821132379e0738f3124a14520e3c2f039c7a8a3124a04c9327
  | 7, 10, 13 => 0x71ec194520e3124a2113b065144a20738f30e501e073063124a0d9a0e7d2ee3d4518925043d07489771ec1907189250a0a37bb06514838108de312599e073065144a0c4a247d4ea2907128312e3cb2b42781ca2907306250624e23b06250a28c4ac341d179e07306514624940847d2ec194512881c62503385781cc19071892509e5db3c0e71ec19451891e66a9dc7a8a3124a18320e8aaee3d45128312d090745e7
  | 7, 10, 14 => 0x81ca29071891bcc19dcbb065148389417717ae9dd831892500f83b20e8bcee3d8318941c4a1452e8771e8389428a0ec625a13c0e71e6249430641c23dd4520e250c18c498507cf0398328a3124a0e6899781ca290710f31259995bb8f41c6249407681cdc1dc7a8a25016c4c9892eeee3d4520e25016cc4c48781ce3d0718925010d35bb8f5144a02d9892811f1dc7a8a250c18c4a0e682f039c792860c624f9ada7
  | 7, 10, 15 => 0x71ec1945128132626223a8a41c4a02d9663125ddd451892500858320e7b6f0398328a3124a0128997514838c49280b6e0645bb8f60c838c4928366755d4520e250625c7b42668ee3d8328a41c2f46f177760ca28c483e25091a2f3b8f60ca28c4928407179dc7b065144a0a01894bcf038c4a8a250c91073e9771ea28c492860c838523b8f60c6249428a41c77de0738f41c6249405b0ecf0398320e5144a0c49ba7
  | 7, 11, 0 => 0x5148389418970ac1a3e3c0e71ec183b0de312501dc7a8a250c190718930cf0398328a312379073e9760ca28c492841cf82473c0e60c838c492871e9e5d8328a250838c4977792ec194540e250624b3242771e838c492860ca1a453b8f60c838941890ec64ddc7a0e312c1a3e12850ef03983128312838b32b9771ea29073062505dce53b8f60ca289418941c971dc7a8a41c62583128258ee3d071285146256405b7
  | 7, 11, 1 => 0x81ce3d831285146250dbb8f51483894306312075e0730641c4a0b328a58aee3d45128312d0907368760ca289420e31259a223b8f5148389418918216de073062501d8c4a0e4b6ee3d831895144a119461771ec19451892806aa2f3b065144a1c798941cfd5e0730641c624941b307cea28c492871e8398347a781ce3d8328a25033c463b8f41c6243b3062510e5e07306514624d5140792f039c7b06250984a02bb7
  | 7, 11, 2 => 0x81cc194518925024dd03b8f60ca28941bf41d179dc7b06514838c49d51bcf0390718907ca2894324781ce3c94306514624f23b06514624940997d3179dc7a8a3122649410f8f8ee3d831280ec2f50745e781cc1945189132469e2bb8f60c4a14518941d14dd8328a3124a107021722f0398328a3124a12325b781cc194512871e624a2bb8f5146249409912c16ddc7b065146244c928866ee3d4520e250c18c28bd7
  | 7, 11, 3 => 0x81cc194520e3120f86f3c0e71ea289405b17a891e073065144a0c49f8792ec194520e250624b3433781ce3d07128312551923c0e60c838c4928514b41e073065148386f1667a2f03983128514625073d9781ce3cc49280ec839aabc0e71ea29071282bcd25dc7b065142f4942468bcee3d4520e2505dda144b771e83894189684a2a37bc0e60c838940bd4eafeddc7a8a250838c4b06884f039c7b06250625451e77
  | 7, 11, 4 => 0x71ea2894189280cbe3e3b06312a28943b641d179e0738f60c838ed1b31f0f039c7a0e312a289430d781cc19071285142f5d23c0e5146258320e250eede0738f60c838941b317aee3d8328a25062467c5e760ca28c4928010839f4bb8f60c6249420e0ed069d451892507e1f4b068f8ea290712821e624b347c781cc194512831233de4bc0e60ca28941892cc8c9dc7b065144a0a00bd84eec194512841cfa4c4bf47
  | 7, 11, 5 => 0x60ca29071892cc4a2173c0e60ca29071282cc74de0738f2501d90718965ef039c7a0e17aa2894324771ec194512817a8922fbc0e71ea28c49280b6265dc7b0641c4a166ac82a8ec194512841c24cc4977760ca28c492807c2662f3c0e60c625073e92509f5e0738f250624a026b6e6f0394518960c4a11bbb9781cc194538f2505b8a03b065144a20718940cfa5dc79892502660728a6e0ee3d8328a3124a2072077
  | 7, 11, 6 => 0x60ca28c492841c0201f3c0e71e4a107189514cb1d4520e3124a1dcb068f8f039c7b065148385e8de771ec194518925083a263c0e5144a0c4a0e2cccb5e07306250838c4a8a5d6f0394518960c4a11bbe9781ce3d4518925091997bc0e71ec1945128312661d451892500842da0e7d2e838941892cd03945370771ea289420e312c192fbc0e60ca290712817ae9de07306312a289420e7b0ee3d4520e3124a18fc7c7
  | 7, 11, 7 => 0x71ec194518925083a2f3b065144a20718940c0f9e0728a41c6249438f5eeee3d831283125014046f781ce3d07189250a99b9bc0e60ca289409931296dd07128312e3d45275684f0398328a250838c4bc9781c838c492851416d483b8f60ca29071892ee6a9dc7a8a2506250713f684f039c7a8a41cc18941ca771ea28c489960c4a21cbc0e5148389405b312599e0738f60c62545128110ec194540e250624a03c17
  | 7, 11, 8 => 0x81cc19451891bce3d1ebb8f60ca2907189251085dc7b06250838c4abb888ec194518925083849896771ec1894076132624bbba8a41cc18941892cd0e5dc7b065144a04c8bd8bcee3d071280ecc18c4c48771ec19071895144a0093c0e60ca286f140312599e0738f41c624941c10ecee3c940763125018347c75146249420e7d2c1a3e3b8f514838c49280b216ddc7a8a41c4a0c48150b6ee3d4520e3130386f3197
  | 7, 11, 9 => 0x60c838c49280ece0645bb065144a05e96641d179dc7a8a41c4a1830bd84af0398328a31237869be9781ce3d8328a250500d8bb0641c625c79284f2ef5d4520e250624bbaf1808ec1945189251039063e9771ea28c492841cc1a0fbb8f5144a18318941d15de0728a3120f98312846eea29071892500841f05b760c838c492881c1d9ce3c0e71e62494099514d55e0738f41ca2894306370f0398328a3123f9233e97
  | 7, 11, 10 => 0x60c838c492881ca293b3c0e514625c7b062508fdd4520e250599e8b068f8ee3d4518941c4a1834627000c194512841c5c8bbb40e250624b328a41cd55e0738f60ca28c48cf354f03945128312501833db771e6254512854c83a2f3b8f41c6249430650d1bddc7a8a41c4a0af189684ee3d8320e25062564076771ec194512841c0205ebb0641c4a03b1663125dddc7a8a250624a0306912ee3d4520e3125dc9431e7
  | 7, 11, 11 => 0x60ca28c492881c8384a3b8f51483894189692d09dc7b0641c4a0c48c10ecf039c7a8a41c4a1831ac760ca28941897d2502223a8a41c6249403e60d1f1e0738f60c4a04c95459aee3d8328a251039030bd781ca290718921ee3d933c0e71e6249420e5aadcddc7b063124a14520e8a2ee3d4520e3124a08747c771e838c4a8a250c923fbc0e60ca289420e312309e0730641ce3cc4928364f039c7b065144a03f9407
  | 7, 11, 12 => 0x81c838c492871e16d3bbb8f60ca29071891bc66ddc7a8a41c4a090989684f0398320e250550b32cd760c838c4b8f25103944bb8f41c4a18328a312609e0738f5142f58312846ef0398328a3124a049a0e771ea290712804216c5ebb06514838c4c0e2500b5e07306514625c792810cee3d4512831283983368771ec19451283125dd123c0e71ea2894099312cbddc7b063124a04c8960ecf0398328a3120f87f2467
  | 7, 11, 13 => 0x71ec19071285146240dbc0e71ea2907306250345e0738f60c4a03b0bd448ec19451283125dd073e4781ca289420e31259997bb06514624943e93f1165d4520e250c199a9892eef039c798925083969b73771ec194520e2505de25bb8f41c4a0c4a8a4d6d09e073065144a04c89317aee3d4520e2506257fc7c7514838c49280b6e3e3bbc0e60ca29c79893fa379dc7a0e3124a03b2fc8f8f039c7a8a3124a02a21a7
  | 7, 11, 14 => 0x38f514838940bd60d1f1e0738f60ca2907189354f039c79280b6838c4abb781ce3d8328a312685233b065144a01f189281111dc7a0e3124a183076836ee3d8328a250624a00ce7
  | 8, 0, 0 => 0x81cc194520e3124a01f032871ec194520e25062410815881cc194512841c625c793e860ca29071892500fa0748b860ca289420e7d3038c4c4b881ce3d8320e2502f545154871ea290712860d1f0c4985881ca2907189250e3d8330c881cc1907189250e3d45037871ea290718925016e072fc860ca290712881c084c49668001039c7b063124a03b099781ce3d45189132c189410f881ce3d451890b6838940fe881ce3d8320e2502f5452cd860c838c492871ea2a072748
  | 8, 0, 1 => 0x81cc1945189250e3d070a0881ce3d8320e3124a1452d2881ce3d45128312c18a032f881ca290712871e625832f6871ec194520e2502f607177881ce3d8328a41c6246f128881ce3d8320e250a285ea9980010398320e2501d8c4966781ca290730625043cc4966871ec194518928103894440871ec19071891bd03945280871ec1907189250a2a07075881cc18c492871e8394527c881c838c492860ca29c7c0d80010394520e3124a178c04781cc19451892508381f0358
  | 8, 0, 2 => 0x60ca290712871e6260744a871ec194520e3124a2071d580010394520e250c18c4b35771ea290718981cc1894126881ce3d4520e312c189432b881cc1945128312501c7be9860ca290712817b039c7c8b881ce3d8328a3124a1070f3860ca290712807d038c4c4b860ca28c4b8f2504690745e881ce3d4520e3124a18331f8001039c7b065144a0c4a24771ea28c492841d17983489860ca290712881c625c7bd0860ca2907189250e3c10b92871ec194520e313038941298
  | 8, 0, 3 => 0x81cc194512841c624a03c9881cc194512871e0f8c4940871ec194520e2502f60744b8000e3d8328a3124a107212781ca2907189250c19c7b96871ec194520e3130386f0dd871e838c4a8a2504198347c871ec194518981c83894241881cc194520e3124a1c78f6871ea2907189250c181081c881ce3d8328a2506245ea24871ec19451283125dd07203871ea29071891bd0398347c881ca28c492860cbc5073e9871e838c492860ca2935c6b8000c1945189251039073e47
  | 8, 0, 4 => 0x60ca28941892eee3d071f8881cc194518971e4a1071fb8000c194520e250e3cc4bcc781cc19451892508381f216881c838c492860ca29c7b6a881ca290712860c625c7bcb881cc194520e250e3cc4829881cc18c4928514b89073e9871e838c4928514a018347c881ce3d451891bcc19071eb871ea290718960c4a20710e881ca29071892500f9832f1881ce3d831280ec838c4a618000e3d8328a250838c4981771ec19451283125010745e80010398328a250264c49667
  | 8, 0, 5 => 0x81cc19451892503e1073e9860ca2907189251039c781e881cc18c492807ca29072e2881ce3d83128514838c4a4c85146249438f60d0110745e881ca290712817ae3d832f1881ce3d83128312b35072e2881cc1945189250839c7ba0871ec19451892507690745e871ea290712881c625832ff881cc18c4928514779073e9871e838c49280ed039832fc881ce3d8328a3123f894246860ca290718981c4a1c7b84881cc1945189250919073e9881ce3d831890ec838940fe8
  | 8, 0, 6 => 0x10398328a41c4a0c4833781cc194520e250625c78bb881cc194520e71e624941d0860c838c4928042e3d453fb881cc1945128312f45073e9860ca29071891bd039c7b818000e3d8328a3123790745e781cc18c492807ca29071de881ce3d8328a41c6246f19c881ce3d071890b6a28942b7871ec19071895144a207471881ca2907128312c18b333d881ce3d0718960c4a1452ab881cc194518907c83894246871ec1945189251039072038000e3d8328a41c624940217
  | 8, 0, 7 => 0xe3d8328a250500c4977781cc194520e1bce3cc4966881ca290712860c625c7c0b881ce3d07189250cad45373881cc1945189250265073e9860ca290718981c4a090bc1881ce3d8318941c4a14522d881cc194520e07c624940f8881ce3d8312817aa29072e2871ec194520e250084c48bd860ca290718981c4a1c7bc1881cc194520e71e6249411d881ce3d8328a250264c4a61871ea29071892510398305d881cc190712871e625452c7881ce3d8328a41c624a01aa8
  | 8, 0, 8 => 0x81cc194520e2500f8c4bd1881cc1945189250e3d071f88001039c7b06514624941a1771ea290712881cc18c4b40871ea28c4928133039832fc881ce3d8312817aa29071de881ce3d831892508383b21d871ec194520e3124a010814871ec19071895144a083436881ce3d451892508382da1a881ce3d8320e250769452cd871ea28c492841c7ad8347c881ce3d8328a17a83894246881ce3d8328a312264940fe8000e3d4520e3124a183309781cc19451282cc838c4a618
  | 8, 0, 9 => 0x71ea28c492860cd750745e881ce3d4520e250c185e8b9881cc1945189250839f4825881cc19451892500f907099881ce3d8328a41c4a0c48d0881cc194520e312e3c9402c881ce3d8328a41c2f4940f88514838941892cd039832fc871e838c492881cc194536f881ca28c492860c839c7bdb881cc194520e2503f8c4966881ce3d8328a250838c48cf80010398328a2502f5073e97514838c492881cc19c7b8c881c62494306514dcd073e9881ce3d83128514625669e78
  | 8, 0, 10 => 0x71ec189428a312b350745e881ce3d8328a2508384c8bd871ea290712860d1f0c4c84881c838c492871ec194527e871ea29071890b7038944408514838c492871ee058347c871ea28c492860c83a07455871ec190712881c62545283881ce3d0712831255183373860ca290712881ce3cc4987871ec190718981c4a1452b580010398328a41c4a01f0bd781c838c492807cc1945373881cc194520e2502f5c7bd1881cc194518971e8389411e860ca29071892eee3c943c58
  | 8, 0, 11 => 0x60ca2907189042e3c9411a860ca28c492841d039f4c8e8000e3d8328a41c4a0c4c277000c194520e312e3c9443c771ec194512841c6260725c881ce3d831895148389422e85148389438f3125998347c871ec189428a3125510745e871ec194518925080e0745e881ce3d8320e3121d8942b7881ce3d83189250a2907070881ce3d0712817ac19453738001039c7b065144a0c4940760c838c492871ea2a0748f8000e3d8320e312a28942b2771ea28c492860c83a071ea8
  | 8, 0, 12 => 0x81ce3d07189250c182d876881ce3d4520e3123798332b881ce3d8328a3124a10722780010398328a3124a107216781ce3d8328a2502f4c4940881ce3d83128312a28a013c881cc18c4a8a250419073e9881ce3d8318941c4a1450fa860ca2907128312e3cbb965881c838c492871ea298336d881ce3d8328a312838940f0871ec19451283125dd0745e881cc1894189280e3d453fb881ca28c49280b6e3d073e9871ea29071892510382dc17871ea2907128312c18bb95d8
  | 8, 0, 13 => 0x81cc190718907ca2894106871ec19071895144a207105860c6249440e514a01073e9881cc194520e71e4a0c496e881ca2907189250e3c1f05b871ea290718981c4a1832fe871e838c492860ca2a0748a871e838c492881ca2983302881cc1907189250e3d45023881cc194520e2506241f18c860ca28c492841d179c7c8b881cc194520e250624b30c4881cc194520e312e3c943c5871ec194520e2506245ec27881cc194512871e625e89fd871ec19071285141d8c49778
  | 8, 0, 14 => 0x71ec194512831312d0745e8001039c7b065144a0a0261781ce3d4520e25057983349881ce3d8320e3124a03b06d881ce3d4520e2506242d990881ca28c492860c839c7b578001039c7b065144a0c488c781ce3d8328a3124a107268881ce3d071895144a183378871ec194520e81c62494123881ce3d8320e250418c4954881ce3d4512860c838c4963881ce3d8320e250551452cd881ce3d83189250779072e28000e3d4520e250c18c4b3f771ec1945128042838c49408
  | 8, 0, 15 => 0x71ec194520e042624941da871ea290712860c6260715d871ec190718981ca28942b3881ce3d8320e17aa2894106881cc19071892cca28942b7871ea29071892503798347c881ce3d45128312d250735d860c838c492807d03945280881ce3d8328a3124a1070d3871ec19071283125dd4546f881ce3d4520e3124a1830da80010394520e312e3c942f5781ce3d8320e250a28c486e8001039c7a8a250c18c49f3781ce3d83189132a28942b7871ec194520e81c4a0c49d78
  | 8, 1, 0 => 0x81ce3d8328a250838c487f881ce3d4518941c4a1830fb881ce3d8320e3124a03b28a8001039c7a0e312c18942ab7000e3d4520e250625a4c7c781cc1945128312e3ca03c9881ce3d8328a41c4a0c49b1881cc1907189250a281f28f881ce3d4520e2506242d852881ce3d45189250c182d89985146249420e7d30398347c860ca290712871e62607165871ea29071892510382d8598514838c4928042e3d83404871ec19451892510390745e871ec19071890ed038944408
  | 8, 1, 1 => 0x71ea2907189250c182d859871ec1907189250a2810819881ce3d0718960ca28942a7871ec18c492851483a074518001039c7a8a41c62487b2b781cc194538f250468c4940881ce3cc492851483983380871ec1945128312838bb93f881cc18c49280ece3d073e9871ec19451891bd0390720385146249438f60cbc50745e8000e3d8328a41c624108de771ec190712817b03945280881ca290712860c16cc4966871ea290718960d1f094126871ea2907189250cad8347c8
  | 8, 1, 2 => 0x81ce3d8328a250625070b78000e3d4520e25016cc4977781cc1907128514625c7ac3881ce3d8328a3124a0ed1a1860ca290718971e4a1e2bbd860ca290718971e4a08d43c860c838c492871ea2a0746e881ce3cc492841cb8983373881cc1945189250919c7be98514838c492807d0398347c860c838941892eee3d45275871ea28c492841d17983301860ca28c492841d179c7b87881ca28c492860c7ad073e9881ce3d8328a41c3e0941da871ec194520e313038940e08
  | 8, 1, 3 => 0x71ec19451892509190745e881cc19451891bce3d071f8881ce3d4512841c6258313d871ea290712817b0398347c871ec194518913303894440881ca28c492807cc19071eb881ce3d4518925043d0735d871ec18c4928514b890745e8000e3d8328a250838c4c44771ea290712860c578c497780010398328a3124a107025781cc1907189250e3c1f076871ec194520e2505de0744b871ec19071892510394546f8000e3d8328a3130389424270010398328a41c624941cd7
  | 8, 1, 4 => 0x60ca28c492881ce05073e98000c1945189250fa50745e7000e3d4520e3124a087c7c781c838c492860ca29c7bf78001039c7b06312a2894232771ec18c492851483a071dd871ec194518925083a0742080010398328a41c6248d3c5781ce3d8328a31283894084881ce3d07128514625831518000e3d8328a31283894433760ca29071892cd03894440871ea28c4928042c190735d871ec18c49285147790745e871ea29071282eec18c4b49871ec194520e251038c480c8
  | 8, 1, 5 => 0x81cc1945128312599073e9881cc1907189250e3d45275871ea28c492841c80d8347c881ce3d8328a280624941da871ec194518925103907017871ec194512841c6260713f881cc194512841cfa4c4bf6881ce3d0712860ca28c4ac0881ce3d07189250c183b071881ce3d4512817ac19071eb881ce3d831895148389410c871ec19451892503e10745e881cc1945189250265c7be9871e838941892eec194526b881ce3d8328a41c6246f0d0871ec194520e250484c49778
  | 8, 1, 6 => 0x71ec1907128042a28c4954881cc1945189250e3c1f099881ca2907189250bc583404881ce3d8320e3124a1452a2871ec1907189250a2a0741d8001039c7a8a41c6249405b760ca29071892500fa07381881cc19071895144a1c7bb6881ce3d83189250419072e28000c19451892500f90745e760ca289438f312f450745e871ec194520e81c4a0c497d871ec1907128042a28c4acd881ca2894189280e3d834048000e3d0718925103945370771ec18c4928514838ef4518
  | 8, 1, 7 => 0xe3d8328a2502f50745e781cc18c492841cfa54540085146249438f41c7e18347c871e62494306514dcd0745e881ce3d0712860c625452c1881ce3d07189250a298330e881ce3d4520e25016cc48bd80010398328a2506250725b781cc194520e2500f8c4966871ec194520e250084c4977871ec194518941c4a2074668000e3d4520e312c1894439781c838c49280b6e3d453fb881ce3d4520e250c18c495e8001039c7b06514378c4940771ec19451892502650745e8
  | 8, 1, 8 => 0x81cc1907189250e3c3b073881ce3d831892508394508e871ec194520e31303894121860ca2907189250085c7c8b860c838c492871ea2a073f8881ce3d8328a3128386f227871ec194512881c625072068001039c7989250a2907355771ec194520e3130389400f881ce3d83189250a284ca96871ec1945189251039072128514838c492860d1f1c7b8c8000e3d8320e2501d8c4977781ce3d4520e250c18c4b49871ea290730625043cc4977860ca290712817b039c7b818
  | 8, 1, 9 => 0x81ce3d45189250c184c891881cc19451892508384c893881cc18c492841cfa54527c8001039c7b0641c4a0aa2cd781ce3d83128514838c495a881cc194520e3124a01f12b881ce3d4520e312c189404e881ce3d4518960c4a107237881cc194520e2502f5c7966881ce3d8312841c625452bb881cc194520e312379c7bc5871ec194512881c838c4981881ce3cc492860ca29071f5881ce3d07189250c194526b881ca2907189250c181f03a8514838c492871ec1a072f08
  | 8, 1, 10 => 0x71ec194520e3124a010c0e881ce3d8328a3128386f0d3860ca28c492881ce3d0720c881ce3d4520e312c186f0da881ca2907189250c181f30c881cc1907189250a281f037881ce3d8328a3123f907246881ce3cc492860c838f5ad8881ce3d0712851462583331871ec194520e250084c4c4b881ce3d451283125018335d881cc1945189250379073e98001039c7a8a250838c4b2f760ca290712881ce3cc4bcd881cc18c4928514839c7adb860ca290712871e626073cc8
  | 8, 1, 11 => 0x1039c7b0641c62494076771ec194512841c624a0444881ce3d4520e312c189410f871ec19451891bd0390745e881ce3d83128280a28c4acd871ea28c492860c838f5c55881cc194520e3120f8940de881ca290718925043dc7af1860ca28c492841d179c7c8e871ec194518981c838941248000e3d8328a250264c49777000e3d4520e250c18c4c487001039c7a8a41c624941c1781ca28c4b06250cad073e98000e3d451283125018347c781ca2907189250e3c2d8578
  | 8, 1, 12 => 0x60ca28c492871e838fc459871ec1945128281038c49778000e3d8328a41c4a0c48c1781cc194520e3124a0ed1cd881ca290718907cc189432b881ca29071890b6e3c9411a881cc19071892501d9c7bfb881ce3d8320e312a283b0de8514838c4928042e3d832f1881ce3d83128280a28c4954881ce3d4520e3124a1833528000e3d8320e250a28c4ac87000c194520e250598c49777000c194520e3124a1c0c8b771ec18c4a8a2504190745e871ec194518981c4a1072058
  | 8, 1, 13 => 0x60ca2894189281039c7c8b8001039c7b065144a05ea24781cc194512871e838c4a598000e3d4520e3124a17e47c771ec194518925083a2f008871ec18c4928514a010745e871e838c492860d1f14548a881cc190718971e4a1452b1881ce3d8320e5144a0c49bf881ce3d0712831257945373881ce3d8328a41c2f4940de8000e3d8328a3124a04c896781ce3d8320e2501d8c48bd871ea290718925103983309881ce3d4518941c4a1832338514838c4b8f250f158347c8
  | 8, 1, 14 => 0x81ce3d07189250c1945055860ca290712871e625e8bcc881ce3d83189250a29070ab871ec18c4928042a29071de881ca290718971e4a1833278001039c7b0651462494099781ca28c492860c839c7c0c881ce3d4520e60c624941c2871ec194518904283894246881ce3d071892509ad45373881ce3d451280b6838c4940860c838c492881ce3d453f9871ec19071891bd0394546f881ce3d4520e17ac189432b871ec18c4928042a29072e2860c838c492881ce3d452888
  | 8, 1, 15 => 0x81ca28c492860c839c79e98000e3d8328a41c4a0c4815781ce3d8328a250264c48bd871ec1907189250a014546f881ca2907189250e3d83061871ec18c492881c839452e1881cc194520e3124a1c7baf871ec194520e042624940f880010398328a41c4a0c4966781cc18c4928132e3d453fb871ea28c492841d1798347c860ca28c492881c80d073e9871ec19451282ee838c4a61871ec1945128281038c4c4b881ca28c492871ec19072018000c1945189250085073e97
  | 8, 2, 0 => 0x81cc194520e2502f4c4966871ec194520e25062607427860ca290718971e4a20743c8001039c7a8a3124a0f5b5d7000c194520e3124a01083e781c838c492871ec194536b871ea29071283125dd832fc860ca2907128042e3cc4bd18000001c7a8a41c4a0c4b42681ca290718925016dc7c04881cc1907128312599453fb871ec194520e2503f8c4977871e838c49285141d98347c881ce3d4520e0b6624941da8000e3d4520e3124a183059771ec19071895144a2072b28
  | 8, 2, 1 => 0x81cc194520e3124a1c78db881ce3d4512841c624a032f881ca290712871e6258333d881cc19071890ece3c9411a881ca2894189280e3d832f1871ec19071892510394528b871ec194518925008507099881cc19451892507e1073e98001039c7a8a41c6242d8de781c838c492860ca29c7a69881ce3d8320e2506243b194860ca28c492807d03907203881cc19071892509d5c7bfb871ea28c492860c7ad0745e881cc19071891bce3d45275881ce3d8328a41c624941aa8
  | 8, 2, 2 => 0x81cc194520e250e3c5e8bb881ce3d8328a250838c4a61871ea290712860c6260733f871ec194518941c4a207240871ec194512841c62607469881ce3d4520e1bcc18c4b49881cc19451892500f9071f8881cc194520e250625c7ba7881cc194518941cfa49411e8000a2907189250e3d83477771ec18c492841d17945476871ec194512817b039072038000e3d8328a41c4a0108bd771e838c4928042c1945373871e838c49285151bd8347c881ce3d4520e1bcc18c495e8
  | 8, 2, 3 => 0xe3d07189250c194546b781ce3d83128312501451de881ce3d07189250c1945043871ea2907189251039832fc881ce3d4518925016d0735d881ce3d8328a31250094246881ce3d8328a312838940fe881ce3d4512860c62507254881ce3d071891bcc194526b881ce3d831280ec838c4940860ca28c492871ee050745e881ce3d83128312501452e2871ec194520e31237a07121881ce3d831895144a1071e3871ec194518941c4a2070fd8001039c7b06250838c4abb7
  | 8, 2, 4 => 0x81cc194520e250468c4966871ea2907128312d260747c881ca290718971e4a1832f5881ce3d8320e0ec624941da8000e3d4520e3124a02dc7c771ec190718925048545280881ce3d8328a2503e0c4940871ec18c492841d17945285881ca28c492871e839832f8881ce3d4520e3124a0ed1c1881cc1945189132e3c9411a841c6249438f5149d58347c860ca289438f3125990745e80010398328a250624a03e9781cc194512817ae3d071f8881ce3d4520e3124a02d8508
  | 8, 2, 5 => 0x1039c7b0641c6243b0de781ce3d4520e3123798310f881ce3d071280b6a28c4954871ec190718925103945005881cc1945189250f15073e9860c838c492871ee054546f881cc1945189250e3c4c893871ec1907189042a289410680010398328a2500f8c49407000e3d8328a2506250725e771ea29071283125798347c881cc1945128280e3cc4bd1871ec194520e313038108de881ce3d071280b6a28c4acd881cc18c492871ea29072dd881c838c49280ece3d834048
  | 8, 2, 6 => 0x71ec194512841c626074448001039c7b065144a05e940781ce3c94189280c1945373881ce3d8328a2506244c997881cc194512841c500c4966871e838c49285149ad8347c871ec190718925008545280881ce3d07189250a282da93871ea29071892504858347c881ce3d83189250a290721d871ea28c492881c8398335c871ec19071892eea28942b7871ea29071280b7038c4977871ec194520e3124a20742a871ea2907128312d258347c881ce3d8328a250264c49408
  | 8, 2, 7 => 0x81ce3d4520e250625833168001039c7a0e3124a135b73771ec194512881c838c4a5d881cc194518941c4a1c7bb3881ca28c4928132e3d83404871ec194518941c4a207433881ce3d8328a132624941da871ec19451892503790745e871ea290712860c16cc4977881cc194520e250e3cc48c48000e3d8328a41c4a05ec277514838c49280b7039c7c8b881cc194518971e4a10723d871ec190718981c4a145282881cc194520e3120f8943c5881ce3d4520e31243d8332b8
  | 8, 2, 8 => 0x1039c7b065146244c8de781cc194512871e838c4972881cc18c49285141d9073e9871ea28c4b06250cad0745e871ec194520e250626070bc881ce3d451892509198335d881ce3d8318941c4a1452ea871ea29071280b7038c4c4b881ce3d4518960c4a087a37881ca290712831259983404881cc194520e17ae3c943c5881ce3cc49280ecc190735d881cc194520e2cc624941da881ce3d8320e312419452b7860ca28c49287d30390745e871ea290718925043e0747c8
  | 8, 2, 9 => 0x81ce3d8320e2501d8c4acd871ec190712881ca28c4ac9881ce3d8320e312a28942b780010398328a41c378c4966760ca28c492807d0390745e8000e3d071892501d98347c771ea290718925043d8347c881cc194512841c625c7a56881cc19071895144a1c7aad8000e3d8320e3124a14046f781ce3d4512860c838c4a53881ce3d8328a2506244c88c881cc194512871e625071fd8000c194520e313038943c1781cc18c4928514839c7bd7871ea29071892500858347c8
  | 8, 2, 10 => 0x71e838c492881ca2983370881ca2907128312c18b315c881ce3d8328a250418c4940800103945189250c19073db781ce3d8320e2501d8c49548000e3d45189250c1907489781cc194518941c4a1c78fc871ea290718960c4a207439860ca2907189250485c7b81871ec194520e3125dc94440871ec190712851462566ac8881ce3d8312841c624a02bb871ea28c4928042c19071eb881cc19071892500f945076881ce3d8312841c625452ef881cc194518941c4a1c7a3a8
  | 8, 2, 11 => 0x71ec189418928103945280881ce3cc492860c83945273881ce3d8320e250a283b0bd860ca28941892eee3d073e9881ce3d8320e3124a1450f4860ca290712881c625c7b85881ce3d451892502658335d860ca2907189251101c7c8b881ce3d45189250c190721a881ce3d8320e3124a14529b871ec19071280ed038c4977871ec194512817b0390745e881ce3d4520e3124a02db06881ce3d071895144a15baa6881ca290718925016dc7af1860c6249420e7d30394546f8
  | 8, 2, 12 => 0x81ce3d83128132a28c4acd871e838c492881cc1945286871ec194518925080d0745e881ce3d8328a1bc838c4a61881ce3cc492851483983355860ca2907189250085c7b81881ce3d8320e312a289406d881ce3cc49280b6a29072e28000e3d451892502658347c771ec194520e251038c498a881ca28941892ccc190735d881ce3d8312841c62545247860c838c492807d0394546f871ec194520e250624bb8c1860c838c49280ed039c7c8b881cc194520e312e3c6f0db8
  | 8, 2, 13 => 0x71ec194520e31303894440881cc19071282cca28c4acd871ec190712817b0394546f80010394518925016d073e9781ce3d83128132a28c4954881ce3d8328a312379070fe871ec19071280ed038c4c4b881ce3cc49280b6a29071de8000a29071283125998347c781ce3d8328a2508385e8b7881ce3d8328a41c4a0c4950860ca290712871e0f8c4977881ca28c492871e83983359881cc18c49285149d5073e9881cc19451892507e1c7be9881ce3d451890b6838942468
  | 8, 2, 14 => 0x60ca2907189250e060748b860ca2907189250e3e07414881cc19071892500f945275881ca290718960c4a1c7bb9881ce3d83128514625071e7881ca2894306312579073e9881cc1907128514550c4966881ca28c492871ec1907358881ce3d4512841c6258332f871ec1945128133038c4977881ce3d4520e0b6624940f8871ea290712860c62607448871ea28941892810398347c871ea29071891bd039832fc860ca290718971e4a207119860ca2907128042e3cc49668
  | 8, 2, 15 => 0x71ec190718925103945078881ce3d4520e3124a1831c1881ce3d4518941c4a183321860ca28c492871e83a073e0881ce3d45128312501831eb881cc1907189250f15453fb860ca28c4928133039c7c8b881cc1945189250e3d073e9881ca2894306312d25073e9871ea2907189250c1a0741780010394520e3124a01f05b781ce3cc4928514838ef355881ca29071280b6e3cc4bd1871ec1907128514626072c8860ca29071282cd038c4977860ca28c492871e7e10745e8
  | 8, 3, 0 => 0x71ea2907189250bf20747c881cc190712817ae3d45275881cc1907128312a28b3152871ec194520e3124a20744e881cc190718971e4a1e2a79860ca2907189251039c7800881cc18c4928514839c79dc860ca290712831259a0748b881c624943065149ad073e9881ce3d4518925016d07099881ca290712807cc18c495e871ec19451892510384c896881c838c49280ece3d832f18000e3d4520e250624bbb42771ec194520e251038c48c1860ca28c4c0e250485073e98
  | 8, 3, 1 => 0x71ea28c4a0e2503f98347c881c838c492807cc194526b881ce3d8328a3124a04c889860ca290718907d03894121871ec190718981ca2894125881ca290718960c4a1c790d8001039c7a8a41c4a02d8bd771ec1945128133038c4c4b881cc194520e3124a01f38f881cc18c492871e839452de881ca290712807cc18c4b49881ce3d0718925016d45373871ea289420e3129858347c871ec194520e3130386f42a871ea28c492860c83a0735a881cc194520e250599c7bd18
  | 8, 3, 2 => 0x60ca28c492881c085073e9871ec194520e3124a010929881ca290718960c4a087bb9860ca2894189281039c7b81881ce3d4520e31243c9432b8000e3d8328a250624a045e781ce3d83189250919452e280010398328a250624a03c9771ea2907189250bf18347c881ce3d4512841c62583369881ce3d4520e250c18c4990881ce3d831892501d9072e2871ec194520e312084940de881ca290712871ec18c4976881ce3d4520e2502f58315e860ca29071282cd038c4c4b8
  | 8, 3, 3 => 0x81ce3d831895144a083232871ec194520e251038c4815881ca28c4928132e3d832f1871e838c492860ca2a0726a871ea2907189042c189432b8001039831892501d9073e9781ca28c4b0625043d073e9871ec194520e17b03894121881cc18c492871ea29071ff881ce3d07189250a2983071881ce3d831892501d9071de881ce3d4520e2502f583349881ce3d83189250779452e28001039c7b0641c624832b7781ce3d831890ec83894246881ce3d83189250839452968
  | 8, 3, 4 => 0x60ca28c4b8f250f150745e881ca2907128312599832f1860ca29071892510381083e871ec1907128312a28bb95380010398320e250a28c4ac3781ce3d4518925083983091860ca28c492881c83901be48000e3d4520e251038c4b42781ce3d451892508382d854881cc194518941c4a07f3b3881ce3d4520e250c18c4852881ce3d8320e0ec624940f8881cc1945128280e3cc496680010398328a3124a1233e9771ea2907189250c1a07059881ce3d0712817ac194526b8
  | 8, 3, 5 => 0xe3d8328a41c4a0c4977781ce3d451892507ad8335d881ca290718971ec1894120881ce3d831892501d9070998000e3d4520e25062583342781ce3d83189250265452e2881ce3d071890b6a2894106881cc194520e312468943c5881cc190718971ea289411f881ce3d8320e312379452b780010398320e3124a01f076781ca290718907cc189410f881cc194512841c62530a56881cc19071280ece3cc4bd1860ca2907189251039c7b92881cc190712871e6254527a8
  | 8, 3, 6 => 0x81ce3d4520e17ac189410f881ce3d071892501d983373871ec190712881ca28c4983881ce3d4520e312c182d8de881ce3d8320e3124a03b12f881cc1907189250a29c7873881ce3d83189250265451de871e838c492881ca2940370881cc18941892cca29072e28514838c492871ec1a07477871ea29071892510398301c881c838c492871ea29832fa871ec1945128312838bba5e881ce3d8328a312264942468001039c7b06514624a01aa771ec194520e251038108bd8
  | 8, 3, 7 => 0x81ce3d8328a250625072248001039c7b065144a0c48cf760ca2907189250e3c1081e8514838c492871ec1978c77881cc1945128312e3ca013e881ce3d8328a132624940f8881cc18941892cca29071de871ec194520e2502f4c4977881cc19451892cc838942468001039c7b0641ca28941bf771e838c49280b70394528080010398328a3124a04cbe9781ce3d8320e312a286f29b881ca28c492841cfa58340c8001039c7b0641c4a03b0bd760c838941892eee3d453fb8
  | 8, 3, 8 => 0x71ea28c492860c839aec89881ce3d8328a3124a04c93880010398328a3124a01f099781cc19071892509d5453fb881cc1945128132e3cc4bd1881ce3d0718960c4a14526e871e838c492860ca2a0746b871ec194518925008507203881cc194520e2503e0c4966871ec18c49285141d90745e871ec190712851462607153871ec19451892510390709c871ec194520e3125dc941d680010398320e312a28943b6781ce3d8328a250378c49408000e3d8328a3124a1070967
  | 8, 3, 9 => 0x81ce3cc4928132c1945373881cc194512841c264c4966871ec194512881c6250725e881ce3d8328a41c6249413b8001039c7b06514838c4928771ec194520e31237a07440881ca2907189250f1583404881ce3d8320e250a28c4864871e838c4a8a250add8347c881ce3d4520e3124a02d92d871ea290718925016e0747c881ce3d45189280c189432b881ce3d8320e3124a1451b3881cc194518941c4a1c7bf3881cc194520e250598c4bd1881ce3d8328a312500940f38
  | 8, 3, 10 => 0x81cc19451891bce3d073e98001039c7a0e312a28942a6781ce3d8328a41c4a05e989881ce3d071285146258337f881ce3d8312841c6254513c80010398328a41c4a05e966781ce3d8320e3121d894106881c838941892ccc1945373871ea290718925016d8347c881ce3d4518925016d071eb881cc1907189250e3d453fb860ca28c4928042e3d071f8871ec18c492841d1794546f881ce3d8320e3124a1450d8881ce3d8328a312769072468001039c7b065144a04c8bd7
  | 8, 3, 11 => 0x5146249440e60cbf1073e9881ce3d4520e3124a18331a871ec19071892501da07280871ea290718981cc1894329860ca290738f250468c4977871ec194520e2510385ec27881cc19451892503f9073e9871ec194520e31303894014881ce3d4520e25076983349871ec194520e81c624941d6871ea290718960c4a207328881ce3d8328a41c624940f2881ca290712871ec18c4b39881c838c492871e9d583373881ce3d8328a41c3e0c49da881cc1945128312985073e98
  | 8, 3, 12 => 0xe3d4520e3124a183003771ec194512831250207203871ea29071892511018347c881cc1907189250469452758001039c7b063124a0ef2e2781cc194518907c838940fe8000e3d8328a250084c49407514838c49280b7039c7b818000e3d4518925016d0745e781ca28c492841cfa5832f8881cc19071895144a15baad871e838c492860d1f145286860c6249438f5149d50745e881cc194512807c838c4a61881cc194520e312e3c1f0de8000e3d8328a41c62490c407
  | 8, 3, 13 => 0x81cc194512841c625c7bc9881ce3d8328a3124a1071a18000c194520e312e3c943bd781ca29071280b6e3cc4966871e838c49280ed0398347c881ce3d8328a2502f507261881ca2907189250c19c7857881ce3d071892509ad83373871ec194512841c500c4977871ec1907189250a020746f871ec194518941d17894466881ce3d83189132a2894106881cc194520e250e3c5eba7871ea28943063125790745e871ea290718960c4a2074828514838c492807d039832fc8
  | 8, 3, 14 => 0x71ec194512841d178c4981871e624943065149ad0745e881cc1945128312838b325b871ea290712817b039832fc881cc1907189250419c7a75871ec18c492813303945280871ea28c492860c83a07489871ec19451892504850745e881ce3d8320e250a28c4994881ce3d071895144a183103881ce3d8328a17a838940fe860ca2907189042e3c943c585146249438f41cfa58347c881cc1907189250e3c3b39d871ea2894306312d250745e881cc190728a250418c49668
  | 8, 3, 15 => 0x71ec19451892500850745e871ea28c49281330398347c881c838c49285149d583404881ce3d0712860ca28c4964860ca2907189250f160748b881cc1945189250839c78938000e3d8328a41c378c49777514838c492871e0f98347c860c838941892cd039452808514838941892eee3d83404881ce3cc49280ecc19071eb881ce3d8328a250624a00cf871ec194520e2ee624941da881cc194520e312e3c9411a881ce3d45189250c184cb13881cc1945128312501c79f88
  | 8, 4, 0 => 0xe3d8328a3124a12345e70010398320e3124a13abfb781ce3d8328a250838c4997871ec190718925008545076860c838c49280ed039c7b818000e3d831892501d90745e771ea28c4b0625043d0745e8514838941892cd0398347c881ce3d4520e31216c940de8000e3d4520e250c18c4985781ce3d8320e250625450b8871ec194518941d17894124881ce3d4520e60c4a0879ca881ce3d8328a41c62494102881cc194512841cfa4c4972881ce3d8328a250838c49408
  | 8, 4, 1 => 0x81ce3d4520e250c185eb168001039c7a0e312a2894324781ce3d4520e250578c4b49871ea28941892eec190735d881cc190712851462566ac3881ca28941892ccc19071eb881ca2907189250e3d83404881cc19071280ece3cc4966881ca290718960c4a1c7c07881ce3d4520e31216c9432b881ce3d8328a41c624941da881ca2907189250bc5c7c048001039c7b0641c624941b3781ce3cc4928514839831db881ce3d45189250265831eb881cc18c4a8a250add073e98
  | 8, 4, 2 => 0x81ce3d4512860c625071f3871ec190718925103945019881ce3d8328a25050107261881ce3d8320e312a286f0d8871ea28c492881cc190720a871ec194520e2510385e8bc871ea290712881c624bbb42881ce3d8328a250838c488c8001039c7b06514838c48de781ca2907189250e3c2db96881cc194518971e8389423b871ec19071892500854546f80010398328a41c4a0c4ba7781cc1945189280e3c943c5881cc190718907ca28942b7881ca28c492860c16d073e98
  | 8, 4, 3 => 0x81cc194520e3124a1c7bd4881ce3d8320e17aa28942b7881ce3d8328a41c6245e8de881ca290712860c625c795c871ec194512841c62530a5c881ca29071892500f98305b881ce3d8328a41c624940b5881cc194520e2506245eba7860ca28c4928133039c7b818000e3d8328a3124a04cc5e771ec19071282eea28c4acd881cc19071891bce3d453fb860ca2907189250e3e0703c860ca28c492881c839c7be4881ca290712860c625c7b35881ca290712860c625a4b358
  | 8, 4, 4 => 0x81ce3d4512841c6258324e871ec19451283125020745e860ca28c4a0e7d303894440871ec19071892510383b075860c838c4928042e3d452758000e3d8328a251038c4a06771ec194518925083810817881cc1945128132e3cc49668514838c492881ce3d833048000e3d8328a3124a107008760ca290712831259a073818000c19451283125990745e771ea2907128312c18bbb42881ce3d4520e60c4a0c49ca881cc190718971ea28942af871ec1907128514550c49778
  | 8, 4, 5 => 0xe3d4520e3124a18347c771ec194520e3125dc940f7871ea2907128042c18c495e80010398328a3124a04c893781ca290718971e4a1e2af5881ce3d831285141d8c4940871ea28c49280b703907203860ca29071283125ddc7c8b881ce3d4520e312c18940508001039c7a8a312c18942377000e3d4520e3124a01085b781ce3d4520e25043cc495e881ce3d45189250c190735d881ce3d8320e3121d8940de881ce3d4520e250c182d8bd881ce3d4520e312c186f31a8
  | 8, 4, 6 => 0x81cc19071895144a1c7bfd841c6249438f514fed8347c871ec194518925083810a12871ec194520e2505dcc4c4b860c838c49285149d60748b881ce3d0718960ca2894117871ea2907128042c18c4b49881ce3d8320e250a28c4acd881ce3d0718925043d4526b8001039c7b065146247f246781ca2907189250e3d83022860ca28c492841d039f4be0881ce3d8328a3124a10722c871ec194518981c4a107242881ce3d071890ecc189432b860ca290718907d038944408
  | 8, 4, 7 => 0x81ce3d8320e2506254529980010398328a41c4a0c48c47000e3d8328a250624a0444781cc194520e250e3cc4833881cc19451892500f9073e9871ea290712881c62583342871ec18941892810394546f871e838c4928042c194526b881ca28c49280b6e3d071f8871ec19451283129850745e871ea29071283122f58347c871ec194512841d178c4c69881ce3d8320e250a28c4954871ec194520e31208494121860ca29071892510381f414881ce3d4520e250c18c48c78
  | 8, 4, 8 => 0x81cc1945189250e3d07035881cc194520e312e3c94032860ca2907189251039c7c8b881cc194520e250378c4966871ea28c492860cbf10745e881cc1945128312838b313e881cc1907128514625c7bca881cc194520e312379c791a881ce3d07189250c1945293881ce3d8328a312264940de871ec19451892503f90745e881ce3d45128312c18a013d80010398328a312838943b3781ce3d831895144a107232871ec194520e251038c4977871ec194520e17b038944408
  | 8, 4, 9 => 0x81cc194520e312e3c940e3871ec1945128313038a013f860ca290712871e6260748d80010398328a250838c4a56760c838c492881ca29c7b89871ec194520e3124a2070f780010398320e312a28942ad771ec194518925083a07096881ce3d45189132c189432b881cc19071895144a1c7904881cc194512817ae3d073e9881ce3d4520e60c4a0c4962800103983189250a29073d77514838941892eee3d832f180010398328a250838c4972781cc1907128514625c79528
  | 8, 4, 10 => 0x71ec18941892eea29072e2881ce3d8328a31283894089881ce3cc492841cd7545373881cc194520e250e3c1f0bd881ce3d8320e3124a0ed1b3871ec18c49280ed039072038001039c7a8a25016cc4940771ec194520e251038c4c4b860ca2907128313038b344a871ea290718960d1f0944828000e3d8320e3124a010876771ea2907189042c189410f881ce3d8328a1bc838c49408514838c492871ec1a07490881ca29071892ccc189432b881cc1894189280e3d452758
  | 8, 4, 11 => 0x81ce3d8328a41c378c49da8000c194520e251038c4b85771ec18941892eea29071de871ec18c492881ca29072e0871ea28c492860d1f107489871ea2907189250c1810b09871ec19451892ee83894246871ec18c492851483a072df8000e3d8320e312a2894436781ce3d45189250c19070a5881ce3d45128280c18c495e881ce3d4520e312c18940e7881cc194520e312598940f6871ea290718981c4a18332a881ce3d4520e3124a1830f58000c1945189250e3d074597
  | 8, 4, 12 => 0x71ea28c492881c83983301860ca28c492881c839c7b87881ce3d83128312a28a02bb881cc1945189250e3c4cba0881ce3c94189280c194526b881ca2907189250e3d832f1881cc18c49280ece3d071f8871ec194520e2503e0c4977871ec194540e250484c4940881ca29071890b6e3c943c58514838c492871ec1a07401881ca29071891bce3d834048000c19451283125dd073e97514838c4b8f2504698347c881ce3d45128280c18c4b498000e3d07189250a29b9c7c7
  | 8, 4, 13 => 0x71ec194520e31248607440881ce3d071895144a1832a6871ea289420e3125018347c871ec18c492881ca29072088001039c7a8a250624a032f771ec194518925026607203881ce3d07189250add83373881ce3d831285146250724d8000c194520e2500f8c4977781ce3d8320e514624941b78000e3d8328a3124a01089970010398328a3124a0fc3e9760ca29071282eee3cc4bd1881ce3cc492860c839452d8881cc1945189250e3d07216881ca28c492860c838f5bdb8
  | 8, 4, 14 => 0xe3d8328a41c4a05e977760ca2907189251039c7841871e838941892eec1945373871ec18c4a8a250add0745e881ce3d8328a31283894246881cc194520e312598941d0881ca290718960c4a1c7b25871ec194512881c084c4940881cc194518941cfa4943f380010394520e312c18943b9771ea28c49280b70390745e871ea290712860c625a4b3f881ce3d83189250a29072e2860ca28941892cd03907203871ec194512841c264c49778000c194520e250084c49667
  | 8, 4, 15 => 0x514838c492871f0118347c881ce3d451891bcc190735d871ec1907128312a28bbacb881ce3d831892508383b070881ce3cc492860ca29072d5871ea29071892507698347c881cc1945189250265c79f8881ce3d0718925016d450768001039c7b062501d8c494070010398328a3124a1073e9781ce3d4530625043cc4940881ce3d4512860c625a49f3881ce3d83189250a29071de871ea290718925103983003881cc194520e3124a1c7ba9881cc1907128312a28b32c78
  | 8, 5, 0 => 0x60ca28c492871e83a071f780010398328a41c4a0b33d1781ce3d8328a2508385ea24881cc19451283122f5073e98000e3d8328a41c624941d5781cc1945128312599071f8881ce3d4520e250625830b9881ca290718971ec1894326881cc18c492841cfa5453fb871ea28c492860c16d0745e881cc190718971e4a145279881ce3d45189250c1907046871ec1907189250a2810a8b881ce3d8328a41c624940f8860ca290718971e4a2073bd871ec19451892508384c8968
  | 8, 5, 1 => 0x81ce3d8320e1bca28c4954881ce3d8328a3124a04ca0e881cc19071892500f9453fb881ce3d8320e312418942b7871ec1945128042838c4a61871e838c49280b70394546f881ce3d8320e1bca28c4acd8514838c492881ce3d83402871ea28c492860d1f10720a881cc19071890ece3c943c5881ce3d8328a3128389413880010398328a41c6249403e7000e3d4520e3123798347c781ce3cc4928514839832d3881cc194520e250e3cc4bd1881ce3d4518941c4a1833608
  | 8, 5, 2 => 0x81cc1945189250e3d07025871ec194518981c4a090a42871ec19451892511010745e871ec190728a250418c4977881ce3d8320e2506243b06e8001039c7b065148387c1da771ea2907189250085832fc881ce3d8328a41c4a05e93b881cc194520e3124a1c79cd8001039c7b06514838940bd771ec194520e1bd038c4977881ce3d07189250c1945373881ce3d8320e312a289412f871ec1945189042838940fe881c838c492871ebc545373881cc194520e2500f8c48bd8
  | 8, 5, 3 => 0x81cc194520e312469c7bc5881cc1945189132e3c943c5871ec19071283125dd45280871ec194518925091a0745e881c838c49280b6e3d45275871ec18c49280ed0390745e881ce3d8320e5144a0831bf80010398328a312e3c9423d760ca29071891bd039c7c8b871ea290712881cc18c4985871ea28c492841cd758347c881ce3d451892507ad0735d80010398328a250500c4966771ec190712881c625452cb881cc190712817ae3d453fb860c838c492881ca29c7bfa8
  | 8, 5, 4 => 0x71e8389428a3125518347c871ec19071892511014546f80010398328a250e3cc49fd781cc1945189250469073e9881ce3d07189250c194507e860c838c4928514a01c7c8b881ce3d4520e25016cc495e871e8389428a312b358347c881ce3d45189250c1907054871ec194520e1bd038c4c4b881cc194520e312598943c5881cc19071895144a0833b6881ce3d8328a312500941aa881ce3d0718960c4a087aab881ce3d4520e60c62494115860ca28c492871efa50745e8
  | 8, 5, 5 => 0x81ce3d4518960c83894234881cc194520e3120f89411a881ce3d8328a250500c4a61881ce3d0718925016d4526b881cc1907128514625c7bff871ec19071892501da0746f881ce3d07128514625832bc871ea29071890b703894121881ce3d8320e312a2894106881cc1907189250e3d4507b871ea29071283125dd8347c860ca28c492881ce3d073e2881ce3d4520e25016cc4b49860ca28c492871e0f90745e881cc194520e250e3cc498c860ca28c492871e83a0748e8
  | 8, 5, 6 => 0x60ca2907128313038b3165871ea28941892eec19071eb871ec194518925103907008881ce3d83189250a283b099871ec190718925103945280860ca28941892cd0390745e881ce3d8328a2503f8c49408514838c492860d1f1c7c8b881cc1945128312501073e98001039c7989250c19072d8781ca29071891bce3d832f1871ec194512881c62625a06881cc194512871e6250725b8001039c7b06250624a02bb781ce3d071895144a183324871ec19451892502660745e8
  | 8, 5, 7 => 0x71ec1907189042a28942b7881cc19071892501d9c7a75871ec194520e3124a20742f881cc1945189250769073e9871ea29071892510381085b871ea290712831312d8347c881cc194512807c838c4940860ca290718971e4a20748c8514838c492860d1f1c7c90881cc1907189250e3d4528f8000e3d45189250c1907455781cc19071285141d8c4966881cc194520e17ae3c9411a881ce3d4518960c4a1071ef881ce3d4518925083983313871ea2894189281039832fc8
  | 8, 5, 8 => 0xe3d8328a250838c4a5c771ec194520e3124a0ed1d5881ce3d831891bca29071de871ea29071892510398347c881cc194520e312e3c6f3a9871ea290712860c624af4488000e3d8328a3124a101c5e771ec18c49281330394546f881ce3d8328a31237907246871ec19071892510383b41d8001039c7a0e3124a02d876781ce3d4520e31216c9410f881cc194518971e4a08d23d881ca28c492841cfa583404871ec190712851462607473881ce3d831891bca29072e28
  | 8, 5, 9 => 0x81ce3d8328a41c378c48f8881ca29071892500f983404881ce3d8320e5144a0c4959881ce3d4520e250c18c4848881cc194520e07c624941da860c838941892cd0394546f881ce3d8328a2502f507140871ea29071892500858305b881cc1907189250a29c7b9d860ca29071283125ddc7b81871ea290718960c4a087c39881ce3d071280ecc18c495e871ec194520e3124a2070dd80010398328a312379073e970010398320e312e3c94279781ce3d4520e312c189412d8
  | 8, 5, 10 => 0x71ec19071890ed03894121860ca290712871e598c4977860ca2907189250e05c7c8b871ec1945128313038a0444881ce3d45189250c19071eb8001039c7a8a41c4a0af3497001039c7b06250a28c49e7771e838c492860ca2a0736e881ce3d071280ecc18c4b498514838c492871ebc58347c871ec19451892510384cc20881cc190712871ea28c4ac5881cc190712871ea28c4975881ce3d07189250c183b30e881ce3d8320e250a285e8b8871ec194520e312484944408
  | 8, 5, 11 => 0x71ec18c492851483a07476881ca28c492860cd75073e9871e6249428a41cb898347c881cc1907128312599452758001039c7a8a3124a02d899781ce3d8328a3128384c8de860ca29071892510381f03c881ca290712817ae3d83404881cc18c4928132e3d45275881ce3d8320e250a28c48c9881ce3d8328a41c2f4941da881ce3d8318941c4a1452a4881ce3d071892501d98326b80010398328a41c6241f0de781cc194520e1bce3cc4bd1871ec194520e2506241098a8
  | 8, 5, 12 => 0x71e6249428a41c7798347c871ea2907189250c1a3e003881ce3d8328a41c4a0c499c860ca290718981ce3c943be8001039c7a8a41cc18941ca70010394520e25016cc4966781ce3d45128132c18c495e871ea28c4a0e2509198347c881ce3d4518960c83894116881ce3d83189250a29070628001039c7b065148385e8de781ce3d071891bcc1945373871ec194520e31208494440881ce3d07189250a282d85580010398328a41c4a05eba7781cc194520e71e4a0c49d38
  | 8, 5, 13 => 0x71ea29071892503e18347c860ca290712881c62625b85881ca28c492807cc190735d881ce3d83189280a28942b7881ce3d8328a41c4a05e8b5881ce3d8328a41c624940ac881ce3d45128132c18c4b49881ca290712860c578c4966871ec19071895144a15bab2871ea290712860c626074848000a28c492841cfa58347c771ec1907189251038108768000e3d4520e3124a02d859760ca2907189251039c7b818000e3d8328a3124a10745e70010398328a250838c4bc97
  | 8, 5, 14 => 0x81cc189428a312551073e9871ec19451283122f50745e881cc194520e250e3cc4966881ca29071282ccc18c4b49881ce3cc4928132c194526b871ec19071895144a2074368514838c492881cc19c7c03871ea28c492881cc190735b881cc194512841c625c7bf6881ce3d83189250a284c88e871ec194518913303894121860ca28c492871e83a07459860ca28c4928042e3d073e9881ce3d071890ecc189410f860c6249438f514fed0745e881cc189428a312b35073e98
  | 8, 5, 15 => 0x81cc190712807ca28c4acd881ce3d4512817ac190735d871ec194518941c4a07f433860ca2907128312e3cbbbd0860ca289440e3125dd073e9881c838941892ccc194526b881ce3d4512860c16cc4940871e838c4928514dce0747c8000a29071892500f98347c771ec190712851462607446860ca290740e250484c49668000e3d83189250a290745175148389438f312f458347c881ce3d8320e312a2894068871ec18c492881c83945285871ec194520e250378c49778
  | 8, 6, 0 => 0x81cc18c4928514839c7c00881ce3d451280b6838c4a61860ca28c492841cfa60748b881cc194520e312e3c9412b881cc190712807ca28c4954881ce3d071895144a083324881cc18c4928514838ef3d78000e3d8328a41c4a0bbc4b771ea29071892eec189432b881ce3d8320e250550c4acd881ce3d8320e5146249410b871ea28c492841c2658347c881ca2907189250e3d8303a80010398328a3124a107093760ca2907189250085c783e860ca290718981ce3c941278
  | 8, 6, 1 => 0x60ca290712807d038c4977881ce3d0712860c62545270881ce3d8320e31237945106881ce3d8320e312a28940ec871ec1945189251038108998000e3d4520e2502f58347c7001039c7b06514838c49aa771e838c4928514dcd8347c881cc194520e2506241f0338
  | 9, 0, 0 => 0x81ce3d07189250c194526b871ec194520e31303894121881ce3d4520e250c18c4b49881ce3d4520e250c18c495e8001039c7a8a41c6249405b781cc1907189250e3d45275871ec19071892510394546f881ce3d8320e3124a145076871ec19451892510390745e881cc194520e312e3c943c58001039c7b065144a0c4940781cc1945189250e3d071f8871ec1945189251039072038000e3d8328a41c62494021781ce3d4520e312c189432b881ce3d8328a41c624940de8
  | 9, 0, 1 => 0x81cc1907189250e3d453fb8001039c7b06514838c49287000e3d8328a41c4a0c4977781cc194520e3124a1c783e881cc1945189250e3d073e9871ec194520e31303894440881ce3d4520e3124a18305b881ce3d8320e312a28942b7871ea2907189251039832fc881ce3d8328a312838940fe881ce3d8328a250838c4a6180010398328a41c4a0c49667001039c7b06514624940997001039c7b0641c62494076781ce3d4520e312c189410f871ec194520e3124a2070218
  | 9, 0, 2 => 0x81ce3d8328a31283894246881ce3d83189250a29072e2881ca2907189250e3d832f1871ec194520e251038c4c4b860ca2907189251039c7c8b871ec194520e251038c4977881ce3d8320e250a28c4954881ce3d8320e250a28c4acd8000e3d4520e3124a18347c781ce3d45189250c190735d8001039c7b06514838c48de781ca2907189250e3d83404881ce3d8328a41c624941da881ce3d8328a250838c4940881cc194520e312e3c9411a881ce3d8328a41c4a0c48bd8
  | 9, 0, 3 => 0x81cc194520e250e3cc4966860ca2907189251039c7b818000e3d8328a3124a10745e781ce3d45189250c19071eb871ea29071892510398347c871ec190718925103945280881ce3d8320e312a28941068001039c7b06514838940bd781ce3d07189250c1945373881ce3d8328a3124a10709980010398328a41c6249403e781cc194520e250e3cc4bd1881ce3d8328a41c624940f880010398328a3124a1073e9781ce3d83189250a29071de8
  | 10, 0, 0 => 0x1039c7b06514838c49287
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
  | 6 => 81
  | 7 => 81
  | 8 => 92
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 128 (i % 32)
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 104 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 104 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1169 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
theorem wireD_ok_all_640 : ∀ i, 640 ≤ i → i < 704 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_704 : ∀ i, 704 ≤ i → i < 768 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_768 : ∀ i, 768 ≤ i → i < 832 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_832 : ∀ i, 832 ≤ i → i < 896 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_896 : ∀ i, 896 ≤ i → i < 960 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_960 : ∀ i, 960 ≤ i → i < 1024 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_1024 : ∀ i, 1024 ≤ i → i < 1088 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_1088 : ∀ i, 1088 ≤ i → i < 1152 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all_1152 : ∀ i, 1152 ≤ i → i < 1169 → wireDOK i = true := span_ok (by decide +kernel : span (wireDOK) 17 1152 = true)
theorem wireD_ok_all : ∀ i, 0 ≤ i → i < 1169 → wireDOK i = true := (range_split (range_split (range_split (range_split wireD_ok_all_0 wireD_ok_all_64) (range_split wireD_ok_all_128 wireD_ok_all_192)) (range_split (range_split wireD_ok_all_256 wireD_ok_all_320) (range_split wireD_ok_all_384 (range_split wireD_ok_all_448 wireD_ok_all_512)))) (range_split (range_split (range_split wireD_ok_all_576 wireD_ok_all_640) (range_split wireD_ok_all_704 (range_split wireD_ok_all_768 wireD_ok_all_832))) (range_split (range_split wireD_ok_all_896 wireD_ok_all_960) (range_split wireD_ok_all_1024 (range_split wireD_ok_all_1088 wireD_ok_all_1152)))))
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1169 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1169 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435761 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435761 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435761 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp [cutHitH] at h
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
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
theorem z6_496 : ∀ i, 496 ≤ i → i < 497 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 496 = true)
theorem z6 : ∀ i, 0 ≤ i → i < 497 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496)))))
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
theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_2992 : ∀ i, 2992 ≤ i → i < 3008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_3008 : ∀ i, 3008 ≤ i → i < 3024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_3024 : ∀ i, 3024 ≤ i → i < 3040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z7_3040 : ∀ i, 3040 ≤ i → i < 3047 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 3040 = true)
theorem z7 : ∀ i, 0 ≤ i → i < 3047 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928)))) (range_split (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))))) (range_split (range_split (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split z7_1472 (range_split z7_1488 z7_1504))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1520 (range_split z7_1536 z7_1552)) (range_split z7_1568 (range_split z7_1584 z7_1600))) (range_split (range_split z7_1616 (range_split z7_1632 z7_1648)) (range_split z7_1664 (range_split z7_1680 z7_1696)))) (range_split (range_split (range_split z7_1712 (range_split z7_1728 z7_1744)) (range_split z7_1760 (range_split z7_1776 z7_1792))) (range_split (range_split z7_1808 (range_split z7_1824 z7_1840)) (range_split z7_1856 (range_split z7_1872 z7_1888))))) (range_split (range_split (range_split (range_split z7_1904 (range_split z7_1920 z7_1936)) (range_split z7_1952 (range_split z7_1968 z7_1984))) (range_split (range_split z7_2000 (range_split z7_2016 z7_2032)) (range_split z7_2048 (range_split z7_2064 z7_2080)))) (range_split (range_split (range_split z7_2096 (range_split z7_2112 z7_2128)) (range_split z7_2144 (range_split z7_2160 z7_2176))) (range_split (range_split z7_2192 (range_split z7_2208 z7_2224)) (range_split z7_2240 (range_split z7_2256 z7_2272)))))) (range_split (range_split (range_split (range_split (range_split z7_2288 (range_split z7_2304 z7_2320)) (range_split z7_2336 (range_split z7_2352 z7_2368))) (range_split (range_split z7_2384 (range_split z7_2400 z7_2416)) (range_split z7_2432 (range_split z7_2448 z7_2464)))) (range_split (range_split (range_split z7_2480 (range_split z7_2496 z7_2512)) (range_split z7_2528 (range_split z7_2544 z7_2560))) (range_split (range_split z7_2576 (range_split z7_2592 z7_2608)) (range_split z7_2624 (range_split z7_2640 z7_2656))))) (range_split (range_split (range_split (range_split z7_2672 (range_split z7_2688 z7_2704)) (range_split z7_2720 (range_split z7_2736 z7_2752))) (range_split (range_split z7_2768 (range_split z7_2784 z7_2800)) (range_split z7_2816 (range_split z7_2832 z7_2848)))) (range_split (range_split (range_split z7_2864 (range_split z7_2880 z7_2896)) (range_split z7_2912 (range_split z7_2928 z7_2944))) (range_split (range_split z7_2960 (range_split z7_2976 z7_2992)) (range_split z7_3008 (range_split z7_3024 z7_3040))))))))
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
theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z8_1552 : ∀ i, 1552 ≤ i → i < 1561 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1552 = true)
theorem z8 : ∀ i, 0 ≤ i → i < 1561 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))))) (range_split (range_split (range_split (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 (range_split z8_896 z8_912)) (range_split z8_928 (range_split z8_944 z8_960)))) (range_split (range_split (range_split z8_976 (range_split z8_992 z8_1008)) (range_split z8_1024 (range_split z8_1040 z8_1056))) (range_split (range_split z8_1072 (range_split z8_1088 z8_1104)) (range_split z8_1120 (range_split z8_1136 z8_1152))))) (range_split (range_split (range_split (range_split z8_1168 (range_split z8_1184 z8_1200)) (range_split z8_1216 (range_split z8_1232 z8_1248))) (range_split (range_split z8_1264 (range_split z8_1280 z8_1296)) (range_split z8_1312 (range_split z8_1328 z8_1344)))) (range_split (range_split (range_split z8_1360 (range_split z8_1376 z8_1392)) (range_split z8_1408 (range_split z8_1424 z8_1440))) (range_split (range_split z8_1456 (range_split z8_1472 z8_1488)) (range_split (range_split z8_1504 z8_1520) (range_split z8_1536 z8_1552)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706263327409674416457766567809455423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 128, goal_63.testBit r.val = (22706263327409674416457766567809455423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706263327409674416457766567809455423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (22706263327409674416457766567809455423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 11 hT6 (by unfold IsConst; decide) low_63

end PEqualNP.Outside.V_meta_95716__k11

theorem PEqualNP.Outside.V_meta_95716__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706263327409674416457766567809455423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706263327409674416457766567809455423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95716__k11.upper, PEqualNP.Outside.V_meta_95716__k11.lower⟩
